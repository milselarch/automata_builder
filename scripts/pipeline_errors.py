#!/usr/bin/env python3
"""Summarise the Aeneas log: which rust functions lost their body, and why.

Usage: pipeline_errors.py [AENEAS_LOG]
"""
import re
import sys

PIPELINE = {
    "multi_tape_builder.rs",
    "tape_overlaps.rs",
    "tape_overlaps_fsm.rs",
    "product_writes_map.rs",
    "multi_tape_product_trie.rs",
    "multi_tape_transition.rs",
    "rule_generator.rs",
    "rule_generator_multitape.rs",
    "terms.rs",
    "terms_multitape.rs",
    "single_tape_automata.rs",
    "multi_tape_automata.rs",
}

ANSI = re.compile(r"\x1b\[[0-9;]*m")


def main(path: str) -> None:
    lines = [ANSI.sub("", l) for l in open(path, encoding="utf-8", errors="replace")]
    entries = []  # (msg, src_file, src_line, fn)
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^\[Error\]\s*(.*)$", line)
        if not m:
            i += 1
            continue
        msg = m.group(1).strip()
        # continuation lines (wrapped messages) start with spaces and no tag
        j = i + 1
        while j < len(lines) and lines[j].startswith("          ") and not lines[j].strip().startswith("Source:"):
            msg += " " + lines[j].strip()
            j += 1
        src_file, src_line, fn = "", 0, ""
        if j < len(lines) and lines[j].startswith("Source:"):
            sm = re.search(r"'(.*?)', lines (\d+):", lines[j])
            if sm:
                src_file, src_line = sm.group(1).split("/")[-1], int(sm.group(2))
            j += 1
        for k in range(j, min(j + 6, len(lines))):
            fm = re.match(r"^\[Error\] Ignoring the body of '(.*)' because of previous error", lines[k])
            if not fm:
                fm = re.match(r"^\[Warn \] Could not translate the body of function '(.*?) because of previous error", lines[k])
            if fm:
                fn = fm.group(1).split("::")[-1]
                break
        if "because of previous error" in msg:
            i += 1
            continue  # knock-on, the root cause is the previous entry
        entries.append((msg, src_file, src_line, fn))
        i += 1

    pip = [e for e in entries if e[1] in PIPELINE]
    print(f"root causes: {len(entries)} total, {len(pip)} in pipeline modules\n")
    by_fn = {}
    for msg, f, l, fn in pip:
        by_fn.setdefault(fn or f, set()).add(f"{msg}  ({f}:{l})")
    for fn in sorted(by_fn):
        print(f"  {fn}")
        for d in sorted(by_fn[fn]):
            print(f"      {d}")
    print("\n--- root causes outside the pipeline modules:")
    for msg, f, l, fn in entries:
        if f not in PIPELINE:
            print(f"  {msg}  ({f}:{l})  {fn}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "target/aeneas/aeneas.log")
