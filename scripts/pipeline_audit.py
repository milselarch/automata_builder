#!/usr/bin/env python3
"""Audit the Aeneas log against the `compile_tapes` Lean call graph.

For every root-cause error in `target/aeneas/aeneas.log` it prints the rust
function that lost its body and whether that function is reachable from the
`compile_tapes` Lean call graph (i.e. whether the error actually affects the
multi-tape -> single-tape pipeline).

Usage: pipeline_audit.py [AENEAS_LOG] [ENTRY]
"""

from __future__ import annotations

import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_call_graph  # noqa: E402

ANSI = re.compile(r"\x1b\[[0-9;]*m")


def root_causes(log_path: str):
    lines = [ANSI.sub("", l) for l in open(log_path, encoding="utf-8", errors="replace")]
    out = []
    i = 0
    while i < len(lines):
        m = re.match(r"^\[Error\]\s*(.*)$", lines[i])
        if not m:
            i += 1
            continue
        msg = m.group(1).strip()
        j = i + 1
        while j < len(lines) and lines[j].startswith("          ") and not lines[j].strip().startswith("Source:"):
            msg += " " + lines[j].strip()
            j += 1
        src = ""
        if j < len(lines) and lines[j].startswith("Source:"):
            src = lines[j].replace("Source: ", "").strip()
            j += 1
        fn = ""
        for k in range(j, min(j + 6, len(lines))):
            fm = re.match(
                r"^\[Error\] Ignoring the body of '(.+)' because of previous error",
                lines[k])
            if not fm:
                fm = re.match(
                    r"^\[Warn \] Could not translate the body of function '(.+) because of previous error",
                    lines[k])
            if fm:
                fn = fm.group(1)
                break
        if "because of previous error" not in msg:
            out.append((msg, src, fn))
        i += 1
    return out


def main(argv: list[str]) -> int:
    log = argv[1] if len(argv) > 1 else "target/aeneas/aeneas.log"
    entry = argv[2] if len(argv) > 2 else (
        "automata.multi_tape_builder.MultiTapeBuilder.compile_tapes")
    out_dir = os.path.normpath(os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "lean", "AutomataBuilder"))

    funs, sorry = lean_call_graph.declarations(os.path.join(out_dir, "Funs.lean"))
    template, _ = lean_call_graph.declarations(
        os.path.join(out_dir, "FunsExternal_Template.lean"))
    axioms = {n for n in template if n.startswith("automata.")}

    # reachable set (same walk as lean_call_graph.main)
    seen: set[str] = set()
    todo = [entry]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        body = funs.get(name)
        if body is None:
            continue
        for ref in lean_call_graph.IDENT.findall("\n".join(body)):
            ref = ref.rstrip(".'")
            if ref not in seen:
                todo.append(ref)

    causes = root_causes(log)
    print(f"entry point : {entry}")
    print(f"reachable   : {len(seen)} automata.* declarations, "
          f"{len(seen & axioms)} axiomatic, {len([n for n in seen if sorry.get(n)])} sorry\n")

    rows = []
    for msg, src, fn in causes:
        # rust path e.g.
        #   automata_builder::automata::multi_tape_builder::{..MultiTapeBuilder}::compile_tapes
        # the Lean name is automata.multi_tape_builder.MultiTapeBuilder.compile_tapes,
        # so match on the rust *module* plus the function name (the type names in
        # between differ between rust and Lean).
        short = fn.split("::")[-1] if fn else ""
        module = ""
        parts = fn.split("::")
        if len(parts) >= 3 and parts[1] == "automata":
            module = parts[2]
        affected = "?"
        if short and module:
            candidates = [
                n for n in seen
                if n.endswith("." + short) and f".{module}." in n + "."
            ]
            affected = "YES" if candidates else "no"
        rows.append((affected, short or "(unnamed)", src, msg))

    rows.sort(key=lambda r: (r[0] != "YES", r[1]))
    print(f"{'affects pipeline':16} {'rust function':42} reason")
    print("-" * 110)
    for affected, short, src, msg in rows:
        print(f"{affected:16} {short[:42]:42} {msg}")
        if affected == "?":
            print(f"{'':16} {'':42} at {src}")
    n_yes = sum(1 for r in rows if r[0] == "YES")
    print(f"\n{n_yes} of {len(rows)} root causes affect the pipeline")
    return 1 if n_yes else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
