#!/usr/bin/env python3
"""Consistency checks between the generated Lean files and the hand-maintained
`FunsExternal.lean` / `TypesExternal.lean` models.

`scripts/generate_lean.sh` only seeds the `*External.lean` files from the
generated `*External_Template.lean` templates when they do not exist yet, so a
regeneration that turns an axiom into a definition (or vice versa) leaves the
hand-maintained file stale. Two failure modes are checked here:

  clash   an axiom in `*External.lean` has the same name as a `def`/`structure`/
          `inductive`/`abbrev`/`opaque` in the generated files. Lean rejects the
          duplicate declaration, so this is an error.
  missing axioms of the template that are absent from `*External.lean`. That is
          allowed (they are pruned on purpose when the model is not needed) but
          it is reported, because it usually means the file was not re-seeded.

Axiom names are collected by parsing the declarations (Aeneas wraps the long
ones over several lines: `axiom` alone on a line, the name indented below it).

Usage: check_lean_external.py [LEAN_OUT_DIR]  (default: ../lean/AutomataBuilder)
"""

from __future__ import annotations

import os
import re
import sys

DECL_KEYWORDS = ("def", "abbrev", "structure", "inductive", "opaque", "class",
                 "instance", "theorem", "lemma", "example")

# `def`/`structure` ... can appear alone on a line with the name on the next one
# (Aeneas does that for long names), so both forms are handled.
_NAME_ONLY = re.compile(r"^\s{2,}(\S+)\s*$")


def declarations(path: str) -> tuple[set[str], set[str]]:
    """Return (axiom names, other declaration names) of a Lean file."""
    axioms: set[str] = set()
    defs: set[str] = set()
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()
        # attributes/doc comments sit on their own lines, so the declaration
        # keyword is always at the start of a line
        m = re.match(r"^axiom\s*$", stripped)
        if m and i + 1 < len(lines):
            axioms.add(lines[i + 1].strip())
            i += 1
        else:
            m = re.match(r"^axiom\s+(\S+)\s*(:|$)", stripped)
            if m:
                axioms.add(m.group(1))
            else:
                kw = next(
                    (k for k in DECL_KEYWORDS
                     if stripped == k or stripped.startswith(k + " ")),
                    None,
                )
                if kw is not None and not stripped.endswith(":=") \
                        and not stripped.endswith("where"):
                    rest = stripped[len(kw):].strip()
                    if rest:
                        # `def foo.bar (x : T) : U` / `def foo.bar` (no trailing
                        # `:=` on the same line: only the name is taken)
                        defs.add(rest.split()[0])
                    elif i + 1 < len(lines) and _NAME_ONLY.match(lines[i + 1]):
                        defs.add(lines[i + 1].strip().split()[0])
        i += 1
    return axioms, defs


def main(argv: list[str]) -> int:
    out_dir = argv[1] if len(argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "lean", "AutomataBuilder")
    out_dir = os.path.normpath(out_dir)

    generated: set[str] = set()
    for name in ("Types.lean", "Funs.lean"):
        path = os.path.join(out_dir, name)
        if os.path.exists(path):
            generated |= declarations(path)[1]

    status = 0
    for kind in ("Types", "Funs"):
        template = os.path.join(out_dir, f"{kind}External_Template.lean")
        external = os.path.join(out_dir, f"{kind}External.lean")
        if not (os.path.exists(template) and os.path.exists(external)):
            continue
        template_axioms, _ = declarations(template)
        external_axioms, _ = declarations(external)

        clashes = sorted(external_axioms & generated)
        if clashes:
            print(f"error: {os.path.basename(external)} declares axioms that "
                  f"are now defined in the generated files:", file=sys.stderr)
            for name in clashes:
                print(f"  {name}", file=sys.stderr)
            print(f"       delete those `axiom`s from {external}",
                  file=sys.stderr)
            status = 1

        missing = sorted(template_axioms - external_axioms)
        if missing:
            print(f"note: {os.path.basename(external)} does not declare "
                  f"{len(missing)} axiom(s) of the template "
                  f"(fine if pruned on purpose, worth a look after "
                  f"regenerating):")
            for name in missing:
                print(f"  {name}")

    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
