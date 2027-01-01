#!/usr/bin/env python3
"""Report which `automata.*` functions reachable from a Lean entry point are
still unconstrained (an `axiom` in `*External.lean`) or have a `sorry` body.

Usage: lean_call_graph.py [ENTRY] [LEAN_OUT_DIR]

`ENTRY` defaults to `automata.multi_tape_builder.MultiTapeBuilder.compile_tapes`,
i.e. the multi-tape -> single-tape pipeline.

The walk is textual: for every `def`/`axiom`/`opaque` declaration in
`Funs.lean` we record the block of lines that belongs to it, then look for
`automata.<name>` identifiers inside it and recurse. References to the Aeneas
standard library (`core.*`, `alloc.*`, `std.*`, `Aeneas.*`, `indexmap.*`) are
reported separately, since those are external models that aeneas' Lean library
provides or that are hand-modelled in `*External.lean`.
"""

from __future__ import annotations

import os
import re
import sys

DECL = re.compile(r"^(def|axiom|opaque|abbrev|structure|inductive)\s+(\S+)$")
DECL_INLINE = re.compile(r"^(def|axiom|opaque|abbrev|structure|inductive)\s+(\S+)")
IDENT = re.compile(r"\b(automata\.[A-Za-z0-9_.'«»]+)")
EXTERNAL = re.compile(r"\b(core|alloc|std|Aeneas|indexmap|rayon)\.")


def declarations(path: str) -> tuple[dict[str, list[str]], dict[str, bool]]:
    """Return (bodies by name, is_sorry by name) for a Lean file."""
    bodies: dict[str, list[str]] = {}
    sorry: dict[str, bool] = {}
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    cur = None
    pending = False  # previous line was a bare declaration keyword
    for line in lines:
        keyword_only = line.strip() in ("def", "axiom", "opaque", "abbrev")
        if keyword_only:
            pending = True
            cur = None
            continue
        if pending and line.startswith("  ") and line.strip():
            name = line.strip().split()[0]
            pending = False
            cur = name
            bodies.setdefault(name, [])
            sorry.setdefault(name, False)
            bodies[name].append(line)
            continue
        m = DECL_INLINE.match(line)
        if m:
            name = m.group(2)
            cur = name
            bodies.setdefault(name, [])
            sorry.setdefault(name, False)
            bodies[name].append(line)
            pending = False
            continue
        if cur is not None:
            if line.strip() == "sorry":
                sorry[cur] = True
            bodies[cur].append(line)
    return bodies, sorry


def main(argv: list[str]) -> int:
    entry = argv[1] if len(argv) > 1 else (
        "automata.multi_tape_builder.MultiTapeBuilder.compile_tapes")
    out_dir = argv[2] if len(argv) > 2 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "lean", "AutomataBuilder")
    out_dir = os.path.normpath(out_dir)

    for name in ("Funs.lean", "FunsExternal_Template.lean"):
        if not os.path.exists(os.path.join(out_dir, name)):
            print(f"error: {os.path.join(out_dir, name)} is missing - run "
                  f"./scripts/generate_lean.sh first", file=sys.stderr)
            return 2
    funs, sorry = declarations(os.path.join(out_dir, "Funs.lean"))
    template, _ = declarations(os.path.join(out_dir, "FunsExternal_Template.lean"))
    # sanity check: the generated `Funs.lean` has ~1900 declarations. If the
    # parser finds far fewer, Aeneas' output format changed and this check is no
    # longer meaningful - fail loudly instead of reporting a false pass.
    if len(funs) < 500 or len(template) < 50:
        print(f"error: could not parse the generated Lean files in {out_dir} "
              f"({len(funs)} defs, {len(template)} axioms found) - "
              f"did aeneas' output format change?", file=sys.stderr)
        return 2
    externals_defs, _ = declarations(os.path.join(out_dir, "FunsExternal.lean"))
    types, _ = declarations(os.path.join(out_dir, "Types.lean"))
    types_external, _ = declarations(os.path.join(out_dir, "TypesExternal.lean"))
    axioms = {n for n in template if n.startswith("automata.")}
    declared = set(funs) | set(template) | set(externals_defs) | set(types) \
        | set(types_external)

    seen: set[str] = set()
    todo = [entry]
    missing: set[str] = set()
    externals: set[str] = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        body = funs.get(name)
        if body is None:
            if name in axioms:
                continue
            # enum/struct constructors (`Type.Ctor`) and trait instance
            # namespaces (`Type.Insts`) are not declarations of their own: they
            # are fine as long as their parent is declared.
            prefixes = {p for p in declared if name.startswith(p + ".")} \
                | {p for p in declared if name.startswith(p)}
            if not prefixes:
                missing.add(name)
            continue
        text = "\n".join(body)
        for ref in IDENT.findall(text):
            ref = ref.rstrip(".'")
            if ref not in seen:
                todo.append(ref)
        for tok in re.findall(r"\b(?:core|alloc|std|Aeneas|indexmap)\.[A-Za-z0-9_.']+", text):
            externals.add(tok.rstrip(".'"))

    axiomatic = sorted(seen & axioms)
    holey = sorted(n for n in seen if sorry.get(n))
    unknown = sorted(missing)
    entry_defined = entry in funs

    print(f"entry: {entry}")
    print(f"reachable automata.* declarations: {len(seen)}")
    print(f"  entry point has a Lean body: {'yes' if entry_defined else 'NO (axiom/missing)'}")
    print(f"  still axiomatic: {len(axiomatic)}")
    for n in axiomatic:
        print("    ", n)
    print(f"  with `sorry` bodies: {len(holey)}")
    for n in holey:
        print("    ", n)
    print(f"  referenced but not declared anywhere: {len(unknown)}")
    for n in unknown[:20]:
        print("    ", n)
    print(f"  distinct external (Aeneas library / modelled) references: {len(externals)}")
    ok = entry_defined and not axiomatic and not holey and not unknown
    print(f"\n{'OK' if ok else 'FAILED'}: pipeline is "
          f"{'fully' if ok else 'NOT fully'} translated to Lean")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
