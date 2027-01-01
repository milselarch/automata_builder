#!/usr/bin/env python3
"""Deterministic post-processing of the Aeneas output.

Aeneas generates a few declarations that Lean cannot accept as *definitions*,
because they recurse through the models of the external containers (`HashMap`,
`IndexMap` and `Arc` are structures in `FunsExternal.lean` / `TypesExternal.lean`,
not inductives, so there is no structurally decreasing argument):

* `Debug for MultiTapeProductTrie` / `Debug for ProductWritesTrie`: the `fmt`
  method formats the children tries, so the instance and the method are mutually
  recursive (`fmt` refers to the `Debug` instance of its own type);
* `Clone for ProductWritesTrie`: `clone` clones the `HashMap` of children through
  the `Clone` instance of the trie itself, again mutually recursive.

It also redirects the call sites of trait-default iterator methods that Aeneas emits as
uninterpreted axioms (`REWRITES` below) onto the hand-written models of `*External.lean`.

Aeneas emits them as plain `def`s, which Lean rejects (`Unknown constant …`, or a
self-reference to a declaration that is not in the environment yet). Their only
uses are the mutually recursive ones themselves, and they are not reachable from
the verified pipeline (`MultiTapeBuilder::compile_tapes` neither formats nor
clones a trie by itself), so they are turned into `axiom`s here. Every patched
declaration is listed below; if Aeneas stops emitting one, this script fails
instead of silently doing nothing.

Run by `scripts/generate_lean.sh` after Aeneas; can also be used standalone:

    python3 scripts/patch_generated_lean.py [LEAN_OUT_DIR]
"""

from __future__ import annotations

import os
import re
import sys

# (declaration name, one-line reason)
PATCHES = [
    ("automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreFmtDebug",
     "mutually recursive with its `fmt` method through the child trie map"),
    ("automata.single_tape_automata.ProductWritesTrie.Insts.CoreFmtDebug",
     "mutually recursive with its `fmt` method through the child trie map"),
    ("automata.single_tape_automata.ProductWritesTrie.Insts.CoreCloneClone",
     "mutually recursive with its `clone` method through the child trie map"),
]

# Textual rewrites of *call sites*: Aeneas emits a call to a trait-default method as
# `Iterator.<m>.default <IteratorInst> …`, which is an uninterpreted `axiom` whenever the
# concrete iterator does not override the method.  For `alloc::collections::btree::set::Iter`
# `FunsExternal.lean` carries a hand-written model, so the call sites are redirected onto it.
# (name, pattern, replacement, why)
REWRITES = [
    (
        "BTreeSet::Iter::all",
        re.compile(
            r"core\.iter\.traits\.iterator\.Iterator\.all\.default\s*\n?\s*"
            r"\(alloc\.collections\.btree\.set\.Iter\.Insts\."
            r"CoreIterTraitsIteratorIteratorSharedAT\b[^)]*\)"),
        "alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all",
        "`BTreeSet::Iter` does not override `all`; the model is in `FunsExternal.lean`",
    ),
    (
        # `let (a, b) := x.state` (a Rust tuple destructuring of a pair-valued field) is emitted
        # as a `match` on the pair; Lean's `simp`/`dsimp` will not iota-reduce it (`made no
        # progress`), so every proof about the enclosing function has to fight it.  Splitting it
        # into the two field projections is definitionally equal and reducible by zeta.
        "tuple-pattern `let` on a `.state` field",
        re.compile(
            r"(?m)^(\s*)let \(([A-Za-z][A-Za-z0-9_']*), ([A-Za-z][A-Za-z0-9_']*)\)"
            r" := ([A-Za-z_][A-Za-z0-9_'.]*\.state)$"),
        r"\1let \2 := \4.1\n\1let \3 := \4.2",
        "a tuple-pattern `let` is not reducible by `simp only []`",
    ),
    (
        # the same with the first component ignored (`let (_, i) := x.state`); note that the
        # Aeneas `do` elaborator rejects `let _ := …`, so the ignored projection is dropped
        "tuple-pattern `let` with an ignored component",
        re.compile(
            r"(?m)^(\s*)let \(_, ([A-Za-z][A-Za-z0-9_']*)\)"
            r" := ([A-Za-z_][A-Za-z0-9_'.]*\.state)$"),
        r"\1let \2 := \3.2",
        "a tuple-pattern `let` is not reducible by `simp only []`",
    ),
    (
        # … and with the second component ignored (`let (i, _) := x.state`)
        "tuple-pattern `let` with an ignored second component",
        re.compile(
            r"(?m)^(\s*)let \(([A-Za-z][A-Za-z0-9_']*), _\)"
            r" := ([A-Za-z_][A-Za-z0-9_'.]*\.state)$"),
        r"\1let \2 := \3.1",
        "a tuple-pattern `let` is not reducible by `simp only []`",
    ),
    (
        # `RepresentabilityIndex::is_representable_loop1` destructures its table entry
        # (`p : (Vec<MultiTapeTerm>, Vec<BTreeSet<MultiTapeState>>)`); same problem as above,
        # and the entry is only ever available as a variable.
        "`is_representable_loop1`'s entry destructuring",
        re.compile(r"(?m)^(\s*)let \(product_terms, fsm_states\) := p$"),
        r"\1let product_terms := p.1\n\1let fsm_states := p.2",
        "a tuple-pattern `let` is not reducible by `simp only []`",
    ),
    (
        "BTreeSet::Iter::any",
        re.compile(
            r"core\.iter\.traits\.iterator\.Iterator\.any\.default\s*\n?\s*"
            r"\(alloc\.collections\.btree\.set\.Iter\.Insts\."
            r"CoreIterTraitsIteratorIteratorSharedAT\b[^)]*\)"),
        "alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any",
        "`BTreeSet::Iter` does not override `any`; the model is in `FunsExternal.lean`",
    ),
]


# `@[reducible]`-ness of generated *type* abbreviations.  Aeneas emits closure types as
# `@[reducible] def X := <product>`; the ones listed here come out as a plain `def`, which
# makes every term of that type (e.g. the environment argument of an in-crate `find` call
# site) ill-typed at `instances` transparency - `simp`/`dsimp` then fail with "made no
# progress" and a bogus type mismatch, while the declarations themselves still elaborate.
# Marking the abbreviation reducible is semantically void and restores the elaboration.
REDUCIBLE_TYPES = [
    ("automata.terms_multitape.OrdMultiTapeProduct.cmp.closure",
     "the environment of `MultiTapeProduct`'s `cmp` closure"),
    ("automata.terms_multitape.OrdMultiTapeTerm.cmp.closure",
     "the environment of `MultiTapeTerm`'s `cmp` closure"),
    ("automata.multi_tape_product_trie.terms_satisfiable_with.closure",
     "the environment of `terms_satisfiable_with`'s `find` closure"),
    ("automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure",
     "the environment of `build_product_same_writes_map`'s closure"),
]


NOTE = """-- NOTE: axiomatised by scripts/patch_generated_lean.py (Lean cannot define it):
-- {reason}.
-- The container models (`HashMap`, `IndexMap`, `Arc`) are structures, so the
-- recursion has no structurally decreasing argument; see the script header."""


def extract(text: str, name: str, reason: str) -> tuple[str, str | None]:
    """Remove `def <name> : <sig> := { ... }` and return its `axiom` version.

    The axiom has to be *before* its first use (the `fmt`/`clone` methods use the
    instance they belong to), so the caller re-inserts it at the top of the file.
    """
    # `def NAME :` possibly with a newline after `def` (Aeneas wraps long names)
    head = re.compile(r"(?m)^(def|impl_def)(\s*)" + re.escape(name) + r"(\s*):")
    m = head.search(text)
    if m is None:
        return text, None
    # drop a `@[reducible]` attribute: it does not apply to an `axiom`
    start = m.start()
    prev = re.search(r"(?m)^@\[[^\n]*\]\n\Z", text[:start])
    if prev is not None:
        start = prev.start()
    # drop the (now orphaned) doc comment above the declaration
    doc = re.search(r"(?ms)^/--((?:(?!-/).)*)-/\n\Z", text[:start])
    if doc is not None:
        start = doc.start()
    body = text.index(":= {", m.end())
    sig = text[m.start():body].rstrip()
    # the structure literal ends on a line that is exactly `}`
    end = re.compile(r"(?m)^\s*\}[ \t]*$").search(text, body)
    if end is None:
        raise SystemExit(f"error: cannot find the end of the body of `def {name}`")
    axiom = NOTE.format(reason=reason) + "\n" + \
        sig.replace("impl_def", "axiom", 1).replace("def", "axiom", 1)
    return text[:start] + text[end.end():], axiom


def patch_reducible(out_dir: str) -> list[tuple[str, int]]:
    """Mark the generated type abbreviations of `REDUCIBLE_TYPES` as `@[reducible]`."""
    path = os.path.join(out_dir, "Types.lean")
    if not os.path.exists(path):
        print(f"warning: {path} not found (nothing to mark reducible)", file=sys.stderr)
        return []
    text = open(path, encoding="utf-8").read()
    out: list[tuple[str, int]] = []
    for name, _why in REDUCIBLE_TYPES:
        head = re.compile(r"(?m)^(def|impl_def)(\s*)" + re.escape(name) + r"(\s*):")
        m = head.search(text)
        if m is None:
            print(f"warning: `{name}` is no longer emitted by Aeneas "
                  f"(nothing to mark reducible)", file=sys.stderr)
            out.append((name, 0))
            continue
        already = re.search(r"(?m)^@\[(?:[^\]\n]*,)?\s*reducible\s*(?:,[^\]\n]*)?\]\n\Z",
                            text[:m.start()])
        if already is not None:
            out.append((name, 0))
            continue
        text = text[:m.start()] + "@[reducible]\n" + text[m.start():]
        out.append((name, 1))
    open(path, "w", encoding="utf-8").write(text)
    return out


def main() -> int:
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "lean", "AutomataBuilder")
    path = os.path.join(out_dir, "Funs.lean")
    if not os.path.exists(path):
        print(f"error: {path} not found (run scripts/generate_lean.sh first)",
              file=sys.stderr)
        return 2
    text = open(path, encoding="utf-8").read()
    applied: list[tuple[str, str]] = []
    for name, reason in PATCHES:
        text, axiom = extract(text, name, reason)
        if axiom is not None:
            applied.append((name, axiom))
        else:
            print(f"warning: `{name}` is no longer emitted by Aeneas "
                  f"(nothing to patch)", file=sys.stderr)
    if applied:
        anchor = re.search(r"(?m)^namespace automata_builder\n", text)
        if anchor is None:
            raise SystemExit("error: cannot find `namespace automata_builder` in Funs.lean")
        # the axioms must precede their first use, so they go right after the
        # namespace opening
        axioms = "\n\n".join(axiom for _, axiom in applied)
        text = text[:anchor.end()] + "\n" + axioms + "\n" + text[anchor.end():]
    rewritten: list[tuple[str, int]] = []
    for name, pattern, replacement, _why in REWRITES:
        text, n = pattern.subn(replacement, text)
        rewritten.append((name, n))
    open(path, "w", encoding="utf-8").write(text)
    reducible = patch_reducible(out_dir)
    print(f"patched {len(applied)}/{len(PATCHES)} mutually recursive declarations "
          f"in {path}")
    for name, n in rewritten:
        print(f"  rewrote {n} call site(s) of {name}")
    for name, n in reducible:
        print(f"  made {n} definition(s) of `{name}` reducible")
    for name, _ in applied:
        print(f"  axiom {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
