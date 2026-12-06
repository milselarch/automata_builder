/-
The code lookup, as a `Pick`.

`SingleTapeAutomata.seek_trie_match` returns the matched single-tape product together
with the output `CellState`; `process_step` then checks the product against the tape
(`product_satisfies`) before writing that state.  This module provides the
corresponding `Pick`-shaped interface

`lookupOf : SingleTapeAutomata → Pick`

by translating the returned `terms.Product` into the model's `SRule`.

**What is faithful and what is not.**  The *input* part is direct: a returned term
`t : Term` has an offset `t.position` and the model rule's path at that offset is the
single-tape configuration `S (p + t.position)`.  The *output* part is not determined
by `SingleTapeAutomata`: `seek_trie_match` returns a `CellState` id, and decoding that
id to a `StatePath` needs the `MultiTapeStatePathRemap` produced by `compile_tapes`
(which is not a field of `SingleTapeAutomata`).  The definition below therefore uses
the only path available in the returned data for the output slot, namely `S p`; the
lemmas below isolate exactly this gap.  Residue 2 (`LookupRefines (lookupOf aut)`) is
stated in `CompileTapesRefinement`; attacking it requires either extending the
interface with the remap or proving the output path equals `S p` in the covered
configurations (it does for the neutral rule, but not for a matching product rule).
-/
import AutomataBuilder.CompileTapesRefinement

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.LookupAbstraction

abbrev Aut := automata.single_tape_automata.SingleTapeAutomata
abbrev Prod := automata.terms.Product

/-- The successful result of `seek_trie_match`, errors and `none` collapsed to `none`. -/
noncomputable def rawLookup (aut : Aut) (p : Std.I64) : Option (Prod × Std.U32) :=
  match (automata.single_tape_automata.SingleTapeAutomata.seek_trie_match aut p).match with
  | Aeneas.Std.MatchResult.ok (core.result.Result.Ok o) => o
  | _ => none

/-- The model rule of a stored single-tape product at scan position `p`, reading the
input paths from `S`.  The output path is `S p` (see the module note: the real output
id needs the remap). -/
def ruleOfProduct (S : SingleTapeConfig) (p : Pos) (pr : Prod × Std.U32) : SRule :=
  { terms := pr.1._terms.val.map (fun t =>
      { offset := t.position.val, path := S (p + t.position.val) }),
    out := S p }

/-- `seek_trie_match` as a `Pick`: only positions representable as `i64` are looked up
(the model's `Pos` is `Int`), and the matched product is translated by `ruleOfProduct`. -/
noncomputable def lookupOf (aut : Aut) : Pick :=
  fun S p =>
    if h : IScalar.cMin IScalarTy.I64 ≤ p ∧ p ≤ IScalar.cMax IScalarTy.I64 then
      (rawLookup aut (Std.I64.ofInt p h)).map (ruleOfProduct S p)
    else none

/-- **The input half of the code lookup, exposed.**  When the trie returns a product at
`p` (and `p` is an `i64`), `lookupOf` returns the rule whose terms are the product's
terms with their paths read from `S`. -/
theorem lookupOf_eq_some {aut : Aut} {S : SingleTapeConfig} {p : Pos}
    (hp : IScalar.cMin IScalarTy.I64 ≤ p ∧ p ≤ IScalar.cMax IScalarTy.I64)
    {pr : Prod × Std.U32}
    (hpr : rawLookup aut (Std.I64.ofInt p hp) = some pr) :
    lookupOf aut S p = some (ruleOfProduct S p pr) := by
  rw [lookupOf, dite_eq_left hp]
  simp only [hpr, Option.map_some]

/-- `lookupOf` returns nothing outside the `i64` range. -/
theorem lookupOf_eq_none_of_outOfRange {aut : Aut} {S : SingleTapeConfig} {p : Pos}
    (hp : ¬ (IScalar.cMin IScalarTy.I64 ≤ p ∧ p ≤ IScalar.cMax IScalarTy.I64)) :
    lookupOf aut S p = none := by
  rw [lookupOf, dite_eq_right hp]

/-- The `Pick`-level statement of residue 2 with the lookup instantiated to the code's
own lookup.  This is `LookupRefines (lookupOf aut)`; it is *not* proved here, and the
module note records the output-path gap that has to be bridged first. -/
def LookupResidue (aut : Aut) (tapes : TapeOrder) (asg : Assignments)
    (products : List MProduct) : Prop :=
  LookupRefines (lookupOf aut) tapes asg products

end AutomataBuilder.LookupAbstraction
