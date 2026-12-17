/-
`BuildTransitionsStepFactsSpecs.WriteTableAgrees` for a **one-binding write table** — the shape
every `ProductWritesMap` binding actually has (handover `claim2_session87`, gap 1).

`ProductToStateMapContentsSpecs.ptsm_insert_contents` says a successful
`ProductToStateMap::insert self product tn cs` gives the product's binding the write map it had
(the empty one, when the product is new) with the single pair `(tn, cs)` added.  In the trie that
`reverse_state_eq_map` builds, each product is inserted once, with its own automaton output state
(`MultiTapeProduct`'s `multi_tape_output`, a single `MultiTapeState`: one `(tape_no, cell_state)`
pair) — so a binding's table is a *singleton*, and the model's `P.writes` is the matching
singleton list.

This module records the value-level half of that: for such a table and such `writes`, the table
agreement `WriteTableAgrees` holds outright, i.e. the residue reduces to the *instantiation*

    pw.entries = [(tn, cs)]   and   P.writes = [(tn.val, cs.val)]

which the caller reads off `reverse_state_eq_map`'s inserts (the "caller's side" of gap 1); the
first hypothesis is `ProductToStateMapContentsSpecs.ptsm_insert_lookup_fresh`, and the second is an
instantiation hypothesis of the same kind as `htapes` (`writes` is a *model-side* parameter of
`toMProduct`, the code reads `pw` out of the trie).  Only
`none`-vs-`some` bookkeeping is left here: `lookupBy` on a one-binding list and `writeOf` on a
one-pair list are the same `if`.

| item | content |
|---|---|
| `lookupBy_singleton` | a one-binding table reports its cell at its tape and nothing elsewhere |
| `writeOf_singleton` | a one-pair `writes` is the same `if` |
| `writeTableAgrees_of_singleton` | hence `WriteTableAgrees` at such a binding |
-/
import AutomataBuilder.BuildTransitionsStepFactsSpecs
import AutomataBuilder.ProductToStateMapContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.WriteTableSingletonSpecs

abbrev MState := automata.terms_multitape.MultiTapeState
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-- `eqU16` is equality of the key values — the `true` form. -/
theorem eqU16_true_iff (a b : Std.U16) : eqU16 a b = true ↔ a.val = b.val := by
  rw [AutomataBuilder.MapSpecs.eqU16, decide_eq_true_eq]

/-- `eqU16` is equality of the key values — the `false` form. -/
theorem eqU16_false_iff (a b : Std.U16) : eqU16 a b = false ↔ ¬ a.val = b.val := by
  rw [AutomataBuilder.MapSpecs.eqU16, ← decide_eq_false_iff_not]

/-- **A one-binding table reports its cell at its own tape and nothing at another tape.** -/
theorem lookupBy_singleton (tn tn' : Std.U16) (cs : Std.U32) :
    (lookupBy eqU16 tn' [(tn, cs)]).map (fun w => w.val)
      = (if tn'.val = tn.val then some cs.val else none) := by
  show ((if eqU16 tn tn' then some cs else none)).map (fun w => w.val) = _
  by_cases h : tn'.val = tn.val
  · have he : eqU16 tn tn' = true := (eqU16_true_iff tn tn').mpr (by rw [h])
    rw [ite_eq_left he, ite_eq_left h]
    rfl
  · have he : eqU16 tn tn' = false :=
      (eqU16_false_iff tn tn').mpr (fun hh => h (by rw [hh]))
    rw [ite_eq_right (by rw [he]; simp), ite_eq_right h]
    rfl

/-- **A one-pair `writes` is the same `if`.** -/
theorem writeOf_singleton (tn : TapeNo) (cs : CellState) (tn' : TapeNo) :
    writeOf [(tn, cs)] tn' = (if tn' = tn then some cs else none) := by
  show (if tn = tn' then some cs else none) = (if tn' = tn then some cs else none)
  by_cases h : tn' = tn
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h]

/-- **`WriteTableAgrees` holds at a one-binding write table.**

The product's write table is the single pair `(tn, cs)` — what one successful
`ProductToStateMap::insert` leaves for a new product (`ptsm_insert_contents`) — and its `writes`
is the matching single pair.  Then the code's table read (`lookupBy`, which keeps the path's state
when there is no entry) and the model's `writeOf … |>.getD` agree on every tape. -/
theorem writeTableAgrees_of_singleton {pw : WriteMap} {tn : Std.U16} {cs : Std.U32}
    (hw : pw.entries = [(tn, cs)])
    {P : MProduct} {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {mtsm : MTSM}
    (hwrites : P.writes = [(tn.val, cs.val)]) :
    AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees pw tapes P all_tape_nos
      overlaps ast mtsm := by
  unfold AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees
  intro v hv s hs
  rw [hw, hwrites, lookupBy_singleton, writeOf_singleton]

end AutomataBuilder.WriteTableSingletonSpecs
