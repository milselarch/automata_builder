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
| `lookupBy_all_eq` | …and the same for a table all of whose pairs are `(tn, cs)` (non-empty: duplicates of the pair do not matter, `lookupBy` takes the first hit) |
| `writeTableAgrees_of_contents` | hence `WriteTableAgrees` from the trie's two halves: `ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents` (every pair is the output pair of a binding holding an `mpBEq`-equal product) + `…_nonempty` (no table is `[]`), together giving "all pairs are `(out.tape_no, out.tape_cell_state)`" |
| `writeTableAgrees_of_reverse_state_eq_map` | **the residue discharged**: `WriteTableAgrees` at a binding of the map `reverse_state_eq_map` returns, from the two halves + the *uniqueness* of the output state per `mpBEq`-class product + the instantiation `P.writes = [(out.tape_no.val, out.tape_cell_state.val)]` |
-/
import AutomataBuilder.BuildTransitionsStepFactsSpecs
import AutomataBuilder.ProductToStateMapContentsSpecs
import AutomataBuilder.ReverseStateEqMapContentsSpecs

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

/-- **A table whose pairs are all `(tn, cs)` reports `cs` at `tn` and nothing elsewhere** — no
matter how many copies of the pair it holds (`lookupBy` takes the first hit). -/
theorem lookupBy_all_eq (tn : Std.U16) (cs : Std.U32) :
    ∀ (es : List (Std.U16 × Std.U32)), (∀ x ∈ es, x = (tn, cs)) → es ≠ [] →
      ∀ tn' : Std.U16,
        (lookupBy eqU16 tn' es).map (fun w => w.val)
          = (if tn'.val = tn.val then some cs.val else none) := by
  intro es
  induction es with
  | nil => intro _ hne; exact absurd rfl hne
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro hall _
    have hkv := hall (k', v') (List.mem_cons_self ..)
    have hk : k' = tn := by simpa using congrArg Prod.fst hkv
    have hv : v' = cs := by simpa using congrArg Prod.snd hkv
    rw [hk, hv]
    intro tn'
    rw [lookupBy]
    by_cases h : eqU16 tn tn' = true
    · have hval : tn'.val = tn.val := by
        have h1 : tn.val = tn'.val := (eqU16_true_iff tn tn').mp h
        rw [h1]
      rw [ite_eq_left h, ite_eq_left hval]
      rfl
    · have hne' : ¬ (tn'.val = tn.val) := by
        intro hh
        exact h ((eqU16_true_iff tn tn').mpr (by rw [hh]))
      rw [ite_eq_right h, ite_eq_right hne']
      cases rest with
      | nil => rfl
      | cons kv rest2 =>
        rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp) tn',
          ite_eq_right hne']

/-- **`WriteTableAgrees` from the trie's two halves.**

`ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents` says every pair of a binding's table
is `(out.tape_no, out.tape_cell_state)` for a binding whose expression contains an `mpBEq`-equal
product (so a uniqueness hypothesis on the expression collapses them to one pair), and
`…_nonempty` says the table is not `[]`.  Together they put the table in `lookupBy_all_eq`'s shape,
and with the instantiation `P.writes = [(tn.val, cs.val)]` the table agreement follows. -/
theorem writeTableAgrees_of_contents {pw : WriteMap} {tn : Std.U16} {cs : Std.U32}
    (hall : ∀ x ∈ pw.entries, x = (tn, cs)) (hne : pw.entries ≠ [])
    {P : MProduct} {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {mtsm : MTSM}
    (hwrites : P.writes = [(tn.val, cs.val)]) :
    AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees pw tapes P all_tape_nos
      overlaps ast mtsm := by
  unfold AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees
  intro v hv s hs
  rw [hwrites, writeOf_singleton]
  exact lookupBy_all_eq tn cs pw.entries hall hne s.tape_no

/-- **`WriteTableAgrees` for a binding of the map `reverse_state_eq_map` returns.**

The two halves of the fold (`ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents` and
`…_nonempty`) put a binding's table in `lookupBy_all_eq`'s shape, provided the *uniqueness* of the
output state holds: an `mpBEq`-class product is not a member of two different output states'
expressions, so every pair the table holds is the same pair.  Together with the model-side
instantiation `P.writes = [(out.tape_no.val, out.tape_cell_state.val)]` this is exactly the
`WriteTableAgrees` residue of `BuildTransitionsStepFactsSpecs` §7 at such a binding. -/
theorem writeTableAgrees_of_reverse_state_eq_map
    {sem : indexmap.map.IndexMap automata.terms_multitape.MultiTapeState
      automata.terms_multitape.MultiTapeExpression std.hash.random.RandomState}
    {req : Bool} {pwm : automata.product_writes_map.ProductWritesMap}
    (h : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    {p : automata.terms_multitape.MultiTapeProduct}
    {out : automata.terms_multitape.MultiTapeState}
    (huniq : ∀ (out' : automata.terms_multitape.MultiTapeState)
        (expr' : automata.terms_multitape.MultiTapeExpression),
      (out', expr') ∈ sem.entries →
      (∃ q ∈ expr'.products.deref.val, AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true) →
      out' = out)
    {P : MProduct} {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {mtsm : MTSM}
    (hwrites : P.writes = [(out.tape_no.val, out.tape_cell_state.val)])
    {W : WriteMap}
    (hW : lookupBy AutomataBuilder.MTProductOrdSpecs.mpBEq p
      pwm.prod_to_state_map.prod_to_state_map.entries = some W) :
    AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees W tapes P all_tape_nos
      overlaps ast mtsm := by
  have hne : W.entries ≠ [] :=
    AutomataBuilder.ReverseStateEqMapContentsSpecs.reverse_state_eq_map_nonempty sem req pwm h
      p W (by simpa using hW)
  refine writeTableAgrees_of_contents (tn := out.tape_no) (cs := out.tape_cell_state) ?_ hne hwrites
  intro x hx
  obtain ⟨out', expr', hmem, hocc, hx'⟩ :=
    AutomataBuilder.ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents sem req pwm h
      p W (by simpa using hW) x hx
  rw [hx', huniq out' expr' hmem hocc]

end AutomataBuilder.WriteTableSingletonSpecs
