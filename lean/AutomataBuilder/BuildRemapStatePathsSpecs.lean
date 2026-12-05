/-
The specs the `build_remap_state_paths` stack needs.

`build_remap_state_paths` enumerates the state paths of a product: for tape `k` it takes the
whitelisted cell states of that tape (from `MultiTapeStatesMap`), keeps those that are
"allowed" (for the first tape: in the whitelist-derived state set; afterwards: overlapping
the previous state per `TapeOverlaps`), and recurses on the next tape. It is implemented as
a mutually recursive pair (`_build_remap_state_paths` and `_build_remap_state_paths_loop`),
iterating the `BTreeSet` of cell states with a `BTreeSet::Iter`.

This module contains the *pure model* of that enumeration (`MTState.candidates`, `allowed`,
`gen`) and the leaf specs the loop proof walks over:

* `BTreeSet::contains` at the remap's state type (`btreeSet_contains_mtState`),
* `MultiTapeStatesMap::get_ref` (`get_ref_eq`),
* `TapeOverlaps::get_overlaps_for_offset` (`get_overlaps_for_offset_eq`),
* and the one residual of this layer, `GetStatesForTapeSpec`: the value of
  `TapeOverlaps::get_states_for_tape`, which goes through `Iterator::filter`/`map`/`collect`
  (those three are still `axiom`s in `FunsExternal.lean`; see the note at the end of the file).
-/
import AutomataBuilder.VecOrdSpecs
import AutomataBuilder.BTreeEntrySpecs
import AutomataBuilder.MapSpecs
import AutomataBuilder.LoopSpecsProof

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.VecOrdSpecs AutomataBuilder.LoopSpecs

namespace AutomataBuilder.BuildRemapStatePathsSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev MTSSetU32 := alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global
abbrev MTStateVec := alloc.vec.Vec MTState

/-! ## §1 `BTreeSet::contains` at `MultiTapeState` -/

/-- The set membership scan, with the blanket `Borrow` instance and an order that decides
equality: the boolean it returns is `true` exactly on membership. -/
theorem containsGo_blanket {T : Type _} (ord : core.cmp.Ord T)
    (hT : TotalOrd T ord)
    (hc : ∀ a b : T, ord.cmp a b = Result.ok Ordering.eq ↔ a = b)
    (q : T) (l : List T) (b : Bool) :
    alloc.collections.btree.set.BTreeSet._containsGo (core.borrow.Borrow.Blanket T) ord q l
        = Result.ok b ↔ (b = true ↔ q ∈ l) := by
  induction l with
  | nil =>
    simp only [alloc.collections.btree.set.BTreeSet._containsGo, List.not_mem_nil]
    cases b <;> simp
  | cons t rest ih =>
    have hb : (core.borrow.Borrow.Blanket T).borrow t = Result.ok t := rfl
    rw [alloc.collections.btree.set.BTreeSet._containsGo, hb, Aeneas.Std.bind_ok]
    rcases hT t q with ⟨o, ho⟩
    rw [ho]
    cases o with
    | eq =>
      have htq : t = q := (hc t q).mp ho
      subst htq
      simp only [Aeneas.Std.bind_ok, reduceIte]
      cases b <;> simp
    | lt =>
      have hne : ¬ (t = q) := by
        intro he
        rw [he, (hc q q).mpr rfl] at ho
        simp at ho
      simp only [Aeneas.Std.bind_ok, if_neg (by decide : ¬ (Ordering.lt = Ordering.eq))]
      rw [ih]
      cases b <;> simp [hne, Ne.symm hne]
    | gt =>
      have hne : ¬ (t = q) := by
        intro he
        rw [he, (hc q q).mpr rfl] at ho
        simp at ho
      simp only [Aeneas.Std.bind_ok, if_neg (by decide : ¬ (Ordering.gt = Ordering.eq))]
      rw [ih]
      cases b <;> simp [hne, Ne.symm hne]

/-- `BTreeSet::contains` at `MultiTapeState`: the boolean it returns is `true` exactly on
list membership. -/
theorem btreeSet_contains_mtState (s : MTSSet) (q : MTState) (b : Bool) :
    alloc.collections.btree.set.BTreeSet.contains
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket MTState)
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd s q = Result.ok b ↔
      (b = true ↔ q ∈ s.elems) := by
  simp only [alloc.collections.btree.set.BTreeSet.contains]
  exact containsGo_blanket _ mtState_totalOrd (fun a b => mtState_cmp_eq_iff a b) q s.elems b

/-! ## §2 The tape-overlaps lookups -/

/-- `MultiTapeStatesMap::get_ref` is the whitelist lookup. -/
theorem get_ref_eq (self : automata.tape_overlaps.MultiTapeStatesMap) (tn : Std.U16) :
    automata.tape_overlaps.MultiTapeStatesMap.get_ref self tn =
      Result.ok (lookupBy eqU16 tn self.whitelist.entries) := by
  unfold automata.tape_overlaps.MultiTapeStatesMap.get_ref
  exact btree_get_eq _ core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16 self.whitelist tn

/-- `TapeOverlaps::get_overlaps_for_offset`: look the source state up, then the offset. -/
theorem get_overlaps_for_offset_eq (self : automata.tape_overlaps.TapeOverlaps)
    (source_state : MTState) (offset : Std.I64) :
    automata.tape_overlaps.TapeOverlaps.get_overlaps_for_offset self source_state offset =
      Result.ok
        (match lookupBy mtStateBEq source_state self.overlaps.entries with
         | none => none
         | some m => lookupBy eqI64 offset m.entries) := by
  unfold automata.tape_overlaps.TapeOverlaps.get_overlaps_for_offset
  rw [btree_get_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps source_state]
  simp only [Aeneas.Std.bind_ok]
  cases h : lookupBy mtStateBEq source_state self.overlaps.entries with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      Aeneas.Std.bind_ok]
  | some m =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, Aeneas.Std.bind_ok]
    exact btree_get_eq _ _ ContainersAeneas.totalOrd_i64 eqI64 cmpEq_i64 m offset

end AutomataBuilder.BuildRemapStatePathsSpecs
