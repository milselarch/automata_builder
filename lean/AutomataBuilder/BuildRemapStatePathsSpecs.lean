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

/-! ## §3 The pure model of the enumeration -/

/-- Boolean equality of states (the model has no `DecidableEq` for them). -/
def mtEqB (a b : MTState) : Bool :=
  decide (a.tape_no = b.tape_no) && decide (a.tape_cell_state = b.tape_cell_state)

theorem mtEqB_iff (a b : MTState) : mtEqB a b = true ↔ a = b := by
  cases a with
  | mk a1 a2 =>
  cases b with
  | mk b1 b2 =>
  simp [mtEqB, Prod.mk.injEq]

/-- Boolean membership in a list of states. -/
def memB (s : MTState) (l : List MTState) : Bool := l.any (mtEqB s)

theorem memB_iff (s : MTState) (l : List MTState) : memB s l = true ↔ s ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons x xs ih => simp [memB, mtEqB_iff, ih]

/-- The whitelisted cell states of a tape. -/
noncomputable def cellStates (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (tn : Std.U16) : List Std.U32 :=
  match lookupBy eqU16 tn mtsm.whitelist.entries with
  | none => []
  | some s => s.elems

/-- Is `s` an allowed extension of `pfx`? For the first tape the whitelist-derived state set
is the constraint, afterwards the previous state's `0`-offset overlaps. -/
noncomputable def allowed (overlaps : automata.tape_overlaps.TapeOverlaps)
    (all_states : MTSSet) (pfx : List MTState) (s : MTState) : Bool :=
  match pfx.getLast? with
  | none => memB s all_states.elems
  | some prev =>
    match lookupBy mtStateBEq prev overlaps.overlaps.entries with
    | none => false
    | some m =>
      match lookupBy eqI64 (0#i64) m.entries with
      | none => false
      | some os => memB s os.elems

/-- The paths generated from the remaining tape numbers `tns` and the prefix `pfx`.

Stated in the *element* style of the code (`flatMap` over the cell states, with an `if` inside),
which is what makes the loop spec of `_build_remap_state_paths_loop` line up syntactically. -/
noncomputable def genList (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (all_states : MTSSet) :
    List Std.U16 → List MTState → List (List MTState)
  | [], pfx => [pfx]
  | tn :: tns, pfx =>
    (cellStates mtsm tn).flatMap (fun cs =>
      if allowed overlaps all_states pfx ⟨tn, cs⟩ then
        genList mtsm overlaps all_states tns (pfx ++ [⟨tn, cs⟩])
      else [])

/-! ## §4 `allowed` against the code's two branches -/

/-- The `path_is_empty` branch of the loop: the state set membership. -/
theorem allowed_empty (overlaps : automata.tape_overlaps.TapeOverlaps)
    (all_states : MTSSet) (s : MTState) :
    allowed overlaps all_states [] s = memB s all_states.elems := rfl

/-- The non-empty branch of the loop: the previous state's overlaps. -/
theorem allowed_cons (overlaps : automata.tape_overlaps.TapeOverlaps)
    (all_states : MTSSet) (pfx : List MTState) (prev s : MTState) :
    allowed overlaps all_states (pfx ++ [prev]) s =
      (match lookupBy mtStateBEq prev overlaps.overlaps.entries with
       | none => false
       | some m =>
         match lookupBy eqI64 (0#i64) m.entries with
         | none => false
         | some os => memB s os.elems) := by
  simp [allowed]

/-- `List.getLast?` of a concatenation with a singleton. -/
theorem getLast?_append_singleton (l : List MTState) (x : MTState) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => simpa using ih

theorem dropLast_append_singleton (l : List MTState) (x : MTState) :
    (l ++ [x]).dropLast = l := List.dropLast_concat

/-! ## §5 The one residual of this layer -/

/-- **Residual**: the value of `TapeOverlaps::get_states_for_tape`.

The code is `BTreeMap::keys` → `Iterator::filter` (keep the keys whose `tape_no` is the
argument) → `Iterator::map` (identity) → `Iterator::collect` into a `BTreeSet`. In
`FunsExternal.lean` / `TypesExternal.lean` the three iterator adaptors are still `axiom`s
(and `Filter`/`Map` are *opaque types*), so this cannot be proved without modelling them
(`Filter::next` is itself a loop). The statement below is deliberately weak — membership,
not the element order — which is exactly what the enumeration proof needs; discharging it is
a self-contained modelling task. -/
def GetStatesForTapeSpec : Prop :=
  ∀ (self : automata.tape_overlaps.TapeOverlaps) (tape_no : Std.U16),
    ∃ s : MTSSet,
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape self tape_no = Result.ok s ∧
      ∀ x : MTState, x ∈ s.elems ↔
        (x.tape_no = tape_no ∧ ∃ v, (x, v) ∈ self.overlaps.entries)

/-! ## §6 `Vec::push`/`Vec::pop` at the values -/

theorem Vec_push_eq {α : Type _} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ Std.Usize.max) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlen : (v.val ++ [x]).length ≤ Std.Usize.max := by simp; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) hlen, ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    rw [dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; omega)]
    simp
  · simp

/-- **`Vec::push` that succeeds appends its argument** (the hypothesis-free form of
`Vec_push_eq`: the capacity condition is derived from the `ok` result rather than assumed). -/
theorem Vec_push_eq_of_ok {α : Type _} {v : alloc.vec.Vec α} {x : α} {v' : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h
    subst h
    simp
  · simp at h

theorem Vec_pop_eq (v : MTStateVec) :
    ∃ (x : Option MTState) (v' : MTStateVec),
      alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (x, v') ∧ v'.val = v.val.dropLast :=
  ⟨_, _, rfl, by simp⟩

theorem Slice_last_eq (v : MTStateVec) :
    core.slice.Slice.last (alloc.vec.Vec.deref v) = Result.ok v.val.getLast? := by
  simp [core.slice.Slice.last, alloc.vec.Vec.deref]

end AutomataBuilder.BuildRemapStatePathsSpecs



