/-
`Slice::Iter::position` modelled, and `find_state`'s index/relation lemma (handover item 5 of
session 40, second half).

`OverlapKeepCaseSpecs` reduced the fixpoint's kept case to two container residues; the first
(`OverlapsEqSound`) is a theorem in `BTreeEqSpecs`.  The second, `FindStatesRel`, is about
`TapeOverlapsFSM::find_state`, whose index comes from `Slice::Iter::position` — an **axiom** in
`FunsExternal.lean`.  This module

* models `position` (`positionAux`: run the predicate on the remaining items, counting from `0`,
  stop at the first `true`, advance the iterator past that item) — the same recipe as the
  `anyAux`/`allAux` models of `IteratorSpecs`, and
* proves that a `some k` answer points at an item of the slice for which the predicate answers
  `true`, and then instantiates that at `find_state`, whose closure's predicate is
  `TapeOverlapsFSMState`'s `PartialEq` — sound by `BTreeEqSpecs.overlapsEqSound`.  The result is
  `FindStatesRel`, the residue itself.

| item | content |
|---|---|
| `positionAux_some` | a `some k` answer of the scan points at an accepted item of the list, and the call that accepted it is at the *initial* closure state (the closure does not change) |
| `position_some` | the same at the `Iter` level, `Usize`-valued |
| `findStateClosure_call_mut` | the closure's value: `eq x state`, state unchanged |
| `findStateIndex_spec` | `find_state fsm val = ok (some idx)` ⇒ `fsm.fsm_states.val[idx.val]?` is a state that is `PartialEq`-equal to `val` |
| `findStatesRel` | **`OverlapKeepCaseSpecs.FindStatesRel`**, no longer a residue |

Both statements are **equational** (`position … = ok … → …`), not `∃ …`-form: the predicate is
`TapeOverlapsFSMState`'s `PartialEq`, which returns a `Result` and is therefore not *provably*
total from the model alone — but the equation itself says that the calls it made succeeded, which
is all the argument needs.  (Totality *is* provable (`StateEq` is a chain of total comparisons now
that `BTreeMap::eq`/`BTreeSet::eq` are models), it is simply not needed here.)

The `Usize` conversion in the model truncates modulo `2 ^ 64` (a `UScalar` must be in range); the
index is `< (it.slice.val.drop it.i).length ≤ fsm.fsm_states.val.length ≤ Usize.max < 2 ^ 64`
(`Vec.property`), so the truncation never fires.  That is the one place where the model's
arithmetic differs from Rust's, and it is discharged by `Vec.property`, not assumed.
-/
import AutomataBuilder.BTreeEqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.IterPositionSpecs

abbrev AuxName :=
  @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.positionAux

abbrev PosName :=
  @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position

abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM

noncomputable abbrev StateEq : TOFSMState → TOFSMState → Result Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.eq

noncomputable abbrev FindClosure := automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state.closure

noncomputable abbrev FindFnMut : core.ops.function.FnMut FindClosure TOFSMState Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state.closure.Insts.CoreOpsFunctionFnMutTupleShared0TapeOverlapsFSMStateBool

/-! ## §1 The scan -/

/-- **`positionAux`'s `some k` answer points at an accepted item.**  `n` is the counter's starting
value, so the answer is the item at `l[k - n]` (which exists), and the closure call that accepted
it was made at the *initial* closure state `f` (the model only uses `hpres` to see that the state
is threaded unchanged). -/
theorem positionAux_some {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (hpres : ∀ (f : F) (x : T) (b : Bool) (f' : F),
      inst.call_mut f x = Result.ok (b, f') → f' = f) :
    ∀ (l : List T) (f : F) (n k : Nat) (f' : F) (c : Nat),
      AuxName inst l f n = Result.ok (some k, f', c) →
      n ≤ k ∧ ∃ x : T, l[k - n]? = some x ∧
        ∃ g : F, inst.call_mut f x = Result.ok (true, g) := by
  intro l
  induction l with
  | nil =>
    intro f n k f' c h
    simp only [AuxName,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.positionAux] at h
    exact absurd h (by simp)
  | cons x xs ih =>
    intro f n k f' c h
    simp only [AuxName,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.positionAux] at h
    obtain ⟨pr, hpr, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b, f₁⟩ := pr
    simp only at hpr h
    cases b with
    | true =>
      -- the head is accepted: `k = n`
      rw [if_pos rfl] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨hk, -, -⟩ := h
      subst hk
      have he : f₁ = f := hpres f x true f₁ hpr
      rw [he] at hpr
      exact ⟨le_refl n, x, by simp, f, hpr⟩
    | false =>
      -- the head is rejected: recurse into the tail
      rw [if_neg (by simp)] at h
      obtain ⟨q, hq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨o, g, c0⟩ := q
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, -, hc⟩ := h
      subst ho
      subst hc
      obtain ⟨hn, y, hy, hcall⟩ := ih f₁ (n + 1) k g c0 hq
      refine ⟨by omega, y, ?_, ?_⟩
      · rw [show k - n = (k - (n + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact hy
      · rwa [hpres f x false f₁ hpr] at hcall

/-- **`Iterator::position`'s `some k` answer points into the consumed part of the slice.**  The
`Usize` conversion truncates modulo `2 ^ 64`; the bound keeps the index below that, so the answer
is the index itself. -/
theorem position_some {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (hpres : ∀ (f : F) (x : T) (b : Bool) (f' : F),
      inst.call_mut f x = Result.ok (b, f') → f' = f)
    (it : core.slice.iter.Iter T) (f : F) (k : Std.Usize) (it' : core.slice.iter.Iter T)
    (hbound : (it.slice.val.drop it.i).length < 2 ^ UScalarTy.Usize.numBits)
    (h : PosName inst it f = Result.ok (some k, it')) :
    ∃ x : T, it.slice.val[it.i + k.val]? = some x ∧
      ∃ g : F, inst.call_mut f x = Result.ok (true, g) := by
  simp only [PosName,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position] at h
  obtain ⟨pr, hpr, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨o, f', c⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨ho, -, -⟩ := h
  cases o with
  | none => simp at ho
  | some n =>
    simp only [Option.map_some, Option.some.injEq] at ho
    -- the scan answered `some n`; `n` is the offset inside the remaining items
    obtain ⟨-, x, hx, hcall⟩ :=
      positionAux_some inst hpres (it.slice.val.drop it.i) f 0 n f' c hpr
    have hlt : n % 2 ^ UScalarTy.Usize.numBits < 2 ^ UScalarTy.Usize.numBits :=
      Nat.mod_lt _ (pow_pos (by decide) _)
    have hnlt : n < 2 ^ UScalarTy.Usize.numBits := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hx
      simp at hx
    refine ⟨x, ?_, hcall⟩
    have hval : k.val = n % 2 ^ UScalarTy.Usize.numBits := by
      rw [← ho, UScalar.ofNatCore_val_eq]
    rw [hval, Nat.mod_eq_of_lt hnlt]
    simp only [Nat.sub_zero] at hx
    rw [← List.getElem?_drop]
    exact hx

/-! ## §2 `find_state` -/

/-- The closure `find_state` hands to `position` **is** the query state, and comparing it with an
item is `TapeOverlapsFSMState`'s `PartialEq`. -/
theorem findStateClosure_call_mut (c : FindClosure) (x : TOFSMState) :
    FindFnMut.call_mut c x = Aeneas.Std.bind (StateEq x c) (fun b => Result.ok (b, c)) := rfl

/-- `find_state`'s closure does not change when it is called: it is the query state, and the
`PartialEq` runs on it without touching it. -/
theorem findState_pres (f : FindClosure) (x : TOFSMState) (b : Bool) (f' : FindClosure)
    (h : FindFnMut.call_mut f x = Result.ok (b, f')) : f' = f := by
  rw [findStateClosure_call_mut] at h
  obtain ⟨v, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- **`find_state`'s index points at a state with the query's relation.**  `position` gives an
item of `fsm_states` that is `PartialEq`-equal to the query, and the state `PartialEq` is sound
(`BTreeEqSpecs.overlapsEqSound` through `sameRel_of_stateEq`). -/
theorem findStateIndex_spec (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val
      = Result.ok (some idx)) :
    ∃ st : TOFSMState, fsm.fsm_states.val[idx.val]? = some st ∧
      AutomataBuilder.OverlapKeepCaseSpecs.SameRel st val := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state at h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨it0, hpos, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨o, it'⟩ := it0
  simp at h
  subst h
  -- the iterator `Slice::iter` builds starts at `0` and holds the vector's elements
  have hs' : s = { slice := alloc.vec.Vec.deref fsm.fsm_states, i := 0 } := by
    rw [core.slice.Slice.iter, Result.ok.injEq] at hs
    exact hs.symm
  subst hs'
  obtain ⟨x, hx, g, hcall⟩ := position_some FindFnMut findState_pres
    { slice := alloc.vec.Vec.deref fsm.fsm_states, i := 0 } val idx it'
    (by
      have hp : fsm.fsm_states.val.length ≤ Std.Usize.max := alloc.vec.Vec.property fsm.fsm_states
      simp only [alloc.vec.Vec.deref, List.drop_zero, alloc.vec.Vec.val]
      scalar_tac)
    hpos
  -- the state comparison at the index answered `true`
  rw [findStateClosure_call_mut] at hcall
  obtain ⟨v, hv, hcall⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hcall
  simp only [Result.ok.injEq, Prod.mk.injEq] at hcall
  have heq : StateEq x val = Result.ok true := by
    rw [hcall.1] at hv
    exact hv
  refine ⟨x, ?_, AutomataBuilder.OverlapKeepCaseSpecs.sameRel_of_stateEq
    AutomataBuilder.BTreeEqSpecs.overlapsEqSound x val heq⟩
  simpa [alloc.vec.Vec.deref] using hx

/-- **Residue 2 of `OverlapKeepCaseSpecs`, proved.** -/
theorem findStatesRel (fsm : TOFSM) (val : TOFSMState) :
    AutomataBuilder.OverlapKeepCaseSpecs.FindStatesRel fsm val := by
  intro idx h
  obtain ⟨st, hst, hrel⟩ := findStateIndex_spec fsm val idx h
  exact ⟨st, hst, hrel⟩

end AutomataBuilder.IterPositionSpecs
