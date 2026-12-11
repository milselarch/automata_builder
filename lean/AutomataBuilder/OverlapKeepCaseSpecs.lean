/-
The fixpoint's kept case, reduced to two container residues (handover item 2 of session 37).

`OverlapAccFixpointSpecs.build_overlaps_fsm_loop_acc` carries five hypotheses; two of them are about
`insert`'s *kept* branch, where the loop does not append the round's state:

* `hpos` — the index `find_state` (`Slice::Iter::position`) returns is a valid index;
* `hkeep` — if `insert` keeps the state list, the list already carries the round's triples.

This module turns both into consequences of **two statements about the two unmodelled container
operations**:

| residue | content | why it is a residue |
|---|---|---|
| `OverlapsEqSound` | `TapeOverlaps`' `PartialEq` is sound: `eq x y = ok true → x = y` | it is `BTreeMap::eq` (`FunsExternal.lean:2008`), an **axiom** |
| `FindStatesRel` | an index `find_state` returns points at a state whose relation is the query's | it is `Slice::Iter::position` (`FunsExternal.lean:932`), an **axiom**, whose closure is the state `PartialEq` |

Everything else in the kept branch is *proved* here:

| item | content |
|---|---|
| `SameRel` / `carries_congr` | "the two states hold the same overlap relation" transfers `Carries` |
| `tapeOverlapsEq_of_stateEq` | **the state `PartialEq` reduces to the relation's** (`TapeOverlapsFSMState::eq` is a *defined* function whose third comparison is `TapeOverlaps::eq`, itself a `BTreeMap::eq`) |
| `stateEq_of_stateNe_false` | `ne` is `neg ∘ eq` (`PartialEq::ne::default`), so `ne x y = ok false` is `eq x y = ok true` |
| `sameRel_of_stateEq` | the state `PartialEq` is sound, *given* `OverlapsEqSound` |
| `fsm_insert_kept_state` | **`insert`'s kept branch, refined**: either `find_state` succeeded (the `position` branch) or the already-recorded successor is a list entry that is `ne`-equal to the round's state |
| `insert_kept_sameRel` | hence the kept list has a state whose relation is the round's — the statement `hkeep` needs |
| `hpos_of_residues` / `hkeep_of_residues` | the two hypotheses of `build_overlaps_fsm_loop_acc`, from the residues |
| `build_overlaps_fsm_loop_acc'` | **the fixpoint with three hypotheses instead of five** |

So the modelling decision the last two handovers deferred is now confined to two `Prop`s: model
`BTreeMap::eq` (one soundness lemma at the `TapeOverlaps` instance) and `position` (one index/relation
lemma), and the fixpoint needs no kept-case hypothesis at all.
-/
import AutomataBuilder.OverlapAccFixpointSpecs
import AutomataBuilder.AddTransitionMapSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OverlapAccSpecs

namespace AutomataBuilder.OverlapKeepCaseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev CTErr := automata.multi_tape_builder.CompileTapesError

noncomputable abbrev StateEq : TOFSMState → TOFSMState → Result Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.eq

noncomputable abbrev StateNe : TOFSMState → TOFSMState → Result Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.ne

noncomputable abbrev OverlapsEq : TO → TO → Result Bool :=
  automata.tape_overlaps.TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq

/-- The two states hold the same overlap relation.  (This is what `TapeOverlapsFSMState`'s
`PartialEq` decides, one comparison among four.) -/
def SameRel (a b : TOFSMState) : Prop := a.tape_overlaps = b.tape_overlaps

/-! ## §1 The two residues -/

/-- **Residue 1: the overlap relation's `PartialEq` is sound.**  `TapeOverlaps::eq` is a
`BTreeMap::eq` call (`Funs.lean`, `TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq`), and
`BTreeMap::eq` is an axiom (`FunsExternal.lean:2008`).  Modelling that axiom (or replacing it with a
sound `_eqGo` scan) is the whole of this residue: nothing else about the kept branch depends on an
unmodelled container. -/
def OverlapsEqSound : Prop :=
  ∀ x y : TO, OverlapsEq x y = Result.ok true → x = y

/-- **Residue 2: the state set's `position` reports a state with the query's relation.**  This is
the `Slice::Iter::position` axiom (`FunsExternal.lean:932`) whose closure compares states by
`TapeOverlapsFSMState`'s `PartialEq`: the index it returns is a state of the visited vector, and
that state is `PartialEq`-equal to the query.  Stated with the relation already transferred
(`SameRel`), which is the form the accumulator consumes. -/
def FindStatesRel (fsm : TOFSM) (val : TOFSMState) : Prop :=
  ∀ idx : Std.Usize,
    automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st : TOFSMState, fsm.fsm_states.val[idx.val]? = some st ∧ SameRel st val

/-! ## §2 The relation, and its transfer -/

/-- **`Carries` only looks at the state's relation**, so it transfers along `SameRel`. -/
theorem carries_congr {ref : TOFSMState} {a b : TOFSMState}
    (h : Carries ref a) (hs : SameRel a b) : Carries ref b := by
  intro p pw tn c hp hsat hget hlook
  obtain ⟨x, off, htri, hmt⟩ := h p pw tn c hp hsat hget hlook
  exact ⟨x, off, by rw [SameRel] at hs; rw [← hs]; exact htri, hmt⟩

/-- **The state `PartialEq` compares the overlap relation.**  `TapeOverlapsFSMState::eq` is a
defined function (three `if`s over `all_states`, `relevant_input_products` and `tape_overlaps`), so a
successful comparison yields `TapeOverlaps::eq` of the two relations. -/
theorem tapeOverlapsEq_of_stateEq (a b : TOFSMState)
    (h : StateEq a b = Result.ok true) :
    OverlapsEq a.tape_overlaps b.tape_overlaps = Result.ok true := by
  simp only [StateEq] at h
  unfold
    automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.eq
    at h
  obtain ⟨b0, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  split at h
  · obtain ⟨b1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    split at h
    · obtain ⟨b2, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      split at h
      · rename_i hb2
        rw [hb2] at h2
        exact h2
      · simp at h
    · simp at h
  · simp at h

/-- **`ne` is `neg ∘ eq`**: a successful `ne … = ok false` is a successful `eq`. -/
theorem stateEq_of_stateNe_false (a b : TOFSMState)
    (h : StateNe a b = Result.ok false) : StateEq a b = Result.ok true := by
  simp only [StateNe, core.cmp.PartialEq.ne.default] at h
  obtain ⟨v, hv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  simp only [Result.ok.injEq] at h
  have hv' : v = true := by
    cases v with
    | true => rfl
    | false => simp at h
  subst hv'
  exact hv

/-- **The state `PartialEq` is sound, given the relation's.** -/
theorem sameRel_of_stateEq (hsound : OverlapsEqSound) (a b : TOFSMState)
    (h : StateEq a b = Result.ok true) : SameRel a b :=
  hsound a.tape_overlaps b.tape_overlaps (tapeOverlapsEq_of_stateEq a b h)

/-! ## §3 `insert`'s kept branch, refined -/

/-- **`insert` keeps the list only in two ways**: either `find_state` found the state (the
`position` branch, no append), or the successor is already recorded and the already-stored successor
is a *list entry* that is `PartialEq`-equal to the round's state (`ne … = ok false`).  The second
case is the `some existing_next_index` branch of the code; both cases leave `fsm_states` alone. -/
theorem fsm_insert_kept_state (self : TOFSM) (idx : Std.Usize) (st : TOFSMState)
    (ni : Std.Usize) (upd : Bool) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx st
      = Result.ok (core.result.Result.Ok (ni, upd), self'))
    (hframe : self'.fsm_states = self.fsm_states) :
    (∃ i : Std.Usize,
        automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state self st = Result.ok (some i)) ∨
      (∃ (i : Std.Usize) (st0 : TOFSMState), self.fsm_states.val[i.val]? = some st0 ∧
        StateNe st0 st = Result.ok false) := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.insert at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    exact absurd h.1 (by simp)
  · obtain ⟨o, ho, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨o1, ho1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases o1 with
      | none =>
        -- the `Vec::push` branch: the list grows, so `hframe` is impossible
        simp only [] at h
        obtain ⟨p, hp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨v, ni0⟩ := p
        obtain ⟨v1, hpush, hp2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hp
        obtain ⟨ni1, hsub, hp3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hp2
        simp only [Result.ok.injEq, Prod.mk.injEq] at hp3
        obtain ⟨hvv, hnn⟩ := hp3
        subst hvv
        subst hnn
        obtain ⟨u, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨self1, hprop, hlast⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hlast
        have hself' : self' = self1 := hlast.2.symm
        have hpush' : v1.val = self.fsm_states.val ++ [st] :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
        have hlist : self'.fsm_states.val = self.fsm_states.val ++ [st] := by
          rw [hself', AutomataBuilder.OverlapKeyFSMSpecs.fsm_propagate_frame _ _ self1 hprop,
            hpush']
        rw [hframe] at hlist
        have hlen := congrArg List.length hlist
        simp at hlen
      | some existing =>
        exact Or.inl ⟨existing, ho1⟩
    | some existing_next_index =>
      simp only [] at h
      obtain ⟨tof, h1, hnd⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨b, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hnd
      simp only [core.cmp.PartialEq.ne.trait_default,
        automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState]
        at h2
      split at h
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact absurd h.1 (by simp)
      · rename_i hb
        have hbf : b = false := by
          cases b with
          | true => exact absurd rfl hb
          | false => rfl
        exact Or.inr ⟨existing_next_index, tof,
          AutomataBuilder.AddTransitionMapSpecs.getElem?_of_vec_index h1,
          by rw [hbf] at h2; exact h2⟩

/-- **The kept list contains a state with the round's relation.**  This is the *content* of
`hkeep`: the residues give it, and the accumulator needs nothing else. -/
theorem insert_kept_sameRel (self : TOFSM) (idx : Std.Usize) (st : TOFSMState)
    (ni : Std.Usize) (upd : Bool) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx st
      = Result.ok (core.result.Result.Ok (ni, upd), self'))
    (hframe : self'.fsm_states = self.fsm_states)
    (hfind : FindStatesRel self st) (hsound : OverlapsEqSound) :
    ∃ st0 : TOFSMState, st0 ∈ self'.fsm_states.val ∧ SameRel st0 st := by
  rcases fsm_insert_kept_state self idx st ni upd self' h hframe with ⟨i, hi⟩ | ⟨i, st0, hst0, hne⟩
  · obtain ⟨st0, hst0, hrel⟩ := hfind i hi
    exact ⟨st0, by rw [hframe]; exact List.mem_of_getElem? hst0, hrel⟩
  · exact ⟨st0, by rw [hframe]; exact List.mem_of_getElem? hst0,
      sameRel_of_stateEq hsound st0 st (stateEq_of_stateNe_false st0 st hne)⟩

/-! ## §4 The fixpoint, with the residues instead of the kept-case hypotheses -/

/-- **`hpos` from `FindStatesRel`.** -/
theorem hpos_of_residues (hfind : ∀ (fsm : TOFSM) (val : TOFSMState), FindStatesRel fsm val) :
    ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st := by
  intro fsm val idx h
  obtain ⟨st, hst, -⟩ := hfind fsm val idx h
  exact ⟨st, hst⟩

/-- **`hkeep` from the residues**: a kept list has a state with the round's relation, so `Carries`
transfers to it and `Acc` follows by `acc_of_carries`. -/
theorem hkeep_of_residues (tof0 : TOFSMState)
    (hfind : ∀ (fsm : TOFSM) (val : TOFSMState), FindStatesRel fsm val)
    (hsound : OverlapsEqSound) :
    ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize) (upd : Bool)
      (fsm1 : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states → Carries tof0 val → Acc tof0 fsm.fsm_states.val := by
  intro fsm idx val ni upd fsm1 hins hframe hcarries
  obtain ⟨st0, hmem, hrel⟩ := insert_kept_sameRel fsm idx val ni upd fsm1 hins hframe
    (hfind fsm val) hsound
  rw [hframe] at hmem
  exact acc_of_carries hmem (carries_congr hcarries hrel.symm)

/-- **The fixpoint, from the two container residues.**  Same statement as
`OverlapAccFixpointSpecs.build_overlaps_fsm_loop_acc`, with `hpos` and `hkeep` replaced by
`FindStatesRel` (`Slice::Iter::position`'s axiom) and `OverlapsEqSound` (`BTreeMap::eq`'s axiom).
The remaining hypotheses are the round's own (`hround`) and the two "no panic" facts (`hins`,
`hsucc`), which are shared by the whole pipeline.  `hsucc` is the run-level termination bound
`OverlapAccFixpointSpecs.CounterBound` (session 47: the old `∀ n, ∃ b, n + 1#usize = Result.ok b`
was false at `n = Usize.max`). -/
theorem build_overlaps_fsm_loop_acc'
    (pwm : automata.product_writes_map.ProductWritesMap)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
      Carries prev val)
    (hfind : ∀ (fsm : TOFSM) (val : TOFSMState), FindStatesRel fsm val)
    (hsound : OverlapsEqSound)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (prev : TOFSMState),
      AutomataBuilder.OverlapAccFixpointSpecs.Inv tof0 fsm idx prev →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : AutomataBuilder.OverlapAccFixpointSpecs.CounterBound tof0) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (Acc tof0 fsm.fsm_states.val ∨ (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → Acc tof0 fsm'.fsm_states.val) :=
  AutomataBuilder.OverlapAccFixpointSpecs.build_overlaps_fsm_loop_acc pwm im mttg v i i1 «to»
    verbose tof0 hround (hkeep_of_residues tof0 hfind hsound) (hpos_of_residues hfind) hins hsucc

end AutomataBuilder.OverlapKeepCaseSpecs
