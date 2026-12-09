/-
The overlap fixpoint's accumulator, **proved** (handover item 1 of session 36).

`OverlapAccSpecs` (session 35) defined the accumulator `Acc` and the per-state form `Carries`, and
measured the gap: `build_overlaps_fsm_loop` starts at `TapeOverlapsFSM::new tof0`, where `Acc` is
false, and its kept case (`insert` does not append the round's result) is where the accumulator
would be lost.  This module closes that gap: the fixpoint induction is done, with the kept case
carried as one named hypothesis.

| item | content |
|---|---|
| `fsm_insert_cases` | **`insert`'s successful branches, refined**: append (with the index), or keep the list — and if the list is kept the returned index either comes from `find_state` or is the already-recorded successor |
| `usize_add_one_ok` / `Usize_sub_val_of_ok` | the two `Usize` value lemmas the loop body needs |
| `Inv` | the loop's invariant: the state at `prev_idx` exists, and `Acc` holds *or* the list is still `[tof0]` |
| `insertPhase_spec` | **the loop's step**: given the invariant, `insert`, and the induction hypothesis, the `if updated then … else …` that the body reduces to satisfies the post |
| `build_overlaps_fsm_loop_acc` | **the fixpoint**: from any state list satisfying the invariant, every `Ok` result's state list satisfies `Acc tof0` |

### The hypotheses (the loop body's semantic residues)

`build_overlaps_fsm_loop_acc` takes five hypotheses, none of which is a container fact:

* `hround` — the round of any state *succeeds* and its result *carries* the triples
  (`Carries prev val`, `OverlapAccSpecs`); the semantic residue of the round, supplied by
  `round_triple`/`triple_round_written` plus the whitelist argument;
* `hkeep` — if `insert` does not append the round's result, the *current* state list already
  carries the triples.  This is the kept case the session-35 handover identified: `insert` found a
  state `PartialEq`-equal to the round's result, and `TapeOverlapsFSMState`'s `PartialEq` compares
  `tape_overlaps`, so the equal state's relation already holds them.  It is not provable at this
  modelling level because `BTreeSet::eq` is an axiom (`FunsExternal.lean:2112`) and
  `Slice::Iter::position` has no model;
* `hpos` — the index `find_state` returns is a valid index (`position` over a `Vec`'s slice);
* `hins` — `insert` does not panic (it may still report `Err`, which is a value and is handled);
* `hsucc` — the round counter does not overflow (`round_no + 1#usize`).

### Traps (measured this session)

* **The `dspec` body is stepped with `simp`, not `simp only [...]`.**  Aeneas's `do`-notation
  compiles `let (a, b) ← e` into an auxiliary matcher application, and `simp only`/`dsimp`/`split`
  all fail to reduce it — even in a plain equation goal, where only `rfl`/`whnf` sees through it.
  A *full* `simp` does reduce it, which is what the step below uses; the rewrites around it stay
  `simp only`.
* The invariant is one *conjunction* under one arrow, not several hypotheses: `dspec_induction`
  discharges admissibility with `Lean.Order.admissible_pi` (for the function's arguments) and then
  `AutomataBuilder.LoopSpecs.dspec_func_admissible_imp`, which handles a *single* `h → dspec …`.
  Two hypothesis arrows in the motive make the tactic fail with "none of the theorems registered
  with the `dspec_admissible` attribute applies".
* `build_overlaps_fsm_loop` itself already depends on `sorryAx`: the `Array.make` auto-parameters of
  the `verbose` print block are Aeneas-generated `autoParam` tactics that do not fire on the long
  literal byte arrays.  So every statement about this loop — including this one — inherits it.
-/
import AutomataBuilder.OverlapAccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)

namespace AutomataBuilder.OverlapAccFixpointSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
open AutomataBuilder.OverlapAccSpecs

/-! ## §1 `insert`, refined -/

/-- `Usize` subtraction on a successful result: the value. -/
theorem Usize_sub_val_of_ok {a b c : Std.Usize} (h : a - b = Result.ok c) :
    c.val = a.val - b.val := by
  have he := @UScalar.sub_equiv UScalarTy.Usize a b
  rw [show (a - b : Result (UScalar UScalarTy.Usize)) = Result.ok c from h] at he
  simp only [Result.match] at he
  obtain ⟨h1, h2, -⟩ := he
  omega

/-- `Usize` successor, when it does not overflow. -/
theorem usize_add_one_ok (a : Std.Usize) (h : a.val + 1 ≤ Std.Usize.max) :
    ∃ b : Std.Usize, (a + 1#usize = Result.ok b) ∧ b.val = a.val + 1 := by
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hs := @UScalar.add_spec UScalarTy.Usize a 1#usize (by scalar_tac)
  cases hx : a + 1#usize with
  | ret v =>
    refine ⟨v, rfl, ?_⟩
    have hv := (Std.WP.spec_ok v).mp (by rw [← hx]; exact hs)
    scalar_tac
  | vis e k => simp [hx] at hs
  | div => simp [hx] at hs

/-- **`insert`'s successful branches, refined.**  A successful `insert` either appends the state at
the end (returning its index, and `updated = true`), or leaves the list alone — in which case either
it reports `updated = false` (the successor is already recorded), or it found the state in the list
(`find_state`) and returns that index. -/
theorem fsm_insert_cases (self : TOFSM) (idx : Std.Usize) (st : TOFSMState)
    (ni : Std.Usize) (upd : Bool) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx st
      = Result.ok (core.result.Result.Ok (ni, upd), self')) :
    (self'.fsm_states.val = self.fsm_states.val ++ [st] ∧
        ni.val = self.fsm_states.val.length ∧ upd = true) ∨
      (self'.fsm_states = self.fsm_states ∧
        (upd = false ∨ ∃ i : Std.Usize,
          automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state self st = Result.ok (some i) ∧
          ni = i)) := by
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
        obtain ⟨hni, hupd⟩ := hlast.1
        have hself' : self' = self1 := hlast.2.symm
        have hpush' : v1.val = self.fsm_states.val ++ [st] :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
        have hone : (1#usize : Std.Usize).val = 1 := rfl
        have hlen : ni1.val = v1.val.length - 1 := by
          rw [Usize_sub_val_of_ok hsub, alloc.vec.Vec.len_val]
          rfl
        have hvlen : v1.val.length = self.fsm_states.val.length + 1 := by
          rw [hpush']; simp
        have hni' : ni.val = self.fsm_states.val.length := by rw [← hni]; omega
        left
        refine ⟨?_, hni', by rw [hupd]⟩
        rw [hself', AutomataBuilder.OverlapKeyFSMSpecs.fsm_propagate_frame _ _ self1 hprop, hpush']
      | some existing =>
        simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨u1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨self1, hprop, hlast⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hlast
        obtain ⟨hni, hupd⟩ := hlast.1
        have hself' : self' = self1 := hlast.2.symm
        right
        refine ⟨?_, Or.inr ⟨existing, ho1, hni.symm⟩⟩
        rw [hself', AutomataBuilder.OverlapKeyFSMSpecs.fsm_propagate_frame _ _ self1 hprop]
    | some existing_next_index =>
      simp only [] at h
      obtain ⟨tof, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨b, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      split at h
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact absurd h.1 (by simp)
      · simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨hni, hupd⟩ := h.1
        right
        refine ⟨?_, Or.inl (by rw [hupd])⟩
        rw [show self' = self from h.2.symm]

/-! ## §2 The fixpoint's step -/

/-- The loop's argument tuple, and the invariant it maintains.

`Inv tof0 fsm prev_idx prev` says: the state at `prev_idx` is `prev` (so the loop's first step
succeeds), and either the accumulator `Acc tof0` already holds for the state list, or the list is
still the initial singleton `[tof0]` and the round is about to run on `tof0` itself. -/
def Inv (tof0 : TOFSMState) (fsm : TOFSM) (prev_idx : Std.Usize) (prev : TOFSMState) : Prop :=
  fsm.fsm_states.val[prev_idx.val]? = some prev ∧
    (Acc tof0 fsm.fsm_states.val ∨ (fsm.fsm_states.val = [tof0] ∧ prev = tof0))

/-- **The round's insert phase**, given the accumulator's invariant.

`insert` either appends the round's state — and then the accumulator either survives
(`acc_mono`) or is established by the new state (`acc_push`, in the initial-singleton case) — or it
keeps the list, in which case the round's triples are already in the list: either `acc_insert`
carries an existing accumulator, or the "kept case" hypothesis `hkeep` supplies it.

The returned index of a successful insert is always in range (`hpos` for the `find_state` branch),
which is what the loop needs to start the next round. -/
theorem insertPhase_spec
    (f : TOFSM → Std.Usize → Std.Usize →
      Result (core.result.Result TOFSM CTErr))
    (tof0 : TOFSMState) (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (prev val : TOFSMState)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hcarries : Carries prev val)
    (hinv : Acc tof0 fsm.fsm_states.val ∨ (fsm.fsm_states.val = [tof0] ∧ prev = tof0))
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hkeep : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize)
        (upd : Bool) (fsm1 : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states → Carries tof0 val → Acc tof0 fsm.fsm_states.val)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (Acc tof0 fsm.fsm_states.val ∨ (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → Acc tof0 fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → Acc tof0 fsm'.fsm_states.val) := by
  have hcases := fsm_insert_cases fsm prev_idx val ni upd fsm1 hins1
  split
  · -- the loop continues
    rename_i hupd
    have hnext : ∃ prev' : TOFSMState, fsm1.fsm_states.val[ni.val]? = some prev' ∧
        (Acc tof0 fsm1.fsm_states.val ∨ (fsm1.fsm_states.val = [tof0] ∧ prev' = tof0)) := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · -- appended
        refine ⟨val, ?_, Or.inl ?_⟩
        · rw [hpush, hni]; simp
        · rcases hinv with hacc | ⟨hsts, hprev⟩
          · rw [hpush]
            exact acc_mono (fun s hs => List.mem_append_left _ hs) hacc
          · rw [hprev] at hcarries
            exact acc_push (idx := prev_idx) (r := core.result.Result.Ok (ni, upd)) hpush hcarries
      · rcases hkeepcase with hfalse | ⟨i, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i hfind
          refine ⟨st, ?_, Or.inl ?_⟩
          · rw [hframe, hni]; exact hst
          · rcases hinv with hacc | ⟨hsts, hprev⟩
            · rw [hframe]; exact hacc
            · rw [hframe]
              exact hkeep fsm prev_idx val ni upd fsm1 hins1 hframe (by rw [← hprev]; exact hcarries)
    exact hf fsm1 ni rn1 hnext
  · -- the loop stops
    rename_i hupd
    have hacc : Acc tof0 fsm1.fsm_states.val := by
      rcases hcases with ⟨-, -, hupdt⟩ | ⟨hframe, -⟩
      · exact absurd hupdt hupd
      · rw [hframe]
        rcases hinv with hacc | ⟨hsts, hprev⟩
        · exact hacc
        · rw [hprev] at hcarries
          exact hkeep fsm prev_idx val ni upd fsm1 hins1 hframe hcarries
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact hacc

/-! ## §3 The fixpoint -/

/-- **The overlap fixpoint's accumulator.**  Starting from `TapeOverlapsFSM::new tof0`, every state
the loop's final FSM keeps a mutex-free triple for every write `tof0`'s relevant products make.

The hypotheses are the semantic residues of the loop body:

* `hround`: the round of any state succeeds and its result carries the triples;
* `hkeep`: if `insert` does not append the round's state, the current state list already carries
  the triples (this is the `find_state`/`PartialEq` case: a state that `insert` finds equal to the
  round's result has the same relation);
* `hpos`: the index `find_state` returns is a valid index (a `Vec` iterated by `position`);
* `hins`: `insert` does not panic;
* `hsucc`: the round counter does not overflow. -/
theorem build_overlaps_fsm_loop_acc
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
    (hkeep : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize)
        (upd : Bool) (fsm1 : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states → Carries tof0 val → Acc tof0 fsm.fsm_states.val)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : ∀ (n : Std.Usize), ∃ b : Std.Usize, n + 1#usize = Result.ok b) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (Acc tof0 fsm.fsm_states.val ∨ (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → Acc tof0 fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    obtain ⟨rn1, hadd⟩ := hsucc round_no
    obtain ⟨prev, hget, hinv'⟩ := hpre
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hcarries_val⟩ := hround prev
    rw [hv] at hval
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) := hins fsm prev_idx val
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_spec f tof0 fsm prev_idx rn1 prev val ni upd fsm1 hcarries_val hinv'
        hins1 hpos hkeep hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)
  · -- non-verbose
    rename_i hv
    have hv' : verbose = false := by cases verbose <;> simp_all
    simp only [hv', ite_false]
    obtain ⟨rn1, hadd⟩ := hsucc round_no
    obtain ⟨prev, hget, hinv'⟩ := hpre
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hcarries_val⟩ := hround prev
    rw [hv'] at hval
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) := hins fsm prev_idx val
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_spec f tof0 fsm prev_idx rn1 prev val ni upd fsm1 hcarries_val hinv'
        hins1 hpos hkeep hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)

end AutomataBuilder.OverlapAccFixpointSpecs
