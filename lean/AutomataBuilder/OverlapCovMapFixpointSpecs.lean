/-
**The `hkeys` fixpoint with the write map as a third ladder component.**

`OverlapCovFixpointSpecs` carries two invariants through `build_overlaps_fsm_loop`: `CovAll` (every
state's relation has its keys *and* its raw row members covered by the query's table `pw`) and
`WfAll`.  Session 117 split the round's coverage residue (`OverlapRoundCovSplitSpecs.covR_round_map`)
so that the round's step needs, beyond `CovR` and `Wf` of its input, one statement about the *map*
the state carries:

    MapAnswersCovered pw st.product_writes_map

("every table the analysis' `ProductWritesMap` answers has all its entries in `pw`").  That
statement does not follow from `CovR` — `CovR` speaks about the *relation* — so it has to be carried
by the loop, and this module is the ladder with it as the third component:

| item | content |
|---|---|
| `MapCovAll pw sts` (§1) | the third invariant, in the removal-stable binding form `OverlapMapPurgeSpecs.CoveredBindings` (every binding's table is covered) |
| `mapCovAll_mono` / `_append` / `_singleton` / `_mem` / `_insert` (§1) | the container layer (`fsm_insert_spec` only grows the list) |
| **`create_optimizations_map`** / **`round_map`** (§2) | **the round's map step**: `create_optimizations` hands on `purge (to_unfrozen …)`, whose bindings are a sub-list of the input's (`OverlapMapPurgeSpecs`) |
| `RoundStepCovMap` / `InvCovMap` / `CounterBoundCovMap` (§3) | the loop's per-state hypothesis (the round succeeds and keeps all three) and the invariant |
| `insertPhase_covMapAll` / **`build_overlaps_fsm_loop_covMapAll`** (§3) | the fixpoint |
| `build_overlaps_fsm_covMapAll` (§4) | the same for `build_overlaps_fsm`; the base case is the seed: `hcov0` (`CovR` of `initial_overlaps`), `hwf0`, and the new `hbc0 : CoveredBindings pw self.prod_to_state_map` |
| `roundStepCovMap_of_residues` (§5) | `RoundStepCovMap` from the round's success alone (`hok`) and `covR_round_map` (s119 discharged `RoundDis`, s120 `RoundRaw`: the round has no residue left) |
| **`hkeys_of_build_overlaps_fsm_map`** (§5) | **the headline**: `hkeys` at the relation `compile_tapes` hands to the combos, with `RoundCov` no longer among the hypotheses |

Why the binding form and not `MapAnswersCovered` itself: `get` answers the *first* `mpBEq`-equal
binding, so "the answer at `p` is covered" is not stable under a deletion (the deleted binding could
be the one `get` would have answered); at the binding level the step is "a deletion drops
bindings", and `OverlapMapPurgeSpecs.mapAnswersCovered` converts back with no key invariant.
-/
import AutomataBuilder.OverlapCovFixpointSpecs
import AutomataBuilder.OverlapRoundCovSplitSpecs
import AutomataBuilder.OverlapMapPurgeSpecs
import AutomataBuilder.OverlapKeyOptimizationsSpecs
import AutomataBuilder.OverlapSeedSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.OverlapCovFixpointSpecs
  (CovR CovAll InvCov covAll_mono covAll_append covAll_singleton covAll_mem
   covAll_insert fsm_merge_content keysCovered_fsm_merge
   keysCovered_create_whitelist_for_offset entriesCovered_of_keysCovered)
open AutomataBuilder.OverlapRoundCovSplitSpecs (covR_round_map)
open AutomataBuilder.OverlapMapPurgeSpecs (CoveredBindings mapAnswersCovered
  purge_bindingsCovered to_unfrozen_bindings)
open AutomataBuilder.OffZeroAccFixpointSpecs (WfAll wfAll_mono wfAll_append wfAll_singleton
  wfAll_mem wfAll_insert round_peel)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OverlapKeySourceSpecs (PWMap KeysCovered)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)

namespace AutomataBuilder.OverlapCovMapFixpointSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global


/-! ## §1 The third invariant

`MapCovAll` is `CovAll`'s shape at the map: every state of the list carries a write map all of whose
bindings' tables are covered by `pw` (`OverlapMapPurgeSpecs.CoveredBindings`).  That form — and not
`MapAnswersCovered` itself — is what the round's purge preserves. -/

/-- **The loop's third invariant**: every state's write map is covered, binding by binding. -/
def MapCovAll (pw : WriteMap) (sts : List TOFSMState) : Prop :=
  ∀ st ∈ sts, CoveredBindings pw st.product_writes_map

/-- **`MapCovAll` shrinks with the state list**. -/
theorem mapCovAll_mono {pw : WriteMap} {sts sts' : List TOFSMState}
    (hsub : ∀ st, st ∈ sts → st ∈ sts') (h : MapCovAll pw sts') : MapCovAll pw sts :=
  fun st hst => h st (hsub st hst)

/-- **An appended state keeps the invariant**, provided it is itself covered. -/
theorem mapCovAll_append {pw : WriteMap} {sts : List TOFSMState} {st : TOFSMState}
    (h : MapCovAll pw sts) (hst : CoveredBindings pw st.product_writes_map) :
    MapCovAll pw (sts ++ [st]) := by
  intro s hs
  rcases List.mem_append.mp hs with hs' | hs'
  · exact h s hs'
  · rw [List.mem_singleton.mp hs']
    exact hst

/-- **The initial singleton list.** -/
theorem mapCovAll_singleton {pw : WriteMap} {st : TOFSMState}
    (h : CoveredBindings pw st.product_writes_map) : MapCovAll pw [st] := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact h

/-- **The invariant at a member.** -/
theorem mapCovAll_mem {pw : WriteMap} {sts : List TOFSMState} (h : MapCovAll pw sts)
    {st : TOFSMState} (hst : st ∈ sts) : CoveredBindings pw st.product_writes_map :=
  h st hst

/-- **`MapCovAll` survives `insert`** (`fsm_insert_spec`: the list is unchanged or gains the
inserted state at its end). -/
theorem mapCovAll_insert {pw : WriteMap} {fsm : TOFSM} {idx : Std.Usize} {val : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val = Result.ok (r, fsm'))
    (hc : MapCovAll pw fsm.fsm_states.val)
    (hval : CoveredBindings pw val.product_writes_map) :
    MapCovAll pw fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx val r fsm' h
  · rw [hkeep]
    exact hc
  · rw [hpush]
    exact mapCovAll_append hc hval

/-! ## §2 The round's map step

`create_optimizations` ends with `to_unfrozen` (a clone: the same bindings) and
`purge_unsatisfiable_products` (a fold of `ProductToStateMap::shift_remove`: deletions only), and
`transition_overlaps` stores the result in the state it builds
(`TapeOverlapsFSMState.create … val.new_prod_to_state_map`).  `OverlapMapPurgeSpecs` has the
container facts; this section is their two peels. -/

/-- **`create_optimizations` keeps the map component**: the purged map inherits the input's binding
coverage (`OverlapMapPurgeSpecs.purge_bindingsCovered`).  The peel is
`OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written`'s. -/
theorem create_optimizations_map (pw : WriteMap) (st : TOFSMState) (sw : SWMap) (verbose : Bool)
    (val : OptRes)
    (h : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (hbc : CoveredBindings pw st.product_writes_map) :
    CoveredBindings pw val.new_prod_to_state_map := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.create_optimizations at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  have hpo : ppm = st.product_writes_map := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.product_writes_map] at h3
    exact (Result.ok_injective h3).symm
  obtain ⟨all, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ds, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨ds1, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨r0, hr0, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  cases r0 with
  | Ok w =>
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok w)
        = Result.ok (core.ops.control_flow.ControlFlow.Continue w) from rfl] at h13
    obtain ⟨cf, hcf, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
    have hcfv : cf = core.ops.control_flow.ControlFlow.Continue w :=
      (Result.ok_injective hcf).symm
    rw [hcfv] at h14
    simp only [] at h14
    obtain ⟨ptsm, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    obtain ⟨attrm, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
    obtain ⟨p1, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨r1, ptsm1⟩ := p1
    simp only [Aeneas.Std.uncurry_apply_pair] at h20
    revert h20
    cases r1 with
    | Ok r1v =>
      intro h20
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok r1v)
          = Result.ok (core.ops.control_flow.ControlFlow.Continue r1v) from rfl] at h20
      obtain ⟨cf1, hcf1, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
      have hcf1v : cf1 = core.ops.control_flow.ControlFlow.Continue r1v :=
        (Result.ok_injective hcf1).symm
      rw [hcf1v] at h21
      simp only [] at h21
      have hval : val = ({ disappeared_states := ds1, new_prod_to_state_map := ptsm1, whitelist_overlaps := w } : OptRes) := by
        split at h21
        · obtain ⟨it, _, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
          obtain ⟨u, _, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h22
          exact (core.result.Result.Ok.injEq _ _).mp (Result.ok_injective h23).symm
        · exact (core.result.Result.Ok.injEq _ _).mp (Result.ok_injective h21).symm
      rw [hval]
      rw [← hpo] at hbc
      exact purge_bindingsCovered h15 h19 hbc
    | Err e1 =>
      intro h20
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e1)
          = Result.ok (core.ops.control_flow.ControlFlow.Break
            (core.result.Result.Err e1)) from rfl] at h20
      obtain ⟨cf1, hcf1, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
      have hcf1v : cf1 = core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err e1) := (Result.ok_injective hcf1).symm
      rw [hcf1v] at h21
      simp only [] at h21
      obtain ⟨v, _, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
      simp at h22
  | Err e =>
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e)
        = Result.ok (core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err e)) from rfl] at h13
    obtain ⟨cf, hcf, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
    have hcfv : cf = core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err e) := (Result.ok_injective hcf).symm
    rw [hcfv] at h14
    simp only [] at h14
    obtain ⟨v, _, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    simp at h15

/-- **One round keeps the map component**: the state `transition_overlaps` builds stores
`val.new_prod_to_state_map` (`TapeOverlapsFSMState.create`), and `create_optimizations_map` covers
it.  The peel is `OverlapRoundReverseSpecs.mentioned_transitionOverlaps_rev`'s. -/
theorem round_map (pw : WriteMap) (self : MTB) (verbose : Bool) {st tof : TOFSMState}
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hbc : CoveredBindings pw st.product_writes_map) :
    CoveredBindings pw tof.product_writes_map := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hsw' : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw := hsw
  have hco' : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val) := hco
  have hswv : swv = sw := by
    rw [hsw'] at h14
    exact (Result.ok_injective h14).symm
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hswv, hco'] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof' : tof = tof' := by
    simpa using (Result.ok_injective h33).symm
  -- the state's map is the optimizer's
  have hval : CoveredBindings pw val.new_prod_to_state_map :=
    create_optimizations_map pw st sw verbose val hco hbc
  have hbind : AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings tof.product_writes_map
      = AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings val.new_prod_to_state_map := by
    rw [htof']
    simp only [AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings,
      AutomataBuilder.OverlapKeyAssemblySpecs.create_prod_map ov3 nrip1
        val.new_prod_to_state_map tof' h32]
  unfold CoveredBindings at *
  rw [hbind]
  exact hval

/-! ## §3 The fixpoint

The three-component form of `OverlapCovFixpointSpecs` §3 (the template is
`OffZeroAccFixpointI0Specs` §2, which carries `XAll`, `WfAll` and `IAll`). -/

/-- **The loop's per-state hypothesis, with all three steps.**  Every round succeeds and keeps `Wf`
(`TapeOverlapsWfWhitelistSpecs.round_wf`), `CovR` (given `Wf` and the map component —
`OverlapRoundCovSplitSpecs.covR_round_map`, which has no residue left since session 120) and the map
component (given the input's, §2). -/
def RoundStepCovMap (pw : WriteMap) (self : MTB) (verbose : Bool) : Prop :=
  ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
    automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self prev verbose
        = Result.ok (core.result.Result.Ok val) ∧
      (Wf prev.tape_overlaps → Wf val.tape_overlaps) ∧
      (Wf prev.tape_overlaps → CovR pw prev.tape_overlaps →
        CoveredBindings pw prev.product_writes_map → CovR pw val.tape_overlaps) ∧
      (CoveredBindings pw prev.product_writes_map → CoveredBindings pw val.product_writes_map)

/-- The loop's invariant: the index points at a state, and every state of the list is covered
(`CovAll`), well-formed (`WfAll`) and map-covered (`MapCovAll`). -/
def InvCovMap (pw : WriteMap) (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
    CovAll pw fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val ∧ MapCovAll pw fsm.fsm_states.val

/-- **`InvCovMap` forgets the map half** — `hins`/`hsucc` are stated at `InvCov`. -/
theorem invCov_of_invCovMap {pw : WriteMap} {fsm : TOFSM} {prev_idx : Std.Usize}
    (h : InvCovMap pw fsm prev_idx) : InvCov pw fsm prev_idx := by
  obtain ⟨prev, hget, hc, hw, -⟩ := h
  exact ⟨prev, hget, hc, hw⟩

/-- The run-level termination bound, at `InvCovMap` (`OverlapCovFixpointSpecs.CounterBoundCov`'s
shape). -/
def CounterBoundCovMap (pw : WriteMap) : Prop :=
  ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
    InvCovMap pw fsm prev_idx → round_no.val + 1 ≤ Std.Usize.max

/-- **`CovAll`, `WfAll` and `MapCovAll` survive `insert`** (the triple form of
`insertPhase_covAll`). -/
theorem insertPhase_covMapAll
    (pw : WriteMap)
    (f : TOFSM → Std.Usize → Std.Usize → Result (core.result.Result TOFSM CTErr))
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (val : TOFSMState)
    (hvalc : CovR pw val.tape_overlaps) (hvalw : Wf val.tape_overlaps)
    (hvalb : CoveredBindings pw val.product_writes_map)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hinv : InvCovMap pw fsm prev_idx)
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize), InvCovMap pw fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧
            MapCovAll pw fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
        CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧
          MapCovAll pw fsm'.fsm_states.val) := by
  obtain ⟨prev, hget, hcovall, hwall, hball⟩ := hinv
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues: the index has to be in range
    rename_i hupd
    have hnext : InvCovMap pw fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · refine ⟨val, ?_, ?_, ?_, ?_⟩
        · rw [hpush, hni]; simp
        · rw [hpush]; exact covAll_append hcovall hvalc
        · rw [hpush]; exact wfAll_append hwall hvalw
        · rw [hpush]; exact mapCovAll_append hball hvalb
      · rcases hkeepcase with hfalse | ⟨i0, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i0 hfind
          refine ⟨st, ?_, ?_, ?_, ?_⟩
          · rw [hframe, hni]; exact hst
          · rw [hframe]; exact hcovall
          · rw [hframe]; exact hwall
          · rw [hframe]; exact hball
    exact hf fsm1 ni rn1 hnext
  · -- the loop stops with the list `insert` left
    rename_i hupd
    have hc1 : CovAll pw fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hcovall
    have hw1 : WfAll fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hwall
    have hb1 : MapCovAll pw fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hball
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact ⟨hc1, hw1, hb1⟩

/-- **The fixpoint's three invariants.**  From `InvCovMap` at the start, every `Ok` result's state
list satisfies `CovAll`, `WfAll` and `MapCovAll`. -/
theorem build_overlaps_fsm_loop_covMapAll
    (pw : WriteMap)
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool)
    (hround : RoundStepCovMap pw
      { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
        tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
        initial_overlaps := «to» } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      InvCovMap pw fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧
            MapCovAll pw fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    unfold RoundStepCovMap at hround
    rw [hv] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hcovall, hwall, hball⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hstepw, hstepc, hstepb⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hbcprev : CoveredBindings pw prev.product_writes_map :=
      mapCovAll_mem hball hprevmem
    have hcval : CovR pw val.tape_overlaps :=
      hstepc hwfprev (covAll_mem hcovall hprevmem) hbcprev
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    have hbval : CoveredBindings pw val.product_writes_map := hstepb hbcprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invCov_of_invCovMap ⟨prev, hget, hcovall, hwall, hball⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_covMapAll pw f fsm prev_idx rn1 val hcval hwval hbval ni upd fsm1
        ⟨prev, hget, hcovall, hwall, hball⟩ hins1 hpos hf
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
    unfold RoundStepCovMap at hround
    rw [hv'] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hcovall, hwall, hball⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hstepw, hstepc, hstepb⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hbcprev : CoveredBindings pw prev.product_writes_map :=
      mapCovAll_mem hball hprevmem
    have hcval : CovR pw val.tape_overlaps :=
      hstepc hwfprev (covAll_mem hcovall hprevmem) hbcprev
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    have hbval : CoveredBindings pw val.product_writes_map := hstepb hbcprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invCov_of_invCovMap ⟨prev, hget, hcovall, hwall, hball⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_covMapAll pw f fsm prev_idx rn1 val hcval hwval hbval ni upd fsm1
        ⟨prev, hget, hcovall, hwall, hball⟩ hins1 hpos hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)

/-! ## §4 `build_overlaps_fsm`

The prefix is peeled with `OverlapBuildFSMSpecs.build_overlaps_fsm_peel`; the seed state's map is
`pwm0 = to_unfrozen self.prod_to_state_map` (same bindings), and `create` stores it, so the base case
of the map component is `CoveredBindings pw self.prod_to_state_map` — `hbc0`, the seed residue
(`BindingsCoveredStateEqMapSpecs.covered_of_get`'s shape, `hpwm` one layer down). -/

/-- **`CovAll`, `WfAll` and `MapCovAll` for the FSM `build_overlaps_fsm` builds.** -/
theorem build_overlaps_fsm_covMapAll (pw : WriteMap) (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hbc0 : CoveredBindings pw self.prod_to_state_map)
    (hround : RoundStepCovMap pw
      { prod_to_state_map := self.prod_to_state_map,
        prod_priority_map := self.prod_priority_map,
        transitions_group := self.transitions_group,
        tape_nos := self.tape_nos,
        leftmost_extent := self.leftmost_extent,
        rightmost_extent := self.rightmost_extent,
        initial_overlaps := self.initial_overlaps } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw) :
    CovAll pw fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val ∧
      MapCovAll pw fsm.fsm_states.val := by
  obtain ⟨pwm0, k, m, rels, to_, initial, fsm0, huf, hprod, hmap, hcoll, hclone, hcreate, hnew,
    hloop⟩ := AutomataBuilder.OverlapBuildFSMSpecs.build_overlaps_fsm_peel self verbose fsm hres
  have hcovinit : CovR pw initial.tape_overlaps := by
    rw [AutomataBuilder.OverlapKeyAssemblySpecs.create_tape_overlaps to_ rels pwm0 initial hcreate,
      AutomataBuilder.OverlapBuildFSMSpecs.clone_eq self to_ hclone]
    exact hcov0
  have hwfinit : Wf initial.tape_overlaps := by
    rw [AutomataBuilder.OverlapKeyAssemblySpecs.create_tape_overlaps to_ rels pwm0 initial hcreate,
      AutomataBuilder.OverlapBuildFSMSpecs.clone_eq self to_ hclone]
    exact hwf0
  have hbcinit : CoveredBindings pw initial.product_writes_map := by
    have hbind : AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings initial.product_writes_map
        = AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings pwm0 := by
      simp only [AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings,
        AutomataBuilder.OverlapKeyAssemblySpecs.create_prod_map to_ rels pwm0 initial hcreate]
    have hbind2 : AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings pwm0
        = AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings self.prod_to_state_map :=
      to_unfrozen_bindings huf
    unfold CoveredBindings
    rw [hbind, hbind2]
    exact hbc0
  have hst : fsm0.fsm_states.val = [initial] :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
  refine AutomataBuilder.OverlapBuildFSMSpecs.dspec_at_ok
    (build_overlaps_fsm_loop_covMapAll pw self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose hround hpos hins hsucc fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize ?_) hloop fsm rfl
  refine ⟨initial, ?_, ?_, ?_, ?_⟩
  · rw [hst]
    simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
  · rw [hst]
    exact covAll_singleton hcovinit
  · rw [hst]
    exact wfAll_singleton hwfinit
  · rw [hst]
    exact mapCovAll_singleton hbcinit

/-! ## §5 From the round's residues, and the headline

`RoundStepCovMap` from the round's success and the two container facts; then `hkeys` at the relation
`compile_tapes` hands to the combos.  Session 119 discharged the round's `RoundDis` residue
(`OverlapRoundReverseSpecs`'s sharp deletion reverse), session 120 its `RoundRaw` residue
(`OverlapRawInsertionSpecs.rawMember_round_rev` — the insertion phase is the only place a raw member
is added, and it adds exactly its two endpoints), so `roundStepCovMap_of_residues` takes `hok` alone. -/

/-- **`RoundStepCovMap` from the round's success**: `covR_round_map` carries `CovR` across the round
(both halves are theorems now: the deletions cannot mention anything, the insertion adds only its own
two endpoints), `round_wf` keeps `Wf` and §2 keeps the map component. -/
theorem roundStepCovMap_of_residues (pw : WriteMap) (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self prev verbose
        = Result.ok (core.result.Result.Ok val)) :
    RoundStepCovMap pw self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
  refine ⟨val, hval, fun hwf => ?_, fun hwf hin hbc => ?_, fun hbc => ?_⟩
  · exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw
      hco hval hwf
  · exact covR_round_map pw self verbose hval hwf hin (mapAnswersCovered hbc)
  · exact round_map pw self verbose hval hbc

/-- **`hkeys` at the relation `compile_tapes` hands to the combos**: §4's `CovAll`, the merge and
the final projection. -/
theorem keysCovered_of_build_overlaps_fsm_map {pw : WriteMap} {self : MTB} {verbose : Bool}
    {fsm : TOFSM} {r w : TO} {wmap : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hbc0 : CoveredBindings pw self.prod_to_state_map)
    (hround : RoundStepCovMap pw
      { prod_to_state_map := self.prod_to_state_map,
        prod_priority_map := self.prod_priority_map,
        transitions_group := self.transitions_group,
        tape_nos := self.tape_nos,
        leftmost_extent := self.leftmost_extent,
        rightmost_extent := self.rightmost_extent,
        initial_overlaps := self.initial_overlaps } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    KeysCovered pw w :=
  keysCovered_create_whitelist_for_offset hwl
    (keysCovered_fsm_merge hmerge
      (build_overlaps_fsm_covMapAll pw self verbose fsm hres hcov0 hwf0 hbc0 hround hpos hins
        hsucc).1)

/-- **The `hkeys` hypothesis of `SameWritesEndpointCombosSpecs`**, produced from the fixpoint with
the map component carried: the `…_of_compileTapes_overlaps` headlines take exactly this. -/
theorem hkeys_of_build_overlaps_fsm_map {pw : WriteMap} {self : MTB} {verbose : Bool}
    {fsm : TOFSM} {r w : TO} {wmap : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hbc0 : CoveredBindings pw self.prod_to_state_map)
    (hround : RoundStepCovMap pw
      { prod_to_state_map := self.prod_to_state_map,
        prod_priority_map := self.prod_priority_map,
        transitions_group := self.transitions_group,
        tape_nos := self.tape_nos,
        leftmost_extent := self.leftmost_extent,
        rightmost_extent := self.rightmost_extent,
        initial_overlaps := self.initial_overlaps } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    ∀ e ∈ w.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state) :=
  entriesCovered_of_keysCovered
    (keysCovered_of_build_overlaps_fsm_map hres hcov0 hwf0 hbc0 hround hpos hins hsucc hmerge hwl)


/-! ## §6 The seed, discharged

`OverlapSeedSpecs` supplies `hcov0`/`hwf0` for the real construction (`from_parts`), and the map it
carries is the one it was handed, so `hbc0` moves one layer up.  The statements below are the
headlines with those three hypotheses replaced by "`self` is the builder `from_parts` builds" plus
"`pw` covers the void states of the tapes it was handed". -/

/-- **`hkeys` with the seed peeled off**. -/
theorem keysCovered_of_from_parts {pw : WriteMap}
    {psm : automata.product_writes_map.ProductWritesMap}
    {ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState}
    {tg : automata.multi_tape_transition.MultiTapeTransitionsGroup}
    {tape_nos : alloc.vec.Vec Std.U16} {lme rme : Std.I64}
    {self : MTB} {verbose : Bool} {fsm : TOFSM} {r w : TO} {wmap : MTStatesMap}
    (hparts : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self)
    (hv : ∀ t ∈ tape_nos.val, lookupBy eqU16 t pw.entries
      = some automata.rule_generator.VOID_STATE)
    (hbc : CoveredBindings pw psm)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hround : RoundStepCovMap pw
      { prod_to_state_map := self.prod_to_state_map,
        prod_priority_map := self.prod_priority_map,
        transitions_group := self.transitions_group,
        tape_nos := self.tape_nos,
        leftmost_extent := self.leftmost_extent,
        rightmost_extent := self.rightmost_extent,
        initial_overlaps := self.initial_overlaps } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    KeysCovered pw w :=
  keysCovered_of_build_overlaps_fsm_map hres
    (AutomataBuilder.OverlapSeedSpecs.covR_of_from_parts pw psm ppm tg tape_nos lme rme self hv
      hparts)
    (AutomataBuilder.OverlapSeedSpecs.wf_of_from_parts psm ppm tg tape_nos lme rme self hparts)
    (by
      rw [AutomataBuilder.OverlapSeedSpecs.prod_to_state_map_of_from_parts psm ppm tg tape_nos lme
        rme self hparts]
      exact hbc)
    hround hpos hins hsucc hmerge hwl

/-- **`hkeys` with the seed peeled off**, in the `entries` form `SameWritesEndpointCombosSpecs`
consumes. -/
theorem hkeys_of_from_parts {pw : WriteMap}
    {psm : automata.product_writes_map.ProductWritesMap}
    {ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState}
    {tg : automata.multi_tape_transition.MultiTapeTransitionsGroup}
    {tape_nos : alloc.vec.Vec Std.U16} {lme rme : Std.I64}
    {self : MTB} {verbose : Bool} {fsm : TOFSM} {r w : TO} {wmap : MTStatesMap}
    (hparts : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self)
    (hv : ∀ t ∈ tape_nos.val, lookupBy eqU16 t pw.entries
      = some automata.rule_generator.VOID_STATE)
    (hbc : CoveredBindings pw psm)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hround : RoundStepCovMap pw
      { prod_to_state_map := self.prod_to_state_map,
        prod_priority_map := self.prod_priority_map,
        transitions_group := self.transitions_group,
        tape_nos := self.tape_nos,
        leftmost_extent := self.leftmost_extent,
        rightmost_extent := self.rightmost_extent,
        initial_overlaps := self.initial_overlaps } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvCov pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundCovMap pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    ∀ e ∈ w.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state) :=
  entriesCovered_of_keysCovered
    (keysCovered_of_from_parts hparts hv hbc hres hround hpos hins hsucc hmerge hwl)

end AutomataBuilder.OverlapCovMapFixpointSpecs
