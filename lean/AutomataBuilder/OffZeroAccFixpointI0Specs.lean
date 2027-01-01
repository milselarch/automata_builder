/-
The fixpoint with the **offset-`0` symmetry** invariant (`INV₀`).

`OffZeroAccFixpointSpecs` threads `XTotal` through `build_overlaps_fsm_loop` (§3, `XAll`) and then
`Wf` (§6, `WfAll`).  Session 74 showed that the round preserves a third property, the offset-`0`
symmetry of its relation

    INV₀ R  :  ∀ u v, Triple R u v 0#i64 → Triple R v u 0#i64

from `Wf` and `INV₀` of its *input* alone (`TapeOverlapsTripleChainZeroMirrorSpecs.round_symm0`,
whose whitelist hypothesis is a theorem, `WhitelistZeroSlotsSpecs`).  `INV₀` is what makes the
*mirror* shapes of the insertion phase (B and D at offset `0`) free — at position `0` a chain shape
and its mirror are each other's swap — so a per-round residue that needs a mirror shape (e.g.
`NewPairs`) can take `INV0 st.tape_overlaps` as a hypothesis.  For that to be a hypothesis and not a
residue, `INV₀` has to reach each round's input: it is carried by the loop, as the third half of the
invariant, with `INV0 self.initial_overlaps` (`hi0`) as the initial condition.

| lemma | content |
|---|---|
| `IAll sts` (§1) | the third invariant: every state of the list is offset-`0` symmetric |
| `iAll_mono` / `iAll_append` / `iAll_singleton` / `iAll_mem` / `iAll_insert` (§1) | the container layer (`fsm_insert_spec` only grows the list) |
| `InvXWI` (§2) | the loop's invariant: the index, `XAll`, `WfAll` and `IAll` |
| `RoundStepXWI` (§2) | the loop's per-state hypothesis: the round succeeds and keeps all three |
| `insertPhase_xWfIAll` / **`build_overlaps_fsm_loop_xWfIAll`** (§2) | the fixpoint (the triple form of §3/§6) |
| `build_overlaps_fsm_xWfIAll` (§2) | the same for `build_overlaps_fsm` itself; the base case is the seed: `hx0`/`hwf0` and the new **`hi0 : INV0 self.initial_overlaps`** |
| `offZeroAcc_of_build_overlaps_fsm_wfi0` / `pairClosedX_of_build_overlaps_fsm_wfi0` (§2) | the assembly (§5's shape, with the loop's `RoundStepXWI`) |
| **`roundStepXWI_of_rounds_zero`** (§3) | **`RoundStepXWI` from the round's success + the sharp keep-side residue + `NewPairs`**: the two old halves are `OffZeroAccWhitelistZeroSpecs.roundStepXW_of_rounds_zero`, the third is `round_symm0`.  (The residue-free round chain — `InsOldNewPos0` + the both-new half, with the keep side *proved* from `OffsetZeroEmpty` — is `OffZeroAccNewPairsInsXSpecs.roundStepXWI_of_rounds_pos0`.) |

Only one contract change is needed for the whole chain: the extra initial-condition hypothesis
`hi0` and the extra conjunct of the per-round hypothesis.  `OffsetZeroEmpty` per round is *not* a
new hypothesis — it is `offsetZeroEmpty_createOptimizations` (a content theorem about
`build_whitelist_overlaps`).

`hpos`, `hins` and `hsucc` stay stated at `InvX` (as in §6): `invX_of_invXWI` recovers it from
`InvXWI`, so a caller's existing hypotheses are reused as they are.
-/
import AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs
import AutomataBuilder.OffZeroAccFixpointSpecs
import AutomataBuilder.OffZeroAccWhitelistZeroSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal OffZeroAcc Cohab xTotal_triple
  offZeroAcc_of_xTotal_cohab offZeroTotalX_of_acc pairClosedX_of_merge_xTotal_cohab
  xTotal_of_round WhitelistOk)
open AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs (INV0 round_symm0)
open AutomataBuilder.OffZeroAccFixpointSpecs (XAll WfAll InvX CounterBoundX round_peel NewPairs)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OldPairsKeepWlNeg roundStepXW_of_rounds_zero)

namespace AutomataBuilder.OffZeroAccFixpointI0Specs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps

/-! ## §1 The third invariant's container layer

`IAll`'s lemmas are `XAll`'s (`OffZeroAccFixpointSpecs` §1) with `XTotal` replaced by `INV0`: the
fixpoint only ever grows the state list, so the invariant is carried by monotonicity. -/

/-- **The loop's third invariant**: every state of the FSM's list is offset-`0` symmetric. -/
def IAll (sts : List TOFSMState) : Prop := ∀ st ∈ sts, INV0 st.tape_overlaps

/-- **`IAll` shrinks with the state list**. -/
theorem iAll_mono {sts sts' : List TOFSMState} (hsub : ∀ st, st ∈ sts → st ∈ sts')
    (h : IAll sts') : IAll sts :=
  fun st hst => h st (hsub st hst)

/-- **An appended state keeps the invariant**, provided it is itself symmetric. -/
theorem iAll_append {sts : List TOFSMState} {st : TOFSMState}
    (h : IAll sts) (hst : INV0 st.tape_overlaps) : IAll (sts ++ [st]) := by
  intro s hs
  rcases List.mem_append.mp hs with hs' | hs'
  · exact h s hs'
  · rw [List.mem_singleton.mp hs']
    exact hst

/-- **The initial singleton list**. -/
theorem iAll_singleton {st : TOFSMState} (h : INV0 st.tape_overlaps) : IAll [st] := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact h

/-- **The invariant at a member**. -/
theorem iAll_mem {sts : List TOFSMState} (h : IAll sts) {st : TOFSMState} (hst : st ∈ sts) :
    INV0 st.tape_overlaps :=
  h st hst

/-- **`IAll` survives `insert`** (`fsm_insert_spec`: the list is unchanged or gains the inserted
state at its end). -/
theorem iAll_insert {fsm : TOFSM} {idx : Std.Usize} {val : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val = Result.ok (r, fsm'))
    (hi : IAll fsm.fsm_states.val) (hval : INV0 val.tape_overlaps) :
    IAll fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx val r fsm' h
  · rw [hkeep]
    exact hi
  · rw [hpush]
    exact iAll_append hi hval

/-! ## §2 The fixpoint with all three invariants

The triple form of `OffZeroAccFixpointSpecs` §3 (`XAll`) and §6 (`XAll ∧ WfAll`): the same proof,
with `IAll` carried alongside.  `RoundStepXWI` bundles the round's three steps, so a call site
states one hypothesis per round. -/

/-- **The loop's invariant**: the index points at a state, and every state of the list is total
(`XAll`), well-formed (`WfAll`) and offset-`0` symmetric (`IAll`). -/
def InvXWI (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
    XAll fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val ∧ IAll fsm.fsm_states.val

/-- **`InvXWI` forgets the two later halves** — what `hins` and `hsucc` (stated at `InvX`) want. -/
theorem invX_of_invXWI {fsm : TOFSM} {prev_idx : Std.Usize} (h : InvXWI fsm prev_idx) :
    InvX fsm prev_idx := by
  obtain ⟨prev, hget, hx, -⟩ := h
  exact ⟨prev, hget, hx⟩

/-- **`InvXWI` forgets the last half** — the pair invariant of §6, for lemmas stated at it. -/
theorem invXW_of_invXWI {fsm : TOFSM} {prev_idx : Std.Usize} (h : InvXWI fsm prev_idx) :
    ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
      XAll fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val := by
  obtain ⟨prev, hget, hx, hw, -⟩ := h
  exact ⟨prev, hget, hx, hw⟩

/-- **The loop's per-state hypothesis, with all three steps.**  Every round succeeds and, given `Wf`
of its input, keeps `Wf` (`round_wf`), `INV₀` (`round_symm0`,
`TapeOverlapsTripleChainZeroMirrorSpecs`) and `XTotal` — the last one **given `INV₀` of the input as
well**, because the one-new half of `XTotal`'s step needs a *mirror* shape at offset `0`
(`OffZeroAccNewPairsInsPos0Specs.InsOldNewPos0` chains through
`TapeOverlapsTripleChainZeroMirrorSpecs.transitionLoop0_zero_mirror`).  So `INV₀` is load-bearing in
two of the three halves, which is why it is the third half of the invariant rather than a convenience.
-/
abbrev RoundStepXWI (self : MTB) (verbose : Bool) : Prop :=
  ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
    transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
      (Wf prev.tape_overlaps → Wf val.tape_overlaps) ∧
      (Wf prev.tape_overlaps → INV0 prev.tape_overlaps → INV0 val.tape_overlaps) ∧
      (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → INV0 prev.tape_overlaps →
        XTotal val.tape_overlaps)

/-- **`XAll`, `WfAll` and `IAll` survive `insert`** (the triple form of `insertPhase_xWfAll`). -/
theorem insertPhase_xWfIAll
    (f : TOFSM → Std.Usize → Std.Usize → Result (core.result.Result TOFSM CTErr))
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (val : TOFSMState)
    (hvalx : XTotal val.tape_overlaps) (hvalw : Wf val.tape_overlaps)
    (hvali : INV0 val.tape_overlaps)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hinv : InvXWI fsm prev_idx)
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize), InvXWI fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧ IAll fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
        XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧ IAll fsm'.fsm_states.val) := by
  obtain ⟨prev, hget, hxall, hwall, hiall⟩ := hinv
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues: the index has to be in range
    rename_i hupd
    have hnext : InvXWI fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · refine ⟨val, ?_, ?_, ?_, ?_⟩
        · rw [hpush, hni]; simp
        · rw [hpush]; exact AutomataBuilder.OffZeroAccFixpointSpecs.xAll_append hxall hvalx
        · rw [hpush]; exact AutomataBuilder.OffZeroAccFixpointSpecs.wfAll_append hwall hvalw
        · rw [hpush]; exact iAll_append hiall hvali
      · rcases hkeepcase with hfalse | ⟨i0, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i0 hfind
          refine ⟨st, ?_, ?_, ?_, ?_⟩
          · rw [hframe, hni]; exact hst
          · rw [hframe]; exact hxall
          · rw [hframe]; exact hwall
          · rw [hframe]; exact hiall
    exact hf fsm1 ni rn1 hnext
  · -- the loop stops with the list `insert` left
    rename_i hupd
    have hx1 : XAll fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hxall
    have hw1 : WfAll fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hwall
    have hi1 : IAll fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hiall
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact ⟨hx1, hw1, hi1⟩

/-- **The fixpoint's `XAll`, `WfAll` and `IAll`.**  From `InvXWI` at the start, every `Ok` result's
state list satisfies all three (§6's `build_overlaps_fsm_loop_xWfAll` with the offset-`0` symmetry
carried alongside). -/
theorem build_overlaps_fsm_loop_xWfIAll
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool)
    (hround : RoundStepXWI
      { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
        tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
        initial_overlaps := «to» } verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      InvXWI fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val ∧ IAll fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    unfold RoundStepXWI at hround
    rw [hv] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no (invX_of_invXWI hpre)
    obtain ⟨prev, hget, hxall, hwall, hiall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hstepw, hstepi, hstepx⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps :=
      AutomataBuilder.OffZeroAccFixpointSpecs.wfAll_mem hwall hprevmem
    have hinvprev : INV0 prev.tape_overlaps := iAll_mem hiall hprevmem
    have hxval : XTotal val.tape_overlaps :=
      hstepx hwfprev (AutomataBuilder.OffZeroAccFixpointSpecs.xAll_mem hxall hprevmem) hinvprev
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    have hival : INV0 val.tape_overlaps := hstepi hwfprev hinvprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invX_of_invXWI ⟨prev, hget, hxall, hwall, hiall⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xWfIAll f fsm prev_idx rn1 val hxval hwval hival ni upd fsm1
        ⟨prev, hget, hxall, hwall, hiall⟩ hins1 hpos hf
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
    unfold RoundStepXWI at hround
    rw [hv'] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no (invX_of_invXWI hpre)
    obtain ⟨prev, hget, hxall, hwall, hiall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hstepw, hstepi, hstepx⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps :=
      AutomataBuilder.OffZeroAccFixpointSpecs.wfAll_mem hwall hprevmem
    have hinvprev : INV0 prev.tape_overlaps := iAll_mem hiall hprevmem
    have hxval : XTotal val.tape_overlaps :=
      hstepx hwfprev (AutomataBuilder.OffZeroAccFixpointSpecs.xAll_mem hxall hprevmem) hinvprev
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    have hival : INV0 val.tape_overlaps := hstepi hwfprev hinvprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invX_of_invXWI ⟨prev, hget, hxall, hwall, hiall⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xWfIAll f fsm prev_idx rn1 val hxval hwval hival ni upd fsm1
        ⟨prev, hget, hxall, hwall, hiall⟩ hins1 hpos hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)

/-- **`XAll`, `WfAll` and `IAll` for the FSM `build_overlaps_fsm` builds.**  The base case is the
seed relation: `XTotal` is `hx0`, `Wf` is `hwf0` and `INV₀` is `hi0` — the one new hypothesis the
offset-`0` symmetry chain needs — all three taken at `self.initial_overlaps` (`create` stores the
relation it is handed, `create_tape_overlaps`, and `clone` is the identity, `clone_eq`). -/
theorem build_overlaps_fsm_xWfIAll (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hi0 : INV0 self.initial_overlaps)
    (hround : RoundStepXWI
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
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX) :
    XAll fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val ∧ IAll fsm.fsm_states.val := by
  obtain ⟨pwm0, k, m, rels, to_, initial, fsm0, huf, hprod, hmap, hcoll, hclone, hcreate, hnew,
    hloop⟩ := AutomataBuilder.OverlapBuildFSMSpecs.build_overlaps_fsm_peel self verbose fsm hres
  have hxinit : XTotal initial.tape_overlaps := hx0 to_ rels pwm0 initial hcreate
  have hwfinit : Wf initial.tape_overlaps := by
    rw [AutomataBuilder.OverlapKeyAssemblySpecs.create_tape_overlaps to_ rels pwm0 initial hcreate,
      AutomataBuilder.OverlapBuildFSMSpecs.clone_eq self to_ hclone]
    exact hwf0
  have hiinit : INV0 initial.tape_overlaps := by
    rw [AutomataBuilder.OverlapKeyAssemblySpecs.create_tape_overlaps to_ rels pwm0 initial hcreate,
      AutomataBuilder.OverlapBuildFSMSpecs.clone_eq self to_ hclone]
    exact hi0
  have hst : fsm0.fsm_states.val = [initial] :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
  refine AutomataBuilder.OverlapBuildFSMSpecs.dspec_at_ok
    (build_overlaps_fsm_loop_xWfIAll self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose hround hpos hins hsucc fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize ?_) hloop fsm rfl
  refine ⟨initial, ?_, ?_, ?_, ?_⟩
  · rw [hst]
    simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
  · rw [hst]
    exact AutomataBuilder.OffZeroAccFixpointSpecs.xAll_singleton hxinit
  · rw [hst]
    exact AutomataBuilder.OffZeroAccFixpointSpecs.wfAll_singleton hwfinit
  · rw [hst]
    exact iAll_singleton hiinit

/-- **The accumulator at the FSM `build_overlaps_fsm` builds** (the `INV₀`-carrying form of
`offZeroAcc_of_build_overlaps_fsm_wf`). -/
theorem offZeroAcc_of_build_overlaps_fsm_wfi0 {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hi0 : INV0 self.initial_overlaps)
    (hround : RoundStepXWI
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
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX)
    (hco : Cohab mtsm fsm.fsm_states.val) :
    OffZeroAcc mtsm fsm.fsm_states.val :=
  offZeroAcc_of_xTotal_cohab
    (build_overlaps_fsm_xWfIAll self verbose fsm hres hx0 hwf0 hi0 hround hpos hins hsucc).1 hco

/-- **The assembly with the offset-`0` symmetry carried**: `build_overlaps_fsm`'s
`XAll ∧ WfAll ∧ IAll` + the final FSM's `Cohab` + the merge and the whitelist projection ⟹
`PairClosedX` at the relation `compile_tapes` hands to the remap.  This is
`pairClosedX_of_build_overlaps_fsm_wf` with `RoundStepXWI` (whose third half is `INV₀`, which a
per-round residue may then use) and the new initial condition `hi0`. -/
theorem pairClosedX_of_build_overlaps_fsm_wfi0 {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hi0 : INV0 self.initial_overlaps)
    (hround : RoundStepXWI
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
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX)
    (hco : Cohab mtsm fsm.fsm_states.val)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  pairClosedX_of_merge_xTotal_cohab mtsm0 hmerge
    (build_overlaps_fsm_xWfIAll self verbose fsm hres hx0 hwf0 hi0 hround hpos hins hsucc).1 hco
    hwl hw

/-! ## §3 The round step, discharged from the round's success

The third half of `RoundStepXWI` is `round_symm0`, whose hypotheses are `Wf` and `INV₀` of the
round's input — both supplied by `InvXWI`.  The other two halves are
`OffZeroAccWhitelistZeroSpecs.roundStepXW_of_rounds_zero` (`xTotal_round_zero` + `round_wf`), so
this is the sharp-residue chain with `INV₀` added, and nothing else. -/

/-- **`RoundStepXWI` from the round's success** plus the sharp keep-side residue and `NewPairs`. -/
theorem roundStepXWI_of_rounds_zero (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlNeg self verbose) (hnew : NewPairs self verbose) :
    RoundStepXWI self verbose := by
  have hxw := roundStepXW_of_rounds_zero self verbose hok hwl hnew
  intro prev
  obtain ⟨val, hval, hstepx, hstepw⟩ := hxw prev
  refine ⟨val, hval, hstepw, ?_, ?_⟩
  · intro hwf hinv0
    obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
    exact round_symm0 self prev verbose sw opt val hsw hco hval hwf hinv0
  · intro hwf hx _
    exact hstepx hwf hx

end AutomataBuilder.OffZeroAccFixpointI0Specs
