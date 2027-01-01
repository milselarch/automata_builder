/-
`OffZeroAcc` over the overlap fixpoint (handover 59, item 1's container half).

`OffZeroAccSpecs` reduced the cross-tape pair half of `OutputPathGlue.OverlapClosed` to two
per-round statements about `transition_overlaps`:

* **`XTotal r`** — every round's relation is internally cross-tape total at offset `0` (measured
  true on all 51 instances, including the ones `compile_tapes` rejects), and
* **`Cohab mtsm sts`** — every cross-tape pair of the merged state set co-occurs in some FSM state
  (measured true exactly on the compiling instances).

Its `pairClosedX_of_merge_xTotal_cohab` takes those two *about the final FSM*.  This module threads
the first one through the fixpoint, so that the remaining residue is one statement per round:

    ∀ prev, XTotal prev.tape_overlaps → XTotal (round prev).tape_overlaps

| lemma | content |
|---|---|
| `XAll sts` (§1) | the loop's invariant: every state of the list is internally cross-tape total |
| `xAll_mono` / `xAll_append` / `xAll_singleton` (§1) | the container layer (`fsm_insert_spec` only grows the list), so a fixpoint can carry it |
| `round_peel` (§2) | the round's `determine_state_written`/`create_optimizations` values, peeled out of `transition_overlaps` (the shape `xTotal_of_round` wants) |
| `OldPairsKeep` / `NewPairs` (§2) | `OffZeroAccSpecs.xTotal_of_round`'s two residues, spelled uniformly in the state so the loop can carry them |
| **`xTotal_round`** (§2) | one round: `XTotal` in, `XTotal` out, from those two residues |
| `round_spec` (§2) | the loop's per-state hypothesis: every round succeeds and preserves `XTotal` |
| **`build_overlaps_fsm_loop_xAll`** (§3) | **the fixpoint**: from `XAll` at the start, every `Ok` result's state list satisfies `XAll` |
| `build_overlaps_fsm_xAll` (§4) | the same for `build_overlaps_fsm` itself (the prefix peeled) |
| **`pairClosedX_of_build_overlaps_fsm`** (§5) | the assembly: `build_overlaps_fsm` + `XTotal` of the seed + the per-round step + `Cohab` of the *final* FSM ⟹ `PairClosedX` at the relation `compile_tapes` hands to the remap |
| `offZeroAcc_of_build_overlaps_fsm` (§5) | the same ending in the accumulator instead of `PairClosedX` |

### What is left after this module

**Session 75 supersedes the two residues named below** — do not build on them:

* the **keep side is residue-free**: an offset-`0` triple whose endpoints survive the deletions is
  kept by the round outright (`OffZeroAccNewPairsInsXSpecs.round_triple_keep_zero`), because
  `apply_whitelist_zero_kept` (`TapeOverlapsTripleChainZeroMirrorSpecs`) shows the whitelist removes
  *no* offset-`0` triple at all — its offset-`0` slots are empty
  (`offsetZeroEmpty_createOptimizations`).  So `OldPairsKeep`, `OldPairsKeepWl`,
  `OldPairsKeepWlNeg` and `OldPairsKeepWlGate` are all superseded and only kept for the older
  chains' signatures;
* the **new side** is `OffZeroAccNewPairsInsXSpecs.NewPairsWfX` (round) /
  `OffZeroAccNewPairsInsPos0Specs.InsOldNewPos0` (phase), i.e. product-level and with `XTotal`/`INV0`
  of the round's input — `NewPairs`, `NewPairsIns`, `NewPairsInsOldNew`, `NewPairsWf` are the older
  occurrence-shaped statements of the same content.

The older bullets, for the record:

* the per-round **`XTotal` step** (`OldPairsKeep`/`NewPairs`): the three pieces listed in
  `OffZeroAccSpecs`' header — old pairs survive (`round_triple_keep` already gives them, modulo the
  `delete_state`-occurrence and `build_whitelist_overlaps`-offsets specs), a new state against an old
  one (a position-`0` term in a writing rule; measured: 0 failures), and two new states of one round
  (the insertion phase's *accumulation*; measured: the only misses of the one-step derivation);
* **`Cohab`**, which is *not* monotone in the state list (a pair can become co-present only when a
  later round contains both), so it cannot be carried by the loop: it is a hypothesis about the final
  FSM, i.e. handover-58's sanctioned fallback — an explicit hypothesis of the `compile_tapes`
  theorem, with the measured soundness note.

### Two hypotheses of the loop that are not container facts

* `hins` — `TapeOverlapsFSM::insert` does not panic; as in `OverlapAccFixpointSpecs` it is
  conditioned on the loop's invariant, so a run-level bound can supply it;
* `hsucc` — the run-level termination bound (`CounterBoundX`): a round need not append a state, so
  the round counter is not bounded by the list's length.
-/
import AutomataBuilder.OffZeroAccSpecs
import AutomataBuilder.OverlapBuildFSMSpecs
import AutomataBuilder.TapeOverlapsSetNodupSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.PairOffZeroSpecs (OffZeroTotalX)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal OffZeroAcc Cohab xTotal_triple
  offZeroAcc_of_xTotal_cohab offZeroTotalX_of_acc pairClosedX_of_merge_xTotal_cohab
  xTotal_of_round WhitelistOk)

namespace AutomataBuilder.OffZeroAccFixpointSpecs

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
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations

/-! ## §1 The loop's invariant

`XAll` is the per-state form of `OffZeroAccSpecs`' `XTotal`, indexed by the FSM's state list.  The
fixpoint only ever grows that list (`OverlapKeyFSMSpecs.fsm_insert_spec`), so the invariant is
carried by monotonicity — no readiness pairing (unlike `PairAccFixpointSpecs.ReadyDZ`) and no
initial-singleton disjunction (unlike `OverlapAccFixpointSpecs.Inv`) is needed. -/

/-- **The loop's invariant**: every state of the FSM's list is internally cross-tape total. -/
def XAll (sts : List TOFSMState) : Prop := ∀ st ∈ sts, XTotal st.tape_overlaps

/-- **`XAll` shrinks with the state list**: a sublist of a good list is good. -/
theorem xAll_mono {sts sts' : List TOFSMState} (hsub : ∀ st, st ∈ sts → st ∈ sts')
    (h : XAll sts') : XAll sts :=
  fun st hst => h st (hsub st hst)

/-- **An appended state keeps the invariant**, provided it is itself total. -/
theorem xAll_append {sts : List TOFSMState} {st : TOFSMState}
    (h : XAll sts) (hst : XTotal st.tape_overlaps) : XAll (sts ++ [st]) := by
  intro s hs
  rcases List.mem_append.mp hs with hs' | hs'
  · exact h s hs'
  · rw [List.mem_singleton.mp hs']
    exact hst

/-- **The initial singleton list.** -/
theorem xAll_singleton {st : TOFSMState} (h : XTotal st.tape_overlaps) : XAll [st] := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact h

/-- **The invariant at a member.** -/
theorem xAll_mem {sts : List TOFSMState} (h : XAll sts) {st : TOFSMState} (hst : st ∈ sts) :
    XTotal st.tape_overlaps :=
  h st hst

/-- **The second, representation-level invariant**: every state of the FSM's list is a well-formed
relation (`TapeOverlapsSetNodupSpecs.Wf`).  It is what `OldPairsKeep`'s non-disappearance half
needs (`TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs`), and it is *not* implied by
`XAll` — `XTotal` is a semantic statement about the round's closure, `Wf` a statement about the
association lists the model stands in for the real containers.  The two are carried together
(`WfAll` alongside `XAll`), because the round's step needs its *input's* `Wf`. -/
def WfAll (sts : List TOFSMState) : Prop := ∀ st ∈ sts, Wf st.tape_overlaps

/-- **`WfAll` shrinks with the state list** (`xAll_mono`'s shape). -/
theorem wfAll_mono {sts sts' : List TOFSMState} (hsub : ∀ st, st ∈ sts → st ∈ sts')
    (h : WfAll sts') : WfAll sts :=
  fun st hst => h st (hsub st hst)

/-- **An appended state keeps the invariant**, provided it is itself well-formed. -/
theorem wfAll_append {sts : List TOFSMState} {st : TOFSMState}
    (h : WfAll sts) (hst : Wf st.tape_overlaps) : WfAll (sts ++ [st]) := by
  intro s hs
  rcases List.mem_append.mp hs with hs' | hs'
  · exact h s hs'
  · rw [List.mem_singleton.mp hs']
    exact hst

/-- **The invariant at a member.** -/
theorem wfAll_mem {sts : List TOFSMState} (h : WfAll sts) {st : TOFSMState} (hst : st ∈ sts) :
    Wf st.tape_overlaps :=
  h st hst

/-- **`WfAll` survives `insert`** (`xAll_insert`'s shape: the list is unchanged or gains the
inserted state at its end). -/
theorem wfAll_insert {fsm : TOFSM} {idx : Std.Usize} {val : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val = Result.ok (r, fsm'))
    (hw : WfAll fsm.fsm_states.val) (hval : Wf val.tape_overlaps) :
    WfAll fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx val r fsm' h
  · rw [hkeep]
    exact hw
  · rw [hpush]
    exact wfAll_append hw hval

/-- **The initial singleton list**, representation half (`xAll_singleton`'s mirror). -/
theorem wfAll_singleton {st : TOFSMState} (h : Wf st.tape_overlaps) : WfAll [st] := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact h

/-! ## §2 The round's step

`OffZeroAccSpecs.xTotal_of_round` is the round's lemma; here it is composed into the shape the
fixpoint consumes.  `round_peel` extracts the round's two optimized values (the peeling the module
`OverlapAccSpecs.round_triple` does for the *direct* triples), so the loop's hypotheses can be
stated per state rather than per `(states_written, optimizations)` tuple. -/

/-- **The round's `states_written` and optimizations, peeled out of `transition_overlaps`.** -/
theorem round_peel (self : MTB) (st : TOFSMState) (verbose : Bool) (tof : TOFSMState)
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof)) :
    ∃ (sw : SWMap) (val : OptRes),
      determine_state_written st verbose = Result.ok sw ∧
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) := by
  simp only [transition_overlaps] at h
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  obtain ⟨sw, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  cases r with
  | Ok opt => exact ⟨sw, opt, h14, h16⟩
  | Err e =>
    exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h17
    rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        automata.tape_overlaps_fsm.TapeOverlapsFSMState
        (core.convert.FromSame automata.multi_tape_builder.CompileTapesError)
        (core.result.Result.Err e)
        = Result.ok (core.result.Result.Err e) from by
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind]
      rfl] at h17
    exact absurd (Result.ok_injective h17) (by simp)

/-- **The round keeps the old pairs** (`OffZeroAccSpecs.xTotal_of_round`'s `hr`), uniformly in the
state: a cross-tape pair present in both the round's input and its output survives the deletions and
is sanctioned by the whitelist. -/
def OldPairsKeep (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no → StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      p ∉ val.disappeared_states.elems ∧ q ∉ val.disappeared_states.elems ∧
        AutomataBuilder.OffZeroAccSpecs.WhitelistOk val p q 0#i64

/-- **`OldPairsKeep`'s residue**: only the whitelist's sanction.  Its other two conjuncts (`p`/`q`
not a disappeared state) are *not* residue — they follow from `Wf` of the relation the round starts
from (`TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs`), which the fixpoint's `WfAll`
invariant supplies.  Splitting the definition this way is what lets the round step take
`Wf st.tape_overlaps` instead of the global `∀ st, Wf st.tape_overlaps` that
`TapeOverlapsRoundOccSpecs.oldPairsKeep_of_whitelist` used to need.

**Superseded (session 64) — do not build on this.**  The residue it carries is
`OffZeroAccSpecs.WhitelistOk`, whose second conjunct is *offset-free*: it demands that the
whitelist's removal never target `(t, source_state, ·)` at **any** offset, whereas
`remove_overlaps_for` only ever removes `(t, source_state, -. off)`.  Since `WhitelistOk`
quantifies over an arbitrary relation, it holds only if the whitelist sanctions every state in
every slot of the pair's rows — false for a cross-tape pair (`_insert_whitelisted_overlaps` only
names states on the written state's tape), so it is not a residue a run can pay.  The sharp form of
the same step is `OffZeroAccWhitelistZeroSpecs.pairClosedX_of_build_overlaps_fsm_zero`, whose
keep-side hypothesis is the *whitelist's content* (`NoOffsetZero`: no row has an offset-`0` slot),
discharged by `WhitelistZero` (`NotRemovedNeg` at `o = 0#i64`). -/
def OldPairsKeepWl (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no → StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      AutomataBuilder.OffZeroAccSpecs.WhitelistOk val p q 0#i64

/-- **The round's new pairs** (`xTotal_of_round`'s `hnew`), uniformly in the state: a pair of the
round's output, both states present in it, of which at least one is absent from the round's input,
is an offset-`0` triple of the output.  This is the open residue (the insertion phase's
accumulation — see the module header). -/
def NewPairs (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      Triple tof.tape_overlaps p q 0#i64

/-- **One round of the fixpoint: `XTotal` in, `XTotal` out.**  `OffZeroAccSpecs.xTotal_of_round`
with the two residues discharged from `OldPairsKeep`/`NewPairs`. -/
theorem xTotal_round (self : MTB) (verbose : Bool)
    (hkeep : OldPairsKeep self verbose) (hnew : NewPairs self verbose)
    {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hx : XTotal st.tape_overlaps) :
    XTotal tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  exact AutomataBuilder.OffZeroAccSpecs.xTotal_of_round self st verbose sw val tof hsw hco h hx
    (fun p q hp hq hne hsp hsq => hkeep st sw val tof hsw hco h p q hp hq hne hsp hsq)
    (fun p q hp hq hne hnewp => hnew st sw val tof hsw hco h p q hp hq hne hnewp)

/-- **The loop's per-state hypothesis**: every round succeeds and preserves `XTotal`. -/
theorem round_spec (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hkeep : OldPairsKeep self verbose) (hnew : NewPairs self verbose) :
    ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (XTotal prev.tape_overlaps → XTotal val.tape_overlaps) := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hx => xTotal_round self verbose hkeep hnew hval hx⟩

/-! ## §3 The fixpoint

The invariant is `InvX` (the state at the loop's index, and `XAll`), the termination bound is
`CounterBoundX`; the step is `fsm_insert_spec` plus §1's container lemmas.  The `insert` cases
(`append` vs. `keep`) are `OverlapAccFixpointSpecs.fsm_insert_cases`. -/

/-- The loop's invariant: the index points at a state, and every state of the list is total. -/
def InvX (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧ XAll fsm.fsm_states.val

/-- **The run-level termination bound** (as `OverlapAccFixpointSpecs.CounterBound`, but for `InvX`):
at every state reachable with the loop's invariant the round counter is below `Usize.max`.  A round
need not append a state, so this is not a length bound — it is a property of the run. -/
def CounterBoundX : Prop :=
  ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
    InvX fsm prev_idx → round_no.val + 1 ≤ Std.Usize.max

/-- **`XAll` survives `insert`** (`fsm_insert_spec`: the list is unchanged or gains the inserted
state at its end). -/
theorem xAll_insert {fsm : TOFSM} {idx : Std.Usize} {val : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val = Result.ok (r, fsm'))
    (hx : XAll fsm.fsm_states.val) (hval : XTotal val.tape_overlaps) :
    XAll fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx val r fsm' h
  · rw [hkeep]
    exact hx
  · rw [hpush]
    exact xAll_append hx hval

/-- **The round's insert phase**, given the invariant.

`insert` either appends the round's state (and then `XAll` survives by `xAll_append`, the appended
state being the round's output, total by §2) or keeps the list (then `XAll` is the same hypothesis);
the returned index is in range in the continuing branch, which is what the next round's
`get_state` needs (`hpos` supplies it in the `find_state` hit case). -/
theorem insertPhase_xAll
    (f : TOFSM → Std.Usize → Std.Usize → Result (core.result.Result TOFSM CTErr))
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (val : TOFSMState)
    (hval : XTotal val.tape_overlaps)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hinv : InvX fsm prev_idx)
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize), InvX fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → XAll fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → XAll fsm'.fsm_states.val) := by
  obtain ⟨prev, hget, hxall⟩ := hinv
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues: the index has to be in range
    rename_i hupd
    have hnext : InvX fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · refine ⟨val, ?_, ?_⟩
        · rw [hpush, hni]; simp
        · rw [hpush]; exact xAll_append hxall hval
      · rcases hkeepcase with hfalse | ⟨i0, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i0 hfind
          refine ⟨st, ?_, ?_⟩
          · rw [hframe, hni]; exact hst
          · rw [hframe]; exact hxall
    exact hf fsm1 ni rn1 hnext
  · -- the loop stops with the list `insert` left
    rename_i hupd
    have hx1 : XAll fsm1.fsm_states.val := by
      rcases hcases with ⟨hpush, -, hupdt⟩ | ⟨hframe, -⟩
      · rw [hupdt] at hupd
        exact absurd rfl hupd
      · rw [hframe]; exact hxall
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact hx1

/-- **The fixpoint's `XAll`.**  From `InvX` at the start, every `Ok` result's state list satisfies
`XAll`.

The hypotheses: `hround` (§2's `round_spec` — every round succeeds and preserves `XTotal`), and the
two container facts that are not available at this modelling level (`hpos`: `find_state` returns a
valid index; `hins`: `insert` does not panic on a reachable state), plus the run-level bound
`hsucc`. -/
theorem build_overlaps_fsm_loop_xAll
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (XTotal prev.tape_overlaps → XTotal val.tape_overlaps))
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
      InvX fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → XAll fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    rw [hv] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max := hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hxall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hstep⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hxval : XTotal val.tape_overlaps := hstep (xAll_mem hxall hprevmem)
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨prev, hget, hxall⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xAll f fsm prev_idx rn1 val hxval ni upd fsm1 ⟨prev, hget, hxall⟩ hins1
        hpos hf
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
    rw [hv'] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max := hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hxall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hstep⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hxval : XTotal val.tape_overlaps := hstep (xAll_mem hxall hprevmem)
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨prev, hget, hxall⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xAll f fsm prev_idx rn1 val hxval ni upd fsm1 ⟨prev, hget, hxall⟩ hins1
        hpos hf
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

The prefix is peeled with `OverlapBuildFSMSpecs.build_overlaps_fsm_peel`; `new` starts the list at
`[initial]` (`fsm_new_states`), so the invariant's base case is `XTotal initial.tape_overlaps` —
the *seed* residue (the declared group's overlaps at offset `0`). -/

/-- **`XAll` for the FSM `build_overlaps_fsm` builds.** -/
theorem build_overlaps_fsm_xAll (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
        = Result.ok (core.result.Result.Ok val) ∧
        (XTotal prev.tape_overlaps → XTotal val.tape_overlaps))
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
    XAll fsm.fsm_states.val := by
  obtain ⟨pwm0, k, m, rels, to_, initial, fsm0, huf, hprod, hmap, hcoll, hclone, hcreate, hnew,
    hloop⟩ := AutomataBuilder.OverlapBuildFSMSpecs.build_overlaps_fsm_peel self verbose fsm hres
  have hxinit : XTotal initial.tape_overlaps := hx0 to_ rels pwm0 initial hcreate
  have hst : fsm0.fsm_states.val = [initial] :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
  have hinv : InvX fsm0 automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX := by
    refine ⟨initial, ?_, ?_⟩
    · rw [hst]
      simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
    · rw [hst]
      exact xAll_singleton hxinit
  exact AutomataBuilder.OverlapBuildFSMSpecs.dspec_at_ok
    (build_overlaps_fsm_loop_xAll self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose hround hpos hins hsucc fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize hinv)
    hloop fsm rfl

/-! ## §5 The assembly

`OffZeroAccSpecs.pairClosedX_of_merge_xTotal_cohab` wants `XTotal` for every FSM state (§4) and
`Cohab` for the *final* list (the hypothesis the loop cannot carry — see the module header). -/

/-- **The accumulator at the FSM `build_overlaps_fsm` builds.** -/
theorem offZeroAcc_of_build_overlaps_fsm {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
        = Result.ok (core.result.Result.Ok val) ∧
        (XTotal prev.tape_overlaps → XTotal val.tape_overlaps))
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
    (build_overlaps_fsm_xAll self verbose fsm hres hx0 hround hpos hins hsucc) hco

/-- **The assembly**: `build_overlaps_fsm`'s `XAll` + the final FSM's `Cohab` + the merge and the
whitelist projection ⟹ `PairClosedX` at the relation `compile_tapes` hands to the remap.  This is
`OffZeroAccSpecs.pairClosedX_of_merge_xTotal_cohab` with the `XTotal` half supplied by the fixpoint
(§4) instead of assumed. -/
theorem pairClosedX_of_build_overlaps_fsm {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
        = Result.ok (core.result.Result.Ok val) ∧
        (XTotal prev.tape_overlaps → XTotal val.tape_overlaps))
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
    (build_overlaps_fsm_xAll self verbose fsm hres hx0 hround hpos hins hsucc) hco hwl hw

/-! ## §6 The fixpoint with the representation invariant (`WfAll`)

`XAll` (§1) is the semantic invariant, `WfAll` the representation one; §6 restates §3–§5 for the
pair.  `WfAll` is *needed* — the round step is `xTotal_round_wf`
(`TapeOverlapsRoundOccSpecs`), which takes `Wf` of the round's **input** — and *produced*: the
round's output is appended to the list (`wfAll_append`), so the loop's per-round hypothesis
(`RoundStepXW`) carries both halves of the step, semantic and representation.  Nothing else changes:
`hpos`, `hins` and `hsucc` stay stated at `InvX`, which `invX_of_invXW` recovers from `InvXW`, so a
caller's existing hypotheses are reused as they are.

The invariant story does not stop at two halves: `OffZeroAccFixpointI0Specs` carries **offset-`0`
symmetry** (`INV₀`, `TapeOverlapsTripleChainZeroMirrorSpecs`) as the third, with the same ladder
(`InvXWI`, `RoundStepXWI`) and one extra initial condition (`INV0 self.initial_overlaps`).  That is
what a per-round residue needing a *mirror* shape (B/D at offset `0`) must be stated against. -/

/-- **The loop's pair invariant**: the index points at a state, and every state of the list is both
total (`XAll`) and well-formed (`WfAll`). -/
def InvXW (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
    XAll fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val

/-- **`InvXW` forgets the representation half** — what `hins` and `hsucc` (stated at `InvX`) want. -/
theorem invX_of_invXW {fsm : TOFSM} {prev_idx : Std.Usize} (h : InvXW fsm prev_idx) :
    InvX fsm prev_idx := by
  obtain ⟨prev, hget, hx, -⟩ := h
  exact ⟨prev, hget, hx⟩

/-- **The loop's per-state hypothesis, with the representation step.**  Every round succeeds and,
given `Wf` of the round's input, keeps `XTotal` (the semantic half, `xTotal_round_wf`) *and* `Wf`
(the representation half: the round's deletions are `deleteState_wf` and its whitelist step only
removes).  The two halves are bundled so that a call site states one hypothesis per round. -/
abbrev RoundStepXW (self : MTB) (verbose : Bool) : Prop :=
  ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
    transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
      (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → XTotal val.tape_overlaps) ∧
      (Wf prev.tape_overlaps → Wf val.tape_overlaps)

/-- **`XAll` and `WfAll` survive `insert`** (the pair form of `xAll_insert`). -/
theorem insertPhase_xWfAll
    (f : TOFSM → Std.Usize → Std.Usize → Result (core.result.Result TOFSM CTErr))
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (val : TOFSMState)
    (hvalx : XTotal val.tape_overlaps) (hvalw : Wf val.tape_overlaps)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hinv : InvXW fsm prev_idx)
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize), InvXW fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
        XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val) := by
  obtain ⟨prev, hget, hxall, hwall⟩ := hinv
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues: the index has to be in range
    rename_i hupd
    have hnext : InvXW fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · refine ⟨val, ?_, ?_, ?_⟩
        · rw [hpush, hni]; simp
        · rw [hpush]; exact xAll_append hxall hvalx
        · rw [hpush]; exact wfAll_append hwall hvalw
      · rcases hkeepcase with hfalse | ⟨i0, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i0 hfind
          refine ⟨st, ?_, ?_, ?_⟩
          · rw [hframe, hni]; exact hst
          · rw [hframe]; exact hxall
          · rw [hframe]; exact hwall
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
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact ⟨hx1, hw1⟩

/-- **The fixpoint's `XAll` and `WfAll`.**  From `InvXW` at the start, every `Ok` result's state list
satisfies both (§3's `build_overlaps_fsm_loop_xAll` with the representation invariant carried
alongside). -/
theorem build_overlaps_fsm_loop_xWfAll
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool)
    (hround : RoundStepXW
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
      InvXW fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          XAll fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    unfold RoundStepXW at hround
    rw [hv] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no (invX_of_invXW hpre)
    obtain ⟨prev, hget, hxall, hwall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hstepx, hstepw⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hxval : XTotal val.tape_overlaps := hstepx hwfprev (xAll_mem hxall hprevmem)
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invX_of_invXW ⟨prev, hget, hxall, hwall⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xWfAll f fsm prev_idx rn1 val hxval hwval ni upd fsm1
        ⟨prev, hget, hxall, hwall⟩ hins1 hpos hf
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
    unfold RoundStepXW at hround
    rw [hv'] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      hsucc fsm prev_idx round_no (invX_of_invXW hpre)
    obtain ⟨prev, hget, hxall, hwall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hstepx, hstepw⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hxval : XTotal val.tape_overlaps := hstepx hwfprev (xAll_mem hxall hprevmem)
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val (invX_of_invXW ⟨prev, hget, hxall, hwall⟩)
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_xWfAll f fsm prev_idx rn1 val hxval hwval ni upd fsm1
        ⟨prev, hget, hxall, hwall⟩ hins1 hpos hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)

/-- **`XAll` and `WfAll` for the FSM `build_overlaps_fsm` builds.**  The base case is the seed
relation: `XTotal` is `hx0` (§4) and `Wf` is `hwf0`, both taken at `self.initial_overlaps`
(`create` stores the relation it is handed, `create_tape_overlaps`, and `clone` is the identity,
`clone_eq`). -/
theorem build_overlaps_fsm_xWfAll (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepXW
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
    XAll fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val := by
  obtain ⟨pwm0, k, m, rels, to_, initial, fsm0, huf, hprod, hmap, hcoll, hclone, hcreate, hnew,
    hloop⟩ := AutomataBuilder.OverlapBuildFSMSpecs.build_overlaps_fsm_peel self verbose fsm hres
  have hxinit : XTotal initial.tape_overlaps := hx0 to_ rels pwm0 initial hcreate
  have hwfinit : Wf initial.tape_overlaps := by
    rw [AutomataBuilder.OverlapKeyAssemblySpecs.create_tape_overlaps to_ rels pwm0 initial hcreate,
      AutomataBuilder.OverlapBuildFSMSpecs.clone_eq self to_ hclone]
    exact hwf0
  have hst : fsm0.fsm_states.val = [initial] :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
  refine AutomataBuilder.OverlapBuildFSMSpecs.dspec_at_ok
    (build_overlaps_fsm_loop_xWfAll self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose hround hpos hins hsucc fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize ?_) hloop fsm rfl
  refine ⟨initial, ?_, ?_, ?_⟩
  · rw [hst]
    simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
  · rw [hst]
    exact xAll_singleton hxinit
  · rw [hst]
    exact wfAll_singleton hwfinit

/-- **The accumulator at the FSM `build_overlaps_fsm` builds** (the pair-invariant form of
`offZeroAcc_of_build_overlaps_fsm`). -/
theorem offZeroAcc_of_build_overlaps_fsm_wf {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepXW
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
    (build_overlaps_fsm_xWfAll self verbose fsm hres hx0 hwf0 hround hpos hins hsucc).1 hco

/-- **The assembly with the representation invariant carried**: `build_overlaps_fsm`'s
`XAll ∧ WfAll` + the final FSM's `Cohab` + the merge and the whitelist projection ⟹ `PairClosedX`
at the relation `compile_tapes` hands to the remap.  This is
`pairClosedX_of_build_overlaps_fsm` with the round's `Wf` step in the loop instead of a global
`∀ st, Wf st.tape_overlaps` hypothesis, so the `OldPairsKeep` half reduces to the whitelist's
sanction (`OldPairsKeepWl`) alone. -/
theorem pairClosedX_of_build_overlaps_fsm_wf {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepXW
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
    (build_overlaps_fsm_xWfAll self verbose fsm hres hx0 hwf0 hround hpos hins hsucc).1 hco hwl hw

end AutomataBuilder.OffZeroAccFixpointSpecs
