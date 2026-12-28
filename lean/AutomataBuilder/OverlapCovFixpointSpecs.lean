/-
The `hkeys` fixpoint: **row coverage carried through the FSM's rounds**.

`OverlapRoundReverseSpecs.mentioned_transitionOverlaps_rev` is the round's reverse (a state the
result *mentions* is mentioned by the input, or is `AllowedRound`, or is a disappeared state).
This module turns it into a *step* (`covR_round`, §2), runs the step over
`build_overlaps_fsm_loop` in exactly the shape `OffZeroAccFixpointSpecs`' `XAll`/`InvXW` fixpoint
has, and projects the result onto the relation `compile_tapes` hands to the combo builder
(`TapeOverlapsFSM.merge` then `create_whitelist_for_offset … 0`).

The invariant is stated in the **`KeyMem ∨ RawMember` form** (`CovR`, `OverlapKeyReverseSpecs`'
`MentionedList`), not in the triple form: that is what `TapeOverlaps::merge`'s reverse consumes
(`OverlapMergeReverseSpecs.keyMem_merge_rev` lands in `KeyMem ∨ RawMember` of the unioned
relations), so the merge step closes without ever converting a raw row member into a triple.

| item | content |
|---|---|
| `CovR pw r` / `CovAll pw sts` (§1) | the loop's invariant: every state's relation has all its keys **and** raw row members covered by `pw` |
| `RoundCov` / `RoundRaw` / `RoundStepCov` (§2) | **the two per-round residues**, and the step they induce (coverage + `Wf` in, both out): `RoundCov` is the `AllowedRound`/`disappeared_states` half (the triple-level reverse), `RoundRaw` the raw half ("a row member the round *introduces* is covered") |
| `InvCov pw fsm idx` / `CounterBoundCov pw` (§3) | the loop's invariant (index → state, `CovAll`, `WfAll`) and the run-level bound |
| **`build_overlaps_fsm_loop_covAll`** (§3) | **the fixpoint** |
| **`build_overlaps_fsm_covAll`** (§4) | the same for `build_overlaps_fsm` (the prefix peeled; base case = the seed, `hcov0`) |
| `fsm_merge_content` / `keysCovered_fsm_merge` (§5) | the merge: `TapeOverlapsFSM::merge` is `TapeOverlaps::merge` over the states' relations, so `KeysCovered` transports from the list to the merge (`OverlapMergeReverseSpecs.keysCovered_merge`) |
| `keysCovered_create_whitelist_for_offset` (§5) | and through the final projection (`OverlapWhitelistReverseSpecs`) |
| **`keysCovered_of_build_overlaps_fsm`** (§6) | **the headline**: `KeysCovered pw (the relation compile_tapes uses)`, i.e. `hkeys` (`SameWritesEndpointCombosSpecs`) |
| `entriesCovered_of_keysCovered` / **`hkeys_of_build_overlaps_fsm`** (§6) | the same in the `∀ e ∈ overlaps.overlaps.entries, Covered pw …` shape `hkeys` is written in |

Three remarks:

* **Why the raw form and not the triple form.**  s115's `Mentioned r s` is `KeyMem r s ∨ ∃ s₀ o,
  Triple r s₀ s o`; the round's reverse produces exactly that, and `mentionedCovered_round_rev`
  (§2 below, kept) is its step.  But the *merge* consumes raw members, and `RawMember → Triple` is
  **not** a consequence of `Wf`: `Wf` is `SetNodup` (the values of the slots a scan reports are
  duplicate-free) plus `KeyNodup` (the outer keys are) — nothing about the *offset* keys of a row,
  and in the association-list model a row can carry a second binding with an already present offset,
  whose set no `lookupBy` triple reports.  So the invariant is stated in the union form, where
  `Mentioned → MentionedList` (`mentionedList_of_mentioned`) is the only conversion needed.  The
  price is `RoundRaw` (§2), the raw half of the round's linking residue.
* the *consumed* form at the end is `KeysCovered pw` alone (`keysCovered_of_mentionedCovered` and
  `keysCovered_entries` are the two conversions used).
* `pw` is fixed across the rounds (as in the template's `XAll`): the residues are stated at that one
  `pw`, so a caller whose rounds are at different write tables would restate `CovAll` with a
  state-indexed `pw`.  The chain does not care which: `keysCovered_merge` and the round's two
  reverses all take `pw` as a parameter.

**Session 117 — where `RoundCov` now stands.**  `RoundCov`'s `AllowedRound` half is no longer one
residue: `OverlapWrittenReverseSpecs` (`determine_state_written_keys`/`…_mem`) shows that the states
`states_written` holds are (i) the *keys* `⟨tape_no, cell⟩` of the write tables the analysis'
`ProductWritesMap` answers — a statement about the map, `MapAnswersCovered` — and (ii) *products*
whose every term state the round's *input* relation mentions (`writtenMemberMentioned` +
`OverlapSatisfiableSpecs`, no residue at all).  `OverlapRoundCovSplitSpecs.covR_round_map` is the
round's step in that form: `CovR` + `Wf` + `MapAnswersCovered pw st.product_writes_map` in, `CovR`
out, with `RoundRaw` (and, in session 117's form, the `disappeared_states` half `RoundDis` — which
session 119 discharged: the round's deletions cannot mention anything, so
`OverlapRoundReverseSpecs.mentioned_transitionOverlaps_rev_sharp` has no such disjunct and
`OverlapRoundCovSplitSpecs.covR_round_map` no such hypothesis).  Consuming it needs a third ladder
component, `MapCovAll pw sts`, and its step across `create_optimizations`' `new_prod_to_state_map` —
see `OverlapCovMapFixpointSpecs`' header.
-/
import AutomataBuilder.OverlapRoundReverseSpecs
import AutomataBuilder.OverlapMergeReverseSpecs
import AutomataBuilder.OverlapWhitelistReverseSpecs
import AutomataBuilder.OffZeroAccFixpointSpecs
import AutomataBuilder.MergeTripleSpecs
import AutomataBuilder.TapeOverlapsWfWhitelistSpecs
import AutomataBuilder.BindingsCoveredStateEqMapSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.OverlapKeySourceSpecs (PWMap KeysCovered)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned RawMember mentioned_of_keyMem
  mentioned_of_triple mentionedList_of_mentioned)
open AutomataBuilder.OverlapMergeReverseSpecs (MentionedList keysCovered_merge keyMem_merge_rev)
open AutomataBuilder.OverlapRoundReverseSpecs (MentionedCovered keysCovered_of_mentionedCovered
  mentionedCovered_round_rev mentioned_transitionOverlaps_rev)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (RoundState AllowedRound)
open AutomataBuilder.OffZeroAccFixpointSpecs (WfAll wfAll_mono wfAll_append wfAll_mem wfAll_singleton
  wfAll_insert)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)

namespace AutomataBuilder.OverlapCovFixpointSpecs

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
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev TOInst :=
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter TO alloc.alloc.Global
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations
noncomputable abbrev TapeOverlapsFSM_merge := automata.tape_overlaps_fsm.TapeOverlapsFSM.merge

/-! ## §1 The loop's invariant

`CovR` is the covered predicate (`MentionedList`, i.e. keys **and** raw row members), `CovAll` its
per-state form.  The ladder is `XAll`'s (`covAll_mono`, `covAll_append`, `covAll_singleton`,
`covAll_mem`) and for the same reason — the fixpoint only ever grows the state list
(`OverlapKeyFSMSpecs.fsm_insert_spec`). -/

/-- **A relation's mentions are covered**: every key *and* every raw row member of `r` is a write of
the table `pw`.  This is `KeysCovered` (`OverlapKeySourceSpecs` §7) plus the row members
(`OverlapKeyReverseSpecs.RawMember`) — the form both `TapeOverlaps::merge`'s reverse and the round's
reverse land in. -/
def CovR (pw : PWMap) (r : TO) : Prop :=
  ∀ s : MTState, MentionedList r s → lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state

/-- `CovR`'s key half is `KeysCovered`. -/
theorem keysCovered_of_covR {pw : PWMap} {r : TO} (h : CovR pw r) : KeysCovered pw r :=
  fun s hs => h s (Or.inl hs)

/-- **The loop's invariant**: every state of the FSM's list has all its mentions covered. -/
def CovAll (pw : PWMap) (sts : List TOFSMState) : Prop :=
  ∀ st ∈ sts, CovR pw st.tape_overlaps

/-- **`CovAll` shrinks with the state list**. -/
theorem covAll_mono {pw : PWMap} {sts sts' : List TOFSMState}
    (hsub : ∀ st, st ∈ sts → st ∈ sts') (h : CovAll pw sts') : CovAll pw sts :=
  fun st hst => h st (hsub st hst)

/-- **An appended state keeps the invariant**, provided it is itself covered. -/
theorem covAll_append {pw : PWMap} {sts : List TOFSMState} {st : TOFSMState}
    (h : CovAll pw sts) (hst : CovR pw st.tape_overlaps) :
    CovAll pw (sts ++ [st]) := by
  intro s hs
  rcases List.mem_append.mp hs with hs' | hs'
  · exact h s hs'
  · rw [List.mem_singleton.mp hs']
    exact hst

/-- **The initial singleton list.** -/
theorem covAll_singleton {pw : PWMap} {st : TOFSMState}
    (h : CovR pw st.tape_overlaps) : CovAll pw [st] := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact h

/-- **The invariant at a member.** -/
theorem covAll_mem {pw : PWMap} {sts : List TOFSMState} (h : CovAll pw sts) {st : TOFSMState}
    (hst : st ∈ sts) : CovR pw st.tape_overlaps :=
  h st hst

/-! ## §2 The round's step

`OverlapRoundReverseSpecs.mentioned_transitionOverlaps_rev` is the round's reverse: everything the
result *mentions* (in the triple sense) is mentioned by the input, or is a state the round may
create (`AllowedRound`, the states the products of `sw.entries` write), or a disappeared state.  Two
residues make it a step for `CovR`:

* `RoundCov` — the `AllowedRound` and `disappeared_states` halves, i.e. "the states this round's
  products write / this round's deletions remove are writes of `pw`";
* `RoundRaw` — the raw half: a row member the round *introduces* (`RawMember` of the output but not
  of the input) is a write of `pw`.  `RoundRaw` is what the triple-level reverse cannot see (a raw
  member need not be a triple target, see the header), and is the one place the chain bridges the
  model's raw rows to `hws`.

The round also needs `Wf` of its input (`TapeOverlapsWfWhitelistSpecs.round_wf` gives `Wf` of the
output), which is why the loop carries `WfAll` alongside. -/

/-- **The round's first residue**: every state the round may create (`AllowedRound`) and every
state it deletes (`disappeared_states`) is covered by `pw`.  `AllowedRound`'s states are the states
the products of `sw.entries` write, so this is `hws`-flavoured: it says that the round's own inputs
(the states `sem` binds) are writes of the query's table `pw`. -/
def RoundCov (pw : PWMap) (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    (∀ s : MTState, AllowedRound st.tape_overlaps sw.entries s →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state) ∧
    (∀ s : MTState, s ∈ val.disappeared_states.elems →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state)

/-- **The round's second residue** (the raw half): a raw row member of the round's *output* that is
not one of its *input* is a write of `pw`.

**Session 120: discharged** on the `…_covMapAll` route —
`OverlapRawInsertionSpecs.rawMember_round_rev` is the raw reverse (an output member is an input
member, or a `RoundState` of the round's `states_written`), and
`OverlapRoundCovSplitSpecs.covR_round_map` no longer takes this hypothesis.  It remains a hypothesis
of the `RoundCov` route in this module (`covR_round`), which is kept only because the `RoundCov`
forms still compile.  These are exactly the states the round's insertions
(`touch`/`insert_direct_overlap`) put into a row, so this is the same statement `RoundCov`'s
`AllowedRound` half makes, read at the rows instead of at the optimizer's state list. -/
def RoundRaw (pw : PWMap) (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ s : MTState, RawMember tof.tape_overlaps s → ¬ RawMember st.tape_overlaps s →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state

/-- **One round, in the triple form** (`OverlapRoundReverseSpecs.mentionedCovered_round_rev` with its
two residues discharged from `RoundCov`).  Kept because it is the sharp statement of what the round
does to the *mentions*; the fixpoint below uses `covR_round`, its `MentionedList` form. -/
theorem mentionedCovered_round (pw : PWMap) (self : MTB) (verbose : Bool)
    (hcov : RoundCov pw self verbose) {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hin : MentionedCovered pw st.tape_overlaps) :
    MentionedCovered pw tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ :=
    AutomataBuilder.OffZeroAccFixpointSpecs.round_peel self st verbose tof h
  obtain ⟨hallow, hdis⟩ := hcov st sw val tof hsw hco h
  exact mentionedCovered_round_rev self st verbose sw val tof pw hsw hco h hwf hin hallow hdis

/-- **One round: `CovR` and `Wf` in, `CovR` and `Wf` out.**  A key of the output is a *mentioned*
state of the output (`mentioned_of_keyMem`), so it comes from the input's mentions
(`mentioned_transitionOverlaps_rev`) or from the round's two residue sets; a raw member is either an
old one (the input's `CovR`) or one the round introduced (`RoundRaw`). -/
theorem covR_round (pw : PWMap) (self : MTB) (verbose : Bool)
    (hcov : RoundCov pw self verbose) (hraw : RoundRaw pw self verbose) {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hin : CovR pw st.tape_overlaps) :
    CovR pw tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ :=
    AutomataBuilder.OffZeroAccFixpointSpecs.round_peel self st verbose tof h
  obtain ⟨hallow, hdis⟩ := hcov st sw val tof hsw hco h
  intro s hs
  rcases hs with hk | hr
  · -- a key is mentioned, so the triple-level reverse applies
    rcases mentioned_transitionOverlaps_rev self st verbose sw val tof hsw hco h hwf s
      (mentioned_of_keyMem hk) with h' | h' | h'
    · exact hin s (mentionedList_of_mentioned h')
    · exact hallow s h'
    · exact hdis s h'
  · -- a raw member: an old one, or one the round introduced
    by_cases hold : RawMember st.tape_overlaps s
    · exact hin s (Or.inr hold)
    · exact hraw st sw val tof hsw hco h s hr hold

/-- **The loop's per-state hypothesis**: every round succeeds, keeps `Wf` (given its input's), and
keeps `CovR` (given its input's `Wf` and coverage).  This is the shape
`OffZeroAccFixpointSpecs.RoundStepXW` has, with `XTotal` replaced by `CovR`. -/
def RoundStepCov (pw : PWMap) (self : MTB) (verbose : Bool) : Prop :=
  ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
    transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
      (Wf prev.tape_overlaps → Wf val.tape_overlaps) ∧
      (Wf prev.tape_overlaps → CovR pw prev.tape_overlaps → CovR pw val.tape_overlaps)

/-- **`RoundStepCov` from the residues**: every round succeeds, `RoundCov`/`RoundRaw` link its
created, deleted and newly-inserted states to `pw`, and `round_wf` keeps the representation
invariant. -/
theorem roundStepCov_of_residues (pw : PWMap) (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hcov : RoundCov pw self verbose) (hraw : RoundRaw pw self verbose) :
    RoundStepCov pw self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  obtain ⟨sw, opt, hsw, hco⟩ :=
    AutomataBuilder.OffZeroAccFixpointSpecs.round_peel self prev verbose val hval
  refine ⟨val, hval, fun hwf => ?_, fun hwf hin => ?_⟩
  · exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw hco
      hval hwf
  · exact covR_round pw self verbose hcov hraw hval hwf hin

/-! ## §3 The fixpoint

The invariant is `InvCov` (the loop's index points at a state, `CovAll` and `WfAll` hold of the
list), the termination bound `CounterBoundCov`; the step is `fsm_insert_spec` plus §1's container
lemmas, exactly as `OffZeroAccFixpointSpecs`' `InvXW` fixpoint.  `WfAll` is carried — and *produced*
— because the round's coverage step needs `Wf` of its input (`mentionedCovered_round`) and its
output is appended to the list (`wfAll_append`). -/

/-- The loop's invariant: the index points at a state, and every state of the list is covered
(`CovAll`) and well-formed (`WfAll`). -/
def InvCov (pw : PWMap) (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
    CovAll pw fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val

/-- **`InvCov` forgets the coverage half** — all a caller needs for `hpos`/`hins`/`hsucc` is the
index-to-state part, but at this modelling level it comes bundled. -/
theorem index_of_invCov {pw : PWMap} {fsm : TOFSM} {prev_idx : Std.Usize}
    (h : InvCov pw fsm prev_idx) :
    ∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev := by
  obtain ⟨prev, hget, -, -⟩ := h
  exact ⟨prev, hget⟩

/-- **The run-level termination bound**: at every state reachable with the loop's invariant the
round counter is below `Usize.max`.  A round need not append a state, so this is not a length bound
— it is a property of the run (`OffZeroAccFixpointSpecs.CounterBoundX`'s shape). -/
def CounterBoundCov (pw : PWMap) : Prop :=
  ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
    InvCov pw fsm prev_idx → round_no.val + 1 ≤ Std.Usize.max

/-- **`CovAll` survives `insert`** (`fsm_insert_spec`: the list is unchanged or gains the inserted
state at its end). -/
theorem covAll_insert {pw : PWMap} {fsm : TOFSM} {idx : Std.Usize} {val : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val = Result.ok (r, fsm'))
    (hc : CovAll pw fsm.fsm_states.val) (hval : CovR pw val.tape_overlaps) :
    CovAll pw fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx val r fsm' h
  · rw [hkeep]
    exact hc
  · rw [hpush]
    exact covAll_append hc hval

/-- **The round's insert phase**, given the invariant: `insert` either appends the round's state
(coverage and `Wf` of the appended state come from §2's step, and `covAll_append`/`wfAll_append`
finish) or keeps the list; the returned index is in range in the continuing branch, which is what
the next round's `get_state` needs (`hpos` supplies it in the `find_state` hit case). -/
theorem insertPhase_covAll
    (pw : PWMap)
    (f : TOFSM → Std.Usize → Std.Usize → Result (core.result.Result TOFSM CTErr))
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (val : TOFSMState)
    (hvalc : CovR pw val.tape_overlaps) (hvalw : Wf val.tape_overlaps)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hinv : InvCov pw fsm prev_idx)
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize), InvCov pw fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
        CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val) := by
  obtain ⟨prev, hget, hcovall, hwall⟩ := hinv
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues: the index has to be in range
    rename_i hupd
    have hnext : InvCov pw fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · refine ⟨val, ?_, ?_, ?_⟩
        · rw [hpush, hni]; simp
        · rw [hpush]; exact covAll_append hcovall hvalc
        · rw [hpush]; exact wfAll_append hwall hvalw
      · rcases hkeepcase with hfalse | ⟨i0, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i0 hfind
          refine ⟨st, ?_, ?_, ?_⟩
          · rw [hframe, hni]; exact hst
          · rw [hframe]; exact hcovall
          · rw [hframe]; exact hwall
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
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact ⟨hc1, hw1⟩

/-- **The fixpoint's `CovAll`.**  From `InvCov` at the start, every `Ok` result's state list is
covered.  The hypotheses: `hround` (§2's `RoundStepCov` — every round succeeds and keeps coverage
and `Wf`), and the container facts not available at this modelling level (`hpos`, `hins`) plus the
run-level bound `hsucc`. -/
theorem build_overlaps_fsm_loop_covAll
    (pw : PWMap)
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool)
    (hround : RoundStepCov pw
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
    (hsucc : CounterBoundCov pw) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      InvCov pw fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' →
          CovAll pw fsm'.fsm_states.val ∧ WfAll fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    unfold RoundStepCov at hround
    rw [hv] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max := hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hcovall, hwall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval, hstepw, hstepc⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hcval : CovR pw val.tape_overlaps :=
      hstepc hwfprev (covAll_mem hcovall hprevmem)
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨prev, hget, hcovall, hwall⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_covAll pw f fsm prev_idx rn1 val hcval hwval ni upd fsm1
        ⟨prev, hget, hcovall, hwall⟩ hins1 hpos hf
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
    unfold RoundStepCov at hround
    rw [hv'] at hround
    have hbound : round_no.val + 1 ≤ Std.Usize.max := hsucc fsm prev_idx round_no hpre
    obtain ⟨prev, hget, hcovall, hwall⟩ := hpre
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval, hstepw, hstepc⟩ := hround prev
    have hprevmem : prev ∈ fsm.fsm_states.val :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_mem fsm prev_idx prev
        (by rw [AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget])
    have hwfprev : Wf prev.tape_overlaps := wfAll_mem hwall hprevmem
    have hcval : CovR pw val.tape_overlaps :=
      hstepc hwfprev (covAll_mem hcovall hprevmem)
    have hwval : Wf val.tape_overlaps := hstepw hwfprev
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨prev, hget, hcovall, hwall⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_covAll pw f fsm prev_idx rn1 val hcval hwval ni upd fsm1
        ⟨prev, hget, hcovall, hwall⟩ hins1 hpos hf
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

The prefix is peeled with `OverlapBuildFSMSpecs.build_overlaps_fsm_peel`; the first state is
`TapeOverlapsFSMState::create`d out of the *seed* relation (`clone self.initial_overlaps`, the
identity), so the base case is "`pw` covers the seed" — `hcov0`, the seed half of the residue
(`OverlapKeySourceSpecs.keysCovered_of_declareInitial`'s `CovR` twin; the key half is already
available, the row-member half is not derived here). -/

/-- **`CovAll` and `WfAll` for the FSM `build_overlaps_fsm` builds.** -/
theorem build_overlaps_fsm_covAll (pw : PWMap) (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepCov pw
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
    (hsucc : CounterBoundCov pw) :
    CovAll pw fsm.fsm_states.val ∧ WfAll fsm.fsm_states.val := by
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
  have hst : fsm0.fsm_states.val = [initial] :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
  have hinv : InvCov pw fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX := by
    refine ⟨initial, ?_, ?_, ?_⟩
    · rw [hst]
      simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
    · rw [hst]
      exact covAll_singleton hcovinit
    · rw [hst]
      exact wfAll_singleton hwfinit
  exact (AutomataBuilder.OverlapBuildFSMSpecs.dspec_at_ok
    (build_overlaps_fsm_loop_covAll pw self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose hround hpos hins hsucc fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize hinv) hloop fsm
    rfl)

/-! ## §5 The merge and the final projection

`compile_tapes` hands the combo builder `global_overlaps1`, i.e. `TapeOverlapsFSM::merge` of the
FSM's states followed by `create_whitelist_for_offset … 0`.  Both are key-monotone *backwards*:
the merge over the states' relations is `TapeOverlaps::merge` over a `Vec` of them
(`OverlapMergeReverseSpecs.keyMem_merge_rev`), and the projection is
`OverlapWhitelistReverseSpecs.keyMem_create_whitelist_for_offset_rev`. -/

/-- **`TapeOverlapsFSM::merge` is `TapeOverlaps::merge` over the states' relations.**  The peel is
`MergeTripleSpecs.fsm_merge_triple`'s (`Slice::iter` → `merge_loop` → `merge`). -/
theorem fsm_merge_content (self : TOFSM) (r : TO)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r) :
    ∃ v : alloc.vec.Vec TO,
      v.val = self.fsm_states.val.map (fun st => st.tape_overlaps) ∧
        automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.merge at h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hiter : iter =
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ : core.slice.iter.Iter TOFSMState) := by
    unfold core.slice.Slice.iter at h3
    simp only [Result.ok.injEq] at h3
    exact h3.symm
  rw [hiter] at h4
  obtain ⟨ov, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
        core.slice.iter.Iter TOFSMState) = self.fsm_states.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  have hbound : (alloc.vec.Vec.new TO).val.length +
      (AutomataBuilder.LoopSpecs.remaining
        (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
          core.slice.iter.Iter TOFSMState)).length ≤ Std.Usize.max := by
    rw [hrem]
    have := self.fsm_states.property
    simp
  have hspec := AutomataBuilder.LoopSpecs.merge_loop_content_spec
    (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
      core.slice.iter.Iter TOFSMState) (alloc.vec.Vec.new TO) hbound
  have hov : ov.val = (self.fsm_states.val).map (fun st => st.tape_overlaps) := by
    have := AutomataBuilder.OverlapKeyFSMSpecs.dspec_value hspec h5
    rwa [hrem] at this
  exact ⟨ov, hov, h6⟩

/-- **`KeysCovered` transports from the FSM's states to its merge**: a key of the merge is a key or
a raw row member of one of the states' relations (`keyMem_merge_rev`), which is exactly what
`CovR` covers. -/
theorem keysCovered_fsm_merge {pw : PWMap} {fsm : TOFSM} {r : TO}
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hcov : CovAll pw fsm.fsm_states.val) : KeysCovered pw r := by
  obtain ⟨v, hval, h⟩ := fsm_merge_content fsm r hmerge
  -- a member of the merge's input list is one of the states' relations
  have hmem : ∀ t ∈ v.val, ∃ st ∈ fsm.fsm_states.val, st.tape_overlaps = t := by
    intro t ht
    rw [hval] at ht
    obtain ⟨st, hst, hst'⟩ := List.mem_map.mp ht
    exact ⟨st, hst, hst'⟩
  refine keysCovered_merge pw h ?_ ?_
  · intro t ht s hs
    obtain ⟨st, hst, hstt⟩ := hmem t ht
    rw [← hstt] at hs
    exact covAll_mem hcov hst s (Or.inl hs)
  · intro t ht s hs
    obtain ⟨st, hst, hstt⟩ := hmem t ht
    rw [← hstt] at hs
    exact covAll_mem hcov hst s (Or.inr hs)

/-- **`KeysCovered` survives the final projection** (`create_whitelist_for_offset … 0`): every key
the projection writes back is a key it was handed. -/
theorem keysCovered_create_whitelist_for_offset {pw : PWMap} {r w : TO} {wmap : MTStatesMap}
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (h : KeysCovered pw r) : KeysCovered pw w :=
  fun s hs =>
    h s (AutomataBuilder.OverlapWhitelistReverseSpecs.keyMem_create_whitelist_for_offset_rev r
      0#i64 (wmap, w) hwl s hs)

/-! ## §6 The headline

`SameWritesEndpointCombosSpecs`' `hkeys` is

    ∀ e ∈ overlaps.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state)

at the relation `compile_tapes` uses; `keysCovered_of_build_overlaps_fsm` produces exactly it
(`entriesCovered_of_keysCovered` is the conversion). -/

/-- **`hkeys` at the relation `compile_tapes` hands to the combos**: `build_overlaps_fsm`'s
`CovAll` (§4), the merge (§5) and the final projection (§5). -/
theorem keysCovered_of_build_overlaps_fsm {pw : PWMap} {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {r w : TO} {wmap : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepCov pw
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
    (hsucc : CounterBoundCov pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    KeysCovered pw w :=
  keysCovered_create_whitelist_for_offset hwl
    (keysCovered_fsm_merge hmerge
      (build_overlaps_fsm_covAll pw self verbose fsm hres hcov0 hwf0 hround hpos hins hsucc).1)

/-- **`hkeys` in the `entries` shape** (`SameWritesEndpointCombosSpecs`): `KeysCovered` read at the
relation's binding list. -/
theorem entriesCovered_of_keysCovered {pw : PWMap} {r : TO} (h : KeysCovered pw r) :
    ∀ e ∈ r.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state) :=
  AutomataBuilder.OverlapKeySourceSpecs.keysCovered_entries rfl h

/-- **The `hkeys` hypothesis of `SameWritesEndpointCombosSpecs`**, produced from the fixpoint: the
`…_of_compileTapes_overlaps` headlines take exactly this. -/
theorem hkeys_of_build_overlaps_fsm {pw : PWMap} {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {r w : TO} {wmap : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hcov0 : CovR pw self.initial_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hround : RoundStepCov pw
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
    (hsucc : CounterBoundCov pw)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w)) :
    ∀ e ∈ w.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state) :=
  entriesCovered_of_keysCovered
    (keysCovered_of_build_overlaps_fsm hres hcov0 hwf0 hround hpos hins hsucc hmerge hwl)

end AutomataBuilder.OverlapCovFixpointSpecs
