/-
The keep side, **payable**: `OffsetZeroEmpty` alone discharges the whitelist's sanction.

`OffZeroAccWhitelistZeroSpecs` restated the round's keep-side residue with the *offset* kept
(`WhitelistOkNeg` / `OldPairsKeepWlNeg`) and showed that it is the right shape, but that it was not
yet payable: `apply_whitelist` gates each removal on **two** tests (`tape_overlaps.rs:515-531`), the
whitelist's state set *and* its tape set, so an exclusion that ignores the tape gate is stronger than
the code.  `TapeOverlapsTripleGateSpecs` threaded the gate through the four whitelist loops.

This module puts the gated chain together:

| lemma | content |
|---|---|
| `WhitelistOkGate` / `OldPairsKeepWlGate` | the round's keep-side residue, *gated* form |
| `round_triple_keep_gate` | **the round keeps every triple its endpoints survive**, gated residue |
| `whitelistOkGate_zero_of_offsetZeroEmpty` | **`OffsetZeroEmpty` proves the residue at offset `0`** |
| `oldPairsKeepWlGate_of_offsetZeroEmpty` | … and therefore the round-level residue |
| `xTotal_keep_old_gate` / `xTotal_round_gate` | the round step for `XTotal` |
| `roundStepXW_of_rounds_gate` | **`RoundStepXW` from the round's success + `OffsetZeroEmpty`** |
| `pairClosedX_of_build_overlaps_fsm_zeroEmpty` | the assembly (ho‑63 item 1's `hwl`, discharged) |

### Why `OffsetZeroEmpty` is enough

`WhitelistOkGate` is only asked for a slot `(off', wos)` whose content has a member `t'` with
`t' ∉ wos` **and** `t'.tape_no ∈ wos.elems.map (·.tape_no)`.  At `o = 0#i64` (the pairs `XTotal`
carries) the two exclusions of `NotRemovedNeg` are:

* `p = source_state → 0 = off' → q ≠ t'` — an `off' = 0` slot is *empty*
  (`OffsetZeroEmpty`), so the tape premise is `t'.tape_no ∈ []`, absurd;
* `∀ i, -. off' = ok i → p = t' → 0 = i → q ≠ source_state` — `0 = i` forces `off' = 0`
  (`neg_eq_zero_iff`, the code's negation is the real one), and the same emptiness applies.

So *both* branches are vacuous, and the residue needs nothing of the whitelist beyond
`OffsetZeroEmpty val.whitelist_overlaps` — a *content* fact of `build_whitelist_overlaps`
(`OffZeroAccWhitelistZeroSpecs`: `insert_direct_overlap` never writes content at offset `0`; the
offset-`0` slots are the empty ones `validate_mutual_overlaps_for`'s `touch src 0` creates).

**Session 75 — this module's residues are superseded.**  `round_triple_keep_zero`
(`OffZeroAccNewPairsInsXSpecs`) discharges the keep side *outright*: `apply_whitelist_zero_kept`
(`TapeOverlapsTripleChainZeroMirrorSpecs` §4) says the whitelist removes no offset-`0` triple at all,
so `round_triple_keep_gate` with `whitelistOkGate_zero_of_offsetZeroEmpty` needs no
`OldPairsKeepWlGate` hypothesis and no round-level `OffsetZeroEmpty` hypothesis collection.  The
gated definitions and the `…_gate` step lemmas stay for the older chains' signatures only.
-/
import AutomataBuilder.OffZeroAccWhitelistZeroSpecs
import AutomataBuilder.TapeOverlapsTripleGateSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty neg_eq_zero_iff)
open AutomataBuilder.OffZeroAccFixpointSpecs
  (NewPairs RoundStepXW round_peel InvX CounterBoundX)

namespace AutomataBuilder.OffZeroAccTapeGateSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
    alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations

/-! ## §1 The round keeps every triple, with the gated residue -/

/-- **The round keeps every triple** (gated form of `round_triple_keep_neg`): the exclusions the
whitelist step needs are only asked of the slots whose tape set sanctions the member
(`apply_whitelist_triple_gate`). -/
theorem round_triple_keep_gate (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ (p q : MTState) (o : Std.I64),
      Triple st.tape_overlaps p q o →
      p ∉ val.disappeared_states.elems →
      q ∉ val.disappeared_states.elems →
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          t'.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off' t' p q o) →
      Triple tof.tape_overlaps p q o := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  rw [hswv] at hco
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  rw [hswv] at h20
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } :
      AutomataBuilder.TapeOverlapsTripleRoundSpecs.BMAPIter) := (Result.ok_injective h20).symm
  rw [hiter0] at h22
  obtain ⟨hmono1, hkey1⟩ :=
    AutomataBuilder.TapeOverlapsTripleRoundSpecs.transitionLoop0_triple istm sw.entries
      ({ entries := sw.entries }) rfl self nrip0 _ (nrip1, ov1) h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  intro p q o htri hp hq hwl
  have hov' : Triple ov p q o := by rw [hov]; exact htri
  have htri1 : Triple ov1 p q o := hmono1 p q o hov'
  have htri2 : Triple ov2 p q o :=
    AutomataBuilder.TapeOverlapsTripleRoundSpecs.transitionLoop1_triple
      val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems } :
        alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26 p q o htri1 hp hq
  have htri3 : Triple ov3 p q o :=
    AutomataBuilder.TapeOverlapsTripleGateSpecs.apply_whitelist_triple_gate ov2
      val.whitelist_overlaps verbose ov3 h30 (s := p) (x := q) (o := o)
      (fun source_state wrow hlk off' wos hin t' ht' hnot hgate =>
        hwl ov2 source_state wrow hlk off' wos hin t' ht' hnot hgate) htri2
  rw [htof', htof]
  exact htri3

/-! ## §2 The residue, and `OffsetZeroEmpty` proving it -/

/-- **The round's keep-side residue, gated form**: the whitelist's exclusions are asked only of the
slots whose (state, tape) pair the gate sanctions, at the offset `remove_overlaps_for` removes at. -/
def WhitelistOkGate (val : OptRes) (p q : MTState) (o : Std.I64) : Prop :=
  ∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
    lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
    ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
      Triple r₀ source_state t' off' → t' ∉ wos.elems →
      t'.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
      AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off' t' p q o

/-- **The round keeps the old pairs, uniformly in the state**, gated form. -/
def OldPairsKeepWlGate (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no → StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      WhitelistOkGate val p q 0#i64

/-- **`OffsetZeroEmpty` proves the gated residue at offset `0`** — the point of the gate.  Both
exclusions of `NotRemovedNeg` are vacuous: a nonzero slot's are (`neg_eq_zero_iff`), and an
offset-`0` slot is empty, so its tape premise is `t'.tape_no ∈ []`. -/
theorem whitelistOkGate_zero_of_offsetZeroEmpty {val : OptRes}
    (hze : OffsetZeroEmpty val.whitelist_overlaps) (p q : MTState) :
    WhitelistOkGate val p q 0#i64 := by
  intro r₀ ss wrow hlk off' wos hin t' ht' hnot hgate
  refine ⟨?_, ?_⟩
  · intro hp ho
    have hoff : off' = 0#i64 := ho.symm
    rw [hoff] at hin
    have hempty := hze ss wrow wos hlk hin
    rw [hempty] at hgate
    simp at hgate
  · intro i hi hp ho
    have hi0 : i = 0#i64 := ho.symm
    have hoff : off' = 0#i64 := (neg_eq_zero_iff off' i hi).mp hi0
    rw [hoff] at hin
    have hempty := hze ss wrow wos hlk hin
    rw [hempty] at hgate
    simp at hgate

/-- **The round-level residue from the whitelist's content**: nothing but `OffsetZeroEmpty` of every
round's whitelist is needed. -/
theorem oldPairsKeepWlGate_of_offsetZeroEmpty (self : MTB) (verbose : Bool)
    (hze : ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
      transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
      OffsetZeroEmpty val.whitelist_overlaps) :
    OldPairsKeepWlGate self verbose :=
  fun st sw val tof hsw hco h p q hp hq hne hsp hsq =>
    whitelistOkGate_zero_of_offsetZeroEmpty (hze st sw val tof hsw hco h) p q

/-! ## §3 The round step -/

/-- **`XTotal` keeps the old pairs across a round**, gated form. -/
theorem xTotal_keep_old_gate (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : determine_state_written st verbose = Result.ok sw)
    (hco : create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val))
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hx : XTotal st.tape_overlaps) :
    ∀ (p q : MTState), p.tape_no ≠ q.tape_no →
      StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      p ∉ val.disappeared_states.elems → q ∉ val.disappeared_states.elems →
      WhitelistOkGate val p q 0#i64 →
      Triple tof.tape_overlaps p q 0#i64 := by
  intro p q hne hp hq hpd hqd hwl
  exact round_triple_keep_gate self st verbose sw val tof hsw hco h p q 0#i64
    (hx p q hp hq hne) hpd hqd
    (fun r₀ ss wrow hlk off' wos hin t' ht' hnot hgate =>
      hwl r₀ ss wrow hlk off' wos hin t' ht' hnot hgate)

/-- **One round of the fixpoint: `XTotal` in, `XTotal` out**, with the gated residue. -/
theorem xTotal_round_gate (self : MTB) (verbose : Bool)
    (hwl : OldPairsKeepWlGate self verbose) (hnew : NewPairs self verbose)
    {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hx : XTotal st.tape_overlaps) :
    XTotal tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  intro p q hp hq hne
  by_cases hsp : StateMem st.tape_overlaps p
  · by_cases hsq : StateMem st.tape_overlaps q
    · have hpd :=
        AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf p hp
      have hqd :=
        AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf q hq
      exact xTotal_keep_old_gate self st verbose sw val tof hsw hco h hx p q hne hsp hsq hpd hqd
        (hwl st sw val tof hsw hco h p q hp hq hne hsp hsq)
    · exact hnew st sw val tof hsw hco h p q hp hq hne (Or.inr hsq)
  · exact hnew st sw val tof hsw hco h p q hp hq hne (Or.inl hsp)

/-- **The loop's per-state hypothesis**, gated form. -/
theorem round_spec_gate (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlGate self verbose) (hnew : NewPairs self verbose) :
    ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → XTotal val.tape_overlaps) := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hwf hx => xTotal_round_gate self verbose hwl hnew hval hwf hx⟩

/-! ## §4 `RoundStepXW`, discharged from the round's success -/

/-- **`RoundStepXW` from the round's success** plus the gated residue. -/
theorem roundStepXW_of_rounds_gate (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlGate self verbose) (hnew : NewPairs self verbose) :
    RoundStepXW self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  refine ⟨val, hval, fun hwf hx => xTotal_round_gate self verbose hwl hnew hval hwf hx, ?_⟩
  intro hwf
  obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
  exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw hco
    hval hwf

/-! ## §5 The assembly -/

/-- **The assembly with `OffsetZeroEmpty` as the only keep-side residue.**  The same as
`OffZeroAccWhitelistZeroSpecs.pairClosedX_of_build_overlaps_fsm_zero`, but `hwl` (the whitelist's
sanction) is *discharged*: the hypothesis is the whitelist's content
(`OffsetZeroEmpty`), which `build_whitelist_overlaps`'s insert guard supplies. -/
theorem pairClosedX_of_build_overlaps_fsm_zeroEmpty {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hze : ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
      transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
      OffsetZeroEmpty val.whitelist_overlaps)
    (hnew : NewPairs self verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX)
    (hco : AutomataBuilder.OffZeroAccSpecs.Cohab mtsm fsm.fsm_states.val)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwlr : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  AutomataBuilder.OffZeroAccFixpointSpecs.pairClosedX_of_build_overlaps_fsm_wf hres hx0 hwf0
    (roundStepXW_of_rounds_gate self verbose hok
      (oldPairsKeepWlGate_of_offsetZeroEmpty self verbose hze) hnew)
    hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccTapeGateSpecs
