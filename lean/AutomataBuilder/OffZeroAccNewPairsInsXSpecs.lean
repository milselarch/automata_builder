/-
The round-level (`NewPairsWf`) chain with the product-level residue — and the keep side **proved**.

`OffZeroAccNewPairsInsPos0Specs` reduced `NewPairsIns` to a product-level residue (`InsOldNewPos0`)
plus the both-new half, at the *insertion phase*'s level, with the phase input's `XTotal` and `INV₀`
among the hypotheses.  This module carries that to the round level, i.e. to the loop's per-state
hypothesis `OffZeroAccFixpointI0Specs.RoundStepXWI`:

| lemma | content |
|---|---|
| `NewPairsWfX` (§1) | the round-level new-pairs residue: `NewPairsWf` with `Wf`/`XTotal`/`INV0` of the round's *input* |
| **`newPairsWfX_of_insX`** (§2) | the round-level residue from the insertion phase's: the `transition_overlaps` peel, `apply_whitelist_subset` + `transitionLoop1_no_occurs` for the pair's non-disappearance, `transitionLoop1_triple` for the deletions, and `apply_whitelist_zero_kept` for the whitelist |
| **`round_triple_keep_zero`** (§3) | **the keep side, with no residue at all**: an offset-`0` triple whose endpoints survive the deletions is kept by the round — `round_triple_keep_gate` with the gate discharged by `OffsetZeroEmpty` (`whitelistOkGate_zero_of_offsetZeroEmpty`) |
| `xTotal_keep_old_zero` (§3) | the same for a pair of the round's input (`XTotal`'s keep side) |
| **`xTotal_round_pos0`** (§4) | **one round: `XTotal` in, `XTotal` out**, from `Wf`/`XTotal`/`INV₀` of the input and the round-level residue — keep side proved (§3), new side the residue |
| **`roundStepXWI_of_rounds_pos0`** (§5) | **`RoundStepXWI` from the round's success + `InsOldNewPos0` + the both-new half**: `XTotal` is §4, `Wf` is `round_wf`, `INV₀` is `round_symm0` |
| `pairClosedX_of_build_overlaps_fsm_pos0` (§5) | the assembly, with `hi0 : INV0 self.initial_overlaps` as the only new initial condition |

### What is left after this module

Two residues, both product/co-existence layer, and nothing else:

* `InsOldNewPos0` — the product fact (ho‑59: a position-`0` term in the writing rule, measured by
  `measure58/pos0.py`);
* `NewPairsInsBothNewX` — ho‑64/65's "two rounds composed" (a pair whose *both* endpoints are new to
  the round can only be recovered once one of them is old), the half `Cohab` shares.

The **keep side is residue-free** from here on: `OldPairsKeep` / `OldPairsKeepWl` /
`OldPairsKeepWlNeg` / `OldPairsKeepWlGate` are all superseded by `round_triple_keep_zero`, because
session 74's `apply_whitelist_zero_kept` shows the whitelist removes *no* offset-`0` triple at all
(its offset-`0` slots are empty, `offsetZeroEmpty_createOptimizations`) — the tape gate does the work
the earlier residues were asking for.  Those definitions stay in the tree for the older chains'
signatures.
-/
import AutomataBuilder.OffZeroAccNewPairsInsPos0Specs
import AutomataBuilder.OffZeroAccFixpointI0Specs
import AutomataBuilder.OffZeroAccTapeGateSpecs
import AutomataBuilder.TapeOverlapsWfWhitelistSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal Cohab)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty)
open AutomataBuilder.OffZeroAccFixpointSpecs (InvX CounterBoundX round_peel)
open AutomataBuilder.OffZeroAccFixpointI0Specs (RoundStepXWI)
open AutomataBuilder.OffZeroAccNewPairsInsPos0Specs (NewPairsInsX NewPairsInsBothNewX
  InsOldNewPos0 newPairsInsX_of_pos0)
open AutomataBuilder.TapeOverlapsWfWhitelistSpecs (round_wf)
open AutomataBuilder.TapeOverlapsRoundOccSpecs (round_disappeared_not_occurs)
open AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs (INV0 round_symm0)

namespace AutomataBuilder.OffZeroAccNewPairsInsXSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps

/-! ## §1 The round-level residue -/

/-- **The round's new pairs, with the round input's invariants.**  `OffZeroAccNewPairsInsSpecs.NewPairsWf`
plus `XTotal` and `INV0` of the round's input relation: the one-new half chains through an input
triple at offset `0` (`InsOldNewPos0`), and those two invariants are where it comes from. -/
def NewPairsWfX (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose = Result.ok sw →
    automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    Wf st.tape_overlaps → XTotal st.tape_overlaps → INV0 st.tape_overlaps →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      Triple tof.tape_overlaps p q 0#i64

/-! ## §2 The carry: the round's residue from the insertion phase's

`OffZeroAccNewPairsInsSpecs.newPairsWf_of_ins` with the phase input's two invariants threaded into the
residue's application. -/

/-- **The round's new pairs, from the insertion phase's** (`NewPairsInsX` at the phase input). -/
theorem newPairsWfX_of_insX (self : MTB) (verbose : Bool) (hins : NewPairsInsX self verbose) :
    NewPairsWfX self verbose := by
  intro st sw val tof hsw hco h hwf hx0 hinv0 p q hp hq hne hnew
  simp only [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps] at h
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
  have hswv : swv = sw := Result.ok_injective (h14.symm.trans hsw)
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
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := (Result.ok_injective h20).symm
  rw [hiter0] at h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } : MTSetIter) :=
    (Result.ok_injective h24).symm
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
  -- the insertion phase's `Wf` (the peel's input is the state's own relation)
  rw [hov] at h22
  have hwf1 : Wf ov1 :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.insWf self st verbose sw istm nrip0
      ({ entries := sw.entries } : BMAPIter) nrip1 ov1 rfl h22 hwf
  -- the end of the round, read at the pair
  rw [htof', htof] at hp hq
  -- `apply_whitelist` only removes, so the pair occurs in the deletion's output
  obtain ⟨yp, op, htp⟩ := hp
  obtain ⟨yq, oq, htq⟩ := hq
  have htp2 : Triple ov2 p yp op :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.apply_whitelist_subset ov2
      val.whitelist_overlaps verbose ov3 h30 p yp op htp
  have htq2 : Triple ov2 q yq oq :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.apply_whitelist_subset ov2
      val.whitelist_overlaps verbose ov3 h30 q yq oq htq
  -- hence neither endpoint is a disappeared state
  have hpd : p ∉ val.disappeared_states.elems :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_no_occurs
      val.disappeared_states.elems ({ elems := val.disappeared_states.elems } : MTSetIter) rfl
      ov1 ov2 h26 hwf1 p ⟨yp, op, htp2⟩
  have hqd : q ∉ val.disappeared_states.elems :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_no_occurs
      val.disappeared_states.elems ({ elems := val.disappeared_states.elems } : MTSetIter) rfl
      ov1 ov2 h26 hwf1 q ⟨yq, oq, htq2⟩
  -- the pair occurs in the insertion phase's output too (the deletions only remove)
  have htp1 : Triple ov1 p yp op :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_subset
      val.disappeared_states.elems ({ elems := val.disappeared_states.elems } : MTSetIter) rfl
      ov1 ov2 h26 hwf1 p yp op htp2
  have htq1 : Triple ov1 q yq oq :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_subset
      val.disappeared_states.elems ({ elems := val.disappeared_states.elems } : MTSetIter) rfl
      ov1 ov2 h26 hwf1 q yq oq htq2
  -- the insertion phase's triple, then the deletions, then the whitelist
  have htri1 : Triple ov1 p q 0#i64 :=
    hins st sw istm nrip0 ({ entries := sw.entries } : BMAPIter) nrip1 ov1 rfl h22 hx0 hinv0 p q
      ⟨yp, op, htp1⟩ ⟨yq, oq, htq1⟩ hne hnew
  have htri2 : Triple ov2 p q 0#i64 :=
    AutomataBuilder.TapeOverlapsTripleRoundSpecs.transitionLoop1_triple
      val.disappeared_states.elems ({ elems := val.disappeared_states.elems } : MTSetIter) rfl
      ov1 ov2 h26 p q 0#i64 htri1 hpd hqd
  have hze : OffsetZeroEmpty val.whitelist_overlaps :=
    AutomataBuilder.WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations st sw verbose val
      hco
  have hwl : AutomataBuilder.OffZeroAccTapeGateSpecs.WhitelistOkGate val p q 0#i64 :=
    AutomataBuilder.OffZeroAccTapeGateSpecs.whitelistOkGate_zero_of_offsetZeroEmpty hze p q
  have htri3 : Triple ov3 p q 0#i64 :=
    AutomataBuilder.TapeOverlapsTripleGateSpecs.apply_whitelist_triple_gate ov2
      val.whitelist_overlaps verbose ov3 h30 (s := p) (x := q) (o := 0#i64)
      (fun ss wrow hlk off' wos hin t' ht' hnot hgate =>
        hwl ov2 ss wrow hlk off' wos hin t' ht' hnot hgate)
      htri2
  rw [htof', htof]
  exact htri3


/-! ## §3 The keep side, with no residue

Session 74's `apply_whitelist_zero_kept` says the whitelist removes **no** offset-`0` triple at all
(its offset-`0` slots are empty, `offsetZeroEmpty_createOptimizations`; a removal also needs the
member's tape in the slot's set).  So the keep side of `XTotal`'s step needs nothing of the
whitelist: `round_triple_keep_gate` with the gated obligation discharged by
`whitelistOkGate_zero_of_offsetZeroEmpty`.  That supersedes `OldPairsKeep`, `OldPairsKeepWl`,
`OldPairsKeepWlNeg` and `OldPairsKeepWlGate` for this chain. -/

/-- **The round keeps every offset-`0` triple whose endpoints survive the deletions** — no whitelist
residue. -/
theorem round_triple_keep_zero (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val))
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hze : OffsetZeroEmpty val.whitelist_overlaps) :
    ∀ (p q : MTState), Triple st.tape_overlaps p q 0#i64 →
      p ∉ val.disappeared_states.elems → q ∉ val.disappeared_states.elems →
      Triple tof.tape_overlaps p q 0#i64 := by
  intro p q htri hp hq
  exact AutomataBuilder.OffZeroAccTapeGateSpecs.round_triple_keep_gate self st verbose sw val tof
    hsw hco h p q 0#i64 htri hp hq
    (fun r₀ source_state wrow hlk off' wos hin t' ht' hnot hgate =>
      AutomataBuilder.OffZeroAccTapeGateSpecs.whitelistOkGate_zero_of_offsetZeroEmpty hze p q
        r₀ source_state wrow hlk off' wos hin t' ht' hnot hgate)

/-- **`XTotal`'s keep side**: a cross-tape pair of the round's input, neither endpoint a disappeared
state, survives to the round's output at offset `0`. -/
theorem xTotal_keep_old_zero (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val))
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hx : XTotal st.tape_overlaps)
    (hze : OffsetZeroEmpty val.whitelist_overlaps) :
    ∀ (p q : MTState), p.tape_no ≠ q.tape_no →
      StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      p ∉ val.disappeared_states.elems → q ∉ val.disappeared_states.elems →
      Triple tof.tape_overlaps p q 0#i64 := by
  intro p q hne hp hq hpd hqd
  exact round_triple_keep_zero self st verbose sw val tof hsw hco h hze p q
    (hx p q hp hq hne) hpd hqd

/-! ## §4 One round of the fixpoint -/

/-- **One round: `XTotal` in, `XTotal` out** — the keep side proved (§3), the new side the round-level
residue (`NewPairsWfX`), with `Wf`, `XTotal` and `INV₀` of the round's input. -/
theorem xTotal_round_pos0 (self : MTB) (verbose : Bool)
    (hnew : NewPairsWfX self verbose)
    {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hx : XTotal st.tape_overlaps) (hinv0 : INV0 st.tape_overlaps) :
    XTotal tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  intro p q hp hq hne
  by_cases hsp : StateMem st.tape_overlaps p
  · by_cases hsq : StateMem st.tape_overlaps q
    · exact xTotal_keep_old_zero self st verbose sw val tof hsw hco h hx
        (AutomataBuilder.WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations st sw verbose
          val hco)
        p q hne hsp hsq
        (round_disappeared_not_occurs self st verbose sw val tof hsw hco h hwf p hp)
        (round_disappeared_not_occurs self st verbose sw val tof hsw hco h hwf q hq)
    · exact hnew st sw val tof hsw hco h hwf hx hinv0 p q hp hq hne (Or.inr hsq)
  · exact hnew st sw val tof hsw hco h hwf hx hinv0 p q hp hq hne (Or.inl hsp)

/-! ## §5 The per-state hypothesis and the assembly -/

/-- **`RoundStepXWI` from the round's success + the product-level residue + the both-new half.**
`XTotal`'s step is §4 (whose `INV₀` hypothesis is why `RoundStepXWI`'s first conjunct takes it), `Wf`'s
is `round_wf`, `INV₀`'s is `round_symm0`. -/
theorem roundStepXWI_of_rounds_pos0 (self : MTB) (verbose : Bool)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hpos0 : InsOldNewPos0 self verbose) (hboth : NewPairsInsBothNewX self verbose) :
    RoundStepXWI self verbose := by
  have hins : NewPairsInsX self verbose :=
    newPairsInsX_of_pos0 self verbose hlo hhi hpos0 hboth
  have hnew : NewPairsWfX self verbose := newPairsWfX_of_insX self verbose hins
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  refine ⟨val, hval, ?_, ?_, ?_⟩
  · intro hwf
    obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
    exact round_wf self prev verbose sw opt val hsw hco hval hwf
  · intro hwf hinv0
    obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
    exact round_symm0 self prev verbose sw opt val hsw hco hval hwf hinv0
  · intro hwf hx hinv0
    exact xTotal_round_pos0 self verbose hnew hval hwf hx hinv0

/-- **The assembly**: `build_overlaps_fsm`'s three invariants + the final FSM's `Cohab` + the merge and
the whitelist projection ⟹ `PairClosedX`, from the round's success, the product-level one-new residue
and the both-new half.  The only initial conditions beyond the old ones are `hwf0` and
`hi0 : INV0 self.initial_overlaps`. -/
theorem pairClosedX_of_build_overlaps_fsm_pos0 {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hi0 : INV0 self.initial_overlaps)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hpos0 : InsOldNewPos0 self verbose) (hboth : NewPairsInsBothNewX self verbose)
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
  AutomataBuilder.OffZeroAccFixpointI0Specs.pairClosedX_of_build_overlaps_fsm_wfi0 hres hx0 hwf0
    hi0 (roundStepXWI_of_rounds_pos0 self verbose hlo hhi hok hpos0 hboth)
    hpos hins hsucc hco hmerge hwl hw

end AutomataBuilder.OffZeroAccNewPairsInsXSpecs
