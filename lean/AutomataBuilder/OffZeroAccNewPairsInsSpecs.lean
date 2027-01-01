/-
`NewPairs`, sharpened: the round's **insertion phase** is the only place a new pair can come from.

`OffZeroAccFixpointSpecs.NewPairs` (`xTotal_of_round`'s `hnew`) is the last semantic residue of the
keep side: a cross-tape pair of a round's *output* with an endpoint the round's *input* does not
contain is an offset-`0` triple of the output.  It is stated about `transition_overlaps`'s result,
so it silently bundles three steps:

1. the insertion phase (`transition_overlaps_loop0`), which grows the relation;
2. the deletions (`transition_overlaps_loop1`, `delete_state` on `val.disappeared_states`);
3. the whitelist (`apply_whitelist` on `val.whitelist_overlaps`).

Only (1) can *create* a pair, so (2) and (3) are bookkeeping — and at offset `0` the whitelist's
bookkeeping is *vacuous*: an offset-`0` slot of `build_whitelist_overlaps` is empty (session 66's
`WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`), and `apply_whitelist` only removes a
target whose **tape** the whitelist's slot names (`tape_overlaps.rs:515-531`).  This module therefore
separates the three, and `NewPairsIns` below is the residue that is left:

| lemma | content |
|---|---|
| `NewPairsIns` (§1) | **the residue, on the insertion phase alone**: a cross-tape pair of `transition_overlaps_loop0`'s output not present in the round's input is an offset-`0` triple of that output.  Session 69 split it into the two classes below (`OffZeroAccNewPairsInsCasesSpecs`) |
| `NewPairsWf` (§1) | `NewPairs` with the round's `Wf` at hand (the fixpoint carries it: `RoundStepXW`'s first component, so this is *weaker* than `NewPairs`) |
| `newPairs_of_wfAll` (§1) | `NewPairs` from `NewPairsWf` + `∀ st, Wf st.tape_overlaps` (the global form, for call sites that have it) |
| §2 | **the whitelist's contribution at offset `0` is nothing**: `apply_whitelist` gates each removal on its tape set, so an *empty* offset-`0` slot can remove nothing (`OffZeroAccTapeGateSpecs.whitelistOkGate_zero_of_offsetZeroEmpty`) |
| **`newPairsWf_of_ins`** (§3) | **the round's residue follows from the insertion phase's**: the peel of `transition_overlaps`, `apply_whitelist_subset` + `transitionLoop1_no_occurs` for the pair's non-disappearance, `transitionLoop1_triple` for the deletions, `apply_whitelist_triple_gate` for the whitelist |
| `xTotal_round_ins` / `round_spec_ins` / `roundStepXW_ins` (§4) | the `XTotal` step and the fixpoint's per-state hypothesis, with the new residue |
| **`pairClosedX_of_build_overlaps_fsm_ins`** (§5) | **the assembly**: the same chain as `OffZeroAccKeepClosedSpecs.pairClosedX_of_build_overlaps_fsm_closed`, with `hnew` replaced by `NewPairsIns` |

### What `NewPairsIns` still asks, and why it is not a container fact

`NewPairsIns` is not derivable from the value layer, and it is worth recording *where* its two
halves stand (measured on the 51 instances of `/workspace/measure58`, ho‑59–ho‑61; nothing here is
proved by this module):

> **Since session 69 the split is formal.**  `TapeOverlapsTripleSourceRoundSpecs`
> (`transitionLoop0_stateMem` / `transitionLoop0_target`) says where a new endpoint comes from, and
> `OffZeroAccNewPairsInsCasesSpecs` states the two classes as `NewPairsInsOldNew` and
> `NewPairsInsBothNew` with `newPairsIns_of_cases` proving that together they imply `NewPairsIns`
> (plus `newPairsWf_of_cases` at the level §4/§5 consume).  The two bullets below are exactly those
> two definitions, in prose.

* **an old endpoint against a new one.**  Let `out = ⟨tn, c⟩` be the state a product writes and `t`
  one of that product's terms.  The round calls
  `propagate_overlap (termState t) out (-. t.position)`; its second half
  (`insert_overlaps_for out (termState t) t.position`) chains through `termState t`'s row, so

      Triple st.tape_overlaps (termState t) z k  →  Triple ov1 out z (t.position + k)   (*)

  which is `TapeOverlapsTripleChainRoundSpecs.triple_round_chain` with `sso = t.position + k`.  So
  a *new* row `out` gets an offset-`0` triple exactly when the input already had the offset
  `k = -. t.position`, i.e. when the input state's row holds the pair at the term's own shift.  That
  is a statement about the *products* (the term's position is where `out` sits relative to its
  input), not about the containers: nothing in the tree relates `t.position` to the offsets in
  `st.tape_overlaps`, so the old half of `NewPairsIns` is provable only on top of the product layer
  (session-48 item 4's `hwf`/`ComboWellFormed`, ho‑59's "position-`0` term in a writing rule", the
  half that measured *zero* failures).  `TapeOverlapsTripleSourceSpecs` starts the *other*
  prerequisite — "which states can the insertion make rows" — at its bottom
  (`insertDirect_triple_source`: at most the inserted pair's own two states).
* **both endpoints new.**  `(*)` needs an input triple, so it is useless for a pair whose *other*
  endpoint is also created by this round; and a state absent from `st.tape_overlaps`'s rows cannot
  be the target of a `st` triple either (`insert_direct_overlap` writes both rows, so the relation's
  targets are rows).  Such a pair can only be recovered from the *next* round, where the endpoint is
  old — ho‑64/ho‑65's "two rounds composed".  This is the half that measured as the only miss of the
  one-step derivation, and it is the piece `Cohab` and `NewPairsIns` share.

**One caveat on what the measurement covers.**  `/workspace/measure58` verified `XTotal` on every
round's *output*, i.e. `NewPairs` after the deletions and the whitelist.  `NewPairsIns` is asked one
step earlier, so it also covers a pair of the insertion phase's output that the round's deletions
remove afterwards (an endpoint that is a *target* rather than a written state can be a disappeared
state; a written state cannot, `OverlapKeyOptimizationsSpecs
.create_optimizations_disappeared_not_written`).  So `NewPairsIns` is marginally stronger than what
was measured.  If that gap ever matters, add `p ∉ val.disappeared_states.elems ∧ q ∉
val.disappeared_states.elems` (with `val` a parameter of the residue, as `create_optimizations`'
result) to its hypotheses: the carry in §3 derives them from the *output*'s occurrence anyway, so
nothing else below changes.
-/
import AutomataBuilder.OffZeroAccKeepClosedSpecs
import AutomataBuilder.TapeOverlapsRoundOccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal Cohab)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty neg_eq_zero_iff)
open AutomataBuilder.OffZeroAccFixpointSpecs
  (NewPairs RoundStepXW round_peel InvX CounterBoundX)

namespace AutomataBuilder.OffZeroAccNewPairsInsSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTProd := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTProd alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTProd) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev transition_overlaps_loop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations

/-! ## §1 The two residues

`NewPairsIns` is spelled against the insertion phase's output, i.e. it is the `NewPairs` statement
one step earlier in `transition_overlaps`; its parameters mirror `InsWf`
(`TapeOverlapsRoundOccSpecs`), which is the same peel for the `Wf` invariant.  `NewPairsWf` is
`NewPairs` with the round's `Wf` in hand — *weaker*, since `RoundStepXW` carries `Wf` anyway, and
`Wf` only enters through the endpoints' non-disappearance. -/

/-- **The round's new pairs, on the insertion phase alone.**  A cross-tape pair of
`transition_overlaps_loop0`'s output of which at least one endpoint is absent from the round's input
is an offset-`0` triple of that output. -/
def NewPairsIns (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter0 self istm nrip0
        st.tape_overlaps = Result.ok (nrip1, ov1) →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      Triple ov1 p q 0#i64

/-- **`NewPairs`, with the round's `Wf` at hand.**  `Wf st.tape_overlaps` is the fixpoint invariant
(`RoundStepXW`'s first component, `OffZeroAccFixpointWfSpecs`), not a residue; it is what makes the
pair's endpoints provably non-disappeared, so this statement is `NewPairs` minus that step. -/
def NewPairsWf (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw →
    automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val) →
    automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof) →
    Wf st.tape_overlaps →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      Triple tof.tape_overlaps p q 0#i64

/-- **`NewPairs` from `NewPairsWf`** when the relation's `Wf` is known globally (the form
`TapeOverlapsRoundOccSpecs.oldPairsKeep_of_whitelist` takes for the keep side). -/
theorem newPairs_of_wfAll (self : MTB) (verbose : Bool)
    (h : NewPairsWf self verbose) (hwf : ∀ (st : TOFSMState), Wf st.tape_overlaps) :
    NewPairs self verbose :=
  fun st sw val tof hsw hco htof p q hp hq hne hnew =>
    h st sw val tof hsw hco htof (hwf st) p q hp hq hne hnew

/-! ## §2 The whitelist contributes nothing at offset `0`

`apply_whitelist` gates every removal on **two** tests (`tape_overlaps.rs:515-531`): the target must
be outside the whitelist's state set *and* its tape must be in the whitelist's tape set.  So the
obligation a carried `0`-triple meets is the *gated* one (`WhitelistOkGate`,
`OffZeroAccTapeGateSpecs`), and it is discharged outright by `OffsetZeroEmpty`: an `off' = 0` slot is
empty, hence its tape set gives no positive membership
(`OffZeroAccTapeGateSpecs.whitelistOkGate_zero_of_offsetZeroEmpty`).  The ungated `WhitelistOkNeg`
form is *not* dischargeable this way — the empty slot is consistent with `t' ∉ wos.elems`, and it is
the tape gate that supplies the contradiction. -/

/-! ## §3 The carry: the round's residue follows from the insertion phase's

The peel is `TapeOverlapsTripleRoundSpecs.round_triple_keep_neg`'s (the round is
`determine_state_written` → clone → `loop0` → `loop1` → `apply_whitelist`), and the three steps are
the keep side's:

* the endpoints do not disappear: `apply_whitelist_subset` carries the pair's occurrence back to the
  deletion's output, and `transitionLoop1_no_occurs` says a deleted state has no occurrence there
  (this is `round_disappeared_not_occurs`, whose `Wf` premise is the insertion phase's, `insWf`);
* the deletions keep the triple: `transitionLoop1_triple`, whose two exclusions are exactly those
  non-disappearances;
* the whitelist keeps it: `apply_whitelist_triple_gate` with §2's sanction, from
  `WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`. -/

/-- **The round's new pairs, from the insertion phase's.**  `NewPairsIns` is the only hypothesis:
the deletions and the whitelist are handled here (the whitelist through the code, §2). -/
theorem newPairsWf_of_ins (self : MTB) (verbose : Bool) (hins : NewPairsIns self verbose) :
    NewPairsWf self verbose := by
  intro st sw val tof hsw hco h hwf p q hp hq hne hnew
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
    hins st sw istm nrip0 ({ entries := sw.entries } : BMAPIter) nrip1 ov1 rfl h22 p q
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

/-! ## §4 The `XTotal` step and the fixpoint's per-state hypothesis

`OffZeroAccWhitelistZeroSpecs.xTotal_round_zero` / `round_spec_zero` /
`OffZeroAccTapeGateSpecs.roundStepXW_of_rounds_gate`, with `hnew : NewPairsWf` — the fixpoint
already threads the round's `Wf` into the `XTotal` step, so nothing else changes. -/

/-- **One round of the fixpoint: `XTotal` in, `XTotal` out**, with the insertion-phase residue. -/
theorem xTotal_round_ins (self : MTB) (verbose : Bool)
    (hwl : AutomataBuilder.OffZeroAccTapeGateSpecs.OldPairsKeepWlGate self verbose)
    (hnew : NewPairsWf self verbose)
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
      exact AutomataBuilder.OffZeroAccTapeGateSpecs.xTotal_keep_old_gate self st verbose sw
        val tof hsw hco h hx p q hne hsp hsq hpd hqd
        (hwl st sw val tof hsw hco h p q hp hq hne hsp hsq)
    · exact hnew st sw val tof hsw hco h hwf p q hp hq hne (Or.inr hsq)
  · exact hnew st sw val tof hsw hco h hwf p q hp hq hne (Or.inl hsp)

/-- **The loop's per-state hypothesis**, with the insertion-phase residue. -/
theorem round_spec_ins (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : AutomataBuilder.OffZeroAccTapeGateSpecs.OldPairsKeepWlGate self verbose)
    (hnew : NewPairsWf self verbose) :
    ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → XTotal val.tape_overlaps) := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hwf hx => xTotal_round_ins self verbose hwl hnew hval hwf hx⟩

/-- **`RoundStepXW` from the round's success** plus the insertion-phase residue. -/
theorem roundStepXW_of_rounds_ins (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : AutomataBuilder.OffZeroAccTapeGateSpecs.OldPairsKeepWlGate self verbose)
    (hnew : NewPairsWf self verbose) :
    RoundStepXW self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  refine ⟨val, hval, fun hwf hx => xTotal_round_ins self verbose hwl hnew hval hwf hx, ?_⟩
  intro hwf
  obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
  exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw hco
    hval hwf

/-! ## §5 The assembly

`OffZeroAccTapeGateSpecs.pairClosedX_of_build_overlaps_fsm_zeroEmpty` with

* `hze` := `WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations` (session 66), and
* `hnew` := `NewPairsIns` (this module, through §3/§4). -/

/-- **The assembly, with the new-pair residue on the insertion phase.**  The semantic hypotheses are
`hnew` (`NewPairsIns` — the insertion phase's accumulation) and `hco` (`Cohab` of the final FSM,
ho‑59 finding 2); everything else is the fixpoint plumbing of session 48's item 4. -/
theorem pairClosedX_of_build_overlaps_fsm_ins {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hnew : NewPairsIns self verbose)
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
    (hco : Cohab mtsm fsm.fsm_states.val)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwlr : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  AutomataBuilder.OffZeroAccFixpointSpecs.pairClosedX_of_build_overlaps_fsm_wf hres hx0 hwf0
    (roundStepXW_of_rounds_ins self verbose hok
      (fun st sw val tof _ hco' _ p q _ _ _ _ _ =>
        AutomataBuilder.OffZeroAccTapeGateSpecs.whitelistOkGate_zero_of_offsetZeroEmpty
          (AutomataBuilder.WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations st sw verbose
            val hco') p q)
      (newPairsWf_of_ins self verbose hnew))
    hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccNewPairsInsSpecs
