/-
The round step for the **pair invariant** (`XAll` + `WfAll`), and `OldPairsKeep` split.

`OffZeroAccFixpointSpecs` threads `XAll` and `WfAll` through the fixpoint and takes one hypothesis
per round, `RoundStepXW`: the round succeeds and, given `Wf` of its input, keeps both `XTotal` and
`Wf`.  `Wf` of the *input* is what `TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs` needs —
the `p ∉ disappeared` conjuncts of `OldPairsKeep` are **not** a residue any more — so the keep half of
`XTotal`'s step reduces to the whitelist's sanction alone (`OldPairsKeepWl`).  This module assembles
that reduction:

| lemma | content |
|---|---|
| `oldPairsKeep_of_wf_whitelist` | `OldPairsKeep` from `OldPairsKeepWl` + `∀ st, Wf st.tape_overlaps` (the old shape, kept for compatibility with `TapeOverlapsRoundOccSpecs`) |
| `xTotal_round_wf` | **the round step with the representation hypothesis**: `XTotal` out, from `Wf st.tape_overlaps`, `XTotal st.tape_overlaps`, `OldPairsKeepWl` and `NewPairs` |
| `round_spec_wf` | the same, in the loop's per-state `∃` shape (a `Wf`-carrying `round_spec`) |
| **`roundStepXW`** | **`RoundStepXW`** from the round's success, the two residues and the round's `Wf` step |

### What the loop needs, and what is still owed

`roundStepXW` takes `hwfround : Wf prev → Wf val` per round as a hypothesis — **the round's `Wf`
preservation**, the only piece of `RoundStepXW` not produced here.  It is true and it is not a
semantic residue: the insertion phase keeps `Wf` (`TapeOverlapsWfInsertSpecs.wf_transitionLoop0`),
the deletions do (`TapeOverlapsSetNodupSpecs.deleteState_wf`, `transitionLoop1_wf`), and
`apply_whitelist` only *removes* (`apply_whitelist_subset` is the triple-level statement; its `Wf`
mirror is the missing module: `remove_overlaps_for`'s two `BTreeSet::remove`s hand
`setRemoveBy`s of the sets they read, and `TapeOverlapsSetNodupSpecs.setRemoveBy_nodup` is already
in the tree, so the layer is a transcription of `TapeOverlapsWfInsertSpecs` with `insert` replaced by
`remove`).
-/
import AutomataBuilder.TapeOverlapsRoundOccSpecs
import AutomataBuilder.OffZeroAccSpecs
import AutomataBuilder.TapeOverlapsWfWhitelistSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal Cohab WhitelistOk xTotal_of_round)
open AutomataBuilder.OffZeroAccFixpointSpecs
  (OldPairsKeep OldPairsKeepWl NewPairs RoundStepXW round_peel xTotal_round round_spec
   InvX CounterBoundX)

namespace AutomataBuilder.OffZeroAccFixpointWfSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
    alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps

/-! ## §1 `OldPairsKeep` from the whitelist's sanction -/

/-- **`OldPairsKeep` from `OldPairsKeepWl` and a global `Wf`.**  The non-disappearance conjuncts are
`TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs` at the relation the round starts from; the
only residue left is the whitelist's sanction.  (A *fixpoint* does not give the global `Wf`: use
`xTotal_round_wf` below with `WfAll` instead.) -/
theorem oldPairsKeep_of_wf_whitelist (self : MTB) (verbose : Bool)
    (hwf : ∀ (st : TOFSMState), Wf st.tape_overlaps)
    (hwl : OldPairsKeepWl self verbose) : OldPairsKeep self verbose := by
  intro st sw val tof hsw hco h p q hp hq hne hsp hsq
  exact ⟨AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
      sw val tof hsw hco h (hwf st) p hp,
    AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
      sw val tof hsw hco h (hwf st) q hq,
    hwl st sw val tof hsw hco h p q hp hq hne hsp hsq⟩

/-! ## §2 The round step -/

/-- **The round step with the representation hypothesis**: `XTotal` in, `XTotal` out, from `Wf` of the
round's input (which the `p ∉ disappeared` conjuncts need), `OldPairsKeepWl` (the whitelist's
sanction) and `NewPairs`.  `OffZeroAccSpecs.xTotal_of_round` with `OldPairsKeep` assembled per round
instead of globally. -/
theorem xTotal_round_wf (self : MTB) (verbose : Bool)
    (hwl : OldPairsKeepWl self verbose) (hnew : NewPairs self verbose)
    {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hx : XTotal st.tape_overlaps) :
    XTotal tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  exact xTotal_of_round self st verbose sw val tof hsw hco h hx
    (fun p q hp hq hne hsp hsq =>
      ⟨AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf p hp,
        AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf q hq,
        hwl st sw val tof hsw hco h p q hp hq hne hsp hsq⟩)
    (fun p q hp hq hne hnewp => hnew st sw val tof hsw hco h p q hp hq hne hnewp)

/-- **The loop's per-state hypothesis** (`round_spec`'s `Wf`-carrying form): every round succeeds and
preserves `XTotal` *given* `Wf` of its input. -/
theorem round_spec_wf (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWl self verbose) (hnew : NewPairs self verbose) :
    ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → XTotal val.tape_overlaps) := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hwf hx => xTotal_round_wf self verbose hwl hnew hval hwf hx⟩

/-- **`RoundStepXW`**, the loop's hypothesis: the round succeeds, keeps `XTotal` given `Wf` of its
input (§2), and keeps `Wf` (`hwfround`, the round's representation step). -/
theorem roundStepXW (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWl self verbose) (hnew : NewPairs self verbose)
    (hwfround : ∀ (prev val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) →
      Wf prev.tape_overlaps → Wf val.tape_overlaps) :
    RoundStepXW self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hwf hx => xTotal_round_wf self verbose hwl hnew hval hwf hx,
    fun hwf => hwfround prev val hval hwf⟩

/-! ## §3 `RoundStepXW`, discharged from the round's success -/

/-- **`RoundStepXW` from the round's success alone.**  The semantic half is `xTotal_round_wf` (§2),
the representation half is `TapeOverlapsWfWhitelistSpecs.round_wf` (the round keeps `Wf`: insertion →
deletions → whitelist), and both take the round's `Wf` of the input.  With this, the fixpoint's only
residues are the two of the semantic step: `OldPairsKeepWl` (the whitelist's sanction) and
`NewPairs`. -/
theorem roundStepXW_of_rounds (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWl self verbose) (hnew : NewPairs self verbose) :
    RoundStepXW self verbose := by
  refine roundStepXW self verbose hok hwl hnew ?_
  intro prev val hval hwf
  obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
  exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw hco
    hval hwf

/-! ## §4 The assembly, with the residues named

`OffZeroAccFixpointSpecs.pairClosedX_of_build_overlaps_fsm_wf` takes the loop's `RoundStepXW`; §3
builds it from the round's success and the step's two semantic residues.  The lemma below is the
composition, so the remaining work on this route is exactly

* `hwl` — `OldPairsKeepWl`: the whitelist's sanction of a surviving old pair (`WhitelistOk`, i.e.
  `apply_whitelist_triple`'s `NotRemoved` plus the whitelist's symmetry
  `SingleTapeCompilationCoverage.Whitelist.closed`).  **Superseded (session 64)**: `WhitelistOk`'s
  second conjunct is offset-free, i.e. stronger than what `remove_overlaps_for` does, and not
  payable by a real whitelist — `OffZeroAccWhitelistZeroSpecs.pairClosedX_of_build_overlaps_fsm_zero`
  replaces it by the whitelist's *content* (`NoOffsetZero`), with the sharp (`NotRemovedNeg`) form
  of the removal layer;
* `hnew` — `NewPairs`: the insertion phase's accumulation (a pair of the round's output involving a
  newly written state is an offset-`0` triple of that output);
* `hco` — `Cohab mtsm fsm.fsm_states.val`, and the run-level container facts `hpos`/`hins`/`hsucc`.
-/

/-- **The assembly, modulo the two semantic residues.**  `hok` (every round succeeds), `hwl`
(`OldPairsKeepWl`) and `hnew` (`NewPairs`) give `RoundStepXW` (§3), which
`pairClosedX_of_build_overlaps_fsm_wf` composes with the fixpoint, the final FSM's `Cohab`, the merge
and the whitelist projection. -/
theorem pairClosedX_of_build_overlaps_fsm_wl {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWl self verbose) (hnew : NewPairs self verbose)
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
    (hwlr : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  AutomataBuilder.OffZeroAccFixpointSpecs.pairClosedX_of_build_overlaps_fsm_wf hres hx0 hwf0
    (roundStepXW_of_rounds self verbose hok hwl hnew) hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccFixpointWfSpecs
