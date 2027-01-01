/-
The keep side, **closed**: `pairClosedX_of_build_overlaps_fsm_zeroEmpty`'s last hypothesis,
`hze` (`OffsetZeroEmpty val.whitelist_overlaps`), is a theorem.

Session 65 reduced the round's keep side to the whitelist's *content* (`OffsetZeroEmpty`) and session
66 proved that content (`WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`), so this module
is only the substitution: the assembly with

    hze := fun st sw val tof _ hco _ => offsetZeroEmpty_createOptimizations st sw _ val hco

The result is the `PairClosedX` assembly whose **semantic** residues are exactly

* `NewPairs` (`hnew`) — the insertion phase's accumulation, and
* `Cohab mtsm fsm.fsm_states.val` (`hco`, ho‑59 finding 2: an explicit hypothesis, true on the
  compiling instances),

with the whitelist contributing nothing but the shape of the relation it builds.  (The other
hypotheses — `hpos`, `hins`, `hsucc`, `hres`, `hwf0`, `hw` — are the fixpoint/loop plumbing of
session 48's item 4, not residues of this route.)

| lemma | content |
|---|---|
| `pairClosedX_of_build_overlaps_fsm_closed` | **`pairClosedX_of_build_overlaps_fsm_zeroEmpty` with `hze` discharged** |
-/
import AutomataBuilder.OffZeroAccTapeGateSpecs
import AutomataBuilder.WhitelistZeroSlotsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty)
open AutomataBuilder.OffZeroAccFixpointSpecs (NewPairs InvX CounterBoundX)

namespace AutomataBuilder.OffZeroAccKeepClosedSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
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

/-- **The assembly, with the keep side closed.**  Same hypotheses as
`OffZeroAccTapeGateSpecs.pairClosedX_of_build_overlaps_fsm_zeroEmpty` minus `hze`: the whitelist's
content comes from the code (`WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`). -/
theorem pairClosedX_of_build_overlaps_fsm_closed {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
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
  AutomataBuilder.OffZeroAccTapeGateSpecs.pairClosedX_of_build_overlaps_fsm_zeroEmpty hres hx0 hwf0
    hok
    (fun st sw val tof _ hco' _ =>
      AutomataBuilder.WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations st sw verbose val
        hco')
    hnew hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccKeepClosedSpecs
