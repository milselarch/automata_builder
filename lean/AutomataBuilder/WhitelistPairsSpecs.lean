/-
The `href` half of the remap, with `OutputPathGlue.OverlapClosed` replaced by the pair-level
closure of `OutputPathGluePairsSpecs`.

`WhitelistContentSpecs` §8 assembled `href` from `OutputPathGlue`'s three closure statements
(`WritesWhitelisted`, `StatesClosed`, `OverlapClosed`).  `OverlapClosed` is stronger than the
pipeline needs and is *not* a theorem about the rounds (its `TripleClosed` reads the offset-`0`
slot for arbitrary members; see `OverlapClosedSpecs`' header and
`/workspace/summaries/claim2_overlap_closed_finding.md`).  `OutputPathGluePairsSpecs` weakened it
to `PairClosed` — the same closure, read only at whitelist states — and proved the walk and the
`href` (`href_of_genList_pairs`).  This module is the `dspec`-level analogue of §8: the one
difference is that the pair hypothesis now depends on the `MultiTapeStatesMap` the function
*returns* (it reads `cellStates mtsm tn`), so it appears on the right of the postcondition's
implication rather than among the lemma's hypotheses.

**Session 79 note.**  `PairClosedX` is *false* on automata `compile_tapes` accepts, for write
`tables the covering map builds (session 78, `/workspace/summaries/claim2_pair_closed_refutation.md`),
so this route cannot be completed as stated.  The replacement is in `RemapHrefSpecs`: the same
conclusion from the forward `remap` equation on the reassigned path — which is the value the
transition generation's own `remap` call computes with `?` (`multi_tape_builder.rs:1869`, and
`ComboAppSpecs.app`'s `.Ok u` branch) — with no closure hypothesis at all.  Keep this module for the
record and for the *measured* statement that the code's own write tables happen to satisfy it
(`/workspace/measure59/href_eq.py`: 884/884 calls); do not put `hpair` on the critical path.
-/
import AutomataBuilder.WhitelistContentSpecs
import AutomataBuilder.OutputPathGluePairsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates genList)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted StatesClosed)
open AutomataBuilder.OutputPathGluePairsSpecs (PairClosedX)

namespace AutomataBuilder.WhitelistPairsSpecs

abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPaths := AutomataBuilder.RemapInvariants.MPaths
abbrev MPV := AutomataBuilder.RemapInvariants.MPV
abbrev reassignedPath := AutomataBuilder.ComboAppSpecs.reassignedPath

/-- **`href` from the pair surface, as a `dspec` of `build_global_state_path_remap`.**  The
`OverlapClosed`-free form of `WhitelistContentSpecs.href_of_build_global_state_path_remap`: the
caller supplies `StatesClosed`, the tape list's `Nodup`, and — *after* the map is built —
`PairClosedX` for it. -/
theorem href_of_build_global_state_path_remap_pairs (hnext : AutomataBuilder.WhitelistContentSpecs.IndexMapIterNextSpec)
    (pwm : PWM) (pw : WriteMap)
    (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : AutomataBuilder.WhitelistContentSpecs.ProductStatesNe pwm)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ []) (htnd : tns.Nodup)
    (hst : StatesClosed ast pw)
    (r : MP) (hidx : AutomataBuilder.RemapAbstraction.Indexed r) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        PairClosedX mtsm overlaps pw →
        ∀ (sp : MPaths), sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [] →
          AutomataBuilder.RemapInvariants.Covers r sp.val →
          ∀ sp0 ∈ sp.val, ∃ u : Std.U32,
            AutomataBuilder.ComboLeafSpecs.remapRes r
              (alloc.vec.Vec.deref
                (reassignedPath (alloc.vec.Vec.deref sp0) pw)) =
                core.result.Result.Ok u ∧
            (reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
              r.tape_state_path_remap.entries) := by
  refine Std.WP.dspec_mono
    (AutomataBuilder.WhitelistContentSpecs.outputPath_build_global_state_path_remap hnext pwm pw
      hb hne overlaps ast tns htns) ?_
  intro mtsm ⟨hw, hsent⟩ hpair
  intro sp hsp hcov sp0 hsp0
  obtain ⟨hH, hV⟩ := hsent sp hsp sp0 hsp0
  exact AutomataBuilder.OutputPathGluePairsSpecs.href_of_genList_pairs hidx hcov hsp htnd hw
    hst hpair hsp0 hH hV

end AutomataBuilder.WhitelistPairsSpecs
