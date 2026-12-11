/-
The whitelist route's endpoint, with no hypothesis about `merge` / `create_whitelist_for_offset`.

`OverlapBuildFSMSpecs.build_overlaps_fsm_statesClosed` (§6) states `StatesClosed` for the FSM
`build_overlaps_fsm` builds, but takes the two post-calls of the pipeline — `TapeOverlapsFSM::merge`
and `TapeOverlaps::create_whitelist_for_offset` — as *value* hypotheses (`hmerge`, `hwl`):

```
(hmerge : TapeOverlapsFSM.merge fsm = ok r)
(hwl    : TapeOverlaps.create_whitelist_for_offset r 0#i64 = ok (ast, w))
```

Session 50's `fsm_merge_ok` (`OverlapMergeTotalSpecs`) and this session's
`create_whitelist_for_offset_ok` (`OverlapWhitelistTotalSpecs`) show both calls are **total** and
that the relations they hand on satisfy `Good`/`RowFun`, so the two equations can be *derived*
instead of assumed: `merge` never fails, its result keeps the relation's invariants
(`Good`/`RowFun` of a fresh relation is vacuous and `insert_direct_overlap` preserves both), and
`create_whitelist_for_offset` needs exactly those invariants plus the `Vec::from` capacity bound.

| lemma | content |
|---|---|
| **`build_overlaps_fsm_statesClosed_ok`** | **the whole value chain**: `∃ r w ast ast', merge fsm = ok r ∧ create_whitelist_for_offset r 0#i64 = ok (ast, w) ∧ get_states_for_tape w tn = ok ast' ∧ StatesClosed ast' pw` |

The hypotheses are §6's run-level ones (`hround`, `hfacts`, `hsat`, one binding `(p, pw)` of the
builder's write map plus its key uniqueness) and the single run-level bound the whitelist's
`collect::<Vec<_>>()` needs: the merged relation's row list fits in a `Vec`.  The FSM's own
`Vec` bound is automatic (`alloc.vec.Vec.property`).

`hwlbound` is not derivable from the FSM's bounds: `TapeOverlaps::merge` builds its result by
`insert_direct_overlap` (no `Vec::push`), so its row count is a polynomial quantity of the input
relations rather than one of the container lengths the run's `PropRoomAt` bounds.  It is the same
kind of hypothesis as `PropRoomAt`, just at the merged relation.

For the `dspec` form of the pipeline (`compile_tapes`), `§8`'s
`build_overlaps_fsm_statesClosed_dspec` composes with these two Ok-forms in the same way: the
`∀ r w ast, merge fsm' = ok r → …` post becomes a statement about the values the two total calls
produce.
-/
import AutomataBuilder.OverlapBuildFSMSpecs
import AutomataBuilder.OverlapWhitelistTotalSpecs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)

namespace AutomataBuilder.OverlapWhitelistChainSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev STMap := automata.tape_overlaps.MultiTapeStatesMap

/-- **The whitelist route's endpoint.**  `build_overlaps_fsm`'s FSM, merged and projected into the
whitelist at offset `0`, is `StatesClosed` for the binding `(p, pw)` — with the `merge` and
`create_whitelist_for_offset` equations *proved* rather than assumed. -/
theorem build_overlaps_fsm_statesClosed_ok (hng : AutomataBuilder.OverlapMergeTotalSpecs.NegGlobal)
    (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
          = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → AutomataBuilder.OverlapRunBoundsSpecs.RunFacts initial)
    (hsat : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial →
          AutomataBuilder.OverlapKeyAssemblySpecs.InitProductsSatisfiable initial)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (tn : Std.U16) (p : MTP) (pw : PWMap)
    (hb : (p, pw) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (hwlbound : ∀ r : TO,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r →
        r.overlaps.entries.length ≤ Std.Usize.max) :
    ∃ (r w : TO) (ast : STMap) (ast' : MTSSet),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r ∧
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
        = Result.ok (ast, w) ∧
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn = Result.ok ast' ∧
      AutomataBuilder.OutputPathGlue.StatesClosed ast' pw := by
  obtain ⟨r, hmerge, hgood, hrow⟩ :=
    AutomataBuilder.OverlapMergeTotalSpecs.fsm_merge_ok hng fsm (alloc.vec.Vec.property _)
  obtain ⟨ast, w, hwl, -, -⟩ :=
    AutomataBuilder.OverlapWhitelistTotalSpecs.create_whitelist_for_offset_ok hng r 0#i64
      hgood hrow (hwlbound r hmerge)
  obtain ⟨ast', hg, hsc⟩ :=
    AutomataBuilder.OverlapBuildFSMSpecs.build_overlaps_fsm_statesClosed self verbose fsm hres
      hround hfacts hsat huq tn p pw hb r w ast hmerge hwl
  exact ⟨r, w, ast, ast', hmerge, hwl, hg, hsc⟩

end AutomataBuilder.OverlapWhitelistChainSpecs
