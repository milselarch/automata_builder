/-
The overlap fixpoint with **only run-level hypotheses** (handover item 3 of session 46).

`OverlapKeptClosedSpecs.build_overlaps_fsm_loop_acc''` (session 40) carries three "no panic"
hypotheses: `hins` (`insert` does not panic), `hsucc` (the round counter does not overflow) and
the room the propagation needs.  Session 47 restated `hsucc` as `CounterBound` and conditioned
`hins` on the loop's invariant `Inv`, so that both can be supplied by facts about the *reachable*
FSMs.  This module does that supply, and gives the fixpoint with the hypotheses a real run
provides:

* `RangeInv` — every value stored in `next_fsm_states` is an index of `fsm_states`;
* `VecBound` — `fsm_states.length < Usize.max`;
* `PropRoomAt` — every per-product index list of `prod_to_fsm_states` has room for the pushes
  the propagation performs for the state it stores (`∀ fsm i`, because the propagation is called
  on a state list that the loop has just grown);
* `CounterBound` — the fixpoint reaches its fixed point in fewer than `Usize.max` rounds.

`RunBounds tof0` packages the first two (at every state satisfying `Inv`); together with the
global room they give the conditioned `hins` via `InsertProductTotalSpecs.insert_no_panic`, whose
`PropagateTotal` is now a theorem (`InsertProductTotalSpecs.propagateTotal`).

So `build_overlaps_fsm_loop_acc_run` has **no** "no panic" hypothesis that a run cannot deliver:
the only semantic residue left is `hround` (the round succeeds and carries the triples), and the
three run-level bounds.  `build_overlaps_fsm_loop_keyMem` composes it with the merge/whitelist
key lemmas, which is the shape `StatesClosed`'s `hkey` consumes.
-/
import AutomataBuilder.InsertProductTotalSpecs
import AutomataBuilder.OverlapKeptClosedSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs

namespace AutomataBuilder.OverlapRunBoundsSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev STMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTSSet := alloc.collections.btree.set.BTreeSet
  automata.terms_multitape.MultiTapeState alloc.alloc.Global

open AutomataBuilder.OverlapInsertTotalSpecs (RangeInv VecBound PropRoomAt PropagateTotal)
open AutomataBuilder.OverlapAccFixpointSpecs (Inv CounterBound)

/-! ## §1 The run-level bounds -/

/-- **The run-level bounds of the fixpoint.**  At every FSM reachable with the loop's invariant
`Inv` (i.e. at every state the loop's body is run on), the two `insert` invariants hold:
`RangeInv` (every stored successor is an index of the state list) and `VecBound` (the state list
is not full).

Neither is preserved by `insert` (`VecBound` is lost at `length = Usize.max - 1`, session 41's
finding), and `RangeInv` is preserved (`insert_rangeInv`) — but that needs `insert` to be total,
which is what is being proved, so both are bundled here as a property of the *run*.  This is the
same category as `CounterBound` (the round counter) and `PropRoomAt` (the per-product lists). -/
def RunBounds (tof0 : TOFSMState) : Prop :=
  ∀ (fsm : TOFSM) (prev_idx : Std.Usize) (prev : TOFSMState),
    Inv tof0 fsm prev_idx prev → RangeInv fsm ∧ VecBound fsm

/-- The three run-level facts together: the reachable `insert` invariants, the room the
propagation needs (globally, since `propagate_to_prod_to_fsm_states` is run on a state list the
loop has just grown), and the termination bound. -/
def RunFacts (tof0 : TOFSMState) : Prop :=
  RunBounds tof0 ∧ (∀ (fsm : TOFSM) (i : Std.Usize), PropRoomAt fsm i) ∧ CounterBound tof0

/-! ## §2 `hins` from the run-level bounds -/

/-- **`insert` does not panic at any reachable FSM**, from the run-level bounds: this is
`InsertProductTotalSpecs.insert_no_panic` (whose `PropagateTotal` is now the theorem
`propagateTotal`), supplied at exactly the states satisfying the loop's invariant. -/
theorem hins_of_runBounds (tof0 : TOFSMState) (hbound : RunBounds tof0)
    (hroom : ∀ (fsm : TOFSM) (i : Std.Usize), PropRoomAt fsm i) :
    ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (prev : TOFSMState),
      Inv tof0 fsm idx prev →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)) := by
  intro fsm idx val prev hinv
  obtain ⟨hrange, hlen⟩ := hbound fsm idx prev hinv
  exact AutomataBuilder.InsertProductTotalSpecs.insert_no_panic fsm idx val hrange hlen
    AutomataBuilder.InsertProductTotalSpecs.propagateTotal hroom

/-! ## §3 The fixpoint, from the run-level bounds only -/

/-- **The overlap fixpoint's accumulator, from the run-level bounds.**  Same statement as
`OverlapKeptClosedSpecs.build_overlaps_fsm_loop_acc''`, with `hins` and `hsucc` discharged by
`RunFacts`: the only hypotheses are the round's semantics (`hround`) and the three run-level
facts (`RunBounds`, the global `PropRoomAt`, `CounterBound`). -/
theorem build_overlaps_fsm_loop_acc_run
    (pwm : automata.product_writes_map.ProductWritesMap)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : RunFacts tof0) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val ∨
          (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm',
          res = core.result.Result.Ok fsm' →
            AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm'.fsm_states.val) :=
  AutomataBuilder.OverlapKeptClosedSpecs.build_overlaps_fsm_loop_acc'' pwm im mttg v i i1 «to»
    verbose tof0 hround (hins_of_runBounds tof0 hfacts.1 hfacts.2.1) hfacts.2.2

/-! ## §4 The key form (`StatesClosed`'s `hkey`) -/

/-- **The fixpoint yields the whitelist's keys**, from the run-level bounds: for every cell the
write map `pw` writes, the state `⟨tn, c⟩` is a key of the whitelist built from the merged final
FSM.  This composes `build_overlaps_fsm_loop_acc_run` with `keyMem_whitelist_of_acc` (merge +
`create_whitelist_for_offset`), i.e. it is `hkey` of `StatesClosed` in the shape the assembly
consumes: a `dspec` of the loop, so no "the loop returns `Ok`" fact is needed. -/
theorem build_overlaps_fsm_loop_keyMem
    (pwm : automata.product_writes_map.ProductWritesMap)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : RunFacts tof0)
    (p : MTP) (pw : PWMap)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get tof0.product_writes_map p
      = Result.ok (some pw)) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val ∨
          (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ (fsm' : TOFSM) (r w : TO) (ast : STMap),
          res = core.result.Result.Ok fsm' →
          automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm' = Result.ok r →
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
            = Result.ok (ast, w) →
          ∀ (tn : Std.U16) (c : Std.U32), lookupBy eqU16 tn pw.entries = some c →
            AutomataBuilder.WhitelistContentSpecs.KeyMem w
              (⟨tn, c⟩ : automata.terms_multitape.MultiTapeState)) := by
  intro fsm prev_idx round_no hinv
  refine Aeneas.Std.WP.dspec_mono
    (build_overlaps_fsm_loop_acc_run pwm im mttg v i i1 «to» verbose tof0 hround hfacts
      fsm prev_idx round_no hinv) ?_
  intro x hx fsm' r w ast hres hmerge hwl tn c hlook
  exact AutomataBuilder.OverlapAccFixpointSpecs.keyMem_whitelist_of_acc fsm' r w ast tof0
    hmerge hwl (hx fsm' hres) p pw tn c hp hsat hget hlook

/-! ## §5 `StatesClosed` from the fixpoint -/

/-- **`StatesClosed` from the fixpoint**, from the run-level bounds: the model-side closure fact
`OutputPathGlue.StatesClosed` (`href`'s empty-prefix branch, and with `OverlapClosed` half of
`AllowedClosed`) holds for the state set that `get_states_for_tape` returns from the whitelist
the loop's final FSM merges to.

This is `OverlapKeySpecs.exists_statesClosed_get_states_for_tape` composed with
`build_overlaps_fsm_loop_keyMem`; `StatesClosed`'s only code-level input is "the write map's
images are keys of the analysis", which §4 supplies. -/
theorem build_overlaps_fsm_loop_statesClosed
    (pwm : automata.product_writes_map.ProductWritesMap)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : RunFacts tof0)
    (p : MTP) (pw : PWMap) (tn : Std.U16)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get tof0.product_writes_map p
      = Result.ok (some pw)) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val ∨
          (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ (fsm' : TOFSM) (r w : TO) (ast : STMap),
          res = core.result.Result.Ok fsm' →
          automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm' = Result.ok r →
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
            = Result.ok (ast, w) →
          ∃ ast' : MTSSet,
            automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn
              = Result.ok ast' ∧
            AutomataBuilder.OutputPathGlue.StatesClosed ast' pw) := by
  intro fsm prev_idx round_no hinv
  refine Aeneas.Std.WP.dspec_mono
    (build_overlaps_fsm_loop_keyMem pwm im mttg v i i1 «to» verbose tof0 hround hfacts
      p pw hp hsat hget fsm prev_idx round_no hinv) ?_
  intro x hx fsm' r w ast hres hmerge hwl
  exact AutomataBuilder.OverlapKeySpecs.exists_statesClosed_get_states_for_tape w tn
    (fun tn' c' hlook => hx fsm' r w ast hres hmerge hwl tn' c' hlook)

end AutomataBuilder.OverlapRunBoundsSpecs
