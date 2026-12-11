/-
The overlap fixpoint with **three** hypotheses: the kept case is closed (handover item 5 of
session 40).

`OverlapAccFixpointSpecs.build_overlaps_fsm_loop_acc` (session 36) carried five hypotheses.  The
two kept-case ones, `hpos` and `hkeep`, were reduced in session 37 (`OverlapKeepCaseSpecs`) to two
container residues, `FindStatesRel` and `OverlapsEqSound`; session 39 modelled the `indexmap`
iterator, and this session modelled the two containers those residues were about:

* `BTreeEqSpecs.overlapsEqSound` — `BTreeMap::eq` and `BTreeSet::eq` are now `_eqGo` scans, and a
  `true` answer forces the entries to be equal, so `TapeOverlaps`' `PartialEq` is sound;
* `IterPositionSpecs.findStatesRel` — `Slice::Iter::position` is now the `positionAux` scan, and a
  `some k` answer points at an element of the slice that the predicate accepted, so `find_state`'s
  index is an index of a `PartialEq`-equal state.

| item | content |
|---|---|
| `hpos` | `OverlapAccFixpointSpecs`' `hpos`, unconditionally |
| `hkeep` | its `hkeep`, unconditionally (given `Carries tof0 val`) |
| `build_overlaps_fsm_loop_acc''` | **the fixpoint from `hround`, `hins`, `hsucc` only** |

What is left of the loop body is the round's own semantics (`hround`, reducible to
`carries_of_round` plus "the round does not panic") and the two "no panic" facts: `hins`
(`insert` does not panic) and `hsucc` (the run-level termination bound
`OverlapAccFixpointSpecs.CounterBound`: the fixpoint reaches its fixed point in fewer than
`Usize.max` rounds; session 47 replaced the old `∀ n, ∃ b, n + 1#usize = Result.ok b`, which was
false at `n = Usize.max`).  Note that `hins` cannot be a theorem about *arbitrary* FSMs: `insert`'s
`existing_next_index` branch `Vec::index`es a value taken out of a hash map, so it needs the
invariant that every stored successor is an index of `fsm_states` (and `Vec::push` needs the list
to be shorter than `Usize.max`) — see the state file's session-40 finding 4.
-/
import AutomataBuilder.IterPositionSpecs
import AutomataBuilder.OverlapKeepCaseSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.OverlapKeptClosedSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError

/-! ## §1 The two kept-case hypotheses, unconditionally -/

/-- `OverlapAccFixpointSpecs.hpos`, proved: the index `find_state` answers is an index of the
state list. -/
theorem hpos :
    ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st :=
  AutomataBuilder.OverlapKeepCaseSpecs.hpos_of_residues
    (fun fsm val => AutomataBuilder.IterPositionSpecs.findStatesRel fsm val)

/-- `OverlapAccFixpointSpecs.hkeep`, proved: a kept state list already carries the round's
triples. -/
theorem hkeep (tof0 : TOFSMState) :
    ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize) (upd : Bool)
      (fsm1 : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states →
      AutomataBuilder.OverlapAccSpecs.Carries tof0 val →
      AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val :=
  AutomataBuilder.OverlapKeepCaseSpecs.hkeep_of_residues tof0
    (fun fsm val => AutomataBuilder.IterPositionSpecs.findStatesRel fsm val)
    AutomataBuilder.BTreeEqSpecs.overlapsEqSound

/-! ## §2 The fixpoint, from the round and the two "no panic" facts -/

/-- **The overlap fixpoint.**  Same statement as
`OverlapAccFixpointSpecs.build_overlaps_fsm_loop_acc`, with the kept case discharged: the only
hypotheses left are the round's own (`hround`) and the two "no panic" facts (`hins`, `hsucc`).

Since session 47, `hins` is *conditioned on the loop's invariant* `Inv` (it only has to hold at
the FSMs the loop actually reaches) and `hsucc` is the run-level `CounterBound`; both are then
discharged by the run-level bounds in `OverlapRunBoundsSpecs.build_overlaps_fsm_loop_acc_run`. -/
theorem build_overlaps_fsm_loop_acc''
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
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (prev : TOFSMState),
      AutomataBuilder.OverlapAccFixpointSpecs.Inv tof0 fsm idx prev →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : AutomataBuilder.OverlapAccFixpointSpecs.CounterBound tof0) :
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
  AutomataBuilder.OverlapKeepCaseSpecs.build_overlaps_fsm_loop_acc' pwm im mttg v i i1 «to»
    verbose tof0 hround
    (fun fsm val => AutomataBuilder.IterPositionSpecs.findStatesRel fsm val)
    AutomataBuilder.BTreeEqSpecs.overlapsEqSound hins hsucc

end AutomataBuilder.OverlapKeptClosedSpecs
