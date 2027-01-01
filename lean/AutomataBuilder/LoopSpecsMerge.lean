/-
The overlaps-FSM merge loop of `compile_tapes`: every remaining FSM state contributes its
`TapeOverlaps` (cloned) to the accumulator.
-/
import AutomataBuilder.LoopSpecsCartesian

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs AutomataBuilder.CloneSpecs

namespace AutomataBuilder.LoopSpecs

/-- `TapeOverlapsFSMState::tape_overlaps` returns the stored overlaps. -/
@[step]
theorem tapeOverlapsFSMState_tape_overlaps_spec
    (s : automata.tape_overlaps_fsm.TapeOverlapsFSMState) :
    Std.WP.dspec (automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps s)
      (fun r => r = s.tape_overlaps) := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps
  simp [Std.WP.dspec_ok]

/-- `TapeOverlaps::clone` is the identity, as a `step` triple. -/
@[step]
theorem tapeOverlaps_clone_spec (t : automata.tape_overlaps.TapeOverlaps) :
    Std.WP.dspec (automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone t)
      (fun r => r = t) := by
  rw [tapeOverlaps_clone_id]
  simp [Std.WP.dspec_ok]

/-- The merge loop, proved: the accumulator grows by exactly one entry per remaining
FSM state.  Only the *length* matters downstream, so the cloned overlaps' contents are
irrelevant beyond being total (which `tapeOverlaps_clone_spec` gives). -/
theorem merge_loop_length_spec :
    ∀ (iter : core.slice.iter.Iter automata.tape_overlaps_fsm.TapeOverlapsFSMState)
      (overlaps : alloc.vec.Vec automata.tape_overlaps.TapeOverlaps),
      overlaps.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop iter overlaps)
        (fun res => res.val.length = overlaps.val.length + (remaining iter).length) := by
  dspec_induction automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop
  intros f hf iter overlaps hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    step
    step
    step
    cases hd : remaining iter with
    | nil => simp [hd] at hpos
    | cons a l =>
      have hb : (remaining iter).length = l.length + 1 := by rw [hd]; rfl
      have hbound' : overlaps1.val.length +
          (remaining ({ slice := iter.slice, i := iter.i + 1 } :
            core.slice.iter.Iter automata.tape_overlaps_fsm.TapeOverlapsFSMState)).length
          ≤ Usize.max := by
        rw [overlaps1_post, remaining_succ, hd]
        simp
        omega
      refine Std.WP.dspec_mono
        (hf { slice := iter.slice, i := iter.i + 1 } overlaps1 hbound') ?_
      intro x hx
      rw [overlaps1_post, remaining_succ, hd] at hx
      simp at hx ⊢
      omega
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

/-- The merge loop, **content version**: the accumulator ends up as the initial overlaps
followed by the stored overlaps of every remaining FSM state (the clones are the identity). -/
theorem merge_loop_content_spec :
    ∀ (iter : core.slice.iter.Iter automata.tape_overlaps_fsm.TapeOverlapsFSMState)
      (overlaps : alloc.vec.Vec automata.tape_overlaps.TapeOverlaps),
      overlaps.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop iter overlaps)
        (fun res => res.val = overlaps.val ++
          (remaining iter).map (fun s => s.tape_overlaps)) := by
  dspec_induction automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop
  intros f hf iter overlaps hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    step
    step
    step
    cases hd : remaining iter with
    | nil => simp [hd] at hpos
    | cons a l =>
      have hb : (remaining iter).length = l.length + 1 := by rw [hd]; rfl
      have hbound' : overlaps1.val.length +
          (remaining ({ slice := iter.slice, i := iter.i + 1 } :
            core.slice.iter.Iter automata.tape_overlaps_fsm.TapeOverlapsFSMState)).length
          ≤ Usize.max := by
        rw [overlaps1_post, remaining_succ, hd]
        simp
        omega
      refine Std.WP.dspec_mono
        (hf { slice := iter.slice, i := iter.i + 1 } overlaps1 hbound') ?_
      intro x hx
      rw [overlaps1_post, remaining_succ, hd] at hx
      have hcons := remaining_cons iter hlt
      rw [hd] at hcons
      simp only [List.cons.injEq] at hcons
      rw [hcons.1, hx]
      simp [to_post, to1_post, List.map_cons, List.append_assoc]
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

end AutomataBuilder.LoopSpecs
