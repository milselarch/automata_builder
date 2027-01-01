/-
Value specifications for the three per-combo push loops of `_transition_for_combo`.

`_transition_for_combo_loop0` keeps the terms at output position `0`; loops `1` and `2`
keep all terms.  All three clone every term (the clone is the identity, `Term_clone_spec`)
and push it onto an accumulator.  These are the loops the statement of residue 1b
(`ComboStep`) unfolds through; the remaining leaf operations of `_transition_for_combo`
(`remap_single_tape_terms`, the representability test, `_apply_matching_product_writes`,
`rev_lookup`/`remap` and `add_transition`) are the subject of the next refinement step.
-/
import AutomataBuilder.LoopSpecsProof

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs

namespace AutomataBuilder.ComboStepSpecs

abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TIter := core.slice.iter.Iter automata.terms.Term

/-- The terms the output-position loop keeps. -/
def atOutputPos (l : List Term) : List Term :=
  l.filter (fun t => decide (t.position = 0#i64))

/-! ## §1 `_transition_for_combo_loop0` -/

/-- **Loop 0**, value form: the result is the accumulator followed by the clones of
the remaining terms whose position is `0`. -/
theorem transitionForComboLoop0_spec :
    ∀ (iter : TIter) (acc : TermVec),
      acc.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0 iter acc)
        (fun res => res.val = acc.val ++ atOutputPos (remaining iter)) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0
  intros f hf iter acc hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    split
    · rename_i hzero
      step
      step
      refine Std.WP.dspec_mono
        (hf { slice := iter.slice, i := iter.i + 1 } input_terms_at_output_pos1 ?_) ?_
      · rw [input_terms_at_output_pos1_post]
        have hg : (remaining iter).length =
            (remaining { slice := iter.slice, i := iter.i + 1 }).length + 1 := by
          rw [remaining_cons iter hlt]; rfl
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro x hx
        rw [input_terms_at_output_pos1_post] at hx
        rw [t_post] at hx
        rw [remaining_cons iter hlt]
        simp only [atOutputPos, hzero, decide_true, List.filter_cons] at hx ⊢
        simpa [List.append_assoc, List.singleton_append] using hx
    · rename_i hnz
      refine Std.WP.dspec_mono (hf { slice := iter.slice, i := iter.i + 1 } acc ?_) ?_
      · have hg : (remaining iter).length =
            (remaining { slice := iter.slice, i := iter.i + 1 }).length + 1 := by
          rw [remaining_cons iter hlt]; rfl
        omega
      · intro x hx
        rw [remaining_cons iter hlt]
        simpa [atOutputPos, hnz] using hx
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil, atOutputPos]

/-! ## §2 `_transition_for_combo_loop1` and `_loop2` (all terms) -/

theorem transitionForComboLoop1_spec :
    ∀ (iter : TIter) (acc : TermVec),
      acc.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 iter acc)
        (fun res => res.val = acc.val ++ remaining iter) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1
  intros f hf iter acc hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    step
    step
    refine Std.WP.dspec_mono (hf { slice := iter.slice, i := iter.i + 1 } input_terms1 ?_) ?_
    · rw [input_terms1_post]
      have hg : (remaining iter).length =
          (remaining { slice := iter.slice, i := iter.i + 1 }).length + 1 := by
        rw [remaining_cons iter hlt]; rfl
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro x hx
      rw [input_terms1_post] at hx
      rw [t_post] at hx
      rw [remaining_cons iter hlt]
      simpa [List.append_assoc, List.singleton_append] using hx
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

theorem transitionForComboLoop2_spec :
    ∀ (iter : TIter) (acc : TermVec),
      acc.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2 iter acc)
        (fun res => res.val = acc.val ++ remaining iter) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2
  intros f hf iter acc hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    step
    step
    refine Std.WP.dspec_mono (hf { slice := iter.slice, i := iter.i + 1 } input_terms1 ?_) ?_
    · rw [input_terms1_post]
      have hg : (remaining iter).length =
          (remaining { slice := iter.slice, i := iter.i + 1 }).length + 1 := by
        rw [remaining_cons iter hlt]; rfl
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro x hx
      rw [input_terms1_post] at hx
      rw [t_post] at hx
      rw [remaining_cons iter hlt]
      simpa [List.append_assoc, List.singleton_append] using hx
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

end AutomataBuilder.ComboStepSpecs
