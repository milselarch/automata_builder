/-
The cartesian-product loop of `compile_tapes` (`cartesian_product_loop0_loop0_loop0`):
clone the base combo, append one item, push the extended combo onto the accumulator.
Each remaining item therefore contributes exactly one entry to the accumulator.
-/
import AutomataBuilder.CloneSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs AutomataBuilder.CloneSpecs

namespace AutomataBuilder.LoopSpecs

/-- The combos enumeration, proved: the accumulator grows by exactly one entry per
remaining item.  Both `Vec::push` calls need a capacity side condition: the first is about
`combo`, which does not grow along the loop, the second is implied by the accumulator bound. -/
theorem cartesian_product_loop0_loop0_loop0_length_spec {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (combo : alloc.vec.Vec T) (hcombo : combo.val.length < Usize.max) :
    ∀ (iter : core.slice.iter.Iter T) (next_combos : alloc.vec.Vec (alloc.vec.Vec T)),
      next_combos.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0
          inst iter next_combos combo)
        (fun res => res.val.length = next_combos.val.length + (remaining iter).length) := by
  dspec_induction
    automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0
  intros f hf iter next_combos hbound
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    step
    rw [hclone]
    simp
    step
    step
    cases hd : remaining iter with
    | nil => simp [hd] at hpos
    | cons a l =>
      have hb : (remaining iter).length = l.length + 1 := by rw [hd]; rfl
      have hbound' :
          next_combos1.val.length +
            (remaining ({ slice := iter.slice, i := iter.i + 1 } :
              core.slice.iter.Iter T)).length ≤ Usize.max := by
        -- pushing one entry while consuming one remaining item leaves the sum unchanged
        rw [next_combos1_post, remaining_succ, hd]
        simp
        omega
      refine Std.WP.dspec_mono
        (hf { slice := iter.slice, i := iter.i + 1 } next_combos1 hbound') ?_
      intro x hx
      rw [next_combos1_post, remaining_succ, hd] at hx
      simp at hx ⊢
      omega
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

end AutomataBuilder.LoopSpecs
