/-
Proofs for the `compile_tapes` loop layer: iterator bookkeeping, a totality spec for
`Term::clone`, admissibility of loop specs with preconditions, and the first fully proved
loop specification.
-/
import AutomataBuilder.LoopSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs

namespace AutomataBuilder.LoopSpecs

/-- Dropping one more element removes the head (core Lean has no `List.drop_succ`). -/
theorem list_drop_succ_eq {α : Type _} :
    ∀ (l : List α) (i : Nat), l.drop (i + 1) = (l.drop i).tail
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => list_drop_succ_eq l i

/-- One step of the slice iterator consumes exactly one element. -/
theorem remaining_next_some {T : Type _} {it it' : core.slice.iter.Iter T} {x : T}
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (some x, it')) :
    remaining it' = (remaining it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hlt
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [remaining]
    exact list_drop_succ_eq it.slice.val it.i
  · simp at h

/-- An exhausted iterator has nothing remaining. -/
theorem remaining_next_none {T : Type _} {it it' : core.slice.iter.Iter T}
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it')) :
    remaining it = [] := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · simp at h
  · rename_i hge
    simp only [remaining]
    exact List.drop_eq_nil_of_le (by simpa using hge)

/-- The successor iterator's remaining list is the tail of the current one. -/
theorem remaining_succ {T : Type _} (it : core.slice.iter.Iter T) :
    remaining { slice := it.slice, i := it.i + 1 } = (remaining it).tail := by
  simp only [remaining]
  exact list_drop_succ_eq it.slice.val it.i

/-- An exhausted iterator has an empty remaining list. -/
theorem remaining_eq_nil_of_ge {T : Type _} {it : core.slice.iter.Iter T}
    (h : ¬ it.i < it.slice.len) : remaining it = [] := by
  simp only [remaining]
  exact List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h)

/-- A non-exhausted iterator's remaining list starts with the element it is about to
yield. -/
theorem remaining_cons {T : Type _} (it : core.slice.iter.Iter T)
    (h : it.i < it.slice.len) :
    remaining it = it.slice[it.i] :: remaining { slice := it.slice, i := it.i + 1 } := by
  simp only [remaining]
  exact List.drop_eq_getElem_cons (by simpa using h)

/-- A non-exhausted iterator has remaining elements. -/
theorem remaining_length_pos {T : Type _} (it : core.slice.iter.Iter T)
    (h : it.i < it.slice.len) : 0 < (remaining it).length := by
  have hlen : it.i < it.slice.val.length := by simpa using h
  simp only [remaining]
  rw [List.length_drop]
  omega

/-- `Term::clone` is the identity: every field clone is a scalar copy and `Option::clone`
is *modelled* in `FunsExternal.lean`, so the whole chain reduces to `ok t`.  This is the
`@[step]` spec for the term clone, and the same recipe gives the identity spec for every
other derived `Clone` in the crate (see `CloneSpecs.lean`). -/
@[step]
theorem Term_clone_spec (t : automata.terms.Term) :
    Std.WP.dspec (automata.terms.Term.Insts.CoreCloneClone.clone t) (fun r => r = t) := by
  obtain ⟨pos, st, opt, ei, pi, ppi⟩ := t
  unfold automata.terms.Term.Insts.CoreCloneClone.clone
  simp only [automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone,
    automata.terms.ExprPosition.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneI64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneBool.clone, core.clone.impls.CloneU16.clone,
    core.clone.impls.CloneU64.clone, lift]
  cases pi <;> cases ppi <;> simp

/-- Admissibility for loop specs that carry a *hypothesis* (here the vector-capacity
condition): the arrow is constant in the function being defined, so it is admissible when
the consequent is.  Without this, `dspec_induction` cannot build the motive for any loop
spec that has a precondition — which every `Vec::push` loop in `compile_tapes` has. -/
@[dspec_admissible]
theorem dspec_func_admissible_imp {α : Type u} {β : Type v} (h : Prop) (arg : α)
    (p : Std.WP.Post β) :
    Lean.Order.admissible (fun (f : α → Result β) => h → Std.WP.dspec (f arg) p) := by
  by_cases hh : h
  · simpa [hh] using Std.WP.dspec_func_admissible arg p
  · have hc : (fun (f : α → Result β) => h → Std.WP.dspec (f arg) p) = fun _ => True := by
      funext f
      simp [hh]
    rw [hc]
    exact Lean.Order.admissible_const_true

/-- **The pilot loop specification, proved.**  Cloning every remaining term onto the
accumulator adds exactly one element per remaining element.  The hypothesis is the
vector-capacity condition (`Vec::push` needs `length < Usize.max`); it is preserved along
the recursion, which is the shape every one of `compile_tapes`' five loop groups needs. -/
theorem transitionForComboLoop1_length_spec :
    ∀ (iter : core.slice.iter.Iter automata.terms.Term)
      (acc : alloc.vec.Vec automata.terms.Term),
      acc.val.length + (remaining iter).length ≤ Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 iter acc)
        (fun res => res.val.length = acc.val.length + (remaining iter).length) := by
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
    cases hd : remaining iter with
    | nil => simp [hd] at hpos
    | cons a l =>
      have hb : (remaining iter).length = l.length + 1 := by rw [hd]; rfl
      refine Std.WP.dspec_mono (hf { slice := iter.slice, i := iter.i + 1 } input_terms1 ?_) ?_
      · rw [input_terms1_post, remaining_succ, hd]
        simp
        omega
      · intro x hx
        rw [input_terms1_post, remaining_succ, hd] at hx
        simp at hx ⊢
        omega
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

end AutomataBuilder.LoopSpecs
