/-
Totality of the leaves of `_transition_for_combo` (residue 1b, `ComboStepTotal`).

`CompileTapesRefinement.ComboStepTotal` asks that one call of `_transition_for_combo` always
returns a *value*.  That function is a branch tree over

* `remap_single_tape_terms` (value spec: `remap_single_tape_terms_eq`, session 9),
* `is_representable` (`is_representable_total`, session 10),
* `_apply_matching_product_writes` (`apply_matching_product_writes_total`, session 11),
* `_transition_for_combo_loop0/1/2` (value specs in `ComboStepSpecs`),
* `rev_lookup` (`rev_lookup_eq`), `remap` (`RemapTermsSpecs`), `reassign_state_path`,
  `add_transition` (`AddTransitionMapSpecs`),
* plus a handful of *rendering* and string leaves (`product_repr`, `terms_repr`, `String`'s
  `new`/`is_empty`/`deref`/clone) and the `Result` plumbing (`?`, `map_err`, `from_residual`).

Everything above is already a specification of a *total* function except the rendering chain and
`add_transition`/`reassign_state_path`.  This module supplies the missing totality facts, so that
`ComboStepTotal` is pure glue.
-/
import AutomataBuilder.ProductWritesSpecs
import AutomataBuilder.AddTransitionMapSpecs
import AutomataBuilder.ComboLeafSpecs
import AutomataBuilder.RemapTermsSpecs
import AutomataBuilder.ComboStepSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_eq_nil_of_ge
  remaining_length_pos)

namespace AutomataBuilder.ComboTotalSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev Group := automata.rule_generator.AutomataTransitionsGroup

/-! ## §1 The rendering chain of `terms_repr` -/

/-- The term rendering closure is `""`-valued and state-preserving. -/
theorem termClosure_call_mut
    (c : automata.multi_tape_builder.terms_repr.closure) (x : Term) :
    automata.multi_tape_builder.terms_repr.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString.call_mut
        c x = Result.ok ("", c) := by
  rw [show automata.multi_tape_builder.terms_repr.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString.call_mut
        c x
      = (do
        let a ← core.fmt.rt.Argument.new_display I64.Insts.CoreFmtDisplay x.position
        let a1 ← core.fmt.rt.Argument.new_display U32.Insts.CoreFmtDisplay x.state
        let a2 ← core.fmt.Arguments.new
          (Array.make 10#usize
            [2#u8, 65#u8, 40#u8, 192#u8, 1#u8, 44#u8, 192#u8, 1#u8, 41#u8, 0#u8])
          (Array.make 2#usize [a, a1])
        let s ← alloc.fmt.format a2
        let s1 ← core.hint.must_use s
        Result.ok (s1, c)) from rfl]
  simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
    core.hint.must_use]
  repeat rw [Aeneas.Std.bind_ok]

/-- `terms_repr` renders the empty string. -/
theorem terms_repr_eq (terms : TermSlice) :
    automata.multi_tape_builder.terms_repr terms = Result.ok "" := by
  unfold automata.multi_tape_builder.terms_repr
  simp only []
  rw [show core.slice.Slice.iter terms = Result.ok ⟨terms, 0#usize⟩ from rfl]
  simp only [core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok]
  have hlen : ((terms.val.map (fun _ => ("" : String))).length) ≤ Std.Usize.max := by
    simp only [List.length_map]
    exact terms.property
  have hcoll := AutomataBuilder.IterCollectSpecs.collect_map_slice
      (fnInst := automata.multi_tape_builder.terms_repr.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString)
      (φ := fun _ => "") (f := ())
      (fun x => termClosure_call_mut () x)
      terms hlen
  rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter Term)
          automata.multi_tape_builder.terms_repr.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString)
        (core.iter.traits.collect.FromIteratorVec String)
        ({ iter := { slice := terms, i := ↑0#usize }, f := () } :
          core.iter.adapters.map.Map (core.slice.iter.Iter Term)
            automata.multi_tape_builder.terms_repr.closure)
      = Result.ok (alloc.vec.Vec.from
          (terms.val.map (fun _ => ("" : String))) hlen)
      from hcoll]
  simp [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
    core.hint.must_use, alloc.slice.Slice.join, Slice.Insts.AllocSliceJoinShared0StrString, Slice.Insts.AllocSliceJoinShared0StrString.join,
    Aeneas.Std.bind_ok]

/-! ## §2 Totality of the `partial_fixpoint` loops

All four loops on this path are `partial_fixpoint`s over a `slice::Iter`, so `dspec_induction`
(which yields *partial* correctness) does not give their termination.  What does: strong
induction on the number of *remaining* elements, using the loop's equation lemma — the recursive
call always happens on `{ slice := it.slice, i := it.i + 1 }`, whose `remaining` list is one
element shorter. -/

/-- Strong induction on the remaining elements of a slice iterator. -/
theorem sliceIter_strong_induction {T : Type _} {P : core.slice.iter.Iter T → Prop}
    (h : ∀ it, (∀ it', (remaining it').length < (remaining it).length → P it') → P it) :
    ∀ it, P it := by
  have key : ∀ n, ∀ it, (remaining it).length = n → P it := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro it hit
      exact h it (fun it' hlt => ih (remaining it').length (by omega) it' rfl)
  exact fun it => key _ it rfl

/-- `_transition_for_combo_loop0` is total (it keeps the terms at output position `0`).
The capacity bound is the same one `ComboStepSpecs`' value spec uses: the accumulator plus the
remaining terms must fit in a `Vec`. -/
theorem transitionForComboLoop0_total (it : AutomataBuilder.ComboStepSpecs.TIter)
    (acc : AutomataBuilder.ComboStepSpecs.TermVec)
    (hb : acc.val.length + (remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0 it acc
      = Result.ok v := by
  revert acc
  refine sliceIter_strong_induction (T := Term)
    (P := fun it => ∀ acc : AutomataBuilder.ComboStepSpecs.TermVec,
      acc.val.length + (remaining it).length ≤ Std.Usize.max →
      ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0 it acc
        = Result.ok v) ?_ it
  intro it ih acc hb
  rw [automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0.eq_1]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hlen : (remaining { slice := it.slice, i := it.i + 1 }).length
        = (remaining it).length - 1 := by
      rw [remaining_cons it hlt]
      simp
    have hpos := remaining_length_pos it hlt
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    split
    · rename_i hzero
      have ht := AutomataBuilder.AddTransitionSpecs.term_clone_id it.slice[it.i]
      rw [ht]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      obtain ⟨acc', hacc', hval⟩ :=
        AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq acc _
          (by have := remaining_length_pos it hlt; omega)
      rw [hacc']
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      exact ih _ (by rw [hlen]; omega) acc'
        (by rw [hval, hlen]; simp only [List.length_append, List.length_cons,
              List.length_nil]; omega)
    · rename_i hnz
      exact ih _ (by rw [hlen]; omega) acc (by rw [hlen]; omega)
  · rename_i hge
    have hnil : remaining it = [] := remaining_eq_nil_of_ge hge
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ⟨acc, by simp⟩

/-- `_transition_for_combo_loop1` is total (it keeps all terms). -/
theorem transitionForComboLoop1_total (it : AutomataBuilder.ComboStepSpecs.TIter)
    (acc : AutomataBuilder.ComboStepSpecs.TermVec)
    (hb : acc.val.length + (remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 it acc
      = Result.ok v := by
  revert acc
  refine sliceIter_strong_induction (T := Term)
    (P := fun it => ∀ acc : AutomataBuilder.ComboStepSpecs.TermVec,
      acc.val.length + (remaining it).length ≤ Std.Usize.max →
      ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 it acc
        = Result.ok v) ?_ it
  intro it ih acc hb
  rw [automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1.eq_1]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hlen : (remaining { slice := it.slice, i := it.i + 1 }).length
        = (remaining it).length - 1 := by
      rw [remaining_cons it hlt]
      simp
    have hpos := remaining_length_pos it hlt
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    have ht := AutomataBuilder.AddTransitionSpecs.term_clone_id it.slice[it.i]
    rw [ht]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    obtain ⟨acc', hacc', hval⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq acc _
        (by omega)
    rw [hacc']
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ih _ (by rw [hlen]; omega) acc'
      (by rw [hval, hlen]; simp only [List.length_append, List.length_cons,
            List.length_nil]; omega)
  · rename_i hge
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ⟨acc, by simp⟩

/-- `_transition_for_combo_loop2` is total (it keeps all terms). -/
theorem transitionForComboLoop2_total (it : AutomataBuilder.ComboStepSpecs.TIter)
    (acc : AutomataBuilder.ComboStepSpecs.TermVec)
    (hb : acc.val.length + (remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2 it acc
      = Result.ok v := by
  revert acc
  refine sliceIter_strong_induction (T := Term)
    (P := fun it => ∀ acc : AutomataBuilder.ComboStepSpecs.TermVec,
      acc.val.length + (remaining it).length ≤ Std.Usize.max →
      ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2 it acc
        = Result.ok v) ?_ it
  intro it ih acc hb
  rw [automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2.eq_1]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hlen : (remaining { slice := it.slice, i := it.i + 1 }).length
        = (remaining it).length - 1 := by
      rw [remaining_cons it hlt]
      simp
    have hpos := remaining_length_pos it hlt
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    have ht := AutomataBuilder.AddTransitionSpecs.term_clone_id it.slice[it.i]
    rw [ht]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    obtain ⟨acc', hacc', hval⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq acc _
        (by omega)
    rw [hacc']
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ih _ (by rw [hlen]; omega) acc'
      (by rw [hval, hlen]; simp only [List.length_append, List.length_cons,
            List.length_nil]; omega)
  · rename_i hge
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ⟨acc, by simp⟩

/-- `is_halt_state` is total. -/
theorem is_halt_state_total (term : Term) :
    ∃ b, automata.rule_generator.is_halt_state term = Result.ok b :=
  ⟨_, rfl⟩

/-- `add_transition_loop` (the "every state is in range" scan of `add_transition`) is total. -/
theorem add_transition_loop_total (it : core.slice.iter.Iter Term) (ban : Bool)
    (num_states : Std.Usize) (invalid : Option String) :
    ∃ o, automata.rule_generator.AutomataTransitionsGroup.add_transition_loop
      it ban num_states invalid = Result.ok o := by
  revert invalid
  refine sliceIter_strong_induction (T := Term)
    (P := fun it => ∀ invalid : Option String,
      ∃ o, automata.rule_generator.AutomataTransitionsGroup.add_transition_loop
        it ban num_states invalid = Result.ok o) ?_ it
  intro it ih invalid
  rw [automata.rule_generator.AutomataTransitionsGroup.add_transition_loop.eq_1]
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hlen : (remaining { slice := it.slice, i := it.i + 1 }).length
        = (remaining it).length - 1 := by
      rw [remaining_cons it hlt]
      simp
    have hpos := remaining_length_pos it hlt
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    split
    · simp only [lift, Aeneas.Std.bind_ok, uncurry_apply_pair]
      split
      · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
          alloc.fmt.format, core.hint.must_use, Aeneas.Std.bind_ok, uncurry_apply_pair]
        exact ih _ (by rw [hlen]; omega) (some "")
      · split
        · obtain ⟨hb, hbeq⟩ := is_halt_state_total it.slice[it.i]
          rw [hbeq]
          simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
          split
          · simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
              alloc.fmt.format, core.hint.must_use, Aeneas.Std.bind_ok, uncurry_apply_pair]
            exact ih _ (by rw [hlen]; omega) (some "")
          · exact ih _ (by rw [hlen]; omega) invalid
        · exact ih _ (by rw [hlen]; omega) invalid
    · exact ih _ (by rw [hlen]; omega) invalid
  · rename_i hge
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    exact ⟨invalid, by simp⟩

end AutomataBuilder.ComboTotalSpecs
