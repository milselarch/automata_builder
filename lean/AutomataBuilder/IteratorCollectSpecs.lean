/-
`iter().map(f).collect::<Vec<_>>()` — the iterator-adapter layer above `VecCollectSpecs`.

`VecCollectSpecs` proved the `Vec` collect (`iter().collect()` over a `Vec` iterator). The
remaining code that claim 2 has to account for uses the *map-then-collect* shape, e.g. in
`MultiTapeBuilder::combo_to_group` (`multi_tape_builder.rs:1043`):

```rust
let terms = combo.iter().map(|s| MultiTapeTerm::new(offset, s.to_multi_tape_cell_state(), false))
                    .collect::<Vec<_>>();
```

Aeneas models that as `Iterator::collect.default` at the `Map` adapter, whose `next` threads
the `FnMut` state. This module supplies

| lemma | content |
|---|---|
| `iterToList_slice` | the fold over a `Slice::Iter` collects exactly the remaining elements |
| `iterToList_map` | if the closure is *state-preserving* (`call_mut f x = ok (φ x, f)`), the fold over the `Map` adapter collects `remaining it` mapped by `φ` |
| `collect_map_slice` | the corresponding `collect::<Vec<_>>()` value form |

The state-preserving hypothesis is not a restriction in practice: every closure in the
`compile_tapes` pipeline is of the `|s| MultiTapeTerm::new(a, s.to_cell(), false)` shape, i.e.
its environment is captured by copy and never mutated (`call_mut` returns `c` unchanged).
-/
import AutomataBuilder.VecCollectSpecs
import AutomataBuilder.LoopSpecsProof

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)

namespace AutomataBuilder.IterCollectSpecs

/-- The trait instance's `next` *is* the library's slice-iterator `next`. -/
theorem sliceIter_next_eq {T : Type _} (it : core.slice.iter.Iter T) :
    (core.iter.traits.iterator.IteratorSliceIter T).next it
      = core.slice.iter.IteratorSliceIter.next it := rfl

/-! ## §1 The fold over a slice iterator -/

/-- **`iterToList` over a `Slice::Iter`**: the fold collects exactly the elements the
iterator still has to yield, on top of the reversed accumulator. -/
theorem iterToList_slice {T : Type _} :
    ∀ (l : List T) (it : core.slice.iter.Iter T), remaining it = l →
      ∀ acc : List T,
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.traits.iterator.IteratorSliceIter T) it acc
          = Result.ok (acc.reverse ++ l) := by
  intro l
  induction l with
  | nil =>
    intro it h acc
    have hnil : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos it hlt
        rw [h] at hp
        simp at hp
      · rfl
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, sliceIter_next_eq, hnil]
    simp
  | cons x rest ih =>
    intro it h acc
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, sliceIter_next_eq, hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih _ hrest.symm (x :: acc)]
    simp

/-! ## §2 The fold over the `Map` adapter -/

/-- **`iterToList` over `iter().map(f)`** for a state-preserving closure `f`: the fold
collects `remaining it` mapped by the closure's action `φ`. -/
theorem iterToList_map {B : Type _} {Item : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F Item B) (φ : Item → B) (f : F)
    (hf : ∀ (x : Item), fnInst.call_mut f x = Result.ok (φ x, f)) :
    ∀ (l : List Item) (it : core.slice.iter.Iter Item), remaining it = l →
      ∀ acc : List B,
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter Item) fnInst)
            { iter := it, f := f } acc
          = Result.ok (acc.reverse ++ l.map φ) := by
  intro l
  induction l with
  | nil =>
    intro it h acc
    have hinner : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos it hlt
        rw [h] at hp
        simp at hp
      · rfl
    have hnil : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter Item) fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
        = Result.ok (none, { iter := it, f := f }) := by
      show (do
        let (o, iter1) ← core.slice.iter.IteratorSliceIter.next it
        match o with
        | none => Result.ok ((none : Option B),
            ({ iter := iter1, f := f } : core.iter.adapters.map.Map _ F))
        | some x => (do
            let (y, back) ← fnInst.call_mut f x
            Result.ok (some y, ({ iter := iter1, f := back } : core.iter.adapters.map.Map _ F))))
        = Result.ok (none, ({ iter := it, f := f } : core.iter.adapters.map.Map _ F))
      rw [hinner]
      simp
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnil]
    simp
  | cons x rest ih =>
    intro it h acc
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hinner : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    have hnext : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter Item) fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
        = Result.ok (some (φ x),
            { iter := { slice := it.slice, i := it.i + 1 }, f := f }) := by
      show (do
        let (o, iter1) ← core.slice.iter.IteratorSliceIter.next it
        match o with
        | none => Result.ok ((none : Option B),
            ({ iter := iter1, f := f } : core.iter.adapters.map.Map _ F))
        | some x => (do
            let (y, back) ← fnInst.call_mut f x
            Result.ok (some y, ({ iter := iter1, f := back } : core.iter.adapters.map.Map _ F))))
        = Result.ok (some (φ x),
            ({ iter := { slice := it.slice, i := it.i + 1 }, f := f } :
              core.iter.adapters.map.Map _ F))
      rw [hinner]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [hf x]
      simp
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih _ hrest.symm (φ x :: acc)]
    simp

/-! ## §3 The `collect::<Vec<_>>()` value form -/

/-- **`iter().map(f).collect::<Vec<_>>()` over a slice**: the vector of the slice's elements
mapped by `φ`, given the capacity bound the `Vec` constructor needs. -/
theorem collect_map_slice {B : Type _} {Item : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F Item B) (φ : Item → B) (f : F)
    (hf : ∀ (x : Item), fnInst.call_mut f x = Result.ok (φ x, f))
    (s : Slice Item) (hlen : (s.val.map φ).length ≤ Std.Usize.max) :
    core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter Item) fnInst)
        (core.iter.traits.collect.FromIteratorVec B)
        ({ iter := ⟨s, 0⟩, f := f } : core.iter.adapters.map.Map _ F)
      = Result.ok (alloc.vec.Vec.from (s.val.map φ) hlen) := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok]
  rw [iterToList_map fnInst φ f hf s.val ⟨s, 0⟩ (by simp [remaining]) []]
  simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok]
  rw [dif_pos hlen]

end AutomataBuilder.IterCollectSpecs
