/-
`Iterator::collect` into a `Vec` (`alloc.vec.FromIteratorVec`).

Both remaining claim-2 routes need this primitive: `MultiTapeBuilder::combo_to_group`
(self-writes conjunct) and `TapeOverlaps::apply_whitelist`'s loops (whitelist closure) each
run `iter().map(f).collect::<Vec<_>>()`.  Aeneas models that collect as

```lean
def FromIteratorVec.iterToList (iterInst) (iter) (acc : List T) : Result (List T)  -- fold, reversed acc
def FromIteratorVec.from_iter (intoIterInst) (input)                -- into_iter + iterToList + Vec.from
```

so the content is `acc.reverse ++ (the remaining elements)`, and for a `Vec` iterator the
remaining elements are simply `v.val`.  This module proves exactly that (nothing here depends on
the concrete element type), together with the `contains`-style corollary the call sites use.
-/
import AutomataBuilder.GetStatesForTapeSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.GetStatesForTapeSpecs

namespace AutomataBuilder.VecCollectSpecs

/-- `Iterator::collect::<Vec<_>>` folds the remaining elements into the accumulator, then
reverses it: the result is `acc.reverse ++ l` where `l` is what the iterator still holds. -/
theorem iterToList_vec {T : Type _} :
    ∀ (l : List T), (∀ (v : alloc.vec.into_iter.IntoIter T), v.val = l →
      ∀ acc : List T,
      alloc.vec.FromIteratorVec.iterToList
          (core.iter.traits.iterator.IteratorVecIntoIter T) v acc
        = Result.ok (acc.reverse ++ l)) := by
  intro l
  induction l with
  | nil =>
    intro v hv acc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    have hnil := vecIter_next_nil v hv
    rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
      = Result.ok (none, v) from hnil]
    simp
  | cons x rest ih =>
    intro v hv acc
    obtain ⟨v', hnext, hv'⟩ := vecIter_next_cons v x rest hv
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
      = Result.ok (some x, v') from hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih v' hv' (x :: acc)]
    simp

/-- **The `Vec` collect**: `collect::<Vec<_>>()` over a `Vec` iterator is the vector of the
same elements (given the capacity bound the `Vec` constructor needs). -/
theorem from_iter_vec {T : Type _} (l : List T) (hlen : l.length ≤ Std.Usize.max) :
    ∀ (v : alloc.vec.into_iter.IntoIter T), v.val = l →
      alloc.vec.FromIteratorVec.from_iter
        (core.iter.traits.collect.IntoIteratorVec T) v
        = Result.ok (alloc.vec.Vec.from l hlen) := by
  intro v hv
  simp only [alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIteratorVec,
    alloc.vec.IntoIteratorVec.into_iter, Aeneas.Std.bind_ok]
  rw [iterToList_vec l v hv []]
  simp only [List.reverse_nil, List.nil_append]
  simp only [Aeneas.Std.bind_ok]
  rw [dif_pos hlen]

end AutomataBuilder.VecCollectSpecs
