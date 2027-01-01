/-
The **signed** range iterator's `next` equation — the leaf the seed's loop needs.

`Aeneas.Std.RangeIter` (`Aeneas/Std/RangeIter.lean`) carries `next` equations for
`Range`/`RangeInclusive` over the **unsigned** scalars only (`…next_UScalar_*_spec` and the
per-type `uscalar` specialisations, which is where `@[step]` looks).  The project's loops are all
`BTreeMap/Set`, `Vec` or `Slice` iterators, so nothing else in the tree needed the signed case —
until `MultiTapeBuilder::declare_initial_group_overlaps`, whose outer loop is
`for offset in leftmost_extent..=rightmost_extent` over `I64` (`Funs.lean`: the loop
`declare_initial_group_overlaps_loop0` iterates a `core.ops.range.RangeInclusive Std.I64`).

This module supplies, in the project's `= Result.ok` form (the shape a `… .eq_1` rewrite consumes):

| lemma | content |
|---|---|
| `is_empty_I64` | `RangeInclusive::is_empty` on `I64` is `exhausted ‖ end < start` |
| `next_I64_none` | `exhausted ∨ end < start` ⇒ `next` yields `none` and the iterator unchanged |
| `next_I64_some` | `¬exhausted`, `start < end` ⇒ `∃ z, z.val = start.val + 1` and `next` yields `some start`, `⟨z, end, false⟩` |
| `next_I64_last` | `¬exhausted`, `start = end` ⇒ `next` yields `some start`, `⟨start, end, true⟩` |
| `OffsetsLeft` | the measure: the number of offsets the iterator can still yield |
| `offsetsLeft_some` / `offsetsLeft_last` | it strictly decreases on both `some` branches |

The proofs are `Aeneas/Std/RangeIter.lean`'s `next_UScalar_spec`'s `by_cases` script with
`UScalar.val : Nat` → `IScalar.val : Int` (`scalar_tac` in place of `omega` for the bounds, which
come from `IScalar.hBounds`).
-/
import Aeneas.Std

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std

namespace AutomataBuilder.RangeI64Specs

abbrev RI := core.ops.range.RangeInclusive Std.I64

/-! ## §1 `next`'s three cases -/

/-- **`RangeInclusive::is_empty` on `I64`**: `exhausted ‖ end < start`. -/
theorem is_empty_I64 (r : RI) :
    core.ops.range.RangeInclusive.is_empty core.cmp.PartialOrdI64 r
      = Result.ok (r.exhausted || decide (r.«end».val < r.start.val)) := by
  unfold core.ops.range.RangeInclusive.is_empty
  by_cases he : r.exhausted = true
  · simp [he]
  · simp only [Bool.not_eq_true] at he
    simp only [he, Bool.false_or]
    simp only [core.cmp.PartialOrdI64, core.cmp.impls.PartialOrdI64.le, liftFun2,
      Aeneas.Std.bind_ok, pure, Result.ok.injEq]
    by_cases hle : r.start.val ≤ r.«end».val
    · simp [hle]
    · have hlt : r.«end».val < r.start.val := by omega
      simp [hle, hlt]

theorem next_I64_some (r : RI)
    (hne : ¬ (r.exhausted = true ∨ r.«end».val < r.start.val))
    (hlt : r.start.val < r.«end».val) :
    ∃ z : Std.I64, z.val = r.start.val + 1 ∧
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepI64 r = Result.ok (some r.start, ⟨z, r.«end», false⟩) := by
  have he' : r.exhausted = false := by
    rcases not_or.mp hne with ⟨h1, _⟩
    simpa using h1
  have hge' : ¬ (r.«end».val < r.start.val) := by
    rcases not_or.mp hne with ⟨_, h2⟩
    exact h2
  have hdec : decide (r.«end».val < r.start.val) = false := by simp [hge']
  have hbool : (r.exhausted || decide (r.«end».val < r.start.val)) = false := by
    simp [he', hdec]
  have hltok : core.cmp.PartialOrdI64.lt r.start r.«end» = Result.ok true := by
    simp only [core.cmp.PartialOrdI64, core.cmp.impls.PartialOrdI64.lt, liftFun2, hlt,
      decide_true]
  have h1 : (1#usize).val = 1 := by simp
  have hzb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ r.start.val + (1#usize).val ∧
      r.start.val + (1#usize).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have hs := IScalar.hBounds r.start
    have he := IScalar.hBounds r.«end»
    scalar_tac
  have hb : r.start.val + (1#usize).val ≤ IScalar.max IScalarTy.I64 := by
    have hs := IScalar.hBounds r.start
    have he := IScalar.hBounds r.«end»
    scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize).val) hzb, by simp, ?_⟩
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.iter.range.StepI64, core.iter.range.IScalarStep, is_empty_I64, hbool, hltok,
    Aeneas.Std.bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.false_or, he', hdec,
    core.iter.range.IScalarStep.forward_checked, dif_pos hb]


theorem next_I64_last (r : RI)
    (hne : ¬ (r.exhausted = true ∨ r.«end».val < r.start.val))
    (hge : ¬ r.start.val < r.«end».val) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepI64 r = Result.ok (some r.start, ⟨r.start, r.«end», true⟩) := by
  have he' : r.exhausted = false := by
    rcases not_or.mp hne with ⟨h1, _⟩
    simpa using h1
  have hge' : ¬ (r.«end».val < r.start.val) := by
    rcases not_or.mp hne with ⟨_, h2⟩
    exact h2
  have hdec : decide (r.«end».val < r.start.val) = false := by simp [hge']
  have hbool : (r.exhausted || decide (r.«end».val < r.start.val)) = false := by
    simp [he', hdec]
  have hltok : core.cmp.PartialOrdI64.lt r.start r.«end» = Result.ok false := by
    simp only [core.cmp.PartialOrdI64, core.cmp.impls.PartialOrdI64.lt, liftFun2, hge,
      decide_false]
  have hclone : core.clone.CloneI64.clone r.start = Result.ok r.start := by
    simp [core.clone.CloneI64, core.clone.impls.CloneI64.clone, liftFun1]
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.iter.range.StepI64, core.iter.range.IScalarStep, is_empty_I64, hbool, hltok,
    Aeneas.Std.bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.false_or, he', hdec,
    core.iter.range.IScalarStep.forward_checked, hclone]

theorem next_I64_none (r : RI)
    (h : r.exhausted = true ∨ r.«end».val < r.start.val) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepI64 r = Result.ok (none, r) := by
  have hemp := is_empty_I64 r
  have hbool : (r.exhausted || decide (r.«end».val < r.start.val)) = true := by
    rcases h with h | h
    · simp [h]
    · simp [h]
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.iter.range.StepI64, core.iter.range.IScalarStep, hemp, hbool,
    Aeneas.Std.bind_ok, ↓reduceIte]

/-! ## §2 The measure

`declare_initial_group_overlaps_loop0` recurses on the iterator, so an induction over it needs a
`Nat`: the number of offsets the iterator can still yield.  Both `next` branches that yield
(`start < end` and `start = end`) strictly decrease it, which is all the offset loop's proof
needs. -/

/-- The number of offsets a `RangeInclusive<I64>` can still yield. -/
def OffsetsLeft (r : RI) : Nat :=
  if r.exhausted = true ∨ r.«end».val < r.start.val then 0
  else (r.«end».val - r.start.val + 1).toNat

/-- The measure at an exhausted iterator. -/
theorem OffsetsLeft_exhausted {r : RI} (h : r.exhausted = true) : OffsetsLeft r = 0 := by
  unfold OffsetsLeft
  rw [if_pos (Or.inl h)]

/-- The measure at a live (`¬exhausted`, `end ≥ start`) iterator. -/
theorem OffsetsLeft_live {r : RI} (he : r.exhausted = false)
    (h : ¬ r.«end».val < r.start.val) :
    OffsetsLeft r = (r.«end».val - r.start.val + 1).toNat := by
  unfold OffsetsLeft
  rw [if_neg (by simp [he, h])]

/-- In the `start < end` branch the successor iterator has one offset less. -/
theorem offsetsLeft_some (r : RI) (z : Std.I64) (hz : z.val = r.start.val + 1)
    (hne : ¬ (r.exhausted = true ∨ r.«end».val < r.start.val))
    (hlt : r.start.val < r.«end».val) :
    OffsetsLeft ⟨z, r.«end», false⟩ < OffsetsLeft r := by
  have he' : r.exhausted = false := by
    rcases not_or.mp hne with ⟨h1, _⟩
    simpa using h1
  have hge' : ¬ r.«end».val < r.start.val := by
    rcases not_or.mp hne with ⟨_, h2⟩
    exact h2
  have hz' : ¬ r.«end».val < z.val := by rw [hz]; omega
  rw [OffsetsLeft_live rfl hz', OffsetsLeft_live he' hge']
  simp only [hz]
  have hpos : 0 < r.«end».val - r.start.val + 1 := by omega
  refine (Int.toNat_lt_toNat hpos).mpr ?_
  omega

/-- In the `start = end` branch the iterator is exhausted, i.e. no offset is left. -/
theorem offsetsLeft_last (r : RI)
    (hne : ¬ (r.exhausted = true ∨ r.«end».val < r.start.val))
    (hge : ¬ r.start.val < r.«end».val) :
    OffsetsLeft ⟨r.start, r.«end», true⟩ < OffsetsLeft r := by
  have he' : r.exhausted = false := by
    rcases not_or.mp hne with ⟨h1, _⟩
    simpa using h1
  have hge' : ¬ r.«end».val < r.start.val := by
    rcases not_or.mp hne with ⟨_, h2⟩
    exact h2
  rw [OffsetsLeft_exhausted rfl, OffsetsLeft_live he' hge']
  have h1 : (r.«end».val - r.start.val + 1).toNat = 1 := by
    rw [show r.«end».val - r.start.val + 1 = 1 by omega]
    rfl
  rw [h1]
  omega

end AutomataBuilder.RangeI64Specs
