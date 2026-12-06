/-
Specifications for the iterator adapters and slice predicates used by the remap.

`FunsExternal.lean` models `Iterator::any` / `Iterator::all` as `anyAux` / `allAux` over
the remaining items (`it.slice.val.drop it.i`), threading the closure's state and counting
the consumed items; `Iterator::next` (and hence every loop) is the library's model. This
module proves that the boolean they return is `List.any` / `List.all` of the predicate, and
that `Slice::contains` is `List.any` of the element equality.

The iterator component of the result is left existential: every caller in this crate
(`is_halt_path`, `is_void_path`) discards it with `let (b, _) ← …`.
-/
import AutomataBuilder.FunsExternal

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.IteratorSpecs

/-- `anyAux` returns `(l.any p, f', consumed)`: the boolean is `List.any` of the predicate
the closure computes. -/
theorem anyAux_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (l : List T) (f : F) :
    ∃ (b : Bool) (f' : F) (c : Nat),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.anyAux inst l f
        = Result.ok (b, f', c) ∧ b = l.any p := by
  induction l generalizing f with
  | nil => exact ⟨false, f, 0, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨f₁, hf₁⟩ := hp f x
    rw [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.anyAux, hf₁,
      Aeneas.Std.bind_ok]
    cases hp' : p x
    · obtain ⟨b, f', c, h1, h2⟩ := ih f₁
      exact ⟨b, f', c + 1, by simp [hp', h1], by rw [h2]; simp [hp']⟩
    · exact ⟨true, f₁, 1, by simp [hp'], by simp [hp']⟩

/-- `allAux` returns `(l.all p, f', consumed)`. -/
theorem allAux_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (l : List T) (f : F) :
    ∃ (b : Bool) (f' : F) (c : Nat),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux inst l f
        = Result.ok (b, f', c) ∧ b = l.all p := by
  induction l generalizing f with
  | nil => exact ⟨true, f, 0, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨f₁, hf₁⟩ := hp f x
    rw [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux, hf₁,
      Aeneas.Std.bind_ok]
    cases hp' : p x
    · exact ⟨false, f₁, 1, by simp [hp'], by simp [hp']⟩
    · obtain ⟨b, f', c, h1, h2⟩ := ih f₁
      exact ⟨b, f', c + 1, by simp [hp', h1], by rw [h2]; simp [hp']⟩

/-- `Iterator::any` returns `List.any` of the predicate on the remaining items. -/
theorem any_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (it : core.slice.iter.Iter T) (f : F) :
    ∃ (b : Bool) (it' : core.slice.iter.Iter T),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it f
        = Result.ok (b, it') ∧ b = (it.slice.val.drop it.i).any p := by
  obtain ⟨b, f', c, h1, h2⟩ := anyAux_spec inst p hp (it.slice.val.drop it.i) f
  refine ⟨b, { it with i := it.i + c }, ?_, h2⟩
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, h1,
    Aeneas.Std.bind_ok]

/-- `Iterator::all` returns `List.all` of the predicate on the remaining items. -/
theorem all_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (it : core.slice.iter.Iter T) (f : F) :
    ∃ (b : Bool) (it' : core.slice.iter.Iter T),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it f
        = Result.ok (b, it') ∧ b = (it.slice.val.drop it.i).all p := by
  obtain ⟨b, f', c, h1, h2⟩ := allAux_spec inst p hp (it.slice.val.drop it.i) f
  refine ⟨b, { it with i := it.i + c }, ?_, h2⟩
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all, h1,
    Aeneas.Std.bind_ok]

/-! ## `Iterator::{all,any}` over `BTreeSet::Iter`

`BTreeSet::Iter` does not override `all`/`any` in the standard library, so Aeneas emits those
call sites as the *axiomatic* trait default.  `FunsExternal.lean` therefore models them
(`…SharedAT.allAux`/`all`/`anyAux`/`any`, over `it.elems`) and `scripts/patch_generated_lean.py`
rewrites the generated call sites onto them; these are the value specs. -/

/-- `BTreeSet::Iter`'s `allAux` returns `(l.all p, f', consumed)`. -/
theorem btreeSetIter_allAux_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (l : List T) (f : F) :
    ∃ (b : Bool) (f' : F) (c : Nat),
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux
          inst l f = Result.ok (b, f', c) ∧ b = l.all p := by
  induction l generalizing f with
  | nil => exact ⟨true, f, 0, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨f₁, hf₁⟩ := hp f x
    rw [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux,
      hf₁, Aeneas.Std.bind_ok]
    cases hp' : p x
    · exact ⟨false, f₁, 1, by simp [hp'], by simp [hp']⟩
    · obtain ⟨b, f', c, h1, h2⟩ := ih f₁
      exact ⟨b, f', c + 1, by simp [hp', h1], by rw [h2]; simp [hp']⟩

/-- `BTreeSet::Iter`'s `anyAux` returns `(l.any p, f', consumed)`. -/
theorem btreeSetIter_anyAux_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (l : List T) (f : F) :
    ∃ (b : Bool) (f' : F) (c : Nat),
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.anyAux
          inst l f = Result.ok (b, f', c) ∧ b = l.any p := by
  induction l generalizing f with
  | nil => exact ⟨false, f, 0, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨f₁, hf₁⟩ := hp f x
    rw [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.anyAux,
      hf₁, Aeneas.Std.bind_ok]
    cases hp' : p x
    · obtain ⟨b, f', c, h1, h2⟩ := ih f₁
      exact ⟨b, f', c + 1, by simp [hp', h1], by rw [h2]; simp [hp']⟩
    · exact ⟨true, f₁, 1, by simp [hp'], by simp [hp']⟩

/-- **`Iterator::all` over a `BTreeSet::Iter`** is `List.all` of the predicate on `it.elems`. -/
theorem btreeSetIter_all_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (it : alloc.collections.btree.set.Iter T) (f : F) :
    ∃ (b : Bool) (it' : alloc.collections.btree.set.Iter T),
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it f
          = Result.ok (b, it') ∧ b = it.elems.all p := by
  obtain ⟨b, f', c, h1, h2⟩ := btreeSetIter_allAux_spec inst p hp it.elems f
  refine ⟨b, { elems := it.elems.drop c }, ?_, h2⟩
  simp only [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
    h1, Aeneas.Std.bind_ok]

/-- **`Iterator::any` over a `BTreeSet::Iter`** is `List.any` of the predicate on `it.elems`. -/
theorem btreeSetIter_any_spec {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (p : T → Bool) (hp : ∀ (f : F) (x : T), ∃ f', inst.call_mut f x = Result.ok (p x, f'))
    (it : alloc.collections.btree.set.Iter T) (f : F) :
    ∃ (b : Bool) (it' : alloc.collections.btree.set.Iter T),
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it f
          = Result.ok (b, it') ∧ b = it.elems.any p := by
  obtain ⟨b, f', c, h1, h2⟩ := btreeSetIter_anyAux_spec inst p hp it.elems f
  refine ⟨b, { elems := it.elems.drop c }, ?_, h2⟩
  simp only [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
    h1, Aeneas.Std.bind_ok]

/-! ## `Slice::contains` -/

/-- `List.anyM` with `ok`-wrapped booleans is the `Bool` `List.any`. -/
theorem anyM_ok_any {T : Type _} (p : T → Bool) :
    ∀ l : List T, List.anyM (m := Result) (fun x => Result.ok (p x)) l = Result.ok (l.any p) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.anyM, List.any_cons, h, ih, bind_tc_ok, pure_tc_eq]

/-- `List.anyM` only looks at the pointwise values of its function. -/
theorem anyM_congr {T : Type _} (p q : T → Result Bool) (h : ∀ x, p x = q x) :
    ∀ l : List T, List.anyM p l = List.anyM q l := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hq : q a = p a := (h a).symm
    cases hv : p a <;> simp [List.anyM, hv, hq, ih, bind_tc_ok, pure_tc_eq]

/-- `Slice::contains` is `List.any` of the element equality. -/
theorem slice_contains_eq {T : Type _} (inst : core.cmp.PartialEq T T) (eq : T → T → Bool)
    (h : ∀ (a b : T), inst.eq a b = Result.ok (eq a b)) (s : Slice T) (x : T) :
    core.slice.Slice.contains inst s x = Result.ok (s.val.any (fun y => eq x y)) := by
  simp only [core.slice.Slice.contains]
  rw [anyM_congr (fun y => inst.eq x y) (fun y => Result.ok (eq x y)) (fun y => h x y)]
  rw [anyM_ok_any]

end AutomataBuilder.IteratorSpecs
