/-
The `Vec` ordering: total, and deciding `eqList`.

`FunsExternal.lean` models `Ord for Vec` as the lexicographic comparison of the element
lists (`cmpAux`). The remap's `BTreeSet`s are keyed by `Vec MultiTapeState`, so both the
container bridge (`BTreeSet::insert` needs a `TotalOrd`) and the *content* lemma (it needs
a `CmpEq`, i.e. that the comparison decides the equality the set uses) are needed at that
key type.

`TotalOrd` is only "the comparison returns *some* ordering"; `CmpEq ord eq` is
`ord.cmp a b = ok eq ↔ eq a b = true`.
-/
import AutomataBuilder.KeyEqSpecs
import AutomataBuilder.MapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.MapSpecs

namespace AutomataBuilder.VecOrdSpecs

/-! ## §1 `MultiTapeState` -/

/-- The generated `Ord` for `MultiTapeState` is total. -/
theorem mtState_totalOrd :
    TotalOrd automata.terms_multitape.MultiTapeState
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd := by
  intro a b
  simp only [automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd,
    automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd.cmp, Aeneas.Std.bind_ok,
    Aeneas.Std.lift]
  split <;> exact ⟨_, rfl⟩

/-- The pure `u16` comparison reports equality exactly on equal values. -/
theorem u16_cmp_eq_iff (x y : Std.U16) :
    core.cmp.impls.OrdU16.cmp x y = Ordering.eq ↔ x = y := by
  have h := cmpEq_u16 x y
  simp only [CmpEq, MapSpecs.eqU16] at h
  constructor
  · intro hc
    have h1 : core.cmp.OrdU16.cmp x y = Result.ok Ordering.eq := by
      rw [show core.cmp.OrdU16.cmp x y =
        Result.ok (core.cmp.impls.OrdU16.cmp x y) from rfl, hc]
    have h2 : decide (x.val = y.val) = true := (h.mp h1)
    exact UScalar.eq_of_val_eq (of_decide_eq_true h2)
  · intro hc
    have h1 : decide (x.val = y.val) = true := by simp [hc]
    have h2 : core.cmp.OrdU16.cmp x y = Result.ok Ordering.eq := h.mpr h1
    rw [show core.cmp.OrdU16.cmp x y =
      Result.ok (core.cmp.impls.OrdU16.cmp x y) from rfl] at h2
    simpa using h2

/-- The pure `u32` comparison reports equality exactly on equal values. -/
theorem u32_cmp_eq_iff (x y : Std.U32) :
    core.cmp.impls.OrdU32.cmp x y = Ordering.eq ↔ x = y := by
  have h := cmpEq_u32 x y
  simp only [CmpEq, MapSpecs.eqU32] at h
  constructor
  · intro hc
    have h1 : core.cmp.OrdU32.cmp x y = Result.ok Ordering.eq := by
      rw [show core.cmp.OrdU32.cmp x y =
        Result.ok (core.cmp.impls.OrdU32.cmp x y) from rfl, hc]
    have h2 : decide (x.val = y.val) = true := (h.mp h1)
    exact UScalar.eq_of_val_eq (of_decide_eq_true h2)
  · intro hc
    have h1 : decide (x.val = y.val) = true := by simp [hc]
    have h2 : core.cmp.OrdU32.cmp x y = Result.ok Ordering.eq := h.mpr h1
    rw [show core.cmp.OrdU32.cmp x y =
      Result.ok (core.cmp.impls.OrdU32.cmp x y) from rfl] at h2
    simpa using h2

/-- The generated `Ord` for `MultiTapeState` reports equality exactly on equal states. -/
theorem mtState_cmp_eq_iff (a b : automata.terms_multitape.MultiTapeState) :
    automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd.cmp a b =
      Result.ok Ordering.eq ↔ a = b := by
  cases a with
  | mk a1 a2 =>
  cases b with
  | mk b1 b2 =>
  simp only [automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd,
    automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd.cmp, Aeneas.Std.bind_ok,
    Aeneas.Std.lift, automata.terms_multitape.MultiTapeState.mk.injEq,
    core.cmp.impls.OrdU16.cmp, core.cmp.impls.OrdU32.cmp]
  cases hc : compare (a1 : Std.U16).val (b1 : Std.U16).val with
  | lt =>
    simp only [reduceCtorEq]
    constructor
    · intro h; simp at h
    · rintro ⟨h1, -⟩
      rw [h1] at hc
      simp at hc
  | gt =>
    simp only [reduceCtorEq]
    constructor
    · intro h; simp at h
    · rintro ⟨h1, -⟩
      rw [h1] at hc
      simp at hc
  | eq =>
    have h1 : (a1 : Std.U16) = b1 := UScalar.eq_of_val_eq (compare_eq_iff_eq.mp hc)
    subst h1
    simp only [Result.ok.injEq, true_and]
    constructor
    · intro h
      exact UScalar.eq_of_val_eq (compare_eq_iff_eq.mp h)
    · intro h
      rw [h]
      simp

/-- The generated `Ord` for `MultiTapeState` decides `mtStateBEq`. -/
theorem mtState_cmpEq :
    CmpEq automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd mtStateBEq := by
  intro a b
  rw [mtState_cmp_eq_iff, mtStateBEq_iff]

/-! ## §2 The lexicographic comparison -/

/-- `cmpAux` decides `eqList`. -/
theorem cmpAux_cmpEq {T : Type _} (cmp : T → T → Result Ordering) (eq : T → T → Bool)
    (heq : ∀ (a b : T), cmp a b = Result.ok Ordering.eq ↔ eq a b = true)
    (htot : ∀ (a b : T), ∃ o, cmp a b = Result.ok o) :
    ∀ (l₁ l₂ : List T),
      alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux cmp l₁ l₂ = Result.ok Ordering.eq ↔
        KeyEqSpecs.eqList eq l₁ l₂ = true := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, KeyEqSpecs.eqList]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, KeyEqSpecs.eqList]
    | cons y ys =>
      obtain ⟨o, ho⟩ := htot x y
      simp only [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, ho, Aeneas.Std.bind_ok,
        KeyEqSpecs.eqList, Bool.and_eq_true, heq]
      cases o with
      | lt =>
        have hne : eq x y = false := by
          cases hq : eq x y with
          | false => rfl
          | true => exact absurd ((heq x y).mpr hq) (by rw [ho]; simp)
        simp [hne]
      | gt =>
        have hne : eq x y = false := by
          cases hq : eq x y with
          | false => rfl
          | true => exact absurd ((heq x y).mpr hq) (by rw [ho]; simp)
        simp [hne]
      | eq =>
        have hq : eq x y = true := (heq x y).mp (by rw [ho])
        simpa [hq] using ih ys

/-- `cmpAux` always returns an ordering. -/
theorem cmpAux_total {T : Type _} (cmp : T → T → Result Ordering)
    (htot : ∀ (a b : T), ∃ o, cmp a b = Result.ok o) :
    ∀ (l₁ l₂ : List T), ∃ o, alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux cmp l₁ l₂
      = Result.ok o := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> exact ⟨_, rfl⟩
  | cons x xs ih =>
    cases l₂ with
    | nil => exact ⟨_, rfl⟩
    | cons y ys =>
      obtain ⟨o, ho⟩ := htot x y
      simp only [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, ho, Aeneas.Std.bind_ok]
      cases o with
      | lt => exact ⟨_, rfl⟩
      | gt => exact ⟨_, rfl⟩
      | eq => exact ih ys

/-! ## §3 `Vec MultiTapeState` -/

/-- The `Vec` ordering is total. -/
theorem vec_totalOrd :
    TotalOrd (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd) := by
  intro a b
  exact cmpAux_total _ (fun x y => mtState_totalOrd x y) a.val b.val

/-- The `Vec` ordering decides the equality the remap's sets use. -/
theorem vec_cmpEq :
    CmpEq (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd)
      (fun a b : alloc.vec.Vec automata.terms_multitape.MultiTapeState =>
        KeyEqSpecs.eqList mtStateBEq a.val b.val) := by
  intro a b
  exact cmpAux_cmpEq _ _ (fun x y => mtState_cmpEq x y) (fun x y => mtState_totalOrd x y)
    a.val b.val

end AutomataBuilder.VecOrdSpecs
