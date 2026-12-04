/-
Key equalities for the `indexmap` / `HashMap` bridges of `AutomataBuilder.IndexMapSpecs`.

The scans there are parameterised by a `Bool`-valued equality on keys; this module exhibits
such equalities for the key types of the remap (`U16`, `U32`, `Vec MultiTapeState`) and
proves that the generated instances' `eq` computes them.

`MultiTapeState` has no `DecidableEq` instance (the generated structure does not derive
one), so the equalities are stated with `Bool`s: `mtStateBEq` compares the two fields,
`eqList` compares two lists through it, and the `Vec` equality is the same over the `Vec`'s
`val`.  Each comes with a `= true ↔ =` lemma, which is what the container bridges consume.
-/
import AutomataBuilder.IndexMapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.KeyEqSpecs

/-! ## §1 Scalar equalities -/

/-- `u16` equality is the decided value equality. -/
theorem u16_eq (a b : Std.U16) :
    core.cmp.PartialEqU16.eq a b = Result.ok (decide (a = b)) := rfl

/-- `u32` equality is the decided value equality. -/
theorem u32_eq (a b : Std.U32) :
    core.cmp.PartialEqU32.eq a b = Result.ok (decide (a = b)) := rfl

/-- The `Eq` instance of `u32` behaves like `core.cmp.PartialEqU32`. -/
theorem u32_eqInst (a b : Std.U32) :
    (core.cmp.EqU32).partialEqInst.eq a b = Result.ok (decide (a = b)) := rfl

/-- The `Eq` instance of `u16` behaves like `core.cmp.PartialEqU16`. -/
theorem u16_eqInst (a b : Std.U16) :
    (core.cmp.EqU16).partialEqInst.eq a b = Result.ok (decide (a = b)) := rfl

/-! ## §2 `MultiTapeState` -/

/-- Field-wise `Bool` equality on `MultiTapeState`. -/
def mtStateBEq (a b : automata.terms_multitape.MultiTapeState) : Bool :=
  decide (a.tape_no = b.tape_no) && decide (a.tape_cell_state = b.tape_cell_state)

/-- `mtStateBEq` decides `MultiTapeState` equality. -/
theorem mtStateBEq_iff (a b : automata.terms_multitape.MultiTapeState) :
    mtStateBEq a b = true ↔ a = b := by
  rw [mtStateBEq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    automata.terms_multitape.MultiTapeState.mk.injEq]

/-- The generated `PartialEq` for `MultiTapeState` computes `mtStateBEq`. -/
theorem mtState_eq (a b : automata.terms_multitape.MultiTapeState) :
    (automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq).partialEqInst.eq a b =
      Result.ok (mtStateBEq a b) := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      by_cases h1 : a1 = b1 <;> by_cases h2 : (a2 : Std.U32) = b2 <;>
        simp [automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq,
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState,
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq,
          mtStateBEq, h1, h2]

/-! ## §3 Lists -/

/-- `List.allM` with `ok`-wrapped booleans is the `Bool` `List.all`. -/
theorem allM_ok_all {T : Type _} (p : T → Bool) :
    ∀ l : List T, List.allM (m := Result) (fun x => Result.ok (p x)) l = Result.ok (l.all p) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.allM, List.all_cons, h, ih, bind_tc_ok, pure_tc_eq]

/-- `List.allM` only looks at the pointwise values of its function. -/
theorem allM_congr {T : Type _} (p q : T → Result Bool) (h : ∀ x, p x = q x) :
    ∀ l : List T, List.allM p l = List.allM q l := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hq : q a = p a := (h a).symm
    cases hv : p a <;> simp [List.allM, hv, hq, ih, bind_tc_ok, pure_tc_eq]

/-- `Bool` equality of two lists through an element equality. -/
def eqList {T : Type _} (eq : T → T → Bool) : List T → List T → Bool
  | [], [] => true
  | a :: t, b :: bs => eq a b && eqList eq t bs
  | _, _ => false

/-- `eqList` is complete and sound for the element equality. -/
theorem eqList_iff {T : Type _} (eq : T → T → Bool)
    (heq : ∀ (a b : T), eq a b = true ↔ a = b) :
    ∀ l₁ l₂ : List T, eqList eq l₁ l₂ = true ↔ l₁ = l₂ := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [eqList]
    | cons b bs => simp [eqList]
  | cons a t ih =>
    cases l₂ with
    | nil => simp [eqList]
    | cons b bs =>
      simp only [eqList, Bool.and_eq_true, heq, List.cons.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih bs |>.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih bs |>.mpr h2⟩⟩

/-- The `Bool` `all` over a `zip` is `eqList` (given equal lengths; `zip` truncates). -/
theorem all_zip_eqList {T : Type _} (eq : T → T → Bool) :
    ∀ (l₁ l₂ : List T), l₁.length = l₂.length →
      (l₁.zip l₂).all (fun p => eq p.1 p.2) = eqList eq l₁ l₂ := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    intro h
    cases l₂ with
    | nil => rfl
    | cons b bs => simp at h
  | cons a t ih =>
    intro h
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      have h' : t.length = bs.length := by simpa using h
      simp [List.zip_cons_cons, List.all_cons, eqList, ih bs h']

/-! ## §4 `Vec` -/

/-- The `Vec` `PartialEq` (a zipped `allM`) computes `eqList` of the underlying lists. -/
theorem vecEq_eqList {T : Type _} (inst : core.cmp.PartialEq T T) (eq : T → T → Bool)
    (h : ∀ (a b : T), inst.eq a b = Result.ok (eq a b))
    (heq : ∀ (a b : T), eq a b = true ↔ a = b) (v0 v1 : alloc.vec.Vec T) :
    (core.cmp.PartialEqVec inst).eq v0 v1 = Result.ok (eqList eq v0.val v1.val) := by
  simp only [core.cmp.PartialEqVec, alloc.vec.partial_eq.PartialEqVec.eq]
  have hlen : v0.length = v1.length ↔ v0.val.length = v1.val.length := Iff.rfl
  by_cases hl : v0.length = v1.length
  · rw [if_pos hl]
    rw [allM_congr (fun p : T × T => inst.eq p.1 p.2)
      (fun p : T × T => Result.ok (eq p.1 p.2)) (fun p => h p.1 p.2)]
    rw [allM_ok_all (fun p : T × T => eq p.1 p.2) (List.zip v0.val v1.val)]
    rw [all_zip_eqList eq v0.val v1.val hl]
  · rw [if_neg hl]
    have hne : v0.val.length ≠ v1.val.length := fun hh => hl (hlen.mpr hh)
    have : eqList eq v0.val v1.val = false := by
      cases hh : eqList eq v0.val v1.val with
      | false => rfl
      | true =>
        have := (eqList_iff eq heq v0.val v1.val).mp hh
        exact absurd (by rw [this]) hne
    rw [this]

end AutomataBuilder.KeyEqSpecs
namespace AutomataBuilder.KeyEqSpecs

/-! ## §5 The instantiations used by the remap -/

/-- The `Vec MultiTapeState` `Eq` instance computes `eqList mtStateBEq`. -/
theorem vecMTState_eq (v0 v1 : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq).partialEqInst.eq v0 v1 =
      Result.ok (eqList mtStateBEq v0.val v1.val) :=
  vecEq_eqList _ mtStateBEq mtState_eq mtStateBEq_iff v0 v1

/-- `eqList mtStateBEq` decides `Vec MultiTapeState` equality. -/
theorem eqList_mtState_iff {l₁ l₂ : List automata.terms_multitape.MultiTapeState} :
    eqList mtStateBEq l₁ l₂ = true ↔ l₁ = l₂ :=
  eqList_iff mtStateBEq mtStateBEq_iff l₁ l₂

end AutomataBuilder.KeyEqSpecs
namespace AutomataBuilder.KeyEqSpecs

/-! ## §6 The `Equivalent` instance used by `contains_key` -/

/-- For an identity borrow, the blanket `Equivalent` instance is just the `Eq` instance of
the query type. -/
theorem blanket_equivalent_eq {Q : Type _} (ei : core.cmp.Eq Q) (bi : core.borrow.Borrow Q Q)
    (hb : ∀ k : Q, bi.borrow k = Result.ok k) (eq : Q → Q → Bool)
    (h : ∀ (q k : Q), ei.partialEqInst.eq q k = Result.ok (eq q k)) (q k : Q) :
    (equivalent.Equivalent.Blanket ei bi).equivalent q k = Result.ok (eq q k) := by
  simp only [equivalent.Equivalent.Blanket, equivalent.Equivalent.Blanket.equivalent,
    hb, Aeneas.Std.bind_ok, h]

/-- The `Equivalent` instance of the remap's `IndexMap` (key `Vec MultiTapeState`, query
`Vec MultiTapeState`) is `eqList mtStateBEq`. -/
theorem remap_equivalent_eq (q k : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    (equivalent.Equivalent.Blanket
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
        (core.borrow.Borrow.Blanket (alloc.vec.Vec
          automata.terms_multitape.MultiTapeState))).equivalent q k =
      Result.ok (eqList mtStateBEq q.val k.val) := by
  refine blanket_equivalent_eq _ _ ?_ _ (fun a b => vecMTState_eq a b) q k
  intro k'
  rfl

end AutomataBuilder.KeyEqSpecs
