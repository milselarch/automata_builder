/-
The association-list laws behind `AutomataTransitionsGroup.add_transition`.

`std.collections.hash.map.HashMap` is modelled (`TypesExternal`) as a plain association
list `entries : List (K × V)`, with `_getGo` (lookup) and `_insertGo` (insert/replace) as the
two recursive scans.  `add_transition` branches on `_getGo`:

* `none` — a *fresh* key: it appends a binding `(input_terms, index)` to the map and the
  transition to `g.transitions`;
* `some i` — a *duplicate*: it compares the stored transition's output state.

This module supplies the list-level fact the fresh branch needs:

`getGo_insertGo_none` — if the lookup of `ts` finds nothing, the insert appends the binding.

Two side conditions are needed and are proved concretely for the key type `Vec Term`:

* totality: the comparison always returns `Result.ok` of a `Bool` (needed because `Result`
  is an `ITree`, so a scan step only reduces when the comparison's *value* is known);
* symmetry: `eq a b = eq b a` (the lookup compares `q' q`, the insert compares `k k'`).

Both come from `vecTerm_eq`: the `Vec` comparison is `eqList` of the elementwise one, which
is `decide`-based on the `position`/`state` fields (`Term`'s Rust `PartialEq` ignores the
`_optimized`/`_debug_info` fields).
-/
import AutomataBuilder.KeyEqSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.KeyEqSpecs

namespace AutomataBuilder.HashMapAssocSpecs

abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term

/-- The `Eq` instance of the transition map's key type (`Vec Term`). -/
abbrev EQI : core.cmp.Eq TermVec :=
  alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global automata.terms.Term.Insts.CoreCmpEq

/-- The `Vec Term` comparison, in the form the scans reduce to. -/
abbrev eqT (a b : TermVec) : Result Bool :=
  alloc.vec.partial_eq.PartialEqVec.eq automata.terms.Term.Insts.CoreCmpPartialEqTerm a b

/-! ## §1 The key equality of `Term` -/

/-- Field-wise `Bool` equality on `Term`, i.e. what `Term`'s Rust `PartialEq` compares
(`position` and `state`; `_optimized` and `_debug_info` are ignored). -/
def termBEq (a b : Term) : Bool :=
  decide (a.position = b.position) && decide (a.state = b.state)

theorem termBEq_symm (a b : Term) : termBEq a b = termBEq b a := by
  simp only [termBEq, eq_comm, Bool.and_comm]

/-- The generated `PartialEq` for `Term` computes `termBEq`. -/
theorem term_eq (a b : Term) :
    automata.terms.Term.Insts.CoreCmpPartialEqTerm.eq a b = Result.ok (termBEq a b) := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      by_cases h1 : a1 = b1 <;> by_cases h2 : (a2 : Std.U32) = b2 <;>
        simp [automata.terms.Term.Insts.CoreCmpPartialEqTerm.eq, termBEq, h1, h2]

/-- `eqList eq` is true only for lists of equal length. -/
theorem eqList_true_length {T : Type _} (eq : T → T → Bool) :
    ∀ l₁ l₂ : List T, eqList eq l₁ l₂ = true → l₁.length = l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ <;> simp [eqList] at h ⊢
  | cons a t ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [eqList] at h
    | cons b bs =>
      simp only [eqList, Bool.and_eq_true] at h
      simpa using ih bs h.2

/-- **The `Vec Term` equality computes `eqList termBEq`** (`vecEq_eqList` for `Term`; here
`termBEq` is only decidable on the two compared fields, so the length argument uses
`eqList_true_length` instead of full equality of the lists). -/
theorem vecTerm_eq (v0 v1 : TermVec) :
    eqT v0 v1 = Result.ok (eqList termBEq v0.val v1.val) := by
  simp only [eqT, alloc.vec.partial_eq.PartialEqVec.eq]
  have hlen : v0.length = v1.length ↔ v0.val.length = v1.val.length := Iff.rfl
  by_cases hl : v0.length = v1.length
  · rw [if_pos hl]
    rw [allM_congr (fun p : Term × Term =>
        automata.terms.Term.Insts.CoreCmpPartialEqTerm.eq p.1 p.2)
      (fun p : Term × Term => Result.ok (termBEq p.1 p.2)) (fun p => term_eq p.1 p.2)]
    rw [allM_ok_all (fun p : Term × Term => termBEq p.1 p.2) (List.zip v0.val v1.val)]
    rw [all_zip_eqList termBEq v0.val v1.val hl]
  · rw [if_neg hl]
    have hne : v0.val.length ≠ v1.val.length := fun hh => hl (hlen.mpr hh)
    have hz : eqList termBEq v0.val v1.val = false := by
      cases hh : eqList termBEq v0.val v1.val with
      | false => rfl
      | true => exact absurd (eqList_true_length termBEq _ _ hh) hne
    rw [hz]

/-- **Totality** of the key equality. -/
theorem vecTerm_eq_tot (a b : TermVec) : ∃ c : Bool, eqT a b = Result.ok c :=
  ⟨_, vecTerm_eq a b⟩

/-- **`eqList` transports through a function respecting the element equality.**  This is how a
key found by the (field-wise) equality of `Term` is turned into a key whose `toTransition` image
is the query's: the image only reads the two compared fields. -/
theorem eqList_map {T α : Type _} (eq : T → T → Bool) (f : T → α)
    (hf : ∀ a b, eq a b = true → f a = f b) :
    ∀ {l₁ l₂ : List T}, eqList eq l₁ l₂ = true → l₁.map f = l₂.map f := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b bs => simp [eqList] at h
  | cons a t ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [eqList] at h
    | cons b bs =>
      simp only [eqList, Bool.and_eq_true] at h
      simp only [List.map_cons, hf a b h.1, ih h.2]

/-- `eqList` is symmetric when the element equality is. -/
theorem eqList_symm {T : Type _} (eq : T → T → Bool) (hs : ∀ a b, eq a b = eq b a) :
    ∀ l₁ l₂ : List T, eqList eq l₁ l₂ = eqList eq l₂ l₁ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> rfl
  | cons a t ih =>
    intro l₂
    cases l₂ with
    | nil => rfl
    | cons b bs => simp only [eqList, hs a b, ih bs, Bool.and_comm]

/-- **Symmetry** of the key equality. -/
theorem eqT_symm (a b : TermVec) : eqT a b = eqT b a := by
  rw [vecTerm_eq a b, vecTerm_eq b a, eqList_symm termBEq termBEq_symm]

theorem EQI_eq_eqT (a b : TermVec) : EQI.partialEqInst.eq a b = eqT a b := rfl

/-! ## §2 The scans -/

/-- **A fresh key is appended.**  If the lookup of `ts` in the association list finds
nothing, then inserting `ts` appends the binding `(ts, n)` — the list-level content of
`add_transition`'s `none` branch. -/
theorem getGo_insertGo_none {V : Type _} (ts : TermVec) (n : V) :
    ∀ es : List (TermVec × V),
      std.collections.hash.map.HashMap._getGo
          (core.borrow.Borrow.Blanket TermVec) EQI ts es = Result.ok none →
        std.collections.hash.map.HashMap._insertGo EQI ts n es
          = Result.ok (none, es ++ [(ts, n)]) := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    intro hg
    obtain ⟨c, hc⟩ := vecTerm_eq_tot k ts
    simp only [std.collections.hash.map.HashMap._getGo,
      core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok, EQI_eq_eqT, hc] at hg
    cases c with
    | true => simp at hg
    | false =>
      have hrest : std.collections.hash.map.HashMap._getGo
          (core.borrow.Borrow.Blanket TermVec) EQI ts rest = Result.ok none := by
        simpa using hg
      simp only [std.collections.hash.map.HashMap._insertGo, EQI_eq_eqT,
        ← eqT_symm k ts, hc, Aeneas.Std.bind_ok]
      simp only [Bool.false_eq_true, if_false]
      rw [ih hrest, Aeneas.Std.bind_ok]
      rfl

/-- The `HashMap`-level form of `getGo_insertGo_none`. -/
theorem hashMap_get_none_insert {V : Type _}
    (m : std.collections.hash.map.HashMap TermVec V std.hash.random.RandomState
      alloc.alloc.Global)
    (ts : TermVec) (n : V)
    (hg : std.collections.hash.map.HashMap.get EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash) EQI m ts = Result.ok none) :
    std.collections.hash.map.HashMap.insert EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m ts n
      = Result.ok (none, { entries := m.entries ++ [(ts, n)] }) := by
  have hg' : std.collections.hash.map.HashMap._getGo
      (core.borrow.Borrow.Blanket TermVec) EQI ts m.entries = Result.ok none := hg
  rw [std.collections.hash.map.HashMap.insert,
    getGo_insertGo_none ts n m.entries hg', Aeneas.Std.bind_ok]

/-- **A successful lookup comes from an entry.**  If the association-list scan finds `ts` and
reports the value `n`, then some entry `(k, n)` of the list is a key equal to `ts` — which is the
fact that lets `MapWF` be applied to the entry `add_transition`'s duplicate branch read. -/
theorem getGo_mem {V : Type _} (ts : TermVec) (n : V) :
    ∀ es : List (TermVec × V),
      std.collections.hash.map.HashMap._getGo
          (core.borrow.Borrow.Blanket TermVec) EQI ts es = Result.ok (some n) →
        ∃ k : TermVec, (k, n) ∈ es ∧ eqT k ts = Result.ok true := by
  intro es
  induction es with
  | nil => intro h; simp [std.collections.hash.map.HashMap._getGo] at h
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    intro hg
    obtain ⟨c, hc⟩ := vecTerm_eq_tot k ts
    simp only [std.collections.hash.map.HashMap._getGo,
      core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok, EQI_eq_eqT, hc] at hg
    cases c with
    | true =>
      simp only [if_true, Result.ok.injEq, Option.some.injEq] at hg
      subst hg
      exact ⟨k, List.mem_cons_self, hc⟩
    | false =>
      simp only [Bool.false_eq_true, if_false] at hg
      obtain ⟨k', hk', heq⟩ := ih hg
      exact ⟨k', List.mem_cons_of_mem _ hk', heq⟩

end AutomataBuilder.HashMapAssocSpecs
