/-
The key order of `MultiTapeProduct`, and the product clone.

`states_written` (`determine_state_written`'s result) is a `BTreeMap MultiTapeState
(BTreeSet MultiTapeProduct)`, so its inner inserts are `BTreeSet::insert` calls at the
`MultiTapeProduct` key type.  The container bridges (`BTreeEntrySpecs.btreeSet_insert_eq`)
need two side conditions at that key type — `TotalOrd` (the comparison always answers) and
`CmpEq` (the boolean equality the model uses is exactly "the comparison says `Equal`") —
and both are about the *generated* `Ord` instance of the product:

| term | what it compares |
|---|---|
| `MultiTapeTerm::cmp` | `position` first, then the `(u16, u32)` `state` pair (`Pair::cmp`) |
| `MultiTapeProduct::cmp` | the *lengths* of `_terms` first, then the vectors lexicographically |

That comparison was opaque through two axioms of `FunsExternal.lean`
(`core.cmp.Ordering.then_with`, `Pair.Insts.CoreCmpOrd.cmp`), which are now modelled
(`then_with` is `match self { Equal => f (), other => other }`, the pair comparison is
lexicographic), so the two `Ord` instances reduce to the pure comparisons computed by
`termCmpVal` / `mtProductCmpVal` below.  Note what the product order does **not** look at:
`_optimized` and `_annotation`.  So the equality it decides (`mpBEq`, the pointwise
`termBEq` over the term lists) is strictly coarser than `=` — a set that is handed a product
`BEq`-equal to one it already holds keeps the *old* element.  Statements about
`states_written` therefore have to be phrased with `mpBEq`, not with `=` (see
`OverlapKeyWrittenSpecs`).

| lemma | content |
|---|---|
| `term_cmp_eq` / `term_cmp_self` / `term_cmp_total` / `term_cmp_eq_iff` | the term order: value form, reflexivity, totality, `CmpEq` at `termBEq` |
| `cmpAux_total` / `cmpAux_self` | the lexicographic list scan, for any total / reflexive comparison |
| `mtProduct_cmp_eq` / `…_self` / `…_total` / `mtProduct_cmpEq` | the product order, the same four |
| `mpBEq_self` | a product is `mpBEq`-equal to itself (what the set insert needs) |
| `product_clone_id` | `MultiTapeProduct::clone` is the identity |
-/
import AutomataBuilder.VecOrdSpecs
import AutomataBuilder.RemapTermsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs

namespace AutomataBuilder.MTProductOrdSpecs

abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TermOrd := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd
abbrev ProdOrd := automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpOrd

/-! ## §1 The term order -/

/-- The equality the term order decides: `position`, then the `(u16, u32)` `state`. -/
def termBEq (a b : MTerm) : Bool :=
  decide (a.position = b.position) && decide (a.state = b.state)

/-- `position` equality is the value comparison. -/
theorem i64_eq_iff_compare (x y : Std.I64) : compare x.val y.val = Ordering.eq ↔ x = y :=
  ⟨fun h => IScalar.eq_of_val_eq (i := x) (j := y) (compare_eq_iff_eq (α := Int).mp h),
    fun h => by rw [h]; simp⟩

/-- `u16` equality is the value comparison. -/
theorem u16_eq_iff_compare (x y : Std.U16) : compare x.val y.val = Ordering.eq ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq (i := x) (j := y) (compare_eq_iff_eq (α := Nat).mp h),
    fun h => by rw [h]; simp⟩

/-- `u32` equality is the value comparison. -/
theorem u32_eq_iff_compare (x y : Std.U32) : compare x.val y.val = Ordering.eq ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq (i := x) (j := y) (compare_eq_iff_eq (α := Nat).mp h),
    fun h => by rw [h]; simp⟩

/-- `termBEq` is the conjunction of the three comparisons the order performs. -/
theorem termBEq_iff_cmp (a b : MTerm) :
    termBEq a b = true ↔
      compare (a.position : Std.I64).val (b.position : Std.I64).val = Ordering.eq ∧
      compare (a.state.1 : Std.U16).val (b.state.1 : Std.U16).val = Ordering.eq ∧
      compare (a.state.2 : Std.U32).val (b.state.2 : Std.U32).val = Ordering.eq := by
  rw [termBEq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    i64_eq_iff_compare, Prod.mk.injEq, u16_eq_iff_compare, u32_eq_iff_compare]

/-- The value `MultiTapeTerm::cmp` computes (the pure comparisons, `Result`-wrapped). -/
def termCmpVal (a b : MTerm) : Result Ordering :=
  match compare (a.position : Std.I64).val (b.position : Std.I64).val with
  | Ordering.eq =>
    (match compare (a.state.1 : Std.U16).val (b.state.1 : Std.U16).val with
     | Ordering.eq => Result.ok (compare (a.state.2 : Std.U32).val (b.state.2 : Std.U32).val)
     | o => Result.ok o)
  | o => Result.ok o

/-- **`MultiTapeTerm::cmp` is `termCmpVal`.**  (`then_with` and the pair comparison have to be
reducible for this: before they were modelled the whole comparison was opaque.) -/
theorem term_cmp_eq (a b : MTerm) : TermOrd.cmp a b = termCmpVal a b := by
  simp only [automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp,
    automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once,
    core.cmp.Ordering.then_with, Pair.Insts.CoreCmpOrd.cmp,
    liftFun2, core.cmp.impls.OrdI64.cmp, core.cmp.impls.OrdU16.cmp,
    core.cmp.impls.OrdU32.cmp, Aeneas.Std.lift, Aeneas.Std.bind_ok, termCmpVal]
  rfl

/-- The term comparison is total. -/
theorem term_cmp_total (a b : MTerm) : ∃ o, TermOrd.cmp a b = Result.ok o := by
  rw [term_cmp_eq]
  unfold termCmpVal
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The term comparison is reflexive. -/
theorem term_cmp_self (a : MTerm) : TermOrd.cmp a a = Result.ok Ordering.eq := by
  rw [term_cmp_eq]
  unfold termCmpVal
  simp

/-- The term comparison decides `termBEq`. -/
theorem term_cmp_eq_iff (a b : MTerm) :
    TermOrd.cmp a b = Result.ok Ordering.eq ↔ termBEq a b = true := by
  rw [term_cmp_eq, termBEq_iff_cmp]
  unfold termCmpVal
  cases h1 : compare (a.position : Std.I64).val (b.position : Std.I64).val with
  | lt => simp [h1]
  | gt => simp [h1]
  | eq =>
    cases h2 : compare (a.state.1 : Std.U16).val (b.state.1 : Std.U16).val with
    | lt => simp [h1, h2]
    | gt => simp [h1, h2]
    | eq =>
      cases h3 : compare (a.state.2 : Std.U32).val (b.state.2 : Std.U32).val with
      | lt => simp [h1, h2, h3]
      | gt => simp [h1, h2, h3]
      | eq => simp [h1, h2, h3]

/-! ## §2 The lexicographic list scan -/

/-- `cmpAux` is total for a total comparison. -/
theorem cmpAux_total {T : Type _} (cmp : T → T → Result Ordering)
    (htot : ∀ a b, ∃ o, cmp a b = Result.ok o) :
    ∀ (l₁ l₂ : List T), ∃ o, alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux cmp l₁ l₂ = Result.ok o := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> exact ⟨_, rfl⟩
  | cons x xs ih =>
    intro l₂
    cases l₂ with
    | nil => exact ⟨_, rfl⟩
    | cons y ys =>
      obtain ⟨o, ho⟩ := htot x y
      simp only [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, ho, Aeneas.Std.bind_ok]
      cases o with
      | lt => exact ⟨_, rfl⟩
      | gt => exact ⟨_, rfl⟩
      | eq => exact ih ys

/-- `cmpAux` is reflexive for a reflexive comparison. -/
theorem cmpAux_self {T : Type _} (cmp : T → T → Result Ordering)
    (hself : ∀ a, cmp a a = Result.ok Ordering.eq) :
    ∀ l : List T, alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux cmp l l = Result.ok Ordering.eq := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux, hself, Aeneas.Std.bind_ok]
    exact ih

/-- `eqList` only relates lists of the same length. -/
theorem eqList_length {T : Type _} (eq : T → T → Bool) :
    ∀ (l₁ l₂ : List T), KeyEqSpecs.eqList eq l₁ l₂ = true → l₁.length = l₂.length := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b bs => simp [KeyEqSpecs.eqList] at h
  | cons a t ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [KeyEqSpecs.eqList] at h
    | cons b bs =>
      simp only [KeyEqSpecs.eqList, Bool.and_eq_true] at h
      simp only [List.length_cons]
      rw [ih bs h.2]

/-- `eqList` is `false` on lists of different lengths. -/
theorem eqList_eq_false_of_length_ne {T : Type _} (eq : T → T → Bool) :
    ∀ (l₁ l₂ : List T), l₁.length ≠ l₂.length → KeyEqSpecs.eqList eq l₁ l₂ = false := by
  intro l₁ l₂ h
  cases hl : KeyEqSpecs.eqList eq l₁ l₂ with
  | false => rfl
  | true => exact absurd (eqList_length eq l₁ l₂ hl) h

/-! ## §3 The product order -/

/-- The equality the product order decides: pointwise `termBEq` over the two term lists. -/
def mpBEq (p q : MTP) : Bool := KeyEqSpecs.eqList termBEq p._terms.val q._terms.val

/-- The value `MultiTapeProduct::cmp` computes. -/
def mtProductCmpVal (p q : MTP) : Result Ordering :=
  match compare (p._terms.val.length) (q._terms.val.length) with
  | Ordering.eq =>
    alloc.vec.Vec.Insts.CoreCmpOrd.cmpAux TermOrd.cmp p._terms.val q._terms.val
  | o => Result.ok o

/-- **`MultiTapeProduct::cmp` is `mtProductCmpVal`.** -/
theorem mtProduct_cmp_eq (p q : MTP) : ProdOrd.cmp p q = mtProductCmpVal p q := by
  simp only [automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpOrd.cmp,
    automata.terms_multitape.OrdMultiTapeProduct.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once,
    core.cmp.Ordering.then_with, alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
    liftFun2, core.cmp.impls.OrdUsize.cmp, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    alloc.vec.Vec.len, mtProductCmpVal]
  rfl

/-- The product comparison is total. -/
theorem mtProduct_cmp_total (p q : MTP) : ∃ o, ProdOrd.cmp p q = Result.ok o := by
  rw [mtProduct_cmp_eq]
  unfold mtProductCmpVal
  split
  · exact cmpAux_total TermOrd.cmp term_cmp_total _ _
  · exact ⟨_, rfl⟩

/-- The product comparison is reflexive. -/
theorem mtProduct_cmp_self (p : MTP) : ProdOrd.cmp p p = Result.ok Ordering.eq := by
  rw [mtProduct_cmp_eq]
  unfold mtProductCmpVal
  rw [show compare (p._terms.val.length) (p._terms.val.length) = Ordering.eq from by simp]
  exact cmpAux_self TermOrd.cmp term_cmp_self p._terms.val

/-- The product comparison decides `mpBEq`. -/
theorem mtProduct_cmpEq : CmpEq ProdOrd mpBEq := by
  intro p q
  rw [mtProduct_cmp_eq]
  unfold mtProductCmpVal mpBEq
  cases h : compare (p._terms.val.length) (q._terms.val.length) with
  | lt =>
    have hne : p._terms.val.length ≠ q._terms.val.length := by
      intro he
      rw [he] at h
      simp at h
    simp [eqList_eq_false_of_length_ne termBEq _ _ hne]
  | gt =>
    have hne : p._terms.val.length ≠ q._terms.val.length := by
      intro he
      rw [he] at h
      simp at h
    simp [eqList_eq_false_of_length_ne termBEq _ _ hne]
  | eq =>
    have hlen : p._terms.val.length = q._terms.val.length := by
      simpa using (compare_eq_iff_eq (α := Nat).mp h)
    simp only [h, reduceCtorEq]
    exact AutomataBuilder.VecOrdSpecs.cmpAux_cmpEq TermOrd.cmp termBEq term_cmp_eq_iff
      term_cmp_total p._terms.val q._terms.val

/-- A product is `mpBEq`-equal to itself — what a `BTreeSet::insert` needs in order to keep
the element (it may keep an older, `mpBEq`-equal one instead of the inserted value). -/
theorem mpBEq_self (p : MTP) : mpBEq p p = true :=
  mtProduct_cmpEq p p |>.mp (mtProduct_cmp_self p)

/-! ## §4 The product clone -/

/-- `MultiTapeProduct::clone` is the identity (three identity clones). -/
theorem product_clone_id (p : MTP) :
    automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone p = Result.ok p := by
  obtain ⟨ts, opt, ann⟩ := p
  unfold automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone
  simp only [AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id,
    AutomataBuilder.RemapTermsSpecs.string_clone_id, lift, Aeneas.Std.bind_ok]

end AutomataBuilder.MTProductOrdSpecs
