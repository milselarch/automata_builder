/-
**`MultiTapeProduct`'s `Eq` instance, characterized** — the comparison `IndexSet::insert` and
`ProductWritesMap::get` both use.

Session 99 recorded two facts about this comparison and left them as facts:

* `MemEq x l` (= "`x` is in the set") had to be stated with **both** orientations of `eq` as
  disjuncts, because "the instance's symmetry/transitivity are not in the tree";
* the load's *completeness* is only up to `MemEq`, i.e. the answer's literal membership is not
  known.

Both were consequences of not knowing what the comparison *is*.  It is: `MultiTapeProduct`'s
`PartialEq` compares `_terms` and nothing else (`_optimized`/`_annotation` are not looked at), the
`Vec` comparison is length plus a pointwise `allM` over `zip`, and `MultiTapeTerm`'s comparison
looks at `position` and `state` (not `_optimized`, not `_debug_info`).  So

    eqMTP a b = .Ok true  ↔  a._terms.val.map termKey = b._terms.val.map termKey

with `termKey t := (t.position, t.state)`.  Everything session 99 needed follows: the instance is
*reflexive, symmetric and transitive* (`eqMTP_refl/_symm/_trans`), `MemEq`'s three disjuncts collapse
to one (`memEq_iff`), and the load's completeness becomes a statement about `termKey`-equal
products (`loads_terms_eq_of_loadsTo`).

Why it matters for the residue: the transport session 99 (and the s99 handover) called the next
gap — "`pwm`'s key comparison must agree with the product `Eq`" — is a statement about
`termKey`-equal products, and `pwm.get`'s own comparison is this very instance, so the two agree by
construction; what is left of that route is a congruence of the map's scan, not a missing law.
-/
import AutomataBuilder.LoadProductsContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductEqSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev VecMTT := alloc.vec.Vec MTT
abbrev mtpEq := automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct
abbrev mttEq := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm

open AutomataBuilder.LoadProductsContentsSpecs (MemEq eqMTP memEq_of_eq_left memEq_of_mem)

/-! ## §1 The term comparison -/

/-- What the comparison looks at: a term's position and its `(tape, cell state)` pair. -/
def termKey (t : MTT) : Std.I64 × (Std.U16 × Std.U32) := (t.position, t.state)

/-- The `(tape, cell state)` pair comparison answers `true` on equal pairs. -/
theorem pairState_refl (a : Std.U16 × Std.U32) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32 a a
      = Result.ok true := by
  obtain ⟨a1, a2⟩ := a
  rw [show Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
        (a1, a2) (a1, a2)
      = Aeneas.Std.bind (core.cmp.PartialEqU16.eq a1 a1) (fun b =>
          if b then core.cmp.PartialEqU32.eq a2 a2 else Result.ok false) from rfl,
    AutomataBuilder.KeyEqSpecs.u16_eq, Aeneas.Std.bind_ok]
  simp [AutomataBuilder.KeyEqSpecs.u32_eq]

/-- The `(tape, cell state)` pair comparison is decided equality of the pair. -/
theorem pairState_iff (a b : Std.U16 × Std.U32) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32 a b
      = Result.ok true ↔ a = b := by
  constructor
  · intro h
    exact AutomataBuilder.ProductWritesSpecs.pairState_eq_true a b h
  · intro h
    rw [← h]
    exact pairState_refl a

/-- **`MultiTapeTerm`'s equality, characterized**: same position and same `(tape, state)`. -/
theorem mtt_iff (a b : MTT) : mttEq.eq a b = Result.ok true ↔ termKey a = termKey b := by
  rw [show mttEq.eq a b
      = (if a.position = b.position then
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
            a.state b.state
        else Result.ok false) from rfl]
  by_cases hp : a.position = b.position
  · rw [ite_eq_left hp]
    show _ ↔ (a.position, a.state) = (b.position, b.state)
    rw [Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨hp, pairState_iff a.state b.state |>.1 h⟩
    · rintro ⟨-, hs⟩
      exact pairState_iff a.state b.state |>.2 hs
  · rw [ite_eq_right hp]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h
      exact absurd (Prod.mk.injEq .. ▸ h).1 hp

/-! ## §2 `allM` over a `zip`, and the vector comparison -/

/-- **An `allM` scan over a `zip` passes when every pair does** (the converse of
`ProductWritesSpecs.allM_true_imp`). -/
theorem allM_zip_true {T U : Type _} (f : T → U → Result Bool) (l1 : List T) (l2 : List U)
    (h : ∀ p ∈ List.zip l1 l2, f p.1 p.2 = Result.ok true) :
    List.allM (fun p : T × U => f p.1 p.2) (List.zip l1 l2) = Result.ok true := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [List.allM, Aeneas.Std.pure_tc_eq]
  | cons a l1 ih =>
    cases l2 with
    | nil => simp [List.allM, Aeneas.Std.pure_tc_eq]
    | cons b l2 =>
      rw [List.zip_cons_cons, List.allM_cons]
      have h1 : f a b = Result.ok true := h (a, b) (by simp)
      rw [h1]
      simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.pure_tc_eq, ite_true]
      exact ih l2 (fun p hp => h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))

/-- Pointwise `termKey`-equality of the members of a `zip`, from equality of the mapped lists. -/
theorem key_eq_of_zip {γ : Type _} (f : MTT → γ) :
    ∀ (l1 l2 : List MTT), l1.map f = l2.map f →
      ∀ p ∈ List.zip l1 l2, f p.1 = f p.2
  | [], l2, h, p, hp => by simp [List.zip] at hp
  | a :: l1, [], h, p, hp => by simp [List.zip] at hp
  | a :: l1, b :: l2, h, p, hp => by
    have hab : f a = f b := by
      have := congrArg List.head? h
      simpa using this
    have htail : l1.map f = l2.map f := by
      have := congrArg List.tail h
      simpa using this
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hab
    · exact key_eq_of_zip f l1 l2 htail p hp'

/-- **The terms-vector comparison, characterized** — length plus pointwise `termKey`. -/
theorem vec_iff (a b : VecMTT) :
    alloc.vec.partial_eq.PartialEqVec.eq mttEq a b = Result.ok true ↔
      a.val.map termKey = b.val.map termKey := by
  rw [show alloc.vec.partial_eq.PartialEqVec.eq mttEq a b
      = (if a.length = b.length then
          List.allM (fun (p : MTT × MTT) => mttEq.eq p.1 p.2) (List.zip a.val b.val)
        else Result.ok false) from rfl]
  by_cases hl : a.length = b.length
  · rw [ite_eq_left hl]
    have hlen : a.val.length = b.val.length := by simpa using hl
    constructor
    · intro h
      have hall := AutomataBuilder.ProductWritesSpecs.allM_true_imp _ _ h
      have hmtt : ∀ p ∈ List.zip a.val b.val, termKey p.1 = termKey p.2 :=
        fun p hp => mtt_iff p.1 p.2 |>.1 (hall p hp)
      exact AutomataBuilder.ProductWritesSpecs.map_eq_of_zip termKey a.val b.val hmtt hlen
    · intro h
      exact allM_zip_true (fun x y => mttEq.eq x y) a.val b.val
        (fun p hp => mtt_iff p.1 p.2 |>.2 (key_eq_of_zip termKey a.val b.val h p hp))
  · rw [ite_eq_right hl]
    constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      have hlen' : a.val.length = b.val.length := by
        have := congrArg List.length h
        simpa using this
      exact absurd hlen' hl

/-! ## §3 The product comparison, and the instance's laws -/

/-- **`MultiTapeProduct`'s equality, characterized.**  Only the terms are compared, and two terms
compare equal when their `(position, (tape, cell state))` keys agree: the product's `_optimized`
and `_annotation` fields are *not* part of the comparison. -/
theorem mtp_iff (a b : MTP) : mtpEq.eq a b = Result.ok true ↔
    a._terms.val.map termKey = b._terms.val.map termKey := by
  rw [show mtpEq.eq a b
      = alloc.vec.partial_eq.PartialEqVec.eq mttEq a._terms b._terms from rfl]
  exact vec_iff a._terms b._terms

/-- The same, for the `Eq` *instance* the containers use (`LoadProductsContentsSpecs.eqMTP`). -/
theorem eqMTP_iff (a b : MTP) : eqMTP a b = Result.ok true ↔
    a._terms.val.map termKey = b._terms.val.map termKey := by
  rw [show eqMTP a b
      = (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq).partialEqInst.eq a b from rfl]
  exact mtp_iff a b

theorem eqMTP_refl (a : MTP) : eqMTP a a = Result.ok true :=
  eqMTP_iff a a |>.2 rfl

theorem eqMTP_symm {a b : MTP} (h : eqMTP a b = Result.ok true) : eqMTP b a = Result.ok true :=
  eqMTP_iff b a |>.2 ((eqMTP_iff a b |>.1 h).symm)

theorem eqMTP_trans {a b c : MTP} (h1 : eqMTP a b = Result.ok true)
    (h2 : eqMTP b c = Result.ok true) : eqMTP a c = Result.ok true :=
  eqMTP_iff a c |>.2 ((eqMTP_iff a b |>.1 h1).trans (eqMTP_iff b c |>.1 h2))

/-- `MemEq`'s three disjuncts are one: the two orientations of the comparison are the same
relation, and `x = y` implies it (`eqMTP_refl`). -/
theorem memEq_iff (x : MTP) (l : List MTP) :
    MemEq x l ↔ ∃ y, y ∈ l ∧ eqMTP x y = Result.ok true := by
  constructor
  · intro h
    obtain ⟨y, hy, h'⟩ := h
    refine ⟨y, hy, ?_⟩
    rcases h' with rfl | h' | h'
    · exact eqMTP_refl x
    · exact h'
    · exact eqMTP_symm h'
  · intro h
    obtain ⟨y, hy, h'⟩ := h
    exact memEq_of_eq_left hy h'

/-- **The load's completeness, literally**: every product stored at a position the query's path
reaches is `termKey`-equal to one of the products the load answers with.  (Session 99 could only
state this as `MemEq` — membership up to the comparison; `memEq_iff` makes the comparison
concrete.) -/
theorem loads_terms_eq (self : automata.multi_tape_product_trie.MultiTapeProductTrie)
    (product : MTP)
    (mps : indexmap.set.IndexSet MTP std.hash.random.RandomState)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products self product
      = Result.ok mps) :
    ∀ x, AutomataBuilder.LoadProductsContentsSpecs.LoadsTo self
        (AutomataBuilder.LoadProductsContentsSpecs.queryPath product) x →
      ∃ y, y ∈ mps.elems ∧ x._terms.val.map termKey = y._terms.val.map termKey := by
  intro x hx
  obtain ⟨y, hy, heq⟩ := memEq_iff x mps.elems |>.1
    ((AutomataBuilder.LoadProductsContentsSpecs.loadMatchingProducts_spec self product mps h).2 x hx)
  exact ⟨y, hy, eqMTP_iff x y |>.1 heq⟩

end AutomataBuilder.ProductEqSpecs
