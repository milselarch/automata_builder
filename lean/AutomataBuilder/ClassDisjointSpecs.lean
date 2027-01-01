/-
**The `ClassDisjoint` ledger's remaining steps, with the order correction.**

Session 129: the unconstrained form of `ClassDisjoint pre val3` (arbitrary `pre` built by
`insert_product`) is **false**: `MultiTapeProduct`'s `Eq` (`mpBEq`) compares the term **lists**,
while `create_group_path` groups terms in zigzag offset order.  A stored product whose term list is
not in ascending-offset order can be reordered by the trie's traversal (which visits offsets in
`BTreeSet` order), so the pass can push a product `mpBEq`-equal to a stored one.  The counterexample
is recorded in `summaries/claim2_classdisjoint_order_finding.md`.

The repair is a hypothesis on the stored products, `TermsAsc`: their term list is nondecreasing in
offset.  It holds for the products the extension pass inserts (`build_extended_products_for` builds
its `flat_terms` by walking a `BTreeSet<i64>` of offsets in ascending order), and it is what makes
the alignment between a pushed path's groups and `create_group_path`'s groups hold.

This module collects the list-level part of that argument:

§1 `TermsAsc` and `SameTerm`;
§2 `mpBEq` is list equality up to `SameTerm`;
§3 group sequences, flattening, uniform groups, offset strictness;
§4 `build_term_path` preserves exactly the input terms up to `SameTerm`;
§5 `ZigLe` on nonnegative positions is numeric position order;
§6 the grouping scan's content invariant (`create_group_path_loop_spec`) and
   `create_group_path_spec` (groups uniform, offsets strictly increasing and nonnegative, flattened
   terms exactly the input terms up to `SameTerm`);
§7 `sat` from same-term subset (`sat_of_sameTerm_subset`) and sorted-list uniqueness;
§8 **`alignment_of_pushed_path`**: a `TermsAsc` stored product's `group_path_from_product` aligns
   index-by-index with a pushed group sequence whose flattened terms match its `_terms`, with
   `sat gp[i] P[i] = ok true` at every index.

Sections still to come (next session): the `insert_product`-preserves-`ReachEq` invariant, the
pushed-path trace through `_build_product_same_writes`, and the traversal induction that combines
them with `advance_exclusions_reach_ok`.
-/
import AutomataBuilder.InsertProductReachSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ClassDisjointSpecs

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms

/-! ## §1 `TermsAsc` and `SameTerm` -/

/-- Two terms are the same as far as `termBEq`/`mpBEq` are concerned: same position and state
(`_optimized` and `_debug_info` are ignored by the Rust `PartialEq`). -/
def SameTerm (a b : MTT) : Prop := a.position = b.position ∧ a.state = b.state

theorem sameTerm_refl (a : MTT) : SameTerm a a := ⟨rfl, rfl⟩

theorem sameTerm_symm {a b : MTT} (h : SameTerm a b) : SameTerm b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem sameTerm_trans {a b c : MTT} (h1 : SameTerm a b) (h2 : SameTerm b c) : SameTerm a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem termBEq_eq_true_iff (a b : MTT) :
    AutomataBuilder.MTProductOrdSpecs.termBEq a b = true ↔ SameTerm a b := by
  unfold AutomataBuilder.MTProductOrdSpecs.termBEq SameTerm
  simp [Bool.and_eq_true, decide_eq_true_eq]

/-- The term list is nondecreasing in its positions (numeric order). -/
def TermsAscList (l : List MTT) : Prop :=
  List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) l

/-- The stored product's term list is nondecreasing in its positions. -/
def TermsAsc (p : MTP) : Prop := TermsAscList p._terms.val

theorem termsAscList_nil : TermsAscList [] := List.Pairwise.nil

theorem termsAscList_cons_iff {a : MTT} {l : List MTT} :
    TermsAscList (a :: l) ↔
      (∀ b ∈ l, a.position.val ≤ b.position.val) ∧ TermsAscList l :=
  List.pairwise_cons

theorem termsAscList_append_left {l1 l2 : List MTT} (h : TermsAscList (l1 ++ l2)) :
    TermsAscList l1 := (List.pairwise_append.mp h).1

theorem termsAscList_append_right {l1 l2 : List MTT} (h : TermsAscList (l1 ++ l2)) :
    TermsAscList l2 := (List.pairwise_append.mp h).2.1

theorem termsAscList_append_cross {l1 l2 : List MTT} (h : TermsAscList (l1 ++ l2)) :
    ∀ a ∈ l1, ∀ b ∈ l2, a.position.val ≤ b.position.val :=
  (List.pairwise_append.mp h).2.2

/-! ## §2 `mpBEq` is list equality up to `SameTerm` -/

theorem eqList_termBEq_sameTerm : ∀ (l1 l2 : List MTT),
    AutomataBuilder.KeyEqSpecs.eqList AutomataBuilder.MTProductOrdSpecs.termBEq l1 l2 = true ↔
      List.Forall₂ SameTerm l1 l2
  | [], [] => by simp [AutomataBuilder.KeyEqSpecs.eqList]
  | [], _ :: _ => by simp [AutomataBuilder.KeyEqSpecs.eqList]
  | _ :: _, [] => by simp [AutomataBuilder.KeyEqSpecs.eqList]
  | a :: t, b :: bs => by
      simp only [AutomataBuilder.KeyEqSpecs.eqList, Bool.and_eq_true,
        termBEq_eq_true_iff, List.forall₂_cons]
      exact and_congr_right (fun _ => eqList_termBEq_sameTerm t bs)

theorem mpBEq_eq_true_iff (p q : MTP) :
    AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true ↔
      List.Forall₂ SameTerm p._terms.val q._terms.val := by
  unfold AutomataBuilder.MTProductOrdSpecs.mpBEq
  exact eqList_termBEq_sameTerm _ _

/-! ## §3 Group sequences and their flattened term list -/

/-- The terms of a group sequence, concatenated in group order. -/
def FlattenTerms (gs : List OGT) : List MTT := gs.flatMap (fun g => g.terms.val)

theorem mem_flattenTerms {gs : List OGT} {t : MTT} :
    t ∈ FlattenTerms gs ↔ ∃ g ∈ gs, t ∈ g.terms.val := List.mem_flatMap

/-- A group is uniform: it has a `Some` offset, nonempty terms, and every term sits at that
offset. -/
def GroupUniform (g : OGT) : Prop :=
  ∃ o : Std.I64, g.offset = some o ∧ g.terms.val ≠ [] ∧
    ∀ t ∈ g.terms.val, t.position = o

/-- Consecutive groups have strictly increasing numeric offsets. -/
def OffsetStrict (gs : List OGT) : Prop :=
  List.Pairwise (fun g h : OGT => ∃ a b : Std.I64,
    g.offset = some a ∧ h.offset = some b ∧ a.val < b.val) gs

/-- All offsets are distinct (pairwise different, for `Some` offsets). -/
def OffsetNodup (gs : List OGT) : Prop :=
  List.Pairwise (fun g h : OGT => g.offset ≠ h.offset) gs

theorem flattenTerms_cons (g : OGT) (gs : List OGT) :
    FlattenTerms (g :: gs) = g.terms.val ++ FlattenTerms gs := by
  simp [FlattenTerms]

theorem forall₂_right_of_mem {α β : Type _} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} {x : α},
      List.Forall₂ R l1 l2 → x ∈ l1 → ∃ y ∈ l2, R x y
  | [], _, _, h, hx => by cases h; simp at hx
  | _ :: _, [], _, h, _ => by cases h
  | a :: as_, b :: bt, x, h, hx => by
      cases h with
      | cons hab hrest =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, List.mem_cons_self .., hab⟩
        · obtain ⟨y, hy, hxy⟩ := forall₂_right_of_mem hrest hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_left_of_mem {α β : Type _} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β} {y : β},
      List.Forall₂ R l1 l2 → y ∈ l2 → ∃ x ∈ l1, R x y
  | [], _, _, h, hy => by cases h; simp at hy
  | _ :: _, [], _, _, hy => by simp at hy
  | a :: as_, b :: bt, y, h, hy => by
      cases h with
      | cons hab hrest =>
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., hab⟩
        · obtain ⟨x, hx, hxy⟩ := forall₂_left_of_mem hrest hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- **`Forall₂ SameTerm` transfers the position order from the right list to the left.** -/
theorem pairwise_pos_of_forall₂ :
    ∀ {l1 l2 : List MTT}, List.Forall₂ SameTerm l1 l2 →
      List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) l2 →
      List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) l1
  | [], _, _, _ => List.Pairwise.nil
  | _ :: _, [], h, _ => by cases h
  | a :: as_, b :: bt, h, hp => by
      cases h with
      | cons hab hrest =>
        obtain ⟨hb, hbt⟩ := List.pairwise_cons.mp hp
        refine List.pairwise_cons.mpr ⟨?_, pairwise_pos_of_forall₂ hrest hbt⟩
        intro x hx
        obtain ⟨y, hy, hxy⟩ := forall₂_right_of_mem hrest hx
        have h1 : a.position.val = b.position.val := by rw [hab.1]
        have h2 : x.position.val = y.position.val := by rw [hxy.1]
        rw [h1, h2]
        exact hb y hy


/-- **A nondecreasing flattened term list gives nondecreasing group offsets.** -/
theorem flatten_pos_pairwise_of_groups :
    ∀ {gs : List OGT}
      (_huni : ∀ g ∈ gs, GroupUniform g)
      (_hpos : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val)
        (FlattenTerms gs)),
      List.Pairwise (fun g h : OGT => ∃ a b : Std.I64,
        g.offset = some a ∧ h.offset = some b ∧ a.val ≤ b.val) gs
  | [], _, _ => List.Pairwise.nil
  | g :: gs, huni, hpos => by
      rw [flattenTerms_cons] at hpos
      obtain ⟨hpg, hpgs, cross⟩ := List.pairwise_append.mp hpos
      have ih := flatten_pos_pairwise_of_groups
        (fun h hh => huni h (List.mem_cons_of_mem _ hh)) hpgs
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro h hh
      obtain ⟨og, hog, hgne, hgpos⟩ := huni g List.mem_cons_self
      obtain ⟨oh, hoh, hhne, hhpos⟩ := huni h (List.mem_cons_of_mem _ hh)
      have hgex : ∃ t : MTT, t ∈ g.terms.val := by
        cases hgv : g.terms.val with
        | nil => exact absurd hgv hgne
        | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
      have hhex : ∃ u : MTT, u ∈ h.terms.val := by
        cases hhv : h.terms.val with
        | nil => exact absurd hhv hhne
        | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
      obtain ⟨t, ht⟩ := hgex
      obtain ⟨u, hu⟩ := hhex
      have hu' : u ∈ FlattenTerms gs := by
        rw [mem_flattenTerms]; exact ⟨h, hh, hu⟩
      have hcross := cross t ht u hu'
      refine ⟨og, oh, hog, hoh, ?_⟩
      have htpos : t.position = og := hgpos t ht
      have hupos : u.position = oh := hhpos u hu
      show og.val ≤ oh.val
      rw [← htpos, ← hupos]
      exact hcross

/-- Combining a non-strict pairwise order with pairwise distinctness gives strictness. -/
theorem pairwise_strict_of_le_ne {α : Type _} {Rle Rne Rlt : α → α → Prop}
    (_himp : ∀ a b, Rle a b → Rne a b → Rlt a b) :
    ∀ {l : List α}, List.Pairwise Rle l → List.Pairwise Rne l → List.Pairwise Rlt l
  | [], _, _ => List.Pairwise.nil
  | a :: l, hle, hne => by
      obtain ⟨hleall, hlet⟩ := List.pairwise_cons.mp hle
      obtain ⟨hneall, hnet⟩ := List.pairwise_cons.mp hne
      refine List.pairwise_cons.mpr ⟨?_, pairwise_strict_of_le_ne _himp hlet hnet⟩
      intro b hb
      exact _himp a b (hleall b hb) (hneall b hb)

/-- **Strictly increasing offsets** from the flattened position order plus distinct offsets. -/
theorem offsetStrict_of_flat {gs : List OGT}
    (huni : ∀ g ∈ gs, GroupUniform g)
    (hpos : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val)
      (FlattenTerms gs))
    (hnodup : OffsetNodup gs) :
    OffsetStrict gs := by
  refine pairwise_strict_of_le_ne (Rle := fun g h : OGT => ∃ a b : Std.I64,
      g.offset = some a ∧ h.offset = some b ∧ a.val ≤ b.val)
    (Rne := fun g h : OGT => g.offset ≠ h.offset)
    (Rlt := fun g h : OGT => ∃ a b : Std.I64,
      g.offset = some a ∧ h.offset = some b ∧ a.val < b.val) ?_
    (flatten_pos_pairwise_of_groups huni hpos) hnodup
  intro g h hle hne
  obtain ⟨a, b, hga, hhb, hab⟩ := hle
  refine ⟨a, b, hga, hhb, ?_⟩
  refine lt_of_le_of_ne hab ?_
  intro hval
  have habeq : a = b := IScalar.eq_of_val_eq hval
  exact hne (by rw [hga, hhb, habeq])

/-- **All group offsets are nonnegative** once the first is `0` and the offsets strictly
increase. -/
theorem offsets_nonneg_of_first_zero {gs : List OGT}
    (huni : ∀ g ∈ gs, GroupUniform g)
    (hstrict : OffsetStrict gs)
    (hfirst : ∀ (g : OGT) (rest : List OGT), gs = g :: rest → g.offset = some 0#i64) :
    ∀ g ∈ gs, ∃ o : Std.I64, g.offset = some o ∧ (0 : Int) ≤ o.val := by
  induction gs with
  | nil => intro g hg; simp at hg
  | cons g0 gs ih =>
      obtain ⟨hstrictAll, hstrictTail⟩ := List.pairwise_cons.mp hstrict
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgtail
      · obtain ⟨o, ho, -, -⟩ := huni g List.mem_cons_self
        have hz := hfirst g gs rfl
        have hzo : some 0#i64 = some o := by rw [← hz]; exact ho
        have ho0 : o = 0#i64 := (Option.some.inj hzo).symm
        subst ho0
        exact ⟨0#i64, hz, by simp⟩
      · obtain ⟨o, ho, -, -⟩ := huni g (List.mem_cons_of_mem _ hgtail)
        obtain ⟨a, b, hg0a, hgb, hlt⟩ := hstrictAll g hgtail
        have hz := hfirst g0 gs rfl
        have hzo : some 0#i64 = some a := by rw [← hz]; exact hg0a
        have ha : a = 0#i64 := (Option.some.inj hzo).symm
        have hb : b = o := Option.some.inj (by rw [← hgb]; exact ho)
        have hbval : b.val = o.val := by rw [hb]
        have hlt0 : (0#i64).val < b.val := by rw [← ha]; exact hlt
        have hnonneg : (0 : Int) ≤ b.val := by simpa using le_of_lt hlt0
        refine ⟨o, ho, ?_⟩
        rwa [hbval] at hnonneg


/-! ## §4 `build_term_path`'s membership

`create_group_path` starts from `build_term_path terms`, which clones, deduplicates (`IndexSet`)
and zigzag-sorts the input terms.  The alignment argument needs that no term is lost or invented up
to `SameTerm`. -/

theorem pairState_eq (a b : Std.U16 × Std.U32) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32 a b
      = Result.ok (decide (a = b)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [show Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
        (a1, a2) (b1, b2)
      = Aeneas.Std.bind (core.cmp.PartialEqU16.eq a1 b1) (fun b =>
          if b then core.cmp.PartialEqU32.eq a2 b2 else Result.ok false) from rfl,
    AutomataBuilder.KeyEqSpecs.u16_eq, Aeneas.Std.bind_ok]
  by_cases h1 : a1 = b1
  · rw [ite_eq_left (by simp [h1]), AutomataBuilder.KeyEqSpecs.u32_eq]
    simp [h1, Prod.mk.injEq]
  · rw [ite_eq_right (by simp [h1])]
    simp [h1, Prod.mk.injEq]

theorem mtt_eq_termBEq (a b : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = Result.ok (AutomataBuilder.MTProductOrdSpecs.termBEq a b) := by
  rw [show automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = (if a.position = b.position then
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
            a.state b.state
        else Result.ok false) from rfl]
  by_cases hp : a.position = b.position
  · rw [if_pos hp, pairState_eq]
    simp [AutomataBuilder.MTProductOrdSpecs.termBEq, hp]
  · rw [if_neg hp]
    simp [AutomataBuilder.MTProductOrdSpecs.termBEq, hp]

theorem insertGo_total_mtt (he : core.cmp.Eq MTT)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTT) :
    ∀ (l : List MTT), ∃ (b : Bool) (l' : List MTT),
      indexmap.set.IndexSet._insertGo he t l = Result.ok (b, l') := by
  intro l
  induction l with
  | nil => exact ⟨true, [t], rfl⟩
  | cons t' rest ih =>
      obtain ⟨b, hb⟩ := hpe t t'
      cases b with
      | true =>
          simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, ite_true]
          exact ⟨false, t' :: rest, rfl⟩
      | false =>
          obtain ⟨br, lr, hpr⟩ := ih
          simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, hpr,
            Bool.false_eq_true, ite_false]
          exact ⟨br, t' :: lr, rfl⟩

/-- `_insertGo` on `MultiTapeTerm`: old elements stay literally, new elements are added, and all
membership is preserved up to `SameTerm`. -/
theorem insertGo_mem_spec_mtt (he : core.cmp.Eq MTT)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r)
    (heq : ∀ a b, he.partialEqInst.eq a b
      = Result.ok (AutomataBuilder.MTProductOrdSpecs.termBEq a b))
    (t : MTT) :
    ∀ (l : List MTT) (pb : Bool) (pl : List MTT),
      indexmap.set.IndexSet._insertGo he t l = Result.ok (pb, pl) →
      (∀ x, x ∈ l → x ∈ pl) ∧
      (∀ x, x ∈ pl → x = t ∨ x ∈ l) ∧
      (∃ z, z ∈ pl ∧ SameTerm t z) ∧
      (∀ x, x ∈ l → ∃ z, z ∈ pl ∧ SameTerm x z) := by
  intro l
  induction l with
  | nil =>
    intro pb pl h
    simp only [indexmap.set.IndexSet._insertGo, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; simp at hx
    · intro x hx
      simp only [List.mem_singleton] at hx
      exact Or.inl hx
    · exact ⟨t, List.mem_singleton_self t, sameTerm_refl t⟩
    · intro x hx; simp at hx
  | cons t' rest ih =>
    intro pb pl h
    obtain ⟨b, hb⟩ := hpe t t'
    cases b with
    | true =>
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, ite_true,
        Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have htb : AutomataBuilder.MTProductOrdSpecs.termBEq t t' = true := by
        rw [heq t t'] at hb
        exact Result.ok_injective hb
      refine ⟨fun x hx => hx, fun x hx => Or.inr hx,
        ⟨t', List.mem_cons_self .., termBEq_eq_true_iff _ _ |>.mp htb⟩, ?_⟩
      intro x hx; exact ⟨x, hx, sameTerm_refl x⟩
    | false =>
      obtain ⟨br, lr, hpr⟩ := insertGo_total_mtt he hpe t rest
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, hpr,
        Bool.false_eq_true, ite_false, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih br lr hpr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih1 x hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · rcases ih2 x hx with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_cons_of_mem _ h')
      · obtain ⟨z, hz, hsz⟩ := ih3
        exact ⟨z, List.mem_cons_of_mem _ hz, hsz⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, List.mem_cons_self .., sameTerm_refl x⟩
        · obtain ⟨z, hz, hsz⟩ := ih4 x hx
          exact ⟨z, List.mem_cons_of_mem _ hz, hsz⟩

/-- The `IndexSet::from_iter_aux` scan's membership: nothing is invented, nothing is lost
modulo `SameTerm`.  `φ` is the map closure (`id` for `build_term_path`). -/
theorem fromIterAux_mem_spec {Item F S : Type _}
    (he : core.cmp.Eq MTT)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r)
    (heq : ∀ a b, he.partialEqInst.eq a b
      = Result.ok (AutomataBuilder.MTProductOrdSpecs.termBEq a b))
    (fnInst : core.ops.function.FnMut F Item MTT) (φ : Item → MTT) (f : F)
    (hf : ∀ (x : Item), fnInst.call_mut f x = Result.ok (φ x, f)) :
    ∀ (l : List Item) (it : core.slice.iter.Iter Item),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (acc : indexmap.set.IndexSet MTT S) (s : indexmap.set.IndexSet MTT S),
        indexmap.set.IndexSet.from_iter_aux he
            (AutomataBuilder.TrieExternalsSpecs.MapInst MTT Item F fnInst)
            { iter := it, f := f } acc = Result.ok s →
        (∀ x, x ∈ acc.elems → ∃ z, z ∈ s.elems ∧ SameTerm x z) ∧
        (∀ z, z ∈ s.elems →
          (∃ x, x ∈ acc.elems ∧ SameTerm x z) ∨
          (∃ x, x ∈ l ∧ SameTerm (φ x) z)) ∧
        (∀ x, x ∈ l → ∃ z, z ∈ s.elems ∧ SameTerm (φ x) z) := by
  intro l
  induction l with
  | nil =>
    intro it hrem acc s hs
    have hge : ¬ it.i < it.slice.len := by
      intro hc
      have := AutomataBuilder.LoopSpecs.remaining_length_pos it hc
      rw [hrem] at this
      simp at this
    have hnext : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt; exact absurd hlt hge
      · rfl
    rw [indexmap.set.IndexSet.from_iter_aux.eq_1] at hs
    rw [show (AutomataBuilder.TrieExternalsSpecs.MapInst MTT Item F fnInst).next
          { iter := it, f := f }
        = Result.ok (none, { iter := it, f := f }) from
      AutomataBuilder.TrieExternalsSpecs.mapNext_nil fnInst it it f hnext] at hs
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hs
    have hseq : s = acc := (Result.ok_injective hs).symm
    subst hseq
    refine ⟨fun x hx => ⟨x, hx, sameTerm_refl x⟩, ?_, ?_⟩
    · intro z hz
      exact Or.inl ⟨z, hz, sameTerm_refl z⟩
    · intro x hx; simp at hx
  | cons x xs ih =>
    intro it hrem acc s hs
    have hlt : it.i < it.slice.len := by
      by_contra hge
      rw [AutomataBuilder.LoopSpecs.remaining_eq_nil_of_ge (it := it) hge] at hrem
      simp at hrem
    have hcons := AutomataBuilder.LoopSpecs.remaining_cons it hlt
    have hsplit := hcons.symm.trans hrem
    obtain ⟨hx, hrest⟩ := List.cons.inj hsplit
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt'
        rw [hx]
      · rename_i hge
        exact absurd hlt hge
    rw [indexmap.set.IndexSet.from_iter_aux.eq_1] at hs
    rw [show (AutomataBuilder.TrieExternalsSpecs.MapInst MTT Item F fnInst).next
          { iter := it, f := f }
        = Result.ok (some (φ x), { iter := { slice := it.slice, i := it.i + 1 }, f := f })
        from AutomataBuilder.TrieExternalsSpecs.mapNext_cons fnInst φ f hf it
          { slice := it.slice, i := it.i + 1 } x hnext] at hs
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hs
    obtain ⟨pr, hpr, hs⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hs
    obtain ⟨pb, pl⟩ := pr
    have hpr' : indexmap.set.IndexSet._insertGo he (φ x) acc.elems
        = Result.ok (pb, pl) := by
      simpa using hpr
    obtain ⟨ig1, ig2, ig3, ig4⟩ :=
      insertGo_mem_spec_mtt he hpe heq (φ x) acc.elems pb pl hpr'
    have hs' : indexmap.set.IndexSet.from_iter_aux he
        (AutomataBuilder.TrieExternalsSpecs.MapInst MTT Item F fnInst)
        { iter := { slice := it.slice, i := it.i + 1 }, f := f }
        { elems := pl } = Result.ok s := by
      simpa using hs
    obtain ⟨ih1, ih2, ih3⟩ := ih { slice := it.slice, i := it.i + 1 } hrest
      { elems := pl } s hs'
    have hplmem : ∀ z, z ∈ pl → ∃ z', z' ∈ s.elems ∧ SameTerm z z' :=
      fun z hz => ih1 z hz
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, hsz⟩ := ig4 y hy
      obtain ⟨z', hz', hsz'⟩ := hplmem z hz
      exact ⟨z', hz', sameTerm_trans hsz hsz'⟩
    · intro z hz
      rcases ih2 z hz with ⟨y, hy, hsy⟩ | ⟨y, hy, hsy⟩
      · rcases ig2 y hy with rfl | hyold
        · exact Or.inr ⟨x, List.mem_cons_self .., hsy⟩
        · exact Or.inl ⟨y, hyold, hsy⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hsy⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨z, hz, hsz⟩ := ig3
        obtain ⟨z', hz', hsz'⟩ := hplmem z hz
        exact ⟨z', hz', sameTerm_trans hsz hsz'⟩
      · obtain ⟨z, hz, hsz⟩ := ih3 y hy
        exact ⟨z, hz, hsz⟩


/-- `insertSorted` preserves membership both ways: the result holds the old elements plus `x`. -/
theorem insertSorted_mem_iff {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering) (f : F)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r) (x : T) :
    ∀ (l l' : List T), core.slice.Slice.insertSorted inst f x l = Result.ok l' →
      ∀ z, z ∈ l' ↔ z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil =>
    intro l' h z
    simp only [core.slice.Slice.insertSorted, Result.ok.injEq] at h
    subst h
    simp [List.mem_singleton]
  | cons y ys ih =>
    intro l' h z
    obtain ⟨r, hr⟩ := hcm f x y
    obtain ⟨o, c⟩ := r
    rw [core.slice.Slice.insertSorted, hr, Aeneas.Std.bind_ok] at h
    dsimp only at h
    cases o with
    | lt =>
      rw [if_neg (by decide : ¬ (Ordering.lt = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp [List.mem_cons]
    | eq =>
      rw [if_neg (by decide : ¬ (Ordering.eq = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp [List.mem_cons]
    | gt =>
      rw [if_pos rfl] at h
      obtain ⟨ys', hys'⟩ := AutomataBuilder.TrieExternalsSpecs.insertSorted_total inst hcm f x ys
      rw [hys', Aeneas.Std.bind_ok] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [List.mem_cons]
      rw [ih ys' hys' z]
      tauto

/-- `sortByList` preserves membership both ways. -/
theorem sortByList_mem_iff {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering) (f : F)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r) :
    ∀ (l l' : List T), core.slice.Slice.sortByList inst f l = Result.ok l' →
      ∀ z, z ∈ l' ↔ z ∈ l := by
  intro l
  induction l with
  | nil =>
    intro l' h z
    simp only [core.slice.Slice.sortByList, Result.ok.injEq] at h
    subst h
    simp
  | cons x xs ih =>
    intro l' h z
    obtain ⟨ys, hys⟩ := AutomataBuilder.TrieExternalsSpecs.sortByList_total inst hcm f xs
    rw [core.slice.Slice.sortByList, hys, Aeneas.Std.bind_ok] at h
    rw [insertSorted_mem_iff inst f hcm x ys l' h z, ih ys hys z]
    simp [List.mem_cons]

theorem sort_by_mem_iff {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering) (f : F)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (s sl : Slice T) (h : alloc.slice.Slice.sort_by inst s f = Result.ok sl) :
    ∀ z, z ∈ sl.val ↔ z ∈ s.val := by
  unfold alloc.slice.Slice.sort_by at h
  obtain ⟨l, hl, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  by_cases hbound : l.length ≤ Std.Usize.max
  · rw [dif_pos hbound] at h
    have hsl : sl = Slice.from l hbound := (Result.ok_injective h).symm
    subst hsl
    have hval : (Slice.from l hbound).val = l := by simp
    rw [hval]
    exact sortByList_mem_iff inst f hcm s.val l hl
  · rw [dif_neg hbound] at h
    have hsl : sl = s := (Result.ok_injective h).symm
    subst hsl
    exact fun z => Iff.rfl

/-- **`build_term_path`'s membership**: the result holds exactly the input terms, up to
`SameTerm` (the `IndexSet` deduplicates the clones). -/
theorem build_term_path_mem (terms : Slice MTT) (v : alloc.vec.Vec MTT)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path terms
      = Result.ok v) :
    (∀ z, z ∈ v.val → ∃ x, x ∈ terms.val ∧ SameTerm x z) ∧
    (∀ x, x ∈ terms.val → ∃ z, z ∈ v.val ∧ SameTerm x z) := by
  obtain ⟨s, hs, -, hle⟩ := AutomataBuilder.TrieExternalsSpecs.fromIterAux_map_spec
    (S := std.hash.random.RandomState)
    (he := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq)
    (hpe := fun a b => AutomataBuilder.ProductWritesSpecs.mtt_eq_total a b)
    (fnInst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
    (φ := fun x => x) (f := ()) (fun x => AutomataBuilder.InsertProductTotalSpecs.buildTermPathClosure_call_mut () x)
    terms.val (⟨terms, 0⟩ : core.slice.iter.Iter MTT)
    (by simp [AutomataBuilder.LoopSpecs.remaining]) { elems := ([] : List MTT) }
  have hbound : s.elems.length ≤ Std.Usize.max := by
    have := terms.property
    have h0 : (({ elems := ([] : List MTT) } : AutomataBuilder.TrieExternalsSpecs.IndexSet)).elems.length = 0 := rfl
    rw [h0] at hle
    omega
  have hrem : AutomataBuilder.LoopSpecs.remaining (⟨terms, 0⟩ : core.slice.iter.Iter MTT)
      = terms.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, Slice.val]
  have hs_mem := fromIterAux_mem_spec
    (S := std.hash.random.RandomState)
    (he := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq)
    (hpe := fun a b => AutomataBuilder.ProductWritesSpecs.mtt_eq_total a b)
    (heq := fun a b => mtt_eq_termBEq a b)
    (fnInst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
    (φ := fun x => x) (f := ())
    (fun x => AutomataBuilder.InsertProductTotalSpecs.buildTermPathClosure_call_mut () x)
    terms.val (⟨terms, 0⟩ : core.slice.iter.Iter MTT) hrem
    { elems := ([] : List MTT) } s hs
  obtain ⟨sl, hsl, hlen⟩ := AutomataBuilder.TrieExternalsSpecs.sort_by_total
    (inst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering)
    (fun c x y => AutomataBuilder.InsertProductTotalSpecs.buildTermPathComparator_total c (x, y))
    (alloc.vec.Vec.from s.elems hbound).slice ()
  have hset : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter MTT)
        automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
      (indexmap.set.IndexSet.Insts.CoreIterTraitsCollectFromIterator
        automata.terms_multitape.MultiTapeTerm.Insts.CoreHashHash
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        std.hash.random.RandomState.Insts.CoreDefaultDefault)
      ({ iter := (⟨terms, 0⟩ :
          core.slice.iter.Iter MTT), f := () } :
        core.iter.adapters.map.Map (core.slice.iter.Iter MTT)
          automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure)
      = Result.ok s := by
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      indexmap.set.IndexSet.Insts.CoreIterTraitsCollectFromIterator,
      Aeneas.Std.bind_ok]
    rw [AutomataBuilder.TrieExternalsSpecs.indexSetFromIter_eq]
    show Aeneas.Std.bind (Result.ok ({ iter := (⟨terms, 0⟩ : core.slice.iter.Iter MTT), f := () } :
            core.iter.adapters.map.Map (core.slice.iter.Iter MTT)
              automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure))
          (fun iter => indexmap.set.IndexSet.from_iter_aux
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter MTT)
              automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
            iter { elems := ([] : List MTT) })
        = Result.ok s
    simp only [Aeneas.Std.bind_ok]
    exact hs
  -- the value `v` is `{slice := sl}`
  have hv : v = { slice := sl } := by
    have hbtp : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path terms
        = Result.ok ({ slice := sl } : alloc.vec.Vec MTT) := by
      unfold automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
        Aeneas.Std.bind_ok]
      rw [hset]
      simp only [Aeneas.Std.bind_ok, AutomataBuilder.TrieExternalsSpecs.indexSetIntoIter_eq,
        Aeneas.Std.lift, alloc.vec.Vec.deref_mut]
      rw [show indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.collect
            (core.iter.traits.collect.FromIteratorVec MTT)
            ({ elems := s.elems } : AutomataBuilder.TrieExternalsSpecs.SetIter)
          = Result.ok (alloc.vec.Vec.from s.elems hbound) from
        AutomataBuilder.InsertProductTotalSpecs.setIterCollect_eq s.elems hbound]
      simp only [Aeneas.Std.bind_ok]
      show Aeneas.Std.bind
          (alloc.slice.Slice.sort_by
            automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering
            ((alloc.vec.Vec.from s.elems hbound).slice) ())
          (fun s1 => Result.ok ((fun s' : Slice MTT => ({ slice := s' } : alloc.vec.Vec MTT)) s1))
        = Result.ok ({ slice := sl } : alloc.vec.Vec MTT)
      rw [hsl]
      simp [Aeneas.Std.bind_ok]
    have h1 := Result.ok_injective (h.symm.trans hbtp)
    exact h1
  subst hv
  have hmem_sl := sort_by_mem_iff
    (inst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering)
    (f := ())
    (fun c x y => AutomataBuilder.InsertProductTotalSpecs.buildTermPathComparator_total c (x, y))
    ((alloc.vec.Vec.from s.elems hbound).slice) sl hsl
  have hval_sl : ({ slice := sl } : alloc.vec.Vec MTT).val = sl.val := rfl
  have hs_elems : ((alloc.vec.Vec.from s.elems hbound).slice).val = s.elems := by
    simp [alloc.vec.Vec.from, alloc.vec.Vec.from_val, Slice.from_val]
  refine ⟨?_, ?_⟩
  · intro z hz
    have hzsl : z ∈ sl.val := by simpa [hval_sl] using hz
    have hzs : z ∈ ((alloc.vec.Vec.from s.elems hbound).slice).val := (hmem_sl z).mp hzsl
    rw [hs_elems] at hzs
    have hzf : z ∈ s.elems := hzs
    rcases hs_mem.2.1 z hzf with ⟨x, hx, hsz⟩ | ⟨x, hx, hsz⟩
    · simp at hx
    · exact ⟨x, hx, hsz⟩
  · intro x hx
    obtain ⟨z, hz, hsz⟩ := hs_mem.2.2 x hx
    have hzsl : z ∈ sl.val := by
      apply (hmem_sl z).mpr
      rw [hs_elems]
      exact hz
    exact ⟨z, by simpa [hval_sl] using hzsl, hsz⟩


/-! ## §5 The zigzag order on nonnegative positions is numeric -/

theorem termKey_first_of_nonneg (a : MTT) (h : 0 ≤ a.position.val) :
    ((a.position.val.natAbs % 2 ^ 64 : Nat) : Int) = a.position.val := by
  have hb := IScalar.hBounds a.position
  have hn : ((a.position.val.natAbs : Nat) : Int) = a.position.val :=
    Int.natAbs_of_nonneg h
  have hltI : (a.position.val.natAbs : Int) < ((2 ^ 64 : Nat) : Int) := by
    rw [hn]
    have hb2 : a.position.val < (2 ^ 63 : Nat) := by
      have := hb.2
      norm_num [IScalarTy.I64] at this ⊢
      exact this
    rw [show ((2^64 : Nat) : Int) = ((2^63 : Nat) : Int) * 2 by norm_num]
    norm_num at hb2 ⊢
    omega
  have hlt : a.position.val.natAbs < 2 ^ 64 := by exact_mod_cast hltI
  rw [Nat.mod_eq_of_lt hlt]
  exact hn

theorem keyLe_head_le {a b : Int} {la lb : List Int}
    (h : AutomataBuilder.InsertProductTotalSpecs.KeyLe (a :: la) (b :: lb)) : a ≤ b := by
  by_contra hlt
  have hba : b < a := by omega
  exact h (List.Lex.rel hba)

/-- **`ZigLe` on nonnegative terms is numeric position order.** -/
theorem zigLe_pos_le {a b : MTT} (ha : 0 ≤ a.position.val) (hb : 0 ≤ b.position.val)
    (h : AutomataBuilder.InsertProductTotalSpecs.ZigLe a b) :
    a.position.val ≤ b.position.val := by
  have hk := (AutomataBuilder.InsertProductTotalSpecs.zigzagLe_iff a b).mp h
  unfold AutomataBuilder.InsertProductTotalSpecs.KeyLe at hk
  unfold AutomataBuilder.InsertProductTotalSpecs.termKey at hk
  have hka := termKey_first_of_nonneg a ha
  have hkb := termKey_first_of_nonneg b hb
  -- the head of each key is the first entry
  have hhead : ((a.position.val.natAbs % 2 ^ 64 : Nat) : Int) ≤
      ((b.position.val.natAbs % 2 ^ 64 : Nat) : Int) := by
    -- hk : ¬ List.Lex (·<·) (termKey b) (termKey a)
    have hlex := hk
    rw [List.cons_lex_cons_iff] at hlex
    by_contra hle
    have hba : ((b.position.val.natAbs % 2 ^ 64 : Nat) : Int) <
        ((a.position.val.natAbs % 2 ^ 64 : Nat) : Int) := by omega
    exact hlex (Or.inl hba)
  rw [hka, hkb] at hhead
  exact hhead

theorem pairwise_pos_of_zigLe :
    ∀ {l : List MTT}, List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe l →
      (∀ t ∈ l, 0 ≤ t.position.val) →
      List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) l
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hp, hneg => by
      obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨?_, pairwise_pos_of_zigLe hrest
        (fun t ht => hneg t (List.mem_cons_of_mem _ ht))⟩
      intro b hb
      exact zigLe_pos_le (hneg a List.mem_cons_self)
        (hneg b (List.mem_cons_of_mem _ hb)) (hall b hb)

theorem ogt_new_eq {terms : alloc.vec.Vec MTT} {off : Std.I64} {ogt : OGT}
    (h : automata.multi_tape_product_trie.OffsetGroupedTerms.new terms off = Result.ok ogt) :
    ogt = ⟨terms, some off⟩ := by
  unfold automata.multi_tape_product_trie.OffsetGroupedTerms.new at h
  dsimp only at h
  obtain ⟨w, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨p, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨u, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨i, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨p2, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨u2, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact (Result.ok_injective h).symm


/-! ## §6 The grouping scan's content invariants -/

abbrev IntoIter := alloc.vec.into_iter.IntoIter MTT

theorem flattenTerms_append (a b : List OGT) :
    FlattenTerms (a ++ b) = FlattenTerms a ++ FlattenTerms b := by
  simp [FlattenTerms, List.flatMap_append]

theorem flattenTerms_singleton (g : OGT) :
    FlattenTerms [g] = g.terms.val := by
  simp [FlattenTerms]

/-- cross order between `gts` and `rest` inside a flattened `init`. -/
theorem flatPair_cross {ogs : List OGT} {gts rest init : List MTT}
    (hflat : FlattenTerms ogs ++ (gts ++ rest) = init)
    (hpos : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) init) :
    ∀ t ∈ gts, ∀ u ∈ rest, t.position.val ≤ u.position.val := by
  rw [← hflat] at hpos
  obtain ⟨-, hpRight, -⟩ := List.pairwise_append.mp hpos
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp hpRight
  exact hcross

def LoopOK (init : List MTT) (iter : IntoIter) (ogs : alloc.vec.Vec OGT)
    (gts : alloc.vec.Vec MTT) (prev : Std.I64) : Prop :=
  ogs.val.length + (if gts.val = [] then 0 else 1) + iter.val.length ≤ Std.Usize.max ∧
  gts.val.length + iter.val.length ≤ Std.Usize.max ∧
  FlattenTerms ogs.val ++ (gts.val ++ iter.val) = init ∧
  List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe (gts.val ++ iter.val) ∧
  (∀ g ∈ ogs.val, GroupUniform g) ∧
  OffsetStrict ogs.val ∧
  (gts.val ≠ [] → (∀ t ∈ gts.val, t.position = prev) ∧
      (∀ g ∈ ogs.val, ∃ o : Std.I64, g.offset = some o ∧ o.val < prev.val) ∧
      (∀ u ∈ iter.val, prev.val ≤ u.position.val)) ∧
  (gts.val = [] → ogs.val = [])

def LoopFinal (init : List MTT) (ogs : List OGT) (gts : List MTT) (prev : Std.I64) : Prop :=
  FlattenTerms ogs ++ gts = init ∧
  (∀ g ∈ ogs, GroupUniform g) ∧
  OffsetStrict ogs ∧
  List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe gts ∧
  (gts ≠ [] → (∀ t ∈ gts, t.position = prev) ∧
      (∀ g ∈ ogs, ∃ o : Std.I64, g.offset = some o ∧ o.val < prev.val))

theorem create_group_path_loop_spec (init : List MTT)
    (hpos0 : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) init) :
    ∀ (n : Nat) (iter : IntoIter) (ogs : alloc.vec.Vec OGT)
      (gts : alloc.vec.Vec MTT) (prev : Std.I64),
      iter.val.length = n → LoopOK init iter ogs gts prev →
      ∀ (ogs' : alloc.vec.Vec OGT) (gts' : alloc.vec.Vec MTT) (prev' : Std.I64),
        automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
            iter ogs gts prev = Result.ok (ogs', gts', prev') →
        LoopFinal init ogs'.val gts'.val prev' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro iter ogs gts prev hlen hOK ogs' gts' prev' hres
    obtain ⟨hcap1, hcap2, hflat, hpw, hgu, hstrict, hneFields, hemptyImp⟩ := hOK
    cases hiter : iter.val with
    | nil =>
      have hloop := AutomataBuilder.InsertProductTotalSpecs.loop_nil iter ogs gts prev hiter
      rw [hloop] at hres
      simp only [Result.ok.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl⟩ := hres
      rw [hiter] at hflat hpw hneFields
      simp only [List.append_nil] at hflat hpw hneFields
      refine ⟨hflat, hgu, hstrict, hpw, ?_⟩
      intro hne
      exact ⟨(hneFields hne).1, (hneFields hne).2.1⟩
    | cons term rest =>
      obtain ⟨iter1, hnext, hiter1⟩ :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter term rest hiter
      have hrest : rest.length < n := by rw [hiter] at hlen; simp at hlen; omega
      have htail : List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe (term :: rest) := by
        have h := hpw
        rw [hiter] at h
        exact (List.pairwise_append.mp h).2.1
      have hcrossPos : ∀ t ∈ gts.val, ∀ u ∈ term :: rest,
          t.position.val ≤ u.position.val := by
        intro t ht u hu
        have hpos' : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val)
            (FlattenTerms ogs.val ++ (gts.val ++ (term :: rest))) := by
          rw [← hiter, hflat]; exact hpos0
        obtain ⟨-, hpR, -⟩ := List.pairwise_append.mp hpos'
        obtain ⟨-, -, hcr⟩ := List.pairwise_append.mp hpR
        exact hcr t ht u hu
      cases hg : gts.val with
      | nil =>
        have hroom : gts.val.length + 1 ≤ Std.Usize.max := by
          rw [hg]; simp; omega
        obtain ⟨gts1, hpush, hval1⟩ :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq gts term hroom
        have e1 : gts1.val = [term] := by rw [hval1, hg]; simp
        have hcap1' : ogs.val.length + (if gts1.val = [] then 0 else 1) +
            iter1.val.length ≤ Std.Usize.max := by
          rw [e1, hiter1]
          have h := hcap1
          rw [hiter, hg] at h
          simp at h ⊢
          omega
        have hcap2' : gts1.val.length + iter1.val.length ≤ Std.Usize.max := by
          rw [e1, hiter1]
          have h := hcap2
          rw [hiter, hg] at h
          simp at h ⊢
          omega
        have hflat' : FlattenTerms ogs.val ++ (gts1.val ++ iter1.val) = init := by
          rw [e1, hiter1]
          have hI := hflat
          rw [hg, hiter] at hI
          simpa using hI
        have hflat'' : FlattenTerms ogs.val ++ ([term] ++ rest) = init := by
          rw [← e1, ← hiter1]; exact hflat' 
        have hpw' : List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe
            (gts1.val ++ iter1.val) := by
          rw [e1, hiter1]; exact htail
        have hneFields' : gts1.val ≠ [] →
            (∀ t ∈ gts1.val, t.position = term.position) ∧
            (∀ g ∈ ogs.val, ∃ o : Std.I64, g.offset = some o ∧ o.val < term.position.val) ∧
            (∀ u ∈ iter1.val, term.position.val ≤ u.position.val) := by
          intro _
          refine ⟨?_, ?_, ?_⟩
          · intro t ht; rw [e1] at ht; rw [List.mem_singleton.mp ht]
          · have ho := hemptyImp hg
            rw [ho]; intro g hgmem; simp at hgmem
          · intro u hu
            rw [hiter1] at hu
            exact flatPair_cross (ogs := ogs.val) (gts := [term]) (rest := rest)
              (init := init) hflat'' hpos0 term List.mem_cons_self u hu
        have hemp' : gts1.val = [] → ogs.val = [] := by
          intro h; rw [e1] at h; simp at h
        have hOK1 : LoopOK init iter1 ogs gts1 term.position :=
          ⟨hcap1', hcap2', hflat', hpw', hgu, hstrict, hneFields', hemp'⟩
        have hloop := AutomataBuilder.InsertProductTotalSpecs.loop_gts_nil
          iter term rest iter1 hnext ogs gts prev hg gts1 hpush
        rw [hloop] at hres
        exact ih rest.length hrest iter1 ogs gts1 term.position (by rw [hiter1])
          hOK1 ogs' gts' prev' hres
      | cons g gs =>
        have hne : gts.val ≠ [] := by rw [hg]; simp
        obtain ⟨hposG, hltG, hcrossG⟩ := hneFields hne
        have hpwG : List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe gts.val := by
          have h := hpw
          rw [hiter] at h
          exact (List.pairwise_append.mp h).1
        cases hp : (term.position != prev) with
        | true =>
          have hpne : term.position ≠ prev := by simpa using hp
          have hle_prev_term : prev.val ≤ term.position.val := by
            have hgmem : g ∈ gts.val := by rw [hg]; exact List.mem_cons_self
            have := hcrossPos g hgmem term List.mem_cons_self
            rwa [hposG g hgmem] at this
          have hlt_prev_term : prev.val < term.position.val := by
            refine lt_of_le_of_ne hle_prev_term ?_
            intro hval
            exact hpne (IScalar.eq_of_val_eq hval.symm)
          have htake : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts
              = Result.ok (gts, alloc.vec.Vec.new MTT) :=
            AutomataBuilder.TrieExternalsSpecs.memTake_ok _ gts _ rfl
          have hsorted : AutomataBuilder.InsertProductTotalSpecs.SortedByLe gts.val :=
            AutomataBuilder.InsertProductTotalSpecs.sortedByLe_of_pairwise_zigLe
              gts.val prev (by simpa [hg] using hpwG) hposG
          obtain ⟨ogt, hnew⟩ :=
            AutomataBuilder.InsertProductTotalSpecs.OffsetGroupedTerms.new_total
              gts prev hsorted hposG
          have hogt : ogt = ⟨gts, some prev⟩ := ogt_new_eq hnew
          have hroom1 : ogs.val.length + 1 ≤ Std.Usize.max := by
            have h := hcap1
            rw [hiter, hg] at h
            simp at h
            omega
          obtain ⟨ogs1, hpushOgs, hvalOgs⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq ogs ogt hroom1
          have hroom2 : (alloc.vec.Vec.new MTT).val.length + 1 ≤ Std.Usize.max := by
            rw [AutomataBuilder.InsertProductTotalSpecs.vecNew_val]
            simp
            scalar_tac
          obtain ⟨gts1, hpush2, hval2⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq
              (alloc.vec.Vec.new MTT) term hroom2
          have e1 : gts1.val = [term] := by
            rw [hval2, AutomataBuilder.InsertProductTotalSpecs.vecNew_val]; simp
          have hcap1' : ogs1.val.length + (if gts1.val = [] then 0 else 1) +
              iter1.val.length ≤ Std.Usize.max := by
            rw [e1, hiter1, hvalOgs]
            have h := hcap1
            rw [hiter, hg] at h
            simp at h ⊢
            omega
          have hcap2' : gts1.val.length + iter1.val.length ≤ Std.Usize.max := by
            rw [e1, hiter1]
            have h := hcap2
            rw [hiter, hg] at h
            simp at h ⊢
            omega
          have hflat' : FlattenTerms ogs1.val ++ (gts1.val ++ iter1.val) = init := by
            rw [hvalOgs, flattenTerms_append, flattenTerms_singleton]
            have hogtterms : ogt.terms.val = gts.val := by rw [hogt]
            rw [hogtterms, e1, hiter1]
            have hI := hflat
            rw [hiter] at hI
            simpa using hI
          have hflat'' : FlattenTerms ogs1.val ++ ([term] ++ rest) = init := by
            rw [← e1, ← hiter1]; exact hflat' 
          have hpw' : List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe
              (gts1.val ++ iter1.val) := by
            rw [e1, hiter1]; exact htail
          have hgu' : ∀ x ∈ ogs1.val, GroupUniform x := by
            intro x hx
            rw [hvalOgs] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hgu x hx
            · rw [List.mem_singleton.mp hx]
              rw [hogt]
              exact ⟨prev, rfl, by rw [hg]; simp, hposG⟩
          have hstrict' : OffsetStrict ogs1.val := by
            rw [hvalOgs]
            refine List.pairwise_append.mpr ⟨hstrict, ?_, ?_⟩
            · exact List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil
            · intro a ha b hb
              rw [List.mem_singleton.mp hb]
              obtain ⟨oa, hoa, hlt⟩ := hltG a ha
              refine ⟨oa, prev, hoa, ?_, hlt⟩
              rw [hogt]
          have hneFields' : gts1.val ≠ [] →
              (∀ t ∈ gts1.val, t.position = term.position) ∧
              (∀ x ∈ ogs1.val, ∃ o : Std.I64, x.offset = some o ∧
                  o.val < term.position.val) ∧
              (∀ u ∈ iter1.val, term.position.val ≤ u.position.val) := by
            intro _
            refine ⟨?_, ?_, ?_⟩
            · intro t ht; rw [e1] at ht; rw [List.mem_singleton.mp ht]
            · intro x hx
              rw [hvalOgs] at hx
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨o, ho, hlt⟩ := hltG x hx
                exact ⟨o, ho, lt_trans hlt hlt_prev_term⟩
              · rw [List.mem_singleton.mp hx]
                refine ⟨prev, ?_, hlt_prev_term⟩
                rw [hogt]
            · intro u hu
              rw [hiter1] at hu
              have hcr := flatPair_cross (ogs := ogs1.val) (gts := [term])
                (rest := rest) (init := init) hflat'' hpos0
              exact hcr term List.mem_cons_self u hu
          have hemp' : gts1.val = [] → ogs1.val = [] := by
            intro h
            rw [e1] at h
            simp at h
          have hOK1 : LoopOK init iter1 ogs1 gts1 term.position :=
            ⟨hcap1', hcap2', hflat', hpw', hgu', hstrict', hneFields', hemp'⟩
          have hloop := AutomataBuilder.InsertProductTotalSpecs.loop_flush
            iter term iter1 hnext ogs gts prev hne hp
            (alloc.vec.Vec.new MTT) htake ogt hnew ogs1 hpushOgs gts1 hpush2
          rw [hloop] at hres
          exact ih rest.length hrest iter1 ogs1 gts1 term.position (by rw [hiter1])
            hOK1 ogs' gts' prev' hres
        | false =>
          have hpreveq : term.position = prev :=
            AutomataBuilder.InsertProductTotalSpecs.i64_ne_false
              term.position prev hp
          have hroom : gts.val.length + 1 ≤ Std.Usize.max := by
            have h := hcap2
            rw [hiter] at h
            simp at h
            omega
          obtain ⟨gts1, hpush, hval1⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq gts term hroom
          have hcap1' : ogs.val.length + (if gts1.val = [] then 0 else 1) +
              iter1.val.length ≤ Std.Usize.max := by
            have hne1 : gts1.val ≠ [] := by
              intro h
              have hl := congrArg List.length h
              rw [hval1] at hl
              simp at hl
            rw [if_neg hne1, hiter1]
            have h := hcap1
            rw [hiter] at h
            simp at h
            omega
          have hcap2' : gts1.val.length + iter1.val.length ≤ Std.Usize.max := by
            rw [hval1, hiter1]
            simp only [List.length_append, List.length_singleton]
            have h := hcap2
            rw [hiter] at h
            simp at h
            omega
          have hflat' : FlattenTerms ogs.val ++ (gts1.val ++ iter1.val) = init := by
            rw [hval1, hiter1]
            have hassoc : (gts.val ++ [term]) ++ rest = gts.val ++ (term :: rest) := by
              rw [List.append_assoc]; simp
            rw [hassoc]
            have := hflat
            rw [hiter] at this
            exact this
          have hpw' : List.Pairwise AutomataBuilder.InsertProductTotalSpecs.ZigLe
              (gts1.val ++ iter1.val) := by
            rw [hval1, hiter1]
            have hassoc : (gts.val ++ [term]) ++ rest = gts.val ++ (term :: rest) := by
              rw [List.append_assoc]; simp
            rw [hassoc]
            have := hpw
            rw [hiter] at this
            exact this
          have hneFields' : gts1.val ≠ [] →
              (∀ t ∈ gts1.val, t.position = term.position) ∧
              (∀ x ∈ ogs.val, ∃ o : Std.I64, x.offset = some o ∧
                  o.val < term.position.val) ∧
              (∀ u ∈ iter1.val, term.position.val ≤ u.position.val) := by
            intro _
            refine ⟨?_, ?_, ?_⟩
            · intro t ht
              rw [hval1] at ht
              rcases List.mem_append.mp ht with ht | ht
              · rw [hposG t ht]; exact hpreveq.symm
              · rw [List.mem_singleton.mp ht]
            · intro x hx
              obtain ⟨o, ho, hlt⟩ := hltG x hx
              exact ⟨o, ho, by rw [hpreveq]; exact hlt⟩
            · intro u hu
              rw [hiter1] at hu
              have h := hcrossG u (by rw [hiter]; exact List.mem_cons_of_mem _ hu)
              rw [hpreveq]; exact h
          have hemp' : gts1.val = [] → ogs.val = [] := by
            intro h
            have hl := congrArg List.length h
            rw [hval1] at hl
            simp at hl
          have hOK1 : LoopOK init iter1 ogs gts1 term.position :=
            ⟨hcap1', hcap2', hflat', hpw', hgu, hstrict, hneFields', hemp'⟩
          have hloop := AutomataBuilder.InsertProductTotalSpecs.loop_noflush
            iter term iter1 hnext ogs gts prev hne hp gts1 hpush
          rw [hloop] at hres
          exact ih rest.length hrest iter1 ogs gts1 term.position (by rw [hiter1])
            hOK1 ogs' gts' prev' hres


theorem offsetNodup_of_strict {gs : List OGT} (h : OffsetStrict gs) : OffsetNodup gs := by
  refine List.Pairwise.imp ?_ h
  intro a b hab
  obtain ⟨oa, ob, ha, hb, hlt⟩ := hab
  intro heq
  rw [ha, hb] at heq
  have : oa = ob := Option.some.inj heq
  subst this
  exact lt_irrefl _ hlt

/-- **`create_group_path`'s content spec** (for nonnegative positions): every output group is
uniform, the offsets strictly increase, the flattened terms are exactly the input terms (up to
`SameTerm`), and every offset is nonnegative. -/
theorem create_group_path_spec (terms : Slice MTT)
    (hnonneg : ∀ t ∈ terms.val, 0 ≤ t.position.val)
    (gp : alloc.vec.Vec OGT)
    (hgp : automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path terms
      = Result.ok gp) :
    (∀ g ∈ gp.val, GroupUniform g) ∧
    OffsetStrict gp.val ∧
    (∀ g ∈ gp.val, ∃ o : Std.I64, g.offset = some o ∧ 0 ≤ o.val) ∧
    (∀ z, z ∈ FlattenTerms gp.val → ∃ x, x ∈ terms.val ∧ SameTerm x z) ∧
    (∀ x, x ∈ terms.val → ∃ g, g ∈ gp.val ∧ ∃ z, z ∈ g.terms.val ∧ SameTerm x z) := by
  obtain ⟨v, hv, -, hpwZig⟩ :=
    AutomataBuilder.InsertProductTotalSpecs.build_term_path_sorted terms
  have hv_mem := build_term_path_mem terms v hv
  have hv_nonneg : ∀ t ∈ v.val, 0 ≤ t.position.val := by
    intro t ht
    obtain ⟨x, hx, hs⟩ := hv_mem.1 t ht
    have hxnn := hnonneg x hx
    rw [hs.1] at hxnn
    exact hxnn
  have hv_pos : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val) v.val :=
    pairwise_pos_of_zigLe hpwZig hv_nonneg
  -- unfold the entry point up to the loop call
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path at hgp
  rw [hv] at hgp
  simp only [Aeneas.Std.bind_ok] at hgp
  let ii : alloc.vec.into_iter.IntoIter MTT := v
  have hii : alloc.vec.IntoIteratorVec.into_iter v = Result.ok ii := rfl
  rw [hii] at hgp
  simp only [Aeneas.Std.bind_ok] at hgp
  -- destruct the loop call
  obtain ⟨p, hloop, hgp⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hgp
  obtain ⟨ogs', gts', prev'⟩ := p
  simp only [Aeneas.Std.uncurry] at hgp
  simp only [alloc.vec.Vec.is_empty, Aeneas.Std.bind_ok] at hgp
  have hloop' : automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
      ii (alloc.vec.Vec.new OGT) (alloc.vec.Vec.new MTT) 0#i64
      = Result.ok (ogs', gts', prev') := hloop
  have hvprop : v.val.length ≤ Std.Usize.max := by
    have := v.slice.property; simpa using this
  have hii_val : ii.val = v.val := rfl
  have hOK0 : LoopOK v.val ii (alloc.vec.Vec.new OGT)
      (alloc.vec.Vec.new MTT) 0#i64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [AutomataBuilder.InsertProductTotalSpecs.vecNew_val]
      simp only [List.length_nil, List.nil_append, ite_true, Nat.zero_add]
      exact hvprop
    · simp only [AutomataBuilder.InsertProductTotalSpecs.vecNew_val]
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      exact hvprop
    · simp [FlattenTerms, hii_val]
    · simpa [hii_val] using hpwZig
    · intro g hg; simp [AutomataBuilder.InsertProductTotalSpecs.vecNew_val] at hg
    · exact List.Pairwise.nil
    · intro hne; simp [AutomataBuilder.InsertProductTotalSpecs.vecNew_val] at hne
    · intro _; rfl
  have hfinal := create_group_path_loop_spec v.val hv_pos v.val.length
    ii (alloc.vec.Vec.new OGT) (alloc.vec.Vec.new MTT) 0#i64
    (by rw [hii_val]) hOK0 ogs' gts' prev' hloop'
  obtain ⟨hFflat, hFgu, hFstrict, hFpw, hFne⟩ := hfinal
  -- finish the `if gts'.val.isEmpty` branch of `create_group_path`
  cases hgts : gts'.val with
  | nil =>
      rw [hgts] at hFflat
      simp only [List.append_nil] at hFflat
      -- gp = ogs'
      simp only [hgts, List.isEmpty_nil, ite_true, Result.ok.injEq] at hgp
      subst hgp
      have hflatg : FlattenTerms ogs'.val = v.val := by
        simpa using hFflat
      refine ⟨hFgu, hFstrict, ?_, ?_, ?_⟩
      · intro g hg
        obtain ⟨o, ho, hne, hpos⟩ := hFgu g hg
        obtain ⟨t, ht⟩ : ∃ t, t ∈ g.terms.val := by
          cases h : g.terms.val with
          | nil => exact absurd h hne
          | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
        have htv : t ∈ v.val := by
          rw [← hflatg]; exact (mem_flattenTerms).mpr ⟨g, hg, ht⟩
        have hnn := hv_nonneg t htv
        rw [hpos t ht] at hnn
        exact ⟨o, ho, hnn⟩
      · intro z hz
        rw [hflatg] at hz
        exact hv_mem.1 z hz
      · intro x hx
        obtain ⟨z, hz, hsz⟩ := hv_mem.2 x hx
        have hzflat : z ∈ FlattenTerms ogs'.val := by rw [hflatg]; exact hz
        obtain ⟨g, hg, hzg⟩ := List.mem_flatMap.mp hzflat
        exact ⟨g, hg, z, hzg, hsz⟩
  | cons gg ggs =>
      have hne : gts'.val ≠ [] := by rw [hgts]; simp
      obtain ⟨hposG, hltG⟩ := hFne hne
      simp only [hgts, List.isEmpty_cons, Bool.false_eq_true, ite_false] at hgp
      obtain ⟨ogt, hnew, hpush⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hgp
      have hogt : ogt = ⟨gts', some prev'⟩ := ogt_new_eq hnew
      have hgpval : gp.val = ogs'.val ++ [ogt] :=
        AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
      have hogtterms : ogt.terms.val = gts'.val := by rw [hogt]
      have hflatg : FlattenTerms gp.val = v.val := by
        rw [hgpval, flattenTerms_append, flattenTerms_singleton, hogtterms]
        exact hFflat
      have hgu_gp : ∀ g ∈ gp.val, GroupUniform g := by
        intro g hg
        rw [hgpval] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hFgu g hg
        · rw [List.mem_singleton.mp hg]
          rw [hogt]
          exact ⟨prev', rfl, by rw [hgts]; simp, hposG⟩
      have hstrict_gp : OffsetStrict gp.val := by
        rw [hgpval]
        refine List.pairwise_append.mpr ⟨hFstrict, ?_, ?_⟩
        · exact List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil
        · intro a ha b hb
          rw [List.mem_singleton.mp hb]
          obtain ⟨oa, hoa, hlt⟩ := hltG a ha
          refine ⟨oa, prev', hoa, ?_, hlt⟩
          rw [hogt]
      refine ⟨hgu_gp, hstrict_gp, ?_, ?_, ?_⟩
      · intro g hg
        obtain ⟨o, ho, hne, hpos⟩ := hgu_gp g hg
        obtain ⟨t, ht⟩ : ∃ t, t ∈ g.terms.val := by
          cases h : g.terms.val with
          | nil => exact absurd h hne
          | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
        have htv : t ∈ v.val := by
          rw [← hflatg]; exact (mem_flattenTerms).mpr ⟨g, hg, ht⟩
        have hnn := hv_nonneg t htv
        rw [hpos t ht] at hnn
        exact ⟨o, ho, hnn⟩
      · intro z hz
        rw [hflatg] at hz
        exact hv_mem.1 z hz
      · intro x hx
        obtain ⟨z, hz, hsz⟩ := hv_mem.2 x hx
        have hzflat : z ∈ FlattenTerms gp.val := by rw [hflatg]; exact hz
        obtain ⟨g, hg, hzg⟩ := List.mem_flatMap.mp hzflat
        exact ⟨g, hg, z, hzg, hsz⟩


/-! ## §7 `sat` from term-set inclusion, and sorted-list uniqueness -/

theorem satStep_congr {l : List MTT} {a b : MTT} (h : SameTerm a b) :
    AutomataBuilder.RepresentabilitySpecs.satStep l a =
      AutomataBuilder.RepresentabilitySpecs.satStep l b := by
  have hpred : ∀ t : MTT,
      AutomataBuilder.RepresentabilitySpecs.predFun (a, a.state.1) t =
      AutomataBuilder.RepresentabilitySpecs.predFun (b, b.state.1) t := by
    intro t
    unfold AutomataBuilder.RepresentabilitySpecs.predFun
    rw [h.1, h.2]
  unfold AutomataBuilder.RepresentabilitySpecs.satStep
  simp only [hpred]
  rw [h.2]

/-- **A key-nodup group accepts a query every term of which it has (up to `SameTerm`).** -/
theorem sat_of_sameTerm_subset {a b : OGT}
    (hoff : a.offset = b.offset) (hkey : AutomataBuilder.InsertProductReachSpecs.KeyNodup a)
    (hsub : ∀ t ∈ b.terms.val, ∃ t' ∈ a.terms.val, SameTerm t t') :
    AutomataBuilder.LoadProductsContentsSpecs.sat a b = Result.ok true := by
  have hne := AutomataBuilder.InsertProductReachSpecs.satNe_self a.offset
  have hall : a.terms.val.all
      (AutomataBuilder.RepresentabilitySpecs.satStep a.terms.val) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact AutomataBuilder.InsertProductReachSpecs.satStep_eq_true
      (fun e he hpos htn => hkey e he t ht hpos htn)
  rw [show AutomataBuilder.LoadProductsContentsSpecs.sat a b = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) a.offset b.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref a.terms
        let s1 := alloc.vec.Vec.deref b.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    hoff, AutomataBuilder.InsertProductReachSpecs.satNe_self b.offset,
    Aeneas.Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq]
  have hd1 : (alloc.vec.Vec.deref a.terms).val = a.terms.val := by
    simp [alloc.vec.Vec.deref]
  have hd2 : (alloc.vec.Vec.deref b.terms).val = b.terms.val := by
    simp [alloc.vec.Vec.deref]
  rw [hd1, hd2]
  simp only [Result.ok.injEq, List.all_eq_true]
  intro t ht
  obtain ⟨t', ht', hst⟩ := hsub t ht
  rw [satStep_congr hst]
  exact (List.all_eq_true.mp hall) t' ht'

/-- Strictly increasing lists of integers with the same membership are equal. -/
theorem strict_sorted_eq_of_mem_iff :
    ∀ (l1 l2 : List Int), List.Pairwise (· < ·) l1 → List.Pairwise (· < ·) l2 →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem => by
      have hb : b ∈ ([] : List Int) := (hmem b).mpr List.mem_cons_self
      simp at hb
  | a :: as_, [], _, _, hmem => by
      have ha : a ∈ ([] : List Int) := (hmem a).mp List.mem_cons_self
      simp at ha
  | a :: as_, b :: bs, h1, h2, hmem => by
      obtain ⟨h1a, h1t⟩ := List.pairwise_cons.mp h1
      obtain ⟨h2b, h2t⟩ := List.pairwise_cons.mp h2
      have ha_in2 : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in1 : b ∈ a :: as_ := (hmem b).mpr List.mem_cons_self
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_in2 with heq | ha2
        · rw [← heq]
        · exact le_of_lt (h2b a ha2)
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_in1 with heq | hb2
        · rw [← heq]
        · exact le_of_lt (h1a b hb2)
      have heq : a = b := le_antisymm hab hba
      subst heq
      have ha_not_as : a ∉ as_ := fun hx => lt_irrefl a (h1a a hx)
      have ha_not_bs : a ∉ bs := fun hx => lt_irrefl a (h2b a hx)
      have hmem' : ∀ x, x ∈ as_ ↔ x ∈ bs := by
        intro x
        constructor
        · intro hx
          have hmemx := (hmem x).mp (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hmemx with hxa | hxb
          · exact absurd (hxa ▸ hx) ha_not_as
          · exact hxb
        · intro hx
          have hmemx := (hmem x).mpr (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hmemx with hxa | hxa
          · exact absurd (hxa ▸ hx) ha_not_bs
          · exact hxa
      rw [strict_sorted_eq_of_mem_iff as_ bs h1t h2t hmem']


/-- Numeric offsets of a group list (all offsets are `Some` in the applications). -/
def offsetVals (gs : List OGT) : List Int :=
  gs.map (fun g => match g.offset with | some o => o.val | none => 0)

theorem mem_offsetVals_iff {gs : List OGT}
    (huni : ∀ g ∈ gs, ∃ o : Std.I64, g.offset = some o) (v : Int) :
    v ∈ offsetVals gs ↔ ∃ g ∈ gs, ∃ o : Std.I64, g.offset = some o ∧ o.val = v := by
  unfold offsetVals
  rw [List.mem_map]
  constructor
  · rintro ⟨g, hg, hv⟩
    obtain ⟨o, ho⟩ := huni g hg
    refine ⟨g, hg, o, ho, ?_⟩
    rw [ho] at hv
    simpa using hv
  · rintro ⟨g, hg, o, ho, rfl⟩
    exact ⟨g, hg, by rw [ho]⟩

theorem pairwise_lt_offsetVals_of_strict {gs : List OGT} :
    OffsetStrict gs → List.Pairwise (· < ·) (offsetVals gs) := by
  intro h
  refine List.Pairwise.map (fun g : OGT =>
    match g.offset with | some o => o.val | none => 0) ?_ h
  intro g hg hR
  obtain ⟨a, b, ha, hb, hlt⟩ := hR
  simp only [ha, hb]
  exact hlt

/-- The pure list-level alignment of a group sequence with a `TermsAsc` term list. -/
theorem alignment_of_pushed_path
    {P : List OGT} {mp : MTP} {gp : alloc.vec.Vec OGT}
    (hgp : automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product mp
      = Result.ok gp)
    (hPne : P ≠ [])
    (hhead : ∀ (g : OGT) (rest : List OGT), P = g :: rest → g.offset = some 0#i64)
    (hPuni : ∀ g ∈ P, GroupUniform g)
    (hnodup : OffsetNodup P)
    (hPkey : ∀ g ∈ P, AutomataBuilder.InsertProductReachSpecs.KeyNodup g)
    (hflat : List.Forall₂ SameTerm (FlattenTerms P) mp._terms.val)
    (hasc : TermsAsc mp) :
    P.length = gp.val.length ∧
    (∀ (i : Nat) (hi : i < P.length) (hj : i < gp.val.length),
      P[i].offset = gp.val[i].offset ∧
      (∀ t ∈ P[i].terms.val, ∃ t' ∈ gp.val[i].terms.val, SameTerm t t') ∧
      AutomataBuilder.LoadProductsContentsSpecs.sat gp.val[i] P[i] = Result.ok true) := by
  have hfpos : List.Pairwise (fun a b : MTT => a.position.val ≤ b.position.val)
      (FlattenTerms P) := pairwise_pos_of_forall₂ hflat hasc
  have hstrict : OffsetStrict P := offsetStrict_of_flat hPuni hfpos hnodup
  have hnonnegP : ∀ g ∈ P, ∃ o : Std.I64, g.offset = some o ∧ (0 : Int) ≤ o.val :=
    offsets_nonneg_of_first_zero hPuni hstrict hhead
  have hflat_nonneg : ∀ t ∈ FlattenTerms P, 0 ≤ t.position.val := by
    intro t ht
    obtain ⟨g, hg, htg⟩ := mem_flattenTerms.mp ht
    obtain ⟨o, ho, hne, hpos⟩ := hPuni g hg
    obtain ⟨o', ho', hnn⟩ := hnonnegP g hg
    have ho'o : o' = o := by
      have : some o' = some o := by rw [← ho', ho]
      exact Option.some.inj this
    subst ho'o
    rw [hpos t htg]
    exact hnn
  have hmp_nonneg : ∀ t ∈ mp._terms.val, 0 ≤ t.position.val := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := forall₂_left_of_mem hflat ht
    have hxnn := hflat_nonneg x hx
    rw [hxt.1] at hxnn
    exact hxnn
  have hgp' : automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path
      (alloc.vec.Vec.deref mp._terms) = Result.ok gp := by
    simpa [automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product]
      using hgp
  have hderef : (alloc.vec.Vec.deref mp._terms).val = mp._terms.val := by
    simp [alloc.vec.Vec.deref]
  have hspec := create_group_path_spec (alloc.vec.Vec.deref mp._terms)
    (by intro t ht; rw [hderef] at ht; exact hmp_nonneg t ht) gp hgp'
  obtain ⟨hGuni, hGstrict, hGnonneg, hGrev, hGfwd⟩ := hspec
  have hGrev' : ∀ z, z ∈ FlattenTerms gp.val → ∃ x, x ∈ mp._terms.val ∧ SameTerm x z := by
    intro z hz
    obtain ⟨x, hx, hs⟩ := hGrev z hz
    exact ⟨x, by rwa [← hderef], hs⟩
  have hGfwd' : ∀ x, x ∈ mp._terms.val →
      ∃ g, g ∈ gp.val ∧ ∃ z, z ∈ g.terms.val ∧ SameTerm x z := by
    intro x hx
    apply hGfwd x
    rwa [hderef]
  -- offset set equality
  have hPoffSome : ∀ g ∈ P, ∃ o : Std.I64, g.offset = some o := by
    intro g hg
    obtain ⟨o, ho, -, -⟩ := hPuni g hg
    exact ⟨o, ho⟩
  have hGoffSome : ∀ g ∈ gp.val, ∃ o : Std.I64, g.offset = some o := by
    intro g hg
    obtain ⟨o, ho, -, -⟩ := hGuni g hg
    exact ⟨o, ho⟩
  have hOffMem : ∀ v : Int, v ∈ offsetVals P ↔ v ∈ offsetVals gp.val := by
    intro v
    rw [mem_offsetVals_iff hPoffSome v, mem_offsetVals_iff hGoffSome v]
    constructor
    · rintro ⟨g, hg, o, ho, hv⟩
      obtain ⟨og', hog', hne, hposg⟩ := hPuni g hg
      have hoo : o = og' := Option.some.inj (by rw [← ho, hog'])
      have hog : o = og' := hoo
      obtain ⟨t, ht⟩ : ∃ t, t ∈ g.terms.val := by
        cases h : g.terms.val with
        | nil => exact absurd h hne
        | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
      have htF : t ∈ FlattenTerms P := (mem_flattenTerms).mpr ⟨g, hg, ht⟩
      obtain ⟨x, hx, hxt⟩ := forall₂_right_of_mem hflat htF
      obtain ⟨g2, hg2, z, hzg2, hxz⟩ := hGfwd' x hx
      obtain ⟨og2, hog2, -, hposg2⟩ := hGuni g2 hg2
      have hg2off : g2.offset = some o := by
        have hzpos : z.position = og2 := hposg2 z hzg2
        have htpos : t.position = o := by rw [hposg t ht, ← hog]
        have : og2 = o := by
          rw [← hzpos, ← hxz.1, ← hxt.1, htpos]
        rw [hog2, this]
      have hog2eq : og2 = o := Option.some.inj (by rw [← hog2]; exact hg2off)
      exact ⟨g2, hg2, og2, hog2, by rw [hog2eq]; exact hv⟩
    · rintro ⟨g, hg, o, ho, hv⟩
      obtain ⟨og, hog, hne, hposg⟩ := hGuni g hg
      have hoo : o = og := Option.some.inj (by rw [← ho, hog])
      obtain ⟨z, hz⟩ : ∃ z, z ∈ g.terms.val := by
        cases h : g.terms.val with
        | nil => exact absurd h hne
        | cons a as_ => exact ⟨a, List.mem_cons_self ..⟩
      have hzF : z ∈ FlattenTerms gp.val := (mem_flattenTerms).mpr ⟨g, hg, hz⟩
      obtain ⟨x, hx, hxz⟩ := hGrev' z hzF
      obtain ⟨t, htF, htx⟩ := forall₂_left_of_mem hflat hx
      obtain ⟨g2, hg2, htg2⟩ := mem_flattenTerms.mp htF
      obtain ⟨og2, hog2, -, hposg2⟩ := hPuni g2 hg2
      have hg2off : g2.offset = some o := by
        have htpos : t.position = og2 := hposg2 t htg2
        have hzpos : z.position = og := hposg z hz
        have : og2 = o := by
          calc og2 = t.position := htpos.symm
            _ = x.position := htx.1
            _ = z.position := hxz.1
            _ = og := hzpos
            _ = o := hoo.symm
        rw [hog2, this]
      have hog2eq : og2 = o := Option.some.inj (by rw [← hog2]; exact hg2off)
      exact ⟨g2, hg2, og2, hog2, by rw [hog2eq]; exact hv⟩
  have hPVals := pairwise_lt_offsetVals_of_strict hstrict
  have hGVals := pairwise_lt_offsetVals_of_strict hGstrict
  have hValsEq : offsetVals P = offsetVals gp.val :=
    strict_sorted_eq_of_mem_iff _ _ hPVals hGVals hOffMem
  have hlen : P.length = gp.val.length := by
    have := congrArg List.length hValsEq
    simpa [offsetVals] using this
  have hGetOff : ∀ (i : Nat) (hi : i < P.length) (hj : i < gp.val.length),
      P[i].offset = gp.val[i].offset := by
    intro i hi hj
    obtain ⟨a, ha, -⟩ := hPuni P[i] (List.getElem_mem hi)
    obtain ⟨b, hb, -⟩ := hGuni gp.val[i] (List.getElem_mem hj)
    have hMaps : P.map (fun g : OGT => match g.offset with | some o => o.val | none => 0)
        = gp.val.map (fun g : OGT => match g.offset with | some o => o.val | none => 0) := by
      simpa [offsetVals] using hValsEq
    have hmapget? := congrArg (fun l : List Int => l[i]?) hMaps
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      at hmapget?
    simp only [Option.map_some, Option.some.injEq] at hmapget?
    rw [ha, hb] at hmapget?
    have hvalEq : a.val = b.val := hmapget?
    have hab : a = b := IScalar.eq_of_val_eq hvalEq
    rw [ha, hb, hab]
  refine ⟨hlen, ?_⟩
  intro i hi hj
  have hOff_i := hGetOff i hi hj
  have gidx_eq : ∀ {g : OGT}, g ∈ gp.val → g.offset = gp.val[i].offset → g = gp.val[i] := by
    intro g hg hoff
    obtain ⟨j, hjlt, hjget⟩ := List.mem_iff_getElem.mp hg
    have hji : j = i := by
      by_contra hne
      have hnod := offsetNodup_of_strict hGstrict
      have hoffj : gp.val[j].offset = gp.val[i].offset := by
        rw [hjget]; exact hoff
      have hneq : gp.val[j].offset ≠ gp.val[i].offset := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hnod) j i hjlt hj hlt
        · intro heq
          exact (List.pairwise_iff_getElem.mp hnod) i j hj hjlt hgt heq.symm
      exact hneq hoffj
    subst hji
    simpa using hjget.symm
  have pidx_eq : ∀ {g : OGT}, g ∈ P → g.offset = P[i].offset → g = P[i] := by
    intro g hg hoff
    obtain ⟨j, hjlt, hjget⟩ := List.mem_iff_getElem.mp hg
    have hji : j = i := by
      by_contra hne
      have hoffj : P[j].offset = P[i].offset := by
        rw [hjget]; exact hoff
      have hneq : P[j].offset ≠ P[i].offset := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hnodup) j i hjlt hi hlt
        · intro heq
          exact (List.pairwise_iff_getElem.mp hnodup) i j hi hjlt hgt heq.symm
      exact hneq hoffj
    subst hji
    simpa using hjget.symm
  have hPsub : ∀ t ∈ P[i].terms.val, ∃ t' ∈ gp.val[i].terms.val, SameTerm t t' := by
    intro t ht
    have htF : t ∈ FlattenTerms P := (mem_flattenTerms).mpr ⟨P[i], List.getElem_mem hi, ht⟩
    obtain ⟨x, hx, htx⟩ := forall₂_right_of_mem hflat htF
    obtain ⟨g, hg, z, hzg, hxz⟩ := hGfwd' x hx
    have hgoff : g.offset = gp.val[i].offset := by
      obtain ⟨op, hop, -, hposp⟩ := hPuni P[i] (List.getElem_mem hi)
      obtain ⟨og, hog, -, hposg⟩ := hGuni g hg
      have htp : t.position = op := hposp t ht
      have hzp : z.position = og := hposg z hzg
      have hog_eq : og = op := by
        calc og = z.position := hzp.symm
          _ = x.position := hxz.1.symm
          _ = t.position := htx.1.symm
          _ = op := htp
      calc g.offset = some og := hog
        _ = some op := by rw [hog_eq]
        _ = P[i].offset := hop.symm
        _ = gp.val[i].offset := hOff_i
    have hg_eq : g = gp.val[i] := gidx_eq hg hgoff
    rw [hg_eq] at hzg
    exact ⟨z, hzg, sameTerm_trans htx hxz⟩
  refine ⟨hOff_i, hPsub, ?_⟩
  have hpick : ∀ {t : MTT}, t ∈ gp.val[i].terms.val →
      ∃ u ∈ P[i].terms.val, SameTerm u t := by
    intro t ht
    have htF : t ∈ FlattenTerms gp.val :=
      (mem_flattenTerms).mpr ⟨gp.val[i], List.getElem_mem hj, ht⟩
    obtain ⟨x, hx, hxt⟩ := hGrev' t htF
    obtain ⟨u, huF, hux⟩ := forall₂_left_of_mem hflat hx
    obtain ⟨g, hg, hug⟩ := mem_flattenTerms.mp huF
    have hgoff : g.offset = P[i].offset := by
      obtain ⟨op, hop, -, hposp⟩ := hPuni P[i] (List.getElem_mem hi)
      obtain ⟨og, hog, -, hposg⟩ := hPuni g hg
      obtain ⟨ogi, hogi, -, hposgi⟩ := hGuni gp.val[i] (List.getElem_mem hj)
      have htp : t.position = ogi := hposgi t ht
      have hup : u.position = og := hposg u hug
      have hog_eq : og = ogi := by
        calc og = u.position := hup.symm
          _ = x.position := hux.1
          _ = t.position := hxt.1
          _ = ogi := htp
      have hogi_eq_op : ogi = op := by
        have : some ogi = some op := by rw [← hogi, ← hOff_i, hop]
        exact Option.some.inj this
      calc g.offset = some og := hog
        _ = some ogi := by rw [hog_eq]
        _ = some op := by rw [hogi_eq_op]
        _ = P[i].offset := hop.symm
    have hg_eq : g = P[i] := pidx_eq hg hgoff
    rw [hg_eq] at hug
    exact ⟨u, hug, sameTerm_trans hux hxt⟩
  have hGkey : AutomataBuilder.InsertProductReachSpecs.KeyNodup gp.val[i] := by
    intro t1 ht1 t2 ht2 hpos htn
    obtain ⟨u1, hu1, hsu1⟩ := hpick ht1
    obtain ⟨u2, hu2, hsu2⟩ := hpick ht2
    have upos : u1.position = u2.position := by
      rw [hsu1.1, hsu2.1, hpos]
    have utn : u1.state.1 = u2.state.1 := by
      rw [hsu1.2, hsu2.2, htn]
    have hcell : u1.state.2 = u2.state.2 :=
      hPkey P[i] (List.getElem_mem hi) u1 hu1 u2 hu2 upos utn
    rw [← hsu1.2, ← hsu2.2]
    exact hcell
  exact sat_of_sameTerm_subset hOff_i.symm hGkey hPsub
end

end AutomataBuilder.ClassDisjointSpecs
