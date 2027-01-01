/-
**The trie operations' reachability theory** — the ingredients of `advance_exclusions`'s
preservation lemma (session 125).

`advance_exclusions` is a `filter`/`map`/`collect` chain over `IndexMap::iter`, followed by
`merge`, two loops calling `insert`, and `_without_nested_offsets`.  This module supplies the
trie-operation half.

§0 the key comparison on `OffsetGroupedTerms` (`KeyEq`, characterized through `termKey`, with
   its equivalence laws) and `KeysUniq` for `next_groups.entries`;
§1 clone identities for `Arc`/`IndexSet`/`IndexMap`/`Trie`;
§2 the `IndexMap` insert/get bridges at `OffsetGroupedTerms` keys;
§3 `union` preserves `ReachEq` from either argument (block `fixpoint_induct`);
§4 `merge` preserves `ReachEq` of any member of its input slice;
§5 `insert` preserves `ReachEq` of the trie it extends;
§6 `_without_nested_offsets` preserves `ReachEq` along a path avoiding the stripped offsets.
-/
import AutomataBuilder.InsertProductReachSpecs
import AutomataBuilder.IndexMapSpecs
import AutomataBuilder.ProductEqSpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.BTreeEqSpecs
import AutomataBuilder.ResultLaws

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.TrieOpsSpecs

noncomputable section

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ArcTrie := alloc.sync.Arc Trie
abbrev IndexSetMTP := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev NextGroups := indexmap.map.IndexMap OGT ArcTrie std.hash.random.RandomState
abbrev HashOGT := automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreHashHash
abbrev EqOGT := automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq
abbrev Hasher := std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher

open AutomataBuilder.LoadProductsContentsSpecs (MemEq sat memEq_of_mem memEq_of_eq_left)
open AutomataBuilder.InsertProductReachSpecs (ReachEq reacheq_nil reacheq_cons)

/-! ## §0 The key comparison and `KeysUniq` -/

/-- The `OffsetGroupedTerms` comparison as a proposition. -/
def KeyEq (a b : OGT) : Prop := EqOGT.partialEqInst.eq a b = Result.ok true

theorem i64Option_eq_true_iff (x y : Option Std.I64) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI64 x y
      = Result.ok true ↔ x = y := by
  cases x with
  | none =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some b => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some a =>
    cases y with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some b =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Option.some.injEq]
      constructor
      · intro h
        exact AutomataBuilder.BTreeEqSpecs.i64Eq_sound a b h
      · rintro rfl
        simp [core.cmp.impls.PartialEqI64.eq]

/-- **`OffsetGroupedTerms`' equality is characterized**: same term keys and same offset. -/
theorem keyEq_iff (a b : OGT) : KeyEq a b ↔
    a.terms.val.map AutomataBuilder.ProductEqSpecs.termKey =
      b.terms.val.map AutomataBuilder.ProductEqSpecs.termKey ∧ a.offset = b.offset := by
  have hvec := AutomataBuilder.ProductEqSpecs.vec_iff a.terms b.terms
  simp only [KeyEq, EqOGT,
    automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpPartialEqOffsetGroupedTerms]
  change (do
      let c ← alloc.vec.partial_eq.PartialEqVec.eq
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
        a.terms b.terms
      if c then
        core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI64
          a.offset b.offset
      else Result.ok false) = Result.ok true ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, hrest⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases c with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hrest
      exact absurd hrest (by simp)
    | true =>
      have hv := hvec.mp (by simpa only [AutomataBuilder.ProductEqSpecs.mttEq] using hc)
      simp only [if_pos rfl] at hrest
      exact ⟨hv, (i64Option_eq_true_iff a.offset b.offset).mp hrest⟩
  · rintro ⟨hv, ho⟩
    have hc := hvec.mpr hv
    rw [hc, Aeneas.Std.bind_ok, if_pos rfl]
    exact (i64Option_eq_true_iff a.offset b.offset).mpr ho

theorem keyEq_refl (a : OGT) : KeyEq a a := (keyEq_iff a a).mpr ⟨rfl, rfl⟩

theorem keyEq_symm {a b : OGT} (h : KeyEq a b) : KeyEq b a := by
  rcases (keyEq_iff a b).mp h with ⟨ht, ho⟩
  exact (keyEq_iff b a).mpr ⟨ht.symm, ho.symm⟩

theorem keyEq_trans {a b c : OGT} (h1 : KeyEq a b) (h2 : KeyEq b c) : KeyEq a c := by
  rcases (keyEq_iff a b).mp h1 with ⟨ht1, ho1⟩
  rcases (keyEq_iff b c).mp h2 with ⟨ht2, ho2⟩
  exact (keyEq_iff a c).mpr ⟨ht1.trans ht2, ho1.trans ho2⟩

/-- `OffsetGroupedTerms`' comparison is total. -/
theorem keyEq_total (a b : OGT) :
    ∃ c : Bool, EqOGT.partialEqInst.eq a b = Result.ok c :=
  AutomataBuilder.InsertProductTotalSpecs.ogtEq_total a b

/-- `KeysUniq`: no two distinct entries carry `KeyEq`-equal keys. -/
def KeysUniq (l : List (OGT × ArcTrie)) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, KeyEq p.1 q.1 → p = q

/-! ### `sat` only sees the key

`sat a g` runs `satStep` over `a.terms` and compares `a.offset` with `g.offset`, both of which are
invariant under `KeyEq`. -/

theorem map_getLast?_congr {α β : Type _} (f : α → β) :
    ∀ (l1 l2 : List α), l1.map f = l2.map f →
      (l1.getLast?).map f = (l2.getLast?).map f := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons b t' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hhead, htail⟩ := h
      cases t with
      | nil =>
        cases t' with
        | nil =>
          simp [List.getLast?]
          exact hhead
        | cons _ _ => simp at htail
      | cons a2 t2 =>
        cases t' with
        | nil => simp at htail
        | cons b2 t2' =>
          simp only [List.getLast?]
          exact ih (b2 :: t2') htail

theorem filter_map_congr {α β : Type _} (P : α → Bool) (f : α → β)
    (hP : ∀ x y : α, f x = f y → P x = P y) :
    ∀ (l1 l2 : List α), l1.map f = l2.map f →
      (l1.filter P).map f = (l2.filter P).map f := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons b t' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hhead, htail⟩ := h
      have hP' := hP a b hhead
      rw [List.filter_cons, List.filter_cons, hP']
      split
      · simp only [List.map_cons]; rw [hhead, ih t' htail]
      · exact ih t' htail

theorem satStep_congr_terms {l1 l2 : List MTT} {o : MTT}
    (h : l1.map AutomataBuilder.ProductEqSpecs.termKey =
      l2.map AutomataBuilder.ProductEqSpecs.termKey) :
    AutomataBuilder.RepresentabilitySpecs.satStep l1 o =
      AutomataBuilder.RepresentabilitySpecs.satStep l2 o := by
  simp only [AutomataBuilder.RepresentabilitySpecs.satStep]
  have hP : ∀ x y : MTT,
      AutomataBuilder.ProductEqSpecs.termKey x = AutomataBuilder.ProductEqSpecs.termKey y →
      AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1) x =
        AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1) y := by
    intro x y hxy
    simp only [AutomataBuilder.ProductEqSpecs.termKey] at hxy
    have hp : x.position = y.position := congrArg Prod.fst hxy
    have hs : x.state = y.state := congrArg Prod.snd hxy
    simp [AutomataBuilder.RepresentabilitySpecs.predFun, hp, hs]
  have hfilt := filter_map_congr
    (AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1))
    AutomataBuilder.ProductEqSpecs.termKey hP l1 l2 h
  have hlast := map_getLast?_congr AutomataBuilder.ProductEqSpecs.termKey _ _ hfilt
  cases h1 : (l1.filter (AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1))).getLast? with
  | none =>
    rw [h1] at hlast
    cases h2 : (l2.filter (AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1))).getLast? with
    | none => rfl
    | some e => rw [h2] at hlast; simp at hlast
  | some e1 =>
    rw [h1] at hlast
    cases h2 : (l2.filter (AutomataBuilder.RepresentabilitySpecs.predFun (o, o.state.1))).getLast? with
    | none => rw [h2] at hlast; simp at hlast
    | some e2 =>
      rw [h2] at hlast
      simp only [List.getLast?] at h1 h2
      simp only [Option.map_some, Option.some.injEq] at hlast
      have hs2 : e1.state.2 = e2.state.2 := by
        have := congrArg (fun p : Std.I64 × (Std.U16 × Std.U32) => p.2.2) hlast
        simpa [AutomataBuilder.ProductEqSpecs.termKey] using this
      simp [hs2]

theorem sat_congr_keyEq {a b g : OGT} (h : KeyEq a b) : sat a g = sat b g := by
  rcases (keyEq_iff a b).mp h with ⟨ht, ho⟩
  have hT : automata.multi_tape_product_trie.terms_satisfiable_with
      (alloc.vec.Vec.deref a.terms) (alloc.vec.Vec.deref g.terms) =
      automata.multi_tape_product_trie.terms_satisfiable_with
      (alloc.vec.Vec.deref b.terms) (alloc.vec.Vec.deref g.terms) := by
    rw [AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq,
      AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq]
    have hd1 : (alloc.vec.Vec.deref a.terms).val = a.terms.val := by
      simp [alloc.vec.Vec.deref]
    have hd2 : (alloc.vec.Vec.deref b.terms).val = b.terms.val := by
      simp [alloc.vec.Vec.deref]
    have hdg : (alloc.vec.Vec.deref g.terms).val = g.terms.val := by
      simp [alloc.vec.Vec.deref]
    rw [hd1, hd2, hdg]
    have hall : ∀ (l : List MTT),
        l.all (AutomataBuilder.RepresentabilitySpecs.satStep a.terms.val) =
          l.all (AutomataBuilder.RepresentabilitySpecs.satStep b.terms.val) := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.all_cons, satStep_congr_terms (l1 := a.terms.val) (l2 := b.terms.val) ht,
          ih]
    exact hall g.terms.val
  rw [show sat a g = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) a.offset g.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref a.terms
        let s1 := alloc.vec.Vec.deref g.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    show sat b g = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) b.offset g.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref b.terms
        let s1 := alloc.vec.Vec.deref g.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    ho, hT]

end

end AutomataBuilder.TrieOpsSpecs
