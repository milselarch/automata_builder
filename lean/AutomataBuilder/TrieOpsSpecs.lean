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
abbrev TrieError := automata.multi_tape_product_trie.TrieError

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

/-- `KeysUniq`: no two distinct positions in the binding list carry `KeyEq`-equal keys
(in either orientation). -/
def KeysUniq (l : List (OGT × ArcTrie)) : Prop :=
  l.Pairwise (fun p q => ¬ KeyEq p.1 q.1 ∧ ¬ KeyEq q.1 p.1)

theorem keysUniq_iff_map (l : List (OGT × ArcTrie)) :
    KeysUniq l ↔ (l.map Prod.fst).Pairwise (fun a b => ¬ KeyEq a b ∧ ¬ KeyEq b a) := by
  unfold KeysUniq
  exact (List.pairwise_map (l := l) (f := Prod.fst)
    (R := fun a b : OGT => ¬ KeyEq a b ∧ ¬ KeyEq b a)).symm

theorem keysUniq_of_mem {l : List (OGT × ArcTrie)} (h : KeysUniq l)
    {p q : OGT × ArcTrie} (hp : p ∈ l) (hq : q ∈ l) (heq : KeyEq p.1 q.1) : p = q := by
  rw [keysUniq_iff_map] at h
  revert p q
  induction l with
  | nil => intro p q hp; simp at hp
  | cons hd rest ih =>
    intro p q hp hq heq
    simp only [List.map_cons, List.pairwise_cons] at h
    obtain ⟨hcross, hrest⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd heq (hcross q.1 (List.mem_map_of_mem hq')).1
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (keyEq_symm heq) (hcross p.1 (List.mem_map_of_mem hp')).1
      · exact ih hrest hp' hq' heq

theorem keysUniq_congr_keys {l1 l2 : List (OGT × ArcTrie)}
    (h : l1.map Prod.fst = l2.map Prod.fst) (hl : KeysUniq l1) : KeysUniq l2 := by
  rw [keysUniq_iff_map] at hl ⊢
  rw [← h]
  exact hl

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
    rw [hall g.terms.val]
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

/-! ## §1 Clone identities -/

theorem arc_clone_id (T : Type _) (A : Type _) (inst : core.alloc.AllocatorClone A)
    (a : alloc.sync.Arc T) :
    (alloc.sync.Arc.Insts.CoreCloneClone T inst).clone a = Result.ok a := rfl

theorem indexSet_cloneElems_id {T : Type _} (c : core.clone.Clone T)
    (h : ∀ x, c.clone x = Result.ok x) :
    ∀ l : List T, indexmap.set.IndexSet._cloneElems c l = Result.ok l
  | [] => by simp [indexmap.set.IndexSet._cloneElems]
  | x :: rest => by
    simp only [indexmap.set.IndexSet._cloneElems, h x,
      indexSet_cloneElems_id c h rest, Aeneas.Std.bind_ok]

theorem indexMap_cloneEntries_id {K V : Type _} (ck : core.clone.Clone K)
    (cv : core.clone.Clone V) (hk : ∀ x, ck.clone x = Result.ok x)
    (hv : ∀ x, cv.clone x = Result.ok x) :
    ∀ l : List (K × V), indexmap.map.IndexMap._cloneEntries ck cv l = Result.ok l
  | [] => by simp [indexmap.map.IndexMap._cloneEntries]
  | (k, v) :: rest => by
    simp only [indexmap.map.IndexMap._cloneEntries, hk k, hv v,
      indexMap_cloneEntries_id ck cv hk hv rest, Aeneas.Std.bind_ok]

theorem indexSet_clone_id (m : IndexSetMTP) :
    indexmap.set.IndexSet.Insts.CoreCloneClone.clone
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone
      std.hash.random.RandomState.Insts.CoreCloneClone m = Result.ok m := by
  simp only [indexmap.set.IndexSet.Insts.CoreCloneClone.clone]
  rw [indexSet_cloneElems_id automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone
    (fun x => AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id x) m.elems]
  simp

theorem indexMap_clone_id (m : NextGroups) :
    indexmap.map.IndexMap.Insts.CoreCloneClone.clone
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone
      (alloc.sync.Arc.Insts.CoreCloneClone Trie
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      std.hash.random.RandomState.Insts.CoreCloneClone m = Result.ok m := by
  have hc : ∀ x, (alloc.sync.Arc.Insts.CoreCloneClone Trie
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone).clone x = Result.ok x :=
    fun x => arc_clone_id Trie _ _ x
  simp only [indexmap.map.IndexMap.Insts.CoreCloneClone.clone,
    indexMap_cloneEntries_id
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone
      (alloc.sync.Arc.Insts.CoreCloneClone Trie
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      (fun x => AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id x) hc m.entries,
    Aeneas.Std.bind_ok]

theorem trie_clone_id (t : Trie) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone.clone t
      = Result.ok t := by
  obtain ⟨o, is, ng⟩ := t
  simp only [automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone.clone,
    AutomataBuilder.CloneSpecs.option_clone_id core.clone.CloneI64
      AutomataBuilder.CloneSpecs.i64_clone_id,
    indexSet_clone_id, indexMap_clone_id, Aeneas.Std.bind_ok]
  rfl

/-! ## §2 The `IndexMap` key bridge and its pure `lookup`/`insert` theory -/

attribute [local instance] Classical.propDecidable

/-- A `Bool`-valued version of `KeyEq`. -/
noncomputable def keyEqB (a b : OGT) : Bool :=
  if KeyEq a b then true else false

theorem keyEqB_eq_true_iff (a b : OGT) : keyEqB a b = true ↔ KeyEq a b := by
  unfold keyEqB
  by_cases h : KeyEq a b <;> simp [h]

theorem keyEqB_spec (a b : OGT) :
    EqOGT.partialEqInst.eq a b = Result.ok (keyEqB a b) := by
  obtain ⟨c, hc⟩ := keyEq_total a b
  rw [hc]
  congr 1
  cases c with
  | false =>
    have hn : ¬ KeyEq a b := by
      intro h; unfold KeyEq at h; rw [hc] at h; simp at h
    simp [keyEqB, hn]
  | true =>
    have h : KeyEq a b := by unfold KeyEq; rw [hc]
    simp [keyEqB, h]

/-- The first entry whose key is `KeyEq` to `k`. -/
def lookupKV (k : OGT) : List (OGT × ArcTrie) → Option (OGT × ArcTrie)
  | [] => none
  | p :: rest => if keyEqB k p.1 then some p else lookupKV k rest

theorem lookupKV_eq_none_iff (k : OGT) :
    ∀ l : List (OGT × ArcTrie), lookupKV k l = none ↔ ∀ p ∈ l, ¬ KeyEq k p.1 := by
  intro l
  induction l with
  | nil => simp [lookupKV]
  | cons p rest ih =>
    simp only [lookupKV]
    by_cases h : keyEqB k p.1 = true
    · rw [if_pos h]
      constructor
      · intro hnone; simp at hnone
      · intro hall
        exact absurd ((keyEqB_eq_true_iff k p.1).mp h) (hall p (List.mem_cons_self))
    · rw [if_neg h]
      have hp : ¬ KeyEq k p.1 := by
        intro hk; exact h ((keyEqB_eq_true_iff k p.1).mpr hk)
      constructor
      · intro hnone q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact (ih.mp hnone) q hq'
      · intro hall
        exact ih.mpr (fun q hq => hall q (List.mem_cons_of_mem _ hq))

theorem lookupKV_eq_some_iff (k : OGT) :
    ∀ (l : List (OGT × ArcTrie)) (p : OGT × ArcTrie),
      lookupKV k l = some p ↔
        ∃ pre post, l = pre ++ p :: post ∧ (∀ q ∈ pre, ¬ KeyEq k q.1) ∧ KeyEq k p.1 := by
  intro l
  induction l with
  | nil =>
    intro p; simp [lookupKV]
  | cons hd rest ih =>
    intro p
    simp only [lookupKV]
    by_cases h : keyEqB k hd.1 = true
    · rw [if_pos h]
      constructor
      · intro hs
        injection hs with hp
        subst hp
        exact ⟨[], rest, rfl, by simp, (keyEqB_eq_true_iff k hd.1).mp h⟩
      · rintro ⟨pre, post, hl, hpre, hk⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          rfl
        | cons q pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          exact absurd ((keyEqB_eq_true_iff k hd.1).mp h) (hpre hd List.mem_cons_self)
    · rw [if_neg h]
      have hp : ¬ KeyEq k hd.1 := by
        intro hk; exact h ((keyEqB_eq_true_iff k hd.1).mpr hk)
      rw [ih p]
      constructor
      · rintro ⟨pre, post, hl, hpre, hk⟩
        refine ⟨hd :: pre, post, ?_, ?_, hk⟩
        · rw [hl]; rfl
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hpre q hq'
      · rintro ⟨pre, post, hl, hpre, hk⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          exact absurd hk hp
        | cons q pre' =>
          refine ⟨pre', post, ?_, ?_, hk⟩
          · injection hl with _ htail
          · intro r hq
            exact hpre r (List.mem_cons_of_mem _ hq)

/-- `lookupEq keyEqB` is the value part of `lookupKV`. -/
theorem lookupEq_keyEqB_eq_map (k : OGT) :
    ∀ l : List (OGT × ArcTrie),
      AutomataBuilder.IndexMapSpecs.lookupEq keyEqB k l =
        Option.map Prod.snd (lookupKV k l) := by
  intro l
  induction l with
  | nil => simp [AutomataBuilder.IndexMapSpecs.lookupEq, lookupKV]
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [AutomataBuilder.IndexMapSpecs.lookupEq, lookupKV]
    by_cases h : keyEqB k k' = true
    · simp [h]
    · simp [h, ih]

/-- **`lookupKV` is exactly `IndexMap.get` at `OffsetGroupedTerms` keys.** -/
theorem indexmap_get_ogt (m : NextGroups) (k : OGT) :
    indexmap.map.IndexMap.get Hasher HashOGT
      (equivalent.Equivalent.Blanket EqOGT (core.borrow.Borrow.Blanket OGT)) m k =
      Result.ok (Option.map Prod.snd (lookupKV k m.entries)) := by
  have hget := AutomataBuilder.IndexMapSpecs.indexmap_getGo_eq
    (equivalent.Equivalent.Blanket EqOGT (core.borrow.Borrow.Blanket OGT)) keyEqB
    (by
      intro q k'
      simp only [equivalent.Equivalent.Blanket.equivalent, core.borrow.Borrow.Blanket.borrow,
        Aeneas.Std.bind_ok]
      exact keyEqB_spec q k') k m.entries
  rw [lookupEq_keyEqB_eq_map k m.entries] at hget
  exact hget

/-- **`insertEq` splits at the first matching key.**  If no key matches, `k` is appended; if the
first match is `p0`, the result is `pre ++ (p0.1, v) :: post` (the old key is kept, the value is
replaced). -/
theorem insertEq_keyEqB_spec (l : List (OGT × ArcTrie)) (k : OGT) (v : ArcTrie) :
    (lookupKV k l = none ∧
      AutomataBuilder.IndexMapSpecs.insertEq keyEqB k v l = (none, l ++ [(k, v)])) ∨
    (∃ pre p0 post,
      l = pre ++ p0 :: post ∧
      (∀ q ∈ pre, ¬ KeyEq k q.1) ∧ KeyEq k p0.1 ∧
      lookupKV k l = some p0 ∧
      AutomataBuilder.IndexMapSpecs.insertEq keyEqB k v l =
        (some p0.2, pre ++ (p0.1, v) :: post)) := by
  induction l with
  | nil =>
    left
    simp [lookupKV, AutomataBuilder.IndexMapSpecs.insertEq]
  | cons hd rest ih =>
    simp only [lookupKV]
    by_cases h : keyEqB k hd.1 = true
    · rw [if_pos h]
      right
      refine ⟨[], hd, rest, rfl, by simp, (keyEqB_eq_true_iff k hd.1).mp h, rfl, ?_⟩
      simp only [AutomataBuilder.IndexMapSpecs.insertEq, h]
      simp
    · rw [if_neg h]
      have hp : ¬ KeyEq k hd.1 := by
        intro hk; exact h ((keyEqB_eq_true_iff k hd.1).mpr hk)
      rcases ih with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook, hi⟩
      · left
        refine ⟨hn, ?_⟩
        simp only [AutomataBuilder.IndexMapSpecs.insertEq, h, Aeneas.Std.bind_ok, hi]
        simp
      · right
        refine ⟨hd :: pre, p0, post, by simp [hl], ?_, hk, hlook, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hp
          · exact hpre q hq'
        · simp only [AutomataBuilder.IndexMapSpecs.insertEq, h, Aeneas.Std.bind_ok, hi]
          rfl

/-- **`IndexMap.insert` at `OffsetGroupedTerms` keys.** -/
theorem indexmap_insert_ogt (m : NextGroups) (k : OGT) (v : ArcTrie) :
    indexmap.map.IndexMap.insert HashOGT EqOGT Hasher m k v =
      Result.ok ((AutomataBuilder.IndexMapSpecs.insertEq keyEqB k v m.entries).1,
        { entries := (AutomataBuilder.IndexMapSpecs.insertEq keyEqB k v m.entries).2 }) :=
  AutomataBuilder.IndexMapSpecs.indexmap_insert_eq HashOGT EqOGT Hasher keyEqB
    (fun a b => keyEqB_spec a b) m k v

/-! ### `KeysUniq` under the map insert -/

theorem keysUniq_nil : KeysUniq ([] : List (OGT × ArcTrie)) := by
  simp [KeysUniq]

theorem keysUniq_append_singleton {l : List (OGT × ArcTrie)} {k : OGT} {v : ArcTrie}
    (hl : KeysUniq l) (hno : ∀ p ∈ l, ¬ KeyEq k p.1) :
    KeysUniq (l ++ [(k, v)]) := by
  induction l with
  | nil =>
    simp [KeysUniq]
  | cons hd rest ih =>
    show KeysUniq (hd :: (rest ++ [(k, v)]))
    rw [KeysUniq, List.pairwise_cons] at hl ⊢
    obtain ⟨hcross, hrest⟩ := hl
    refine ⟨?_, ih hrest (fun p hp => hno p (List.mem_cons_of_mem _ hp))⟩
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hcross x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      constructor
      · intro hk; exact hno hd List.mem_cons_self (keyEq_symm hk)
      · exact hno hd List.mem_cons_self

theorem insertEq_keyEqB_keysUniq (l : List (OGT × ArcTrie)) (k : OGT) (v : ArcTrie)
    (hl : KeysUniq l) :
    KeysUniq (AutomataBuilder.IndexMapSpecs.insertEq keyEqB k v l).2 := by
  rcases insertEq_keyEqB_spec l k v with ⟨hn, hi⟩ | ⟨pre, p0, post, hl', hpre, hk0, hlook, hi⟩
  · rw [hi]
    exact keysUniq_append_singleton hl
      (fun p hp => (lookupKV_eq_none_iff k l).mp hn p hp)
  · rw [hi]
    apply keysUniq_congr_keys _ hl
    rw [hl']
    simp

theorem keysUniq_insert_ogt (m : NextGroups) (k : OGT) (v : ArcTrie) (m' : NextGroups)
    (hm : KeysUniq m.entries)
    (hins : indexmap.map.IndexMap.insert HashOGT EqOGT Hasher m k v = Result.ok (none, m')) :
    KeysUniq m'.entries := by
  rw [indexmap_insert_ogt] at hins
  simp only [Result.ok.injEq, Prod.mk.injEq] at hins
  obtain ⟨-, hm'⟩ := hins
  rw [← hm']
  exact insertEq_keyEqB_keysUniq _ _ _ hm

/-! ## §3 `union` preserves `ReachEq`

### §3a The `end_products` loops (`union_loop0/2/4`)

Each of the three offset branches runs the same `IndexSet::insert` fold over
`other.end_products` starting from a clone of `self.end_products`.  We prove the generic fold
spec once per loop (their bodies differ only in the recursive name). -/

abbrev SetIter := indexmap.set.iter.Iter MTP

def EndLoopPost (ep r : IndexSetMTP) (l : List MTP) : Prop :=
  (∀ q, MemEq q ep.elems → MemEq q r.elems) ∧
  (∀ x ∈ l, MemEq x r.elems)

theorem memEq_trans_aux {a b : MTP} {l : List MTP} (hab : MemEq a [b]) -- placeholder
    : True := trivial

theorem memEq_of_eqMTP_left {a b : MTP} {l : List MTP} (hb : b ∈ l)
    (hab : MemEq a l) : MemEq a l := hab

theorem memEq_trans {a b : MTP} {l : List MTP} (hab : AutomataBuilder.LoadProductsContentsSpecs.eqMTP a b = Result.ok true)
    (hb : MemEq b l) : MemEq a l := by
  rcases AutomataBuilder.ProductEqSpecs.memEq_iff b l |>.mp hb with ⟨y, hy, hby⟩
  exact AutomataBuilder.ProductEqSpecs.memEq_iff a l |>.mpr
    ⟨y, hy, AutomataBuilder.ProductEqSpecs.eqMTP_trans hab hby⟩

theorem insertSet_step_post (m i : IndexSetMTP) (t : MTP) (b : Bool)
    (hi : indexmap.set.IndexSet.insert
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t
        = Result.ok (b, i)) :
    (∀ q, MemEq q m.elems → MemEq q i.elems) ∧ MemEq t i.elems := by
  have hs := AutomataBuilder.LoadProductsContentsSpecs.insertSet_spec
    automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (fun x y => AutomataBuilder.ProductWritesSpecs.mtp_eq_total x y)
    (fun x y => rfl) m t b i hi
  exact ⟨hs.2.2.2, hs.2.2.1⟩

theorem union_loop0_spec : ∀ (l : List MTP) (ep r : IndexSetMTP),
    automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop0
      ({ elems := l } : SetIter) ep = Result.ok r →
    EndLoopPost ep r l := by
  intro l
  induction l with
  | nil =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop0.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := ([] : List MTP) } : SetIter) = Result.ok (none, { elems := [] }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok] at h
    have hr := Result.ok_injective h
    subst hr
    exact ⟨fun q hq => hq, fun x hx => by simp at hx⟩
  | cons x rest ih =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop0.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := x :: rest } : SetIter) = Result.ok (some x, { elems := rest }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨b0, i0, hi0⟩ := AutomataBuilder.LoadProductsContentsSpecs.insertSet_total ep x
    rw [hi0] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨hstep, hx⟩ := insertSet_step_post ep i0 x b0 hi0
    obtain ⟨hpres, hall⟩ := ih i0 r h
    refine ⟨fun q hq => hpres q (hstep q hq), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hyx | hy'
    · rw [hyx]; exact hpres x hx
    · exact hall y hy'

theorem union_loop2_spec : ∀ (l : List MTP) (ep r : IndexSetMTP),
    automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop2
      ({ elems := l } : SetIter) ep = Result.ok r →
    EndLoopPost ep r l := by
  intro l
  induction l with
  | nil =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop2.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := ([] : List MTP) } : SetIter) = Result.ok (none, { elems := [] }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok] at h
    have hr := Result.ok_injective h
    subst hr
    exact ⟨fun q hq => hq, fun x hx => by simp at hx⟩
  | cons x rest ih =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop2.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := x :: rest } : SetIter) = Result.ok (some x, { elems := rest }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨b0, i0, hi0⟩ := AutomataBuilder.LoadProductsContentsSpecs.insertSet_total ep x
    rw [hi0] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨hstep, hx⟩ := insertSet_step_post ep i0 x b0 hi0
    obtain ⟨hpres, hall⟩ := ih i0 r h
    refine ⟨fun q hq => hpres q (hstep q hq), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hyx | hy'
    · rw [hyx]; exact hpres x hx
    · exact hall y hy'

theorem union_loop4_spec : ∀ (l : List MTP) (ep r : IndexSetMTP),
    automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop4
      ({ elems := l } : SetIter) ep = Result.ok r →
    EndLoopPost ep r l := by
  intro l
  induction l with
  | nil =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop4.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := ([] : List MTP) } : SetIter) = Result.ok (none, { elems := [] }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok] at h
    have hr := Result.ok_injective h
    subst hr
    exact ⟨fun q hq => hq, fun x hx => by simp at hx⟩
  | cons x rest ih =>
    intro ep r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop4.eq_1] at h
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := x :: rest } : SetIter) = Result.ok (some x, { elems := rest }) := rfl
    rw [hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨b0, i0, hi0⟩ := AutomataBuilder.LoadProductsContentsSpecs.insertSet_total ep x
    rw [hi0] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨hstep, hx⟩ := insertSet_step_post ep i0 x b0 hi0
    obtain ⟨hpres, hall⟩ := ih i0 r h
    refine ⟨fun q hq => hpres q (hstep q hq), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hyx | hy'
    · rw [hyx]; exact hpres x hx
    · exact hall y hy'

/-! ### §3b Root-transformation lemmas for `ReachEq` -/

/-- The trie whose `ReachEq` is determined by `end_products` and `next_groups` (offset is
irrelevant to `ReachEq`). -/
def mkT (ep : IndexSetMTP) (ng : NextGroups) : Trie := ⟨none, ep, ng⟩

theorem nextGroups_ext {m m' : NextGroups} (h : m.entries = m'.entries) : m = m' := by
  cases m with | mk es =>
  cases m' with | mk es' =>
    simp only [indexmap.map.IndexMap.mk.injEq] at h ⊢
    exact h

theorem reach_mono_ep {ep ep' : IndexSetMTP} {ng : NextGroups} {P : List OGT} {q : MTP}
    (hep : ∀ x, MemEq x ep.elems → MemEq x ep'.elems)
    (h : ReachEq (mkT ep ng) P q) : ReachEq (mkT ep' ng) P q := by
  cases h with
  | here hm => exact ReachEq.here (hep _ hm)
  | next hmem hsat hrec => exact ReachEq.next hmem hsat hrec

theorem reach_append_entry {ep : IndexSetMTP} {ng : NextGroups} {k : OGT} {v : ArcTrie}
    {P : List OGT} {q : MTP}
    (h : ReachEq (mkT ep ng) P q) :
    ReachEq (mkT ep { entries := ng.entries ++ [(k, v)] }) P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec =>
    exact ReachEq.next (List.mem_append_left _ hmem) hsat hrec

theorem reach_replace_entry {ep : IndexSetMTP} {pre post : List (OGT × ArcTrie)}
    {p0 : OGT × ArcTrie} {v : ArcTrie} {P : List OGT} {q : MTP}
    (hv : ∀ (P' : List OGT) (q' : MTP), ReachEq p0.2.val P' q' → ReachEq v.val P' q')
    (h : ReachEq (mkT ep { entries := pre ++ p0 :: post }) P q) :
    ReachEq (mkT ep { entries := pre ++ (p0.1, v) :: post }) P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec =>
    rename_i g gs k a
    have hmem' : (k, a) ∈ pre ++ p0 :: post := by simpa [mkT] using hmem
    rw [List.mem_append] at hmem'
    rcases hmem' with hpre | hrest
    · have hm : (k, a) ∈ pre ++ (p0.1, v) :: post := by
        rw [List.mem_append]; exact Or.inl hpre
      exact ReachEq.next (by simpa [mkT] using hm) hsat hrec
    · rw [List.mem_cons] at hrest
      rcases hrest with hpeq | hpost
      · have hkp : k = p0.1 := congrArg Prod.fst hpeq
        have hap : a = p0.2 := congrArg Prod.snd hpeq
        subst hkp
        subst hap
        have hm : (p0.1, v) ∈ pre ++ (p0.1, v) :: post := by
          rw [List.mem_append]
          exact Or.inr List.mem_cons_self
        exact ReachEq.next (by simpa [mkT] using hm) hsat (hv _ _ hrec)
      · have hm : (k, a) ∈ pre ++ (p0.1, v) :: post := by
          rw [List.mem_append]
          exact Or.inr (List.mem_cons_of_mem _ hpost)
        exact ReachEq.next (by simpa [mkT] using hm) hsat hrec

/-! ### §3c The `next_groups` loops and `union`'s block induction -/

abbrev MapIter := indexmap.map.iter.Iter OGT ArcTrie

/-- What a `next_groups` loop promises: it preserves everything reachable in the initial
`(end_products, next_groups)` pair, and it realises every entry still remaining in its iterator. -/
def MapLoopPost (iter : MapIter) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError) : Prop :=
  ∀ r, res = core.result.Result.Ok r →
    (∀ (P : List OGT) (q : MTP), ReachEq (mkT ep ng) P q → ReachEq r P q) ∧
    (∀ (k : OGT) (a : ArcTrie), (k, a) ∈ iter.entries →
      ∀ (g : OGT) (gs : List OGT) (q : MTP),
        sat k g = Result.ok true → ReachEq a.val gs q →
          ReachEq r (g :: gs) q)

abbrev MapLoopFn (A : Type _) :=
  MapIter → A → IndexSetMTP → NextGroups →
    Result (core.result.Result Trie TrieError)

def UnionPost (fn : Trie → Trie → Result (core.result.Result Trie TrieError)) : Prop :=
  ∀ t u r, fn t u = Result.ok (core.result.Result.Ok r) →
    (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
    (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q)

/-- The common body of `union_loop1/3/5`, with the offset type and its projection abstracted. -/
def UnionMapBody {A : Type _} (toOpt : A → Option Std.I64)
    (union : Trie → Trie → Result (core.result.Result Trie TrieError))
    (rec : MapLoopFn A) (iter : MapIter) (off : A)
    (end_products : IndexSetMTP) (next_groups : NextGroups) :
    Result (core.result.Result Trie TrieError) := do
  let (o, iter1) ←
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next iter
  match o with
  | none =>
    Result.ok (core.result.Result.Ok
      (automata.multi_tape_product_trie.MultiTapeProductTrie.mk (toOpt off)
        end_products next_groups))
  | some p =>
    let (group, other_trie) := p
    let o1 ←
      indexmap.map.IndexMap.get Hasher HashOGT
        (equivalent.Equivalent.Blanket EqOGT (core.borrow.Borrow.Blanket OGT))
        next_groups group
    match o1 with
    | none => do
      let merged ←
        alloc.sync.Arc.Insts.CoreCloneClone.clone alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          other_trie
      let ogt ←
        automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone group
      let (_, next_groups1) ←
        indexmap.map.IndexMap.insert HashOGT EqOGT Hasher next_groups ogt merged
      rec iter1 off end_products next_groups1
    | some existing => do
      let mtpt ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global existing
      let mtpt1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global other_trie
      let r ← union mtpt mtpt1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let merged ← alloc.sync.Arc.new val
        let ogt ←
          automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone group
        let (_, next_groups1) ←
          indexmap.map.IndexMap.insert HashOGT EqOGT Hasher next_groups ogt merged
        rec iter1 off end_products next_groups1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Trie (core.convert.FromSame TrieError) residual

/-- `mkT` and a trie with arbitrary offset have the same `ReachEq` theory. -/
theorem reach_of_ep_ng {ep : IndexSetMTP} {ng : NextGroups} {o : Option Std.I64}
    {P : List OGT} {q : MTP} (h : ReachEq (mkT ep ng) P q) :
    ReachEq (⟨o, ep, ng⟩ : Trie) P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec => exact ReachEq.next hmem hsat hrec

theorem reach_to_mkT {ep : IndexSetMTP} {ng : NextGroups} {o : Option Std.I64}
    {P : List OGT} {q : MTP} (h : ReachEq (⟨o, ep, ng⟩ : Trie) P q) :
    ReachEq (mkT ep ng) P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec => exact ReachEq.next hmem hsat hrec

theorem lookupKV_map_snd_eq_some {k : OGT} {l : List (OGT × ArcTrie)} {p : OGT × ArcTrie}
    (h : lookupKV k l = some p) :
    Option.map Prod.snd (lookupKV k l) = some p.2 := by
  rw [h]; rfl

theorem indexmap_get_ogt_none {m : NextGroups} {k : OGT}
    (h : indexmap.map.IndexMap.get Hasher HashOGT
      (equivalent.Equivalent.Blanket EqOGT (core.borrow.Borrow.Blanket OGT)) m k
        = Result.ok none) :
    lookupKV k m.entries = none := by
  rw [indexmap_get_ogt] at h
  have hg := Result.ok_injective h
  cases hl : lookupKV k m.entries with
  | none => rfl
  | some p => rw [hl] at hg; simp at hg

theorem indexmap_get_ogt_some {m : NextGroups} {k : OGT} {v : ArcTrie}
    (h : indexmap.map.IndexMap.get Hasher HashOGT
      (equivalent.Equivalent.Blanket EqOGT (core.borrow.Borrow.Blanket OGT)) m k
        = Result.ok (some v)) :
    ∃ p0 : OGT × ArcTrie, lookupKV k m.entries = some p0 ∧ KeyEq k p0.1 ∧ p0.2 = v := by
  rw [indexmap_get_ogt] at h
  have hg := Result.ok_injective h
  by_cases hnone : lookupKV k m.entries = none
  · rw [hnone] at hg; simp at hg
  · obtain ⟨p0, hp0⟩ : ∃ p0, lookupKV k m.entries = some p0 := by
      cases hl : lookupKV k m.entries with
      | none => exact absurd hl hnone
      | some p => exact ⟨p, rfl⟩
    rw [hp0] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    obtain ⟨_, _, _, _, hk0⟩ := (lookupKV_eq_some_iff k m.entries p0).mp hp0
    exact ⟨p0, hp0, hk0, hg⟩

theorem union_map_step {A : Type _} (toOpt : A → Option Std.I64)
    (rec : MapLoopFn A) (union : Trie → Trie → Result (core.result.Result Trie TrieError))
    (hrec : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      rec iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (hunion : UnionPost union) :
    ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      UnionMapBody toOpt union rec iter off ep ng = Result.ok res →
      MapLoopPost iter ep ng res := by
  intro iter off ep ng res h
  intro r hr
  rw [hr] at h
  cases iter with
  | mk entries =>
    cases entries with
    | nil =>
      -- empty iterator
      unfold UnionMapBody at h
      have hnext :
          indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            ({ entries := ([] : List (OGT × ArcTrie)) } : MapIter)
          = Result.ok (none, { entries := [] }) := rfl
      rw [hnext] at h
      simp only [Aeneas.Std.bind_ok] at h
      have hrt : r = automata.multi_tape_product_trie.MultiTapeProductTrie.mk
          (toOpt off) ep ng := by
        have h1 := Result.ok_injective h
        injection h1 with h2
        exact h2.symm
      subst r
      refine ⟨?_, ?_⟩
      · intro P q hq
        exact reach_of_ep_ng hq
      · intro k a hmem
        simp at hmem
    | cons p rest =>
      obtain ⟨group, other_trie⟩ := p
      unfold UnionMapBody at h
      have hnext :
          indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            ({ entries := (group, other_trie) :: rest } : MapIter)
          = Result.ok (some (group, other_trie), { entries := rest }) := rfl
      rw [hnext] at h
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨o1, hget, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases o1 with
      | none =>
        -- no matching key: clone the other child, append, recurse
        obtain ⟨merged, hmerged, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmerged' : merged = other_trie := by
          have hc : alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone other_trie
              = Result.ok other_trie := rfl
          rw [hc] at hmerged
          exact (Result.ok_injective hmerged).symm
        obtain ⟨ogt, hogt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hogt' : ogt = group := by
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hogt
          exact (Result.ok_injective hogt).symm
        obtain ⟨ins, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨b0, ng1⟩ := ins
        have hlook_none : lookupKV group ng.entries = none :=
          indexmap_get_ogt_none hget
        have hins' : ng1.entries =
            (AutomataBuilder.IndexMapSpecs.insertEq keyEqB group other_trie ng.entries).2 := by
          rw [hmerged', hogt'] at hins
          rw [indexmap_insert_ogt] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, hng⟩ := hins
          rw [← hng]
        rcases insertEq_keyEqB_spec ng.entries group other_trie with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk0, hlook, hi⟩
        · have hngappend : ng1.entries = ng.entries ++ [(group, other_trie)] := by
            rw [hins', hi]
          have hrecEq : rec { entries := rest } off ep ng1 = Result.ok (core.result.Result.Ok r) := by
            simpa [hmerged', hogt'] using h
          have hpost := hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
          obtain ⟨hpres, hadd⟩ := hpost r rfl
          refine ⟨?_, ?_⟩
          · intro P q hq
            apply hpres P q
            have hng1_eq : ng1 = { entries := ng.entries ++ [(group, other_trie)] } :=
              nextGroups_ext hngappend
            rw [hng1_eq]
            exact reach_append_entry hq
          · intro k a hmem g gs q hsat htail
            rw [List.mem_cons] at hmem
            rcases hmem with hhead | hrest
            · have hk : k = group := by simpa using congrArg Prod.fst hhead
              have ha : a = other_trie := by simpa using congrArg Prod.snd hhead
              have hsatG : sat group g = Result.ok true := by rwa [hk] at hsat
              have htailG : ReachEq other_trie.val gs q := by rwa [ha] at htail
              apply hpres
              have hng1_eq : ng1 = { entries := ng.entries ++ [(group, other_trie)] } :=
                nextGroups_ext hngappend
              rw [hng1_eq]
              have hm : (group, other_trie) ∈ ng.entries ++ [(group, other_trie)] := by
                rw [List.mem_append]; exact Or.inr List.mem_cons_self
              exact ReachEq.next hm hsatG htailG
            · exact hadd k a hrest g gs q hsat htail
        · rw [hlook_none] at hlook
          simp at hlook
      | some existing =>
        -- existing key: deref both, union, branch, insert the union, recurse
        obtain ⟨mtpt, hmtpt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt' : mtpt = existing.val := by
          have hd : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global existing
              = Result.ok existing.val := rfl
          rw [hd] at hmtpt
          exact (Result.ok_injective hmtpt).symm
        obtain ⟨mtpt1, hmtpt1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt1' : mtpt1 = other_trie.val := by
          have hd : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global other_trie
              = Result.ok other_trie.val := rfl
          rw [hd] at hmtpt1
          exact (Result.ok_injective hmtpt1).symm
        obtain ⟨runion, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        cases runion with
        | Err e =>
          rw [show core.result.Result.Insts.CoreOpsTry.branch
                (core.result.Result.Err e : core.result.Result Trie TrieError) =
                Result.ok (core.ops.control_flow.ControlFlow.Break (.Err e)) from rfl] at h
          simp only [Aeneas.Std.bind_ok] at h
          rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Trie (core.convert.FromSame TrieError)
                (.Err e : core.result.Result Never TrieError) =
                Result.ok (core.result.Result.Err e) from by
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.bind_ok]] at h
          simp at h
        | Ok val =>
          rw [show core.result.Result.Insts.CoreOpsTry.branch
                (core.result.Result.Ok val : core.result.Result Trie TrieError) =
                Result.ok (core.ops.control_flow.ControlFlow.Continue val) from rfl] at h
          simp only [Aeneas.Std.bind_ok] at h
          obtain ⟨merged, hmerged, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hmerged_val : merged.val = val := by
            have hn : alloc.sync.Arc.new val = Result.ok ({ val := val } : ArcTrie) := rfl
            rw [hn] at hmerged
            have hinj := (Result.ok_injective hmerged).symm
            exact congrArg alloc.sync.Arc.val hinj
          obtain ⟨ogt, hogt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hogt' : ogt = group := by
            rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hogt
            exact (Result.ok_injective hogt).symm
          obtain ⟨ins, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          obtain ⟨b0, ng1⟩ := ins
          obtain ⟨p0, hlook, hk0, hp0_val⟩ := indexmap_get_ogt_some hget
          rcases insertEq_keyEqB_spec ng.entries group merged with ⟨hn, _⟩ | ⟨pre, p0', post, hl', hpre, hk0', hlook', hi'⟩
          · rw [hlook] at hn
            simp at hn
          · have hp0eq : p0' = p0 := by
              have : some p0' = some p0 := by rw [← hlook', hlook]
              exact Option.some.inj this
            rw [hp0eq] at hl' hk0' hlook' hi'
            have hactual : indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng group merged
                = Result.ok (b0, ng1) := by simpa [hogt'] using hins
            rw [indexmap_insert_ogt] at hactual
            simp only [Result.ok.injEq, Prod.mk.injEq] at hactual
            obtain ⟨-, hngEq0⟩ := hactual
            have hng1_eq : ng1 = { entries := pre ++ (p0.1, merged) :: post } := by
              rw [← hngEq0]
              simp [hi']
            have hrecEq : rec { entries := rest } off ep ng1
                = Result.ok (core.result.Result.Ok r) := by simpa using h
            have hpost := hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
            obtain ⟨hpres, hadd⟩ := hpost r rfl
            have hun0 : union existing.val other_trie.val
                = Result.ok (core.result.Result.Ok val) := by
              simpa [hmtpt', hmtpt1'] using hunionEq
            obtain ⟨hleft, hright⟩ := hunion existing.val other_trie.val val hun0
            refine ⟨?_, ?_⟩
            · intro P q hq
              apply hpres P q
              have hngold : ng = { entries := pre ++ p0 :: post } := nextGroups_ext hl'
              have hq' := hq
              rw [hngold] at hq'
              have hqOld : ReachEq (mkT ep { entries := pre ++ p0 :: post }) P q := by
                simpa [mkT] using hq'
              have hv : ∀ (P' : List OGT) (q' : MTP),
                  ReachEq p0.2.val P' q' → ReachEq merged.val P' q' := by
                intro P' q' hq'
                have h1 : ReachEq val P' q' := by
                  apply hleft P' q'
                  rwa [hp0_val] at hq'
                rw [← hmerged_val] at h1
                exact h1
              have hqNew := reach_replace_entry (ep := ep) (pre := pre) (post := post)
                (p0 := p0) (v := merged) hv hqOld
              rw [hng1_eq]
              exact hqNew
            · intro k a hmem g gs q hsat htail
              rw [List.mem_cons] at hmem
              rcases hmem with hhead | hrest
              · have hk : k = group := by simpa using congrArg Prod.fst hhead
                have ha : a = other_trie := by simpa using congrArg Prod.snd hhead
                have hsatG : sat group g = Result.ok true := by rwa [hk] at hsat
                have htailG : ReachEq other_trie.val gs q := by rwa [ha] at htail
                apply hpres
                have hsym : KeyEq p0.1 group := keyEq_symm hk0
                have hcong := sat_congr_keyEq (g := g) hsym
                have hsat' : sat p0.1 g = Result.ok true := by rw [hcong]; exact hsatG
                have hchild : ReachEq merged.val gs q := by
                  have h1 : ReachEq val gs q := hright gs q htailG
                  rw [hmerged_val]; exact h1
                have hm : (p0.1, merged) ∈ pre ++ (p0.1, merged) :: post := by
                  rw [List.mem_append]; exact Or.inr List.mem_cons_self
                have hrnew : ReachEq (mkT ep { entries := pre ++ (p0.1, merged) :: post })
                    (g :: gs) q := ReachEq.next hm hsat' hchild
                rw [hng1_eq]
                exact hrnew
              · exact hadd k a hrest g gs q hsat htail
          
/-! ### §3d The union branches and the block induction -/

/-- One offset branch of `union`: clone `self.end_products`, fold `other.end_products` into it,
clone `self.next_groups`, then run the matching `next_groups` loop. -/
def UnionBranch {A : Type _}
    (endLoop : SetIter → IndexSetMTP → Result IndexSetMTP)
    (mLoop : MapLoopFn A) (self other : Trie) (off : A) :
    Result (core.result.Result Trie TrieError) := do
  let end_products ←
    indexmap.set.IndexSet.Insts.CoreCloneClone.clone
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone
      std.hash.random.RandomState.Insts.CoreCloneClone self.end_products
  let iter ← indexmap.set.IndexSet.iter other.end_products
  let end_products1 ← endLoop iter end_products
  let next_groups ←
    indexmap.map.IndexMap.Insts.CoreCloneClone.clone
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone
      (alloc.sync.Arc.Insts.CoreCloneClone Trie alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      std.hash.random.RandomState.Insts.CoreCloneClone self.next_groups
  let iter1 ← indexmap.map.IndexMap.iter other.next_groups
  mLoop iter1 off end_products1 next_groups

theorem union_branch_result {A : Type _}
    (endLoop : SetIter → IndexSetMTP → Result IndexSetMTP) (mLoop : MapLoopFn A)
    (hEnd : ∀ (l : List MTP) (ep r : IndexSetMTP),
      endLoop { elems := l } ep = Result.ok r → EndLoopPost ep r l)
    (hMap : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      mLoop iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (self other : Trie) (off : A) (r : Trie)
    (h : UnionBranch endLoop mLoop self other off = Result.ok (core.result.Result.Ok r)) :
    (∀ (P : List OGT) (q : MTP), ReachEq self P q → ReachEq r P q) ∧
    (∀ (P : List OGT) (q : MTP), ReachEq other P q → ReachEq r P q) := by
  unfold UnionBranch at h
  obtain ⟨ep0, hEp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hEp' : ep0 = self.end_products := by
    rw [indexSet_clone_id] at hEp
    exact (Result.ok_injective hEp).symm
  obtain ⟨iter0, hIter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hIter' : iter0 = { elems := other.end_products.elems } := by
    have := (Result.ok_injective hIter).symm
    simpa [indexmap.set.IndexSet.iter] using this
  obtain ⟨ep1, hEndEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hEndEq' : endLoop { elems := other.end_products.elems } self.end_products
      = Result.ok ep1 := by
    rw [← hIter', ← hEp']; exact hEndEq
  have hEndPost := hEnd other.end_products.elems self.end_products ep1 hEndEq'
  obtain ⟨ng0, hNg, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hNg' : ng0 = self.next_groups := by
    rw [indexMap_clone_id] at hNg
    exact (Result.ok_injective hNg).symm
  obtain ⟨iter1, hIter1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hIter1' : iter1 = { entries := other.next_groups.entries } := by
    have := (Result.ok_injective hIter1).symm
    simpa [indexmap.map.IndexMap.iter] using this
  have hloopEq : mLoop { entries := other.next_groups.entries } off ep1 self.next_groups
      = Result.ok (core.result.Result.Ok r) := by
    rw [← hIter1', ← hNg']; exact h
  have hpost := hMap { entries := other.next_groups.entries } off ep1 self.next_groups
    (core.result.Result.Ok r) hloopEq
  obtain ⟨hpres, hadd⟩ := hpost r rfl
  refine ⟨?_, ?_⟩
  · intro P q hself
    apply hpres P q
    cases hself with
    | here hm =>
      exact ReachEq.here (hEndPost.1 q hm)
    | next hmem hsat hrec =>
      exact ReachEq.next hmem hsat hrec
  · intro P q hother
    cases hother with
    | here hm =>
      apply hpres P q
      rw [AutomataBuilder.ProductEqSpecs.memEq_iff] at hm
      obtain ⟨x, hx, hqx⟩ := hm
      exact ReachEq.here (memEq_trans hqx (hEndPost.2 x hx))
    | next hmem hsat hrec =>
      exact hadd _ _ hmem _ _ q hsat hrec

/-- The complete `union` body in terms of the abstracted branches. -/
def UnionFullBody (loop1 : MapLoopFn (Option Std.I64))
    (loop5 loop3 : MapLoopFn Std.I64) (self other : Trie) :
    Result (core.result.Result Trie TrieError) :=
  match self.offset with
  | none =>
    UnionBranch
      automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop0
      loop1 self other other.offset
  | some left =>
    match other.offset with
    | none =>
      UnionBranch
        automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop2
        loop3 self other left
    | some right =>
      if left != right then
        Result.ok (core.result.Result.Err
          (automata.multi_tape_product_trie.TrieError.OffsetMismatch left right))
      else
        UnionBranch
          automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop4
          loop5 self other left

theorem union_body_step (loop1 : MapLoopFn (Option Std.I64))
    (loop5 loop3 : MapLoopFn Std.I64)
    (h1 : ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop1 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (h5 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop5 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (h3 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop3 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res) :
    UnionPost (UnionFullBody loop1 loop5 loop3) := by
  intro self other r h
  unfold UnionFullBody at h
  cases hso : self.offset with
  | none =>
    simp only [hso] at h
    exact union_branch_result
      automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop0 loop1
      union_loop0_spec h1 self other other.offset r h
  | some left =>
    simp only [hso] at h
    cases hoo : other.offset with
    | none =>
      simp only [hoo] at h
      exact union_branch_result
        automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop2 loop3
        union_loop2_spec h3 self other left r h
    | some right =>
      simp only [hoo] at h
      by_cases hne : (left != right) = true
      · simp only [if_pos hne] at h
        have hEq := Result.ok_injective h
        cases hEq
      · simp only [if_neg hne] at h
        exact union_branch_result
          automata.multi_tape_product_trie.MultiTapeProductTrie.union_loop4 loop5
          union_loop4_spec h5 self other left r h

/-! ### §3e `union`'s block induction -/

def MotiveLoop1 (fn : MapLoopFn (Option Std.I64)) : Prop :=
  ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → MapLoopPost iter ep ng res

def MotiveLoopI (fn : MapLoopFn Std.I64) : Prop :=
  ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → MapLoopPost iter ep ng res

def MotiveUnion (fn : Trie → Trie → Result (core.result.Result Trie TrieError)) : Prop :=
  ∀ (t u : Trie) (v : core.result.Result Trie TrieError),
    fn t u = Result.ok v → ∀ (r : Trie), v = core.result.Result.Ok r →
      (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
      (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q)

theorem admissible_ok_const {B : Type _} (p : B → Prop) :
    Lean.Order.admissible (fun x : Result B => ∀ v : B, x = Result.ok v → p v) := by
  intro c hc h v hv
  unfold Aeneas.Std.Result at *
  have hret : c (Data.Coinductive.ITree.ret v) :=
    Data.Coinductive.ITree.csup_ret_mem hc hv
  exact h (Data.Coinductive.ITree.ret v) hret v rfl

theorem admissible_motive_loop1 : Lean.Order.admissible MotiveLoop1 :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => MapLoopPost iter ep ng res)

theorem admissible_motive_loopI : Lean.Order.admissible MotiveLoopI :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => MapLoopPost iter ep ng res)

theorem admissible_motive_union : Lean.Order.admissible MotiveUnion := by
  apply Lean.Order.admissible_pi
  intro t
  apply Lean.Order.admissible_pi
  intro u
  refine Lean.Order.admissible_apply (P := fun (_ : Trie) (g : Trie → Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), g u = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r →
      (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
      (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q)) t ?_
  refine Lean.Order.admissible_apply (P := fun (_ : Trie) (h : Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), h = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r →
      (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
      (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q)) u ?_
  exact admissible_ok_const (fun v => ∀ (r : Trie), v = core.result.Result.Ok r →
    (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
    (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q))

theorem union_body_step' (loop1 : MapLoopFn (Option Std.I64))
    (loop5 loop3 : MapLoopFn Std.I64)
    (h1 : ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop1 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (h5 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop5 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res)
    (h3 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop3 iter off ep ng = Result.ok res → MapLoopPost iter ep ng res) :
    MotiveUnion (UnionFullBody loop1 loop5 loop3) := by
  intro t u v h r hv
  have h' : UnionFullBody loop1 loop5 loop3 t u = Result.ok (core.result.Result.Ok r) := by
    rw [hv] at h; exact h
  have hpost := union_body_step loop1 loop5 loop3 h1 h5 h3 t u r h'
  exact hpost

theorem motiveUnion_to_post {fn : Trie → Trie → Result (core.result.Result Trie TrieError)}
    (h : MotiveUnion fn) : UnionPost fn := by
  intro t u r hr
  exact h t u (core.result.Result.Ok r) hr r rfl

theorem union_motive :
    MotiveUnion automata.multi_tape_product_trie.MultiTapeProductTrie.union :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.union.fixpoint_induct
    MotiveLoop1 MotiveUnion MotiveLoopI MotiveLoopI
    admissible_motive_loop1 admissible_motive_union
    admissible_motive_loopI admissible_motive_loopI
    (fun loop1 union h1 h2 =>
      union_map_step (A := Option Std.I64) id loop1 union h1 (motiveUnion_to_post h2))
    (fun loop1 loop5 loop3 h1 h5 h3 => union_body_step' loop1 loop5 loop3 h1 h5 h3)
    (fun union loop5 h2 h5 =>
      union_map_step (A := Std.I64) some loop5 union h5 (motiveUnion_to_post h2))
    (fun union loop3 h2 h3 =>
      union_map_step (A := Std.I64) some loop3 union h3 (motiveUnion_to_post h2))

/-- **`union` preserves `ReachEq` from either argument.** -/
theorem union_reach {t u r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.union t u
      = Result.ok (core.result.Result.Ok r)) :
    (∀ (P : List OGT) (q : MTP), ReachEq t P q → ReachEq r P q) ∧
    (∀ (P : List OGT) (q : MTP), ReachEq u P q → ReachEq r P q) :=
  union_motive t u (core.result.Result.Ok r) h r rfl

/-! ## §4 `merge` preserves `ReachEq` of every member -/

open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_succ remaining_length_pos remaining_eq_nil_of_ge)

theorem sliceIter_next_nil' {T : Type _} (it : core.slice.iter.Iter T)
    (h : remaining it = []) :
    core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hlt
    have hp := remaining_length_pos it hlt
    rw [h] at hp
    simp at hp
  · rfl

theorem sliceIter_next_cons' {T : Type _} (it : core.slice.iter.Iter T) {x : T} {rest : List T}
    (hrem : remaining it = x :: rest) :
    core.slice.iter.IteratorSliceIter.next it
      = Result.ok (some x, ({ slice := it.slice, i := it.i + 1 } : core.slice.iter.Iter T)) := by
  have hlt : it.i < it.slice.len := by
    by_contra hge
    have hnil := remaining_eq_nil_of_ge hge
    rw [hrem] at hnil
    simp at hnil
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos hlt]
  have hx : it.slice[it.i] = x := by
    have hc := remaining_cons it hlt
    rw [hrem] at hc
    simpa using (congrArg List.head? hc).symm
  simp only [hx]

theorem merge_loop_reach :
    ∀ (l : List ArcTrie) (it : core.slice.iter.Iter ArcTrie), remaining it = l →
      ∀ (merged r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop it merged
          = Result.ok (core.result.Result.Ok r) →
        (∀ (P : List OGT) (q : MTP), ReachEq merged P q → ReachEq r P q) ∧
        (∀ (a : ArcTrie), a ∈ l → ∀ (P : List OGT) (q : MTP),
          ReachEq a.val P q → ReachEq r P q) := by
  intro l
  induction l with
  | nil =>
    intro it hrem merged r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop.eq_1] at h
    rw [sliceIter_next_nil' it hrem] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have h1 := Result.ok_injective h
    cases h1
    exact ⟨fun P q hq => hq, fun a ha => by simp at ha⟩
  | cons a rest ih =>
    intro it hrem merged r h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop.eq_1] at h
    rw [sliceIter_next_cons' it hrem] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨mtpt, hderef, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmtpt : mtpt = a.val := by
      have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a
          = Result.ok a.val := rfl
      rw [hdl] at hderef
      exact (Result.ok_injective hderef).symm
    obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases ru with
    | Err e =>
      rw [show core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Err e : core.result.Result Trie TrieError) =
            Result.ok (core.ops.control_flow.ControlFlow.Break (.Err e)) from rfl] at h
      simp only [Aeneas.Std.bind_ok] at h
      rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Trie (core.convert.FromSame TrieError)
            (.Err e : core.result.Result Never TrieError) =
            Result.ok (core.result.Result.Err e) from by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.bind_ok]] at h
      simp at h
    | Ok val =>
      rw [show core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok val : core.result.Result Trie TrieError) =
            Result.ok (core.ops.control_flow.ControlFlow.Continue val) from rfl] at h
      simp only [Aeneas.Std.bind_ok] at h
      have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union merged a.val
          = Result.ok (core.result.Result.Ok val) := by
        simpa [hmtpt] using hunionEq
      obtain ⟨hleft, hright⟩ := union_reach hunionEq'
      have hrem' : remaining { slice := it.slice, i := it.i + 1 } = rest := by
        rw [remaining_succ, hrem]
        rfl
      have hih := ih { slice := it.slice, i := it.i + 1 } hrem' val r h
      obtain ⟨hpres, hadd⟩ := hih
      refine ⟨fun P q hq => hpres P q (hleft P q hq), ?_⟩
      intro b hb P q hq
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hpres P q (hright P q hq)
      · exact hadd b hb' P q hq

/-- **`merge` preserves every member's reachability.** -/
theorem massert_bind_eq_ok' {b : Prop} [Decidable b] {α : Type _} {k : Unit → Result α} {y : α}
    (h : Aeneas.Std.bind (Aeneas.Std.massert b) k = Result.ok y) :
    b ∧ ∃ u : Unit, k u = Result.ok y := by
  by_cases hb : b
  · exact ⟨hb, (), by simpa only [Aeneas.Std.massert, hb, if_true, Aeneas.Std.bind_ok] using h⟩
  · simp only [Aeneas.Std.massert, hb, if_false, Aeneas.Std.bind_fail] at h
    exact absurd h (by simp)

theorem merge_reach {tries : Slice ArcTrie} {r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.merge tries
      = Result.ok (core.result.Result.Ok r)) :
    ∀ (a : ArcTrie), a ∈ tries.val → ∀ (P : List OGT) (q : MTP),
      ReachEq a.val P q → ReachEq r P q := by
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.merge at h
  obtain ⟨b, hb, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hbval : b = decide (tries.val.length = 0) := by
    have hbm : core.slice.Slice.is_empty tries
        = Result.ok (decide (tries.val.length = 0)) := rfl
    rw [hbm] at hb
    exact (Result.ok_injective hb).symm
  obtain ⟨hm, u, h⟩ := massert_bind_eq_ok' (b := ¬ (b = true)) h
  have hnb : ¬ (tries.val.length = 0) := by
    intro hlen0
    have hbtrue : b = true := by rw [hbval, hlen0]; rfl
    exact hm hbtrue
  have hne : tries.val ≠ [] := by
    intro hnil
    apply hnb
    rw [hnil]
    rfl
  obtain ⟨a, ha, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  cases hv : tries.val with
  | nil => exact absurd hv hne
  | cons head rest =>
    have ha' : a = head := by
      unfold Slice.index_usize at ha
      simp only [Slice.getElem?_Usize_eq, hv, List.getElem?_cons_zero] at ha
      exact (Result.ok_injective ha).symm
    subst a
    obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmtpt : mtpt = head.val := by
      have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global head
          = Result.ok head.val := rfl
      rw [hdl] at hd
      exact (Result.ok_injective hd).symm
    obtain ⟨merged, hcl, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmerged : merged = mtpt := by
      rw [trie_clone_id] at hcl
      exact (Result.ok_injective hcl).symm
    obtain ⟨s, hs, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hsval : s.val = rest := by
      have hdef : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice ArcTrie) tries
          { start := 1#usize } = Result.ok (tries.drop 1#usize) := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        split
        · rfl
        · rename_i hge
          exfalso
          simp [Slice.length, hv] at hge
      rw [hdef] at hs
      have hseq : s = tries.drop 1#usize := (Result.ok_injective hs).symm
      subst s
      simp [Slice.drop, Slice.from_val, hv]
    have hiter' : iter = { slice := s, i := 0 } := by
      have hiterdef : core.slice.Slice.iter s = Result.ok ({ slice := s, i := 0 } : core.slice.iter.Iter ArcTrie) := rfl
      rw [hiterdef] at hiter
      exact (Result.ok_injective hiter).symm
    have hrem : AutomataBuilder.LoopSpecs.remaining iter = rest := by
      rw [hiter']
      simp only [AutomataBuilder.LoopSpecs.remaining]
      rw [hsval]
      rfl
    have hloop := merge_loop_reach rest iter hrem merged r h
    obtain ⟨hpres, hadd⟩ := hloop
    intro arc harc P q hq
    rw [List.mem_cons] at harc
    rcases harc with rfl | harc'
    · apply hpres P q
      rw [hmerged, hmtpt]
      exact hq
    · exact hadd arc harc' P q hq

/-! ## §5 `insert` preserves `ReachEq` -/

abbrev IterMutT := indexmap.map.iter.IterMut OGT ArcTrie

theorem iterMut_next_nil (it : IterMutT) (h : it.entries = []) :
    indexmap.map.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next it
      = Result.ok (none, it, fun (it' : IterMutT) (_ : Option (OGT × ArcTrie)) => it') := by
  cases it with | mk es =>
  simp only at h
  subst es
  rfl

theorem iterMut_next_cons (it : IterMutT) (p : OGT × ArcTrie) (rest : List (OGT × ArcTrie))
    (h : it.entries = p :: rest) :
    indexmap.map.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next it
      = Result.ok (some p, { entries := rest },
          fun (it' : IterMutT) (nw : Option (OGT × ArcTrie)) =>
            { entries := (match nw with | none => p | some q => q) :: it'.entries }) := by
  cases it with | mk es =>
  simp only at h
  subst es
  unfold indexmap.map.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next
  simp
  funext it' nw
  cases nw with
  | none => rfl
  | some q => rfl

def EntryPres (p q : OGT × ArcTrie) : Prop :=
  q.1 = p.1 ∧ ∀ (P : List OGT) (r : MTP), ReachEq p.2.val P r → ReachEq q.2.val P r

inductive EntryListPres : List (OGT × ArcTrie) → List (OGT × ArcTrie) → Prop
  | nil : EntryListPres [] []
  | cons {p q l l'} : EntryPres p q → EntryListPres l l' → EntryListPres (p :: l) (q :: l')

theorem entryListPres_keys {l l'} (h : EntryListPres l l') :
    l.map Prod.fst = l'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hp.1.symm, ih⟩

theorem entryListPres_keysUniq {l l'} (h : EntryListPres l l')
    (hl : KeysUniq l) : KeysUniq l' :=
  keysUniq_congr_keys (entryListPres_keys h) hl

theorem insert_loop_spec :
    ∀ (l : List (OGT × ArcTrie)) (pre : List (OGT × ArcTrie))
      (back0 : IterMutT → IterMutT) (excl : ArcTrie) (off : Option Std.I64)
      (fail fail' : Option TrieError) (im' : IterMutT) (back' : IterMutT → IterMutT),
      (∀ im, (back0 im).entries = pre ++ im.entries) →
      automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
        { entries := l } back0 excl off fail = Result.ok (fail', im', back') →
      ∃ tl : List (OGT × ArcTrie),
        EntryListPres l tl ∧ im'.entries = [] ∧
        ∀ im, (back' im).entries = pre ++ tl ++ im.entries := by
  intro l
  induction l with
  | nil =>
    intro pre back0 excl off fail fail' im' back' hpre h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop.eq_1] at h
    rw [iterMut_next_nil { entries := [] } rfl] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have ht := Result.ok_injective h
    injection ht with h1 h2
    injection h2 with h3 h4
    -- h1 : fail = fail'? orientation maybe
    subst fail'
    subst im'
    have hbeq : back' = fun im => back0 im := h4.symm
    refine ⟨[], EntryListPres.nil, rfl, ?_⟩
    intro im
    rw [hbeq]
    simpa using hpre im
  | cons p rest ih =>
    intro pre back0 excl off fail fail' im' back' hpre h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop.eq_1] at h
    rw [iterMut_next_cons { entries := p :: rest } p rest rfl] at h
    obtain ⟨pk, pv⟩ := p
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    -- a recursive call whose write-back prepends `q`
    have finish : ∀ (q : OGT × ArcTrie), EntryPres (pk, pv) q → ∀ (newFail : Option TrieError),
        automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := q :: im.entries }) excl off newFail
            = Result.ok (fail', im', back') →
        ∃ tl : List (OGT × ArcTrie),
          EntryListPres ((pk, pv) :: rest) tl ∧ im'.entries = [] ∧
          ∀ im, (back' im).entries = pre ++ tl ++ im.entries := by
      intro q hq newFail hrec
      have hpre_new : ∀ im : IterMutT,
          ((fun im => back0 { entries := q :: im.entries }) im).entries
            = (pre ++ [q]) ++ im.entries := by
        intro im
        have hh := hpre { entries := q :: im.entries }
        simpa [List.append_assoc] using hh
      obtain ⟨tl, hall, him, hback⟩ := ih (pre ++ [q])
        (fun im => back0 { entries := q :: im.entries }) excl off newFail fail' im' back'
        hpre_new hrec
      refine ⟨q :: tl, EntryListPres.cons hq hall, him, ?_⟩
      intro im
      rw [hback im]
      simp [List.append_assoc]
    -- branch on `failure`
    cases hfail : fail with
    | some err =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_false] at h
      have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
            (some err) = Result.ok (fail', im', back') := by
        simpa using h
      exact finish (pk, pv) ⟨rfl, fun P r h => h⟩ (some err) hrec
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_true] at h
      obtain ⟨b1, hb1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases b1 with
      | false =>
        have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
            { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
              none = Result.ok (fail', im', back') := by
          simpa using h
        exact finish (pk, pv) ⟨rfl, fun P r h => h⟩ none hrec
      | true =>
        obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt : mtpt = pv.val := by
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global pv
              = Result.ok pv.val := rfl
          rw [hdl] at hd
          exact (Result.ok_injective hd).symm
        obtain ⟨mtpt1, hd1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt1 : mtpt1 = excl.val := by
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global excl
              = Result.ok excl.val := rfl
          rw [hdl] at hd1
          exact (Result.ok_injective hd1).symm
        obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        cases ru with
        | Err e =>
          -- union failed: original entry is restored, failure becomes `some e`
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            Aeneas.Std.bind_ok] at h
          have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
              { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
                (some e) = Result.ok (fail', im', back') := by
            simpa using h
          exact finish (pk, pv) ⟨rfl, fun P r h => h⟩ (some e) hrec
        | Ok unionv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            Aeneas.Std.bind_ok] at h
          obtain ⟨nt1, hnt1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hnt1' : nt1 = ({ val := unionv } : ArcTrie) := by
            have hn : alloc.sync.Arc.new unionv = Result.ok ({ val := unionv } : ArcTrie) := rfl
            rw [hn] at hnt1
            exact (Result.ok_injective hnt1).symm
          subst nt1
          have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union pv.val excl.val
              = Result.ok (core.result.Result.Ok unionv) := by
            simpa [hmtpt, hmtpt1] using hunionEq
          obtain ⟨hleft, hright⟩ := union_reach hunionEq'
          have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
              { entries := rest } (fun im => back0 { entries := (pk, ({ val := unionv } : ArcTrie)) :: im.entries })
                excl off none = Result.ok (fail', im', back') := by
            simpa using h
          exact finish (pk, ({ val := unionv } : ArcTrie))
            ⟨rfl, fun P r hr => by simpa using hleft P r hr⟩ none hrec

/-! ### `insert` preservation -/

theorem reach_append_entry' {off : Option Std.I64} {ep : IndexSetMTP} {ng : NextGroups}
    {k : OGT} {v : ArcTrie} {P : List OGT} {q : MTP}
    (h : ReachEq ⟨off, ep, ng⟩ P q) :
    ReachEq ⟨off, ep, { entries := ng.entries ++ [(k, v)] }⟩ P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec =>
    exact ReachEq.next (List.mem_append_left _ hmem) hsat hrec

theorem reach_replace_entry' {off : Option Std.I64} {ep : IndexSetMTP}
    {pre post : List (OGT × ArcTrie)} {p0 : OGT × ArcTrie} {v : ArcTrie}
    {P : List OGT} {q : MTP}
    (hv : ∀ (P' : List OGT) (q' : MTP), ReachEq p0.2.val P' q' → ReachEq v.val P' q')
    (h : ReachEq ⟨off, ep, { entries := pre ++ p0 :: post }⟩ P q) :
    ReachEq ⟨off, ep, { entries := pre ++ (p0.1, v) :: post }⟩ P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec =>
    rename_i g gs k a
    have hmem' : (k, a) ∈ pre ++ p0 :: post := by simpa using hmem
    rw [List.mem_append] at hmem'
    rcases hmem' with hpre | hrest
    · have hm : (k, a) ∈ pre ++ (p0.1, v) :: post := by
        rw [List.mem_append]; exact Or.inl hpre
      exact ReachEq.next hm hsat hrec
    · rw [List.mem_cons] at hrest
      rcases hrest with hpeq | hpost
      · have hkp : k = p0.1 := congrArg Prod.fst hpeq
        have hap : a = p0.2 := congrArg Prod.snd hpeq
        subst hkp
        subst hap
        have hm : (p0.1, v) ∈ pre ++ (p0.1, v) :: post := by
          rw [List.mem_append]
          exact Or.inr List.mem_cons_self
        exact ReachEq.next hm hsat (hv _ _ hrec)
      · have hm : (k, a) ∈ pre ++ (p0.1, v) :: post := by
          rw [List.mem_append]
          exact Or.inr (List.mem_cons_of_mem _ hpost)
        exact ReachEq.next hm hsat hrec

theorem entryListPres_mem : ∀ {l l' : List (OGT × ArcTrie)}, EntryListPres l l' →
    ∀ {p : OGT × ArcTrie}, p ∈ l →
      ∃ q ∈ l', q.1 = p.1 ∧
        ∀ (P : List OGT) (r : MTP), ReachEq p.2.val P r → ReachEq q.2.val P r
  | [], [], EntryListPres.nil, p, hp => by simp at hp
  | _ :: _, _ :: _, EntryListPres.cons hp0 hrest, p, hmem => by
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact ⟨_, List.mem_cons_self, hp0.1, hp0.2⟩
      · obtain ⟨q, hq, hk, hr⟩ := entryListPres_mem hrest hmem'
        exact ⟨q, List.mem_cons_of_mem _ hq, hk, hr⟩

theorem reach_of_entryListPres {off : Option Std.I64} {ep : IndexSetMTP}
    {ng : NextGroups} {ng' : List (OGT × ArcTrie)} {P : List OGT} {q : MTP}
    (hpres : EntryListPres ng.entries ng')
    (h : ReachEq ⟨off, ep, ng⟩ P q) :
    ReachEq ⟨off, ep, { entries := ng' }⟩ P q := by
  cases h with
  | here hm => exact ReachEq.here hm
  | next hmem hsat hrec =>
    rename_i g gs k a
    have hmem0 : (k, a) ∈ ng.entries := by simpa using hmem
    obtain ⟨p', hp'mem, hkey, hchild⟩ := entryListPres_mem hpres hmem0
    have hsat' : sat p'.1 g = Result.ok true := by
      rw [hkey]
      exact hsat
    exact ReachEq.next (by simpa using hp'mem) hsat' (hchild gs _ hrec)

theorem insert_reach_ok (self : Trie) (og : OGT) (excl : ArcTrie) (self' : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.insert self og excl
      = Result.ok (core.result.Result.Ok (), self')) :
    ∀ (P : List OGT) (q : MTP), ReachEq self P q → ReachEq self' P q := by
  obtain ⟨off, ep, ng⟩ := self
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert.eq_1] at h
  cases hoff : og.offset with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone, hoff, ite_true] at h
    have hs := Result.ok_injective h
    have hself : self' = ⟨off, ep, ng⟩ := (congrArg Prod.snd hs).symm
    subst hself
    intro P q hr
    exact hr
  | some offv =>
    simp only [core.option.Option.is_none, Option.isNone, hoff, Bool.false_eq_true, ite_false] at h
    rw [indexmap.map.IndexMap.iter_mut] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨tri, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rcases tri with ⟨failure, im, back⟩
    have hloop' : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
        { entries := ng.entries } (fun im : IterMutT => im) excl (some offv) none
          = Result.ok (failure, im, back) := by
      simpa [hoff] using hloop
    have hpre0 : ∀ im : IterMutT,
        ((fun im : IterMutT => im) im).entries = [] ++ im.entries := by
      intro im; simp
    obtain ⟨tl, hpres, himempty, hback⟩ := insert_loop_spec ng.entries [] (fun im : IterMutT => im)
      excl (some offv) none failure im back hpre0 hloop'
    have hbi : (back im).entries = tl := by
      have hb0 := hback im
      rw [himempty] at hb0
      simpa using hb0
    have hreachTL : ∀ (P : List OGT) (q : MTP),
        ReachEq ⟨off, ep, ng⟩ P q → ReachEq ⟨off, ep, { entries := tl }⟩ P q := by
      intro P q hr
      exact reach_of_entryListPres hpres hr
    cases failure with
    | some err =>
      have hp := Result.ok_injective h
      injection hp with hres _
      cases hres
    | none =>
      simp at h
      rw [hbi] at h
      obtain ⟨o, hget, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hget' := hget
      rw [indexmap_get_ogt] at hget'
      cases o with
      | none =>
        cases hlook : lookupKV og tl with
        | none =>
          simp at h
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at h
          simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨insRes, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          rcases insRes with ⟨old, im3⟩
          simp at h
          have hinsEq : AutomataBuilder.IndexMapSpecs.insertEq keyEqB og excl tl
              = (none, tl ++ [(og, excl)]) := by
            rcases insertEq_keyEqB_spec tl og excl with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook2, hi⟩
            · exact hi
            · rw [hlook] at hlook2; simp at hlook2
          rw [indexmap_insert_ogt, hinsEq] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, him3⟩ := hins
          have hself : self' = ⟨off, ep, im3⟩ := h.symm
          subst self'
          rw [← him3]
          intro P q hr
          exact reach_append_entry' (off := off) (ep := ep) (ng := { entries := tl })
            (k := og) (v := excl) (hreachTL P q hr)
        | some p0 =>
          rw [hlook] at hget'
          simp at hget'
      | some existing =>
        cases hlook : lookupKV og tl with
        | none =>
          rw [hlook] at hget'
          simp at hget'
        | some p0 =>
          rw [hlook] at hget'
          simp only [Option.map_some, Result.ok.injEq, Option.some.injEq] at hget'
          subst existing
          obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hdl1 : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global p0.2
              = Result.ok p0.2.val := rfl
          rw [hdl1] at hd
          have hmtpt : mtpt = p0.2.val := (Result.ok_injective hd).symm
          subst mtpt
          obtain ⟨mtpt1, hd1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hdl2 : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global excl
              = Result.ok excl.val := rfl
          rw [hdl2] at hd1
          have hmtpt1 : mtpt1 = excl.val := (Result.ok_injective hd1).symm
          subst mtpt1
          obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          cases ru with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              Aeneas.Std.bind_ok] at h
            obtain ⟨r1, hres, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            have hpair := Result.ok_injective h
            have hr1 : r1 = core.result.Result.Ok () := congrArg Prod.fst hpair
            rw [hr1] at hres
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hres
          | Ok unionv =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              Aeneas.Std.bind_ok] at h
            obtain ⟨merged, hnew, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            have hnew' : merged = ({ val := unionv } : ArcTrie) := by
              have hn : alloc.sync.Arc.new unionv = Result.ok ({ val := unionv } : ArcTrie) := rfl
              rw [hn] at hnew
              exact (Result.ok_injective hnew).symm
            subst merged
            have hcl2 := AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id og
            rw [hcl2] at h
            simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨insRes, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            rcases insRes with ⟨old, im3⟩
            simp at h
            have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union
                p0.2.val excl.val
                = Result.ok (core.result.Result.Ok unionv) := by
              simpa using hunionEq
            obtain ⟨hleft, -⟩ := union_reach hunionEq'
            have hinsEq : ∃ pre post,
                tl = pre ++ p0 :: post ∧
                AutomataBuilder.IndexMapSpecs.insertEq keyEqB og ({ val := unionv } : ArcTrie) tl
                  = (some p0.2, pre ++ (p0.1, ({ val := unionv } : ArcTrie)) :: post) := by
              rcases insertEq_keyEqB_spec tl og ({ val := unionv } : ArcTrie) with
                ⟨hn, hi⟩ | ⟨pre, p0', post, hl, hpre, hk, hlook2, hi⟩
              · rw [hlook] at hn; simp at hn
              · rw [hlook] at hlook2
                injection hlook2 with hp0
                subst hp0
                exact ⟨pre, post, hl, hi⟩
            obtain ⟨pre, post, htl, hinsEq'⟩ := hinsEq
            rw [indexmap_insert_ogt, hinsEq'] at hins
            simp only [Result.ok.injEq, Prod.mk.injEq] at hins
            obtain ⟨-, him3⟩ := hins
            have hself : self' = ⟨off, ep, im3⟩ := h.symm
            subst self'
            rw [← him3]
            intro P q hr
            have h1 : ReachEq ⟨off, ep, { entries := tl }⟩ P q := hreachTL P q hr
            rw [htl] at h1
            exact reach_replace_entry' (off := off) (ep := ep)
              (pre := pre) (post := post) (p0 := p0) (v := ({ val := unionv } : ArcTrie))
              (fun P' q' hrec => hleft P' q' hrec) h1

theorem sat_true_offset_eq {a g : OGT} (h : sat a g = Result.ok true) :
    a.offset = g.offset := by
  unfold sat at h
  obtain ⟨nv, hnv, hrest⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hnv
  obtain ⟨b, hb, hnv'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hnv
  cases b with
  | true =>
    exact (i64Option_eq_true_iff a.offset g.offset).mp hb
  | false =>
    simp only [Bool.not_false, Result.ok.injEq] at hnv'
    subst nv
    simp at hrest

/-! ## §6 `_without_nested_offsets` preserves `ReachEq` -/

theorem cmpI64_eq_iff (a b : Std.I64) :
    core.cmp.OrdI64.cmp a b = Result.ok Ordering.eq ↔ a = b := by
  simp only [liftFun2, core.cmp.impls.OrdI64.cmp, Result.ok.injEq]
  constructor
  · intro h
    have hv : compare a.val b.val = Ordering.eq := h
    have := compare_eq_iff_eq.mp hv
    exact I64.bv_eq_imp_eq a b (BitVec.toInt_inj.mp this)
  · intro h
    subst h
    have : compare a.val a.val = Ordering.eq := by
      cases a with | mk bv => simp [IScalar.val, compare, compareOfLessAndEq]
    exact this

theorem containsGo_i64 (q : Std.I64) (l : List Std.I64) (b : Bool) :
    alloc.collections.btree.set.BTreeSet._containsGo
      (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 q l = Result.ok b ↔
      (b = true ↔ q ∈ l) := by
  induction l with
  | nil =>
    simp only [alloc.collections.btree.set.BTreeSet._containsGo, List.not_mem_nil]
    cases b <;> simp
  | cons t rest ih =>
    have hb : (core.borrow.Borrow.Blanket Std.I64).borrow t = Result.ok t := rfl
    rw [alloc.collections.btree.set.BTreeSet._containsGo, hb, Aeneas.Std.bind_ok]
    rcases AutomataBuilder.ContainersAeneas.totalOrd_i64 t q with ⟨o, ho⟩
    rw [ho]
    cases o with
    | eq =>
      have htq : t = q := (cmpI64_eq_iff t q).mp ho
      subst htq
      simp only [Aeneas.Std.bind_ok, reduceIte]
      cases b <;> simp
    | lt =>
      have hne : ¬ (t = q) := by
        intro he
        rw [he] at ho
        have hself : core.cmp.OrdI64.cmp q q = Result.ok Ordering.eq := by
          cases q with | mk bv =>
            simp [core.cmp.OrdI64, liftFun2, core.cmp.impls.OrdI64.cmp, IScalar.val,
              compare, compareOfLessAndEq]
        rw [hself] at ho
        simp at ho
      simp only [Aeneas.Std.bind_ok, if_neg (by decide : ¬ (Ordering.lt = Ordering.eq))]
      rw [ih]
      cases b <;> simp [hne, Ne.symm hne]
    | gt =>
      have hne : ¬ (t = q) := by
        intro he
        rw [he] at ho
        have hself : core.cmp.OrdI64.cmp q q = Result.ok Ordering.eq := by
          cases q with | mk bv =>
            simp [core.cmp.OrdI64, liftFun2, core.cmp.impls.OrdI64.cmp, IScalar.val,
              compare, compareOfLessAndEq]
        rw [hself] at ho
        simp at ho
      simp only [Aeneas.Std.bind_ok, if_neg (by decide : ¬ (Ordering.gt = Ordering.eq))]
      rw [ih]
      cases b <;> simp [hne, Ne.symm hne]

abbrev SetI64 := alloc.collections.btree.set.BTreeSet Std.I64 alloc.alloc.Global

theorem btreeSet_contains_i64 (s : SetI64) (q : Std.I64) (b : Bool) :
    alloc.collections.btree.set.BTreeSet.contains
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 core.cmp.OrdI64 s q
      = Result.ok b ↔ (b = true ↔ q ∈ s.elems) := by
  simp only [alloc.collections.btree.set.BTreeSet.contains]
  exact containsGo_i64 q s.elems b

def OffsetStripped (offsets : SetI64) (o : Option Std.I64) : Prop :=
  ∃ v, o = some v ∧ v ∈ offsets.elems

def GroupAvoids (offsets : SetI64) (g : OGT) : Prop :=
  ¬ OffsetStripped offsets g.offset

def EntryPresNoNested (offsets : SetI64) (p q : OGT × ArcTrie) : Prop :=
  q.1 = p.1 ∧
  ∀ (P : List OGT) (r : MTP), (∀ g ∈ P, GroupAvoids offsets g) →
    ReachEq p.2.val P r → ReachEq q.2.val P r

inductive KeptRel (offsets : SetI64) :
    List (OGT × ArcTrie) → List (OGT × ArcTrie) → Prop
  | nil : KeptRel offsets [] []
  | skip {p : OGT × ArcTrie} {l kept : List (OGT × ArcTrie)} :
      OffsetStripped offsets p.1.offset → KeptRel offsets l kept →
      KeptRel offsets (p :: l) kept
  | keep {p q : OGT × ArcTrie} {l kept : List (OGT × ArcTrie)} :
      EntryPresNoNested offsets p q → KeptRel offsets l kept →
      KeptRel offsets (p :: l) (q :: kept)

theorem keptRel_mem {offsets : SetI64} {l kept : List (OGT × ArcTrie)}
    (h : KeptRel offsets l kept) :
    ∀ {p : OGT × ArcTrie}, p ∈ l → GroupAvoids offsets p.1 →
      ∃ q ∈ kept, EntryPresNoNested offsets p q := by
  match h with
  | KeptRel.nil => intro p hp; simp at hp
  | KeptRel.skip (p := p0) (l := l0) hskip hrest =>
    intro p hp hav
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact absurd hskip hav
    · exact keptRel_mem hrest hp' hav
  | KeptRel.keep (p := p0) (q := q0) (l := l0) (kept := k0) hpres hrest =>
    intro p hp hav
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨q0, List.mem_cons_self, hpres⟩
    · obtain ⟨q, hqmem, hqpres⟩ := keptRel_mem hrest hp' hav
      exact ⟨q, List.mem_cons_of_mem _ hqmem, hqpres⟩

theorem keysUniq_drop_append {l l' : List (OGT × ArcTrie)} {p : OGT × ArcTrie}
    (h : KeysUniq (l ++ p :: l')) : KeysUniq (l ++ l') := by
  induction l with
  | nil =>
    simp only [List.nil_append] at h ⊢
    exact h.tail
  | cons a l ih =>
    simp only [List.cons_append] at h ⊢
    unfold KeysUniq at h ⊢
    rw [List.pairwise_cons] at h
    obtain ⟨hcross, htail⟩ := h
    rw [List.pairwise_cons]
    refine ⟨?_, ih htail⟩
    intro x hx
    apply hcross x
    rw [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (List.mem_cons_of_mem _ hx)

theorem keysUniq_append_cross {l1 l2 : List (OGT × ArcTrie)}
    (h : KeysUniq (l1 ++ l2)) :
    ∀ p ∈ l1, ∀ q ∈ l2, ¬ KeyEq p.1 q.1 ∧ ¬ KeyEq q.1 p.1 := by
  rw [KeysUniq, List.pairwise_append] at h
  exact h.2.2

abbrev MapIterOld := indexmap.map.iter.Iter OGT ArcTrie

theorem mapIter_next_nil (it : MapIterOld) (h : it.entries = []) :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
      = Result.ok (none, it) := by
  cases it with | mk es =>
  simp only at h
  subst es
  rfl

theorem mapIter_next_cons (it : MapIterOld) (p : OGT × ArcTrie) (rest : List (OGT × ArcTrie))
    (h : it.entries = p :: rest) :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
      = Result.ok (some p, { entries := rest }) := by
  cases it with | mk es =>
  simp only at h
  subst es
  rfl

def WNoLoopPost (offsets : SetI64)
    (iter : indexmap.map.iter.Iter OGT ArcTrie) (changed : Bool) (ng : NextGroups)
    (res : Bool × NextGroups) : Prop :=
  ∀ (KU : Trie → Prop),
    (∀ t, KU t → KeysUniq t.next_groups.entries ∧
      ∀ p ∈ t.next_groups.entries, KU p.2.val) →
    (∀ p ∈ iter.entries, KU p.2.val) →
    KeysUniq (ng.entries ++ iter.entries) →
    ∃ kept, KeptRel offsets iter.entries kept ∧ res.2.entries = ng.entries ++ kept

def WNoLoopMotive (offsets : SetI64)
    (fn : indexmap.map.iter.Iter OGT ArcTrie → Bool → NextGroups → Result (Bool × NextGroups)) :
    Prop :=
  ∀ iter changed ng res, fn iter changed ng = Result.ok res →
    WNoLoopPost offsets iter changed ng res

def WNoMotive (offsets : SetI64)
    (fn : Trie → Result (Option Trie)) : Prop :=
  ∀ self res, fn self = Result.ok res →
    ∀ (KU : Trie → Prop),
      (∀ t, KU t → KeysUniq t.next_groups.entries ∧
        ∀ p ∈ t.next_groups.entries, KU p.2.val) →
      KU self →
      match res with
      | none => True
      | some newt => ∀ (P : List OGT) (q : MTP),
          (∀ g ∈ P, GroupAvoids offsets g) → ReachEq self P q → ReachEq newt P q

theorem admissible_wloop (offsets : SetI64) :
    Lean.Order.admissible (WNoLoopMotive offsets) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok3
    (fun iter changed ng res => WNoLoopPost offsets iter changed ng res)

theorem admissible_wmain (offsets : SetI64) :
    Lean.Order.admissible (WNoMotive offsets) := by
  apply Lean.Order.admissible_pi
  intro self
  refine Lean.Order.admissible_apply
    (P := fun (_ : Trie) (h : Result (Option Trie)) =>
      ∀ res, h = Result.ok res →
        ∀ (KU : Trie → Prop),
          (∀ t, KU t → KeysUniq t.next_groups.entries ∧
            ∀ p ∈ t.next_groups.entries, KU p.2.val) →
          KU self →
          match res with
          | none => True
          | some newt => ∀ (P : List OGT) (q : MTP),
              (∀ g ∈ P, GroupAvoids offsets g) → ReachEq self P q → ReachEq newt P q) self ?_
  exact admissible_ok_const (fun res =>
    ∀ (KU : Trie → Prop),
      (∀ t, KU t → KeysUniq t.next_groups.entries ∧
        ∀ p ∈ t.next_groups.entries, KU p.2.val) →
      KU self →
      match res with
      | none => True
      | some newt => ∀ (P : List OGT) (q : MTP),
          (∀ g ∈ P, GroupAvoids offsets g) → ReachEq self P q → ReachEq newt P q)

theorem without_nested_motive (offsets : SetI64) :
    WNoMotive offsets (fun self => automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets self offsets) := by
  refine automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets.fixpoint_induct
    offsets (WNoLoopMotive offsets) (WNoMotive offsets)
    (admissible_wloop offsets) (admissible_wmain offsets) ?_ ?_
  · intro loop main hloop hmain iter changed ng res hres KU hher hku hkeys
    simp only [] at hres
    cases hit : iter.entries with
    | nil =>
      rw [mapIter_next_nil iter hit] at hres
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
      have hp := Result.ok_injective hres
      subst res
      exact ⟨[], KeptRel.nil, by simp⟩
    | cons p rest =>
      rw [mapIter_next_cons iter p rest hit] at hres
      rcases p with ⟨offset_group, next_trie⟩
      simp at hres
      have hkeys' : KeysUniq (ng.entries ++ (offset_group, next_trie) :: rest) := by
        simpa [hit] using hkeys
      have hku_rest : ∀ y ∈ rest, KU y.2.val := by
        intro y hy
        exact hku y (by rw [hit]; exact List.mem_cons_of_mem _ hy)
      have finish_keep : ∀ (q : OGT × ArcTrie) (changed1 : Bool) (ng1 : NextGroups)
          (old : Option ArcTrie),
          EntryPresNoNested offsets (offset_group, next_trie) q →
          indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng q.1 q.2
            = Result.ok (old, ng1) →
          loop { entries := rest } changed1 ng1 = Result.ok res →
          ∃ kept, KeptRel offsets ((offset_group, next_trie) :: rest) kept ∧
            res.2.entries = ng.entries ++ kept := by
        intro q changed1 ng1 old hq hins hrec
        have hno : ∀ p0 ∈ ng.entries, ¬ KeyEq q.1 p0.1 := by
          intro p0 hp0 hkeq
          have hcross := keysUniq_append_cross hkeys' p0 hp0 (offset_group, next_trie)
            List.mem_cons_self
          have hqg : q.1 = offset_group := hq.1
          rw [hqg] at hkeq
          exact hcross.2 hkeq
        have hlook : lookupKV q.1 ng.entries = none :=
          (lookupKV_eq_none_iff q.1 ng.entries).mpr hno
        have hinsEq : AutomataBuilder.IndexMapSpecs.insertEq keyEqB q.1 q.2 ng.entries
            = (none, ng.entries ++ [(q.1, q.2)]) := by
          rcases insertEq_keyEqB_spec ng.entries q.1 q.2 with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook2, hi⟩
          · exact hi
          · rw [hlook] at hlook2; simp at hlook2
        rw [indexmap_insert_ogt, hinsEq] at hins
        simp only [Result.ok.injEq, Prod.mk.injEq] at hins
        obtain ⟨-, hng1⟩ := hins
        have hng1e : ng1.entries = ng.entries ++ [(q.1, q.2)] := by
          rw [← hng1]
        have hkeys_rest : KeysUniq (ng1.entries ++ rest) := by
          have hmap : (ng1.entries ++ rest).map Prod.fst =
              (ng.entries ++ (offset_group, next_trie) :: rest).map Prod.fst := by
            rw [hng1e]
            simp only [List.map_append, List.map_cons, List.map_nil, hq.1]
            simp [List.append_assoc]
          exact keysUniq_congr_keys hmap.symm hkeys'
        have hpost := hloop { entries := rest } changed1 ng1 res hrec KU hher hku_rest hkeys_rest
        obtain ⟨kept, hrel, hentries⟩ := hpost
        refine ⟨q :: kept, KeptRel.keep hq hrel, ?_⟩
        rw [hentries, hng1e]
        simp [List.append_assoc]
      have finish_skip : OffsetStripped offsets offset_group.offset →
          loop { entries := rest } true ng = Result.ok res →
          ∃ kept, KeptRel offsets ((offset_group, next_trie) :: rest) kept ∧
            res.2.entries = ng.entries ++ kept := by
        intro hst hrec
        have hkeys_rest : KeysUniq (ng.entries ++ rest) := by
          apply keysUniq_drop_append (p := (offset_group, next_trie))
          exact hkeys'
        have hpost := hloop { entries := rest } true ng res hrec KU hher hku_rest hkeys_rest
        obtain ⟨kept, hrel, hentries⟩ := hpost
        exact ⟨kept, KeptRel.skip hst hrel, hentries⟩
      have finish_after_main : ∀ (o1 : Option Trie),
          main next_trie.val = Result.ok o1 →
          (match o1 with
            | none => do
              let ogt ← automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone offset_group
              let a ←
                alloc.sync.Arc.Insts.CoreCloneClone.clone alloc.alloc.Global.Insts.CoreAllocAllocatorClone next_trie
              let (_, next_groups1) ←
                indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng ogt a
              loop { entries := rest } changed next_groups1
            | some new_trie => do
              let ogt ← automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone offset_group
              let a ← alloc.sync.Arc.new new_trie
              let (_, next_groups1) ←
                indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng ogt a
              loop { entries := rest } true next_groups1) = Result.ok res →
          ∃ kept, KeptRel offsets ((offset_group, next_trie) :: rest) kept ∧
            res.2.entries = ng.entries ++ kept := by
        intro o1 hmainRec hstep
        cases o1 with
        | none =>
          simp at hstep
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok,
            uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          exact finish_keep (offset_group, next_trie) changed ng1 old
            ⟨rfl, fun P r _ hr => hr⟩ hins hrec
        | some new_trie =>
          simp at hstep
          have hmainPost := hmain next_trie.val (some new_trie) hmainRec KU hher
            (hku (offset_group, next_trie) (by rw [hit]; exact List.mem_cons_self))
          have hq : EntryPresNoNested offsets (offset_group, next_trie)
              (offset_group, ({ val := new_trie } : ArcTrie)) := by
            refine ⟨rfl, ?_⟩
            intro P r hav hr
            exact hmainPost P r hav hr
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.new, Aeneas.Std.bind_ok, uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          exact finish_keep (offset_group, ({ val := new_trie } : ArcTrie)) true ng1 old
            hq hins hrec
      cases hoff : offset_group.offset with
      | none =>
        simp only [hoff] at hres
        obtain ⟨mtpt, hd, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global next_trie
            = Result.ok next_trie.val := rfl
        rw [hdl] at hd
        have hmt : mtpt = next_trie.val := (Result.ok_injective hd).symm
        subst mtpt
        obtain ⟨o1, hmainRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        exact finish_after_main o1 hmainRec hres
      | some offset =>
        simp only [hoff] at hres
        obtain ⟨b, hcontains, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        have hbiff : b = true ↔ offset ∈ offsets.elems :=
          (btreeSet_contains_i64 offsets offset b).mp hcontains
        cases b with
        | true =>
          have hmem : offset ∈ offsets.elems := hbiff.mp rfl
          have hst : OffsetStripped offsets offset_group.offset :=
            ⟨offset, hoff, hmem⟩
          simp only [Bool.true_eq_false, if_false, ite_true] at hres
          -- `if true = true` reduces to the then branch
          exact finish_skip hst (by simpa using hres)
        | false =>
          simp only [Bool.false_eq_true, if_false] at hres
          obtain ⟨mtpt, hd, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global next_trie
              = Result.ok next_trie.val := rfl
          rw [hdl] at hd
          have hmt : mtpt = next_trie.val := (Result.ok_injective hd).symm
          subst mtpt
          obtain ⟨o1, hmainRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
          exact finish_after_main o1 hmainRec hres
  · intro loop hloop self res hres KU hher hku
    simp only [] at hres
    simp only [indexmap.map.IndexMap.len,
      indexmap.map.IndexMapKVRandomState.with_capacity,
      indexmap.map.IndexMap.iter, Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨lres, hloopRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    rcases lres with ⟨changed, ng1⟩
    simp at hres
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hres
      have hr := Result.ok_injective hres
      subst res
      trivial
    | true =>
      simp only [reduceIte] at hres
      have hher_self := hher self hku
      have hloopRec' : loop { entries := self.next_groups.entries } false { entries := [] }
          = Result.ok (true, ng1) := by
        simpa using hloopRec
      have hpostLoop := hloop { entries := self.next_groups.entries } false { entries := [] }
        (true, ng1) hloopRec' KU hher
        (fun p hp => hher_self.2 p hp)
        (by simpa using hher_self.1)
      obtain ⟨kept, hrel, hentries⟩ := hpostLoop
      have hng1kept : ng1.entries = kept := by
        simpa using hentries
      rw [indexSet_clone_id] at hres
      simp only [Aeneas.Std.bind_ok] at hres
      have hr := Result.ok_injective hres
      subst res
      intro P q hav hr
      cases hr with
      | here hm => exact ReachEq.here hm
      | next hmem hsat hrec =>
        rename_i g gs k a
        have hsat_off : k.offset = g.offset := sat_true_offset_eq hsat
        have hkavoid : GroupAvoids offsets k := by
          intro hst
          rw [hsat_off] at hst
          exact hav g List.mem_cons_self hst
        obtain ⟨qentry, hqmem, hqpres⟩ := keptRel_mem hrel hmem hkavoid
        have hsat' : sat qentry.1 g = Result.ok true := by
          rw [hqpres.1]
          exact hsat
        have hrec' : ReachEq qentry.2.val gs q := by
          apply hqpres.2 gs q
          · intro x hx
            exact hav x (List.mem_cons_of_mem _ hx)
          · exact hrec
        exact ReachEq.next (by simpa [hng1kept] using hqmem) hsat' hrec'

theorem without_nested_reach_ok (self : Trie) (offsets : SetI64) (newt : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
      self offsets = Result.ok (some newt))
    (KU : Trie → Prop)
    (hKU : ∀ t, KU t → KeysUniq t.next_groups.entries ∧
      ∀ p ∈ t.next_groups.entries, KU p.2.val)
    (hself : KU self) :
    ∀ (P : List OGT) (q : MTP),
      (∀ g ∈ P, GroupAvoids offsets g) →
      ReachEq self P q → ReachEq newt P q := by
  have hm := without_nested_motive offsets self (some newt) h KU hKU hself
  exact hm

end

end AutomataBuilder.TrieOpsSpecs
