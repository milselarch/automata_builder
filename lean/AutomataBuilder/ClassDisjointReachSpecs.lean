/-
**Reachability with exact keys** — ledger step (2) for the `ClassDisjoint` argument.

`InsertProductReachSpecs.ReachEq` records only `sat k g = ok true` at each traversed key `k`,
which is too weak to compose with a pushed combo group `og` when keys can carry extra terms.  The
relation `ReachKeyEq` below records the stronger fact that the traversed key is `KeyEq`-equal to
the query group (so swapping the query group for any `sat`-compatible one is exact).

`insert_product` establishes `ReachKeyEq` for the inserted product (no `KeyNodup` hypothesis) and
preserves it for every product stored before; hence every insertion chain / guarded extension loop
carries `ReachKeyOK`.
-/
import AutomataBuilder.ClassDisjointSpecs
import AutomataBuilder.ExclusionTrieAllKUSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ClassDisjointReachSpecs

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
abbrev InsInst :=
  automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie

abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev ResErr := core.result.Result Unit Err
abbrev BSetMTS := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeState alloc.alloc.Global
abbrev SetIter := indexmap.set.iter.Iter MTP
abbrev BSIter := alloc.collections.btree.set.Iter automata.terms_multitape.MultiTapeState
abbrev VecIndexSet := alloc.vec.into_iter.IntoIter (indexmap.set.IndexSet MTP std.hash.random.RandomState)
abbrev ZipIter := core.iter.adapters.zip.Zip (core.slice.iter.Iter MTP) VecIndexSet
abbrev Loop3 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
abbrev Loop2 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
abbrev Loop1 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
abbrev Call :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write

open AutomataBuilder.LoadProductsContentsSpecs (StoredIn MemEq insertSet_total insertSet_spec)
open AutomataBuilder.TrieOpsSpecs (KeyEq keyEq_refl keyEq_symm keyEq_trans)
open AutomataBuilder.InsertProductContentsSpecs (mem_set_imp)

/-! ## §1 `ReachKeyEq` -/

inductive ReachKeyEq : Trie → List OGT → MTP → Prop where
  | here {t : Trie} {gp : List OGT} {mp : MTP} (h : MemEq mp t.end_products.elems) :
      ReachKeyEq t gp mp
  | next {t : Trie} {g : OGT} {gs : List OGT} {k : OGT} {mp : MTP} {a : ArcTrie}
      (hmem : (k, a) ∈ t.next_groups.entries)
      (hkey : KeyEq k g) (hrec : ReachKeyEq a.val gs mp) :
      ReachKeyEq t (g :: gs) mp

theorem reachKeyEq_nil {t : Trie} {mp : MTP} :
    ReachKeyEq t [] mp ↔ MemEq mp t.end_products.elems := by
  constructor
  · intro h; cases h with | here h => exact h
  · intro h; exact ReachKeyEq.here h

theorem reachKeyEq_cons {t : Trie} {g : OGT} {gs : List OGT} {mp : MTP} :
    ReachKeyEq t (g :: gs) mp ↔
      MemEq mp t.end_products.elems ∨
        ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ t.next_groups.entries ∧
          KeyEq k g ∧ ReachKeyEq a.val gs mp := by
  constructor
  · intro h
    cases h with
    | here h => exact Or.inl h
    | next hmem hsat hrec => exact Or.inr ⟨_, _, hmem, hsat, hrec⟩
  · rintro (h | ⟨k, a, hmem, hkey, hrec⟩)
    · exact ReachKeyEq.here h
    · exact ReachKeyEq.next hmem hkey hrec

theorem mem_set_of_mem_ne_getElem? {α : Type _} :
    ∀ (l : List α) (i : Nat) (q x p0 : α),
      l[i]? = some p0 → x ∈ l → x ≠ p0 → x ∈ l.set i q
  | [], _, _, _, _, h, _, _ => by cases h
  | a :: t, 0, q, x, p0, hget, hmem, hne => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact absurd rfl hne
      · simp only [List.set_cons_zero]
        exact List.mem_cons_of_mem _ hmem
  | a :: t, i + 1, q, x, p0, hget, hmem, hne => by
      simp only [List.getElem?_cons_succ] at hget
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp only [List.set_cons_succ]
        exact List.mem_cons_self ..
      · simp only [List.set_cons_succ]
        exact List.mem_cons_of_mem _
          (mem_set_of_mem_ne_getElem? t i q x p0 hget hmem hne)

/-! ## §2 Preservation of old stored products -/

/-- **The descent preserves `ReachKeyEq` of every old stored product.** -/
theorem reachkey_insert_group_path (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (product : MTP), gp.val.length = n →
      ∀ (r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path self gp product
          = Result.ok r →
        ∀ (P : List OGT) (mp : MTP), ReachKeyEq self P mp → ReachKeyEq r P mp := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp product hlen r hr P mp hm
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.eq_1] at hr
    cases hgp : gp.val with
    | nil =>
      rw [AutomataBuilder.TrieExternalsSpecs.splitFirst_nil gp hgp] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      obtain ⟨b, i, hi⟩ := insertSet_total self.end_products product
      rw [hi, Aeneas.Std.bind_ok] at hr
      change (Result.ok (⟨self.offset, i, self.next_groups⟩ : Trie)) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      cases P with
      | nil =>
        rw [reachKeyEq_nil] at hm ⊢
        exact (insertSet_spec
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
          (fun x y => AutomataBuilder.ProductWritesSpecs.mtp_eq_total x y)
          (fun x y => rfl) self.end_products product b i hi).2.2.2 mp hm
      | cons g gs =>
        rw [reachKeyEq_cons] at hm ⊢
        rcases hm with h | ⟨k, a, hmem, hkey, hrec⟩
        · exact Or.inl ((insertSet_spec
            automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (fun x y => AutomataBuilder.ProductWritesSpecs.mtp_eq_total x y)
            (fun x y => rfl) self.end_products product b i hi).2.2.2 mp h)
        · exact Or.inr ⟨k, a, hmem, hkey, hrec⟩
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        AutomataBuilder.TrieExternalsSpecs.splitFirst_cons_val gp head rest hgp
      rw [hsplit] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      change (do
        let ogt ←
          automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone head
        let (e, entry_back) ←
          indexmap.map.IndexMap.entry HashOGT EqOGT Hasher
            (automata.multi_tape_product_trie.MultiTapeProductTrie.next_groups self) ogt
        let (next_trie, or_insert_with_back) ←
          indexmap.map.core.entry.Entry.or_insert_with InsInst e head
        let (mtpt, make_mut_back) ←
          alloc.sync.Arc.make_mut
            (core.clone.CloneToUninit.Blanket
              automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone)
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone next_trie
        let mtpt1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path mtpt ng product
        Result.ok (automata.multi_tape_product_trie.MultiTapeProductTrie.mk
          (automata.multi_tape_product_trie.MultiTapeProductTrie.offset self)
          (automata.multi_tape_product_trie.MultiTapeProductTrie.end_products self)
          (entry_back (or_insert_with_back (make_mut_back mtpt1))))) = Result.ok r at hr
      rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id head,
        Aeneas.Std.bind_ok] at hr
      have hlt : ng.val.length < n := by
        rw [hngval]; rw [hgp] at hlen; simp at hlen; omega
      rcases AutomataBuilder.ExclusionTrieAllKUSpecs.entry_ogt_idx_key
          self.next_groups head with
        ⟨ve, hent, hveE, hveK, -⟩ | ⟨oe, hent, hoeE, hoeK, hoeIdx, k₀, hgetE, hk₀⟩
      · -- vacant: a fresh node is appended
        rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.or_insert_with_vacant InsInst ve head
          ({ val := (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) } : ArcTrie)
          (AutomataBuilder.InsertProductContentsSpecs.insClosure_val head),
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec1⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl
        rw [hrec1, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hpres : ∀ (P : List OGT) (q : MTP),
            ReachKeyEq self P q →
              ReachKeyEq (⟨self.offset, self.end_products,
                ({ entries := ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))] } :
                  NextGroups)⟩ : Trie) P q := by
          intro P q hq
          have hentries : self.next_groups.entries = ve.entries := hveE.symm
          cases P with
          | nil =>
            rw [reachKeyEq_nil] at hq ⊢
            exact hq
          | cons g gs =>
            rw [reachKeyEq_cons] at hq ⊢
            rcases hq with h | ⟨k, a, hmem, hkey, hrec⟩
            · exact Or.inl h
            · refine Or.inr ⟨k, a, ?_, hkey, hrec⟩
              rw [hentries] at hmem
              change (k, a) ∈ ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))]
              rw [List.mem_append]
              exact Or.inl hmem
        simpa [indexmap.map.IndexMap._entryBack] using hpres P mp hm
      · -- occupied: the child at `oe.idx` is rewritten; its key is `KeyEq` the query key
        rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.or_insert_with_occupied InsInst oe head,
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec1⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length oe.value.val ng product rfl
        rw [hrec1, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hpres : ∀ (P : List OGT) (q : MTP),
            ReachKeyEq self P q →
              ReachKeyEq (⟨self.offset, self.end_products,
                ({ entries := oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) } :
                  NextGroups)⟩ : Trie) P q := by
          intro P q hq
          have hentries : self.next_groups.entries = oe.entries := hoeE.symm
          cases P with
          | nil =>
            rw [reachKeyEq_nil] at hq ⊢
            exact hq
          | cons g gs =>
            rw [reachKeyEq_cons] at hq ⊢
            rcases hq with h | ⟨k, a, hmem, hkey, hrec⟩
            · exact Or.inl h
            · rw [hentries] at hmem
              by_cases heq : (k, a) = (k₀, oe.value)
              · have hk : k = k₀ := (Prod.mk.inj heq).1
                have ha : a = oe.value := (Prod.mk.inj heq).2
                subst hk; subst ha
                have hkeyNew : KeyEq oe.key g := by
                  rw [hoeK]
                  exact keyEq_trans hk₀ hkey
                have hchild : ReachKeyEq mtpt1 gs q :=
                  ih ng.val.length hlt oe.value.val ng product rfl mtpt1 hrec1 gs q hrec
                have hoeIdx' : oe.idx < oe.entries.length := by rw [hoeE]; exact hoeIdx
                refine Or.inr ⟨oe.key, ({ val := mtpt1 } : ArcTrie), ?_, hkeyNew, hchild⟩
                exact AutomataBuilder.InsertProductReachSpecs.mem_set_self_of_lt
                  oe.entries oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) hoeIdx'
              · refine Or.inr ⟨k, a, ?_, hkey, hrec⟩
                exact mem_set_of_mem_ne_getElem? oe.entries oe.idx
                  (oe.key, ({ val := mtpt1 } : ArcTrie)) (k, a) (k₀, oe.value) hgetE hmem heq
        simpa [indexmap.map.IndexMap._entryBack] using hpres P mp hm

/-! ## §3 The inserted product is reachable along its own group path -/

theorem reachkey_insert_group_path_self (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (product : MTP), gp.val.length = n →
      ∀ (r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path self gp product
          = Result.ok r →
        ReachKeyEq r gp.val product := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp product hlen r hr
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.eq_1] at hr
    cases hgp : gp.val with
    | nil =>
      rw [AutomataBuilder.TrieExternalsSpecs.splitFirst_nil gp hgp] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      obtain ⟨b, i, hi⟩ := insertSet_total self.end_products product
      rw [hi, Aeneas.Std.bind_ok] at hr
      change (Result.ok (⟨self.offset, i, self.next_groups⟩ : Trie)) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      exact ReachKeyEq.here (insertSet_spec
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
        (fun x y => AutomataBuilder.ProductWritesSpecs.mtp_eq_total x y)
        (fun x y => rfl) self.end_products product b i hi).2.2.1
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        AutomataBuilder.TrieExternalsSpecs.splitFirst_cons_val gp head rest hgp
      rw [hsplit] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      change (do
        let ogt ←
          automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone head
        let (e, entry_back) ←
          indexmap.map.IndexMap.entry HashOGT EqOGT Hasher
            (automata.multi_tape_product_trie.MultiTapeProductTrie.next_groups self) ogt
        let (next_trie, or_insert_with_back) ←
          indexmap.map.core.entry.Entry.or_insert_with InsInst e head
        let (mtpt, make_mut_back) ←
          alloc.sync.Arc.make_mut
            (core.clone.CloneToUninit.Blanket
              automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone)
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone next_trie
        let mtpt1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path mtpt ng product
        Result.ok (automata.multi_tape_product_trie.MultiTapeProductTrie.mk
          (automata.multi_tape_product_trie.MultiTapeProductTrie.offset self)
          (automata.multi_tape_product_trie.MultiTapeProductTrie.end_products self)
          (entry_back (or_insert_with_back (make_mut_back mtpt1))))) = Result.ok r at hr
      rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id head,
        Aeneas.Std.bind_ok] at hr
      have hlt : ng.val.length < n := by
        rw [hngval]; rw [hgp] at hlen; simp at hlen; omega
      have hnodupRest : ∀ g ∈ ng.val, True := fun _ _ => trivial
      rcases AutomataBuilder.ExclusionTrieAllKUSpecs.entry_ogt_idx_key
          self.next_groups head with
        ⟨ve, hent, hveE, hveK, -⟩ | ⟨oe, hent, hoeE, hoeK, hoeIdx, k₀, hgetE, hk₀⟩
      · rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.or_insert_with_vacant InsInst ve head
          ({ val := (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) } : ArcTrie)
          (AutomataBuilder.InsertProductContentsSpecs.insClosure_val head),
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec1⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl
        rw [hrec1, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hchild : ReachKeyEq mtpt1 ng.val product :=
          ih ng.val.length hlt (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl mtpt1 hrec1
        have hmem : (ve.key, ({ val := mtpt1 } : ArcTrie)) ∈
            ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))] :=
          List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hgoal : ReachKeyEq (⟨self.offset, self.end_products,
            ({ entries := ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))] } :
              NextGroups)⟩ : Trie) (head :: ng.val) product := by
          refine ReachKeyEq.next (g := head) (k := ve.key) (a := ({ val := mtpt1 } : ArcTrie))
            ?_ ?_ hchild
          · simpa [indexmap.map.IndexMap._entryBack] using hmem
          · rw [hveK]
            exact keyEq_refl head
        rw [← hngval]
        simpa [indexmap.map.IndexMap._entryBack] using hgoal
      · rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.or_insert_with_occupied InsInst oe head,
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec1⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length oe.value.val ng product rfl
        rw [hrec1, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hchild : ReachKeyEq mtpt1 ng.val product :=
          ih ng.val.length hlt oe.value.val ng product rfl mtpt1 hrec1
        have hoeIdx' : oe.idx < oe.entries.length := by
          rw [hoeE]; exact hoeIdx
        have hmem : (oe.key, ({ val := mtpt1 } : ArcTrie)) ∈
            oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) :=
          AutomataBuilder.InsertProductReachSpecs.mem_set_self_of_lt
            oe.entries oe.idx _ hoeIdx'
        have hgoal : ReachKeyEq (⟨self.offset, self.end_products,
            ({ entries := oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) } :
              NextGroups)⟩ : Trie) (head :: ng.val) product := by
          refine ReachKeyEq.next (g := head) (k := oe.key) (a := ({ val := mtpt1 } : ArcTrie))
            ?_ ?_ hchild
          · simpa [indexmap.map.IndexMap._entryBack] using hmem
          · rw [hoeK]
            exact keyEq_refl head
        rw [← hngval]
        simpa [indexmap.map.IndexMap._entryBack] using hgoal

theorem insert_product_reachkey (self : Trie) (product : MTP) (r : Trie)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r) :
    ∃ gp : alloc.vec.Vec OGT,
      automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
        = Result.ok gp ∧ ReachKeyEq r gp.val product := by
  obtain ⟨gp, hgp⟩ := AutomataBuilder.InsertProductTotalSpecs.create_group_path_total
    (alloc.vec.Vec.deref product._terms)
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  have hgp' : automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
      = Result.ok gp := by
    unfold automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product
    exact hgp
  rw [hgp', Aeneas.Std.bind_ok] at hr
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id product,
    Aeneas.Std.bind_ok] at hr
  have hlen : (alloc.vec.Vec.deref gp).val.length = gp.val.length := by
    simp [alloc.vec.Vec.deref]
  refine ⟨gp, hgp', ?_⟩
  have h := reachkey_insert_group_path_self gp.val.length self (alloc.vec.Vec.deref gp) product
    hlen r hr
  simpa [alloc.vec.Vec.deref] using h

theorem insert_product_preserves_reachKeyEq (self : Trie) (product : MTP) (r : Trie)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r) :
    ∀ (P : List OGT) (mp : MTP), ReachKeyEq self P mp → ReachKeyEq r P mp := by
  obtain ⟨gp, hgp⟩ := AutomataBuilder.InsertProductTotalSpecs.create_group_path_total
    (alloc.vec.Vec.deref product._terms)
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  have hgp' : automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
      = Result.ok gp := by
    unfold automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product
    exact hgp
  rw [hgp', Aeneas.Std.bind_ok] at hr
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id product,
    Aeneas.Std.bind_ok] at hr
  have hlen : (alloc.vec.Vec.deref gp).val.length = gp.val.length := by
    simp [alloc.vec.Vec.deref]
  intro P mp hm
  have h := reachkey_insert_group_path gp.val.length self (alloc.vec.Vec.deref gp) product
    hlen r hr P mp hm
  simpa [alloc.vec.Vec.deref] using h

/-! ## §4 The guarded extension pass carries `ReachKeyOK` -/

/-- Every stored product is reachable along its own `group_path_from_product`, with `KeyEq`-exact
keys at each step. -/
def ReachKeyOK (t : Trie) : Prop :=
  ∀ mp : MTP, StoredIn t mp →
    ∃ gp : alloc.vec.Vec OGT,
      automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product mp
        = Result.ok gp ∧ ReachKeyEq t gp.val mp

theorem reachKeyOK_empty (o : Option Std.I64) : ReachKeyOK (⟨o, ⟨[]⟩, ⟨[]⟩⟩ : Trie) := by
  intro mp hm
  cases hm with
  | here h => simp at h
  | next hmem _ => simp at hmem

theorem insertExtWrite_reachKeyOK (self : MTB) (epw : PWM) (trie : Trie) (e : MTP)
    (w : automata.terms_multitape.MultiTapeState) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      ReachKeyOK trie → ReachKeyOK trie' := by
  intro r epw' trie' h hok
  rw [show Call self epw trie e w = (do
      let mtp ← automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone e
      let (insert_res, epw1) ←
        automata.product_writes_map.ProductWritesMap.insert epw mtp w
      match insert_res with
      | core.result.Result.Ok _ =>
        let trie1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product trie e
        Result.ok (core.result.Result.Ok (), epw1, trie1)
      | core.result.Result.Err err =>
        let pwe ←
          automata.product_writes_map.ProductWritesError.Insts.CoreCloneClone.clone err
        match pwe with
        | automata.product_writes_map.ProductWritesError.ConflictingOutput product _ _ _ _ =>
          let writing_transitions ←
            indexmap.map.IndexMapKVRandomState.new
              automata.multi_tape_transition.MultiTapeTransition
              (alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
          let iter ←
            automata.multi_tape_transition.MultiTapeTransitionsGroup.iter_transitions
              self.transitions_group
          let writing_transitions1 ←
            automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write_loop
              iter self.prod_to_state_map product writing_transitions
          Result.ok (core.result.Result.Err
            (automata.multi_tape_builder.CompileTapesError.ExtendedProductOutputConflict
              writing_transitions1 err), epw1, trie)
        | automata.product_writes_map.ProductWritesError.Frozen =>
          let cte ←
            automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromProductWritesError.from
              err
          Result.ok (core.result.Result.Err cte, epw1, trie)
        | automata.product_writes_map.ProductWritesError.MissingProduct _ =>
          let cte ←
            automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromProductWritesError.from
              err
          Result.ok (core.result.Result.Err cte, epw1, trie)) from rfl] at h
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id e, Aeneas.Std.bind_ok] at h
  obtain ⟨ins, epw1, hins, h⟩ :=
    AutomataBuilder.InsertExtendedProductsSpecs.bind_uncurry_eq_ok h
  cases ins with
  | Ok u =>
    obtain ⟨trie1, htrie1, hfin⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, -, rfl⟩ := hfin
    intro mp hm
    rcases AutomataBuilder.InsertProductContentsSpecs.storedIn_insert_product trie e trie1
        htrie1 mp hm with rfl | hold
    · exact insert_product_reachkey trie mp trie1 htrie1
    · obtain ⟨gp, hgp, hr⟩ := hok mp hold
      exact ⟨gp, hgp, insert_product_preserves_reachKeyEq trie e trie1 htrie1 gp.val mp hr⟩
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hok
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hok
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hok

theorem loop3_reachKeyOK (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List automata.terms_multitape.MultiTapeState), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        ReachKeyOK trie → ReachKeyOK trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hok
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
      (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [AutomataBuilder.InsertExtendedProductsSpecs.bsNext_nil,
        Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hok
    | cons w ws =>
      rw [AutomataBuilder.InsertExtendedProductsSpecs.bsNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : ws.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hok1 : ReachKeyOK trie1 := insertExtWrite_reachKeyOK self epw trie e w r epw1 trie1 hcall hok
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 failure epw' trie' f h hok1
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 (some err) epw' trie' f h hok1
      · exact ih ws.length hlen' ws le_rfl epw trie failure epw' trie' f h hok

theorem loop2_reachKeyOK (self : MTB) (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        ReachKeyOK trie → ReachKeyOK trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hok
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
      (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [AutomataBuilder.InsertExtendedProductsSpecs.setNext_nil,
        Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hok
    | cons e es' =>
      rw [AutomataBuilder.InsertExtendedProductsSpecs.setNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : es'.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨bsit, hbiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hbs : bsit = (⟨writes.elems⟩ : BSIter) := by
          rw [AutomataBuilder.InsertExtendedProductsSpecs.btreeIter_eq] at hbiter
          exact (Result.ok_injective hbiter).symm
        subst hbs
        obtain ⟨p, hloop3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p
        have hok1 : ReachKeyOK trie1 :=
          loop3_reachKeyOK self e writes.elems.length writes.elems le_rfl
            epw trie failure epw1 trie1 failure1 hloop3 hok
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 epw' trie' f h hok1
      · exact ih es'.length hlen' es' le_rfl epw trie failure epw' trie' f h hok

theorem loop1_reachKeyOK (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × indexmap.set.IndexSet MTP std.hash.random.RandomState))
      (z : ZipIter),
      AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        ReachKeyOK trie → ReachKeyOK trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure epw' trie' f h hok
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1]
      at h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
    cases zs with
    | nil =>
      cases hf : AutomataBuilder.LoopSpecs.remaining z.fst with
      | nil =>
        have hge : ¬ z.fst.i < z.fst.slice.len := by
          intro hlt
          have hpos := AutomataBuilder.LoopSpecs.remaining_length_pos z.fst hlt
          rw [hf] at hpos
          simp at hpos
        have hfnext0 : core.slice.iter.IteratorSliceIter.next z.fst
            = Result.ok (none, z.fst) := by
          unfold core.slice.iter.IteratorSliceIter.next
          rw [dite_eq_right hge]
        simp only [hfnext0, Aeneas.Std.bind_ok, uncurry_apply_pair,
          Aeneas.Std.bind_ok] at h
        change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hok
      | cons q qs =>
        have hs : z.snd.val = [] := by
          unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining at hzs
          rw [hf] at hzs
          cases hs' : z.snd.val with
          | nil => rfl
          | cons r rs => rw [hs'] at hzs; simp at hzs
        obtain ⟨fst', hfnext, -⟩ :=
          AutomataBuilder.InsertExtendedProductsSpecs.sliceNext_cons z.fst q qs hf
        have hsnext : alloc.vec.into_iter.IteratorIntoIter.next z.snd
            = Result.ok (none, z.snd) :=
          AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil z.snd hs
        simp only [hfnext, Aeneas.Std.bind_ok, uncurry_apply_pair, hsnext,
          Aeneas.Std.bind_ok, uncurry_apply_pair, Aeneas.Std.bind_ok] at h
        change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hok
    | cons q zs' =>
      obtain ⟨p, e⟩ := q
      obtain ⟨xs, ys, hf, hs, hrest⟩ :=
        AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining_cons hzs
      obtain ⟨fst', hfnext, hfrem⟩ :=
        AutomataBuilder.InsertExtendedProductsSpecs.sliceNext_cons z.fst p xs hf
      obtain ⟨snd', hsnext, hsval⟩ :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons z.snd e ys hs
      simp only [hfnext, Aeneas.Std.bind_ok, uncurry_apply_pair, hsnext,
        Aeneas.Std.bind_ok, uncurry_apply_pair, Aeneas.Std.bind_ok] at h
      have hlen' : zs'.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨writes, hwr, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨siter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hsiter : siter = (⟨e.elems⟩ : SetIter) := by
          rw [AutomataBuilder.InsertExtendedProductsSpecs.indexSetIter_eq] at hiter
          exact (Result.ok_injective hiter).symm
        subst hsiter
        obtain ⟨p2, hloop2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p2
        have hok1 : ReachKeyOK trie1 :=
          loop2_reachKeyOK self writes e.elems.length e.elems le_rfl
            epw trie failure epw1 trie1 failure1 hloop2 hok
        exact ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining; rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw1 trie1 failure1 epw' trie' f h hok1
      · exact ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining; rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw trie failure epw' trie' f h hok

/-- **`_insert_extended_products` preserves `ReachKeyOK`.** -/
theorem insertExtendedProducts_reachKeyOK
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec
      (indexmap.set.IndexSet MTP std.hash.random.RandomState))
    (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie'))
    (hok : ReachKeyOK trie0) :
    ReachKeyOK trie' := by
  rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products.eq_1] at h
  obtain ⟨i, hi, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hi' : i = (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) :=
    (Result.ok_injective hi).symm
  rw [hi'] at h
  obtain ⟨ii, hii, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hii' : ii = exts := by
    rw [show alloc.vec.IntoIteratorVec.into_iter exts = Result.ok exts from rfl] at hii
    exact (Result.ok_injective hii).symm
  rw [hii'] at h
  obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hiter' : iter
      = (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
    have hztd : core.iter.traits.iterator.Iterator.zip.trait_default
        (core.iter.traits.iterator.IteratorSliceIter MTP)
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.iter.traits.iterator.IteratorVecIntoIter
            (indexmap.set.IndexSet MTP std.hash.random.RandomState)))
        (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) exts
        = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
      simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter]
      change Aeneas.Std.bind (Result.ok exts) (fun b =>
          Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), b⟩ : ZipIter))
        = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter)
      rw [Aeneas.Std.bind_ok]
    rw [hztd] at hiter
    exact (Result.ok_injective hiter).symm
  rw [hiter'] at h
  obtain ⟨p, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨epw1, trie1, failure⟩ := p
  have hzr : AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter)
      = List.zip products.val exts.val := by
    unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining
    rw [show AutomataBuilder.LoopSpecs.remaining
        (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) = products.val from by
      unfold AutomataBuilder.LoopSpecs.remaining
      simp]
  have hok1 : ReachKeyOK trie1 := loop1_reachKeyOK self pwm
    (List.zip products.val exts.val).length
    (List.zip products.val exts.val)
    (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter)
    hzr le_rfl epw0 trie0 none epw1 trie1 failure hloop hok
  cases failure with
  | none =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact hok1
  | some err =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact hok1

/-- **`pre` from the extension pass satisfies `ReachKeyOK`.** -/
theorem pre_reachKeyOK
    (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec (indexmap.set.IndexSet MTP std.hash.random.RandomState))
    (pwm pwm0 epw : PWM) (pre0 pre : Trie)
    (hspawn : automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
      = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0
        = Result.ok (core.result.Result.Ok (), epw, pre)) :
    ReachKeyOK pre := by
  have hroot : pre0 = (⟨none, ⟨[]⟩, ⟨[]⟩⟩ : Trie) := by
    have hs := automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
    rw [AutomataBuilder.InsertProductLoopSpecs.spawn_root_val] at hspawn
    exact (Result.ok_injective hspawn).symm
  subst hroot
  exact insertExtendedProducts_reachKeyOK self products exts pwm pwm0 _ _
    epw pre hpass (reachKeyOK_empty none)

end

end AutomataBuilder.ClassDisjointReachSpecs
