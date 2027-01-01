/-
**`AllKU` for the actual exclusion trie** — item (1) of the `ClassDisjoint` ledger
(`summaries/claim2_hv_finding.md`).

`advance_exclusions_reach_ok` (`AdvanceExclusionsSpecs`) takes two side conditions on the node it
is handed:

* `AllKU self` — every node's `next_groups` binding list has `KeyEq`-unique keys (hereditarily);
* `self.end_products.elems = []` — which the call sites inside `_build_product_same_writes` get from
  their own `has_end_product = false` branch.

This module supplies the first from the construction `compile_tapes` actually performs — the
spawned root (`spawn_root`), the preexisting-products loop (`compile_tapes_loop1`), and the
extended-products pass (`_insert_extended_products`) — and records the second as
`end_products_eq_nil_of_has_end_product_false` (through `IndexSet::is_empty`'s model).

Sections:

§1 the vacant entry has no `KeyEq` key (what `_insert_group_path`'s vacant branch needs for
   `KeysUniq`), and the occupied entry's key at its index is `KeyEq` the query key (what the
   in-place rewrite needs);
§2 `_insert_group_path` and `insert_product` preserve `AllKU`, and so does any `InsertsFrom`
   chain (`compile_tapes_loop1`);
§3 `_insert_extended_products` preserves `AllKU` (its guarded write either inserts a product or
   leaves the trie alone);
§4 the headlines: `compile_tapes`' `pre` has `AllKU`, and `has_end_product = ok false` is
   `end_products.elems = []`.
-/
import AutomataBuilder.AdvanceExclusionsSpecs
import AutomataBuilder.InsertExtendedProductsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ExclusionTrieAllKUSpecs

noncomputable section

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
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev BSetMTS := alloc.collections.btree.set.BTreeSet
  automata.terms_multitape.MultiTapeState alloc.alloc.Global
abbrev SetIter := indexmap.set.iter.Iter MTP
abbrev BSIter := alloc.collections.btree.set.Iter
  automata.terms_multitape.MultiTapeState
abbrev VecIndexSet := alloc.vec.into_iter.IntoIter IndexSet
abbrev ZipIter := core.iter.adapters.zip.Zip (core.slice.iter.Iter MTP) VecIndexSet
abbrev Call := automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write
abbrev Loop3 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
abbrev Loop2 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
abbrev Loop1 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0

open AutomataBuilder.AdvanceExclusionsSpecs (AllKU NGKU allKU_iff allKU_ng allKU_mk_iff
  ngku_empty ngku_append ngku_replace)
open AutomataBuilder.InsertProductContentsSpecs (InsertsFrom insClosure_val
  or_insert_with_vacant or_insert_with_occupied makeMut_val)
open AutomataBuilder.TrieOpsSpecs (KeyEq KeysUniq keyEqB_spec keyEqB_eq_true_iff keyEq_symm keyEq_trans
  keysUniq_nil keysUniq_append_singleton)
open AutomataBuilder.InsertProductContentsSpecs (mem_set_imp)
open AutomataBuilder.InsertProductReachSpecs (entry_ogt_idx)
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_succ
  remaining_eq_nil_of_ge remaining_length_pos)

/-! ## §1 The entry scan: vacant keys and the occupied index's key -/

/-- The element at the head of `l.drop i` sits at index `i` in `l`. -/
theorem getElem?_of_drop_cons {α : Type _} :
    ∀ (l : List α) (i : Nat) (x : α) (xs : List α),
      l.drop i = x :: xs → l[i]? = some x := by
  intro l
  induction l with
  | nil => intro i x xs h; simp at h
  | cons y ys ih =>
    intro i x xs h
    cases i with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      exact h.1
    | succ j =>
      simp only [List.drop_succ_cons] at h
      simp only [List.getElem?_cons_succ]
      exact ih j x xs h

/-- **A vacant entry means no remaining key compares equal.**  `_entryOfGo` walks `all` from
position `i`; if it falls off the end, every comparison returned `false`. -/
theorem entryOfGo_vacant_not_keyEq (k : OGT) :
    ∀ (es : List (OGT × ArcTrie)) (i : Nat) (all : List (OGT × ArcTrie)),
      all.drop i = es →
      ∀ (ve : indexmap.map.core.entry.VacantEntry OGT ArcTrie),
        indexmap.map.IndexMap._entryOfGo EqOGT k all es i
          = Result.ok (.Vacant ve) →
        ∀ p ∈ es, ¬ KeyEq k p.1 := by
  intro es
  induction es with
  | nil => intro i all _ ve _ p hp; simp at hp
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro i all hdrop ve h p hp
    have hdrop' : all.drop (i + 1) = rest := by
      rw [← List.drop_drop]
      rw [hdrop]
      rfl
    simp only [indexmap.map.IndexMap._entryOfGo] at h
    obtain ⟨c, hc⟩ := AutomataBuilder.InsertProductTotalSpecs.ogtEq_total k k'
    rw [hc, Aeneas.Std.bind_ok] at h
    cases c with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro hke
        unfold KeyEq at hke
        have hke' : automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpPartialEqOffsetGroupedTerms.eq k k' = Result.ok true := hke
        rw [hc] at hke'
        simp at hke'
      · exact ih (i + 1) all hdrop' ve h p hp'
    | true =>
      simp only [if_true] at h
      simp at h

/-- **The occupied entry's key at its index is `KeyEq` the query key** (the constructor is built
from the compared head, whose comparison returned `true`). -/
theorem entryOfGo_occupied_getElem? (k : OGT) :
    ∀ (es : List (OGT × ArcTrie)) (i : Nat) (all : List (OGT × ArcTrie)),
      all.drop i = es →
      ∀ (oe : indexmap.map.core.entry.OccupiedEntry OGT ArcTrie),
        indexmap.map.IndexMap._entryOfGo EqOGT k all es i
          = Result.ok (.Occupied oe) →
        ∃ k', oe.entries[oe.idx]? = some (k', oe.value) ∧ KeyEq k k' := by
  intro es
  induction es with
  | nil =>
    intro i all _ oe h
    simp [indexmap.map.IndexMap._entryOfGo] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro i all hdrop oe h
    have hdrop' : all.drop (i + 1) = rest := by
      rw [← List.drop_drop]
      rw [hdrop]
      rfl
    simp only [indexmap.map.IndexMap._entryOfGo] at h
    obtain ⟨c, hc⟩ := AutomataBuilder.InsertProductTotalSpecs.ogtEq_total k k'
    rw [hc, Aeneas.Std.bind_ok] at h
    cases c with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      exact ih (i + 1) all hdrop' oe h
    | true =>
      simp only [if_true] at h
      simp only [Result.ok.injEq,
        indexmap.map.core.entry.Entry.Occupied.injEq] at h
      subst h
      have hget : all[i]? = some (k', v') :=
        getElem?_of_drop_cons all i (k', v') rest hdrop
      refine ⟨k', ?_, ?_⟩
      · show all[i]? = some (k', v')
        exact hget
      · unfold KeyEq
        exact hc

/-- `IndexMap::entry` at `OffsetGroupedTerms` keys, with the occupied entry's key at its index
`KeyEq` the query key. -/
theorem entry_ogt_idx_key (m : NextGroups) (k : OGT) :
    (∃ (ve : indexmap.map.core.entry.VacantEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Vacant ve, indexmap.map.IndexMap._entryBack) ∧
      ve.entries = m.entries ∧ ve.key = k ∧
      ∀ p ∈ m.entries, ¬ KeyEq k p.1) ∨
    (∃ (oe : indexmap.map.core.entry.OccupiedEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Occupied oe, indexmap.map.IndexMap._entryBack) ∧
      oe.entries = m.entries ∧ oe.key = k ∧ oe.idx < m.entries.length ∧
      ∃ k', oe.entries[oe.idx]? = some (k', oe.value) ∧ KeyEq k k') := by
  have hspec := AutomataBuilder.OverlapPropagateTotalSpecs.entryOfGo_spec EqOGT
    (fun a b => AutomataBuilder.InsertProductTotalSpecs.ogtEq_total a b) k m.entries 0 m.entries
    ⟨[], by simp⟩
  have hstep : ∀ e, indexmap.map.IndexMap._entryOf EqOGT k m.entries = Result.ok e →
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (e, indexmap.map.IndexMap._entryBack) := by
    intro e he
    unfold indexmap.map.IndexMap.entry
    rw [he, Aeneas.Std.bind_ok]
  have hgo : ∀ (e : indexmap.map.core.entry.Entry OGT ArcTrie),
      indexmap.map.IndexMap._entryOf EqOGT k m.entries = Result.ok e ↔
      indexmap.map.IndexMap._entryOfGo EqOGT k m.entries m.entries 0 = Result.ok e := by
    intro e
    simp only [indexmap.map.IndexMap._entryOf]
  rcases hspec with ⟨ve, h1, h2, h3⟩ | ⟨oe, h1, h2, h3, -⟩
  · have h1m : indexmap.map.IndexMap._entryOf EqOGT k m.entries = Result.ok (.Vacant ve) :=
      (hgo (.Vacant ve)).mpr h1
    have hno := entryOfGo_vacant_not_keyEq k m.entries 0 m.entries rfl ve h1
    exact Or.inl ⟨ve, hstep _ h1m, h2, h3, hno⟩
  · have h1m : indexmap.map.IndexMap._entryOf EqOGT k m.entries = Result.ok (.Occupied oe) :=
      (hgo (.Occupied oe)).mpr h1
    have hidx : oe.idx < m.entries.length := by
      rw [← h2]
      exact AutomataBuilder.InsertProductReachSpecs.entryOfGo_idx EqOGT
        (fun a b => AutomataBuilder.InsertProductTotalSpecs.ogtEq_total a b)
        k m.entries 0 m.entries rfl oe h1
    have hkey := entryOfGo_occupied_getElem? k m.entries 0 m.entries rfl oe h1
    exact Or.inr ⟨oe, hstep _ h1m, h2, h3, hidx, hkey⟩

/-- Replacing the key of the entry at a valid index by a `KeyEq`-equal one keeps `KeysUniq`. -/
theorem keysUniq_set {l : List (OGT × ArcTrie)} {i : Nat} {p0 q : OGT × ArcTrie}
    (hl : KeysUniq l) (hget : l[i]? = some p0) (hq : KeyEq q.1 p0.1) :
    KeysUniq (l.set i q) := by
  induction l generalizing i with
  | nil => simp at hget
  | cons hd rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero]
      rw [KeysUniq, List.pairwise_cons] at hl ⊢
      obtain ⟨hcross, hrest⟩ := hl
      refine ⟨?_, hrest⟩
      intro x hx
      have hp0x := hcross x hx
      constructor
      · intro h; exact hp0x.1 (keyEq_trans (keyEq_symm hq) h)
      · intro h; exact hp0x.2 (keyEq_trans h hq)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ]
      rw [KeysUniq, List.pairwise_cons] at hl ⊢
      obtain ⟨hcross, hrest⟩ := hl
      refine ⟨?_, ih hrest hget⟩
      intro x hx
      rcases mem_set_imp rest j q x hx with hx' | rfl
      · exact hcross x hx'
      · have hp0mem : p0 ∈ rest := List.mem_of_getElem? hget
        have hR := hcross p0 hp0mem
        constructor
        · intro h; exact hR.1 (keyEq_trans h hq)
        · intro h; exact hR.2 (keyEq_trans (keyEq_symm hq) h)

/-- `NGKU` under replacing an entry's key by a `KeyEq`-equal one. -/
theorem ngku_replace_keyEq {ng : NextGroups} {pre post : List (OGT × ArcTrie)}
    {p0 q : OGT × ArcTrie}
    (hng : NGKU ng) (hng_eq : ng.entries = pre ++ p0 :: post)
    (hq : KeyEq q.1 p0.1) (hqKU : AllKU q.2.val) :
    NGKU { entries := pre ++ q :: post } := by
  refine ⟨?_, ?_⟩
  · have h1 : KeysUniq ng.entries := hng.1
    rw [hng_eq] at h1
    -- use the list-level replacement lemma via a dummy `set`?  Direct pairwise induction:
    clear hng_eq
    induction pre with
    | nil =>
      simp only [List.nil_append] at h1 ⊢
      rw [KeysUniq, List.pairwise_cons] at h1 ⊢
      obtain ⟨hcross, htail⟩ := h1
      refine ⟨?_, htail⟩
      intro x hx
      have hp0x := hcross x hx
      constructor
      · intro h; exact hp0x.1 (keyEq_trans (keyEq_symm hq) h)
      · intro h; exact hp0x.2 (keyEq_trans h hq)
    | cons hd pre' ih =>
      simp only [List.cons_append] at h1 ⊢
      rw [KeysUniq, List.pairwise_cons] at h1 ⊢
      obtain ⟨hcross, htail⟩ := h1
      refine ⟨?_, ih htail⟩
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hcross x (List.mem_append_left _ hx')
      · rw [List.mem_cons] at hx'
        rcases hx' with rfl | hx'
        · have hp0mem : p0 ∈ pre' ++ p0 :: post :=
            List.mem_append_right _ List.mem_cons_self
          have hR := hcross p0 hp0mem
          constructor
          · intro h; exact hR.1 (keyEq_trans h hq)
          · intro h; exact hR.2 (keyEq_trans (keyEq_symm hq) h)
        · exact hcross x (List.mem_append_right _ (List.mem_cons_of_mem _ hx'))
  · intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · exact hng.2 x (by rw [hng_eq]; exact List.mem_append_left _ hx')
    · rw [List.mem_cons] at hx'
      rcases hx' with rfl | hx'
      · exact hqKU
      · have hx'' : x ∈ ng.entries := by
          rw [hng_eq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hx')
        exact hng.2 x hx''

/-! ## §2 `_insert_group_path` / `insert_product` preserve `AllKU` -/

/-- **`_insert_group_path` preserves `AllKU`** — same strong induction on the path length as
`InsertProductReachSpecs.reach_insert_group_path` / `InsertProductContentsSpecs`. -/
theorem insert_group_path_ku (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (product : MTP), gp.val.length = n →
      ∀ (r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path self gp product
          = Result.ok r →
        AllKU self → AllKU r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp product hlen r hr hku
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.eq_1] at hr
    cases hgp : gp.val with
    | nil =>
      rw [AutomataBuilder.TrieExternalsSpecs.splitFirst_nil gp hgp] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      obtain ⟨b, i, hi⟩ :=
        AutomataBuilder.LoadProductsContentsSpecs.insertSet_total self.end_products product
      rw [hi, Aeneas.Std.bind_ok] at hr
      change (Result.ok (⟨self.offset, i, self.next_groups⟩ : Trie)) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      exact (allKU_mk_iff self.offset i self.next_groups).mpr (allKU_ng.mp hku)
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
      rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id head, Aeneas.Std.bind_ok] at hr
      have hlt : ng.val.length < n := by
        rw [hngval]
        rw [hgp] at hlen
        simp at hlen
        omega
      have hselfng : NGKU self.next_groups := allKU_ng.mp hku
      rcases entry_ogt_idx_key self.next_groups head with
        ⟨ve, hent, hveE, hveK, hno⟩ |
        ⟨oe, hent, hoeE, hoeK, hoeIdx, k₀, hget₀, hkey₀⟩
      · -- vacant: fresh child under `ve.key = head`
        rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [or_insert_with_vacant InsInst ve head
          ({ val := (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) } : ArcTrie) (insClosure_val head),
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl
        rw [hrec, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hfreshKU : AllKU (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) :=
          (allKU_mk_iff head.offset ⟨[]⟩ ⟨[]⟩).mpr ngku_empty
        have hrecKU : AllKU mtpt1 :=
          ih ng.val.length hlt (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl mtpt1 hrec
            hfreshKU
        have hno'' : ∀ p ∈ self.next_groups.entries, ¬ KeyEq ve.key p.1 := by
          intro p hp
          rw [hveK]
          exact hno p hp
        have hngku : NGKU { entries := self.next_groups.entries ++
            [(ve.key, ({ val := mtpt1 } : ArcTrie))] } :=
          ngku_append hselfng hno'' hrecKU
        let ngV : NextGroups := indexmap.map.IndexMap._entryBack
            (S := std.hash.random.RandomState)
            (indexmap.map.core.entry.Entry.Vacant
              (indexmap.map.core.entry.VacantEntry.mk ve.key
                (ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))])))
        have hngV : NGKU ngV := by
          simp only [ngV, indexmap.map.IndexMap._entryBack, hveE]
          exact hngku
        have hfin : AllKU (⟨self.offset, self.end_products, ngV⟩ : Trie) :=
          (allKU_mk_iff self.offset self.end_products ngV).mpr hngV
        simpa [ngV, indexmap.map.IndexMap._entryBack] using hfin
      · -- occupied: the child at `oe.idx` is rewritten, its key `KeyEq` `oe.key`
        rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [or_insert_with_occupied InsInst oe head, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length oe.value.val ng product rfl
        rw [hrec, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hmem₀ : (k₀, oe.value) ∈ self.next_groups.entries := by
          rw [← hoeE]
          exact List.mem_of_getElem? hget₀
        have hoeku : AllKU oe.value.val := hselfng.2 (k₀, oe.value) hmem₀
        have hrecKU : AllKU mtpt1 :=
          ih ng.val.length hlt oe.value.val ng product rfl mtpt1 hrec hoeku
        have hgetE : oe.entries[oe.idx]? = some (k₀, oe.value) := hget₀
        have hq : KeyEq oe.key k₀ := by
          rw [hoeK]
          exact hkey₀
        have hlen₂ : oe.idx < oe.entries.length := by rw [hoeE]; exact hoeIdx
        -- decompose `oe.entries` at `oe.idx` for `ngku_replace_keyEq`
        have hlen' : oe.idx < oe.entries.length := hlen₂
        have hdecomp : oe.entries = oe.entries.take oe.idx ++ (k₀, oe.value) ::
            oe.entries.drop (oe.idx + 1) := by
          have hdrop := List.drop_eq_getElem_cons (l := oe.entries) (i := oe.idx) hlen'
          have hget : oe.entries[oe.idx] = (k₀, oe.value) := by
            rw [List.getElem?_eq_getElem hlen'] at hgetE
            exact Option.some.inj hgetE
          rw [hget] at hdrop
          have := List.take_append_drop oe.idx oe.entries
          rw [hdrop] at this
          exact this.symm
        have hng_eq : self.next_groups.entries =
            oe.entries.take oe.idx ++ (k₀, oe.value) :: oe.entries.drop (oe.idx + 1) := by
          rw [← hoeE]
          exact hdecomp
        have hngku : NGKU { entries := (oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie))) } := by
          have h1 : NGKU { entries := (oe.entries.take oe.idx ++ (oe.key, ({ val := mtpt1 } : ArcTrie)) :: oe.entries.drop (oe.idx + 1)) } :=
            ngku_replace_keyEq (ng := self.next_groups) hselfng hng_eq hq hrecKU
          -- the set equals the decomposed list
          have hseteq : oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie))
              = oe.entries.take oe.idx ++
                (oe.key, ({ val := mtpt1 } : ArcTrie)) :: oe.entries.drop (oe.idx + 1) := by
            have htake : (oe.entries.take oe.idx).length = oe.idx := by
              rw [List.length_take]
              exact Nat.min_eq_left (Nat.le_of_lt hlen₂)
            conv_lhs => rw [hdecomp]
            rw [List.set_append_right _ _ (by rw [htake]), htake, Nat.sub_self]
            simp
          rw [hseteq]
          exact h1
        let ngO : NextGroups := indexmap.map.IndexMap._entryBack
            (S := std.hash.random.RandomState)
            (indexmap.map.core.entry.Entry.Occupied
              (indexmap.map.core.entry.OccupiedEntry.mk oe.key
                ({ val := mtpt1 } : ArcTrie)
                (oe.entries.set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie))) oe.idx))
        have hngO : NGKU ngO := by
          simp only [ngO, indexmap.map.IndexMap._entryBack]
          exact hngku
        have hfin : AllKU (⟨self.offset, self.end_products, ngO⟩ : Trie) :=
          (allKU_mk_iff self.offset self.end_products ngO).mpr hngO
        simpa [ngO, indexmap.map.IndexMap._entryBack] using hfin

/-- **`insert_product` preserves `AllKU`.** -/
theorem insert_product_ku (self : Trie) (product : MTP) (r : Trie)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r)
    (hself : AllKU self) : AllKU r := by
  obtain ⟨gp, hgp⟩ := AutomataBuilder.InsertProductTotalSpecs.create_group_path_total
    (alloc.vec.Vec.deref product._terms)
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  rw [show automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
        = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path
            (alloc.vec.Vec.deref product._terms) from rfl, hgp, Aeneas.Std.bind_ok] at hr
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id product,
    Aeneas.Std.bind_ok] at hr
  exact insert_group_path_ku gp.val.length self (alloc.vec.Vec.deref gp) product
    (by simp [alloc.vec.Vec.deref]) r hr hself

/-- **A chain of insertions preserves `AllKU`.** -/
theorem insertsFrom_ku {t0 : Trie} {L : List MTP} {t : Trie} (h : InsertsFrom t0 L t) :
    AllKU t0 → AllKU t := by
  induction h with
  | nil => intro h0; exact h0
  | cons hp _ ih =>
    intro h0
    exact ih (insert_product_ku _ _ _ hp h0)

/-- The spawned root has `AllKU`. -/
theorem root_ku : AllKU (AutomataBuilder.InsertProductLoopSpecs.root : Trie) :=
  (allKU_mk_iff none ⟨[]⟩ ⟨[]⟩).mpr ngku_empty

/-- **`compile_tapes_loop1` preserves `AllKU`.** -/
theorem compileTapesLoop1_ku (it : core.slice.iter.Iter MTP) (t r : Trie)
    (hr : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1 it t = Result.ok r) (ht : AllKU t) : AllKU r :=
  insertsFrom_ku (AutomataBuilder.InsertProductLoopSpecs.compileTapesLoop1_inserts it t r hr) ht

/-! ## §3 `_insert_extended_products` preserves `AllKU` -/

/-- **The guarded write preserves `AllKU`** (insert on `Ok`, unchanged trie on every `Err`). -/
theorem insertExtWrite_ku (self : MTB) (epw : PWM) (trie : Trie) (e : MTP)
    (w : automata.terms_multitape.MultiTapeState) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      AllKU trie → AllKU trie' := by
  intro r epw' trie' h hku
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
    exact insert_product_ku trie e trie1 htrie1 hku
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hku
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hku
    · obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hku

/-- **The write-state loop preserves `AllKU`.** -/
theorem loop3_ku (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List automata.terms_multitape.MultiTapeState), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        AllKU trie → AllKU trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hku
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
      exact hku
    | cons w ws =>
      rw [AutomataBuilder.InsertExtendedProductsSpecs.bsNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : ws.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hku1 : AllKU trie1 := insertExtWrite_ku self epw trie e w r epw1 trie1 hcall hku
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 failure epw' trie' f h hku1
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 (some err) epw' trie' f h hku1
      · exact ih ws.length hlen' ws le_rfl epw trie failure epw' trie' f h hku

/-- **The extension-set loop preserves `AllKU`.** -/
theorem loop2_ku (self : MTB)
    (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        AllKU trie → AllKU trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hku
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
      exact hku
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
        have hku1 : AllKU trie1 :=
          loop3_ku self e writes.elems.length writes.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop3 hku
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 epw' trie' f h hku1
      · exact ih es'.length hlen' es' le_rfl epw trie failure epw' trie' f h hku

/-- **The zip loop preserves `AllKU`.** -/
theorem loop1_ku (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter),
      AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        AllKU trie → AllKU trie' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure epw' trie' f h hku
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1]
      at h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
    cases zs with
    | nil =>
      cases hf : remaining z.fst with
      | nil =>
        have hge : ¬ z.fst.i < z.fst.slice.len := by
          intro hlt
          have hpos := remaining_length_pos z.fst hlt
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
        exact hku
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
        exact hku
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
        have hku1 : AllKU trie1 :=
          loop2_ku self writes e.elems.length e.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop2 hku
        exact ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining
              rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw1 trie1 failure1 epw' trie' f h hku1
      · exact ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold AutomataBuilder.InsertExtendedProductsSpecs.zipRemaining
              rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw trie failure epw' trie' f h hku

/-- **`_insert_extended_products` preserves `AllKU`.** -/
theorem insertExtendedProducts_ku (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    AllKU trie0 → AllKU trie' := by
  intro hku
  -- mirror `insertExtendedProducts_contents`' unfolding
  change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie') at h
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
  have hztd : core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter MTP)
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.traits.iterator.IteratorVecIntoIter IndexSet))
      (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) exts
      = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter]
    change Aeneas.Std.bind (Result.ok exts) (fun b =>
        Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), b⟩ : ZipIter))
      = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter)
    rw [Aeneas.Std.bind_ok]
  have hiter' : iter
      = (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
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
  have hku1 : AllKU trie1 :=
    loop1_ku self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val) _ hzr le_rfl epw0 trie0 none
      epw1 trie1 failure hloop hku
  cases failure with
  | some err =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact hku1
  | none =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact hku1

/-! ## §4 Headlines -/

/-- **The trie `compile_tapes` hands to `build_product_same_writes_map` has `AllKU`** — from the
spawned root, through `compile_tapes_loop1`, through `_insert_extended_products`. -/
theorem pre_allKU
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm epw0 epw' : PWM) (trie0 trie1 trie2 : Trie) (r : ResErr)
    (it : core.slice.iter.Iter MTP)
    (hspawn : automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
      = Result.ok trie0)
    (hloop : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1 it trie0 = Result.ok trie1)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie1 = Result.ok (r, epw', trie2)) :
    AllKU trie2 := by
  have h0 : trie0 = (AutomataBuilder.InsertProductLoopSpecs.root : Trie) := by
    rw [AutomataBuilder.InsertProductLoopSpecs.spawn_root_val] at hspawn
    exact (Result.ok_injective hspawn).symm
  have hku0 : AllKU trie0 := by rw [h0]; exact root_ku
  have hku1 : AllKU trie1 := compileTapesLoop1_ku it trie0 trie1 hloop hku0
  exact insertExtendedProducts_ku self products exts pwm epw0 trie1 r epw' trie2 hpass hku1

/-- The same, at `compile_tapes`' own shapes (`spawn_root`, then the vec slice). -/
theorem pre_allKU_of_vec
    (self : MTB) (products : alloc.vec.Vec MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm epw0 epw' : PWM) (trie0 trie1 trie2 : Trie) (r : ResErr)
    (hspawn : automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
      = Result.ok trie0)
    (hloop : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
      (⟨alloc.vec.Vec.deref products, 0#usize⟩ : core.slice.iter.Iter MTP) trie0
        = Result.ok trie1)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self (alloc.vec.Vec.deref products) exts pwm epw0 trie1
        = Result.ok (r, epw', trie2)) :
    AllKU trie2 :=
  pre_allKU self (alloc.vec.Vec.deref products) exts pwm epw0 epw' trie0 trie1 trie2
    r (⟨alloc.vec.Vec.deref products, 0#usize⟩ : core.slice.iter.Iter MTP)
    hspawn hloop hpass

/-- **`has_end_product = ok false` is `end_products.elems = []`** (`IndexSet::is_empty` is the
list model's `elems.isEmpty`).  This is the `hnoend` side condition of
`advance_exclusions_reach_ok` at the `_build_product_same_writes` call sites. -/
theorem has_end_product_eq_false (t : Trie) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.has_end_product t
      = Result.ok false ↔ t.end_products.elems = [] := by
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.has_end_product
  simp only [indexmap.set.IndexSet.is_empty, Aeneas.Std.bind_ok, Result.ok.injEq]
  cases hl : t.end_products.elems with
  | nil => simp
  | cons x xs => simp [List.isEmpty]

theorem end_products_eq_nil_of_has_end_product_false {t : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.has_end_product t
      = Result.ok false) :
    t.end_products.elems = [] :=
  (has_end_product_eq_false t).mp h

end

end AutomataBuilder.ExclusionTrieAllKUSpecs
