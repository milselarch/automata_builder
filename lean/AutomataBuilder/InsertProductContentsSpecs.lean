/-
**What insertion adds to the trie's contents** — the insert side of `StoredIn`.

Session 99 characterized the matching load (`LoadProductsContentsSpecs.LoadsTo`) and reduced the
load's answer to the trie's *contents* (`StoredIn`).  This module answers the matching question on
the **insert** side, which is the direction a caller can check: inserting a product adds exactly
that product to the contents and nothing else.

    `_insert_group_path self gp product = ok r →  StoredIn r mp → mp = product ∨ StoredIn self mp`

so `insert_product` is "contents := contents ∪ {`product`}", and a chain of insertions
(`InsertsFrom`) satisfies `StoredIn t' mp → mp ∈ L ∨ StoredIn t0 mp`.

Two remarks on *direction*, because they are what keeps the proof short (and are easy to try the
wrong way round):

* Only the `⊆` direction of "contents" is proved.  What a caller of the residue in
  `MatchingWritesContentsSpecs.StoredWritesCovered` needs is *soundness* — every product the load
  answers with is one it inserted — not that an inserted product survives.  Consequently nothing
  here has to show that a binding of an `IndexMap` survives `Entry::or_insert_with`'s write-back
  (`oe.entries.set oe.idx (oe.key, v')`), which would need "the entry at `idx` is this entry";
  only "a member of `l.set i x` is a member of `l` or is `x`" (`mem_set_imp`).
* The insert's *reachability* statement (`LoadsTo self' (queryPath product) product`) is a
  different theorem: it needs `satisfiable_with g g = ok true` for the groups on the path, which in
  turn needs the group's tape numbers to be pairwise distinct — a property of the products, not of
  the trie.  It is *not* needed for the residue (the residue only asks what is stored), so it is
  not in this module.

Sections:

§0 `List.set`/`++` membership (what the write-backs of §1 reduce to);
§1 `Entry::or_insert_with`, `Arc::make_mut`, `Trie::new` and the `_insert_group_path` closure's
   `call_once`; `IndexMap::entry` for `OffsetGroupedTerms` keys (the product-keyed `entry_spec`
   already exists in `OverlapPropagateTotalSpecs`);
§2 `_insert_group_path`, by strong induction on the path's length (the same measure as its
   totality, `InsertProductTotalSpecs._insert_group_path_total`, whose reduction this mirrors);
§3 `insert_product`, and `InsertsFrom`: a chain of insertions into one trie.
-/
import AutomataBuilder.LoadProductsContentsSpecs
import AutomataBuilder.OverlapPropagateTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertProductContentsSpecs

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

open AutomataBuilder.LoadProductsContentsSpecs (StoredIn insertSet_total insertSet_spec)

/-! ## §0 Membership and lists -/

theorem mem_set_imp {α : Type _} (l : List α) (i : Nat) (a x : α) (h : x ∈ l.set i a) :
    x ∈ l ∨ x = a := by
  induction l generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ j =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inl h))
      · rcases ih j h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-! ## §1 The pieces of the descent, at their two constructors -/

theorem trieNew_val (offset : Option Std.I64) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.new offset
      = Result.ok (⟨offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.new.eq_def]
  simp only [indexmap.set.IndexSetTRandomState.new,
    indexmap.map.IndexMapKVRandomState.new, Aeneas.Std.bind_ok]

/-- The closure `_insert_group_path` builds a new node with: a fresh empty trie at the group's
offset. -/
theorem insClosure_val
    (c : automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure) :
    InsInst.call_once c () = Result.ok ({ val := (⟨c.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) } : ArcTrie) := by
  rw [show InsInst.call_once c () = (do
      let mtpt ← automata.multi_tape_product_trie.MultiTapeProductTrie.new c.offset
      alloc.sync.Arc.new mtpt) from rfl,
    trieNew_val c.offset, Aeneas.Std.bind_ok]
  rfl

/-- `Entry::or_insert_with` on a vacant entry: the closure's value is used, and the entry is
appended to the binding list. -/
theorem or_insert_with_vacant {K V F : Type _} (inst : core.ops.function.FnOnce F Unit V)
    (ve : indexmap.map.core.entry.VacantEntry K V) (f : F) (v : V)
    (hv : inst.call_once f () = Result.ok v) :
    indexmap.map.core.entry.Entry.or_insert_with inst (.Vacant ve) f
      = Result.ok (v, fun v' => indexmap.map.core.entry.Entry.Vacant
          (indexmap.map.core.entry.VacantEntry.mk ve.key (ve.entries ++ [(ve.key, v')]))) := by
  simp only [indexmap.map.core.entry.Entry.or_insert_with, hv, Aeneas.Std.bind_ok]

/-- `Entry::or_insert_with` on an occupied entry: the value is the stored one, and the write-back
sets the binding in place. -/
theorem or_insert_with_occupied {K V F : Type _} (inst : core.ops.function.FnOnce F Unit V)
    (oe : indexmap.map.core.entry.OccupiedEntry K V) (f : F) :
    indexmap.map.core.entry.Entry.or_insert_with inst (.Occupied oe) f
      = Result.ok (oe.value, fun v' => indexmap.map.core.entry.Entry.Occupied
          (indexmap.map.core.entry.OccupiedEntry.mk oe.key v'
            (oe.entries.set oe.idx (oe.key, v')) oe.idx)) := rfl

theorem makeMut_val (a : ArcTrie) :
    alloc.sync.Arc.make_mut
        (core.clone.CloneToUninit.Blanket
          automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone)
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
      = Result.ok (a.val, fun t => ({ val := t } : ArcTrie)) := rfl

/-- `IndexMap::entry` for `OffsetGroupedTerms` keys: the vacant/occupied split, the map's binding
list and the query key. -/
theorem entry_ogt (m : NextGroups) (k : OGT) :
    (∃ (ve : indexmap.map.core.entry.VacantEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Vacant ve, indexmap.map.IndexMap._entryBack) ∧
      ve.entries = m.entries ∧ ve.key = k) ∨
    (∃ (oe : indexmap.map.core.entry.OccupiedEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Occupied oe, indexmap.map.IndexMap._entryBack) ∧
      oe.entries = m.entries ∧ oe.key = k ∧ ∃ k', (k', oe.value) ∈ m.entries) := by
  have hspec := AutomataBuilder.OverlapPropagateTotalSpecs.entryOfGo_spec EqOGT
    (fun a b => AutomataBuilder.InsertProductTotalSpecs.ogtEq_total a b) k m.entries 0 m.entries
    ⟨[], by simp⟩
  have hstep : ∀ e, indexmap.map.IndexMap._entryOf EqOGT k m.entries = Result.ok e →
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (e, indexmap.map.IndexMap._entryBack) := by
    intro e he
    unfold indexmap.map.IndexMap.entry
    rw [he, Aeneas.Std.bind_ok]
  rcases hspec with ⟨ve, h1, h2, h3⟩ | ⟨oe, h1, h2, h3, h4⟩
  · exact Or.inl ⟨ve, hstep _ (by simpa [indexmap.map.IndexMap._entryOf] using h1), h2, h3⟩
  · exact Or.inr ⟨oe, hstep _ (by simpa [indexmap.map.IndexMap._entryOf] using h1), h2, h3, h4⟩

/-! ## §2 The descent -/

/-- `StoredIn` of a node's contents, split into "an end product here" and "an end product in a
child" — the shape every case below reduces to. -/
theorem storedIn_mk {o : Option Std.I64} {is : IndexSetMTP} {ng : NextGroups} {mp : MTP} :
    StoredIn (⟨o, is, ng⟩ : Trie) mp ↔
      mp ∈ is.elems ∨ ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ ng.entries ∧ StoredIn a.val mp := by
  constructor
  · intro h
    cases h with
    | here h => exact Or.inl h
    | next hmem h => exact Or.inr ⟨_, _, hmem, h⟩
  · rintro (h | ⟨k, a, hmem, h⟩)
    · exact StoredIn.here h
    · exact StoredIn.next hmem h

/-- The fresh node the descent creates holds nothing. -/
theorem not_storedIn_empty (o : Option Std.I64) (mp : MTP) :
    ¬ StoredIn (⟨o, ⟨[]⟩, ⟨[]⟩⟩ : Trie) mp := by
  intro h
  cases h with
  | here h => simp at h
  | next hmem _ => simp at hmem

/-- **The descent adds exactly its product.**  Soundness direction only: a product stored after the
insertion is the inserted one, or was already stored. -/
theorem storedIn_insert_group_path (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (product : MTP), gp.val.length = n →
      ∀ (r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path self gp product
          = Result.ok r →
        ∀ mp, StoredIn r mp → mp = product ∨ StoredIn self mp := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp product hlen r hr mp hm
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.eq_1] at hr
    cases hgp : gp.val with
    | nil =>
      rw [TrieExternalsSpecs.splitFirst_nil gp hgp] at hr
      simp only [Aeneas.Std.bind_ok] at hr
      obtain ⟨b, i, hi⟩ := insertSet_total self.end_products product
      rw [hi, Aeneas.Std.bind_ok] at hr
      change (Result.ok (⟨self.offset, i, self.next_groups⟩ : Trie)) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      rw [storedIn_mk] at hm
      rcases hm with hin | ⟨k, a, hmem, hst⟩
      · rcases (insertSet_spec
            automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (fun x y => AutomataBuilder.ProductWritesSpecs.mtp_eq_total x y)
            (fun x y => rfl) self.end_products product b i hi).2.1 mp hin with h | h
        · exact Or.inl h
        · exact Or.inr (StoredIn.here h)
      · exact Or.inr (StoredIn.next hmem hst)
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        TrieExternalsSpecs.splitFirst_cons_val gp head rest hgp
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
        rw [hngval]
        rw [hgp] at hlen
        simp at hlen
        omega
      rcases entry_ogt self.next_groups head with
        ⟨ve, hent, hveE, hveK⟩ | ⟨oe, hent, hoeE, hoeK, k0, hk0⟩
      · -- vacant: the descent creates a fresh node under this key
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
        simp only [indexmap.map.IndexMap._entryBack] at hm
        rw [storedIn_mk] at hm
        rcases hm with hin | ⟨k, a, hmem, hst⟩
        · exact Or.inr (StoredIn.here hin)
        · change (k, a) ∈ ve.entries ++ [(ve.key, ({ val := mtpt1 } : ArcTrie))] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact Or.inr (StoredIn.next (by rw [← hveE]; exact hmem) hst)
          · rw [List.mem_singleton] at hmem
            have ha : a = ({ val := mtpt1 } : ArcTrie) := by
              simpa using congrArg Prod.snd hmem
            subst ha
            rcases ih ng.val.length hlt (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl
              mtpt1 hrec mp hst with h | h
            · exact Or.inl h
            · exact absurd h (not_storedIn_empty head.offset mp)
      · -- occupied: the child exists already, the descent rewrites its node in place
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
        simp only [indexmap.map.IndexMap._entryBack] at hm
        rw [storedIn_mk] at hm
        rcases hm with hin | ⟨k, a, hmem, hst⟩
        · exact Or.inr (StoredIn.here hin)
        · change (k, a) ∈ (oe.entries).set oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) at hmem
          rcases mem_set_imp oe.entries oe.idx (oe.key, ({ val := mtpt1 } : ArcTrie)) (k, a) hmem
            with hmem | hmem
          · exact Or.inr (StoredIn.next (by rw [← hoeE]; exact hmem) hst)
          · have ha : a = ({ val := mtpt1 } : ArcTrie) := by
              simpa using congrArg Prod.snd hmem
            subst ha
            rcases ih ng.val.length hlt oe.value.val ng product rfl mtpt1 hrec mp hst with h | h
            · exact Or.inl h
            · exact Or.inr (StoredIn.next hk0 h)

/-! ## §3 `insert_product`, and chains of insertions -/

theorem storedIn_insert_product (self : Trie) (product : MTP) (r : Trie)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r) :
    ∀ mp, StoredIn r mp → mp = product ∨ StoredIn self mp := by
  obtain ⟨gp, hgp⟩ := AutomataBuilder.InsertProductTotalSpecs.create_group_path_total
    (alloc.vec.Vec.deref product._terms)
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  rw [show automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
        = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path
            (alloc.vec.Vec.deref product._terms) from rfl, hgp, Aeneas.Std.bind_ok] at hr
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id product,
    Aeneas.Std.bind_ok] at hr
  exact storedIn_insert_group_path gp.val.length self (alloc.vec.Vec.deref gp) product
    (by simp [alloc.vec.Vec.deref]) r hr

/-- A chain of insertions into one trie: `InsertsFrom t L t'` means `t'` is `t` with `L`'s
products inserted, in order (one `insert_product` per element).  A caller whose loop is a fold of
`insert_product` builds this by induction on its iteration. -/
inductive InsertsFrom : Trie → List MTP → Trie → Prop where
  | nil {t : Trie} : InsertsFrom t [] t
  | cons {t t1 t2 : Trie} {p : MTP} {L : List MTP} :
      automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p = Result.ok t1 →
      InsertsFrom t1 L t2 → InsertsFrom t (p :: L) t2

/-- **A stored product is an inserted one** (or was there before the chain started). -/
theorem mem_or_storedIn_of_insertsFrom {t t2 : Trie} {L : List MTP}
    (h : InsertsFrom t L t2) :
    ∀ {mp : MTP}, StoredIn t2 mp → mp ∈ L ∨ StoredIn t mp := by
  induction h with
  | nil => intro mp hm; exact Or.inr hm
  | cons hp _ ih =>
    intro mp hm
    rcases ih hm with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases storedIn_insert_product _ _ _ hp mp h with h | h
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exact Or.inr h

/-- **The load's answer is one of the inserted products.**  This is the statement the combo step's
write residue consumes (`MatchingWritesContentsSpecs.storedWritesCovered_of_inserts`): every product
`load_matching_products` answers with — for *any* query product — is literally a member of the list
the trie was built from.  No `Eq` reasoning: session 99's soundness half of the load is literal, and
so is `InsertsFrom`. -/
theorem mem_of_mem_load_of_insertsFrom {pre t0 : Trie} {L : List MTP}
    (hins : InsertsFrom t0 L pre) (hempty : ∀ mp, ¬ StoredIn t0 mp)
    (product : MTP) (mps : IndexSetMTP)
    (hmps : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products pre product
      = Result.ok mps) :
    ∀ mp, mp ∈ mps.elems → mp ∈ L :=
  fun mp hmp =>
    (mem_or_storedIn_of_insertsFrom hins
      (AutomataBuilder.LoadProductsContentsSpecs.storedIn_of_mem_load pre product mps hmps mp hmp
        )).resolve_right (hempty mp)

/-- The same, from an empty node: everything stored was inserted. -/
theorem mem_of_insertsFrom_empty {t2 : Trie} {L : List MTP} (o : Option Std.I64)
    (h : InsertsFrom (⟨o, ⟨[]⟩, ⟨[]⟩⟩ : Trie) L t2) {mp : MTP} (hm : StoredIn t2 mp) : mp ∈ L := by
  rcases mem_or_storedIn_of_insertsFrom h hm with h' | h'
  · exact h'
  · exact absurd h' (not_storedIn_empty o mp)

end

end AutomataBuilder.InsertProductContentsSpecs
