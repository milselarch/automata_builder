/-
**The insert's *reachability*** — s100's finding 4: what `insert_product` puts in, the load can
find.

`InsertProductContentsSpecs` proves the insert side of `StoredIn` (*soundness of the contents*:
what the trie stores was inserted).  This module proves the other direction, which is the one a
caller checking an *exclusion* needs: after

    insert_product t p = ok r

a query along `p`'s own group path reaches the node that holds `p`, i.e.

    ReachEq r (groupPath p) p

where `ReachEq` is `LoadProductsContentsSpecs.LoadsTo` with literal `end_products` membership
relaxed to `MemEq` — and that relaxation is not cosmetic.  `IndexSet::insert` stores **one
representative per `Eq`-class**, so a product that compares `eqMTP`-equal to one already stored is
*not* added literally (`insertSet_spec`'s `MemEq` conjunct).  Since `MultiTapeProduct`'s `Eq`
instance decides the terms and not the annotation, the two really can differ, so the honest
statement at the base case is `MemEq p end_products` — which is also what the exclusion argument
consumes (`lookupBy mpBEq` is a class test, `mpBEq` being `eqMTP`).

The other hypothesis is the group's own shape: `satisfiable_with g g = ok true` needs the group's
terms to have **pairwise distinct `(position, tape_no)` keys**, because the code's term test keeps
the *last* match (`terms_satisfiable_with`'s `satStep`).  With two terms on one tape at one offset
of different cell states the key would not satisfy itself — the "property of the products, not of
the trie" s100 names.  It is stated here as `KeyNodup g` per group.  For the products
`build_product_same_writes_map` builds it is free: `combo_to_group` puts one term per tape, so the
exclusion argument never has to supply it.

Sections:

§0 `KeyNodup`, and `satisfiable_with g g = ok true`;
§1 `ReachEq` and its two constructors;
§2 `_insert_group_path` reachability (strong induction on the path length, the shape of
   `InsertProductContentsSpecs.storedIn_insert_group_path`);
§3 `insert_product`, and the query path `create_group_path` gives.
-/
import AutomataBuilder.InsertProductContentsSpecs
import AutomataBuilder.RepresentabilitySpecs
import AutomataBuilder.LoadProductsTotalSpecs
import AutomataBuilder.SameWritesRootsSpecs
import AutomataBuilder.TapeStateCombosSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertProductReachSpecs

noncomputable section

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTS := automata.terms_multitape.MultiTapeState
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

open AutomataBuilder.LoadProductsContentsSpecs (sat eqMTP MemEq memEq_of_mem)

/-! ## §0 The group's own shape

`satisfiable_with g g` compares the offsets (`ne`, false here) and then asks, for every term `t` of
`g`, whether the *last* term of `g` with `t`'s `(position, tape_no)` has `t`'s cell state.  If the
terms are injective there, the last such term is the unique one, so the answer is `true`. -/

/-- **One group's terms have pairwise distinct `(position, tape_no)` keys.** -/
def KeyNodup (g : OGT) : Prop :=
  ∀ t1 ∈ g.terms.val, ∀ t2 ∈ g.terms.val,
    t1.position = t2.position → t1.state.1 = t2.state.1 → t1.state.2 = t2.state.2

/-- The closure's predicate is "same position, same tape number". -/
theorem predFun_true {c : MTT × Std.U16} {t : MTT}
    (hp : t.position = c.1.position) (ht : t.state.1 = c.2) :
    AutomataBuilder.RepresentabilitySpecs.predFun c t = true := by
  simp only [AutomataBuilder.RepresentabilitySpecs.predFun, hp, ht]
  simp

/-- A `filter`-and-`getLast?` hit is a value of the list. -/
theorem filter_getLast_mem {α : Type _} {l : List α} {φ : α → Bool} {x : α}
    (h : (l.filter φ).getLast? = some x) : x ∈ l := by
  have h1 : x ∈ (l.filter φ).getLast? := by rw [h]; exact Option.mem_some_iff.mpr rfl
  obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast h1
  rw [heq]
  exact List.mem_of_mem_filter (List.getLast_mem hne)

/-- The same hit satisfies the filter's predicate. -/
theorem filter_getLast_pred {α : Type _} {l : List α} {φ : α → Bool} {x : α}
    (h : (l.filter φ).getLast? = some x) : φ x = true := by
  have h1 : x ∈ (l.filter φ).getLast? := by rw [h]; exact Option.mem_some_iff.mpr rfl
  obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast h1
  rw [heq]
  exact (List.mem_filter.mp (List.getLast_mem hne)).2

/-- **`satStep` answers `true` when the terms on `t`'s key agree**: it only ever compares `t`'s cell
state with the *last* term of the list at `t`'s `(position, tape_no)`. -/
theorem satStep_eq_true {l : List MTT} {t : MTT}
    (h : ∀ e ∈ l, e.position = t.position → e.state.1 = t.state.1 →
      e.state.2 = t.state.2) :
    AutomataBuilder.RepresentabilitySpecs.satStep l t = true := by
  simp only [AutomataBuilder.RepresentabilitySpecs.satStep]
  split
  · rfl
  · rename_i e he
    have hmem : e ∈ l := filter_getLast_mem he
    have hpred := filter_getLast_pred he
    simp only [AutomataBuilder.RepresentabilitySpecs.predFun] at hpred
    split at hpred
    · rename_i hpos
      have htn : e.state.1 = t.state.1 := by simpa using hpred
      have hcs : e.state.2 = t.state.2 := h e hmem hpos htn
      rw [hcs]
      simp
    · simp at hpred

/-- The offsets of two equal `Option I64`s compare unequal. -/
theorem satNe_self (o : Option Std.I64) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64)
      o o = Result.ok false := by
  cases o with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some o =>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqI64.eq]

/-- **A self-satisfiable key**: `KeyNodup` makes `satisfiable_with g g` answer `true`. -/
theorem satisfiable_with_self (g : OGT) (h : KeyNodup g) :
    sat g g = Result.ok true := by
  have hne := satNe_self g.offset
  have hall : g.terms.val.all
      (AutomataBuilder.RepresentabilitySpecs.satStep g.terms.val) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact satStep_eq_true (fun e he hpos htn => h e he t ht hpos htn)
  rw [show sat g g = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) g.offset g.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref g.terms
        let s1 := alloc.vec.Vec.deref g.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    hne, Aeneas.Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq]
  simpa [alloc.vec.Vec.deref] using hall

/-- Setting a binding at a valid index puts it in the list. -/
theorem mem_set_self_of_lt {α : Type _} (l : List α) (i : Nat) (a : α) (h : i < l.length) :
    a ∈ l.set i a := by
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [List.getElem?_set_self h]⟩

/-! ### The entry scan's index

The write-back of an occupied entry sets the binding at `oe.idx`, so a *membership* statement about
the rewritten list needs `oe.idx` to be a valid index.  `_entryOfGo` walks `es` and `i` in lockstep
(`all.drop i = es`), so the index is inside the binding list. -/

theorem entryOfGo_idx {K V : Type _} (eq : core.cmp.Eq K)
    (heq : ∀ a b : K, ∃ c, eq.partialEqInst.eq a b = Result.ok c) (k : K) :
    ∀ (es : List (K × V)) (i : Nat) (all : List (K × V)), all.drop i = es →
      ∀ (oe : indexmap.map.core.entry.OccupiedEntry K V),
        indexmap.map.IndexMap._entryOfGo eq k all es i
          = Result.ok (.Occupied oe) →
        oe.idx < oe.entries.length := by
  intro es
  induction es with
  | nil =>
    intro i all hi oe h
    simp [indexmap.map.IndexMap._entryOfGo] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro i all hi oe h
    simp only [indexmap.map.IndexMap._entryOfGo] at h
    obtain ⟨c, hc⟩ := heq k k'
    rw [hc, Aeneas.Std.bind_ok] at h
    cases c with
    | true =>
      simp only [if_pos, Result.ok.injEq, indexmap.map.core.entry.Entry.Occupied.injEq] at h
      subst h
      show i < all.length
      have hlen := congrArg List.length hi
      simp only [List.length_drop, List.length_cons] at hlen
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      refine ih (i + 1) all ?_ oe h
      rw [← List.drop_drop]
      rw [hi]
      rfl

/-- `IndexMap::entry` on `OffsetGroupedTerms` keys, with the occupied entry's index bound. -/
theorem entry_ogt_idx (m : NextGroups) (k : OGT) :
    (∃ (ve : indexmap.map.core.entry.VacantEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Vacant ve, indexmap.map.IndexMap._entryBack) ∧
      ve.entries = m.entries ∧ ve.key = k) ∨
    (∃ (oe : indexmap.map.core.entry.OccupiedEntry OGT ArcTrie),
      indexmap.map.IndexMap.entry HashOGT EqOGT Hasher m k
        = Result.ok (.Occupied oe, indexmap.map.IndexMap._entryBack) ∧
      oe.entries = m.entries ∧ oe.key = k ∧ oe.idx < m.entries.length) := by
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
  · exact Or.inl ⟨ve, hstep _ ((hgo (.Vacant ve)).mpr h1), h2, h3⟩
  · refine Or.inr ⟨oe, hstep _ ((hgo (.Occupied oe)).mpr h1), h2, h3, ?_⟩
    exact h2 ▸ entryOfGo_idx EqOGT
      (fun a b => AutomataBuilder.InsertProductTotalSpecs.ogtEq_total a b)
      k m.entries 0 m.entries rfl oe h1

/-! ## §1 The relation: a query path reaches the node that holds the product -/

/-- **The load's visits, up to the set's key equality.**  `LoadsTo` with `end_products` membership
relaxed by `MemEq` (`IndexSet::insert` stores one representative per class). -/
inductive ReachEq : Trie → List OGT → MTP → Prop where
  | here {t : Trie} {gp : List OGT} {mp : MTP} (h : MemEq mp t.end_products.elems) :
      ReachEq t gp mp
  | next {t : Trie} {g : OGT} {gs : List OGT} {k : OGT} {mp : MTP} {a : ArcTrie}
      (hmem : (k, a) ∈ t.next_groups.entries)
      (hsat : sat k g = Result.ok true) (hrec : ReachEq a.val gs mp) :
      ReachEq t (g :: gs) mp

theorem reacheq_nil {t : Trie} {mp : MTP} :
    ReachEq t [] mp ↔ MemEq mp t.end_products.elems := by
  constructor
  · intro h
    cases h with
    | here h => exact h
  · intro h
    exact ReachEq.here h

theorem reacheq_cons {t : Trie} {g : OGT} {gs : List OGT} {mp : MTP} :
    ReachEq t (g :: gs) mp ↔
      MemEq mp t.end_products.elems ∨
        ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ t.next_groups.entries ∧
          sat k g = Result.ok true ∧ ReachEq a.val gs mp := by
  constructor
  · intro h
    cases h with
    | here h => exact Or.inl h
    | next hmem hsat hrec => exact Or.inr ⟨_, _, hmem, hsat, hrec⟩
  · rintro (h | ⟨k, a, hmem, hsat, hrec⟩)
    · exact ReachEq.here h
    · exact ReachEq.next hmem hsat hrec

/-! ## §2 The descent

Mirror of `InsertProductContentsSpecs.storedIn_insert_group_path`: the vacant branch appends the
fresh node under `ve.key` (which is the query group, `entry_ogt`), the occupied branch rewrites the
entry at `oe.idx`, and both leave the other keys alone. -/

/-- **`_insert_group_path` lands the product where the query path looks.** -/
theorem reach_insert_group_path (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (product : MTP), gp.val.length = n →
      (∀ g ∈ gp.val, KeyNodup g) →
      ∀ (r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path self gp product
          = Result.ok r →
        ReachEq r gp.val product := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp product hlen hnodup r hr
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
      refine ReachEq.here ?_
      exact (AutomataBuilder.LoadProductsContentsSpecs.insertSet_spec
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
      rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id head, Aeneas.Std.bind_ok] at hr
      have hlt : ng.val.length < n := by
        rw [hngval]
        rw [hgp] at hlen
        simp at hlen
        omega
      have hgrest : ∀ g ∈ ng.val, g ∈ rest := by
        intro g hg
        rw [← hngval]
        exact hg
      have hnodup' : ∀ g ∈ ng.val, KeyNodup g :=
        fun g hg => hnodup g (by rw [hgp]; exact List.mem_cons_of_mem head (hgrest g hg))
      have hhead : KeyNodup head := hnodup head (by rw [hgp]; exact List.mem_cons_self)
      have hsat := satisfiable_with_self head hhead
      rcases entry_ogt_idx self.next_groups head with
        ⟨ve, hent, hveE, hveK⟩ | ⟨oe, hent, hoeE, hoeK, hoeIdx⟩
      · -- vacant: a fresh node is appended under `ve.key = head`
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
        obtain ⟨mtpt1, hrec⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl
        rw [hrec, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hsat' : sat ve.key head = Result.ok true := by rw [hveK]; exact hsat
        have hrec' : ReachEq mtpt1 rest product := by
          rw [← hngval]
          exact ih ng.val.length hlt (⟨head.offset, ⟨[]⟩, ⟨[]⟩⟩ : Trie) ng product rfl hnodup'
            mtpt1 hrec
        exact ReachEq.next (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hsat' hrec'
      · -- occupied: the child at `oe.idx` is rewritten, the key stays
        rw [hent, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.or_insert_with_occupied InsInst oe head,
          Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.InsertProductContentsSpecs.makeMut_val] at hr
        simp only [Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨mtpt1, hrec⟩ := AutomataBuilder.InsertProductTotalSpecs._insert_group_path_total
          ng.val.length oe.value.val ng product rfl
        rw [hrec, Aeneas.Std.bind_ok] at hr
        simp only [Result.ok.injEq] at hr
        subst hr
        have hsat' : sat oe.key head = Result.ok true := by rw [hoeK]; exact hsat
        have hrec' : ReachEq mtpt1 rest product := by
          rw [← hngval]
          exact ih ng.val.length hlt oe.value.val ng product rfl hnodup' mtpt1 hrec
        have hoeIdx' : oe.idx < oe.entries.length := by rw [hoeE]; exact hoeIdx
        exact ReachEq.next
          (mem_set_self_of_lt oe.entries oe.idx _ hoeIdx') hsat' hrec'

/-! ## §3 `insert_product` at the product's own group path -/

/-- **`insert_product` is reachable along the product's own group path.**  The path is
`create_group_path`'s (`group_path_from_product`), and the group hypothesis is `KeyNodup` on each
group — one term per `(position, tape_no)`; the products the same-writes pass builds satisfy it
(`combo_to_group` writes one term per tape). -/
theorem insert_product_reach (self : Trie) (product : MTP) (gp : alloc.vec.Vec OGT) (r : Trie)
    (hgp : automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product product
      = Result.ok gp)
    (hnodup : ∀ g ∈ gp.val, KeyNodup g)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r) :
    ReachEq r gp.val product := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  rw [hgp, Aeneas.Std.bind_ok] at hr
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id product, Aeneas.Std.bind_ok] at hr
  have h := reach_insert_group_path gp.val.length self (alloc.vec.Vec.deref gp) product
    (by simp [alloc.vec.Vec.deref])
    (by simpa [alloc.vec.Vec.deref] using hnodup) r hr
  have h' : (alloc.vec.Vec.deref gp).val = gp.val := by simp [alloc.vec.Vec.deref]
  rw [h'] at h
  exact h

/-- The same at `create_group_path`'s own path (which is what `insert_product` groups by). -/
theorem insert_product_reach_of_create (self : Trie) (product : MTP) (gp : alloc.vec.Vec OGT)
    (r : Trie)
    (hgp : automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path
      (alloc.vec.Vec.deref product._terms) = Result.ok gp)
    (hnodup : ∀ g ∈ gp.val, KeyNodup g)
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product self product
      = Result.ok r) :
    ReachEq r gp.val product :=
  insert_product_reach self product gp r
    (by
      unfold automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product
      exact hgp) hnodup hr

/-! ## §4 The pushed path's keys

The exclusion argument needs `sat G h = ok true` where `h` is a group the same-writes pass pushed
(one term per tape, `combo_to_group`) and `G` is a trie key whose terms are a permutation of `h`'s
(`create_group_path` sorts within an offset).  Two facts give it: the sorted key satisfies *itself*
(§0), and `sat` only ever reads the **stored** side's terms (`satStep`), so a query whose terms are
already terms of the stored key is accepted. -/

/-- **A self-satisfiable key accepts a query whose terms it already has.**  `satisfiable_with a b`
runs `satStep a.terms` over `b`'s terms, so only `a`'s terms matter. -/
theorem satisfiable_with_of_satStep {a b : OGT} (hoff : a.offset = b.offset)
    (ha : a.terms.val.all (AutomataBuilder.RepresentabilitySpecs.satStep a.terms.val) = true)
    (hb : ∀ t ∈ b.terms.val, t ∈ a.terms.val) :
    sat a b = Result.ok true := by
  have hne : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64)
      a.offset b.offset = Result.ok false := by
    rw [hoff]
    exact satNe_self b.offset
  rw [show sat a b = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) a.offset b.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref a.terms
        let s1 := alloc.vec.Vec.deref b.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    hne, Aeneas.Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq]
  have hd1 : (alloc.vec.Vec.deref a.terms).val = a.terms.val := by
    simp [alloc.vec.Vec.deref]
  have hd2 : (alloc.vec.Vec.deref b.terms).val = b.terms.val := by
    simp [alloc.vec.Vec.deref]
  rw [hd1, hd2]
  rw [List.all_eq_true] at ha
  have hall : b.terms.val.all
      (AutomataBuilder.RepresentabilitySpecs.satStep a.terms.val) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact ha t (hb t ht)
  rw [hall]

/-- **`combo_to_group`'s group is `KeyNodup`** when the combo has one state per tape: each of its
terms is one combo state, at the group's offset.  This is the form the same-writes pass's pushed
groups have (`build_tape_state_combos` is a cartesian product over the per-tape state sets, so its
combos carry one state per tape). -/
theorem combo_to_group_keyNodup {combo : Slice MTS} {off : Std.I64} {g : OGT}
    (hdistinct : ∀ s1 ∈ combo.val, ∀ s2 ∈ combo.val, s1.tape_no = s2.tape_no → s1 = s2)
    (h : automata.multi_tape_builder.MultiTapeBuilder.combo_to_group combo off = Result.ok g) :
    KeyNodup g := by
  intro t1 ht1 t2 ht2 _ htn
  obtain ⟨s1, hs1, -, hst1⟩ :=
    AutomataBuilder.SameWritesRootsSpecs.combo_to_group_terms h t1 ht1
  obtain ⟨s2, hs2, -, hst2⟩ :=
    AutomataBuilder.SameWritesRootsSpecs.combo_to_group_terms h t2 ht2
  have htn' : s1.tape_no = s2.tape_no := by
    rw [hst1, hst2] at htn
    simpa using htn
  have hs : s1 = s2 := hdistinct s1 hs1 s2 hs2 htn'
  rw [hst1, hst2, hs]

/-- **The pushed path's groups are `KeyNodup`, unconditionally**: the combos
`build_tape_state_combos` returns carry one state per tape
(`TapeStateCombosSpecs.build_tape_state_combos_one_per_tape`), so `combo_to_group`'s group has
pairwise distinct `(position, tape_no)` keys.  This discharges the one hypothesis of
`combo_to_group_keyNodup` at its actual call site. -/
theorem build_tape_state_combos_combo_to_group_keyNodup
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hbuild : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    {combo : Slice MTS} {off : Std.I64} {g : OGT}
    (hcombo : combo.val ∈ AutomataBuilder.SameWritesRootsSpecs.CombosOf
      (alloc.vec.Vec.deref combos))
    (hg : automata.multi_tape_builder.MultiTapeBuilder.combo_to_group combo off = Result.ok g) :
    KeyNodup g :=
  combo_to_group_keyNodup
    (fun s1 hs1 s2 hs2 htn =>
      AutomataBuilder.TapeStateCombosSpecs.build_tape_state_combos_one_per_tape
        overlaps combos hbuild combo.val hcombo s1 hs1 s2 hs2 htn)
    hg

end

end AutomataBuilder.InsertProductReachSpecs
