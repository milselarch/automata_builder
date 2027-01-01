/-
**Which products the matching load returns** — the trie's *contents* on the combo step's path.

`LoadProductsTotalSpecs` proves that `load_matching_products` always answers *a* value.  This
module proves *which* products that value holds, i.e. it writes down the load's semantics.  The
answer is the relation `LoadsTo`:

    a product is returned exactly when it is stored in a node the load visits,

where "visits" means: it sits in some `end_products` of a node reached from the root along a chain
of `next_groups` entries whose keys are `satisfiable_with` the query's groups — one group per step
(`_load_matching_products` recurses on `next_groups`, the *tail* of the path, so each step consumes
exactly one group).

Two directions are proved, and they cost different things:

* **soundness** (`x ∈ mps.elems → LoadsTo pre (queryPath product) x`) is *literal*: every element
  the load returns is literally a product stored in the trie, because `IndexSet::insert` never
  rewrites an element it keeps and `clone` is the identity (`mtp_clone_id`).  No reasoning about
  the `Eq` instance at all;
* **completeness** (`LoadsTo pre (queryPath product) x → MemEq x mps.elems`) is up to the *set's
  own key equality*: `IndexSet` stores one representative per `Eq`-class, so a stored product that
  compares equal to an earlier one is not stored twice.  `MemEq` writes that down in the
  orientation the code uses (`eq x y`, not `eq y x`), which is why nothing here needs the
  instance's symmetry or transitivity — those are *not* in the tree.

The residue this serves is `ComboStepTotalSpecs.MatchingWritesCovered`, which quantifies over the
load's answer: §6 replaces that answer by the trie's stored products, and
`ComboStepTotalSpecs.matchingWritesCovered_of_reachable` turns the residue into a statement about
what the caller *put into* the trie.

Sections:

§0 `MemEq` (membership in a product set) and its two introduction rules;
§1 the relation `LoadsTo` and its two constructors as an iff (`loadsTo_nil`/`loadsTo_cons`);
§2 the insert loop (`_insertGo`) and `IndexSet::insert`: what they keep and what they add;
§3 `_load_matching_products_loop0` (over `end_products`);
§4 `_load_matching_products_loop1` (over `next_groups`, with §5's descent as a hypothesis);
§5 `_load_matching_products` (strong induction on the path length, soundness + completeness);
§6 `load_matching_products_for_terms` / `load_matching_products`, with the query path
   (`queryPath`, a choice function: the code's grouping is a `Result`);
§7 `TrieProducts`: the trie's stored products as a list, and the load's answer as a subset of it.
-/
import AutomataBuilder.LoadProductsTotalSpecs
import AutomataBuilder.ProductWritesSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.LoadProductsContentsSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ArcTrie := alloc.sync.Arc Trie
abbrev IndexSetMTP := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev SetIter := indexmap.set.iter.Iter MTP
abbrev MapIter := indexmap.map.iter.Iter OGT ArcTrie

/-- `OffsetGroupedTerms::satisfiable_with`, spelled out — the trie's only key test. -/
abbrev sat (a b : OGT) : Result Bool :=
  automata.multi_tape_product_trie.OffsetGroupedTerms.satisfiable_with a b

/-- The code's product equality: `MultiTapeProduct`'s `Eq` instance, which is what
`IndexSet::insert` deduplicates with. -/
abbrev eqMTP (a b : MTP) : Result Bool :=
  (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq).partialEqInst.eq a b

/-! ## §0 Membership in a product set

An `IndexSet` is an association list of representatives — one per `Eq`-class, in insertion order.
"`x` is in the set" therefore is *not* literal list membership; it is "`x` is the stored
representative, or `x` compares equal to it".  Both directions of the comparison are recorded as
disjuncts so that the proofs below only ever have to *use* an equation, never prove that the
instance is symmetric. -/

/-- **Membership up to the set's key equality.** -/
def MemEq (x : MTP) (l : List MTP) : Prop :=
  ∃ y, y ∈ l ∧ (x = y ∨ eqMTP x y = Result.ok true ∨ eqMTP y x = Result.ok true)

theorem memEq_of_mem {x : MTP} {l : List MTP} (h : x ∈ l) : MemEq x l :=
  ⟨x, h, Or.inl rfl⟩

theorem memEq_of_eq_left {x y : MTP} {l : List MTP} (hy : y ∈ l)
    (h : eqMTP x y = Result.ok true) : MemEq x l :=
  ⟨y, hy, Or.inr (Or.inl h)⟩

theorem memEq_of_eq_right {x y : MTP} {l : List MTP} (hy : y ∈ l)
    (h : eqMTP y x = Result.ok true) : MemEq x l :=
  ⟨y, hy, Or.inr (Or.inr h)⟩

theorem memEq_nil {x : MTP} : ¬ MemEq x ([] : List MTP) := by
  rintro ⟨y, hy, -⟩
  simp at hy

theorem memEq_cons_iff {x y : MTP} {l : List MTP} :
    MemEq x (y :: l) ↔
      (x = y ∨ eqMTP x y = Result.ok true ∨ eqMTP y x = Result.ok true) ∨ MemEq x l := by
  constructor
  · rintro ⟨z, hz, h⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, h⟩
  · rintro (h | ⟨z, hz, h⟩)
    · exact ⟨y, List.mem_cons_self, h⟩
    · exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

/-! ## §1 The relation: stored at a position the query reaches -/

/-- **The load's semantics.**  `LoadsTo t gp mp` says: walking `t` along the query path `gp`, the
load reaches a node whose `end_products` contains `mp`.  `end_products` of *every* visited node
counts (`here`), including the root's, which is why `gp` may be longer than the descent goes. -/
inductive LoadsTo : Trie → List OGT → MTP → Prop where
  | here {t : Trie} {gp : List OGT} {mp : MTP} (h : mp ∈ t.end_products.elems) :
      LoadsTo t gp mp
  | next {t : Trie} {g : OGT} {gs : List OGT} {k : OGT} {mp : MTP} {a : ArcTrie}
      (hmem : (k, a) ∈ t.next_groups.entries)
      (hsat : sat k g = Result.ok true) (hrec : LoadsTo a.val gs mp) :
      LoadsTo t (g :: gs) mp

theorem loadsTo_nil {t : Trie} {mp : MTP} :
    LoadsTo t [] mp ↔ mp ∈ t.end_products.elems := by
  constructor
  · intro h
    cases h with
    | here h => exact h
  · intro h
    exact LoadsTo.here h

theorem loadsTo_cons {t : Trie} {g : OGT} {gs : List OGT} {mp : MTP} :
    LoadsTo t (g :: gs) mp ↔
      mp ∈ t.end_products.elems ∨
        ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ t.next_groups.entries ∧
          sat k g = Result.ok true ∧ LoadsTo a.val gs mp := by
  constructor
  · intro h
    cases h with
    | here h => exact Or.inl h
    | next hmem hsat hrec => exact Or.inr ⟨_, _, hmem, hsat, hrec⟩
  · rintro (h | ⟨k, a, hmem, hsat, hrec⟩)
    · exact LoadsTo.here h
    · exact LoadsTo.next hmem hsat hrec

/-! ## §2 The insert loop

Four facts, all that the load's two directions need: the loop keeps every element it had
(*literal* membership — soundness reads this), it adds nothing but the new element (*literal* —
soundness writes this), the new element is in the answer up to `MemEq` (completeness), and
everything that was in the set still is up to `MemEq` (completeness). -/

theorem insertGo_total (he : core.cmp.Eq MTP)
    (hpe : ∀ (a b : MTP), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTP) :
    ∀ (l : List MTP), ∃ (b : Bool) (l' : List MTP),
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

/-- The insert loop's four facts, for an *arbitrary* `Eq` instance (`he`) whose comparison is
`eqMTP` (`heq`) — the proof needs no property of the instance at all. -/
theorem insertGo_spec (he : core.cmp.Eq MTP)
    (hpe : ∀ (a b : MTP), ∃ r, he.partialEqInst.eq a b = Result.ok r)
    (heq : ∀ a b, he.partialEqInst.eq a b = eqMTP a b) (t : MTP) :
    ∀ (l : List MTP) (pb : Bool) (pl : List MTP),
      indexmap.set.IndexSet._insertGo he t l = Result.ok (pb, pl) →
      (∀ x, x ∈ l → x ∈ pl) ∧
      (∀ x, x ∈ pl → x = t ∨ x ∈ l) ∧
      MemEq t pl ∧
      (∀ x, MemEq x l → MemEq x pl) := by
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
    · exact ⟨t, List.mem_singleton_self t, Or.inl rfl⟩
    · intro x hx
      rcases hx with ⟨y, hy, -⟩
      simp at hy
  | cons t' rest ih =>
    intro pb pl h
    obtain ⟨b, hb⟩ := hpe t t'
    cases b with
    | true =>
      -- the element is already there: nothing changes
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, ite_true,
        Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨fun x hx => hx, fun x hx => Or.inr hx, ⟨t', List.mem_cons_self, ?_⟩,
        fun x hx => hx⟩
      exact Or.inr (Or.inl (by rw [← heq]; exact hb))
    | false =>
      obtain ⟨br, lr, hpr⟩ := insertGo_total he hpe t rest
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
      · rcases ih3 with ⟨z, hz, hz'⟩
        exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
      · intro x hx
        rcases hx with ⟨z, hz, hz'⟩
        rcases List.mem_cons.mp hz with hz | hz
        · -- the element at the head is the one just inserted
          exact ⟨z, by rw [hz]; exact List.mem_cons_self, hz'⟩
        · exact ⟨z, List.mem_cons_of_mem _ (ih1 z hz), hz'⟩

theorem insertSet_spec (he : core.cmp.Eq MTP)
    (hpe : ∀ (a b : MTP), ∃ r, he.partialEqInst.eq a b = Result.ok r)
    (heq : ∀ a b, he.partialEqInst.eq a b = eqMTP a b)
    (m : IndexSetMTP) (t : MTP) (pb : Bool) (i : IndexSetMTP)
    (h : indexmap.set.IndexSet.insert
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash he
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t
        = Result.ok (pb, i)) :
    (∀ x, x ∈ m.elems → x ∈ i.elems) ∧
    (∀ x, x ∈ i.elems → x = t ∨ x ∈ m.elems) ∧
    MemEq t i.elems ∧
    (∀ x, MemEq x m.elems → MemEq x i.elems) := by
  obtain ⟨prb, prl, hpr⟩ := insertGo_total he hpe t m.elems
  rw [show indexmap.set.IndexSet.insert
        automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash he
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t
      = Aeneas.Std.bind (indexmap.set.IndexSet._insertGo he t m.elems)
          (fun pr => Result.ok (pr.1, { elems := pr.2 })) from rfl,
    hpr, Aeneas.Std.bind_ok] at h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact insertGo_spec he hpe heq t m.elems prb prl hpr

/-- `IndexSet::insert`'s answer, as a pair of components (so that the callers' `let` pattern can
be reduced by `change`). -/
theorem insertSet_total (m : IndexSetMTP) (t : MTP) :
    ∃ (b : Bool) (i : IndexSetMTP),
      indexmap.set.IndexSet.insert
        automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t
      = Result.ok (b, i) := by
  obtain ⟨r, hr⟩ := AutomataBuilder.InsertProductTotalSpecs.insertSetMTP_total m t
  exact ⟨r.1, r.2, hr⟩

/-! ## §3 The inner loop: `end_products`

The loop's two equation lemmas first (the iterator is a list, so its `next` is `rfl` and the
unfolding is a `rfl` check after the `let` is reduced), then the characterization. -/

theorem loop0_nil (ap : IndexSetMTP) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
      ({ elems := ([] : List MTP) } : SetIter) ap = Result.ok ap := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0.eq_1]
  have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := ([] : List MTP) } : SetIter) = Result.ok (none, { elems := [] }) := rfl
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  rfl

theorem loop0_cons (mp : MTP) (rest : List MTP) (ap : IndexSetMTP) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
        ({ elems := mp :: rest } : SetIter) ap
      = (do
          let mtp ←
            automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone mp
          let (_, ap1) ←
            indexmap.set.IndexSet.insert
              automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
              automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
              std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher ap mtp
          automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
            ({ elems := rest } : SetIter) ap1) := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0.eq_1]
  have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        ({ elems := mp :: rest } : SetIter) = Result.ok (some mp, { elems := rest }) := rfl
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  rfl

theorem loadLoop0_spec (l : List MTP) :
    ∀ (ap r : IndexSetMTP),
      automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
        ({ elems := l } : SetIter) ap = Result.ok r →
      (∀ x, x ∈ r.elems → x ∈ ap.elems ∨ x ∈ l) ∧
      (∀ x, MemEq x ap.elems → MemEq x r.elems) ∧
      (∀ x, x ∈ l → MemEq x r.elems) := by
  induction l with
  | nil =>
    intro ap r h
    rw [loop0_nil] at h
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨fun x hx => Or.inl hx, fun x hx => hx, ?_⟩
    intro x hx
    simp only [List.not_mem_nil] at hx
  | cons mp rest ih =>
    intro ap r h
    rw [loop0_cons] at h
    rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id, Aeneas.Std.bind_ok] at h
    obtain ⟨prb, prI, hpr⟩ := insertSet_total ap mp
    rw [hpr] at h
    simp only [Aeneas.Std.bind_ok] at h
    change automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
      ({ elems := rest } : SetIter) prI = Result.ok r at h
    obtain ⟨r2, hr2⟩ :=
      AutomataBuilder.LoadProductsTotalSpecs.loadLoop0_total rest prI
    rw [hr2] at h
    simp only [Result.ok.injEq] at h
    subst h
    obtain ⟨ha1, ha2, ha3, ha4⟩ :=
      insertSet_spec automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
        (fun a b => AutomataBuilder.ProductWritesSpecs.mtp_eq_total a b)
        (fun a b => rfl) ap mp prb prI hpr
    obtain ⟨ih1, ih2, ih3⟩ := ih prI r2 hr2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases ih1 x hx with hx | hx
      · rcases ha2 x hx with hx | hx
        · exact Or.inr (by rw [hx]; exact List.mem_cons_self)
        · exact Or.inl hx
      · exact Or.inr (List.mem_cons_of_mem _ hx)
    · intro x hx
      exact ih2 x (ha4 x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ih2 x ha3
      · exact ih3 x hx

/-! ## §4 The outer loop: `next_groups`

The loop keeps `current_group` and `next_groups` fixed; a step that matches descends *one* group
(`_load_matching_products` on `next_groups`), and a step that does not match contributes nothing.
So the characterization is §1's `loadsTo_cons` with the entries' list in place of the map. -/

theorem loop1_nil (ap : IndexSetMTP) (cg : OGT) (ng : Slice OGT) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
      ({ entries := ([] : List (OGT × ArcTrie)) } : MapIter) ap cg ng = Result.ok ap := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1.eq_1]
  have hnext
      : indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        ({ entries := ([] : List (OGT × ArcTrie)) } : MapIter)
      = Result.ok (none, { entries := [] }) := rfl
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  rfl

theorem loop1_cons (og : OGT) (nt : ArcTrie) (rest : List (OGT × ArcTrie))
    (ap : IndexSetMTP) (cg : OGT) (ng : Slice OGT) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := (og, nt) :: rest } : MapIter) ap cg ng
      = (do
          let b ← sat og cg
          if b then
            (do
              let mtpt ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global nt
              let ap1 ←
                automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
                  mtpt ng ap
              automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
                ({ entries := rest } : MapIter) ap1 cg ng)
          else
            automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
              ({ entries := rest } : MapIter) ap cg ng) := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1.eq_1]
  have hnext
      : indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        ({ entries := (og, nt) :: rest } : MapIter)
      = Result.ok (some (og, nt), { entries := rest }) := rfl
  rw [hnext]
  simp only [Aeneas.Std.bind_ok]
  rfl

theorem sat_total (a b : OGT) : ∃ r : Bool, sat a b = Result.ok r :=
  AutomataBuilder.LoadProductsTotalSpecs.satisfiable_with_total a b

theorem loop1_false (og : OGT) (nt : ArcTrie) (rest : List (OGT × ArcTrie))
    (ap : IndexSetMTP) (cg : OGT) (ng : Slice OGT)
    (hb : sat og cg = Result.ok false) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := (og, nt) :: rest } : MapIter) ap cg ng
      = automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := rest } : MapIter) ap cg ng := by
  rw [loop1_cons, hb, Aeneas.Std.bind_ok]
  simp

theorem loop1_true (og : OGT) (nt : ArcTrie) (rest : List (OGT × ArcTrie))
    (ap : IndexSetMTP) (cg : OGT) (ng : Slice OGT)
    (hb : sat og cg = Result.ok true) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := (og, nt) :: rest } : MapIter) ap cg ng
      = (do
          let mtpt ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global nt
          let ap1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
              mtpt ng ap
          automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
            ({ entries := rest } : MapIter) ap1 cg ng) := by
  rw [loop1_cons, hb, Aeneas.Std.bind_ok]
  simp

theorem loadLoop1_spec (N : Nat)
    (hsound : ∀ (self : Trie) (gp : Slice OGT) (ap r : IndexSetMTP), gp.val.length < N →
      automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
        self gp ap = Result.ok r →
      ∀ x, x ∈ r.elems → x ∈ ap.elems ∨ LoadsTo self gp.val x)
    (hcomplete : ∀ (self : Trie) (gp : Slice OGT) (ap r : IndexSetMTP), gp.val.length < N →
      automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
        self gp ap = Result.ok r →
      ∀ x, MemEq x ap.elems ∨ LoadsTo self gp.val x → MemEq x r.elems) :
    ∀ (l : List (OGT × ArcTrie)) (ap r : IndexSetMTP) (cg : OGT) (ng : Slice OGT),
      ng.val.length < N →
      automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := l } : MapIter) ap cg ng = Result.ok r →
      (∀ x, x ∈ r.elems → x ∈ ap.elems ∨
        ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ l ∧ sat k cg = Result.ok true ∧
          LoadsTo a.val ng.val x) ∧
      (∀ x, (MemEq x ap.elems ∨
        ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ l ∧ sat k cg = Result.ok true ∧
          LoadsTo a.val ng.val x) → MemEq x r.elems) := by
  intro l
  induction l with
  | nil =>
    intro ap r cg ng _ h
    rw [loop1_nil] at h
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Or.inl hx
    · intro x hx
      rcases hx with hx | ⟨k, a, hmem, -⟩
      · exact hx
      · exact absurd hmem List.not_mem_nil
  | cons p rest ih =>
    obtain ⟨og, nt⟩ := p
    intro ap r cg ng hlt h
    obtain ⟨bv, hb⟩ := sat_total og cg
    cases bv with
    | false =>
      rw [loop1_false og nt rest ap cg ng hb] at h
      obtain ⟨ih1, ih2⟩ := ih ap r cg ng hlt h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases ih1 x hx with hx | ⟨k, a, hmem, hsat, hrec⟩
        · exact Or.inl hx
        · exact Or.inr ⟨k, a, List.mem_cons_of_mem _ hmem, hsat, hrec⟩
      · intro x hx
        rcases hx with hx | ⟨k, a, hmem, hsat, hrec⟩
        · exact ih2 x (Or.inl hx)
        · rcases List.mem_cons.mp hmem with heq | hmem
          · obtain ⟨rfl, rfl⟩ := heq
            rw [hb] at hsat
            simp only [Result.ok.injEq, Bool.false_eq_true] at hsat
          · exact ih2 x (Or.inr ⟨k, a, hmem, hsat, hrec⟩)
    | true =>
      rw [loop1_true og nt rest ap cg ng hb] at h
      rw [show alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global nt
          = Result.ok nt.val from rfl, Aeneas.Std.bind_ok] at h
      obtain ⟨ap1, hap1⟩ :=
        AutomataBuilder.LoadProductsTotalSpecs.load_total ng.val.length nt.val ng ap rfl
      rw [hap1] at h
      simp only [Aeneas.Std.bind_ok] at h
      change automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
        ({ entries := rest } : MapIter) ap1 cg ng = Result.ok r at h
      obtain ⟨ih1, ih2⟩ := ih ap1 r cg ng hlt h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases ih1 x hx with hx | ⟨k, a, hmem, hsat', hrec⟩
        · rcases hsound nt.val ng ap ap1 hlt hap1 x hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr ⟨og, nt, List.mem_cons_self, hb, hx⟩
        · exact Or.inr ⟨k, a, List.mem_cons_of_mem _ hmem, hsat', hrec⟩
      · intro x hx
        rcases hx with hx | ⟨k, a, hmem, hsat', hrec⟩
        · exact ih2 x (Or.inl (hcomplete nt.val ng ap ap1 hlt hap1 x (Or.inl hx)))
        · rcases List.mem_cons.mp hmem with heq | hmem
          · obtain ⟨rfl, rfl⟩ := heq
            exact ih2 x (Or.inl (hcomplete nt.val ng ap ap1 hlt hap1 x (Or.inr hrec)))
          · exact ih2 x (Or.inr ⟨k, a, hmem, hsat', hrec⟩)

/-! ## §5 The descent: `_load_matching_products`

Two goal-directed equation lemmas (the function unfolds to the `end_products` loop, then
`split_first` on the path, then the `next_groups` loop), and then both directions at once by
strong induction on the path length: the recursive call is on `next_groups`, one element shorter,
and the two halves of the statement feed each other (the completeness half of the child is what
makes a matching child's products reachable). -/

theorem load_nil (self : Trie) (gp : Slice OGT) (ap r0 : IndexSetMTP)
    (hgp : gp.val = [])
    (hr0 : automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
      ({ elems := self.end_products.elems } : SetIter) ap = Result.ok r0) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
      self gp ap = Result.ok r0 := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products.eq_1]
  rw [show indexmap.set.IndexSet.iter self.end_products
      = Result.ok { elems := self.end_products.elems } from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [hr0]
  simp only [Aeneas.Std.bind_ok]
  rw [AutomataBuilder.TrieExternalsSpecs.splitFirst_nil gp hgp]
  simp only [Aeneas.Std.bind_ok]

theorem load_cons (self : Trie) (gp : Slice OGT) (head : OGT) (ng : Slice OGT)
    (ap r0 r1 : IndexSetMTP)
    (hsplit : core.slice.Slice.split_first gp = Result.ok (some (head, ng)))
    (hr0 : automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
      ({ elems := self.end_products.elems } : SetIter) ap = Result.ok r0)
    (hr1 : automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
      ({ entries := self.next_groups.entries } : MapIter) r0 head ng = Result.ok r1) :
    automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
      self gp ap = Result.ok r1 := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products.eq_1]
  rw [show indexmap.set.IndexSet.iter self.end_products
      = Result.ok { elems := self.end_products.elems } from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [hr0]
  simp only [Aeneas.Std.bind_ok]
  rw [hsplit]
  simp only [Aeneas.Std.bind_ok]
  rw [show indexmap.map.IndexMap.iter self.next_groups
      = Result.ok { entries := self.next_groups.entries } from rfl]
  simp only [Aeneas.Std.bind_ok]
  exact hr1

theorem load_spec (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (ap r : IndexSetMTP), gp.val.length = n →
      automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
        self gp ap = Result.ok r →
      (∀ x, x ∈ r.elems → x ∈ ap.elems ∨ LoadsTo self gp.val x) ∧
      (∀ x, MemEq x ap.elems ∨ LoadsTo self gp.val x → MemEq x r.elems) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp ap r hlen h
    obtain ⟨r0, hr0⟩ :=
      AutomataBuilder.LoadProductsTotalSpecs.loadLoop0_total self.end_products.elems ap
    obtain ⟨h0s, h0c, h0i⟩ := loadLoop0_spec self.end_products.elems ap r0 hr0
    cases hgp : gp.val with
    | nil =>
      rw [load_nil self gp ap r0 hgp hr0] at h
      simp only [Result.ok.injEq] at h
      subst h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases h0s x hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (loadsTo_nil.mpr hx)
      · intro x hx
        rcases hx with hx | hx
        · exact h0c x hx
        · exact h0i x (loadsTo_nil.mp hx)
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        AutomataBuilder.TrieExternalsSpecs.splitFirst_cons_val gp head rest hgp
      have hlt : ng.val.length < n := by
        have h1 : ng.val.length = rest.length := by rw [hngval]
        have h2 := hlen
        rw [hgp] at h2
        simp only [List.length_cons] at h2
        omega
      obtain ⟨r1, hr1⟩ :=
        AutomataBuilder.LoadProductsTotalSpecs.loadLoop1_total n
          (fun mtpt ng' ap' hlt' =>
            AutomataBuilder.LoadProductsTotalSpecs.load_total ng'.val.length mtpt ng' ap' rfl)
          self.next_groups.entries r0 head ng hlt
      rw [load_cons self gp head ng ap r0 r1 hsplit hr0 hr1] at h
      simp only [Result.ok.injEq] at h
      subst h
      obtain ⟨h1s, h1c⟩ := loadLoop1_spec n
        (fun self' gp' ap' r' hlt' h' => (ih gp'.val.length hlt' self' gp' ap' r' rfl h').1)
        (fun self' gp' ap' r' hlt' h' => (ih gp'.val.length hlt' self' gp' ap' r' rfl h').2)
        self.next_groups.entries r0 r1 head ng hlt hr1
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases h1s x hx with hx | ⟨k, a, hmem, hsat, hrec⟩
        · rcases h0s x hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (loadsTo_cons.mpr (Or.inl hx))
        · exact Or.inr (loadsTo_cons.mpr
            (Or.inr ⟨k, a, hmem, hsat, hngval ▸ hrec⟩))
      · intro x hx
        apply h1c x
        rcases hx with hx | hx
        · exact Or.inl (h0c x hx)
        · rcases loadsTo_cons.mp hx with hx | ⟨k, a, hmem, hsat, hrec⟩
          · exact Or.inl (h0i x hx)
          · exact Or.inr ⟨k, a, hmem, hsat, hngval.symm ▸ hrec⟩

/-! ## §6 The entry points, and the query path -/

/-- The path the load descends along for a term list: `create_group_path`'s answer.  The code's
grouping is a `Result`, so the path is extracted with a choice — the answer is unique because the
function is (`create_group_path_total`). -/
noncomputable def queryPathFor (terms : Slice MTT) : List OGT :=
  (alloc.vec.Vec.deref
    (Classical.choose
      (AutomataBuilder.InsertProductTotalSpecs.create_group_path_total terms))).val

theorem queryPathFor_spec (terms : Slice MTT) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path terms
      = Result.ok (Classical.choose
          (AutomataBuilder.InsertProductTotalSpecs.create_group_path_total terms)) :=
  Classical.choose_spec
    (AutomataBuilder.InsertProductTotalSpecs.create_group_path_total terms)

theorem loadForTerms_spec (self : Trie) (terms : Slice MTT) (mps : IndexSetMTP)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
      self terms = Result.ok mps) :
    (∀ x, x ∈ mps.elems → LoadsTo self (queryPathFor terms) x) ∧
    (∀ x, LoadsTo self (queryPathFor terms) x → MemEq x mps.elems) := by
  rw [show
      automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
          self terms = (do
        let group_path ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path terms
        let all_products ← indexmap.set.IndexSetTRandomState.new MTP
        let s := alloc.vec.Vec.deref group_path
        automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
          self s all_products) from rfl,
    queryPathFor_spec terms, Aeneas.Std.bind_ok] at h
  rw [show indexmap.set.IndexSetTRandomState.new MTP
      = Result.ok (⟨[]⟩ : IndexSetMTP) from rfl, Aeneas.Std.bind_ok] at h
  obtain ⟨hs, hc⟩ := load_spec (queryPathFor terms).length self
    (alloc.vec.Vec.deref (Classical.choose
      (AutomataBuilder.InsertProductTotalSpecs.create_group_path_total terms))) ⟨[]⟩ mps
    rfl h
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hs x hx with hx | hx
    · exact absurd hx (by simp)
    · exact hx
  · intro x hx
    exact hc x (Or.inr hx)

/-- The load's query path for a product. -/
noncomputable def queryPath (product : MTP) : List OGT :=
  queryPathFor (alloc.vec.Vec.deref product._terms)

/-- **`load_matching_products`' semantics**: the products it answers with are exactly the trie's
products stored at a position the product's group path reaches — literally in one direction, and
up to the set's key equality in the other. -/
theorem loadMatchingProducts_spec (self : Trie) (product : MTP) (mps : IndexSetMTP)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      self product = Result.ok mps) :
    (∀ x, x ∈ mps.elems → LoadsTo self (queryPath product) x) ∧
    (∀ x, LoadsTo self (queryPath product) x → MemEq x mps.elems) := by
  rw [show automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
        self product
      = automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
        self (alloc.vec.Vec.deref product._terms) from rfl] at h
  exact loadForTerms_spec self (alloc.vec.Vec.deref product._terms) mps h

/-- **Soundness**: every product the load returns is stored in the trie. -/
theorem loadsTo_of_matching_products (self : Trie) (product : MTP) (mps : IndexSetMTP)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      self product = Result.ok mps) :
    ∀ x, x ∈ mps.elems → LoadsTo self (queryPath product) x :=
  (loadMatchingProducts_spec self product mps h).1

/-! ## §7 The trie's stored products -/

/-- **The trie's contents**: a product is stored in the trie somewhere (the traversal forgets the
keys — `loadsTo_storedIn` below is the forgetful map from `LoadsTo`). -/
inductive StoredIn : Trie → MTP → Prop where
  | here {t : Trie} {mp : MTP} (h : mp ∈ t.end_products.elems) : StoredIn t mp
  | next {t : Trie} {k : OGT} {a : ArcTrie} {mp : MTP}
      (hmem : (k, a) ∈ t.next_groups.entries) (h : StoredIn a.val mp) : StoredIn t mp

theorem loadsTo_storedIn {t : Trie} {gp : List OGT} {mp : MTP} (h : LoadsTo t gp mp) :
    StoredIn t mp := by
  induction h with
  | here h => exact StoredIn.here h
  | next hmem _ _ ih => exact StoredIn.next hmem ih

/-- The load's answer is contained in the trie's contents. -/
theorem storedIn_of_mem_load (self : Trie) (product : MTP) (mps : IndexSetMTP)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      self product = Result.ok mps) :
    ∀ x, x ∈ mps.elems → StoredIn self x :=
  fun x hx => loadsTo_storedIn (loadsTo_of_matching_products self product mps h x hx)

end AutomataBuilder.LoadProductsContentsSpecs
