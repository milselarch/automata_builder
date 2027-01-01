/-
**`_load_matching_products` is total** — the last residue of the combo step.

`CompileTapesRefinement.LoadProductsTotal` asks that the preexisting-products trie's
`load_matching_products` answer with a *value* for every product (`ProductWritesSpecs` restates it
because of a module cycle).  It is the one `partial_fixpoint` recursion left on the combo step's
path — `_apply_matching_product_writes` is the only consumer, and it uses it for nothing but
totality — and every session since 87 carried it as a hypothesis.

It is a theorem, **with no hypothesis at all**.  The one thing that was missing was the model's
`Arc::deref`: it was an `axiom : Arc T → Result T` (`FunsExternal.lean:2914`) — the model said
nothing whatsoever about it, so the descent into a child trie could not be known to succeed.  It
is now *modelled* as `ok a.val`, exactly like its neighbours `Arc::new` (`ok ⟨t⟩`) and
`Arc::make_mut` (`ok (a.val, …)`); `Arc` is a one-field structure holding the value, and `&Arc<T>`'s
deref is a shared borrow that cannot fail.

The proof is the shape of `InsertProductTotalSpecs` §7's `_insert_group_path_total` — strong
induction on `group_path.val.length` — because every recursive call of the load is on
`next_groups`, the *tail* of the path (`slice.split_first` returns `s.drop 1`).  The two loops are
inductions on their own iterators, which need no hypothesis at all: `indexmap`'s iterators are
modelled as their remaining binding lists, so `next` is `rfl` and each step is the head/tail of a
list.

Sections:

§0 `Arc::deref`'s value (a `rfl`), the one thing the model had left open;
§1 `_load_matching_products_loop0` (over `end_products`);
§2 `satisfiable_with` (the `IndexMap` key comparison, through `Eq` on `Option I64`);
§3 `_load_matching_products_loop1` (over `next_groups`; its recursive calls are §4's hypothesis);
§4 `_load_matching_products` (the strong induction);
§5 `load_matching_products_for_terms` (`create_group_path`'s totality is
   `InsertProductTotalSpecs.create_group_path_total`);
§6 `load_matching_products`;
§7 the residue itself, at `CompileTapesRefinement.LoadProductsTotal`.

Note on `partial_fixpoint`: these definitions come with *unconditional* equation lemmas
(`eq_1`/`eq_def`, generated from `Order.fix_eq`), so unfolding them needs no measure; the measure
is needed only to justify the induction of §4, which is why it is an explicit `Nat` there.
-/
import AutomataBuilder.CompileTapesRefinement
import AutomataBuilder.InsertProductTotalSpecs
import AutomataBuilder.RepresentabilitySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.LoadProductsTotalSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ArcTrie := alloc.sync.Arc Trie
abbrev IndexSetMTP := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev HSet := std.hash.random.RandomState

/-! ## §0 The one thing the model had left open: `Arc::deref` -/

/-- **The model's `Arc::deref` answers with the pointee** (session 96: it used to be an `axiom`,
which is why the trie's descent could not be shown total). -/
theorem arcDeref_total {T : Type _} (a : alloc.sync.Arc T) :
    ∃ t : T, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = Result.ok t :=
  ⟨a.val, rfl⟩

/-! ## §1 The inner loop: `end_products` -/

/-- **`loop0` is total**: it walks the trie's own `end_products` set and inserts each product
(`IndexSet::insert` is total — `InsertProductTotalSpecs.insertSetMTP_total` — and `clone` is the
identity). -/
theorem loadLoop0_total (l : List MTP) :
    ∀ (ap : IndexSetMTP),
      ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0
        { elems := l } ap = Result.ok r := by
  induction l with
  | nil =>
    intro ap
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0.eq_1]
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := ([] : List MTP) } : indexmap.set.iter.Iter MTP)
        = Result.ok (none, { elems := [] }) := rfl
    rw [hnext]
    exact ⟨ap, by simp⟩
  | cons mp rest ih =>
    intro ap
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop0.eq_1]
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := mp :: rest } : indexmap.set.iter.Iter MTP)
        = Result.ok (some mp, { elems := rest }) := rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id]
    simp only [Aeneas.Std.bind_ok]
    obtain ⟨r, hr⟩ := AutomataBuilder.InsertProductTotalSpecs.insertSetMTP_total ap mp
    rw [hr]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    obtain ⟨r2, hr2⟩ := ih r.2
    exact ⟨r2, hr2⟩

/-! ## §2 The key comparison: `OffsetGroupedTerms::satisfiable_with` -/

/-- `PartialEq::ne` on `Option I64` is total (`Option::eq` is `FunsExternal`'s model, so this is
`InsertProductTotalSpecs.optionEq_total` under `ne.default`). -/
theorem satNe_total (x y : Option Std.I64) : ∃ c,
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) x y
      = Result.ok c := by
  obtain ⟨c, hc⟩ := AutomataBuilder.InsertProductTotalSpecs.optionEq_total
    core.cmp.PartialEqI64 (fun a b => ⟨_, rfl⟩) x y
  refine ⟨!c, ?_⟩
  cases c <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hc]

/-- **`satisfiable_with` is total**: the offsets are compared (`ne` above), and on equality the
terms are (`RepresentabilitySpecs.terms_satisfiable_with_eq`, which is `terms_satisfiable_with`'s
value). -/
theorem satisfiable_with_total (a b : OGT) :
    ∃ r : Bool, automata.multi_tape_product_trie.OffsetGroupedTerms.satisfiable_with a b
      = Result.ok r := by
  obtain ⟨c, hc⟩ := satNe_total a.offset b.offset
  rw [show automata.multi_tape_product_trie.OffsetGroupedTerms.satisfiable_with a b = (do
      let nv ← core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqI64) a.offset b.offset
      if nv then Result.ok false
      else
        let s := alloc.vec.Vec.deref a.terms
        let s1 := alloc.vec.Vec.deref b.terms
        automata.multi_tape_product_trie.terms_satisfiable_with s s1) from rfl,
    hc, Aeneas.Std.bind_ok]
  cases c with
  | false =>
    exact ⟨_, AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq _ _⟩
  | true => exact ⟨false, by simp⟩

/-! ## §3 The outer loop: `next_groups` -/

/-- **`loop1` is total**, given the descent's totality (`hrec`) below the path length bound `N`
(the loop keeps `next_groups` fixed, so the bound is the same at every step).  Each step either
skips the child (`satisfiable_with` false) or derefs it (§0), loads it (`hrec`) and continues on
the iterator's tail. -/
theorem loadLoop1_total (N : Nat)
    (hrec : ∀ (self : Trie) (gp : Slice OGT) (ap : IndexSetMTP), gp.val.length < N →
      ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
        self gp ap = Result.ok r) :
    ∀ (l : List (OGT × ArcTrie)),
      ∀ (ap : IndexSetMTP) (cg : OGT) (ng : Slice OGT), ng.val.length < N →
        ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1
          { entries := l } ap cg ng = Result.ok r := by
  intro l
  induction l with
  | nil =>
    intro ap cg ng _
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1.eq_1]
    have hnext
        : indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := ([] : List (OGT × ArcTrie)) } : indexmap.map.iter.Iter OGT ArcTrie)
        = Result.ok (none, { entries := [] }) := rfl
    rw [hnext]
    exact ⟨ap, by simp⟩
  | cons p rest ih =>
    obtain ⟨og, nt⟩ := p
    intro ap cg ng hlt
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products_loop1.eq_1]
    have hnext
        : indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := (og, nt) :: rest } : indexmap.map.iter.Iter OGT ArcTrie)
        = Result.ok (some (og, nt), { entries := rest }) := rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    obtain ⟨bv, hb⟩ := satisfiable_with_total og cg
    cases bv with
    | false =>
      rw [hb, Aeneas.Std.bind_ok]
      exact ih ap cg ng hlt
    | true =>
      rw [hb, Aeneas.Std.bind_ok]
      obtain ⟨mtpt, hd⟩ := arcDeref_total nt
      rw [hd, Aeneas.Std.bind_ok]
      obtain ⟨ap1, hap1⟩ := hrec mtpt ng ap hlt
      rw [hap1, Aeneas.Std.bind_ok]
      exact ih ap1 cg ng hlt

/-! ## §4 The descent -/

/-- **`_load_matching_products` is total**, by strong induction on the path length: the two loops
are §1 and §3, and the only recursive call passes `next_groups`, one element shorter. -/
theorem load_total (n : Nat) :
    ∀ (self : Trie) (gp : Slice OGT) (ap : IndexSetMTP), gp.val.length = n →
      ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
        self gp ap = Result.ok r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self gp ap hlen
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products.eq_1]
    rw [show indexmap.set.IndexSet.iter self.end_products
        = Result.ok { elems := self.end_products.elems } from rfl]
    simp only [Aeneas.Std.bind_ok]
    obtain ⟨r0, hr0⟩ := loadLoop0_total self.end_products.elems ap
    rw [hr0]
    simp only [Aeneas.Std.bind_ok]
    cases hgp : gp.val with
    | nil =>
      rw [AutomataBuilder.TrieExternalsSpecs.splitFirst_nil gp hgp]
      simp only [Aeneas.Std.bind_ok]
      exact ⟨r0, rfl⟩
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        AutomataBuilder.TrieExternalsSpecs.splitFirst_cons_val gp head rest hgp
      rw [hsplit]
      simp only [Aeneas.Std.bind_ok]
      rw [show indexmap.map.IndexMap.iter self.next_groups
          = Result.ok { entries := self.next_groups.entries } from rfl]
      simp only [Aeneas.Std.bind_ok]
      have hlt : ng.val.length < n := by
        have h1 : ng.val.length = rest.length := by rw [hngval]
        have h2 := hlen
        rw [hgp] at h2
        simp only [List.length_cons] at h2
        omega
      obtain ⟨r1, hr1⟩ := loadLoop1_total n
        (fun mtpt ng' ap' hlt' => ih ng'.val.length hlt' mtpt ng' ap' rfl)
        self.next_groups.entries r0 head ng hlt
      exact ⟨r1, hr1⟩

/-- `Vec::deref` keeps the contents (`RemapCodeGlue.deref_val` at a general element type). -/
theorem deref_val {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.from_val]

/-! ## §5 `load_matching_products_for_terms` -/

/-- The entry point of the load: `create_group_path` (total, `InsertProductTotalSpecs` §6), the
empty product set (`rfl`) and §4 on the path it produced. -/
theorem loadForTerms_total (self : Trie) (terms : Slice MTT) :
    ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
      self terms = Result.ok r := by
  obtain ⟨gp, hgp⟩ := AutomataBuilder.InsertProductTotalSpecs.create_group_path_total terms
  rw [show
      automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
          self terms = (do
        let group_path ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path terms
        let all_products ← indexmap.set.IndexSetTRandomState.new MTP
        let s := alloc.vec.Vec.deref group_path
        automata.multi_tape_product_trie.MultiTapeProductTrie._load_matching_products
          self s all_products) from rfl,
    hgp, Aeneas.Std.bind_ok]
  simp only [indexmap.set.IndexSetTRandomState.new, Aeneas.Std.bind_ok]
  exact load_total gp.val.length self (alloc.vec.Vec.deref gp) ⟨[]⟩
    (by rw [deref_val gp])

/-! ## §6 `load_matching_products` -/

/-- The residue's own function: `Vec::deref` the terms (`rfl`, it cannot fail) and §5. -/
theorem loadMatchingProducts_total (self : Trie) (product : MTP) :
    ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      self product = Result.ok r := by
  rw [show automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
        self product
      = automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products_for_terms
        self (alloc.vec.Vec.deref product._terms) from rfl]
  exact loadForTerms_total self _

/-! ## §7 The residue, proved -/

/-- **`LoadProductsTotal` is a theorem**, unconditionally. -/
theorem loadProductsTotal (pre : Trie) :
    AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre :=
  fun product => loadMatchingProducts_total pre product

/-- The `ProductWritesSpecs` copy of the same statement (it lives there for a module cycle). -/
theorem loadProductsTotal' (pre : Trie) :
    AutomataBuilder.ProductWritesSpecs.LoadProductsTotal pre :=
  fun product => loadMatchingProducts_total pre product

end AutomataBuilder.LoadProductsTotalSpecs
