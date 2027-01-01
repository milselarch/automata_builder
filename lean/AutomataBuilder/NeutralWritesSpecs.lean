/-
**The value half of `WritesIn`, stage 1: `build_product_same_writes_map`'s tables are the products'
own position-0 states.**

`WritesIn pwm pw p` is the conjunction of two halves.  Session 105 left `hval` — the *value* half at
the map `compile_tapes` reads — as the last premise of the container chain:

    ∀ p w, KeyPresent pwm2 p → get pwm2 p = .Ok (some w) → ∀ (k, v) ∈ w.entries,
      lookupBy eqU16 k pw.entries = some v

`pwm2` is the merge of *two* maps, and each installs its tables from a different source:

| map | whose table is installed | what it is |
|---|---|---|
| `val3 = build_product_same_writes_map overlaps pre` | root products — the neutral products, i.e. every combination of tape states at the offsets the exclusions leave | `insert_neutral_product`: one `_insert` per **position-0 term**, of that term's own `(tape_no, cell_state)` |
| `epw = _insert_extended_products …` | extended products | `get_multi_tape_writes_for(source)`, i.e. the *source* product's table in the analysis' map |

This module proves the first row's shape — the *identity write* — at the container level, and
reduces the value half at such a table to a statement about the product's terms:

    NeutralTable p w  :=  ∀ e ∈ w.entries, ∃ t ∈ p._terms.val, t.position = 0 ∧ t.state = e
    NeutralTables pwm :=  every binding (k, w) of `pwm` has `NeutralTable k w`

`build_product_same_writes_map_neutral` proves `NeutralTables val3` from the code (the `new` map is
empty, and both root loops run `insert_neutral_product`).  Then

    table_covered_of_neutral :  NeutralTable k w → PairsCovered pw k → every entry of `w` is a
                                binding of `pw` with the same value

where `PairsCovered pw k` is the *state-level* residue: `pw` already binds each of the product's
position-0 states.  So the value half's `val3` side no longer mentions a table built by the
compiler; what is left is a statement about `MultiTapeTerm`s.

Two things this module deliberately does not do, both named in the next session's ledger:

* the `epw` side above — its tables come from `prod_to_state_map`, so the reduction needs *which
  product's* table each extended product inherits (`build_extended_products_for`'s
  `writing_products`, which is where the compiler itself checks coherence, erroring with
  `ConflictingWrites` when two simultaneously-satisfiable products write different states on one
  tape).  That relation is not yet defined in the tree;
* the merge step (`get pwm2 p`'s table is `epw`'s table ∪ `val3`'s table at `p`'s class), which is a
  container induction of the same shape as §2–§3 of `ProductWritesMapUniqSpecs`
  (`_insert_writes`/`merge` *entries* rather than classes).

Sections: §0 the three predicates; §1 `mpBEq` transports a product's position-0 states (the
product equality is `termBEq` pointwise, which decides `position`/`state`); §2 the list lemmas
(`insertBy`, `entryInsert`, `entryIndexBy`); §3 one `ProductToStateMap::insert`; §4 `_insert` and
`insert_neutral_product`'s loop; §5 `build_product_same_writes_map`; §6 the reduction
(`table_covered_of_neutral`, `get_covered_of_neutral`).

### What the `val3` residue reads at the endpoint

`WriteTableAgreesStateEqMapSpecs.WritesOfState` makes the *query* product's table the singleton
`writes = [(out.tape_no, out.tape_cell_state)]` (the analysis' output state for the expression the
product occurs in).  So §6's `PairsCovered pw k` at the endpoint is not a bookkeeping fact: since
`val3`'s table for a root product has **one entry per tape** (`combo_to_group` puts one term per
tape at the offset, and `insert_neutral_product` writes every position-0 term), the residue says a
root product that a combo of the *query* matches has at most the query's single write — i.e. the
products in a class agree on the tape and the state they write.  That is exactly the coherence the
compiler checks *at extension time*: `build_extended_products_for` walks
`writing_products = [source] ++ product_exclusions.search_all_nested_products()` and errors with
`CompileTapesError::ConflictingWrites` when two of them are simultaneously satisfiable
(`terms_satisfiable_with`) and write different cell states on one tape.  So the `epw` half's natural
premise is that check, not an unprovable semantic claim about `sem`; what is missing in the tree is
a definition of "`p` is an extension of `q`" (`build_extended_products_for`'s `flat_terms` odometer)
and a proof that the pass's inserts inherit the source's table.

### What is left

    val3's tables are identity writes                                        §5 (theorem)
    a table covered by `pw` ⟸ `PairsCovered pw` at its key                   §6 (theorem)
    get pwm2 p's table = epw's table ∪ val3's table at p's class             container (§2–§3 shape)
    epw's table for an extended product = its source's table in pwm0         the relation above
    `PairsCovered pw` at the products the query matches                       the analysis' coherence
-/
import AutomataBuilder.ProductWritesMergeSpecs
import AutomataBuilder.ProductWritesGetSpecs
import AutomataBuilder.ProductCopySpecs
import AutomataBuilder.ReverseStateEqMapUniqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.NeutralWritesSpecs

noncomputable section

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev TermIter := alloc.vec.into_iter.IntoIter MTT
abbrev RootIter := core.slice.iter.Iter MTP
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev ResUnit := core.result.Result Unit PWE

open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ResultLaws

/-- The map's binding list. -/
abbrev Bindings (self : PWM) : List (MTP × WriteMap) :=
  self.prod_to_state_map.prod_to_state_map.entries

/-! ## §0 The three predicates -/

/-- **A product's own position-0 state** — one of the writes `insert_neutral_product` installs. -/
def Pos0State (p : MTP) (e : Std.U16 × Std.U32) : Prop :=
  ∃ t ∈ p._terms.val, t.position = 0#i64 ∧ t.state = e

/-- **The table is the product's identity write**: every binding of it is a state the product
itself carries at position 0. -/
def NeutralTable (p : MTP) (w : WriteMap) : Prop :=
  ∀ e ∈ w.entries, Pos0State p e

/-- **Every table in the map is a product's identity write.**  The witness product is the binding's
own key (the map stores the key it was handed, which is `MultiTapeProduct::copy product` — the
product itself, `ProductCopySpecs.product_copy_eq`). -/
def NeutralTables (self : PWM) : Prop :=
  ∀ k w, (k, w) ∈ Bindings self → NeutralTable k w

/-- **`pw` binds each of the product's position-0 states** — the value half's residue once the
table is known to be the identity write: no map the compiler builds occurs in it. -/
def PairsCovered (pw : WriteMap) (p : MTP) : Prop :=
  ∀ e : Std.U16 × Std.U32, Pos0State p e →
    AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 e.1 pw.entries = some e.2

/-! ## §1 `mpBEq` transports the position-0 states

`mpBEq` is `eqList termBEq` over the term lists, and `termBEq` decides the same two fields the term
comparison looks at (`position`, then the `(u16, u32)` state) — so a binding's class can be changed
by a later insert for the *same* class without losing the entries' provenance. -/

/-- `termBEq` decides `position` and `state`. -/
theorem termBEq_pos_state {a b : MTT}
    (h : AutomataBuilder.MTProductOrdSpecs.termBEq a b = true) :
    a.position = b.position ∧ a.state = b.state := by
  simpa only [AutomataBuilder.MTProductOrdSpecs.termBEq, Bool.and_eq_true, decide_eq_true_eq]
    using h

/-- **`eqList` matches the terms pointwise.** -/
theorem mem_of_eqList {l₁ l₂ : List MTT}
    (h : AutomataBuilder.KeyEqSpecs.eqList AutomataBuilder.MTProductOrdSpecs.termBEq l₁ l₂
      = true) :
    ∀ t ∈ l₁, ∃ t' ∈ l₂, t'.position = t.position ∧ t'.state = t.state := by
  induction l₁ generalizing l₂ with
  | nil => intro t ht; exact absurd ht (List.not_mem_nil)
  | cons a rest ih =>
    intro t ht
    cases l₂ with
    | nil => simp only [AutomataBuilder.KeyEqSpecs.eqList, reduceCtorEq] at h
    | cons b bs =>
      simp only [AutomataBuilder.KeyEqSpecs.eqList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ⟨b, List.mem_cons_self, (termBEq_pos_state h.1).1.symm,
          (termBEq_pos_state h.1).2.symm⟩
      · obtain ⟨t', ht', hp, hs⟩ := ih h.2 t hmem
        exact ⟨t', List.mem_cons_of_mem _ ht', hp, hs⟩

/-- **`mpBEq`-equal products carry the same position-0 states** — the transport a class-preserving
insert needs (`ProductToStateMap::insert` records the *query* key at the class's position). -/
theorem pos0State_of_mpBEq {p q : MTP}
    (h : AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true) {e : Std.U16 × Std.U32}
    (he : Pos0State p e) : Pos0State q e := by
  obtain ⟨t, ht, hpos, hst⟩ := he
  obtain ⟨t', ht', hp, hs⟩ := mem_of_eqList h t ht
  exact ⟨t', ht', by rw [hp, hpos], by rw [hs, hst]⟩

theorem pos0State_of_mpBEq' {p q : MTP}
    (h : AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true) {e : Std.U16 × Std.U32}
    (he : Pos0State q e) : Pos0State p e :=
  pos0State_of_mpBEq
    (by rw [AutomataBuilder.ProductToStateMapUniqSpecs.mpBEq_symm]; exact h) he

/-! ## §2 The list lemmas

Three pure-list facts about the `BTreeMap` model's insert (`MapSpecs.insertBy`), the `IndexMap`
model's `entryInsert` and the scan `entryIndexBy`. -/

/-- `insertBy` keeps every old entry, and an entry it added is at the class it inserted (with the
inserted value).  Note the key of a replaced entry stays the *old* one: the `BTreeMap` model keeps
the first key it saw at each class. -/
theorem mem_insertBy {K V : Type _} (eq : K → K → Bool) (hrefl : ∀ a, eq a a = true)
    (k : K) (v : V) :
    ∀ es : List (K × V), ∀ e ∈ (AutomataBuilder.MapSpecs.insertBy eq k v es).2,
      (eq k e.1 = true ∧ e.2 = v) ∨ e ∈ es := by
  intro es
  induction es with
  | nil =>
    intro e he
    have h1 : e = (k, v) := by
      simpa only [AutomataBuilder.MapSpecs.insertBy, List.mem_singleton] using he
    subst h1
    exact Or.inl ⟨hrefl k, rfl⟩
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro e he
    simp only [AutomataBuilder.MapSpecs.insertBy] at he
    by_cases hkk : eq k k' = true
    · rw [if_pos hkk] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Or.inl ⟨hkk, rfl⟩
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    · rw [if_neg hkk] at he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih e hrest with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `entryInsert` writes its own binding at the class's position (or appends it) and keeps every
other binding. -/
theorem mem_entryInsert {k : MTP} {v : WriteMap} :
    ∀ (es : List (MTP × WriteMap)) (kv : MTP × WriteMap),
      kv ∈ AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert
        AutomataBuilder.MTProductOrdSpecs.mpBEq k v es →
      kv = (k, v) ∨ kv ∈ es := by
  intro es
  induction es with
  | nil =>
    intro kv hmem
    exact Or.inl (by
      simpa only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert,
        List.mem_singleton] using hmem)
  | cons kk rest ih =>
    obtain ⟨k', v'⟩ := kk
    intro kv hmem
    simp only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert] at hmem
    split at hmem
    case isTrue hc =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    case isFalse hc =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih kv hrest with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **A successful scan finds the binding it reports** — the old table's key, with the very table
the scan answered. -/
theorem entryIndexBy_mem {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ {es : List (K × V)} {p : V × Nat},
      AutomataBuilder.BTreeEntrySpecs.entryIndexBy eq k es = some p →
      ∃ k₀, (k₀, p.1) ∈ es ∧ eq k k₀ = true := by
  intro es
  induction es with
  | nil => intro p h; simp [AutomataBuilder.BTreeEntrySpecs.entryIndexBy] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro p h
    simp only [AutomataBuilder.BTreeEntrySpecs.entryIndexBy] at h
    split at h
    case isTrue hc =>
      simp only [Option.some.injEq] at h
      have h1 : p.1 = v' := by rw [← h]
      exact ⟨k', by rw [← h1]; exact List.mem_cons_self, hc⟩
    case isFalse hc =>
      cases hrec : AutomataBuilder.BTreeEntrySpecs.entryIndexBy eq k rest with
      | none => rw [hrec] at h; simp at h
      | some q =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have h1 : p.1 = q.1 := by rw [← h]
        obtain ⟨k₀, hmem, heq⟩ := ih hrec
        rw [h1]
        exact ⟨k₀, List.mem_cons_of_mem _ hmem, heq⟩


/-! ## §3 One `ProductToStateMap::insert`

Both branches of the insert write `entryInsert` at the class of the inserted product
(`ProductToStateMapContentsSpecs.ptsm_insert_contents` / `…_contents_err`): the class's binding is
replaced by `(product, W)` — the *query* key, so the new table's witness is `product` — and `W` is
either the class's old table with the pair inserted (`Ok`) or that old table itself (`Err`).  The old
table's entries are covered by the old binding's key, which is `mpBEq`-equal to `product` (that is
why the class matched), and §1 transports them. -/

/-- `eqU16` is reflexive. -/
theorem eqU16_refl (a : Std.U16) : AutomataBuilder.MapSpecs.eqU16 a a = true := by
  simp only [AutomataBuilder.MapSpecs.eqU16, decide_eq_true_eq]

/-- **One insert preserves the identity-write invariant.** -/
theorem neutral_ptsm_insert (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self'))
    (hinv : ∀ k w, (k, w) ∈ self.prod_to_state_map.entries → NeutralTable k w)
    (hpos : Pos0State product (tn, cs)) :
    ∀ k w, (k, w) ∈ self'.prod_to_state_map.entries → NeutralTable k w := by
  -- the class's table, in the form both branches produce it
  have key : ∀ W : WriteMap,
      self'.prod_to_state_map.entries
        = AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert mpBEq product W
            self.prod_to_state_map.entries →
      (∀ e ∈ W.entries, Pos0State product e ∨
        (∃ p : WriteMap × Nat,
          AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
            self.prod_to_state_map.entries = some p ∧ e ∈ p.1.entries)) →
      ∀ k w, (k, w) ∈ self'.prod_to_state_map.entries → NeutralTable k w := by
    intro W hent hW k w hmem e he
    rw [hent] at hmem
    rcases mem_entryInsert (k := product) (v := W) _ _ hmem with hnew | hold
    · -- the class's binding: the new table, witnessed by `product`
      have hk : k = product := (Prod.mk.inj hnew).1
      have hw : w = W := (Prod.mk.inj hnew).2
      rw [hw] at he
      rw [hk]
      rcases hW e he with hp | ⟨p, hix, hpe⟩
      · exact hp
      · -- the entries already in the class's old table, transported from the old key
        obtain ⟨k₀, hk₀, hbeq⟩ := entryIndexBy_mem mpBEq product hix
        exact pos0State_of_mpBEq' hbeq (hinv k₀ p.1 hk₀ e hpe)
    · -- another class: untouched
      exact hinv k w hold e he
  cases r with
  | Ok u =>
    cases u
    refine key
      { entries := (AutomataBuilder.MapSpecs.insertBy AutomataBuilder.MapSpecs.eqU16 tn cs
          (match AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
              self.prod_to_state_map.entries with
           | none => []
           | some p => p.1.entries)).2 }
      (AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents self product tn cs self' h)
      ?_
    intro e he
    rcases mem_insertBy AutomataBuilder.MapSpecs.eqU16 eqU16_refl tn cs _ e he with ⟨hk, hv⟩ | hold
    · left
      have hk' : e.1 = tn :=
        ((AutomataBuilder.WhitelistContentSpecs.eqU16_true_iff tn e.1).mp hk).symm
      have hee : e = (tn, cs) := by
        obtain ⟨a, b⟩ := e
        simp only at hk' hv
        rw [hk', hv]
      rw [hee]
      exact hpos
    · right
      cases hix : AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
          self.prod_to_state_map.entries with
      | none => rw [hix] at hold; exact absurd hold (List.not_mem_nil)
      | some q => exact ⟨q, rfl, by rw [hix] at hold; exact hold⟩
  | Err err =>
    obtain ⟨W, hent, hW⟩ :=
      AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents_err self product tn cs
        err self' h
    refine key W hent ?_
    intro e he
    right
    cases hix : AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
        self.prod_to_state_map.entries with
    | none => rw [hix] at hW; rw [hW] at he; exact absurd he (List.not_mem_nil)
    | some q => exact ⟨q, rfl, by rw [hix] at hW; rw [hW] at he; exact he⟩

/-! ## §4 `_insert` and `insert_neutral_product`

`_insert` is the `frozen` test plus `ProductToStateMap::insert` (so `Frozen` returns the map
unchanged), and `insert_neutral_product` iterates the product's flat terms — which are its own
`_terms` (`to_flat_terms` clones, and cloning is the identity) — writing one pair per position-0
term at `copy product` (the product itself, `ProductCopySpecs.product_copy_eq`). -/

/-- **`_insert` preserves the identity-write invariant.** -/
theorem neutral_insert (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hinv : NeutralTables self) (hpos : Pos0State product (tn, cs)) :
    NeutralTables self' := by
  intro k w hmem
  unfold automata.product_writes_map.ProductWritesMap._insert at h
  split at h
  · -- `frozen`: the map comes back unchanged
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact hinv k w hmem
  · -- the insert itself
    obtain ⟨p, hins, h⟩ := bind_eq_ok h
    obtain ⟨r1, ptsm⟩ := p
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact neutral_ptsm_insert self.prod_to_state_map product tn cs r1 ptsm hins hinv hpos k w hmem

/-- **`insert_neutral_product_loop` preserves the identity-write invariant.**  The loop writes one
`(tape_no, cell_state)` per position-0 term, so every table it touches gains only states its own
key carries at position 0. -/
theorem neutralLoop (product : MTP) :
    ∀ (l : List MTT) (it : TermIter), it.val = l →
      (∀ x ∈ l, x ∈ product._terms.val) →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop it self product
            = Result.ok (r, self') →
        NeutralTables self → NeutralTables self' := by
  intro l
  induction l with
  | nil =>
    intro it hit htel self r self' h hinv
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil it hit, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin]
    exact hinv
  | cons x xs ih =>
    intro it hit htel self r self' h hinv
    obtain ⟨v', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons it x xs hit
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      hnext, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have htel' : ∀ y ∈ xs, y ∈ product._terms.val :=
      fun y hy => htel y (List.mem_cons_of_mem _ hy)
    split at h
    · -- a non-zero offset: no insert
      exact ih v' hval htel' self r self' h hinv
    · -- offset 0: one `_insert` at `copy product`
      rename_i hpos0
      rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hzero : x.position = 0#i64 :=
        Aeneas.Std.IScalar.val_eq_imp x.position (0#i64) (by simpa using hpos0)
      have hpos : Pos0State product (x.state.1, x.state.2) :=
        ⟨x, htel x List.mem_cons_self, hzero, rfl⟩
      have hinv1 : NeutralTables self1 :=
        neutral_insert self product x.state.1 x.state.2 r1 self1 hins hinv hpos
      cases r1 with
      | Ok u =>
        cases u
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        dsimp only at h
        exact ih v' hval htel' self1 r self' h hinv1
      | Err e =>
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ProductWritesMergeSpecs.fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
        cases hfin
        exact hinv1

/-- `to_flat_terms` is the product's own term list. -/
theorem to_flat_terms_val (product : MTP) (v : alloc.vec.Vec MTT)
    (h : automata.terms_multitape.MultiTapeProduct.to_flat_terms product = Result.ok v) :
    v.val = product._terms.val := by
  have h' := h
  unfold automata.terms_multitape.MultiTapeProduct.to_flat_terms at h'
  rw [AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id] at h'
  exact (congrArg alloc.vec.Vec.val (Result.ok_injective h')).symm

/-- **`insert_neutral_product` preserves the identity-write invariant.**  The loop walks the
product's own terms, so every pair it writes is a position-0 state of the product. -/
theorem neutralInsert (self : PWM) (product : MTP) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert_neutral_product self product
      = Result.ok (r, self'))
    (hinv : NeutralTables self) : NeutralTables self' := by
  unfold automata.product_writes_map.ProductWritesMap.insert_neutral_product at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  have hvval : v.val = product._terms.val := to_flat_terms_val product v hv
  have hit' : it = (⟨v.slice⟩ : TermIter) := by
    rw [show alloc.vec.IntoIteratorVec.into_iter v = Result.ok (⟨v.slice⟩ : TermIter) from rfl]
      at hit
    exact (Result.ok_injective hit).symm
  rw [hit'] at h
  exact neutralLoop product v.val ⟨v.slice⟩ rfl
    (fun x hx => by rw [hvval] at hx; exact hx) self r self' h hinv

/-! ## §5 `build_product_same_writes_map`

The map is `ProductWritesMap::new` (no bindings, `ReverseStateEqMapUniqSpecs.new_eq`), and its three
root loops (`loop0`, `loop3` over an empty product list, `loop2` over the root products) only ever
call `insert_neutral_product`. -/

/-- **`ProductWritesMap::new`'s tables are the identity writes** — it has no bindings. -/
theorem neutral_new (pwm : PWM)
    (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm) : NeutralTables pwm := by
  intro k w hmem
  have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm h
  rw [Bindings, he] at hmem
  exact absurd hmem List.not_mem_nil

/-- A root loop over an exhausted product list leaves the map alone. -/
theorem neutralLoop0 (iter : RootIter) (self : PWM) (failure : Option Err)
    (self' : PWM) (f : Option Err)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0
      iter self failure = Result.ok (self', f))
    (hinv : NeutralTables self) : NeutralTables self' := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
  have hp := Result.ok_injective h
  have h1 : self = self' := (Prod.mk.inj hp).1
  subst h1
  exact hinv

/-- The same for `loop3`. -/
theorem neutralLoop3 (iter : RootIter) (self : PWM) (failure : Option Err)
    (self' : PWM) (f : Option Err)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3
      iter self failure = Result.ok (self', f))
    (hinv : NeutralTables self) : NeutralTables self' := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
  have hp := Result.ok_injective h
  have h1 : self = self' := (Prod.mk.inj hp).1
  subst h1
  exact hinv


/-- **`build_product_same_writes_map_loop2` preserves the invariant** (the root-products loop). -/
theorem neutralLoop2 :
    ∀ (l : List MTP) (iter : RootIter),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (self : PWM) (failure : Option Err) (self' : PWM) (f : Option Err),
        automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2
            iter self failure = Result.ok (self', f) →
        NeutralTables self → NeutralTables self' := by
  intro l
  induction l with
  | nil =>
    intro iter hrem self failure self' f h hinv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem
      exact hrem)] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    have hp := Result.ok_injective h
    have h1 : self = self' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons p ps ih =>
    intro iter hrem self failure self' f h hinv
    have hdrop : AutomataBuilder.LoopSpecs.remaining
        ({ slice := iter.slice, i := iter.i + 1 } : RootIter) = ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem ⊢
      rw [← List.tail_drop, hrem]
      rfl
    have hsome : iter.slice.val.drop iter.i = p :: ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem
      exact hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_some iter p ps hsome,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : NeutralTables self1 := neutralInsert self p r1 self1 hins hinv
      cases r1 with
      | Ok u =>
        cases u
        exact ih _ hdrop self1 failure self' f h hinv1
      | Err err =>
        obtain ⟨cte, -, h⟩ := bind_eq_ok h
        exact ih _ hdrop self1 (some cte) self' f h hinv1
    · exact ih _ hdrop self failure self' f h hinv

/-- **`build_product_same_writes_map`'s tables are the products' identity writes.**  Whatever
branch the exclusion trie selects — an empty root list, or the root products built from the tape
state combos — every binding of the answer is `(k, w)` with `w` the position-0 states of `k`. -/
theorem build_product_same_writes_map_neutral
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie) (val3 : PWM)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map overlaps pre
      = Result.ok (core.result.Result.Ok val3)) :
    NeutralTables val3 := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map at h
  obtain ⟨combos, -, h⟩ := bind_eq_ok h
  obtain ⟨pwm0, hnew, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have h0 : NeutralTables pwm0 := neutral_new pwm0 hnew
  -- the empty product list's loops: `Vec::new`, then `Slice::iter`
  have hempty : ∀ (iter : RootIter),
      core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP)) = Result.ok iter →
      AutomataBuilder.LoopSpecs.remaining iter = [] := by
    intro iter hit
    have hiter : iter
        = (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0⟩ : RootIter) := by
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP))
        = Result.ok (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0⟩ : RootIter) from rfl] at hit
      exact (Result.ok_injective hit).symm
    rw [hiter]
    unfold AutomataBuilder.LoopSpecs.remaining
    show (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP)).val.drop 0 = []
    simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val, alloc.vec.Vec.deref]
  cases b with
  | true =>
    obtain ⟨iter, hit, h⟩ := bind_eq_ok h
    obtain ⟨p1, hloop, h⟩ := bind_eq_ok h
    obtain ⟨map1, failure⟩ := p1
    cases failure with
    | none =>
      have h2 : Result.ok (core.result.Result.Ok map1)
          = Result.ok (core.result.Result.Ok val3) := h
      have h3 : map1 = val3 := by
        have hp := Result.ok_injective h2
        injection hp
      rw [← h3]
      exact neutralLoop0 iter pwm0 none map1 none (hempty iter hit) hloop h0
    | some err =>
      have h2 : Result.ok (core.result.Result.Err err)
          = Result.ok (core.result.Result.Ok val3) := h
      have hp := Result.ok_injective h2
      cases hp
  | false =>
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | false =>
      obtain ⟨iter, hit, h⟩ := bind_eq_ok h
      obtain ⟨p1, hloop, h⟩ := bind_eq_ok h
      obtain ⟨map1, failure⟩ := p1
      cases failure with
      | none =>
        have h2 : Result.ok (core.result.Result.Ok map1)
            = Result.ok (core.result.Result.Ok val3) := h
        have h3 : map1 = val3 := by
          have hp := Result.ok_injective h2
          injection hp
        rw [← h3]
        exact neutralLoop3 iter pwm0 none map1 none (hempty iter hit) hloop h0
      | some err =>
        have h2 : Result.ok (core.result.Result.Err err)
            = Result.ok (core.result.Result.Ok val3) := h
        have hp := Result.ok_injective h2
        cases hp
    | true =>
      obtain ⟨sub, hsub, h⟩ := bind_eq_ok h
      obtain ⟨it, hit, h⟩ := bind_eq_ok h
      obtain ⟨p1, hloop1, h⟩ := bind_eq_ok h
      obtain ⟨failure, root_products⟩ := p1
      cases failure with
      | some err =>
        have h2 : Result.ok (core.result.Result.Err err)
            = Result.ok (core.result.Result.Ok val3) := h
        have hp := Result.ok_injective h2
        cases hp
      | none =>
        obtain ⟨iter1, hit1, h⟩ := bind_eq_ok h
        obtain ⟨p2, hloop2, h⟩ := bind_eq_ok h
        obtain ⟨map1, failure1⟩ := p2
        cases failure1 with
        | none =>
          have h2 : Result.ok (core.result.Result.Ok map1)
              = Result.ok (core.result.Result.Ok val3) := h
          have h3 : map1 = val3 := by
            have hp := Result.ok_injective h2
            injection hp
          rw [← h3]
          have hrem1 : AutomataBuilder.LoopSpecs.remaining iter1 = root_products.val := by
            have hiter1 : iter1
                = (⟨alloc.vec.Vec.deref root_products, 0⟩ : RootIter) := by
              rw [show core.slice.Slice.iter (alloc.vec.Vec.deref root_products)
                = Result.ok (⟨alloc.vec.Vec.deref root_products, 0⟩ : RootIter) from rfl] at hit1
              exact (Result.ok_injective hit1).symm
            rw [hiter1]
            unfold AutomataBuilder.LoopSpecs.remaining
            show (alloc.vec.Vec.deref root_products).val.drop 0 = root_products.val
            simp [alloc.vec.Vec.deref]
          exact neutralLoop2 root_products.val iter1 hrem1 pwm0 none map1 none hloop2 h0
        | some err =>
          have h2 : Result.ok (core.result.Result.Err err)
              = Result.ok (core.result.Result.Ok val3) := h
          have hp := Result.ok_injective h2
          cases hp


/-! ## §6 The reduction

With `NeutralTables val3` a theorem, the value half at `val3`'s tables is the state-level statement
`PairsCovered pw k`: `pw` binds each of `k`'s position-0 states, where `(k, w)` is the binding the
`get` answered. -/

/-- **The identity write's value half.** -/
theorem table_covered_of_neutral (pw : WriteMap) {p : MTP} {w : WriteMap}
    (hnt : NeutralTable p w) (hcov : PairsCovered pw p) :
    ∀ e ∈ w.entries,
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 e.1 pw.entries = some e.2 :=
  fun e he => hcov e (hnt e he)

/-- **The value half at `val3`, from the identity write and a per-product state fact.**  The
hypothesis `hcov` is `PairsCovered pw` at every product the map holds a table for; the conclusion is
`WritesIn`'s value half at `p`'s table.  Nothing in `hcov` mentions a write map the compiler builds
— only `MultiTapeTerm`s of a stored product. -/
theorem get_covered_of_neutral (val3 : PWM) (pw : WriteMap) (p : MTP) (w : WriteMap)
    (hnt : NeutralTables val3)
    (hcov : ∀ k w', (k, w') ∈ Bindings val3 → PairsCovered pw k)
    (hget : automata.product_writes_map.ProductWritesMap.get val3 p = Result.ok (some w)) :
    ∀ k v, (k, v) ∈ w.entries →
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v := by
  rw [AutomataBuilder.ProductWritesGetSpecs.get_eq_lookupEq] at hget
  have hget' : AutomataBuilder.IndexMapSpecs.lookupEq mpBEq p
      val3.prod_to_state_map.prod_to_state_map.entries = some w := Result.ok_injective hget
  rw [AutomataBuilder.ProductWritesGetSpecs.lookupEq_eq_lookupBy mpBEq
    (AutomataBuilder.ProductToStateMapUniqSpecs.mpBEq_symm) p _] at hget'
  obtain ⟨kv, hmem, hcls, hval⟩ :=
    AutomataBuilder.RemapInvariants.lookupBy_some_witness mpBEq p hget'
  have hw : w = kv.2 := hval.symm
  rw [hw]
  intro k v hv
  exact hcov kv.1 kv.2 hmem (k, v) (hnt kv.1 kv.2 hmem (k, v) hv)


end

end AutomataBuilder.NeutralWritesSpecs
