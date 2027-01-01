/-
**The extension pass's tables are non-empty where the trie stores** — the shape invariant that lets
`ProductWritesMap::merge` transfer the pass's keys.

Session 103 proved (`ProductWritesMergeSpecs`) that `merge self other` installs every binding of
`other` **whose table is non-empty**, and that session-102's `KeyPresent` alone does not say that.
This module proves the pass keeps the stronger fact, *correlated with the trie exactly as session
102's `KeyPresent` invariant is*:

    ∀ mp, StoredIn trie mp → mp ∈ L0 ∨ ShapeOK epw mp
    ShapeOK epw mp  :=  ∃ B, lookupBy mpBEq mp epw's bindings = some B ∧ B.entries ≠ []

(read as `KeyPresentNE` by `keyPresentNE_of_shapeOK`, which is what the merge wants).

Why the correl form and not "no empty table anywhere": `ProductToStateMap::insert` writes
`entryInsert` with the table that was already at the product's class **on the `Err` branches too**,
and that table is `[]` when the product is absent (`ptsm_insert_contents_err`).  So a map built by
inserts can acquire an empty table, and the global shape invariant is not inductive.  What *is*
inductive is the per-class statement — `ReverseStateEqMapContentsSpecs.pwmap_insert_nonempty`
(present with a non-empty table stays present with one) — and the guarded write's `Ok` branch
installs its own class with `insertBy eqU16 tn cs ·`, which is never `[]`.

| item | content |
|---|---|
| `KeyPresentNEOn`/`KeyPresentNE`, `ShapeOKOn`/`ShapeOK` | the two forms of the invariant |
| `keyPresentNEOn_of_shapeOKOn` | `lookupBy`'s witness is a member with that table |
| `shapeOK_insert` | an insert keeps every present-with-a-non-empty-table class (`pwmap_insert_nonempty`) |
| `shapeOK_insert_self` | and installs its own (the `Ok` branch's table is `insertBy …`) |
| `insertExtWrite_shapeOK` | the guarded write preserves the correlation |
| `loop3/loop2/loop1_shapeOK` | the three loops |
| `insertExtendedProducts_shapeOK` | `_insert_extended_products` |

Same structure, branch for branch, as `InsertExtendedProductsWritesSpecs`; only the conclusion of
each step changes.
-/
import AutomataBuilder.InsertExtendedProductsWritesSpecs
import AutomataBuilder.ReverseStateEqMapContentsSpecs
import AutomataBuilder.ProductWritesMergeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertExtendedProductsShapeSpecs

noncomputable section

open AutomataBuilder.InsertExtendedProductsSpecs
  (Call Loop1 Loop2 Loop3 ZipIter BSIter SetIter ResErr BSetMTS
   bsNext_nil bsNext_cons setNext_nil setNext_cons btreeIter_eq indexSetIter_eq
   zipRemaining zipRemaining_cons zipNext_cons zipNext_nil bind_uncurry_eq_ok)

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev ResUnit := core.result.Result Unit PWE
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState

open AutomataBuilder.ResultLaws
open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)
open AutomataBuilder.InsertProductContentsSpecs (storedIn_insert_product)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.MapSpecs (lookupBy insertBy eqU16)
open AutomataBuilder.ProductToStateMapUniqSpecs (mpBEq_symm)
open AutomataBuilder.ProductToStateMapContentsSpecs (ptsm_insert_lookup)
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy)

/-- The map's binding list. -/
abbrev Bindings (self : PWM) : List (MTP × WriteMap) :=
  self.prod_to_state_map.prod_to_state_map.entries

/-! ## §1 The two shapes -/

/-- **A class is present with a non-empty table**, as a membership fact: the form `merge` needs
(its `_insert_writes` iterates the binding's table). -/
def KeyPresentNEOn (es : List (MTP × WriteMap)) (p : MTP) : Prop :=
  ∃ k w, (k, w) ∈ es ∧ mpBEq p k = true ∧ w.entries ≠ []

/-- The same, at a map. -/
def KeyPresentNE (self : PWM) (p : MTP) : Prop := KeyPresentNEOn (Bindings self) p

/-- **A class is present with a non-empty table**, as a `lookupBy` fact: the form an insert
preserves (`ptsm_insert_lookup_nonempty`). -/
def ShapeOKOn (es : List (MTP × WriteMap)) (p : MTP) : Prop :=
  ∃ B : WriteMap, lookupBy mpBEq p es = some B ∧ B.entries ≠ []

/-- The same, at a map. -/
def ShapeOK (self : PWM) (p : MTP) : Prop := ShapeOKOn (Bindings self) p

/-- **`ShapeOK` gives `KeyPresentNE`**: the scan's answer is a member of the class, with the very
table it answered. -/
theorem keyPresentNEOn_of_shapeOKOn {es : List (MTP × WriteMap)} {p : MTP}
    (h : ShapeOKOn es p) : KeyPresentNEOn es p := by
  obtain ⟨B, hB, hne⟩ := h
  obtain ⟨kv, hmem, hcls, hval⟩ := AutomataBuilder.RemapInvariants.lookupBy_some_witness mpBEq p hB
  rw [← hval] at hne
  exact ⟨kv.1, kv.2, hmem, by rw [mpBEq_symm]; exact hcls, hne⟩

theorem keyPresentNE_of_shapeOK {self : PWM} {p : MTP} (h : ShapeOK self p) :
    KeyPresentNE self p :=
  keyPresentNEOn_of_shapeOKOn h

/-! ## §2 One insert

`ReverseStateEqMapContentsSpecs.pwmap_insert_nonempty` is the preservation step verbatim (it is
stated at `ProductWritesMap::insert`, which is `_insert` on the state's two fields); the install
half is `ptsm_insert_lookup` plus `insertBy`'s non-emptiness. -/

theorem insertBy_ne_nil_all {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    ∀ es : List (K × V), (insertBy eq k v es).2 ≠ [] := by
  intro es
  cases es with
  | nil => simp [insertBy]
  | cons kv rest =>
    obtain ⟨k', v'⟩ := kv
    rw [insertBy]
    split <;> simp

/-- **An insert keeps every present-with-a-non-empty-table class.** -/
theorem shapeOK_insert (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self')) :
    ∀ p : MTP, ShapeOK self p → ShapeOK self' p := by
  have h' : automata.product_writes_map.ProductWritesMap.insert self product ⟨tn, cs⟩
      = Result.ok (r, self') := h
  exact fun p hp => AutomataBuilder.ReverseStateEqMapContentsSpecs.pwmap_insert_nonempty
    (self := self) (product := product) (ts := ⟨tn, cs⟩) (r := r) (self' := self') (p := p)
    h' hp

/-- **A successful insert installs its class with a non-empty table.** -/
theorem shapeOK_insert_self (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self')) :
    ShapeOK self' product := by
  have h' : automata.product_writes_map.ProductWritesMap.insert self product ⟨tn, cs⟩
      = Result.ok (core.result.Result.Ok (), self') := h
  obtain ⟨self₂, hptsm, hmap⟩ :=
    AutomataBuilder.ProductWritesGetSpecs.insert_ok_ptsm self product ⟨tn, cs⟩ self' h'
  refine ⟨{ entries := (insertBy eqU16 tn cs
      (match entryIndexBy mpBEq product (Bindings self) with
       | none => []
       | some p => p.1.entries)).2 }, ?_,
    insertBy_ne_nil_all eqU16 tn cs _⟩
  simp only [Bindings]
  rw [hmap]
  exact ptsm_insert_lookup self.prod_to_state_map product tn cs self₂ hptsm

/-! ## §3 The guarded write -/

/-- **The guarded write preserves the correlation**: the `Ok` branch installs the extension's class
(with a non-empty table) *and* inserts into the trie; the three `Err` branches leave the trie alone,
so the insert's preservation step is all they need. -/
theorem insertExtWrite_shapeOK (self : MTB) (epw : PWM) (trie : Trie) (e : MTP) (w : MTS)
    (L0 : List MTP) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ ShapeOK epw mp) →
      ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ ShapeOK epw' mp := by
  intro r epw' trie' h hinv mp hm
  have hshape : Call self epw trie e w = (do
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
          Result.ok (core.result.Result.Err cte, epw1, trie)) := rfl
  rw [hshape] at h
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id e, Aeneas.Std.bind_ok] at h
  obtain ⟨ins, epw1, hins, h⟩ := bind_uncurry_eq_ok h
  have hkeep : ∀ p : MTP, ShapeOK epw p → ShapeOK epw1 p :=
    shapeOK_insert epw e w.tape_no w.tape_cell_state ins epw1 hins
  cases ins with
  | Ok u =>
    obtain ⟨trie1, htrie1, hfin⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, rfl⟩ := hfin
    cases u
    have hnew : ShapeOK epw1 e :=
      shapeOK_insert_self epw e w.tape_no w.tape_cell_state epw1 hins
    rcases storedIn_insert_product trie e trie1 htrie1 mp hm with rfl | hst
    · exact Or.inr hnew
    · rcases hinv mp hst with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (hkeep mp hk)
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := bind_eq_ok h
    split at h
    · -- ConflictingOutput: three binds that do not touch the trie (nor the map)
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hinv mp hm with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (hkeep mp hk)
    · -- Frozen
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hinv mp hm with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (hkeep mp hk)
    · -- MissingProduct
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hinv mp hm with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (hkeep mp hk)

/-! ## §4 The three loops

Same inductions as `InsertExtendedProductsWritesSpecs` §2, with the conclusion changed. -/

/-- **The write-state loop.** -/
theorem loop3_shapeOK (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List MTS), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ ShapeOK epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ ShapeOK epw' mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure L0 epw' trie' f h hinv mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
      (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [bsNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons w ws =>
      rw [bsNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : ws.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ ShapeOK epw1 mp :=
          insertExtWrite_shapeOK self epw trie e w L0 r epw1 trie1 hcall hinv
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 failure L0 epw' trie' f h hinv1 mp hm
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 (some err) L0 epw' trie' f h hinv1 mp hm
      · -- the failure flag is already set: nothing is inserted
        exact ih ws.length hlen' ws le_rfl epw trie failure L0 epw' trie' f h hinv mp hm

/-- **The extension-set loop.** -/
theorem loop2_shapeOK (self : MTB) (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ ShapeOK epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ ShapeOK epw' mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure L0 epw' trie' f h hinv mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
      (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [setNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons e es' =>
      rw [setNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : es'.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨bsit, hbiter, h⟩ := bind_eq_ok h
        have hbs : bsit = (⟨writes.elems⟩ : BSIter) := by
          rw [btreeIter_eq] at hbiter
          exact (Result.ok_injective hbiter).symm
        rw [hbs] at h
        obtain ⟨p, hloop3, h⟩ := bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ ShapeOK epw1 mp :=
          loop3_shapeOK self e writes.elems.length writes.elems le_rfl epw trie failure L0
            epw1 trie1 failure1 hloop3 hinv
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 L0 epw' trie' f h hinv1 mp hm
      · -- the failure flag is already set: nothing is inserted
        exact ih es'.length hlen' es' le_rfl epw trie failure L0 epw' trie' f h hinv mp hm

/-- **The zip loop.** -/
theorem loop1_shapeOK (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter), zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ ShapeOK epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ ShapeOK epw' mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure L0 epw' trie' f h hinv mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1] at h
    cases zs with
    | nil =>
      obtain ⟨z', hnext⟩ := zipNext_nil hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons q zs' =>
      obtain ⟨p, e⟩ := q
      obtain ⟨z', hnext, hzr⟩ := zipNext_cons hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : zs'.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨writes, -, h⟩ := bind_eq_ok h
        obtain ⟨siter, hiter, h⟩ := bind_eq_ok h
        have hsiter : siter = (⟨e.elems⟩ : SetIter) := by
          rw [indexSetIter_eq] at hiter
          exact (Result.ok_injective hiter).symm
        rw [hsiter] at h
        obtain ⟨p2, hloop2, h⟩ := bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p2
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ ShapeOK epw1 mp :=
          loop2_shapeOK self writes e.elems.length e.elems le_rfl epw trie failure L0
            epw1 trie1 failure1 hloop2 hinv
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw1 trie1 failure1 L0 epw' trie' f h
          hinv1 mp hm
      · -- the failure flag is already set: nothing is inserted
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw trie failure L0 epw' trie' f h hinv mp hm

/-! ## §5 The whole extended-products pass -/

/-- **`_insert_extended_products` preserves the correlation.** -/
theorem insertExtendedProducts_shapeOK (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie) (L0 : List MTP)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    (∀ mp, StoredIn trie0 mp → mp ∈ L0 ∨ ShapeOK epw0 mp) →
      ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ ShapeOK epw' mp := by
  intro hinv mp hm
  rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products.eq_1] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hi' : i = (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) :=
    (Result.ok_injective hi).symm
  rw [hi'] at h
  obtain ⟨ii, hii, h⟩ := bind_eq_ok h
  have hii' : ii = exts := by
    rw [show alloc.vec.IntoIteratorVec.into_iter exts = Result.ok exts from rfl] at hii
    exact (Result.ok_injective hii).symm
  rw [hii'] at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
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
  obtain ⟨p, hloop, h⟩ := bind_eq_ok h
  obtain ⟨epw1, trie1, failure⟩ := p
  have hzr : zipRemaining (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩
      : ZipIter) = List.zip products.val exts.val := by
    unfold zipRemaining
    rw [show AutomataBuilder.LoopSpecs.remaining (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP)
        = products.val from by
      unfold AutomataBuilder.LoopSpecs.remaining
      simp]
  cases failure with
  | none =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_shapeOK self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none L0 epw1 trie1 none hloop hinv mp hm
  | some err =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_shapeOK self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none L0 epw1 trie1 (some err) hloop hinv mp hm

/-- **The correlation in `KeyPresentNE` form** — what `ProductWritesMergeSpecs.keyPresent_merge`
consumes. -/
theorem keyPresentNE_of_stored (pre : Trie) (epw : PWM) (L0 : List MTP)
    (hcont : ∀ mp, StoredIn pre mp → mp ∈ L0 ∨ ShapeOK epw mp) :
    ∀ mp, StoredIn pre mp → mp ∈ L0 ∨ KeyPresentNE epw mp := by
  intro mp hmp
  rcases hcont mp hmp with h0 | hk
  · exact Or.inl h0
  · exact Or.inr (keyPresentNE_of_shapeOK hk)

/-! ## §6 The whole chain, at `StoredWritesCovered`

Session 103's `ProductWritesMergeSpecs.storedWritesCovered_of_merges` takes the extension map's
side in `KeyPresentNE` form; §5 supplies exactly that from the pass's own run, so the residue now
reads:

    (the extension pass's correlation, a theorem)      §5
    (stage 1's keys, a theorem)                        ProductWritesMergeSpecs §5
    (the two merges' transfer, a theorem)              ProductWritesMergeSpecs §4
    ⟹ StoredWritesCovered pre pwm2 pw                  modulo `UniqBEq` and the value half. -/

/-- **`StoredWritesCovered` for the map the two merges build, from the pass's own invariant.** -/
theorem storedWritesCovered_of_pipeline (pre : Trie) (self epw val3 pwm1 pwm2 : PWM)
    (pw : WriteMap) (L0 : List MTP)
    (hcont : ∀ mp : MTP, StoredIn pre mp → mp ∈ L0 ∨ ShapeOK epw mp)
    (hL0 : ∀ p : MTP, p ∈ L0 → AutomataBuilder.ProductWritesGetSpecs.KeyPresent self p)
    (h1 : automata.product_writes_map.ProductWritesMap.merge self epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (huniq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq mpBEq
      pwm2.prod_to_state_map.prod_to_state_map.entries)
    (hval : ∀ p : MTP, AutomataBuilder.ProductWritesGetSpecs.KeyPresent pwm2 p →
      ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm2 pw :=
  AutomataBuilder.ProductWritesMergeSpecs.storedWritesCovered_of_merges pre self epw val3 pwm1
    pwm2 pw L0 (keyPresentNE_of_stored pre epw L0 hcont) hL0 h1 h2 huniq hval

end

end AutomataBuilder.InsertExtendedProductsShapeSpecs
