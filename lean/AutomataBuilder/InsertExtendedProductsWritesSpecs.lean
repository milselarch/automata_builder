/-
**The extension pass answers the keys it stores** — the writes-map half of
`InsertExtendedProductsSpecs`.

`compile_tapes`'s second stage (`_insert_extended_products`) inserts, for every product, every one
of its extensions, once per write state of the original product.  Session 101 proved what the *trie*
keeps (`InsertExtendedProductsSpecs.insertExtendedProducts_contents`: stage 1's products and the
extensions, nothing else), which is the containment direction the residue's trie side needs.  This
module proves the matching fact about the *writes map* the same pass builds
(`extended_preexisting_products1`), which is the container half of
`MatchingWritesContentsSpecs.WritesIn`:

    KeyPresent epw p  :=  ∃ k w, (k, w) ∈ epw's bindings ∧ mpBEq p k = true

`ProductWritesMap::get` answers a `KeyPresent` product as soon as the map's distinct-key invariant
`UniqBEq mpBEq` holds (`ProductWritesGetSpecs.get_eq_some_of_mem_uniq`), and `UniqBEq` is preserved
by every insert (`ProductToStateMapUniqSpecs.pwmap_insert_uniq`).

The pass's two components are *correlated* — a product reaches the trie only through the guarded
write that also inserts it into the writes map — so the statements are stated as the invariant the
trie side already carries on the pwm side:

    ∀ mp, StoredIn trie mp → (mp ∈ L0 ∨ KeyPresent epw mp)

where `L0` is the list of products whose `WritesIn` facts the caller supplies itself (stage 1's
products, whose tables come from `build_product_same_writes_map`, not from this loop).

| item | content |
|---|---|
| `insertExtWrite_present` | the guarded write of `InsertExtendedProductsSpecs` §0 preserves the invariant (the `Ok` branch inserts the extension into *both* structures; every `Err` branch leaves the trie alone) |
| `loop3_present` | the write-state loop |
| `loop2_present` | the extension-set loop |
| `loop1_present` | the zip loop |
| `insertExtendedProducts_present` | the whole pass |
| `storedWritesCovered_of_keyPresent` | the invariant + the caller's per-product facts ⟹ `StoredWritesCovered` |
| `storedWritesCovered_of_extensionPass` | the same, straight from the code's `_insert_extended_products` equation |

Unlike the trie-side statements, no `failure` hypothesis appears: the loops only insert while their
failure flag is `none`, and once it is set every iteration leaves both structures alone, so the
invariant holds along either path.  Likewise no `frozen` hypothesis: the `Frozen` branch of
`ProductWritesMap::insert` returns the map unchanged *and* `_insert_extended_product_write` then
returns the trie unchanged, which is the `StoredIn trie mp` disjunct of the invariant.
-/
import AutomataBuilder.InsertExtendedProductsSpecs
import AutomataBuilder.ProductWritesGetSpecs
import AutomataBuilder.MatchingWritesContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertExtendedProductsWritesSpecs

noncomputable section

open AutomataBuilder.InsertExtendedProductsSpecs
  (Call Loop1 Loop2 Loop3 ZipIter BSIter SetIter ResErr BSetMTS
   bsNext_nil bsNext_cons setNext_nil setNext_cons btreeIter_eq indexSetIter_eq
   insertExtWrite_contents zipRemaining zipRemaining_cons zipNext_cons zipNext_nil)

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState

open AutomataBuilder.ResultLaws
open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)
open AutomataBuilder.InsertProductContentsSpecs (storedIn_insert_product)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (UniqBEq)
open AutomataBuilder.ProductWritesGetSpecs (KeyPresent KeyPresentOn keyPresent_of_mem
  ptsm_insert_mem_entries insert_ok_ptsm get_eq_some_of_keyPresent keyPresent_pwmap_insert)
open AutomataBuilder.MatchingWritesContentsSpecs (WritesIn StoredWritesCovered)

/-! ## §1 The guarded write

`InsertExtendedProductsSpecs.insertExtWrite_contents` already splits the call into its four
branches; the pwm side only needs the `Ok` branch (where the insert succeeded, hence did not take
the `Frozen` path, and the extension's binding is in the returned map).  In the three `Err` branches
the trie is returned unchanged, which is the invariant's `StoredIn trie mp` disjunct. -/

/-- **The guarded write preserves the invariant**: whatever the returned trie stores is one of the
products whose `WritesIn` the caller supplies, or is present in the returned writes map. -/
theorem insertExtWrite_present (self : MTB) (epw : PWM) (trie : Trie) (e : MTP) (w : MTS)
    (L0 : List MTP) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ KeyPresent epw mp) →
      ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ KeyPresent epw' mp := by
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
  obtain ⟨ins, epw1, hins, h⟩ := AutomataBuilder.InsertExtendedProductsSpecs.bind_uncurry_eq_ok h
  cases ins with
  | Ok u =>
    obtain ⟨trie1, htrie1, hfin⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, rfl⟩ := hfin
    -- the insert succeeded, so the extension's binding is in `epw1`
    obtain ⟨self₂, hptsm, hmap⟩ := insert_ok_ptsm epw e w epw1 hins
    obtain ⟨wb, hmem⟩ := ptsm_insert_mem_entries epw.prod_to_state_map e w.tape_no
      w.tape_cell_state self₂ hptsm
    have hkp : KeyPresent epw1 e :=
      ⟨e, wb, by rw [hmap]; exact hmem, mpBEq_self e⟩
    rcases storedIn_insert_product trie e trie1 htrie1 mp hm with rfl | hst
    · exact Or.inr hkp
    · rcases hinv mp hst with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (keyPresent_pwmap_insert epw e w (core.result.Result.Ok u) epw1 hins mp hk)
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
      · exact Or.inr (keyPresent_pwmap_insert epw e w (core.result.Result.Err err) epw1 hins mp hk)
    · -- Frozen
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hinv mp hm with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (keyPresent_pwmap_insert epw e w (core.result.Result.Err err) epw1 hins mp hk)
    · -- MissingProduct
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rcases hinv mp hm with h0 | hk
      · exact Or.inl h0
      · exact Or.inr (keyPresent_pwmap_insert epw e w (core.result.Result.Err err) epw1 hins mp hk)

/-! ## §2 The three loops -/

/-- **The write-state loop**: it writes the same extension once per write state, and every write
either lands in both structures or in neither, so the invariant is preserved. -/
theorem loop3_present (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List MTS), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ KeyPresent epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ KeyPresent epw' mp := by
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
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons w ws =>
      rw [bsNext_cons, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : ws.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ KeyPresent epw1 mp :=
          insertExtWrite_present self epw trie e w L0 r epw1 trie1 hcall hinv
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

/-- **The extension-set loop**: each element of the remaining set is run through the write-state
loop at the current structures. -/
theorem loop2_present (self : MTB) (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ KeyPresent epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ KeyPresent epw' mp := by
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
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons e es' =>
      rw [setNext_cons, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : es'.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨bsit, hbiter, h⟩ := bind_eq_ok h
        have hbs : bsit = (⟨writes.elems⟩ : BSIter) := by
          rw [btreeIter_eq] at hbiter
          exact (Result.ok_injective hbiter).symm
        rw [hbs] at h
        obtain ⟨p, hloop3, h⟩ := bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ KeyPresent epw1 mp :=
          loop3_present self e writes.elems.length writes.elems le_rfl epw trie failure L0
            epw1 trie1 failure1 hloop3 hinv
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 L0 epw' trie' f h hinv1 mp hm
      · -- the failure flag is already set: nothing is inserted
        exact ih es'.length hlen' es' le_rfl epw trie failure L0 epw' trie' f h hinv mp hm

/-- **The zip loop**: the pairs the zip has not produced yet each get their extension's write loop. -/
theorem loop1_present (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter), zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err) (L0 : List MTP)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        (∀ mp, StoredIn trie mp → mp ∈ L0 ∨ KeyPresent epw mp) →
        ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ KeyPresent epw' mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure L0 epw' trie' f h hinv mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1]
      at h
    cases zs with
    | nil =>
      obtain ⟨z', hnext⟩ := zipNext_nil hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hinv mp hm
    | cons q zs' =>
      obtain ⟨p, e⟩ := q
      obtain ⟨z', hnext, hzr⟩ := zipNext_cons hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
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
        have hinv1 : ∀ mp, StoredIn trie1 mp → mp ∈ L0 ∨ KeyPresent epw1 mp :=
          loop2_present self writes e.elems.length e.elems le_rfl epw trie failure L0
            epw1 trie1 failure1 hloop2 hinv
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw1 trie1 failure1 L0 epw' trie' f h
          hinv1 mp hm
      · -- the failure flag is already set: nothing is inserted
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw trie failure L0 epw' trie' f h hinv mp hm

/-! ## §3 The whole extended-products pass -/

/-- **`_insert_extended_products` preserves the invariant.**  (The zip pairs `preexisting_products`
with the extension vector, in order.) -/
theorem insertExtendedProducts_present (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie) (L0 : List MTP)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    (∀ mp, StoredIn trie0 mp → mp ∈ L0 ∨ KeyPresent epw0 mp) →
      ∀ mp, StoredIn trie' mp → mp ∈ L0 ∨ KeyPresent epw' mp := by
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
    exact loop1_present self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none L0 epw1 trie1 none hloop hinv mp hm
  | some err =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_present self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none L0 epw1 trie1 (some err) hloop hinv mp hm

/-! ## §4 The residue -/

/-- **`StoredWritesCovered` from the invariant.**  Every stored product is either in the caller's
list `L0` (whose `WritesIn` facts it supplies) or `KeyPresent`, and for a `KeyPresent` product `get`
answers (the map's `UniqBEq` invariant) with a table the caller's value fact covers. -/
theorem storedWritesCovered_of_keyPresent (pre : Trie) (epw : PWM) (pw : WriteMap)
    (L0 : List MTP)
    (hcont : ∀ mp, StoredIn pre mp → mp ∈ L0 ∨ KeyPresent epw mp)
    (huniq : UniqBEq mpBEq epw.prod_to_state_map.prod_to_state_map.entries)
    (hL : ∀ p, p ∈ L0 → WritesIn epw pw p)
    (hK : ∀ p, KeyPresent epw p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get epw p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre epw pw := by
  intro mp hmp
  rcases hcont mp hmp with hmem | hkp
  · exact hL mp hmem
  · obtain ⟨w, hget⟩ := get_eq_some_of_keyPresent epw mp huniq hkp
    exact ⟨w, hget, hK mp hkp w hget⟩

/-- **`StoredWritesCovered` straight from the code's extension pass.**  `pre0` is stage 1's trie
(its products are `L0`, whose `WritesIn` facts the caller supplies), `pre` is `pre0` after
`_insert_extended_products`, and the map is the pass's own
`extended_preexisting_products1`. -/
theorem storedWritesCovered_of_extensionPass (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (pre0 : Trie) (epw' : PWM) (pre : Trie)
    (L0 : List MTP) (pw : WriteMap)
    (h1 : ∀ mp, StoredIn pre0 mp → mp ∈ L0)
    (h2 : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 pre0 = Result.ok (core.result.Result.Ok (), epw', pre))
    (huniq : UniqBEq mpBEq epw'.prod_to_state_map.prod_to_state_map.entries)
    (hL : ∀ p, p ∈ L0 → WritesIn epw' pw p)
    (hK : ∀ p, KeyPresent epw' p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get epw' p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre epw' pw := by
  refine storedWritesCovered_of_keyPresent pre epw' pw L0 ?_ huniq hL hK
  intro mp hmp
  exact insertExtendedProducts_present self products exts pwm epw0 pre0
    (core.result.Result.Ok ()) epw' pre L0 h2
    (fun mp0 h0 => Or.inl (h1 mp0 h0)) mp hmp

end

end AutomataBuilder.InsertExtendedProductsWritesSpecs
