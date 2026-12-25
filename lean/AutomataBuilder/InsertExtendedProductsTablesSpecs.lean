/-
**The extension pass's tables** — the `epw` half of `WritesIn`'s value side, closed.

`compile_tapes`'s second stage (`_insert_extended_products`) inserts, for each stage-1 product and
each of its extensions, every write state the analysis' map holds for that product
(`get_multi_tape_writes_for`, see `ProductWritesMultiTapeWritesSpecs`).  Session 107's
`ProductWritesMergeTablesSpecs.$\S$1b` supplied the *step* (`insert_bindingsCovered`, at a successful
insert); what was missing is

1. a contents lemma for `get_multi_tape_writes_for` (`ProductWritesMultiTapeWritesSpecs`), and
2. the pass's own induction: the guarded write (`_insert_extended_product_write`) and its three
   nested loops (`loop3`/`loop2`/`loop1`), in the per-binding form `BindingsCovered` instead of
   `InsertExtendedProductsWritesSpecs`' container form `KeyPresent`.

This module is (2).  Note what it does **not** need: the extension relation.  `BindingsCovered` is
key-agnostic ("every table's entries are covered"), so which extension inherits from which source
product never enters the value half ($\S$37c of `summaries/claim2_denotation.md`); the only premise
about the input is the *analysis'* own map:

    BindingsCovered pw (Bindings pwm)  ⟹  BindingsCovered pw (Bindings epw)

| item | content |
|---|---|
| `insertRaw_bindingsCovered` | one `_insert`, at *any* result (`Ok` *and* `Err`: the conflict branch writes the existing table back through `entryInsert`, `ptsm_insert_contents_err`) |
| `insertExtWrite_bindingsCovered` | the guarded write of the extension pass |
| `loop3_bindingsCovered` | the write-state loop (it walks a `BTreeSet` of states) |
| `loop2_bindingsCovered` | the extension-set loop |
| `loop1_bindingsCovered` | the zip loop — where `getMultiTapeWritesFor_covered` supplies the states' coverage |
| `insertExtendedProducts_bindingsCovered` | the whole pass |
| **`bindingsCovered_of_extensionPass`** | the `epw` half, straight from the code's `_insert_extended_products` equation |
-/
import AutomataBuilder.InsertExtendedProductsSpecs
import AutomataBuilder.ProductWritesMergeTablesSpecs
import AutomataBuilder.ProductWritesMultiTapeWritesSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertExtendedProductsTablesSpecs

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
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev ResUnit := core.result.Result Unit PWE

open AutomataBuilder.ResultLaws (bind_eq_ok)
open AutomataBuilder.MapSpecs (lookupBy eqU16)
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy)
open AutomataBuilder.MTProductOrdSpecs (mpBEq)
open AutomataBuilder.ProductToStateMapContentsSpecs (lookupBy_eq_of_entryIndexBy)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered Bindings BindingsCovered
  bindingsCovered_entryInsert insertBy_absent_covered insertBy_lookup_covered)
open AutomataBuilder.ProductWritesMultiTapeWritesSpecs (getMultiTapeWritesFor_covered)

/-! ## $\S$1 One insert, at any result

`insert_bindingsCovered` ($\S$1b of `ProductWritesMergeTablesSpecs`) is stated at the `Ok ()` branch —
the one the loops of `ProductWritesMap::merge`/`_insert_writes` recurse on.  The extension pass's
guarded write instead *returns* the map component of the insert on every branch, so the invariant has
to survive the `Err` branch too.  There the insert wrote the existing table back
(`ptsm_insert_contents_err`: `entryInsert` at the class, with `W` the old table), so the step is the
same: `bindingsCovered_entryInsert` with `W`'s coverage coming from the map's own invariant. -/

/-- **One `_insert` preserves per-binding coverage, whatever it answers.** -/
theorem insertRaw_bindingsCovered {pw : WriteMap} {self : PWM} {product : MTP} {tn : Std.U16}
    {cs : Std.U32} {r : ResUnit} {self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hself : BindingsCovered pw (Bindings self)) (hx : Covered pw (tn, cs)) :
    BindingsCovered pw (Bindings self') := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hh)
    subst h2
    exact hself
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hh)
    subst h2
    change BindingsCovered pw ptsm.prod_to_state_map.entries
    cases rp with
    | Ok u =>
      cases u
      rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents
        self.prod_to_state_map product tn cs ptsm hins]
      cases hix : entryIndexBy mpBEq product self.prod_to_state_map.prod_to_state_map.entries with
      | none =>
        exact bindingsCovered_entryInsert pw product _
          (insertBy_absent_covered pw tn cs hx) _ hself
      | some q =>
        obtain ⟨B, i⟩ := q
        have hlook : lookupBy mpBEq product
            self.prod_to_state_map.prod_to_state_map.entries = some B :=
          lookupBy_eq_of_entryIndexBy product hix
        exact bindingsCovered_entryInsert pw product _
          (insertBy_lookup_covered pw product tn cs hlook hself hx) _ hself
    | Err e =>
      obtain ⟨W, hent, hW⟩ :=
        AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents_err
          self.prod_to_state_map product tn cs e ptsm hins
      rw [hent]
      refine bindingsCovered_entryInsert pw product W ?_ _ hself
      intro y hy
      rw [hW] at hy
      cases hix : entryIndexBy mpBEq product self.prod_to_state_map.prod_to_state_map.entries with
      | none =>
        rw [hix] at hy
        exact absurd hy List.not_mem_nil
      | some q =>
        obtain ⟨B, i⟩ := q
        rw [hix] at hy
        have hlook : lookupBy mpBEq product
            self.prod_to_state_map.prod_to_state_map.entries = some B :=
          lookupBy_eq_of_entryIndexBy product hix
        obtain ⟨kv, hmem, -, hval⟩ :=
          AutomataBuilder.RemapInvariants.lookupBy_some_witness mpBEq product hlook
        rw [← hval] at hy
        exact hself kv.1 kv.2 hmem y hy

/-- The same at `ProductWritesMap::insert` (its `_insert` at the state's two fields). -/
theorem insert_bindingsCovered_any {pw : WriteMap} {self : PWM} {product : MTP} {ts : MTS}
    {r : ResUnit} {self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self'))
    (hself : BindingsCovered pw (Bindings self))
    (hx : Covered pw (ts.tape_no, ts.tape_cell_state)) :
    BindingsCovered pw (Bindings self') :=
  insertRaw_bindingsCovered (pw := pw) h hself hx

/-! ## $\S$2 The guarded write

`_insert_extended_product_write` inserts the extension into the writes map first and only then into
the trie; the map it returns is the insert's own map component on every branch (the three error
branches only *read*, to build the conflict message).  So $\S$1 applies unchanged. -/

/-- **The guarded write preserves per-binding coverage.** -/
theorem insertExtWrite_bindingsCovered (self : MTB) (epw : PWM) (trie : Trie) (e : MTP)
    (w : MTS) (pw : WriteMap) :
    forall (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') ->
      BindingsCovered pw (Bindings epw) ->
      Covered pw (w.tape_no, w.tape_cell_state) ->
      BindingsCovered pw (Bindings epw') := by
  intro r epw' trie' h hcov hw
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
  cases ins with
  | Ok u =>
    obtain ⟨trie1, htrie1, hfin⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, rfl⟩ := hfin
    exact insert_bindingsCovered_any hins hcov hw
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := bind_eq_ok h
    split at h
    · -- ConflictingOutput: three binds that read, then the map of the failed insert
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact insert_bindingsCovered_any hins hcov hw
    · -- Frozen
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact insert_bindingsCovered_any hins hcov hw
    · -- MissingProduct
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact insert_bindingsCovered_any hins hcov hw

/-! ## §3 The three loops

Branch-for-branch copies of `InsertExtendedProductsWritesSpecs`' `loop*_present`, with
`KeyPresent` replaced by `BindingsCovered` — the invariant the *value* half carries.  The write-state
loop (`loop3`) additionally needs "the states it walks are covered", which `loop1` supplies from
`getMultiTapeWritesFor_covered`. -/

/-- **The write-state loop**: it writes the same extension once per write state of the source
product, and each write either lands in the map or leaves it alone. -/
theorem loop3_bindingsCovered (self : MTB) (e : MTP) (pw : WriteMap) :
    ∀ (n : Nat) (es : List MTS), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        BindingsCovered pw (Bindings epw) →
        (∀ w ∈ es, Covered pw (w.tape_no, w.tape_cell_state)) →
        BindingsCovered pw (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hcov hset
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
      exact hcov
    | cons w ws =>
      rw [bsNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : ws.length < n := by simp only [List.length_cons] at hlen; omega
      have hset' : ∀ y ∈ ws, Covered pw (y.tape_no, y.tape_cell_state) :=
        fun y hy => hset y (List.mem_cons_of_mem _ hy)
      split at h
      · obtain ⟨p, hcall, h⟩ := bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hcov1 : BindingsCovered pw (Bindings epw1) :=
          insertExtWrite_bindingsCovered self epw trie e w pw r epw1 trie1 hcall hcov
            (hset w List.mem_cons_self)
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 failure epw' trie' f h hcov1 hset'
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 (some err) epw' trie' f h hcov1 hset'
      · -- the failure flag is already set: nothing is inserted
        exact ih ws.length hlen' ws le_rfl epw trie failure epw' trie' f h hcov hset'

/-- **The extension-set loop**: each element of the remaining set is run through the write-state
loop at the current structures. -/
theorem loop2_bindingsCovered (self : MTB) (writes : BSetMTS) (pw : WriteMap) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        BindingsCovered pw (Bindings epw) →
        (∀ w ∈ writes.elems, Covered pw (w.tape_no, w.tape_cell_state)) →
        BindingsCovered pw (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hcov hset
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
      exact hcov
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
        have hcov1 : BindingsCovered pw (Bindings epw1) :=
          loop3_bindingsCovered self e pw writes.elems.length writes.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop3 hcov hset
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 epw' trie' f h hcov1 hset
      · -- the failure flag is already set: nothing is inserted
        exact ih es'.length hlen' es' le_rfl epw trie failure epw' trie' f h hcov hset

/-- **The zip loop**: the pairs the zip has not produced yet each get their extension's write
loop; the write states come from the analysis' map (`getMultiTapeWritesFor_covered`). -/
theorem loop1_bindingsCovered (self : MTB) (pwm : PWM) (pw : WriteMap) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter), zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        BindingsCovered pw (Bindings epw) →
        BindingsCovered pw (Bindings pwm) →
        BindingsCovered pw (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure epw' trie' f h hcov hpwm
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
      exact hcov
    | cons q zs' =>
      obtain ⟨p, e⟩ := q
      obtain ⟨z', hnext, hzr⟩ := zipNext_cons hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : zs'.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨writes, hget, h⟩ := bind_eq_ok h
        obtain ⟨siter, hiter, h⟩ := bind_eq_ok h
        have hsiter : siter = (⟨e.elems⟩ : SetIter) := by
          rw [indexSetIter_eq] at hiter
          exact (Result.ok_injective hiter).symm
        rw [hsiter] at h
        obtain ⟨p2, hloop2, h⟩ := bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p2
        have hset : ∀ w ∈ writes.elems, Covered pw (w.tape_no, w.tape_cell_state) :=
          fun w hw => getMultiTapeWritesFor_covered pw pwm p hpwm writes w hget hw
        have hcov1 : BindingsCovered pw (Bindings epw1) :=
          loop2_bindingsCovered self writes pw e.elems.length e.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop2 hcov hset
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw1 trie1 failure1 epw' trie' f h hcov1 hpwm
      · -- the failure flag is already set: nothing is inserted
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw trie failure epw' trie' f h hcov hpwm

/-! ## §4 The whole extended-products pass -/

/-- **`_insert_extended_products` preserves per-binding coverage** (the zip pairs
`preexisting_products` with the extension vector, in order). -/
theorem insertExtendedProducts_bindingsCovered (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie) (pw : WriteMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    BindingsCovered pw (Bindings epw0) →
    BindingsCovered pw (Bindings pwm) →
    BindingsCovered pw (Bindings epw') := by
  intro hepw hpwm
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
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_bindingsCovered self pwm pw (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none epw1 trie1 none hloop hepw hpwm
  | some err =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_bindingsCovered self pwm pw (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none epw1 trie1 (some err) hloop hepw hpwm

/-! ## §5 The headline: the `epw` half, from the analysis' map -/

/-- **`compile_tapes`' extension pass starts from the empty map** (`ProductWritesMap::new`), whose
coverage is vacuous. -/
theorem bindingsCovered_new (pw : WriteMap) (pwm0 : PWM)
    (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0) :
    BindingsCovered pw (Bindings pwm0) := by
  intro k w hmem
  have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm0 h
  rw [show Bindings pwm0 = ([] : List (MTP × WriteMap)) from he] at hmem
  exact absurd hmem List.not_mem_nil

/-- **The `epw` half of `WritesIn`'s value side, from the analysis' own map.**  `pwm` is
`compile_tapes`' `preexisting_writes_map` (`self.prod_to_state_map`, the map the analysis built), and
the conclusion is exactly the `hepw` premise of
`ProductWritesMergeTablesSpecs.hval_of_merges` / `…_neutral`. -/
theorem bindingsCovered_of_extensionPass (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie) (pw : WriteMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie'))
    (hepw0 : BindingsCovered pw (Bindings epw0))
    (hpwm : BindingsCovered pw (Bindings pwm)) :
    BindingsCovered pw (Bindings epw') :=
  insertExtendedProducts_bindingsCovered self products exts pwm epw0 trie0 r epw' trie' pw h
    hepw0 hpwm

/-- The same with `epw0` discharged by `ProductWritesMap::new`'s emptiness — the shape
`compile_tapes` uses. -/
theorem bindingsCovered_of_extensionPass' (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie) (pw : WriteMap)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok epw0)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie'))
    (hpwm : BindingsCovered pw (Bindings pwm)) :
    BindingsCovered pw (Bindings epw') :=
  bindingsCovered_of_extensionPass self products exts pwm epw0 trie0 r epw' trie' pw h
    (bindingsCovered_new pw epw0 hnew) hpwm

end

end AutomataBuilder.InsertExtendedProductsTablesSpecs
