/-
**The distinct-key invariant `UniqBEq` along the pipeline that builds the writes map** — the last
container-side piece of `MatchingWritesContentsSpecs.WritesIn`.

Session 102 closed the *container* half of `WritesIn` (`get pwm p = .Ok (some w)` for `KeyPresent p`)
and session 103 closed *which* products are `KeyPresent`, up to the map's `UniqBEq mpBEq` and the
analysis' value fact.  This module discharges the `UniqBEq` premise from the code:

    ProductWritesMap::new                entries := []                    uniq_nil
    ProductWritesMap::_insert            ProductToStateMap::insert         pwmap_insert_uniq
    ProductWritesMap::_insert_writes     one _insert per table pair        §2
    ProductWritesMap::merge              _insert_writes per binding        §3
    ProductWritesMap::freeze             record update                     freeze_uniq (s39)
    _insert_extended_product_write       one insert (+ trie work)          §5
    _insert_extended_products            the three nested loops            §5
    insert_neutral_product               one _insert per offset-0 term     §6
    build_product_same_writes_map        its three root loops              §6

The loop inductions are branch-for-branch copies of `InsertExtendedProductsWritesSpecs`' `_present`
lemmas with `KeyPresent`/`StoredIn` replaced by `UniqBEq`; the invariant only ever asks an insert to
preserve a property of its receiver, so no branch needs to know *which* table it wrote.

| item | content |
|---|---|
| `insert_raw_uniq` | `_insert` preserves the invariant (`pwmap_insert_uniq`, definitionally) |
| `insertWritesLoop_uniq` / `insertWrites_uniq` | `_insert_writes` does |
| `mergeLoop_uniq` / **`merge_uniq`** | `merge` does |
| `new_uniq` | `ProductWritesMap::new`'s empty binding list satisfies it |
| `insertExtWrite_uniq` / `loop3/2/1_uniq` / **`insertExtendedProducts_uniq`** | the extension pass does |
| `neutralLoop_uniq` / `neutralInsert_uniq` / `productSameWritesLoop_uniq` / **`productSameWritesMap_uniq`** | `build_product_same_writes_map` does |
| **`pipeline_uniq`** | the map the two merges of `compile_tapes` build does (from `new`) |
| `extensionPass_uniq` / `productSameWritesMap_uniq` (§7) | and so do the two merged maps, from `new` |
| **`storedWritesCovered_of_merges_val3`** / **`storedWritesCovered_of_pipeline_uniq`** (§8) | the residue, with `L0`'s side on the second merge's install half and `UniqBEq` derived |
| **`storedWritesCovered_of_compileTapes`** (§9) | the same at `compile_tapes`' own position — where the `L0` side is *vacuous* (the pass starts from `spawn_root`), leaving only the value half |

### The receiver of the first merge is the *empty* map

`compile_tapes` builds the map the matching load reads out of `ProductWritesMap::new`:

    let mut product_writes_map = ProductWritesMap::new();          -- empty
    product_writes_map.merge(&extended_preexisting_products)?;      -- pwm1 = new ⊕ epw
    product_writes_map.merge(&covering_product_writes_map)?;        -- pwm2 = pwm1 ⊕ val3

so `merge`'s receiver in both steps carries no keys of its own, and stage 1's products can only be
answered through a merge's *install* half (the second one: `val3`'s tables, built by
`build_product_same_writes_map`).  `storedWritesCovered_of_merges_val3` (§8) is the residue's statement with
that side of the ledger, next to session 103's `storedWritesCovered_of_merges` (whose `hL0` reads the
*receiver's* keys and is therefore only satisfiable by an empty `L0` at this position of
`compile_tapes`).
### The `L0` side is vacuous at that position

The next session's handover named `∀ p ∈ L0, ShapeOK val3 p` as the remaining container gap.  §9
shows it is not needed: the trie the extension pass starts from is
`MultiTapeProductTrie::spawn_root` — the *empty* node.  `preexisting_products_trie`, the trie
`compile_tapes_loop1` fills with the pre-existing products, is only the argument of
`build_extended_products_for`; it is neither the trie the pass mutates, nor the one
`build_product_same_writes_map` takes as exclusions, nor the one the matching load reads.  So
session 103b's `insertExtendedProducts_shapeOK` gives `StoredIn pre mp → ShapeOK epw mp` with **no**
`L0`, and `hL0` quantifies over `[]`: every product the trie stores is installed by the pass itself,
with an insert that writes a non-empty table.  `storedWritesCovered_of_compileTapes` therefore
derives `StoredWritesCovered pre pwm2 pw` from the code's own steps with only the *value* half as
input.
-/
import AutomataBuilder.ProductWritesMergeSpecs
import AutomataBuilder.ReverseStateEqMapUniqSpecs
import AutomataBuilder.InsertExtendedProductsShapeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesMapUniqSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BMapIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev ProdIter := indexmap.map.iter.Iter MTP WriteMap
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev ResUnit := core.result.Result Unit PWE
abbrev ResErr := core.result.Result Unit Err
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev BSetMTS := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev SetIter := indexmap.set.iter.Iter MTP
abbrev BSIter := alloc.collections.btree.set.Iter MTS
abbrev VecIndexSet := alloc.vec.into_iter.IntoIter IndexSet
abbrev ZipIter := core.iter.adapters.zip.Zip (core.slice.iter.Iter MTP) VecIndexSet
abbrev Call :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write
abbrev Loop3 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
abbrev Loop2 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
abbrev Loop1 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
abbrev RootIter := core.slice.iter.Iter MTP
abbrev TermIter := alloc.vec.into_iter.IntoIter automata.terms_multitape.MultiTapeTerm

/-- The map's binding list. -/
abbrev Bindings (self : PWM) : List (MTP × WriteMap) := self.prod_to_state_map.prod_to_state_map.entries

open AutomataBuilder.ResultLaws
open AutomataBuilder.ProductToStateMapUniqSpecs (UniqBEq uniq_nil pwmap_insert_uniq
  freeze_uniq to_unfrozen_uniq)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductWritesGetSpecs (KeyPresent KeyPresentOn)
open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)
open AutomataBuilder.MatchingWritesContentsSpecs (WritesIn StoredWritesCovered)
open AutomataBuilder.InsertExtendedProductsShapeSpecs (ShapeOK ShapeOKOn
  keyPresentNEOn_of_shapeOKOn)
open AutomataBuilder.ProductWritesMergeSpecs (bmapNext_nil bmapNext_cons bmapIter_eq
  prodNext_nil prodNext_cons fromResidual_pwe_eq)
open AutomataBuilder.InsertExtendedProductsSpecs (bsNext_nil bsNext_cons setNext_nil setNext_cons
  btreeIter_eq indexSetIter_eq zipRemaining zipRemaining_cons zipNext_cons zipNext_nil)

/-! ## §1 One `_insert`

`_insert self p tn cs` is `insert self p ⟨tn, cs⟩` (the model's `insert` is defined to be `_insert`
at the state's two fields), so session 39's `pwmap_insert_uniq` applies as is. -/

/-- **`_insert` preserves the invariant.** -/
theorem insert_raw_uniq (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') :=
  pwmap_insert_uniq self product ⟨tn, cs⟩ r self' hinv h

/-! ## §2 `_insert_writes`

The loop walks one binding's *table* and inserts each pair at `copy product`; every step is one
`_insert` of the same receiver, so the invariant survives whatever the tables and the branches are.
`copy` is the identity (`ProductCopySpecs.product_copy_eq`). -/

/-- **`_insert_writes_loop` preserves the invariant.** -/
theorem insertWritesLoop_uniq (product : MTP) :
    ∀ (n : Nat) (es : List (Std.U16 × Std.U32)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap._insert_writes_loop
            (⟨es⟩ : BMapIter) self product = Result.ok (r, self') →
        UniqBEq mpBEq (Bindings self) → UniqBEq mpBEq (Bindings self') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h hinv
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        bmapNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hinv
    | cons x xs =>
      obtain ⟨tn, cs⟩ := x
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        bmapNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hinv1 : UniqBEq mpBEq (Bindings self1) :=
        insert_raw_uniq self product tn cs r1 self1 hins hinv
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact ih xs.length hlen' xs le_rfl self1 r self' h hinv1
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hinv1

/-- **`_insert_writes` preserves the invariant.** -/
theorem insertWrites_uniq (self : PWM) (product : MTP) (writes : WriteMap)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert_writes self product writes
      = Result.ok (r, self'))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') := by
  unfold automata.product_writes_map.ProductWritesMap._insert_writes at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [bmapIter_eq] at hit
  have his : it = (⟨writes.entries⟩ : BMapIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact insertWritesLoop_uniq product writes.entries.length writes.entries le_rfl
    self r self' h hinv

/-! ## §3 `merge`

`merge self other` iterates `other` and calls `_insert_writes` per binding, so §2 gives the step. -/

/-- **`merge_loop` preserves the invariant.** -/
theorem mergeLoop_uniq :
    ∀ (n : Nat) (es : List (MTP × WriteMap)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.merge_loop (⟨es⟩ : ProdIter) self
            = Result.ok (r, self') →
        UniqBEq mpBEq (Bindings self) → UniqBEq mpBEq (Bindings self') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h hinv
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_nil,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hinv
    | cons x xs =>
      obtain ⟨k, w⟩ := x
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hinv1 : UniqBEq mpBEq (Bindings self1) := insertWrites_uniq self k w r1 self1 hins hinv
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact ih xs.length hlen' xs le_rfl self1 r self' h hinv1
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hinv1

/-- **`merge` preserves the invariant.** -/
theorem merge_uniq (self other : PWM) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.merge self other = Result.ok (r, self'))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') := by
  unfold automata.product_writes_map.ProductWritesMap.merge at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [AutomataBuilder.WhitelistContentSpecs.productWritesMap_iter_eq] at hit
  have his : it = (⟨Bindings other⟩ : ProdIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact mergeLoop_uniq (Bindings other).length (Bindings other) le_rfl self r self' h hinv

/-! ## §4 The empty map

`ProductWritesMap::new`'s binding list is `[]` (session 39's `new_eq`), and the empty list satisfies
the invariant (`uniq_nil`). -/

/-- **`ProductWritesMap::new` satisfies the invariant.** -/
theorem new_uniq (pwm : PWM)
    (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm) :
    UniqBEq mpBEq (Bindings pwm) := by
  have he : pwm.prod_to_state_map.prod_to_state_map.entries = [] :=
    AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm h
  change UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries
  rw [he]
  exact uniq_nil

/-! ## §5 The extension pass

`_insert_extended_product_write` inserts one (extension, write state) pair into the map and, when the
insert succeeded, into the trie; the three `Err` branches only *read* (they build the
`ExtendedProductOutputConflict` error out of the builder's own structures).  So the map changes only
through the insert, in every branch: `pwmap_insert_uniq` is the whole step, and the three loops are
copies of `InsertExtendedProductsWritesSpecs`' `loop3/2/1_present` with `StoredIn`-correlation
replaced by `UniqBEq`. -/

/-- **The guarded write preserves the invariant.** -/
theorem insertExtWrite_uniq (self : MTB) (epw : PWM) (trie : Trie) (e : MTP) (w : MTS) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      UniqBEq mpBEq (Bindings epw) → UniqBEq mpBEq (Bindings epw') := by
  intro r epw' trie' h hinv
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
  have hinv1 : UniqBEq mpBEq (Bindings epw1) :=
    pwmap_insert_uniq epw e w ins epw1 hinv hins
  cases ins with
  | Ok u =>
    obtain ⟨trie1, -, hfin⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, -⟩ := hfin
    exact hinv1
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hinv1
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hinv1
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hinv1

/-- **The write-state loop.** -/
theorem loop3_uniq (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List MTS), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        UniqBEq mpBEq (Bindings epw) → UniqBEq mpBEq (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hinv
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
      (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [bsNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact hinv
    | cons w ws =>
      rw [bsNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : ws.length < n := by simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hinv1 : UniqBEq mpBEq (Bindings epw1) :=
          insertExtWrite_uniq self epw trie e w r epw1 trie1 hcall hinv
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 failure epw' trie' f h hinv1
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          exact ih ws.length hlen' ws le_rfl epw1 trie1 (some err) epw' trie' f h hinv1
      · exact ih ws.length hlen' ws le_rfl epw trie failure epw' trie' f h hinv

/-- **The extension-set loop.** -/
theorem loop2_uniq (self : MTB) (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        UniqBEq mpBEq (Bindings epw) → UniqBEq mpBEq (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h hinv
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
      (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [setNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact hinv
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
        have hinv1 : UniqBEq mpBEq (Bindings epw1) :=
          loop3_uniq self e writes.elems.length writes.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop3 hinv
        exact ih es'.length hlen' es' le_rfl epw1 trie1 failure1 epw' trie' f h hinv1
      · exact ih es'.length hlen' es' le_rfl epw trie failure epw' trie' f h hinv

/-- **The zip loop.** -/
theorem loop1_uniq (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter), zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        UniqBEq mpBEq (Bindings epw) → UniqBEq mpBEq (Bindings epw') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure epw' trie' f h hinv
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1]
      at h
    cases zs with
    | nil =>
      obtain ⟨z', hnext⟩ := zipNext_nil hzs
      rw [hnext, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact hinv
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
        have hinv1 : UniqBEq mpBEq (Bindings epw1) :=
          loop2_uniq self writes e.elems.length e.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop2 hinv
        exact ih zs'.length hlen' zs' z' hzr le_rfl epw1 trie1 failure1 epw' trie' f h hinv1
      · exact ih zs'.length hlen' zs' z' hzr le_rfl epw trie failure epw' trie' f h hinv

/-- **The whole extended-products pass preserves the invariant.**  (The zip pairs
`preexisting_products` with the extension vector, in order.) -/
theorem insertExtendedProducts_uniq (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie'))
    (hinv : UniqBEq mpBEq (Bindings epw0)) :
    UniqBEq mpBEq (Bindings epw') := by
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
    exact loop1_uniq self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none epw1 trie1 none hloop hinv
  | some err =>
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact loop1_uniq self pwm (List.zip products.val exts.val).length
      (List.zip products.val exts.val)
      (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
      epw0 trie0 none epw1 trie1 (some err) hloop hinv

/-! ## §6 `build_product_same_writes_map`

`insert_neutral_product` inserts one write per offset-0 term of the product (`copy product` is the
product itself), and the three root loops of `build_product_same_writes_map` run it over a product
list.  The map is `ProductWritesMap::new` at the start and only ever receives inserts. -/

/-- **`insert_neutral_product_loop` preserves the invariant.** -/
theorem neutralLoop_uniq (product : MTP) :
    ∀ (l : List automata.terms_multitape.MultiTapeTerm) (it : TermIter), it.val = l →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop it self product
            = Result.ok (r, self') →
        UniqBEq mpBEq (Bindings self) → UniqBEq mpBEq (Bindings self') := by
  intro l
  induction l with
  | nil =>
    intro it hit self r self' h hinv
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil it hit, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hinv
  | cons x xs ih =>
    intro it hit self r self' h hinv
    obtain ⟨v', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons it x xs hit
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      hnext, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · -- a non-zero offset: no insert
      exact ih v' hval self r self' h hinv
    · -- offset 0: one `_insert`
      rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : UniqBEq mpBEq (Bindings self1) :=
        insert_raw_uniq self product x.state.1 x.state.2 r1 self1 hins hinv
      cases r1 with
      | Ok u =>
        cases u
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact ih v' hval self1 r self' h hinv1
      | Err e =>
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hinv1

/-- **`insert_neutral_product` preserves the invariant.** -/
theorem neutralInsert_uniq (self : PWM) (product : MTP) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert_neutral_product self product
      = Result.ok (r, self'))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') := by
  unfold automata.product_writes_map.ProductWritesMap.insert_neutral_product at h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  have hit' : it = (⟨v.slice⟩ : TermIter) := by
    rw [show alloc.vec.IntoIteratorVec.into_iter v = Result.ok (⟨v.slice⟩ : TermIter) from rfl]
      at hit
    exact (Result.ok_injective hit).symm
  rw [hit'] at h
  exact neutralLoop_uniq product v.val (⟨v.slice⟩ : TermIter) rfl self r self' h hinv

/-- **`build_product_same_writes_map_loop2` preserves the invariant** (the root-products loop). -/
theorem productSameWritesLoop_uniq :
    ∀ (l : List MTP) (iter : RootIter),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (self : PWM) (failure : Option Err) (self' : PWM) (f : Option Err),
        automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2
            iter self failure = Result.ok (self', f) →
        UniqBEq mpBEq (Bindings self) → UniqBEq mpBEq (Bindings self') := by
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
        ({ slice := iter.slice, i := iter.i + 1 } : core.slice.iter.Iter MTP) = ps := by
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
      have hinv1 : UniqBEq mpBEq (Bindings self1) := neutralInsert_uniq self p r1 self1 hins hinv
      cases r1 with
      | Ok u =>
        cases u
        exact ih _ hdrop self1 failure self' f h hinv1
      | Err err =>
        obtain ⟨cte, -, h⟩ := bind_eq_ok h
        exact ih _ hdrop self1 (some cte) self' f h hinv1
    · exact ih _ hdrop self failure self' f h hinv

/-- **A root loop over an exhausted product list leaves the map alone** — the `has_end_product` and
"no nested products" branches of `build_product_same_writes_map` (`loop0`, `loop3`). -/
theorem productSameWritesLoop0_uniq (iter : RootIter) (self : PWM) (failure : Option Err)
    (self' : PWM) (f : Option Err)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0
      iter self failure = Result.ok (self', f))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  have hp := Result.ok_injective h
  have h1 : self = self' := (Prod.mk.inj hp).1
  subst h1
  exact hinv

/-- The same for `loop3`. -/
theorem productSameWritesLoop3_uniq (iter : RootIter) (self : PWM) (failure : Option Err)
    (self' : PWM) (f : Option Err)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3
      iter self failure = Result.ok (self', f))
    (hinv : UniqBEq mpBEq (Bindings self)) :
    UniqBEq mpBEq (Bindings self') := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  have hp := Result.ok_injective h
  have h1 : self = self' := (Prod.mk.inj hp).1
  subst h1
  exact hinv

/-! ## §7 The pipeline

`compile_tapes` builds the map the matching load reads out of `ProductWritesMap::new` and two
merges, so §3 + §4 give its `UniqBEq` as soon as the two merged maps have it:

    product_writes_map = ProductWritesMap::new();          -- uniq_nil
    merge(&extended_preexisting_products)?;                 -- §3 (install half unused here)
    merge(&covering_product_writes_map)?;                   -- §3

The two merged maps are the extension pass's (`§5`, from `ProductWritesMap::new` plus the pass's
inserts — `extensionPass_uniq`) and `build_product_same_writes_map`'s (`§6`, from
`ProductWritesMap::new` plus `neutralInsert_uniq`). -/

/-- **The invariant for the map the two merges of `compile_tapes` build.** -/
theorem pipeline_uniq (pwm0 epw val3 pwm1 pwm2 : PWM)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (he : UniqBEq mpBEq (Bindings epw)) (hv : UniqBEq mpBEq (Bindings val3)) :
    UniqBEq mpBEq (Bindings pwm2) :=
  merge_uniq pwm1 val3 (core.result.Result.Ok ()) pwm2 h2
    (merge_uniq pwm0 epw (core.result.Result.Ok ()) pwm1 h1 (new_uniq pwm0 hnew))

/-- **The extension map's invariant, from `ProductWritesMap::new` through the pass.** -/
theorem extensionPass_uniq (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok epw0)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    UniqBEq mpBEq (Bindings epw') :=
  insertExtendedProducts_uniq self products exts pwm epw0 trie0 r epw' trie' h
    (new_uniq epw0 hnew)

/-- **`build_product_same_writes_map`'s invariant, from `ProductWritesMap::new`.**  The three root
loops: `loop0`/`loop3` run over the empty vector (`Vec.new`), `loop1` only collects products (it
never touches the map), and `loop2` runs `insert_neutral_product` over the collected roots. -/
theorem productSameWritesMap_uniq (overlaps : automata.tape_overlaps.TapeOverlaps)
    (pexcl : Trie) :
    ∀ (r : core.result.Result PWM Err),
      automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map overlaps pexcl
        = Result.ok r →
      ∀ pwm : PWM, r = core.result.Result.Ok pwm → UniqBEq mpBEq (Bindings pwm) := by
  intro r h pwm hp
  subst hp
  have hh := h
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map at hh
  obtain ⟨combos, -, hh⟩ := bind_eq_ok hh
  obtain ⟨pwm0, hnew, hh⟩ := bind_eq_ok hh
  have hinv0 : UniqBEq mpBEq (Bindings pwm0) := new_uniq pwm0 hnew
  obtain ⟨b, -, hh⟩ := bind_eq_ok hh
  split at hh
  · -- `has_end_product`: `loop0` over the empty vector
    obtain ⟨iter, hiter, hh⟩ := bind_eq_ok hh
    have hiter' : iter
        = (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0#usize⟩ : RootIter) := by
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP))
          = Result.ok (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0#usize⟩ : RootIter)
          from rfl] at hiter
      exact (Result.ok_injective hiter).symm
    have hrem : AutomataBuilder.LoopSpecs.remaining iter = [] := by
      rw [hiter']
      simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref, alloc.vec.Vec.val,
        alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val]
    obtain ⟨p1, hloop0, hh⟩ := bind_eq_ok hh
    obtain ⟨pwm1, failure⟩ := p1
    simp only [Aeneas.Std.uncurry_apply_pair] at hh
    have hinv1 : UniqBEq mpBEq (Bindings pwm1) :=
      productSameWritesLoop0_uniq iter pwm0 none pwm1 failure hrem hloop0 hinv0
    split at hh
    · simp only [Result.ok.injEq] at hh
      have hpw : pwm1 = pwm := by simpa using hh
      subst hpw
      exact hinv1
    · simp at hh
  · obtain ⟨b1, -, hh⟩ := bind_eq_ok hh
    split at hh
    · -- nested products: collect the roots, then `loop2`
      obtain ⟨sub, -, hh⟩ := bind_eq_ok hh
      obtain ⟨ii, -, hh⟩ := bind_eq_ok hh
      obtain ⟨p2, hloop1, hh⟩ := bind_eq_ok hh
      obtain ⟨failure, roots⟩ := p2
      simp only [Aeneas.Std.uncurry_apply_pair] at hh
      split at hh
      · obtain ⟨iter1, hiter1, hh⟩ := bind_eq_ok hh
        have hiter1' : iter1 = (⟨alloc.vec.Vec.deref roots, 0#usize⟩ : RootIter) := by
          rw [show core.slice.Slice.iter (alloc.vec.Vec.deref roots)
              = Result.ok (⟨alloc.vec.Vec.deref roots, 0#usize⟩ : RootIter) from rfl] at hiter1
          exact (Result.ok_injective hiter1).symm
        have hrem : AutomataBuilder.LoopSpecs.remaining iter1 = roots.val := by
          rw [hiter1']
          simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref, alloc.vec.Vec.val,
            Slice.from_val]
        obtain ⟨p3, hloop2, hh⟩ := bind_eq_ok hh
        obtain ⟨pwm1, failure1⟩ := p3
        simp only [Aeneas.Std.uncurry_apply_pair] at hh
        have hinv1 : UniqBEq mpBEq (Bindings pwm1) :=
          productSameWritesLoop_uniq roots.val iter1 hrem pwm0 none pwm1 failure1 hloop2 hinv0
        split at hh
        · simp only [Result.ok.injEq] at hh
          have hpw : pwm1 = pwm := by simpa using hh
          subst hpw
          exact hinv1
        · simp at hh
      · simp at hh
    · -- no nested products: `loop3` over the empty vector
      obtain ⟨iter, hiter, hh⟩ := bind_eq_ok hh
      have hiter' : iter
          = (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0#usize⟩ : RootIter) := by
        rw [show core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP))
            = Result.ok (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0#usize⟩ : RootIter)
            from rfl] at hiter
        exact (Result.ok_injective hiter).symm
      have hrem : AutomataBuilder.LoopSpecs.remaining iter = [] := by
        rw [hiter']
        simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref, alloc.vec.Vec.val,
          alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val]
      obtain ⟨p1, hloop3, hh⟩ := bind_eq_ok hh
      obtain ⟨pwm1, failure⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at hh
      have hinv1 : UniqBEq mpBEq (Bindings pwm1) :=
        productSameWritesLoop3_uniq iter pwm0 none pwm1 failure hrem hloop3 hinv0
      split at hh
      · simp only [Result.ok.injEq] at hh
        have hpw : pwm1 = pwm := by simpa using hh
        subst hpw
        exact hinv1
      · simp at hh

/-! ## §8 The residue with the ledger the code actually has

Session 103's `storedWritesCovered_of_merges` reads `L0`'s container half off the **receiver** of the
first merge (`hL0 : ∀ p ∈ L0, KeyPresent self p`).  At the position `compile_tapes` uses that lemma
the receiver is the map `ProductWritesMap::new` returns — empty — so `KeyPresent self p` is false for
every `p`, and `L0`'s side has to come from somewhere else.  It comes from the **second** merge's
*install* half: `val3 = build_product_same_writes_map`'s tables (which is where session 102 said the
stage-1 products' tables live), and installing through `_insert_writes` needs a non-empty table,
i.e. `ShapeOK val3 p`.

`storedWritesCovered_of_merges_val3` is that statement: it takes the union of the two sides (so it
implies session 103's version), and `storedWritesCovered_of_pipeline_uniq` additionally derives the
map's `UniqBEq` from §7 instead of taking it as a premise. -/

/-- **`StoredWritesCovered` with `L0`'s container half from the receiver *or* from `val3`'s
non-empty tables.** -/
theorem storedWritesCovered_of_merges_val3
    (pre : Trie) (self epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (L0 : List MTP)
    (hcont : ∀ mp : MTP, StoredIn pre mp →
      mp ∈ L0 ∨ AutomataBuilder.ProductWritesMergeSpecs.KeyPresentNE (Bindings epw) mp)
    (hL0 : ∀ p : MTP, p ∈ L0 → KeyPresent self p ∨
      AutomataBuilder.InsertExtendedProductsShapeSpecs.ShapeOK val3 p)
    (h1 : automata.product_writes_map.ProductWritesMap.merge self epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (huniq : UniqBEq mpBEq (Bindings pwm2))
    (hval : ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre pwm2 pw := by
  have hm1 := AutomataBuilder.ProductWritesMergeSpecs.keyPresent_merge self epw
    (core.result.Result.Ok ()) pwm1 h1
  have hm2 := AutomataBuilder.ProductWritesMergeSpecs.keyPresent_merge pwm1 val3
    (core.result.Result.Ok ()) pwm2 h2
  refine AutomataBuilder.InsertExtendedProductsWritesSpecs.storedWritesCovered_of_keyPresent
    pre pwm2 pw L0 ?_ huniq ?_ hval
  · -- the trie's products: `epw`'s classes survive both merges
    intro mp hmp
    rcases hcont mp hmp with hmem | hkp
    · exact Or.inl hmem
    · exact Or.inr (hm2.1 mp (hm1.2 rfl mp hkp))
  · -- `L0`'s products: the receiver's classes, or `val3`'s non-empty tables
    intro p hp
    rcases hL0 p hp with hk | hs
    · have hkp : KeyPresent pwm2 p := hm2.1 p (hm1.1 p hk)
      obtain ⟨w, hget⟩ :=
        AutomataBuilder.ProductWritesGetSpecs.get_eq_some_of_keyPresent pwm2 p huniq hkp
      exact ⟨w, hget, hval p hkp w hget⟩
    · have hkp : KeyPresent pwm2 p :=
        hm2.2 rfl p
          (AutomataBuilder.InsertExtendedProductsShapeSpecs.keyPresentNEOn_of_shapeOKOn hs)
      obtain ⟨w, hget⟩ :=
        AutomataBuilder.ProductWritesGetSpecs.get_eq_some_of_keyPresent pwm2 p huniq hkp
      exact ⟨w, hget, hval p hkp w hget⟩

/-- **The residue with the map's `UniqBEq` derived from the code's two merges** (§7): with an empty
receiver, the remaining container inputs are the extension map's `KeyPresentNE` (sessions 102/103)
and `L0`'s own presence — the latter through `val3`'s non-empty tables. -/
theorem storedWritesCovered_of_pipeline_uniq
    (pre : Trie) (pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (L0 : List MTP)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (hcont : ∀ mp : MTP, StoredIn pre mp →
      mp ∈ L0 ∨ AutomataBuilder.ProductWritesMergeSpecs.KeyPresentNE (Bindings epw) mp)
    (hL0 : ∀ p : MTP, p ∈ L0 → KeyPresent pwm0 p ∨
      AutomataBuilder.InsertExtendedProductsShapeSpecs.ShapeOK val3 p)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (he : UniqBEq mpBEq (Bindings epw)) (hv : UniqBEq mpBEq (Bindings val3))
    (hval : ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre pwm2 pw :=
  storedWritesCovered_of_merges_val3 pre pwm0 epw val3 pwm1 pwm2 pw L0 hcont hL0 h1 h2
    (pipeline_uniq pwm0 epw val3 pwm1 pwm2 hnew h1 h2 he hv) hval

/-! ## §9 The container half of `WritesIn`, at `compile_tapes`' own position

§8's `storedWritesCovered_of_pipeline_uniq` takes `hL0 : ∀ p ∈ L0, KeyPresent pwm0 p ∨ ShapeOK val3 p`
on top of the extension pass's `KeyPresentNE`, and session 104's handover named that `L0` side the
remaining container gap.  At the position `compile_tapes` actually uses the lemma the gap is
*vacuous*: the trie the extension pass starts from is `MultiTapeProductTrie::spawn_root`, i.e. the
empty node, so the pass's own invariant (session 103b's `insertExtendedProducts_shapeOK`) reads
`StoredIn pre mp → ShapeOK epw mp` with no `L0` at all, and `hL0` quantifies over `[]`.

The reason the ledger carried an `L0` in the first place is `preexisting_products_trie` — the trie
session 101's `compileTapesLoop1_inserts_from_root` builds out of the pre-existing products.  That
trie is *not* the one `compile_tapes` hands to the pass (nor the one `build_product_same_writes_map`
takes as exclusions, nor the one the matching load reads): it is only the argument of
`build_extended_products_for`, i.e. the structure the *extension* computation walks.  The model says
so and so does the Rust:

    let preexisting_products_trie   = spawn_root();  compile_tapes_loop1 …  -- extensions only
    let extended_…_trie             = spawn_root();  _insert_extended_products(…, trie)  -- `pre`

So the container half of `WritesIn` has no `L0`: **every product the trie stores is installed by the
extension pass itself**, with an insert that writes a non-empty table, and the two merges transfer
those tables into the map the matching load reads.  What is left of `WritesIn` after this theorem is
the *value* half (`hval`) alone.

Everything else is derived: the pass's `ShapeOK` correlation (§§5–6 of s103b) and `UniqBEq` (§7),
the covering map's `UniqBEq` (§6), and the pipeline's `UniqBEq` (§7). -/

/-- **`StoredWritesCovered` from `compile_tapes`' own steps** — the spawned root, the extension
pass, `build_product_same_writes_map`, and the two merges, in the order the code runs them.  The
only input that is not a theorem is `hval`, the analysis' value fact. -/
theorem storedWritesCovered_of_compileTapes
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre))
    (hbuild : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map
      overlaps pre = Result.ok (core.result.Result.Ok val3))
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hval : ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre pwm2 pw := by
  -- the pass starts from the spawned root, so it starts from a trie that stores nothing
  have hpre0 : ∀ mp : MTP, ¬ StoredIn pre0 mp := by
    intro mp hmp
    have hroot : pre0 = (AutomataBuilder.InsertProductLoopSpecs.root : Trie) := by
      have h := hspawn
      rw [AutomataBuilder.InsertProductLoopSpecs.spawn_root_val] at h
      exact (Result.ok_injective h).symm
    subst hroot
    exact AutomataBuilder.InsertProductContentsSpecs.not_storedIn_empty none mp hmp
  -- hence the pass's invariant is the uncorrelated shape statement
  have hshape0 :=
    AutomataBuilder.InsertExtendedProductsShapeSpecs.insertExtendedProducts_shapeOK
      self products exts pwm pwm0 pre0 (core.result.Result.Ok ()) epw pre ([] : List MTP)
      hpass (fun mp hmp => absurd hmp (hpre0 mp))
  have hshape : ∀ mp : MTP, StoredIn pre mp → ShapeOK epw mp :=
    fun mp hmp => (hshape0 mp hmp).resolve_left (fun h => by simp at h)
  -- the two merged maps are `new`-built, so they are distinct-key maps (s104 §7)
  have he : UniqBEq mpBEq (Bindings epw) :=
    extensionPass_uniq self products exts pwm pwm0 pre0 (core.result.Result.Ok ()) epw pre
      hnew hpass
  have hv : UniqBEq mpBEq (Bindings val3) :=
    productSameWritesMap_uniq overlaps pre (core.result.Result.Ok val3) hbuild val3 rfl
  exact AutomataBuilder.InsertExtendedProductsShapeSpecs.storedWritesCovered_of_pipeline
    pre pwm0 epw val3 pwm1 pwm2 pw ([] : List MTP)
    (fun mp hmp => Or.inr (hshape mp hmp)) (fun p hp => by simp at hp)
    h1 h2 (pipeline_uniq pwm0 epw val3 pwm1 pwm2 hnew h1 h2 he hv) hval

end

end AutomataBuilder.ProductWritesMapUniqSpecs
