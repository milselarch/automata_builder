/-
**Stage 1's keys reach the writes map** — `_insert_writes` and `merge` keep the classes they are
given, so the products `compile_tapes` copies out of `self.prod_to_state_map` stay answerable after
the two `ProductWritesMap::merge`s that build the map the matching load reads.

Session 102 closed the *extension* pass (`InsertExtendedProductsWritesSpecs`): every product the
trie stores is either one of stage 1's products (`L0`) or `KeyPresent` in the pass's own map `epw'`.
What that leaves of the container half of `WritesIn` is `L0`'s side — `get pwm p = .Ok (some w)` for
the products `compile_tapes` takes from `self.prod_to_state_map` — together with the fact that the
two merges of `compile_tapes`

    merge self.prod_to_state_map extended_preexisting_products1        (= pwm1)
    merge pwm1 (build_product_same_writes_map …)                      (= pwm2)

do not lose them.  Stage 1's products are *literally keys* of `self.prod_to_state_map`
(`compile_tapes_loop0` clones each binding's key), so the transfer is "a merge keeps `self`'s
classes" — and, for the extension map, "a merge installs `other`'s classes".

| item | content |
|---|---|
| `keyPresent_insert_raw` | `ProductWritesMap::_insert` keeps every present class (the two-field form of session 102's `keyPresent_pwmap_insert`) |
| `keyPresent_insert_raw_self` | and installs the product it inserts (both `Ok` and `Err` write the binding — `entryInsert` runs either way) |
| `insertWritesLoop_present` / `insertWrites_present` | `_insert_writes` keeps every present class, and installs its own product when its table is non-empty |
| `mergeLoop_present` / `keyPresent_merge` | `merge` keeps `self`'s classes and installs the (non-empty) tables of `other` |
| `keyPresentNE_of_keyPresent` | a `KeyPresent` class of a `UniqBEq` map with no empty table has a non-empty table |
| `compileTapesLoop0_keys` | `compile_tapes_loop0`'s vector is made of the bindings' keys (`clone` is the identity) |
| `keyPresent_of_compileTapesLoop0` | hence every stage-1 product is `KeyPresent` in `self.prod_to_state_map` |
| `storedWritesCovered_of_merges` | **the residue for the map the two merges build** |

### Why `KeyPresentNE`, and what the empty table costs

`merge` inserts `other`'s bindings through `_insert_writes`, which iterates the binding's *table*:
a binding whose table is `[]` inserts nothing at all (`_insert_writes_loop` returns `ok (Ok (), self)`
immediately).  So `merge` is **not** lossless for an arbitrary map — "`merge self other` answers
`other`'s keys" is false when `other` has an empty table.  The maps `compile_tapes` builds never do
(every binding comes from `ProductToStateMap::insert`, whose table is `insertBy eqU16 tn cs ·`, and
that is never `[]`), but that is a *shape* invariant, so the transfer is stated with the
non-emptiness carried in the witness:

    KeyPresentNE es p  :=  ∃ k w, (k, w) ∈ es ∧ mpBEq p k = true ∧ w.entries ≠ []

`keyPresentNE_of_keyPresent` bridges session 102's `KeyPresent` to it: with the map's `UniqBEq` the
scan answers *this* binding, and with the shape invariant that table is non-empty.  (`NoEmptyTables`
below is `ReverseStateEqMapContentsSpecs.InvNE`; it is restated here so that the residue's
hypothesis is one name, and the extension pass's own copy of it — `epw'` starts from
`ProductWritesMap.new` and every insert is a `ProductToStateMap::insert` — is the piece still to be
discharged *from the code*.)
-/
import AutomataBuilder.InsertExtendedProductsWritesSpecs
import AutomataBuilder.ProductCopySpecs
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesMergeSpecs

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
abbrev ResUnit := core.result.Result Unit PWE

open AutomataBuilder.ResultLaws
open AutomataBuilder.IndexMapSpecs (lookupEq)
open AutomataBuilder.MapSpecs (lookupBy eqU16)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (UniqBEq mpBEq_symm mpBEq_trans)
open AutomataBuilder.ProductWritesGetSpecs (KeyPresent KeyPresentOn keyPresent_of_mem
  keyPresent_pwmap_insert insert_ok_ptsm ptsm_insert_mem_entries lookupEq_eq_some_of_mem_uniq
  lookupEq_eq_lookupBy get_eq_some_of_keyPresent)
open AutomataBuilder.MatchingWritesContentsSpecs (WritesIn StoredWritesCovered)
open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)

/-! ## §0 The two "shape" predicates -/

/-- **A class is present with a non-empty table**: one of the map's bindings is of `p`'s class and
its table is not `[]`.  This is the form `merge` can transfer (`_insert_writes` needs a pair to
insert). -/
def KeyPresentNE (es : List (MTP × WriteMap)) (p : MTP) : Prop :=
  ∃ k w, (k, w) ∈ es ∧ mpBEq p k = true ∧ w.entries ≠ []

/-- `KeyPresentNE` implies `KeyPresent` (forget the non-emptiness). -/
theorem keyPresentOn_of_keyPresentNE {es : List (MTP × WriteMap)} {p : MTP}
    (h : KeyPresentNE es p) : KeyPresentOn es p := by
  obtain ⟨k, w, hmem, hcls, -⟩ := h
  exact ⟨k, w, hmem, hcls⟩

/-- **No binding of the map has an empty table** (`ReverseStateEqMapContentsSpecs.InvNE`, read at
the class). -/
def NoEmptyTables (es : List (MTP × WriteMap)) : Prop :=
  ∀ (p : MTP) (W : WriteMap), lookupBy mpBEq p es = some W → W.entries ≠ []

/-- **`KeyPresent` + `UniqBEq` + no empty table give `KeyPresentNE`.**  With uniqueness the scan
answers *the* binding of the class, and the shape invariant says its table is non-empty. -/
theorem keyPresentNE_of_keyPresent (es : List (MTP × WriteMap)) (p : MTP)
    (huniq : UniqBEq mpBEq es) (hno : NoEmptyTables es) (hk : KeyPresentOn es p) :
    KeyPresentNE es p := by
  obtain ⟨k, w, hmem, hcls⟩ := hk
  have hle : lookupEq mpBEq p es = some w :=
    lookupEq_eq_some_of_mem_uniq mpBEq mpBEq_symm (fun a b c h1 h2 => mpBEq_trans h1 h2)
      es p k w hmem huniq hcls
  have hlb : lookupBy mpBEq p es = some w := by
    rw [← lookupEq_eq_lookupBy mpBEq mpBEq_symm p es]
    exact hle
  exact ⟨k, w, hmem, hcls, hno p w hlb⟩

/-- The `?` operator's residual at a `Result` error: `from_residual` of an `Err` is `ok (Err e)`
(the `FromSame` conversion is the identity — `ComboStepTotalSpecs.fromResidual_eq`'s statement at
this module's error type). -/
theorem fromResidual_pwe_eq (e : PWE) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame PWE)
        (core.result.Result.Err e : core.result.Result Never PWE)
      = Result.ok (core.result.Result.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind]
  rfl

/-! ## §1 The iterator views

Both iterators are `FunsExternal`'s models (`entries : List …`), so `next` hands out the head of the
remaining list and `iter` starts at the whole binding list.  Stated with the full instance names so
that they are `rw` patterns (session 101 finding 3). -/

theorem bmapNext_nil :
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (⟨[]⟩ : BMapIter) = Result.ok (none, (⟨[]⟩ : BMapIter)) := rfl

theorem bmapNext_cons (x : Std.U16 × Std.U32) (xs : List (Std.U16 × Std.U32)) :
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (⟨x :: xs⟩ : BMapIter) = Result.ok (some x, (⟨xs⟩ : BMapIter)) := rfl

theorem bmapIter_eq (m : WriteMap) :
    alloc.collections.btree.map.BTreeMap.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone m
      = Result.ok (⟨m.entries⟩ : BMapIter) := rfl

theorem prodNext_nil :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (⟨[]⟩ : ProdIter) = Result.ok (none, (⟨[]⟩ : ProdIter)) := rfl

theorem prodNext_cons (x : MTP × WriteMap) (xs : List (MTP × WriteMap)) :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (⟨x :: xs⟩ : ProdIter) = Result.ok (some x, (⟨xs⟩ : ProdIter)) := rfl

/-! ## §2 One `_insert`

`ProductWritesMap._insert` is `ProductWritesMap.insert`'s two-field form (`insert self p w` is
`_insert self p w.tape_no w.tape_cell_state`), so session 102's `keyPresent_pwmap_insert` applies as
is.  The *install* half does not need the insert to succeed: `ProductToStateMap::insert` writes its
`entryInsert` on both the `Ok` and the `Err` branch (only `frozen` skips it). -/

/-- **`_insert` keeps every present class.** -/
theorem keyPresent_insert_raw (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self')) :
    ∀ p : MTP, KeyPresent self p → KeyPresent self' p :=
  keyPresent_pwmap_insert self product ⟨tn, cs⟩ r self' h

/-- **A successful `_insert` installs the product it inserts.** -/
theorem keyPresent_insert_raw_self (self : PWM) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self')) :
    KeyPresent self' product := by
  have h' : automata.product_writes_map.ProductWritesMap.insert self product ⟨tn, cs⟩
      = Result.ok (core.result.Result.Ok (), self') := h
  obtain ⟨self₂, hptsm, hmap⟩ := insert_ok_ptsm self product ⟨tn, cs⟩ self' h'
  obtain ⟨wb, hmem⟩ := ptsm_insert_mem_entries self.prod_to_state_map product tn cs self₂ hptsm
  refine ⟨product, wb, ?_, mpBEq_self product⟩
  rw [hmap]
  exact hmem

/-! ## §3 `_insert_writes`

The loop walks a *table* (`BTreeMap Std.U16 Std.U32`) and inserts each of its pairs at `copy
product`; `copy` is the identity (`ProductCopySpecs.product_copy_eq`), so the inserted key is the
product itself.  An empty table inserts nothing, which is why the install half carries
`writes.entries ≠ []`. -/

/-- **`_insert_writes_loop` keeps every present class, and installs its product when its table is
non-empty.**  The second half is stated under `r = Ok ()` (the loop only reaches its `Ok` end
through successful inserts; an `Err` end is the `Frozen` residual, where nothing was written). -/
theorem insertWritesLoop_present (product : MTP) :
    ∀ (n : Nat) (es : List (Std.U16 × Std.U32)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap._insert_writes_loop
            (⟨es⟩ : BMapIter) self product = Result.ok (r, self') →
        (∀ p : MTP, KeyPresent self p → KeyPresent self' p) ∧
        (r = core.result.Result.Ok () → es ≠ [] → KeyPresent self' product) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        bmapNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun p hp => hp, fun _ hnil => absurd rfl hnil⟩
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
      have hkeep1 : ∀ p : MTP, KeyPresent self p → KeyPresent self1 p :=
        keyPresent_insert_raw self product tn cs r1 self1 hins
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        obtain ⟨hkeep2, -⟩ := ih xs.length hlen' xs le_rfl self1 r self' h
        exact ⟨fun p hp => hkeep2 p (hkeep1 p hp),
          fun _ _ => hkeep2 product (keyPresent_insert_raw_self self product tn cs self1 hins)⟩
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hkeep1, fun hr => absurd hr (by simp)⟩

/-- **`_insert_writes` keeps every present class, and installs its product when its table is
non-empty.** -/
theorem insertWrites_present (self : PWM) (product : MTP) (writes : WriteMap)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert_writes self product writes
      = Result.ok (r, self')) :
    (∀ p : MTP, KeyPresent self p → KeyPresent self' p) ∧
    (r = core.result.Result.Ok () → writes.entries ≠ [] → KeyPresent self' product) := by
  unfold automata.product_writes_map.ProductWritesMap._insert_writes at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [bmapIter_eq] at hit
  have his : it = (⟨writes.entries⟩ : BMapIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact insertWritesLoop_present product writes.entries.length writes.entries le_rfl self r self' h

/-! ## §4 `merge`

`merge self other` iterates `other` and calls `_insert_writes self product writes` per binding, so
§3 gives both halves: `self`'s classes survive, and every binding of `other` whose table is
non-empty is installed. -/

/-- **`merge_loop` keeps `self`'s classes and installs the non-empty tables it walks over.** -/
theorem mergeLoop_present :
    ∀ (n : Nat) (es : List (MTP × WriteMap)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.merge_loop (⟨es⟩ : ProdIter) self
            = Result.ok (r, self') →
        (∀ p : MTP, KeyPresent self p → KeyPresent self' p) ∧
        (r = core.result.Result.Ok () →
          ∀ (k : MTP) (w : WriteMap), (k, w) ∈ es → w.entries ≠ [] → KeyPresent self' k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_nil,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun p hp => hp, fun _ k w hmem => absurd hmem (List.not_mem_nil)⟩
    | cons x xs =>
      obtain ⟨k, w⟩ := x
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hkeep1 := (insertWrites_present self k w r1 self1 hins).1
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        obtain ⟨hkeep2, hinst2⟩ := ih xs.length hlen' xs le_rfl self1 r self' h
        refine ⟨fun p hp => hkeep2 p (hkeep1 p hp), fun hr k' w' hmem hne => ?_⟩
        rcases List.mem_cons.mp hmem with heq | hrest
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hkeep2 k' ((insertWrites_present self k' w' (core.result.Result.Ok ()) self1
            hins).2 rfl hne)
        · exact hinst2 hr k' w' hrest hne
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hkeep1, fun hr => absurd hr (by simp)⟩

/-- **`merge` keeps `self`'s classes and answers `other`'s non-empty ones.** -/
theorem keyPresent_merge (self other : PWM) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.merge self other = Result.ok (r, self')) :
    (∀ p : MTP, KeyPresent self p → KeyPresent self' p) ∧
    (r = core.result.Result.Ok () →
      ∀ p : MTP, KeyPresentNE other.prod_to_state_map.prod_to_state_map.entries p →
        KeyPresent self' p) := by
  unfold automata.product_writes_map.ProductWritesMap.merge at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [AutomataBuilder.WhitelistContentSpecs.productWritesMap_iter_eq] at hit
  have his : it = (⟨other.prod_to_state_map.prod_to_state_map.entries⟩ : ProdIter) :=
    (Result.ok_injective hit).symm
  rw [his] at h
  obtain ⟨hkeep, hinst⟩ :=
    mergeLoop_present other.prod_to_state_map.prod_to_state_map.entries.length
      other.prod_to_state_map.prod_to_state_map.entries le_rfl self r self' h
  refine ⟨hkeep, fun hr p hp => ?_⟩
  obtain ⟨k, w, hmem, hcls, hne⟩ := hp
  obtain ⟨k', w', hmem', hcls'⟩ := hinst hr k w hmem hne
  exact ⟨k', w', hmem', mpBEq_trans hcls hcls'⟩

/-! ## §5 Stage 1's products are keys of the builder's own map

`compile_tapes_loop0` walks `self.prod_to_state_map`'s bindings and pushes a *clone* of each
binding's key; `clone` is the identity (`MTProductOrdSpecs.product_clone_id`), so the vector it
builds holds keys of the map.  That is exactly `KeyPresentOn` of the map's binding list. -/

/-- **`compile_tapes_loop0`'s vector is made of the bindings' keys.** -/
theorem compileTapesLoop0_keys :
    ∀ (n : Nat) (es : List (MTP × WriteMap)), es.length ≤ n →
      ∀ (acc acc' : alloc.vec.Vec MTP),
        automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop0 (⟨es⟩ : ProdIter) acc
            = Result.ok acc' →
        ∀ p : MTP, p ∈ acc'.val → p ∈ acc.val ∨ ∃ w : WriteMap, (p, w) ∈ es := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen acc acc' h
    cases es with
    | nil =>
      rw [automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop0.eq_1,
        prodNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq] at h
      subst h
      exact fun p hp => Or.inl hp
    | cons x xs =>
      obtain ⟨k, w⟩ := x
      rw [automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop0.eq_1,
        prodNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨mtp, hclone, h⟩ := bind_eq_ok h
      rw [AutomataBuilder.MTProductOrdSpecs.product_clone_id] at hclone
      have hmtp : mtp = k := (Result.ok_injective hclone).symm
      rw [hmtp] at h
      obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
      have hval : acc1.val = acc.val ++ [k] :=
        AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hind := ih xs.length hlen' xs le_rfl acc1 acc' h
      intro p hp
      rcases hind p hp with hleft | hright
      · rcases List.mem_append.mp (hval ▸ hleft) with h1 | h1
        · exact Or.inl h1
        · rw [List.mem_singleton] at h1
          exact Or.inr ⟨w, by rw [h1]; exact List.mem_cons_self⟩
      · exact Or.inr ⟨hright.choose, List.mem_cons_of_mem _ hright.choose_spec⟩

/-- **Every product `compile_tapes_loop0` collects is `KeyPresent` in the map it walks.** -/
theorem keyPresent_of_compileTapesLoop0 (self : PWM) (acc acc' : alloc.vec.Vec MTP)
    (h : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop0
      (⟨self.prod_to_state_map.prod_to_state_map.entries⟩ : ProdIter) acc = Result.ok acc') :
    ∀ p : MTP, p ∈ acc'.val → p ∈ acc.val ∨ KeyPresent self p := by
  intro p hp
  rcases compileTapesLoop0_keys _ self.prod_to_state_map.prod_to_state_map.entries le_rfl
      acc acc' h p hp with hleft | ⟨w, hmem⟩
  · exact Or.inl hleft
  · exact Or.inr (keyPresent_of_mem hmem (mpBEq_self p))

/-! ## §6 The residue for the map the two merges build

`compile_tapes` merges the builder's own map with the extension pass's, then merges *that* with
`build_product_same_writes_map`'s.  Both merges keep `self`'s classes, so stage 1's products
(`L0`, §5) stay answerable, and the first merge installs the extension map's non-empty tables, so
session 102's `KeyPresent epw'` products do too. -/

/-- **`StoredWritesCovered` for the merged map.**  The trie side is session 102's invariant over the
extension map; the container half is §4 plus `L0`'s keys (§5); the value half stays the caller's
per-product fact (the analysis' semantic statement). -/
theorem storedWritesCovered_of_merges
    (pre : Trie) (self epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (L0 : List MTP)
    (hcont : ∀ mp : MTP, StoredIn pre mp → mp ∈ L0 ∨ KeyPresent epw mp)
    (hL0 : ∀ p : MTP, p ∈ L0 → KeyPresent self p)
    (hNE : ∀ p : MTP, KeyPresent epw p →
      KeyPresentNE epw.prod_to_state_map.prod_to_state_map.entries p)
    (h1 : automata.product_writes_map.ProductWritesMap.merge self epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (huniq : UniqBEq mpBEq pwm2.prod_to_state_map.prod_to_state_map.entries)
    (hval : ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre pwm2 pw := by
  have hm1 := keyPresent_merge self epw (core.result.Result.Ok ()) pwm1 h1
  have hm2 := keyPresent_merge pwm1 val3 (core.result.Result.Ok ()) pwm2 h2
  refine AutomataBuilder.InsertExtendedProductsWritesSpecs.storedWritesCovered_of_keyPresent
    pre pwm2 pw L0 ?_ huniq ?_ hval
  · intro mp hmp
    rcases hcont mp hmp with hmem | hkp
    · exact Or.inl hmem
    · exact Or.inr (hm2.1 mp (hm1.2 rfl mp (hNE mp hkp)))
  · intro p hp
    have hkp : KeyPresent pwm2 p := hm2.1 p (hm1.1 p (hL0 p hp))
    obtain ⟨w, hget⟩ := get_eq_some_of_keyPresent pwm2 p huniq hkp
    exact ⟨w, hget, hval p hkp w hget⟩

/-- **The same, with `L0`'s side discharged from the code**: the caller supplies the loop that
collects `L0` out of `self.prod_to_state_map`, and §5 turns it into `KeyPresent`. -/
theorem storedWritesCovered_of_merges_of_loop0
    (pre : Trie) (self epw val3 pwm1 pwm2 : PWM) (pw : WriteMap)
    (acc L0 : alloc.vec.Vec MTP)
    (hacc : acc.val = [])
    (hloop : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop0
      (⟨self.prod_to_state_map.prod_to_state_map.entries⟩ : ProdIter) acc = Result.ok L0)
    (hcont : ∀ mp : MTP, StoredIn pre mp → mp ∈ L0.val ∨ KeyPresent epw mp)
    (hNE : ∀ p : MTP, KeyPresent epw p →
      KeyPresentNE epw.prod_to_state_map.prod_to_state_map.entries p)
    (h1 : automata.product_writes_map.ProductWritesMap.merge self epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (huniq : UniqBEq mpBEq pwm2.prod_to_state_map.prod_to_state_map.entries)
    (hval : ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    StoredWritesCovered pre pwm2 pw := by
  refine storedWritesCovered_of_merges pre self epw val3 pwm1 pwm2 pw L0.val hcont ?_ hNE
    h1 h2 huniq hval
  intro p hp
  rcases keyPresent_of_compileTapesLoop0 self acc L0 hloop p hp with hleft | hright
  · rw [hacc] at hleft
    exact absurd hleft (List.not_mem_nil)
  · exact hright

end

end AutomataBuilder.ProductWritesMergeSpecs
