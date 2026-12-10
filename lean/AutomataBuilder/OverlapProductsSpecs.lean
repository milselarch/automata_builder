/-
The prefix of `build_overlaps_fsm` (handover item 1 of session 38), i.e. the first residue of
`OverlapKeyAssemblySpecs`:

```
let prod_to_state_map ← ProductWritesMap::to_unfrozen self.prod_to_state_map   -- IndexMap clone
let k    ← ProductWritesMap::products prod_to_state_map                       -- Keys iterator
let m    ← Iterator::map k (|p| p.clone())                                    -- identity closure
let rels ← Iterator::collect::<BTreeSet<_>> m                                 -- insert loop
let «to» ← self.initial_overlaps.clone()
let initial ← TapeOverlapsFSMState::create «to» rels prod_to_state_map
```

The result (§4): `OverlapKeyAssemblySpecs.RelevantCovers initial self.prod_to_state_map` — every
product the write map stores is one of the initial state's `relevant_input_products`.

§5 closes the other half of session 37's item 1: `ProductWritesMap::get` scans for the first key its
`Equivalent` comparison accepts, which at the product type is `mpBEq` (coarser than `=` — it ignores
`_optimized`/`_debug_info`), so a binding `(p, pw)` determines the lookup given two `indexmap`
invariants: `KeyUnique` (no two bindings hold `mpBEq`-equal keys) **and** `BindingsUnique` (the map is
functional in its key — session 37's plan named only the first; it makes the *key* come out right,
the second is what makes the *value* come out right).  §6 then feeds that into
`OverlapKeyAssemblySpecs.statesClosed_of_residues`, which no longer needs the caller's `get`.

| item | content |
|---|---|
| `indexMap_cloneEntries_id` / `hashMap_cloneEntries_id` | the `IndexMap`/`HashMap` `_cloneEntries` helpers are the identity for identity element clones (`CloneSpecs` covers the `BTree*` ones) |
| `productToStateMap_clone_id` / `to_unfrozen_eq` / `to_unfrozen_spec` | **`ProductWritesMap::to_unfrozen` preserves the bindings** (and clears `frozen`) |
| `products_spec` | `ProductWritesMap::products`'s key list is the binding list's first projections |
| `closure_call_mut` | `build_overlaps_fsm`'s map closure is `MultiTapeProduct::clone`, i.e. the identity (`MTProductOrdSpecs.product_clone_id`) |
| `mem_setInsertBy_of_mem` / `_cases` / `setInsertBy_has` | the set insert keeps what it had, adds nothing but the inserted element, and keeps an `eq`-representative |
| `from_iter_map_products` | the `keys → map → collect` chain: keeps what it had, holds only keys, represents every key (up to `mpBEq`) |
| `map_default_eq` / `collect_map_eq` | the `Iterator::map` / `Iterator::collect.default` instances are the `Map` adapter resp. the `from_iter` insert loop |
| `build_overlaps_fsm_prefix` | the prefix's values, peeled out of `build_overlaps_fsm` |
| `relevantCovers_of_prefix` | **`RelevantCovers`**, given the map's key uniqueness (`KeyUnique`) |
| `relevantCovers_of_unfrozen` | the same statement transferred across `to_unfrozen` |
| `termPartialEq_eq` / `mtp_eq_eq` / `prodEquiv_eq` | **the `indexmap` equivalence at the product type is `mpBEq`** (`MultiTapeProduct`'s `PartialEq`, through `PartialEqVec` and `eqList termBEq`) |
| `getGo_mem_some` | the first `mpBEq`-matching binding's value is the scan's answer |
| `BindingsUnique` | "the map is functional in its key", named |
| `get_of_bindings` | **a binding determines `ProductWritesMap::get`**, given `KeyUnique` + `BindingsUnique` |
| `get_congr` | `get` only sees the binding list |
| `statesClosed_of_binding` | **`StatesClosed`** with the caller's `get` derived instead of assumed |

Why `KeyUnique` in §4: `Iterator::collect` into a `BTreeSet` deduplicates through the *ord*
instance, whose `CmpEq` is `mpBEq` — so a stored key can be replaced by an earlier `mpBEq`-equal
one, and the *literal* membership `RelevantCovers` asks for follows only if no two of the map's keys
are `mpBEq`-equal.  That is `KeyUnique` (`OverlapKeyAssemblySpecs` §4), an invariant of
`IndexMap::insert`, not of the collect.
-/
import AutomataBuilder.OverlapKeyAssemblySpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.MTProductOrdSpecs
import AutomataBuilder.ComboStepTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)

namespace AutomataBuilder.OverlapProductsSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PTSM := automata.product_writes_map.ProductToStateMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev KeysT := indexmap.map.iter.Keys MTP WriteMap
abbrev ProdOrd := automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpOrd

/- Instances, as *terms* (an `abbrev` cannot be dotted, so these are only ever applied). -/
abbrev MTPClone : core.clone.Clone MTP :=
  automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone
abbrev WriteMapClone : core.clone.Clone WriteMap :=
  alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone core.clone.CloneU16
    core.clone.CloneU32 alloc.alloc.Global.Insts.CoreAllocAllocatorClone


/-! ## §1 The `IndexMap` / `HashMap` clone helpers are the identity -/

/-- `IndexMap::_cloneEntries` is the identity for identity clones. -/
theorem indexMap_cloneEntries_id {K : Type _} {V : Type _} (ck : core.clone.Clone K)
    (cv : core.clone.Clone V) (hk : ∀ x, ck.clone x = Result.ok x)
    (hv : ∀ x, cv.clone x = Result.ok x) :
    ∀ l : List (K × V), indexmap.map.IndexMap._cloneEntries ck cv l = Result.ok l
  | [] => by simp [indexmap.map.IndexMap._cloneEntries]
  | (k, v) :: rest => by
    simp only [indexmap.map.IndexMap._cloneEntries, hk k, hv v,
      indexMap_cloneEntries_id ck cv hk hv rest]
    simp

/-- `HashMap::_cloneEntries` is the identity for identity clones. -/
theorem hashMap_cloneEntries_id {K : Type _} {V : Type _} (ck : core.clone.Clone K)
    (cv : core.clone.Clone V) (hk : ∀ x, ck.clone x = Result.ok x)
    (hv : ∀ x, cv.clone x = Result.ok x) :
    ∀ l : List (K × V), std.collections.hash.map.HashMap._cloneEntries ck cv l = Result.ok l
  | [] => by simp [std.collections.hash.map.HashMap._cloneEntries]
  | (k, v) :: rest => by
    simp only [std.collections.hash.map.HashMap._cloneEntries, hk k, hv v,
      hashMap_cloneEntries_id ck cv hk hv rest]
    simp

/-- `ProductToStateMap::clone` is the identity. -/
theorem productToStateMap_clone_id (self : PTSM) :
    automata.product_writes_map.ProductToStateMap.Insts.CoreCloneClone.clone self
      = Result.ok self := by
  have him : indexmap.map.IndexMap.Insts.CoreCloneClone.clone MTPClone WriteMapClone
      std.hash.random.RandomState.Insts.CoreCloneClone self.prod_to_state_map
      = Result.ok self.prod_to_state_map := by
    simp only [indexmap.map.IndexMap.Insts.CoreCloneClone.clone,
      indexMap_cloneEntries_id MTPClone WriteMapClone
        AutomataBuilder.MTProductOrdSpecs.product_clone_id
        (AutomataBuilder.CloneSpecs.btreeMap_clone_id core.clone.CloneU16 core.clone.CloneU32
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          AutomataBuilder.ComboStepTotalSpecs.u16_clone_id
          AutomataBuilder.ComboStepTotalSpecs.u32_clone_id)]
    simp
  have hm : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone MTPClone MTPClone
      std.hash.random.RandomState.Insts.CoreCloneClone core.clone.CloneGlobal self.products
      = Result.ok self.products := by
    simp only [std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone,
      hashMap_cloneEntries_id MTPClone MTPClone
        AutomataBuilder.MTProductOrdSpecs.product_clone_id
        AutomataBuilder.MTProductOrdSpecs.product_clone_id]
    simp
  simp only [automata.product_writes_map.ProductToStateMap.Insts.CoreCloneClone.clone,
    him, hm, Aeneas.Std.bind_ok]

/-- **`ProductWritesMap::to_unfrozen`'s value**: the same bindings, `frozen` cleared. -/
theorem to_unfrozen_eq (self : PWM) :
    automata.product_writes_map.ProductWritesMap.to_unfrozen self
      = Result.ok { prod_to_state_map := self.prod_to_state_map, frozen := false } := by
  simp only [automata.product_writes_map.ProductWritesMap.to_unfrozen,
    productToStateMap_clone_id, Aeneas.Std.bind_ok]

/-- **`ProductWritesMap::to_unfrozen` preserves the bindings** and clears `frozen`. -/
theorem to_unfrozen_spec (self : PWM) :
    ∃ pwm' : PWM, automata.product_writes_map.ProductWritesMap.to_unfrozen self
        = Result.ok pwm' ∧ pwm'.frozen = false ∧
      pwm'.prod_to_state_map.prod_to_state_map.entries
        = self.prod_to_state_map.prod_to_state_map.entries := by
  refine ⟨{ prod_to_state_map := self.prod_to_state_map, frozen := false }, to_unfrozen_eq self,
    rfl, rfl⟩

/-! ## §2 `products` -/

/-- `ProductWritesMap::products`'s key iterator holds exactly the binding list's keys. -/
theorem products_spec (self : PWM) :
    ∃ k : KeysT, automata.product_writes_map.ProductWritesMap.products self
        = Result.ok k ∧
      k.keys = self.prod_to_state_map.prod_to_state_map.entries.map Prod.fst :=
  ⟨_, rfl, rfl⟩

/-! ## §3 The composed `keys → map → collect` iterator -/

abbrev KeysInst := indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK
  MTP WriteMap
abbrev Closure := automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm.closure
abbrev MapperInst : core.ops.function.FnMut
    automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm.closure MTP MTP :=
  automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct
abbrev MapT := core.iter.adapters.map.Map KeysT Closure
noncomputable abbrev MapInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (I := KeysT) (F := Closure) (B := MTP) (Clause0_Item := MTP) KeysInst MapperInst
noncomputable abbrev FromIterInst :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
    (T := MTP) ProdOrd

/-- `build_overlaps_fsm`'s map closure does nothing (`MultiTapeProduct::clone` is the identity). -/
theorem closure_call_mut (c : Closure) (p : MTP) :
    automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct.call_mut
        c p = Result.ok (p, ()) := by
  simp only [automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct.call_mut,
    AutomataBuilder.MTProductOrdSpecs.product_clone_id, Aeneas.Std.bind_ok]

/-- The `map` step over the `keys` iterator. -/
theorem Map_next_cons (x : MTP) (rest : List MTP) :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next KeysInst MapperInst
        ({ iter := { keys := x :: rest }, f := () } : MapT) =
      Result.ok (some x, { iter := { keys := rest }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    closure_call_mut, Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem Map_next_nil :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next KeysInst MapperInst
        ({ iter := { keys := [] }, f := () } : MapT) =
      Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- The set insert keeps every element. -/
theorem mem_setInsertBy_of_mem {T : Type _} (eq : T → T → Bool) (t : T) :
    ∀ {l : List T} {x : T}, x ∈ l → x ∈ (setInsertBy eq t l).2 := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx (List.not_mem_nil)
  | cons t' rest ih =>
    intro x hx
    rw [setInsertBy]
    split
    · exact hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)

/-- The set insert adds nothing but the inserted element. -/
theorem mem_setInsertBy_cases {T : Type _} (eq : T → T → Bool) (t : T) :
    ∀ {l : List T} {x : T}, x ∈ (setInsertBy eq t l).2 → x ∈ l ∨ x = t := by
  intro l
  induction l with
  | nil => intro x hx; exact Or.inr (by simpa [setInsertBy] using hx)
  | cons t' rest ih =>
    intro x hx
    rw [setInsertBy] at hx
    split at hx
    · exact Or.inl hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (List.mem_cons_self)
      · rcases ih hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- **The inserted element is `eq`-represented in the result** (or the list already held one). -/
theorem setInsertBy_has {T : Type _} (eq : T → T → Bool) (t : T) (l : List T) :
    ∃ y, y ∈ (setInsertBy eq t l).2 ∧ (y = t ∨ eq t y = true) := by
  induction l with
  | nil => exact ⟨t, by simp [setInsertBy], Or.inl rfl⟩
  | cons t' rest ih =>
    rw [setInsertBy]
    by_cases hq : eq t t' = true
    · refine ⟨t', ?_, Or.inr hq⟩
      rw [if_pos hq]
      exact List.mem_cons_self
    · rw [if_neg hq]
      obtain ⟨y, hy, hcase⟩ := ih
      exact ⟨y, List.mem_cons_of_mem _ hy, hcase⟩

/-- **The `keys → map → collect` chain**: the collected set holds only keys (`hsub`), keeps what it
started with (`hmono`), and represents every key (`hrep`). -/
theorem from_iter_map_products (l : List MTP) :
    ∀ s : BSSet, ∃ s' : BSSet,
      alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
          ({ iter := { keys := l }, f := () } : MapT) s = Result.ok s' ∧
      (∀ z, z ∈ s.elems → z ∈ s'.elems) ∧
      (∀ x, x ∈ l → ∃ y, y ∈ s'.elems ∧ (y = x ∨ AutomataBuilder.MTProductOrdSpecs.mpBEq x y = true)) ∧
      (∀ y, y ∈ s'.elems → y ∈ s.elems ∨ y ∈ l) := by
  induction l with
  | nil =>
    intro s
    refine ⟨s, ?_, by simp, by simp, by simp⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
    rw [show MapInst.next ({ iter := { keys := [] }, f := () } : MapT)
      = Result.ok (none, { iter := { keys := [] }, f := () }) from Map_next_nil]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x rest ih =>
    intro s
    obtain ⟨s', hs', hmono, hrep, hsub⟩ :=
      ih { elems := (setInsertBy AutomataBuilder.MTProductOrdSpecs.mpBEq x s.elems).2 }
    have hstep : alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
        ({ iter := { keys := x :: rest }, f := () } : MapT) s = Result.ok s' := by
      rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
      rw [show MapInst.next ({ iter := { keys := x :: rest }, f := () } : MapT)
        = Result.ok (some x, { iter := { keys := rest }, f := () }) from Map_next_cons x rest]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq ProdOrd AutomataBuilder.MTProductOrdSpecs.mtProduct_cmp_total
        AutomataBuilder.MTProductOrdSpecs.mpBEq AutomataBuilder.MTProductOrdSpecs.mtProduct_cmpEq]
      cases hins : setInsertBy AutomataBuilder.MTProductOrdSpecs.mpBEq x s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    refine ⟨s', hstep, ?_, ?_, ?_⟩
    · intro z hz
      exact hmono z (mem_setInsertBy_of_mem AutomataBuilder.MTProductOrdSpecs.mpBEq x hz)
    · intro x' hx'
      rcases List.mem_cons.mp hx' with heq | hx'
      · obtain ⟨y, hy, hcase⟩ :=
          setInsertBy_has AutomataBuilder.MTProductOrdSpecs.mpBEq x s.elems
        rw [← heq] at hcase
        exact ⟨y, hmono y hy, hcase⟩
      · obtain ⟨y, hy, hrepr⟩ := hrep x' hx'
        exact ⟨y, hy, hrepr⟩
    · intro y hy
      rcases hsub y hy with hy1 | hyrest
      · rcases mem_setInsertBy_cases AutomataBuilder.MTProductOrdSpecs.mpBEq x hy1 with h | heq
        · exact Or.inl h
        · subst heq
          exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hyrest)

/-! ## §4 The prefix of `build_overlaps_fsm` -/

/-- `Iterator::map` with the identity closure builds the `Map` adapter. -/
theorem map_default_eq (k : KeysT) :
    core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k ()
      = Result.ok ({ iter := k, f := () } : MapT) := rfl

/-- `Iterator::collect` into a `BTreeSet` is the `from_iter` insert loop. -/
theorem collect_map_eq (m : MapT) :
    core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst m
      = alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst m
          { elems := [] } := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    FromIterInst,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok]

/-- **The prefix's values**, peeled out of `build_overlaps_fsm`. -/
theorem build_overlaps_fsm_prefix (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm)) :
    ∃ (pwm0 : PWM) (k : KeysT) (m : MapT) (rels : BSSet) (to_ : TO) (initial : TOFSMState),
      automata.product_writes_map.ProductWritesMap.to_unfrozen self.prod_to_state_map
        = Result.ok pwm0 ∧
      automata.product_writes_map.ProductWritesMap.products pwm0 = Result.ok k ∧
      core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k () = Result.ok m ∧
      core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst m = Result.ok rels ∧
      automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone self.initial_overlaps
        = Result.ok to_ ∧
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm at h
  obtain ⟨pwm0, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨k, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨rels, h4, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨to_, h5, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨initial, h6, -⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact ⟨pwm0, k, m, rels, to_, initial, h1, h2, h3, h4, h5, h6⟩

/-- **`RelevantCovers` for the state `build_overlaps_fsm` starts from.**

`KeyUnique` is what turns the collected set's `mpBEq`-membership into the literal one that
`Acc`/`RelevantCovers` ask for: the `BTreeSet` keeps the first key of each `mpBEq` class. -/
theorem relevantCovers_of_prefix (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (huniq : AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique self.prod_to_state_map) :
    ∃ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.product_writes_map.ProductWritesMap.to_unfrozen self.prod_to_state_map
        = Result.ok pwm0 ∧
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial ∧
      AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers initial self.prod_to_state_map := by
  obtain ⟨pwm0, k, m, rels, to_, initial, huf, hprod, hmap, hcoll, -, hcreate⟩ :=
    build_overlaps_fsm_prefix self verbose fsm h
  obtain ⟨pwm0', huf', hfrozen, hentries⟩ := to_unfrozen_spec self.prod_to_state_map
  have hpwm0 : pwm0
      = { prod_to_state_map := self.prod_to_state_map.prod_to_state_map, frozen := false } := by
    rw [to_unfrozen_eq self.prod_to_state_map] at huf
    exact (Result.ok_injective huf).symm
  obtain ⟨s', hs', -, hrep, hsub⟩ := from_iter_map_products k.keys { elems := [] }
  have hk : k.keys = pwm0.prod_to_state_map.prod_to_state_map.entries.map Prod.fst := by
    obtain ⟨k', hprod', hkeys⟩ := products_spec pwm0
    have : k = k' := Result.ok_injective (hprod.symm.trans hprod')
    rw [this]
    exact hkeys
  have hm : m = ({ iter := k, f := () } : MapT) :=
    (Result.ok_injective hmap).symm
  have hrels : alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
      ({ iter := { keys := k.keys }, f := () } : MapT) { elems := [] } = Result.ok rels := by
    rw [collect_map_eq m] at hcoll
    rw [hm] at hcoll
    exact hcoll
  have hs'rels : s' = rels := Result.ok_injective (hs'.symm.trans hrels)
  refine ⟨to_, rels, pwm0, initial, huf, hcreate, ?_⟩
  intro p pw hb
  have hb0 : (p, pw) ∈ pwm0.prod_to_state_map.prod_to_state_map.entries := by
    rw [hpwm0]
    exact hb
  have hpk : p ∈ k.keys := by
    rw [hk]
    exact List.mem_map.mpr ⟨(p, pw), hb0, rfl⟩
  obtain ⟨y, hy, hcase⟩ := hrep p hpk
  have hyrel : y ∈ rels.elems := by rw [← hs'rels]; exact hy
  have hykeys : y ∈ k.keys := by
    rcases hsub y hy with h | h
    · exact absurd h (by simp)
    · exact h
  rw [hk] at hykeys
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hykeys
  have hyent : (y, q.2) ∈ pwm0.prod_to_state_map.prod_to_state_map.entries := by
    rw [← hqy]; exact hq
  have hyent' : (y, q.2) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries := by
    rw [hpwm0] at hyent; exact hyent
  have hpy : p = y := by
    rcases hcase with h | hbeq
    · exact h.symm
    · exact huniq p y pw q.2 hb hyent' hbeq
  have hrelseq : initial.relevant_input_products = rels :=
    (AutomataBuilder.OverlapKeyAssemblySpecs.create_fields to_ rels pwm0 initial hcreate).2.1
  rw [hrelseq, hpy]
  exact hyrel

/-! ## §5 The binding → `get` direction

`ProductWritesMap::get` scans the `indexmap` for the first key whose `Equivalent` comparison answers
`true`.  At the product type that comparison is `mpBEq` (`prodEquiv_eq`), which is *coarser* than
`=`: it ignores `_optimized` and `_debug_info`.  So a binding `(p, pw)` determines the lookup only
given two `indexmap` invariants:

* `KeyUnique` (session 37): no two bindings hold `mpBEq`-equal keys — so the first `mpBEq`-equal key
  the scan meets *is* `p`;
* `BindingsUnique` (new here): the map is functional in its key — `insert` replaces the value at an
  existing key, so the binding the scan stops at is `(p, pw)` itself and not another `p`-binding.

Session 37's plan named only the first; the second is what makes the *value* come out right.
-/

abbrev ProdEqInst : equivalent.Equivalent MTP MTP :=
  equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (core.borrow.Borrow.Blanket MTP)

/-- `MultiTapeTerm`'s `PartialEq` is `termBEq`. -/
theorem termPartialEq_eq (a b : automata.terms_multitape.MultiTapeTerm) :
    (automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm).eq a b
      = Result.ok (AutomataBuilder.MTProductOrdSpecs.termBEq a b) := by
  obtain ⟨p1, s1, o1, d1⟩ := a
  obtain ⟨p2, s2, o2, d2⟩ := b
  simp only [automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq,
    Pair.Insts.CoreCmpPartialEqPair.eq, AutomataBuilder.MTProductOrdSpecs.termBEq]
  by_cases h1 : p1 = p2 <;> by_cases h2 : s1.1 = s2.1 <;> by_cases h3 : s1.2 = s2.2 <;>
    simp_all [Prod.ext_iff]

/-- `MultiTapeProduct`'s `PartialEq` is `mpBEq`. -/
theorem mtp_eq_eq (a b : MTP) :
    (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq a b
      = Result.ok (AutomataBuilder.MTProductOrdSpecs.mpBEq a b) := by
  rw [show (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq a b
      = alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms from rfl]
  rw [show alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms
      = (if a._terms.length = b._terms.length then
          List.allM (fun (p : automata.terms_multitape.MultiTapeTerm
            × automata.terms_multitape.MultiTapeTerm) =>
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq p.1 p.2)
            (List.zip a._terms.val b._terms.val)
        else Result.ok false) from rfl]
  by_cases hl : a._terms.length = b._terms.length
  · rw [if_pos hl]
    rw [AutomataBuilder.KeyEqSpecs.allM_congr (fun p : automata.terms_multitape.MultiTapeTerm
          × automata.terms_multitape.MultiTapeTerm =>
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq p.1 p.2)
      (fun p : automata.terms_multitape.MultiTapeTerm
          × automata.terms_multitape.MultiTapeTerm =>
        Result.ok (AutomataBuilder.MTProductOrdSpecs.termBEq p.1 p.2))
      (fun p => termPartialEq_eq p.1 p.2)]
    rw [AutomataBuilder.KeyEqSpecs.allM_ok_all,
      AutomataBuilder.KeyEqSpecs.all_zip_eqList AutomataBuilder.MTProductOrdSpecs.termBEq
        a._terms.val b._terms.val hl]
    rfl
  · rw [if_neg hl]
    have hne : a._terms.val.length ≠ b._terms.val.length := by
      rw [alloc.vec.Vec.length] at hl
      simpa using hl
    simp only [AutomataBuilder.MTProductOrdSpecs.mpBEq]
    rw [AutomataBuilder.MTProductOrdSpecs.eqList_eq_false_of_length_ne
      AutomataBuilder.MTProductOrdSpecs.termBEq _ _ hne]

/-- **The `indexmap` equivalence at the product type is `mpBEq`.** -/
theorem prodEquiv_eq (q k : MTP) :
    ProdEqInst.equivalent q k = Result.ok (AutomataBuilder.MTProductOrdSpecs.mpBEq q k) := by
  simp only [ProdEqInst, equivalent.Equivalent.Blanket.equivalent,
    core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok]
  exact mtp_eq_eq q k

/-- **The first `mpBEq`-matching binding determines the scan's answer.** -/
theorem getGo_mem_some (inst : equivalent.Equivalent MTP MTP) (eq : MTP → MTP → Bool)
    (hf : ∀ a b, inst.equivalent a b = Result.ok (eq a b)) (q : MTP) :
    ∀ (L : List (MTP × WriteMap)) (v : WriteMap),
      (∃ k, (k, v) ∈ L ∧ eq q k = true) →
      (∀ (k' : MTP) (v' : WriteMap), (k', v') ∈ L → eq q k' = true → v' = v) →
      indexmap.map.IndexMap._getGo inst q L = Result.ok (some v) := by
  intro L
  induction L with
  | nil =>
    rintro v ⟨k, hk, -⟩
    exact absurd hk (List.not_mem_nil)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    rintro v ⟨k, hk, hbeq⟩ hall
    rw [show indexmap.map.IndexMap._getGo inst q ((k', v') :: rest)
        = Aeneas.Std.bind (inst.equivalent q k') (fun b =>
            if b then Result.ok (some v')
            else indexmap.map.IndexMap._getGo inst q rest) from rfl, hf q k',
      Aeneas.Std.bind_ok]
    by_cases hb : eq q k' = true
    · have hv' : v' = v := hall k' v' List.mem_cons_self hb
      subst hv'
      rw [hb]
      simp
    · have hb' : eq q k' = false := by
        cases h : eq q k' with
        | false => rfl
        | true => exact absurd h hb
      rw [hb']
      simp only [Bool.false_eq_true, if_false]
      refine ih v ⟨k, ?_, hbeq⟩ ?_
      · rcases List.mem_cons.mp hk with hcase | hk
        · obtain ⟨rfl, rfl⟩ := hcase
          exact absurd hbeq hb
        · exact hk
      · intro k'' v'' hmem hq
        exact hall k'' v'' (List.mem_cons_of_mem _ hmem) hq

/-- **The map's bindings are functional in the key**: `insert` replaces the value at an existing
key, so a key occurs at most once.  This is the second invariant `get_of_bindings` needs. -/
def BindingsUnique (pwm : PWM) : Prop :=
  ∀ (k : MTP) (v v' : WriteMap),
    (k, v) ∈ pwm.prod_to_state_map.prod_to_state_map.entries →
      (k, v') ∈ pwm.prod_to_state_map.prod_to_state_map.entries → v = v'

/-- **A binding determines the lookup**, given the map's two key invariants. -/
theorem get_of_bindings (pwm : PWM)
    (hku : AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique pwm) (hbu : BindingsUnique pwm)
    (p : MTP) (pw : WriteMap)
    (hb : (p, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries) :
    automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw) := by
  refine getGo_mem_some ProdEqInst AutomataBuilder.MTProductOrdSpecs.mpBEq prodEquiv_eq p
    pwm.prod_to_state_map.prod_to_state_map.entries pw ⟨p, hb,
      AutomataBuilder.MTProductOrdSpecs.mpBEq_self p⟩ ?_
  intro k' v' hmem hbeq
  obtain rfl := hku p k' pw v' hb hmem hbeq
  exact hbu p v' pw hmem hb

/-- `get` only sees the binding list. -/
theorem get_congr {pwm pwm' : PWM}
    (h : pwm.prod_to_state_map.prod_to_state_map.entries
      = pwm'.prod_to_state_map.prod_to_state_map.entries) (p : MTP) :
    automata.product_writes_map.ProductWritesMap.get pwm p
      = automata.product_writes_map.ProductWritesMap.get pwm' p := by
  simp only [automata.product_writes_map.ProductWritesMap.get,
    automata.product_writes_map.ProductToStateMap.get,
    indexmap.map.IndexMap.get, h]

/-- `to_unfrozen` preserves `RelevantCovers` (its binding list is the same). -/
theorem relevantCovers_of_unfrozen {pwm pwm0 : PWM} {tof0 : TOFSMState}
    (huf : automata.product_writes_map.ProductWritesMap.to_unfrozen pwm = Result.ok pwm0)
    (h : AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers tof0 pwm0) :
    AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers tof0 pwm := by
  have hpwm0 : pwm0
      = { prod_to_state_map := pwm.prod_to_state_map, frozen := false } := by
    rw [to_unfrozen_eq pwm] at huf
    exact (Result.ok_injective huf).symm
  unfold AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers at h ⊢
  intro p pw hb
  exact h p pw (by rw [hpwm0]; exact hb)

/-! ## §6 `StatesClosed` with the write-map hypotheses discharged

`OverlapKeyAssemblySpecs.statesClosed_of_residues` takes both the *binding* `hb` and the caller's
`get`.  §5 derives the `get` from the binding, so the assumption list shrinks to the two `indexmap`
invariants. -/

/-- **`StatesClosed` from a binding and the map's two key invariants.** -/
theorem statesClosed_of_binding {w : TO} {ast : MTSSet} {pw : WriteMap} {tn : Std.U16}
    (fsm : TOFSM) (r : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val)
    (hcov : AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers tof0 pwm)
    (hku : AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique pwm)
    (hbu : BindingsUnique pwm)
    (hsat : AutomataBuilder.OverlapKeyAssemblySpecs.InitProductsSatisfiable tof0)
    (p : MTP)
    (hb : (p, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries)
    (hast : ∀ x : MTState, x ∈ ast.elems ↔
      (x.tape_no = tn ∧ ∃ v, (x, v) ∈ w.overlaps.entries)) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw :=
  AutomataBuilder.OverlapKeyAssemblySpecs.statesClosed_of_residues fsm r wmap tof0 rels pwm
    hcreate hmerge hwl hacc hcov hsat p hb (get_of_bindings pwm hku hbu p pw hb) hast

end AutomataBuilder.OverlapProductsSpecs
