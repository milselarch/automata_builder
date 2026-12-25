/-
**`get_multi_tape_writes_for`: the pairs the extension pass copies** — the contents lemma behind the
`epw` half of `WritesIn`'s value side.

`compile_tapes`'s second stage (`_insert_extended_products`, `multi_tape_builder.rs:1923`) writes, for
every stage-1 product `product` and every extension of it, the *set* of write states

    get_multi_tape_writes_for(product) =
      get(product).map(|w| w.iter()
        .map(|(tape_no, cell_state)| MultiTapeState::new(*tape_no, *cell_state)).collect())
        .unwrap_or_default()

i.e. one `MultiTapeState` per entry of the product's table in the analysis' map.  Since
`BindingsCovered` (`ProductWritesMergeTablesSpecs` §0) never looks at the *keys* of the map, the
value half of the extension pass only needs this one fact about the function:

    BindingsCovered pw (Bindings pwm)  ⟹  every member of get_multi_tape_writes_for(pwm, p)
                                            is Covered pw

The chain is

| lemma | content |
|---|---|
| `mts_cmp_eq` / `cmpEq_mts` | the `MultiTapeState` order is the `(u16, u32)` pair order, and it decides `eqMTS` (so `_insertGo` is `setInsertBy`) |
| `mtwCallMut` | the `map` closure returns `MultiTapeState::new p.1 p.2` and leaves its (empty) environment alone |
| `mapNext_nil` / `mapNext_cons` | the `Map` adapter over `BTreeMap::iter` |
| `from_iter_aux_mtws` | the fold inserts exactly the map's states |
| `getMultiTapeWritesFor_mem` | a member of the returned set is `mtsOf p` for an entry `p` of `get`'s table |
| **`getMultiTapeWritesFor_covered`** | the value half at the set: `Covered pw` at each member |

**Note on `Option::unwrap_or_default`.**  Aeneas emits it as an `axiom`
(`FunsExternal_Template.lean`); `FunsExternal.lean` now *models* it (the pure `match self { Some x =>
x, None => default() }`, like the Aeneas library's own `Option::unwrap_or`), because with the axiom
opaque the ``missing product'' branch of `get_multi_tape_writes_for` has no known value at all and
the `epw` half could not be stated — let alone proved — about this function.
-/
import AutomataBuilder.ProductWritesMergeTablesSpecs
import AutomataBuilder.RepresentabilitySpecs
import AutomataBuilder.GetStatesForTapeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesMultiTapeWritesSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BMapIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev BSetMTS := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev MTSOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev BMapIterInst :=
  alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    Std.U16 Std.U32
abbrev MTWClosure :=
  automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for.closure.closure
abbrev MTWInst :=
  automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0U16Shared1U32MultiTapeState
abbrev MapMTW := core.iter.adapters.map.Map BMapIter MTWClosure
abbrev MapMTWInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := BMapIter) (F := MTWClosure) (B := MTS) (Clause0_Item := (Std.U16 × Std.U32))
    BMapIterInst MTWInst
abbrev FromIterSet :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
    (T := MTS) MTSOrd

open AutomataBuilder.MapSpecs (eqU16 eqU32 cmpEq_u16 cmpEq_u32 CmpEq)
open AutomataBuilder.RepresentabilitySpecs (totalOrd_mts)
open AutomataBuilder.ResultLaws (bind_eq_ok)
open AutomataBuilder.BTreeEntrySpecs (setInsertBy)
open AutomataBuilder.GetStatesForTapeSpecs (mem_setInsertBy)
open AutomataBuilder.ProductWritesMergeSpecs (bmapNext_nil bmapNext_cons bmapIter_eq)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered TablesCovered get_covered
  tablesCovered_of_bindingsCovered Bindings)
open AutomataBuilder.ProductWritesGetSpecs (get_eq_lookupEq)

/-! ## §0 The write state a table entry names -/

/-- The `MultiTapeState` a `(tape_no, tape_cell_state)` entry names — `MultiTapeState::new`'s
value (the constructor is total). -/
def mtsOf (p : Std.U16 × Std.U32) : MTS := { tape_no := p.1, tape_cell_state := p.2 }

theorem mts_new_eq (tn : Std.U16) (cs : Std.U32) :
    automata.terms_multitape.MultiTapeState.new tn cs = Result.ok (mtsOf (tn, cs)) := rfl

theorem mtsOf_fst (a : MTS) : mtsOf (a.tape_no, a.tape_cell_state) = a := rfl

/-! ## §1 The order on write states

`MultiTapeState`'s `Ord` compares `tape_no` first and `tape_cell_state` second, i.e. it *is* the
`(u16, u32)` pair order of `FunsExternal.lean`'s `Pair` model.  The `BTreeSet` bridge
(`BTreeEntrySpecs.btreeSet_insertGo_eq`) needs both halves: the order is total
(`RepresentabilitySpecs.totalOrd_mts`) and it decides a boolean equality (`cmpEq_mts`). -/

/-- Value equality on write states (the pair the order compares). -/
def eqMTS (a b : MTS) : Bool := eqU16 a.tape_no b.tape_no && eqU32 a.tape_cell_state b.tape_cell_state

/-- The value `MultiTapeState::cmp` computes: `tape_no` first, then `tape_cell_state`. -/
def mtsCmpVal (a b : MTS) : Result Ordering :=
  match compare a.tape_no.val b.tape_no.val with
  | Ordering.eq => Result.ok (core.cmp.impls.OrdU32.cmp a.tape_cell_state b.tape_cell_state)
  | o => Result.ok o

/-- **`MultiTapeState::cmp` is `mtsCmpVal`.** -/
theorem mts_cmp_eq (a b : MTS) : MTSOrd.cmp a b = mtsCmpVal a b := by
  simp only [automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd.cmp,
    Aeneas.Std.lift, core.cmp.impls.OrdU16.cmp, Aeneas.Std.bind_ok, mtsCmpVal]
  cases compare a.tape_no.val b.tape_no.val <;> rfl

/-- The write-state comparison decides `eqMTS`. -/
theorem cmpEq_mts : CmpEq MTSOrd eqMTS := by
  intro a b
  have h32 := cmpEq_u32 a.tape_cell_state b.tape_cell_state
  simp only [core.cmp.OrdU32, liftFun2, Result.ok.injEq] at h32
  rw [mts_cmp_eq]
  show mtsCmpVal a b = Result.ok Ordering.eq ↔ eqMTS a b = true
  unfold mtsCmpVal eqMTS
  cases h1 : compare a.tape_no.val b.tape_no.val with
  | lt =>
    have hne : a.tape_no.val ≠ b.tape_no.val := by
      intro h; rw [h] at h1; simp at h1
    simp [eqU16, hne]
  | gt =>
    have hne : a.tape_no.val ≠ b.tape_no.val := by
      intro h; rw [h] at h1; simp at h1
    simp [eqU16, hne]
  | eq =>
    have heq : a.tape_no.val = b.tape_no.val := compare_eq_iff_eq.mp h1
    have hq : eqU16 a.tape_no b.tape_no = true := by simp [eqU16, heq]
    simp only [hq, Bool.true_and, Result.ok.injEq]
    exact h32

/-- `eqMTS` is equality. -/
theorem eqMTS_true {a b : MTS} (h : eqMTS a b = true) : a = b := by
  obtain ⟨ta, ca⟩ := a
  obtain ⟨tb, cb⟩ := b
  unfold eqMTS at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  simp only [eqU16, eqU32, decide_eq_true_eq] at h1 h2
  have h1' : ta = tb := Aeneas.Std.UScalar.val_eq_imp ta tb h1
  have h2' : ca = cb := Aeneas.Std.UScalar.val_eq_imp ca cb h2
  rw [h1', h2']

/-- `eqMTS` is reflexive. -/
theorem eqMTS_self (a : MTS) : eqMTS a a = true := by
  unfold eqMTS
  simp [eqU16, eqU32]

/-! ## §2 The `map` closure and the iterator adapter -/

/-- **The closure of `get_multi_tape_writes_for`**: it turns the entry into a write state and
returns its (empty) environment unchanged. -/
theorem mtwCallMut (c : MTWClosure) (p : Std.U16 × Std.U32) :
    automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0U16Shared1U32MultiTapeState.call_mut
        c p = Result.ok (mtsOf p, c) := by
  cases c
  obtain ⟨tn, cs⟩ := p
  show (let (tape_no, cell_state) := (tn, cs)
        do let mts ← automata.terms_multitape.MultiTapeState.new tape_no cell_state
           Result.ok (mts, ())) = Result.ok (mtsOf (tn, cs), ())
  split
  rename_i a b heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  rw [h1, h2]
  simp only [automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok, mtsOf]

/-- The `Map` adapter's step, at the empty map iterator. -/
theorem mapNext_nil :
    MapMTWInst.next ({ iter := (⟨[]⟩ : BMapIter), f := () } : MapMTW)
      = Result.ok (none, { iter := (⟨[]⟩ : BMapIter), f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]

/-- The `Map` adapter's step, at a non-empty map iterator. -/
theorem mapNext_cons (p : Std.U16 × Std.U32) (ps : List (Std.U16 × Std.U32)) :
    MapMTWInst.next ({ iter := (⟨p :: ps⟩ : BMapIter), f := () } : MapMTW)
      = Result.ok (some (mtsOf p), { iter := (⟨ps⟩ : BMapIter), f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  rw [mtwCallMut]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]

/-! ## §3 The fold -/

/-- **`BTreeSet::from_iter` over the adapter collects exactly the table's states.**  (Membership
form: the set's elements are the old ones, or `mtsOf p` for an entry `p` of the walked table.) -/
theorem from_iter_aux_mtws :
    ∀ (l : List (Std.U16 × Std.U32)) (s : BSetMTS),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux MTSOrd MapMTWInst
          ({ iter := (⟨l⟩ : BMapIter), f := () } : MapMTW) s = Result.ok s' ∧
        ∀ x : MTS, x ∈ s'.elems ↔ x ∈ s.elems ∨ ∃ p ∈ l, x = mtsOf p := by
  intro l
  induction l with
  | nil =>
    intro s
    refine ⟨s, ?_, by simp⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1, mapNext_nil]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons p ps ih =>
    intro s
    obtain ⟨s', hs', hmem⟩ := ih { elems := (setInsertBy eqMTS (mtsOf p) s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1, mapNext_cons]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [AutomataBuilder.BTreeEntrySpecs.btreeSet_insertGo_eq MTSOrd totalOrd_mts eqMTS cmpEq_mts]
      cases hins : setInsertBy eqMTS (mtsOf p) s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · intro x
      rw [hmem x, mem_setInsertBy eqMTS (by
        intro a b
        constructor
        · exact eqMTS_true
        · intro h; rw [h]; exact eqMTS_self b) (mtsOf p) s.elems x]
      constructor
      · intro h
        rcases h with (rfl | h) | h
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
        · exact Or.inl h
        · exact Or.inr (by
            obtain ⟨q, hq, hxq⟩ := h
            exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩)
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · obtain ⟨q, hq, hxq⟩ := h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl (Or.inl hxq)
          · exact Or.inr ⟨q, hq, hxq⟩

/-! ## §4 `get_multi_tape_writes_for`'s contents -/

/-- `BTreeSet::from_iter` over the adapter, from the empty set, at one table. -/
theorem collect_table (w : WriteMap) :
    ∃ s : BSetMTS,
      alloc.collections.btree.set.BTreeSet.from_iter_aux MTSOrd MapMTWInst
          ({ iter := (⟨w.entries⟩ : BMapIter), f := () } : MapMTW) { elems := [] }
        = Result.ok s ∧
      ∀ x : MTS, x ∈ s.elems ↔ ∃ p ∈ w.entries, x = mtsOf p := by
  obtain ⟨s, hs, hmem⟩ := from_iter_aux_mtws w.entries { elems := [] }
  exact ⟨s, hs, fun x => by rw [hmem x]; simp⟩

/-- The set-valued body of `get_multi_tape_writes_for`: `iter().map(…).collect()` at a table. -/
theorem getMTWF_body (w : WriteMap) :
    (do
      let i ← alloc.collections.btree.map.BTreeMap.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone w
      let m ← core.iter.traits.iterator.Iterator.map.default
        BMapIterInst MTWInst i ()
      core.iter.traits.iterator.Iterator.collect.default MapMTWInst FromIterSet m)
      = (alloc.collections.btree.set.BTreeSet.from_iter_aux MTSOrd MapMTWInst
          ({ iter := (⟨w.entries⟩ : BMapIter), f := () } : MapMTW) { elems := [] }) := by
  rw [bmapIter_eq]
  simp only [core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok]
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, FromIterSet,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
    Aeneas.Std.bind_ok]

/-- **The contents of `get_multi_tape_writes_for`**: every member of the returned set is the write
state of an entry of `get`'s table. -/
theorem getMultiTapeWritesFor_mem (self : PWM) (product : MTP) :
    ∀ (s : BSetMTS) (x : MTS),
      automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for self product
        = Result.ok s →
      x ∈ s.elems →
      ∃ w : WriteMap,
        automata.product_writes_map.ProductWritesMap.get self product = Result.ok (some w) ∧
        ∃ p ∈ w.entries, x = mtsOf p := by
  intro s x h hx
  have hshape : automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for
      self product = (do
        let o ← automata.product_writes_map.ProductWritesMap.get self product
        let o1 ← core.option.Option.map
          automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared0BTreeMapU16U32GlobalBTreeSetMultiTapeStateGlobal
          o ()
        core.option.Option.unwrap_or_default
          (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault MTS) o1) := rfl
  rw [hshape] at h
  obtain ⟨o, hget, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    rw [core.option.Option.map_none, Aeneas.Std.bind_ok] at h
    have hs : s = (⟨[]⟩ : BSetMTS) := (Result.ok_injective h).symm
    rw [hs] at hx
    exact absurd hx List.not_mem_nil
  | some w =>
    rw [core.option.Option.map_some] at h
    obtain ⟨mapped, hmap, h⟩ := bind_eq_ok h
    -- the closure's body
    simp only [automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared0BTreeMapU16U32GlobalBTreeSetMultiTapeStateGlobal.call_once]
      at hmap
    rw [getMTWF_body] at hmap
    obtain ⟨m, hm, hmap⟩ := bind_eq_ok hmap
    have hsome : mapped = some m := (Result.ok_injective hmap).symm
    obtain ⟨s', hs', hmem⟩ := from_iter_aux_mtws w.entries { elems := [] }
    have hs'm : s' = m := by
      have h2 := hs'
      rw [hm] at h2
      exact (Result.ok_injective h2).symm
    have hsm : s = m := by
      rw [hsome] at h
      have h' : Result.ok m = Result.ok s := h
      exact (Result.ok_injective h').symm
    have hseq : s'.elems = s.elems := by rw [hs'm, ← hsm]
    rw [hseq] at hmem
    obtain ⟨p, hp, hxp⟩ := ((hmem x).mp hx).resolve_left (by simp)
    exact ⟨w, hget, p, hp, hxp⟩

/-! ## §5 The value half at the set -/

/-- **`Covered pw` at every member of `get_multi_tape_writes_for`.**  The map's tables are covered
(`BindingsCovered` ⟹ `TablesCovered`), `get` answers the class's table
(`get_eq_lookupEq`), and §4 says the set's members are exactly that table's states. -/
theorem getMultiTapeWritesFor_covered (pw : WriteMap) (self : PWM) (product : MTP)
    (hcov : AutomataBuilder.ProductWritesMergeTablesSpecs.BindingsCovered pw
      (AutomataBuilder.ProductWritesMergeTablesSpecs.Bindings self)) :
    ∀ (s : BSetMTS) (x : MTS),
      automata.product_writes_map.ProductWritesMap.get_multi_tape_writes_for self product
        = Result.ok s →
      x ∈ s.elems → Covered pw (x.tape_no, x.tape_cell_state) := by
  intro s x h hx
  obtain ⟨w, hget, p, hp, hxp⟩ := getMultiTapeWritesFor_mem self product s x h hx
  have htab : TablesCovered pw (Bindings self) :=
    tablesCovered_of_bindingsCovered hcov
  have hcw := get_covered htab hget p hp
  rw [hxp]
  exact hcw

end

end AutomataBuilder.ProductWritesMultiTapeWritesSpecs
