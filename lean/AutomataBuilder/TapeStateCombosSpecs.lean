/-
**The overlap relation's per-tape state sets** — the *last structural* residue of `hcc`.

`SameWritesEndpointCombosSpecs` left the value half as

    hcc : CombosCovered pw (CombosOf (Vec.deref combos)),
    combos := build_tape_state_combos overlaps

i.e. "every state of every combo is a write `pw` has", where the combos are
`group_states_by_tape overlaps` → `BTreeMap::into_values` → one `Vec` per set → `cartesian_product`
(`Funs.lean` 19078–19240).  This module removes the *structure* from that hypothesis, leaving a
statement about the keys of the overlap relation alone:

    entriesCovered : ∀ (k) (w), (k, w) ∈ overlaps.overlaps.entries →
                        Covered pw (k.tape_no, k.tape_cell_state)
    ────────────────────────────────────────────────────────────────────────────────
    CombosCovered pw (CombosOf (Vec.deref combos))

The chain is

    keys of `overlaps.overlaps`  --group_states_by_tape-->  per-tape sets
      --into_values / map(collect)-->  per-tape lists  --cartesian_product-->  combos

and each arrow is a *soundness* statement only ("nothing new enters"), which is what makes the
proof cheap: none of the three needs the capacity bounds `CompileTapesCombos`' value lemmas
carry, because the `Result.ok` premise of every step is available where it is needed
(`Vec_push_eq_of_ok`, and the `Ok`-implies-value forms of `collect` used here).

Sections:

§1 the iterator layer: `BTreeSet::into_iter` (the consuming iterator, a *model* in
   `FunsExternal`) and `BTreeMap::into_values` + `map(collect)` — this is
   `IteratorCollectSpecs.iterToList_btreeSetIter` for the two consuming iterators, plus the
   `map (·.val)` form the `Vec<Vec<_>>` contents want;
§2 `group_states_by_tape`: the loop as a `foldl` over `putState` (§2a), and the soundness of that
   fold (§2b): every state in the answer sits in the set of its own `tape_no` and is a key of
   `overlaps`;
§3 `cartesian_product`: every member of a combo is a member of one of the per-tape lists;
§4 the two headlines, `build_tape_state_combos_sound` and `combosCovered_of_entriesCovered`.
-/
import AutomataBuilder.SameWritesRootsSpecs
import AutomataBuilder.OverlapProductsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

-- Array literals embed a `decide (1 ≤ UScalar.cMax U8)`-style proof (see `CompileTapesCombos`).
set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le

namespace AutomataBuilder.TapeStateCombosSpecs

noncomputable section

abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev StateSet := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev TapeMap := alloc.collections.btree.map.BTreeMap Std.U16 StateSet alloc.alloc.Global
abbrev OvVal := alloc.collections.btree.map.BTreeMap Std.I64 StateSet alloc.alloc.Global
abbrev OvMap := alloc.collections.btree.map.BTreeMap MTS OvVal alloc.alloc.Global
abbrev KeyIter := alloc.collections.btree.map.Keys MTS
  (alloc.collections.btree.map.BTreeMap Std.I64 StateSet alloc.alloc.Global)

abbrev allocInst := alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev MTSOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev defStateSet : core.default.Default StateSet :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault MTS
abbrev setIterInst {T : Type _} :
    core.iter.traits.iterator.Iterator
      (alloc.collections.btree.set.IntoIter T alloc.alloc.Global) T :=
  alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator T allocInst
abbrev intoValuesInst {K V : Type _} :
    core.iter.traits.iterator.Iterator
      (alloc.collections.btree.map.IntoValues K V alloc.alloc.Global) V :=
  alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator K V allocInst

open AutomataBuilder.CompileTapesCombos (contents deref_val into_vec_singleton vec_with_capacity_val
  sliceIter_next_nil sliceIter_next_cons)
open AutomataBuilder.LoopSpecs (remaining)
open AutomataBuilder.SameWritesRootsSpecs (CombosOf CombosCovered)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)
open AutomataBuilder.ResultLaws (bind_eq_ok)

/-! ## §1 The consuming iterators -/

/-! ### §1a `BTreeSet::IntoIter` -/

/-- **`iterToList` over a `BTreeSet::IntoIter`** collects exactly the set's remaining elements
(the model is the list of `elems`). -/
theorem iterToList_btreeSetIntoIter {T : Type _} :
    ∀ (l : List T) (it : alloc.collections.btree.set.IntoIter T alloc.alloc.Global),
      it.elems = l → ∀ acc : List T,
        alloc.vec.FromIteratorVec.iterToList
            (setIterInst (T := T)) it acc
          = Result.ok (acc.reverse ++ l) := by
  intro l
  induction l with
  | nil =>
    intro it h acc
    have hnil : (setIterInst (T := T)).next it
        = Result.ok (none,
            ({ elems := ([] : List T) } :
              alloc.collections.btree.set.IntoIter T alloc.alloc.Global)) := by
      simp only [setIterInst,
        alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, h]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnil]
    simp
  | cons x rest ih =>
    intro it h acc
    have hnext : (setIterInst (T := T)).next it = Result.ok (some x, { elems := rest }) := by
      simp only [setIterInst,
        alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, h]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [ih { elems := rest } rfl (x :: acc)]
    simp

/-- **`collect::<Vec<_>>()` over a `BTreeSet::IntoIter`** is the set's element list — the
`Ok`-implies-value form, so the capacity bound is not a hypothesis. -/
theorem collect_btreeSetIntoIter {T : Type _}
    (bs : alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :
    ∀ v : alloc.vec.Vec T,
      core.iter.traits.iterator.Iterator.collect.default
        (setIterInst (T := T))
        (core.iter.traits.collect.FromIteratorVec T)
        ({ elems := bs.elems } : alloc.collections.btree.set.IntoIter T alloc.alloc.Global)
      = Result.ok v → v.val = bs.elems := by
  intro v h
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, Aeneas.Std.bind_ok] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  have hl' : l = bs.elems := by
    have h2 := iterToList_btreeSetIntoIter bs.elems
      ({ elems := bs.elems } : alloc.collections.btree.set.IntoIter T alloc.alloc.Global) rfl []
    rw [h2] at hl
    simpa using (Result.ok_injective hl).symm
  rw [hl'] at h
  by_cases hlen : bs.elems.length ≤ Std.Usize.max
  · rw [dif_pos hlen] at h
    simp only [Result.ok.injEq] at h
    rw [← h, alloc.vec.Vec.from_val]
  · rw [dif_neg hlen] at h
    exact absurd h (by simp)

/-! ### §1b `BTreeMap::into_values` -/

/-- **`iterToList` over a `BTreeMap::IntoValues`** collects exactly the bindings' values. -/
theorem iterToList_intoValues {K V : Type _} :
    ∀ (l : List (K × V))
      (it : alloc.collections.btree.map.IntoValues K V alloc.alloc.Global),
      it.entries = l → ∀ acc : List V,
        alloc.vec.FromIteratorVec.iterToList
            (intoValuesInst (K := K) (V := V)) it acc
          = Result.ok (acc.reverse ++ l.map (fun p => p.2)) := by
  intro l
  induction l with
  | nil =>
    intro it h acc
    have hnil : (intoValuesInst (K := K) (V := V)).next it
        = Result.ok (none,
            ({ entries := ([] : List (K × V)) } :
              alloc.collections.btree.map.IntoValues K V alloc.alloc.Global)) := by
      simp only [intoValuesInst,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, h]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnil]
    simp
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    intro it h acc
    have hnext : (intoValuesInst (K := K) (V := V)).next it
        = Result.ok (some v,
            ({ entries := rest } : alloc.collections.btree.map.IntoValues K V
              alloc.alloc.Global)) := by
      simp only [intoValuesInst,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, h]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [ih { entries := rest } rfl (v :: acc)]
    simp

/-- The `Map` adapter's step, at the level of the *values* the collected vectors carry: a
state-preserving closure (`call_mut` returns its own environment) contributes `ψ x`. -/
theorem iterToList_map_intoValues_val {K V : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F V (alloc.vec.Vec MTS)) (ψ : V → List MTS) (f : F)
    (hf : ∀ (x : V) (r : alloc.vec.Vec MTS × F),
      fnInst.call_mut f x = Result.ok r → r.1.val = ψ x ∧ r.2 = f) :
    ∀ (l : List (K × V))
      (it : alloc.collections.btree.map.IntoValues K V alloc.alloc.Global),
      it.entries = l → ∀ (acc : List (alloc.vec.Vec MTS)) (r : List (alloc.vec.Vec MTS)),
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (intoValuesInst (K := K) (V := V)) fnInst)
            ({ iter := it, f := f } : core.iter.adapters.map.Map _ F) acc
          = Result.ok r →
        r.map (fun x => x.val) = (acc.map (fun x => x.val)).reverse ++ l.map (fun p => ψ p.2) := by
  intro l
  induction l with
  | nil =>
    intro it h acc r hres
    have hnil : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (intoValuesInst (K := K) (V := V)) fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
        = Result.ok (none, ({ iter := ({ entries := ([] : List (K × V)) } :
              alloc.collections.btree.map.IntoValues K V alloc.alloc.Global), f := f } :
            core.iter.adapters.map.Map _ F)) := by
      simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
        intoValuesInst,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator,
        alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, h,
        Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnil] at hres
    simp only [Aeneas.Std.bind_ok] at hres
    obtain rfl : r = acc.reverse := by
      rw [← Result.ok_injective hres]
    simp [List.map_reverse]
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    intro it h acc r hres
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at hres
    simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      intoValuesInst,
      alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator,
      alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next, h,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hres
    rw [Aeneas.Std.bind_assoc] at hres
    obtain ⟨⟨y, back⟩, hpr, hres⟩ := bind_eq_ok hres
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hres
    obtain ⟨hval, hback⟩ := hf v (y, back) hpr
    have hback' : back = f := hback
    have hval' : y.val = ψ v := hval
    rw [hback'] at hres
    rw [ih ({ entries := rest } : alloc.collections.btree.map.IntoValues K V
      alloc.alloc.Global) rfl (y :: acc) r hres]
    simp only [List.map_cons, List.reverse_cons, hval', List.append_assoc,
      List.singleton_append]

/-- **`iter().map(closure).collect::<Vec<_>>()` over `into_values`**: the collected vectors'
contents are the bindings' values, mapped by `ψ`. -/
theorem collect_map_intoValues_val {K V : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F V (alloc.vec.Vec MTS)) (ψ : V → List MTS) (f : F)
    (hf : ∀ (x : V) (r : alloc.vec.Vec MTS × F),
      fnInst.call_mut f x = Result.ok r → r.1.val = ψ x ∧ r.2 = f)
    (m : alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :
    ∀ v : alloc.vec.Vec (alloc.vec.Vec MTS),
      core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (intoValuesInst (K := K) (V := V)) fnInst)
        (core.iter.traits.collect.FromIteratorVec (alloc.vec.Vec MTS))
        ({ iter := ({ entries := m.entries } :
            alloc.collections.btree.map.IntoValues K V alloc.alloc.Global), f := f } :
          core.iter.adapters.map.Map _ F)
      = Result.ok v →
    v.val.map (fun x => x.val) = (m.entries.map (fun p => p.2)).map ψ := by
  intro v h
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, Aeneas.Std.bind_ok] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  have hl' : l.map (fun x => x.val)
      = (m.entries.map (fun p => p.2)).map ψ := by
    have h2 := iterToList_map_intoValues_val fnInst ψ f hf m.entries
      ({ entries := m.entries } : alloc.collections.btree.map.IntoValues K V
        alloc.alloc.Global) rfl [] l hl
    simp only [List.map_nil, List.reverse_nil, List.nil_append] at h2
    rw [List.map_map]
    exact h2
  by_cases hlen : l.length ≤ Std.Usize.max
  · rw [dif_pos hlen] at h
    simp only [Result.ok.injEq] at h
    rw [← h, alloc.vec.Vec.from_val]
    exact hl'
  · rw [dif_neg hlen] at h
    exact absurd h (by simp)

/-! ### §1c The `build_tape_state_combos` closure

`build_tape_state_combos`'s closure (`multi_tape_builder.rs:1038`) turns one per-tape `BTreeSet`
into the `Vec` of its elements by `into_iter().collect()`; its environment is captured by copy,
so the collected vector's contents are the set's elements and the environment is unchanged. -/
theorem stateCombosClosure_call_mut
    (c : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure)
    (bs : StateSet) :
    ∀ r : alloc.vec.Vec MTS ×
        automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure,
      automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure.Insts.CoreOpsFunctionFnMutTupleBTreeSetMultiTapeStateGlobalVecMultiTapeState.call_mut
          c bs = Result.ok r →
        r.1.val = bs.elems ∧ r.2 = c := by
  intro r h
  unfold
    automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure.Insts.CoreOpsFunctionFnMutTupleBTreeSetMultiTapeStateGlobalVecMultiTapeState.call_mut
    at h
  simp only [alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Aeneas.Std.bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hr : r = (v, c) := by simpa using h.symm
  subst hr
  refine ⟨?_, rfl⟩
  exact collect_btreeSetIntoIter bs v hv

/-! ## §2 `group_states_by_tape` -/

/-! ### §2a The loop as a fold over the binding list -/

/-- The pure step of `group_states_by_tape`: insert the key state into the set of its own
`tape_no`, creating the row if the tape is new.  Both branches are the `entry` →
`or_default` → `BTreeSet::insert` → write-back chain of §2b. -/
def putState (es : List (Std.U16 × StateSet)) (k : MTS) : List (Std.U16 × StateSet) :=
  match AutomataBuilder.BTreeEntrySpecs.entryIndexBy AutomataBuilder.MapSpecs.eqU16 k.tape_no es with
  | none => es ++ [(k.tape_no, { elems := (AutomataBuilder.BTreeEntrySpecs.setInsertBy
      AutomataBuilder.KeyEqSpecs.mtStateBEq k []).2 })]
  | some p => es.set p.2 (k.tape_no, { elems := (AutomataBuilder.BTreeEntrySpecs.setInsertBy
      AutomataBuilder.KeyEqSpecs.mtStateBEq k p.1.elems).2 })

open AutomataBuilder.BTreeEntrySpecs (btree_entry_eq entryBack_vacant entryBack_occupied
  btreeSet_insert_eq setInsertBy entryIndexBy)
open AutomataBuilder.MapSpecs (eqU16 cmpEq_u16)
open AutomataBuilder.ContainersAeneas (totalOrd_u16)

/-- `Entry::or_default` on a vacant entry of the per-tape map: the empty set and the write-back
that appends the new row. -/
theorem orDefault_vacant (k : Std.U16) (es : List (Std.U16 × StateSet)) :
    (alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU16 defStateSet allocInst
        (alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk k es))) =
      Result.ok (({ elems := ([] : List MTS) } : StateSet),
        fun bs1 => alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk k (es ++ [(k, bs1)]))) := by
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    Aeneas.Std.bind_ok]

/-- `Entry::or_default` on an occupied entry: the stored set and the write-back that replaces the
row. -/
theorem orDefault_present (k : Std.U16) (bs0 : StateSet) (es : List (Std.U16 × StateSet))
    (i : Nat) :
    (alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU16 defStateSet allocInst
        (alloc.collections.btree.map.entry.Entry.Occupied
          (alloc.collections.btree.map.entry.OccupiedEntry.mk k bs0 es i))) =
      Result.ok (bs0, fun bs1 => alloc.collections.btree.map.entry.Entry.Occupied
        (alloc.collections.btree.map.entry.OccupiedEntry.mk k bs1 (es.set i (k, bs1)) i)) := by
  simp only [alloc.collections.btree.map.entry.Entry.or_default, Aeneas.Std.bind_ok]

/-- The loop step, absent tape: a new row holding `[k]`. -/
theorem groupStep_absent (ts : TapeMap) (k : MTS) (iter1 : KeyIter)
    (hk : entryIndexBy eqU16 k.tape_no ts.entries = none) :
    (do
      let (e, entry_back) ←
        alloc.collections.btree.map.BTreeMap.entry allocInst core.cmp.OrdU16 ts k.tape_no
      let (bs, or_default_back) ←
        alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU16 defStateSet allocInst e
      let (_, bs1) ←
        alloc.collections.btree.set.BTreeSet.insert allocInst MTSOrd bs k
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop iter1
        (entry_back (or_default_back bs1))) =
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop iter1
        ({ entries := ts.entries ++ [(k.tape_no, { elems := (setInsertBy
            AutomataBuilder.KeyEqSpecs.mtStateBEq k []).2 })] } : TapeMap) := by
  rw [btree_entry_eq allocInst core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16 ts k.tape_no, hk]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  rw [orDefault_vacant]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
    btreeSet_insert_eq allocInst MTSOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq,
    setInsertBy, entryBack_vacant]

/-- The loop step, present tape: the key joins the row's set. -/
theorem groupStep_present (ts : TapeMap) (k : MTS) (bs0 : StateSet) (i : Nat) (iter1 : KeyIter)
    (hk : entryIndexBy eqU16 k.tape_no ts.entries = some (bs0, i)) :
    (do
      let (e, entry_back) ←
        alloc.collections.btree.map.BTreeMap.entry allocInst core.cmp.OrdU16 ts k.tape_no
      let (bs, or_default_back) ←
        alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU16 defStateSet allocInst e
      let (_, bs1) ←
        alloc.collections.btree.set.BTreeSet.insert allocInst MTSOrd bs k
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop iter1
        (entry_back (or_default_back bs1))) =
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop iter1
        ({ entries := ts.entries.set i (k.tape_no, { elems := (setInsertBy
            AutomataBuilder.KeyEqSpecs.mtStateBEq k bs0.elems).2 }) } : TapeMap) := by
  rw [btree_entry_eq allocInst core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16 ts k.tape_no, hk]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  rw [orDefault_present]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
    btreeSet_insert_eq allocInst MTSOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq,
    setInsertBy, entryBack_occupied]

/-- **`group_states_by_tape_loop` is the fold of `putState` over the remaining keys.** -/
theorem group_states_by_tape_loop_eq :
    ∀ (l : List MTS) (it : KeyIter) (ts : TapeMap),
      it.keys = l →
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop it ts
        = Result.ok ({ entries := l.foldl putState ts.entries } : TapeMap) := by
  intro l
  induction l with
  | nil =>
    intro it ts h
    rw [automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop.eq_1]
    simp only [alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next, h,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rfl
  | cons k rest ih =>
    intro it ts h
    rw [automata.tape_overlaps.TapeOverlaps.group_states_by_tape_loop.eq_1]
    simp only [alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next, h,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    simp only [List.foldl_cons]
    cases hk : entryIndexBy eqU16 k.tape_no ts.entries with
    | none =>
      have hput : putState ts.entries k
          = ts.entries ++ [(k.tape_no, { elems := (setInsertBy
              AutomataBuilder.KeyEqSpecs.mtStateBEq k []).2 })] := by
        simp only [putState, hk]
      rw [hput]
      rw [groupStep_absent ts k _ hk]
      exact ih _ _ rfl
    | some p =>
      obtain ⟨bs0, i⟩ := p
      have hput : putState ts.entries k
          = ts.entries.set i (k.tape_no, { elems := (setInsertBy
              AutomataBuilder.KeyEqSpecs.mtStateBEq k bs0.elems).2 }) := by
        simp only [putState, hk]
      rw [hput]
      rw [groupStep_present ts k bs0 i _ hk]
      exact ih _ _ rfl

/-! ### §2b Nothing new enters the sets -/

/-- `List.set` keeps the old elements. -/
theorem mem_set_cases {K V : Type _} {x y : K × V} {l : List (K × V)} {i : Nat}
    (h : x ∈ l.set i y) : x ∈ l ∨ x = y := by
  induction l generalizing i with
  | nil => exact absurd h (by simp)
  | cons a rest ih =>
    cases i with
    | zero =>
      rw [List.set_cons_zero, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ j =>
      rw [List.set_cons_succ, List.mem_cons] at h
      rcases h with h | h
      · subst h
        exact Or.inl List.mem_cons_self
      · rcases ih h with h | h
        · exact Or.inl (List.mem_cons_of_mem a h)
        · exact Or.inr h

/-- **The `putState` step keeps the invariant**: every element of every set is a key of `E`,
sitting at its own `tape_no`. -/
theorem putState_sound {W : Type _} (E : List (MTS × W))
    (es : List (Std.U16 × StateSet)) (k : MTS)
    (hE : ∀ t bs, (t, bs) ∈ es → ∀ s ∈ bs.elems, s.tape_no = t ∧ ∃ w, (s, w) ∈ E)
    (hk : ∃ w, (k, w) ∈ E) :
    ∀ t bs, (t, bs) ∈ putState es k → ∀ s ∈ bs.elems, s.tape_no = t ∧ ∃ w, (s, w) ∈ E := by
  intro t bs hmem s hs
  unfold putState at hmem
  cases he : entryIndexBy eqU16 k.tape_no es with
  | none =>
    rw [he] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hE t bs hmem s hs
    · rw [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hmem
      rcases AutomataBuilder.OverlapProductsSpecs.mem_setInsertBy_cases
        AutomataBuilder.KeyEqSpecs.mtStateBEq k hs with hs' | hs'
      · exact absurd hs' (by simp)
      · rw [hs']
        exact ⟨rfl, hk⟩
  | some p =>
    rw [he] at hmem
    rcases mem_set_cases hmem with hmem | hmem
    · exact hE t bs hmem s hs
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hmem
      obtain ⟨k0, hk0, heq⟩ :=
        AutomataBuilder.NeutralWritesSpecs.entryIndexBy_mem eqU16 k.tape_no he
      have hk0' : k0 = k.tape_no := by
        simp only [AutomataBuilder.MapSpecs.eqU16, decide_eq_true_eq] at heq
        exact (UScalar.eq_of_val_eq heq).symm
      subst hk0'
      rcases AutomataBuilder.OverlapProductsSpecs.mem_setInsertBy_cases
        AutomataBuilder.KeyEqSpecs.mtStateBEq k hs with hs' | hs'
      · exact hE k.tape_no p.1 hk0 s hs'
      · rw [hs']
        exact ⟨rfl, hk⟩

/-- **The fold keeps the invariant.** -/
theorem foldl_putState_sound {W : Type _} (E : List (MTS × W)) :
    ∀ (l : List MTS) (es : List (Std.U16 × StateSet)),
      (∀ t bs, (t, bs) ∈ es → ∀ s ∈ bs.elems, s.tape_no = t ∧ ∃ w, (s, w) ∈ E) →
      (∀ k ∈ l, ∃ w, (k, w) ∈ E) →
      ∀ t bs, (t, bs) ∈ l.foldl putState es → ∀ s ∈ bs.elems, s.tape_no = t ∧ ∃ w, (s, w) ∈ E := by
  intro l
  induction l with
  | nil =>
    intro es hes hl t bs hmem
    exact hes t bs hmem
  | cons k rest ih =>
    intro es hes hl
    rw [List.foldl_cons]
    exact ih (putState es k) (putState_sound E es k hes (hl k (by simp)))
      (fun k' hk' => hl k' (List.mem_cons_of_mem k hk'))

/-- The keys of a binding list are its keys. -/
theorem mem_map_fst {W : Type _} {E : List (MTS × W)} {k : MTS}
    (h : k ∈ E.map (fun p => p.1)) : ∃ w, (k, w) ∈ E := by
  rw [List.mem_map] at h
  obtain ⟨⟨k', w⟩, hkw, hkeq⟩ := h
  have hk' : k' = k := hkeq
  subst hk'
  exact ⟨w, hkw⟩

/-- **`group_states_by_tape` soundness**: every state in the answer's set for tape `t` sits at
`tape_no = t` and is a *key* of the overlap relation. -/
theorem group_states_by_tape_sound (self : automata.tape_overlaps.TapeOverlaps) :
    ∀ (bm : TapeMap),
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape self = Result.ok bm →
      ∀ t bs, (t, bs) ∈ bm.entries → ∀ s ∈ bs.elems,
        s.tape_no = t ∧ ∃ w, (s, w) ∈ self.overlaps.entries := by
  intro bm h
  simp only [automata.tape_overlaps.TapeOverlaps.group_states_by_tape,
    alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.BTreeMap.keys, Aeneas.Std.bind_ok] at h
  rw [group_states_by_tape_loop_eq (self.overlaps.entries.map (fun p => p.1))
    ({ keys := self.overlaps.entries.map (fun p => p.1) } : KeyIter)
    ({ entries := [] } : TapeMap) rfl] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact foldl_putState_sound self.overlaps.entries _ []
    (by intro t bs hmem; exact absurd hmem (by simp))
    (fun k hk => mem_map_fst hk)

/-! ## §3 `cartesian_product`: every element of a combo is in one of the lists -/

theorem mem_of_mem_append_singleton {T : Type _} {x : T} {l : List T} {y : T}
    (h : x ∈ l ++ [y]) : x ∈ l ∨ x = y := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

/-- **`cartesian_product_loop0_loop0_loop0`, soundness**: the extended combos add nothing but
the items. -/
theorem cpLoop0Loop0Loop0_sound {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (combo : alloc.vec.Vec T) (all : List (alloc.vec.Vec T))
    (hcombo : ∀ x ∈ combo.val, ∃ sv ∈ all, x ∈ sv.val)
    (items : List T) (it : core.slice.iter.Iter T) (hnext : remaining it = items) :
    (∀ x ∈ items, ∃ sv ∈ all, x ∈ sv.val) →
    ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec T)),
      (∀ c ∈ contents next_combos, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val) →
    ∀ v,
      automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0 inst it next_combos combo
        = Result.ok v →
      ∀ c ∈ contents v, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val := by
  induction items generalizing it with
  | nil =>
    intro hall next_combos hacc v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst] at hv
    obtain rfl : next_combos = v := by simpa using hv
    exact hacc
  | cons x rest ih =>
    intro hall next_combos hacc v hv
    obtain ⟨it', hst, hrem⟩ := sliceIter_next_cons it x rest hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    obtain ⟨combo', hclone', hv⟩ := bind_eq_ok hv
    have hcombo' : combo' = combo := by
      have h1 := AutomataBuilder.CloneSpecs.vec_clone_id inst hclone combo
      rw [h1] at hclone'
      exact (Result.ok_injective hclone').symm
    rw [hcombo'] at hv
    obtain ⟨t, ht, hv⟩ := bind_eq_ok hv
    obtain ⟨ext1, hpush, hv⟩ := bind_eq_ok hv
    obtain ⟨nc1, hpush2, hv⟩ := bind_eq_ok hv
    have ht' : t = x := (Result.ok_injective (by rw [hclone x] at ht; exact ht)).symm
    rw [ht'] at hpush
    have hval1 : ext1.val = combo.val ++ [x] :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
    have hval2 : nc1.val = next_combos.val ++ [ext1] :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush2
    refine ih it' hrem (fun y hy => hall y (List.mem_cons_of_mem x hy)) nc1 ?_ v hv
    intro c hc y hy
    rw [contents, hval2, List.map_append, List.map_cons, List.map_nil] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hacc c hc y hy
    · rw [List.mem_singleton] at hc
      subst hc
      rw [hval1] at hy
      rcases mem_of_mem_append_singleton hy with hy | hyx
      · exact hcombo y hy
      · rw [hyx]
        exact hall x List.mem_cons_self

/-- **`cartesian_product_loop0_loop0`, soundness**: every combo it builds is one of the walked
combos extended by one item of `sequence`. -/
theorem cpLoop0Loop0_sound {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (sequence : alloc.vec.Vec T) :
    ∀ (combos : List (alloc.vec.Vec T)) (it : core.slice.iter.Iter (alloc.vec.Vec T)),
      remaining it = combos →
      ∀ (all : List (alloc.vec.Vec T)), (∀ x ∈ sequence.val, ∃ sv ∈ all, x ∈ sv.val) →
      ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec T)),
        (∀ c ∈ contents next_combos, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val) →
        (∀ c ∈ combos, ∀ x ∈ c.val, ∃ sv ∈ all, x ∈ sv.val) →
        ∀ v,
          automata.multi_tape_builder.cartesian_product_loop0_loop0 inst it sequence next_combos
            = Result.ok v →
          ∀ c ∈ contents v, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val := by
  intro combos
  induction combos with
  | nil =>
    intro it hrem all hall next_combos hacc hcombos v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst] at hv
    obtain rfl : next_combos = v := by simpa using hv
    exact hacc
  | cons c cs ih =>
    intro it hrem all hall next_combos hacc hcombos v hv
    obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons it c cs hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    rw [show core.slice.Slice.iter (alloc.vec.Vec.deref sequence)
        = Result.ok { slice := alloc.vec.Vec.deref sequence, i := 0#usize } from rfl] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    obtain ⟨nc1, hloop, hv⟩ := bind_eq_ok hv
    refine ih it' hrem' all hall nc1 ?_ (fun c' hc' => hcombos c' (List.mem_cons_of_mem c hc')) v hv
    intro c' hc' y hy
    exact cpLoop0Loop0Loop0_sound inst hclone c all (hcombos c List.mem_cons_self)
      sequence.val
      ({ slice := alloc.vec.Vec.deref sequence, i := 0#usize } :
        core.slice.iter.Iter T)
      ((CompileTapesCombos.remaining_zero (alloc.vec.Vec.deref sequence)).trans
        (CompileTapesCombos.deref_val sequence))
      hall next_combos hacc nc1 hloop c' hc' y hy

/-- **`cartesian_product_loop0`, soundness**: the combos of the sequences' product have every
element in one of the sequences. -/
theorem cpLoop0_sound {T : Type _} (inst : core.clone.Clone T)
    (hclone : ∀ x, inst.clone x = Result.ok x) :
    ∀ (seqs : List (alloc.vec.Vec T)) (it : core.slice.iter.Iter (alloc.vec.Vec T)),
      remaining it = seqs →
      ∀ (all : List (alloc.vec.Vec T)), (∀ s ∈ seqs, ∀ x ∈ s.val, ∃ sv ∈ all, x ∈ sv.val) →
      ∀ (combos : alloc.vec.Vec (alloc.vec.Vec T)),
        (∀ c ∈ contents combos, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val) →
        ∀ v, automata.multi_tape_builder.cartesian_product_loop0 inst it combos = Result.ok v →
          ∀ c ∈ contents v, ∀ x ∈ c, ∃ sv ∈ all, x ∈ sv.val := by
  intro seqs
  induction seqs with
  | nil =>
    intro it hrem all hseq combos hacc v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst] at hv
    obtain rfl : combos = v := by simpa using hv
    exact hacc
  | cons sequence rest ih =>
    intro it hrem all hseq combos hacc v hv
    obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons it sequence rest hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    -- `usize_mul_ok` (the `Ok` premise supplies it)
    obtain ⟨i2, hmul, hv⟩ := bind_eq_ok hv
    rw [show core.slice.Slice.iter (alloc.vec.Vec.deref combos)
        = Result.ok { slice := alloc.vec.Vec.deref combos, i := 0#usize } from rfl] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    obtain ⟨nc1, hloop, hv⟩ := bind_eq_ok hv
    refine ih it' hrem' all (fun s hs => hseq s (List.mem_cons_of_mem sequence hs)) nc1 ?_ v hv
    intro c hc y hy
    exact cpLoop0Loop0_sound inst hclone sequence combos
      ({ slice := alloc.vec.Vec.deref combos, i := 0#usize } :
        core.slice.iter.Iter (alloc.vec.Vec T))
      ((CompileTapesCombos.remaining_zero (alloc.vec.Vec.deref combos)).trans
        (CompileTapesCombos.deref_val combos))
      all (fun x hx => hseq sequence List.mem_cons_self x hx)
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec T) i2)
      (by
        intro c hc
        rw [contents, vec_with_capacity_val, List.map_nil] at hc
        exact absurd hc (by simp))
      (fun c' hc' x hx => hacc c' (List.mem_map_of_mem hc') x hx) nc1 hloop c hc y hy

/-- **`cartesian_product`, soundness**: every element of every combo is an element of one of the
sequence vectors. -/
theorem cartesian_product_sound {T : Type _} (inst : core.clone.Clone T)
    (hclone : ∀ x, inst.clone x = Result.ok x) (sequences : Slice (alloc.vec.Vec T)) :
    ∀ v, automata.multi_tape_builder.cartesian_product inst sequences = Result.ok v →
      ∀ c ∈ contents v, ∀ x ∈ c, ∃ sv ∈ sequences.val, x ∈ sv.val := by
  intro v hv
  simp only [automata.multi_tape_builder.cartesian_product] at hv
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
  rw [show core.slice.Slice.iter sequences
      = Result.ok { slice := sequences, i := 0#usize } from rfl] at hv
  simp only [Aeneas.Std.bind_ok] at hv
  refine cpLoop0_sound inst hclone sequences.val _ (CompileTapesCombos.remaining_zero sequences)
    sequences.val (fun s hs x hx => ⟨s, hs, hx⟩) _ ?_ v hv
  intro c hc x hx
  simp only [contents, into_vec_singleton, vec_with_capacity_val, List.map_cons, List.map_nil,
    List.mem_singleton] at hc
  subst hc
  exact absurd hx (by simp)

/-! ## §3b Distinct tapes in a combo

`combo_to_group_keyNodup` (`InsertProductReachSpecs`) assumes a combo carries at most one state
per tape, i.e. its states' `tape_no`s are pairwise distinct.  That is what `build_tape_state_combos`
builds: `group_states_by_tape` keys its map by `tape_no` (so the keys are distinct, §2c below), and
`cartesian_product` picks one item from each per-tape list, so every combo's `tape_no`s are pairwise
distinct.  `TagsDistinct` states this directly, and the loop lemmas below carry it through the
three nested cartesian-product loops. -/

/-- A combo's states have pairwise distinct tape numbers. -/
def TagsDistinct (c : List MTS) : Prop :=
  (c.map (fun s => s.tape_no)).Nodup

theorem tagsDistinct_append_single {c : List MTS} {x : MTS}
    (hc : TagsDistinct c) (hx : x.tape_no ∉ c.map (fun s => s.tape_no)) :
    TagsDistinct (c ++ [x]) := by
  unfold TagsDistinct at *
  rw [List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨hc, by simp, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact fun hab => hx (hab ▸ ha)

/-- A `Nodup` list of tags separates any two members of the list with equal tags. -/
theorem nodup_map_eq_of_mem {T U : Type _} {f : T → U} {l : List T}
    (h : (l.map f).Nodup) {x y : T} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) :
    x = y := by
  induction l with
  | nil => exact absurd hx (by simp)
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, hnd⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨y, hy', hxy.symm⟩) hnot
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (List.mem_map.mpr ⟨x, hx', hxy⟩) hnot
      · exact ih hnd hx' hy'

/-- **`cartesian_product_loop0_loop0_loop0` keeps distinct tapes** while extending one `combo` by
items all of tape `t0` (and propagates any element predicate `Q`). -/
theorem cpLoop0Loop0Loop0_tags
    (inst : core.clone.Clone MTS) (hclone : ∀ x, inst.clone x = Result.ok x)
    (combo : alloc.vec.Vec MTS) (t0 : Std.U16) (Q : MTS → Prop)
    (hcombo : TagsDistinct combo.val)
    (hdisj : ∀ y ∈ combo.val, y.tape_no ≠ t0)
    (hQcombo : ∀ y ∈ combo.val, Q y) :
    ∀ (items : List MTS) (it : core.slice.iter.Iter MTS), remaining it = items →
      (∀ x ∈ items, x.tape_no = t0) →
      (∀ x ∈ items, Q x) →
      ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec MTS)),
        (∀ c ∈ contents next_combos, TagsDistinct c) →
        (∀ c ∈ contents next_combos, ∀ y ∈ c, Q y) →
        ∀ v,
          automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0 inst it next_combos combo
            = Result.ok v →
          ∀ c ∈ contents v, TagsDistinct c ∧ ∀ y ∈ c, Q y := by
  intro items
  induction items with
  | nil =>
    intro it hnext hitems hQitems next_combos hacc hQacc v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst] at hv
    obtain rfl : next_combos = v := by simpa using hv
    intro c hc
    exact ⟨hacc c hc, hQacc c hc⟩
  | cons x rest ih =>
    intro it hnext hitems hQitems next_combos hacc hQacc v hv
    obtain ⟨it', hst, hrem⟩ := sliceIter_next_cons it x rest hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    obtain ⟨combo', hclone', hv⟩ := bind_eq_ok hv
    have hcombo' : combo' = combo := by
      have h1 := AutomataBuilder.CloneSpecs.vec_clone_id inst hclone combo
      rw [h1] at hclone'
      exact (Result.ok_injective hclone').symm
    rw [hcombo'] at hv
    obtain ⟨t, ht, hv⟩ := bind_eq_ok hv
    obtain ⟨ext1, hpush, hv⟩ := bind_eq_ok hv
    obtain ⟨nc1, hpush2, hv⟩ := bind_eq_ok hv
    have htx : t = x := (Result.ok_injective (by rw [hclone x] at ht; exact ht)).symm
    rw [htx] at hpush
    have hval1 : ext1.val = combo.val ++ [x] :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
    have hval2 : nc1.val = next_combos.val ++ [ext1] :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush2
    have hxt0 : x.tape_no = t0 := hitems x List.mem_cons_self
    have hxnot : x.tape_no ∉ combo.val.map (fun s => s.tape_no) := by
      intro hm
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      exact hdisj y hy (hyx.trans hxt0)
    have hcombo1 : TagsDistinct ext1.val := by
      rw [hval1]; exact tagsDistinct_append_single hcombo hxnot
    have hQcombo1 : ∀ y ∈ ext1.val, Q y := by
      intro y hy
      rw [hval1] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hQcombo y hy
      · rw [List.mem_singleton] at hy
        rw [hy]
        exact hQitems x List.mem_cons_self
    have hacc1 : ∀ c ∈ contents nc1, TagsDistinct c := by
      intro c hc
      rw [contents, hval2, List.map_append, List.map_cons, List.map_nil] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc
      · rw [List.mem_singleton] at hc
        subst hc
        exact hcombo1
    have hQacc1 : ∀ c ∈ contents nc1, ∀ y ∈ c, Q y := by
      intro c hc y hy
      rw [contents, hval2, List.map_append, List.map_cons, List.map_nil] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hQacc c hc y hy
      · rw [List.mem_singleton] at hc
        subst hc
        exact hQcombo1 y hy
    exact ih it' hrem (fun y hy => hitems y (List.mem_cons_of_mem x hy))
      (fun y hy => hQitems y (List.mem_cons_of_mem x hy)) nc1 hacc1 hQacc1 v hv

/-- **`cartesian_product_loop0_loop0` keeps distinct tapes** while extending every combo of
`combos` by items all of tape `t0` (with `Q` propagated). -/
theorem cpLoop0Loop0_tags
    (inst : core.clone.Clone MTS) (hclone : ∀ x, inst.clone x = Result.ok x)
    (sequence : alloc.vec.Vec MTS) (t0 : Std.U16) (Q : MTS → Prop)
    (hseq : ∀ x ∈ sequence.val, x.tape_no = t0)
    (hQseq : ∀ x ∈ sequence.val, Q x) :
    ∀ (combos : List (alloc.vec.Vec MTS)) (it : core.slice.iter.Iter (alloc.vec.Vec MTS)),
      remaining it = combos →
      (∀ c ∈ combos, TagsDistinct c.val) →
      (∀ c ∈ combos, ∀ y ∈ c.val, y.tape_no ≠ t0) →
      (∀ c ∈ combos, ∀ y ∈ c.val, Q y) →
      ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec MTS)),
        (∀ c ∈ contents next_combos, TagsDistinct c) →
        (∀ c ∈ contents next_combos, ∀ y ∈ c, Q y) →
        ∀ v,
          automata.multi_tape_builder.cartesian_product_loop0_loop0 inst it sequence next_combos
            = Result.ok v →
          ∀ c ∈ contents v, TagsDistinct c ∧ ∀ y ∈ c, Q y := by
  intro combos
  induction combos with
  | nil =>
    intro it hrem hcombos hdisj hQcombos next_combos hacc hQacc v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst] at hv
    obtain rfl : next_combos = v := by simpa using hv
    intro c hc
    exact ⟨hacc c hc, hQacc c hc⟩
  | cons c cs ih =>
    intro it hrem hcombos hdisj hQcombos next_combos hacc hQacc v hv
    obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons it c cs hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    rw [show core.slice.Slice.iter (alloc.vec.Vec.deref sequence)
        = Result.ok { slice := alloc.vec.Vec.deref sequence, i := 0#usize } from rfl] at hv
    simp only [Aeneas.Std.bind_ok] at hv
    obtain ⟨nc1, hloop, hv⟩ := bind_eq_ok hv
    have hnc1 := cpLoop0Loop0Loop0_tags inst hclone c t0 Q
      (hcombos c List.mem_cons_self) (hdisj c List.mem_cons_self) (hQcombos c List.mem_cons_self)
      sequence.val
      ({ slice := alloc.vec.Vec.deref sequence, i := 0#usize } :
        core.slice.iter.Iter MTS)
      ((CompileTapesCombos.remaining_zero (alloc.vec.Vec.deref sequence)).trans
        (CompileTapesCombos.deref_val sequence))
      hseq hQseq next_combos hacc hQacc nc1 hloop
    refine ih it' hrem' (fun c' hc' => hcombos c' (List.mem_cons_of_mem c hc'))
      (fun c' hc' => hdisj c' (List.mem_cons_of_mem c hc'))
      (fun c' hc' => hQcombos c' (List.mem_cons_of_mem c hc')) nc1
      (fun c' hc' => (hnc1 c' hc').1) (fun c' hc' y hy => (hnc1 c' hc').2 y hy) v hv

/-- **`cartesian_product_loop0` keeps distinct tapes.**  The `tags` list labels the remaining
sequences: each sequence's items all sit at its tag, and the tags are `Nodup`.  Combos already
built avoid the remaining tags. -/
theorem cpLoop0_tags
    (inst : core.clone.Clone MTS) (hclone : ∀ x, inst.clone x = Result.ok x) :
    ∀ (seqs : List (alloc.vec.Vec MTS)) (tags : List Std.U16),
      tags.length = seqs.length →
      tags.Nodup →
      (∀ i (hi : i < seqs.length), ∀ x ∈ (seqs.get ⟨i, hi⟩).val,
        x.tape_no = tags.getD i 0#u16) →
      ∀ (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
        (it : core.slice.iter.Iter (alloc.vec.Vec MTS)),
        remaining it = seqs →
        (∀ c ∈ contents combos, TagsDistinct c) →
        (∀ c ∈ contents combos, ∀ y ∈ c, y.tape_no ∉ tags) →
        ∀ v,
          automata.multi_tape_builder.cartesian_product_loop0 inst it combos = Result.ok v →
          ∀ c ∈ contents v, TagsDistinct c := by
  intro seqs
  induction seqs with
  | nil =>
    intro tags hlen hnodup htag combos it hrem hcombos hdisj v hv
    obtain ⟨it', hst⟩ := sliceIter_next_nil it hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst] at hv
    obtain rfl : combos = v := by simpa using hv
    exact hcombos
  | cons sequence rest ih =>
    intro tags hlen hnodup htag combos it hrem hcombos hdisj v hv
    cases tags with
    | nil => simp at hlen
    | cons t0 tags' =>
      have hlen' : tags'.length = rest.length := by simpa using hlen
      have hnodup' : tags'.Nodup := (List.nodup_cons.mp hnodup).2
      have ht0n : t0 ∉ tags' := (List.nodup_cons.mp hnodup).1
      have hseq0 : ∀ x ∈ sequence.val, x.tape_no = t0 := by
        intro x hx
        have hh := htag 0 (by simp) x (by simpa using hx)
        simpa using hh
      have htag' : ∀ i (hi : i < rest.length), ∀ x ∈ (rest.get ⟨i, hi⟩).val,
          x.tape_no = tags'.getD i 0#u16 := by
        intro i hi x hx
        have hh := htag (i + 1) (by simp [hi]) x (by simpa using hx)
        simpa using hh
      obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons it sequence rest hrem
      rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst] at hv
      simp only [Aeneas.Std.bind_ok] at hv
      obtain ⟨i2, hmul, hv⟩ := bind_eq_ok hv
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref combos)
          = Result.ok { slice := alloc.vec.Vec.deref combos, i := 0#usize } from rfl] at hv
      simp only [Aeneas.Std.bind_ok] at hv
      obtain ⟨nc1, hloop, hv⟩ := bind_eq_ok hv
      have hcombosList : ∀ c ∈ combos.val, TagsDistinct c.val := by
        intro c hc
        exact hcombos c (List.mem_map_of_mem hc)
      have hdisj0 : ∀ c ∈ combos.val, ∀ y ∈ c.val, y.tape_no ≠ t0 := by
        intro c hc y hy hyt
        exact hdisj c (List.mem_map_of_mem hc) y hy
          (by rw [hyt]; exact List.mem_cons_self)
      have hQdisj : ∀ c ∈ combos.val, ∀ y ∈ c.val, y.tape_no ∉ tags' := by
        intro c hc y hy hy'
        exact hdisj c (List.mem_map_of_mem hc) y hy (List.mem_cons_of_mem t0 hy')
      have hQseq0 : ∀ x ∈ sequence.val, x.tape_no ∉ tags' := by
        intro x hx hx'
        exact ht0n (by rw [← hseq0 x hx]; exact hx')
      have hnc1 := cpLoop0Loop0_tags inst hclone sequence t0
        (fun y : MTS => y.tape_no ∉ tags') hseq0 hQseq0
        combos
        ({ slice := alloc.vec.Vec.deref combos, i := 0#usize } :
          core.slice.iter.Iter (alloc.vec.Vec MTS))
        ((CompileTapesCombos.remaining_zero (alloc.vec.Vec.deref combos)).trans
          (CompileTapesCombos.deref_val combos))
        hcombosList hdisj0 hQdisj
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec MTS) i2)
        (by
          intro c hc
          rw [contents, vec_with_capacity_val, List.map_nil] at hc
          exact absurd hc (by simp))
        (by
          intro c hc
          rw [contents, vec_with_capacity_val, List.map_nil] at hc
          exact absurd hc (by simp))
        nc1 hloop
      refine ih tags' hlen' hnodup' htag' nc1 it' hrem'
        (fun c hc => (hnc1 c hc).1)
        (fun c hc y hy => (hnc1 c hc).2 y hy) v hv

/-- **`cartesian_product` keeps distinct tapes**: if the sequence list is tagged by `Nodup`
tape numbers which are each sequence's elements' `tape_no`, then every combo it returns has
pairwise distinct tape numbers. -/
theorem cartesian_product_tags
    (inst : core.clone.Clone MTS) (hclone : ∀ x, inst.clone x = Result.ok x)
    (sequences : Slice (alloc.vec.Vec MTS)) (tags : List Std.U16)
    (hlen : tags.length = sequences.val.length) (hnodup : tags.Nodup)
    (htag : ∀ i (hi : i < sequences.val.length),
      ∀ x ∈ (sequences.val.get ⟨i, hi⟩).val, x.tape_no = tags.getD i 0#u16) :
    ∀ v, automata.multi_tape_builder.cartesian_product inst sequences = Result.ok v →
      ∀ c ∈ contents v, TagsDistinct c := by
  intro v hv
  simp only [automata.multi_tape_builder.cartesian_product] at hv
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
  rw [show core.slice.Slice.iter sequences
      = Result.ok { slice := sequences, i := 0#usize } from rfl] at hv
  simp only [Aeneas.Std.bind_ok] at hv
  refine cpLoop0_tags inst hclone sequences.val tags hlen hnodup htag _ _ ?_ ?_ ?_ v hv
  · exact (CompileTapesCombos.remaining_zero sequences)
  · intro c hc
    simp only [contents, into_vec_singleton, vec_with_capacity_val, List.map_cons, List.map_nil,
      List.mem_singleton] at hc
    subst hc
    simp [TagsDistinct]
  · intro c hc y hy
    simp only [contents, into_vec_singleton, vec_with_capacity_val, List.map_cons, List.map_nil,
      List.mem_singleton] at hc
    subst hc
    simp at hy

/-! ### §3c The per-tape map's keys are distinct -/

theorem entryIndexBy_some_getElem? {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {p : V × Nat}, entryIndexBy eq k es = some p →
      (es.map (fun q => q.1))[p.2]? = some k := by
  intro es
  induction es with
  | nil => intro p h; cases h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro p h
    simp only [entryIndexBy] at h
    by_cases hc : eq k k' = true
    · rw [if_pos hc] at h
      have hk : k = k' := (heq k k').mp hc
      have hp : p = (v', 0) := by simpa using h.symm
      rw [hp, hk]
      rfl
    · rw [if_neg hc] at h
      cases hrec : entryIndexBy eq k rest with
      | none => rw [hrec] at h; cases h
      | some q =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hp : p = (q.1, q.2 + 1) := by simpa using h.symm
        rw [hp]
        simpa using ih hrec

theorem entryIndexBy_none_absent {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)}, entryIndexBy eq k es = none → ∀ p ∈ es, p.1 ≠ k := by
  intro es
  induction es with
  | nil => intro _ p hp; exact absurd hp (by simp)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h p hp
    simp only [entryIndexBy] at h
    by_cases hc : eq k k' = true
    · rw [if_pos hc] at h
      cases h
    · rw [if_neg hc] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact fun hkk => hc ((heq k k').mpr hkk.symm)
      · refine ih ?_ p hp'
        cases hrec : entryIndexBy eq k rest with
        | none => rfl
        | some q => rw [hrec] at h; cases h

theorem map_set_eq {α β : Type _} (f : α → β) :
    ∀ (l : List α) (i : Nat) (a : α), (l.set i a).map f = (l.map f).set i (f a) := by
  intro l
  induction l with
  | nil => intro i a; cases i <;> rfl
  | cons b bs ih =>
    intro i a
    cases i with
    | zero => rfl
    | succ j => simp [List.set_cons_succ, ih]

theorem set_eq_self_of_getElem? {α : Type _} :
    ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → l.set i a = l := by
  intro l
  induction l with
  | nil => intro i a h; cases h
  | cons b bs ih =>
    intro i a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [h]
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ, List.set_cons_succ] at h ⊢
      rw [ih h]

/-- `putState` keeps the tape keys distinct. -/
theorem putState_keysNodup (es : List (Std.U16 × StateSet)) (k : MTS)
    (h : (es.map (fun p => p.1)).Nodup) :
    ((putState es k).map (fun p => p.1)).Nodup := by
  unfold putState
  cases he : entryIndexBy eqU16 k.tape_no es with
  | none =>
    dsimp only
    have hne : ∀ p ∈ es, p.1 ≠ k.tape_no :=
      entryIndexBy_none_absent eqU16 AutomataBuilder.WhitelistContentSpecs.eqU16_true_iff
        k.tape_no he
    rw [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    intro hab
    obtain ⟨p, hp, hp1⟩ := List.mem_map.mp ha
    exact hne p hp (hp1.trans hab)
  | some p =>
    obtain ⟨bs0, i⟩ := p
    dsimp only
    have hget := entryIndexBy_some_getElem? eqU16
      AutomataBuilder.WhitelistContentSpecs.eqU16_true_iff k.tape_no he
    have hset : ((es.set i (k.tape_no, { elems := (AutomataBuilder.BTreeEntrySpecs.setInsertBy
        AutomataBuilder.KeyEqSpecs.mtStateBEq k bs0.elems).2 })).map (fun q => q.1))
        = (es.map (fun q => q.1)) := by
      rw [map_set_eq (fun q : Std.U16 × StateSet => q.1)]
      exact set_eq_self_of_getElem? hget
    rw [hset]
    exact h

/-- The `putState` fold keeps the tape keys distinct. -/
theorem foldl_putState_keysNodup :
    ∀ (l : List MTS) (es : List (Std.U16 × StateSet)),
      (es.map (fun p => p.1)).Nodup →
      ((l.foldl putState es).map (fun p => p.1)).Nodup := by
  intro l
  induction l with
  | nil => intro es h; simpa using h
  | cons k rest ih =>
    intro es h
    rw [List.foldl_cons]
    exact ih (putState es k) (putState_keysNodup es k h)

/-- **`group_states_by_tape`'s map has distinct tape keys.** -/
theorem group_states_by_tape_keysNodup (self : automata.tape_overlaps.TapeOverlaps) :
    ∀ (bm : TapeMap),
      automata.tape_overlaps.TapeOverlaps.group_states_by_tape self = Result.ok bm →
      (bm.entries.map (fun p => p.1)).Nodup := by
  intro bm h
  simp only [automata.tape_overlaps.TapeOverlaps.group_states_by_tape,
    alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.BTreeMap.keys, Aeneas.Std.bind_ok] at h
  rw [group_states_by_tape_loop_eq (self.overlaps.entries.map (fun p => p.1))
    ({ keys := self.overlaps.entries.map (fun p => p.1) } : KeyIter)
    ({ entries := [] } : TapeMap) rfl] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact foldl_putState_keysNodup (self.overlaps.entries.map (fun p => p.1)) []
    (by simp)

/-! ## §4 The headlines -/

/-- **`build_tape_state_combos` adds no new state**: every state of every combo is a key of the
overlap relation. -/
theorem build_tape_state_combos_sound
    (overlaps : automata.tape_overlaps.TapeOverlaps) :
    ∀ (combos : alloc.vec.Vec (alloc.vec.Vec MTS)),
      automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
        = Result.ok combos →
      ∀ c ∈ CombosOf (alloc.vec.Vec.deref combos), ∀ s ∈ c,
        ∃ w, (s, w) ∈ overlaps.overlaps.entries := by
  intro combos h
  simp only [automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos] at h
  obtain ⟨bm, hbm, h⟩ := bind_eq_ok h
  simp only [alloc.collections.btree.map.BTreeMap.into_values,
    core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok] at h
  obtain ⟨states, hstates, h⟩ := bind_eq_ok h
  have hval := collect_map_intoValues_val
    automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure.Insts.CoreOpsFunctionFnMutTupleBTreeSetMultiTapeStateGlobalVecMultiTapeState
    (fun bs : StateSet => bs.elems) () (stateCombosClosure_call_mut ()) bm states hstates
  have hsound := cartesian_product_sound
    automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
    AutomataBuilder.CloneSpecs.multiTapeState_clone_id (alloc.vec.Vec.deref states) combos h
  intro c hc s hs
  have hc' : c ∈ contents combos := by
    simpa only [CombosOf, contents, CompileTapesCombos.deref_val] using hc
  obtain ⟨sv, hsv, hxs⟩ := hsound c hc' s hs
  rw [CompileTapesCombos.deref_val] at hsv
  have hmem : sv.val ∈ (bm.entries.map (fun p => p.2)).map (fun bs => bs.elems) := by
    rw [← hval]
    exact List.mem_map_of_mem hsv
  obtain ⟨bs, hbs, hsvval⟩ := List.mem_map.mp hmem
  obtain ⟨p, hp, hps⟩ := List.mem_map.mp hbs
  rw [← hps] at hsvval
  exact (group_states_by_tape_sound overlaps bm hbm p.1 p.2 hp s
    (by rw [hsvval]; exact hxs)).2

/-- **Every combo `build_tape_state_combos` builds has one state per tape**: its states'
`tape_no`s are pairwise distinct.  This is the hypothesis `combo_to_group_keyNodup`
(`InsertProductReachSpecs`) asks for. -/
theorem build_tape_state_combos_distinct_tape
    (overlaps : automata.tape_overlaps.TapeOverlaps) :
    ∀ (combos : alloc.vec.Vec (alloc.vec.Vec MTS)),
      automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
        = Result.ok combos →
      ∀ c ∈ CombosOf (alloc.vec.Vec.deref combos), TagsDistinct c := by
  intro combos h
  simp only [automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos] at h
  obtain ⟨bm, hbm, h⟩ := bind_eq_ok h
  simp only [alloc.collections.btree.map.BTreeMap.into_values,
    core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok] at h
  obtain ⟨states, hstates, h⟩ := bind_eq_ok h
  have hval := collect_map_intoValues_val
    automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos.closure.Insts.CoreOpsFunctionFnMutTupleBTreeSetMultiTapeStateGlobalVecMultiTapeState
    (fun bs : StateSet => bs.elems) () (stateCombosClosure_call_mut ()) bm states hstates
  have hval' : (alloc.vec.Vec.deref states).val.map (fun x => x.val)
      = bm.entries.map (fun p => p.2.elems) := by
    rw [CompileTapesCombos.deref_val]
    calc states.val.map (fun x => x.val)
        = (bm.entries.map (fun p => p.2)).map (fun bs => bs.elems) := hval
      _ = bm.entries.map (fun p => p.2.elems) := by
        rw [List.map_map]; rfl
  have hlenStates : (alloc.vec.Vec.deref states).val.length = bm.entries.length := by
    have hl := congrArg List.length hval'
    simp only [List.length_map] at hl
    simpa only [CompileTapesCombos.deref_val] using hl
  have hnodup : (bm.entries.map (fun p => p.1)).Nodup :=
    group_states_by_tape_keysNodup overlaps bm hbm
  have hlen : (bm.entries.map (fun p => p.1)).length
      = (alloc.vec.Vec.deref states).val.length := by
    rw [List.length_map]
    exact hlenStates.symm
  have htag : ∀ i (hi : i < (alloc.vec.Vec.deref states).val.length),
      ∀ x ∈ ((alloc.vec.Vec.deref states).val.get ⟨i, hi⟩).val,
        x.tape_no = (bm.entries.map (fun p => p.1)).getD i 0#u16 := by
    intro i hi x hx
    have hi' : i < bm.entries.length := by rw [← hlenStates]; exact hi
    have hgetval : ((alloc.vec.Vec.deref states).val.get ⟨i, hi⟩).val
        = (bm.entries.get ⟨i, hi'⟩).2.elems := by
      have hcong := congrArg (fun l => l[i]?) hval'
      simp only [List.getElem?_map] at hcong
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hcong
      simp only [Option.map_some, Option.some.injEq] at hcong
      exact hcong
    have hxmem : x ∈ (bm.entries.get ⟨i, hi'⟩).2.elems := by
      rw [← hgetval]; exact hx
    have hmem : bm.entries.get ⟨i, hi'⟩ ∈ bm.entries := List.getElem_mem hi'
    have hsnd := (group_states_by_tape_sound overlaps bm hbm
      (bm.entries.get ⟨i, hi'⟩).1 (bm.entries.get ⟨i, hi'⟩).2 hmem x hxmem).1
    have htagget : (bm.entries.map (fun p => p.1)).getD i 0#u16
        = (bm.entries.get ⟨i, hi'⟩).1 := by
      have hidx : i < (bm.entries.map (fun p => p.1)).length := by rwa [List.length_map]
      rw [← List.getElem_eq_getD (l := bm.entries.map (fun p => p.1)) (i := i)
        (h := hidx) (0#u16 : Std.U16)]
      simp only [List.getElem_map]
      rfl
    rw [htagget]
    exact hsnd
  have hres := cartesian_product_tags
    automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
    AutomataBuilder.CloneSpecs.multiTapeState_clone_id
    (alloc.vec.Vec.deref states) (bm.entries.map (fun p => p.1)) hlen hnodup htag combos h
  intro c hc
  exact hres c (by simpa only [CombosOf, contents, CompileTapesCombos.deref_val] using hc)

/-- The same at the element level: two states of a combo with the same tape number are equal. -/
theorem build_tape_state_combos_one_per_tape
    (overlaps : automata.tape_overlaps.TapeOverlaps) :
    ∀ (combos : alloc.vec.Vec (alloc.vec.Vec MTS)),
      automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
        = Result.ok combos →
      ∀ c ∈ CombosOf (alloc.vec.Vec.deref combos), ∀ s1 ∈ c, ∀ s2 ∈ c,
        s1.tape_no = s2.tape_no → s1 = s2 := by
  intro combos h c hc s1 hs1 s2 hs2 htn
  exact nodup_map_eq_of_mem (build_tape_state_combos_distinct_tape overlaps combos h c hc)
    hs1 hs2 htn

/-- **`hcc` from the overlap relation's `entries`.**  Every key of `overlaps.overlaps` that is a
write of the query's table `pw` makes every state of every combo one. -/
theorem combosCovered_of_entriesCovered
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pw : WriteMap)
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (hkeys : ∀ (k : MTS) (w : OvVal),
      (k, w) ∈ overlaps.overlaps.entries → Covered pw (k.tape_no, k.tape_cell_state)) :
    CombosCovered pw (CombosOf (alloc.vec.Vec.deref combos)) := by
  intro combo hcombo s hs
  obtain ⟨w, hw⟩ := build_tape_state_combos_sound overlaps combos h combo hcombo s hs
  exact hkeys s w hw

end

end AutomataBuilder.TapeStateCombosSpecs
