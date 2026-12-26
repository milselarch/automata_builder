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
