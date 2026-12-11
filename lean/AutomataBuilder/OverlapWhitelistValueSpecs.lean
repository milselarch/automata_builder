/-
`create_whitelist_for_offset`'s **whitelist value**: what the `MultiTapeStatesMap` it returns
actually contains.

`OverlapWhitelistTotalSpecs` pins the *relation* the function hands back (`Good`/`RowFun`) and
`OverlapWhitelistChainSpecs` composes the chain's `StatesClosed`; neither says anything about the
first component — the `MultiTapeStatesMap` that `compile_tapes` threads into the combo closure as
the per-offset requirement map (it *prunes* the enumeration, `build_offset_group_choices`).

The value is exactly the offset-`offset` targets of the relation:

```
c ∈ cellStates whitelist tn  ↔  ∃ src tgt, src is a row of r, Triple r src tgt offset,
                                            tn = tgt.tape_no ∧ c = tgt.tape_cell_state
```

because the loop (`loop0`) `touch`es `(source_state, offset)`, walks the slot's set (`loop0_loop0`)
and `MultiTapeStatesMap::insert`s `(t.tape_no, t.tape_cell_state)` for every member `t`.  The
`touch`'s write-back is the identity on triples (`touchBack_triple_idem`), so the content is
stated about the *input* relation — the returned relation differs only by the empty slots `touch`
creates.

| lemma | content |
|---|---|
| `insert_mem` | `MultiTapeStatesMap::insert`'s content (`WhitelistContentSpecs` §3, at the value) |
| `loop0_loop0_mem` | the `BTreeSet::Iter` walk inserts exactly the iterated states |
| `loop0_mem` | the source-state walk inserts the targets of the offset slots |
| **`create_whitelist_for_offset_mem`** | the composite: the whitelist is the offset-`offset` target table |
| `mem_cellStates_of` / `exists_triple_of_mem_cellStates` | the two directions, as call-site forms |
-/
import AutomataBuilder.OverlapWhitelistTotalSpecs
import AutomataBuilder.WhitelistContentSpecs
import AutomataBuilder.TapeOverlapsTripleInsertSpecs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)

namespace AutomataBuilder.OverlapWhitelistValueSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev STMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev SetIter := alloc.collections.btree.set.Iter MTState
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev StKeysT := alloc.collections.btree.map.Keys MTState OffMap
abbrev StKeysInst :=
  alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTState OffMap
abbrev WLClosure := automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset.closure
abbrev WLInst :=
  automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev WLMapT := core.iter.adapters.map.Map StKeysT WLClosure
noncomputable abbrev WLMapInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := StKeysT) (F := WLClosure) (B := MTState) (Clause0_Item := MTState) StKeysInst WLInst

/-! ## §1 One `insert` -/

/-- **The content of one `MultiTapeStatesMap::insert`**, as the code computes it. -/
theorem insert_mem (m : STMap) (tn : Std.U16) (c : Std.U32) :
    ∀ (tn' : Std.U16) (v : Std.U32),
      v ∈ cellStates (AutomataBuilder.TransitionProductSpecs.insertStates m tn c) tn' ↔
        v ∈ cellStates m tn' ∨ (tn' = tn ∧ v = c) :=
  fun tn' v =>
    AutomataBuilder.WhitelistContentSpecs.mem_cellStates_insertStates_iff m tn tn' c v

/-! ## §2 The `BTreeSet::Iter` walk (one source state's target set) -/

/-- **`create_whitelist_for_offset_loop0_loop0` inserts exactly the iterated states.** -/
theorem loop0_loop0_mem :
    ∀ (l : List MTState) (iter : SetIter), iter.elems = l →
      ∀ (whitelist : STMap),
        ∃ w : STMap,
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0 iter
            whitelist = Result.ok w ∧
          ∀ (tn : Std.U16) (c : Std.U32),
            c ∈ cellStates w tn ↔ c ∈ cellStates whitelist tn ∨
              ∃ t : MTState, t ∈ l ∧ tn = t.tape_no ∧ c = t.tape_cell_state := by
  intro l
  induction l with
  | nil =>
    intro iter hiter whitelist
    refine ⟨whitelist, ?_, ?_⟩
    · rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0.eq_1,
        AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    · intro tn c
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨t, ht, -⟩)
        · exact h
        · exact absurd ht (by simp)
  | cons x tl ih =>
    intro iter hiter whitelist
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    let w1 : STMap :=
      AutomataBuilder.TransitionProductSpecs.insertStates whitelist x.tape_no x.tape_cell_state
    have hins :
        automata.tape_overlaps.MultiTapeStatesMap.insert whitelist x.tape_no x.tape_cell_state
          = Result.ok w1 :=
      AutomataBuilder.TransitionProductSpecs.insertStates_eq whitelist x.tape_no
        x.tape_cell_state
    obtain ⟨w2, hrec, hmem⟩ := ih it1 hiter1 w1
    refine ⟨w2, ?_, ?_⟩
    · rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0.eq_1,
        hnext]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [hins]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact hrec
    · intro tn c
      rw [hmem tn c]
      have hstep : c ∈ cellStates w1 tn ↔
          c ∈ cellStates whitelist tn ∨ (tn = x.tape_no ∧ c = x.tape_cell_state) :=
        insert_mem whitelist x.tape_no x.tape_cell_state tn c
      rw [hstep]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | ⟨t, ht, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h1, h2⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h3, h4⟩
      · rintro (h | ⟨t, ht, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl (Or.inr ⟨h3, h4⟩)
          · exact Or.inr ⟨t, ht', h3, h4⟩

/-! ## §3 The source-state walk -/

/-- **`create_whitelist_for_offset_loop0` inserts the targets of the offset slots.**  The
`touch`'s write-back leaves the triples alone (`touchBack_triple_idem`), so the statement is about
the relation the loop started from. -/
theorem loop0_mem :
    ∀ (l : List MTState) (iter : IV), iter.val = l →
      ∀ (self : TO) (offset : Std.I64) (whitelist : STMap),
        ∃ (w : STMap) (self' : TO),
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 iter self offset
            whitelist = Result.ok (w, self') ∧
          ∀ (tn : Std.U16) (c : Std.U32),
            c ∈ cellStates w tn ↔ c ∈ cellStates whitelist tn ∨
              ∃ (src tgt : MTState), src ∈ l ∧ Triple self src tgt offset ∧
                tn = tgt.tape_no ∧ c = tgt.tape_cell_state := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self offset whitelist
    refine ⟨whitelist, self, ?_, ?_⟩
    · rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1,
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    · intro tn c
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨src, tgt, hsrc, -⟩)
        · exact h
        · exact absurd hsrc (by simp)
  | cons x tl ih =>
    intro iter hiter self offset whitelist
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    obtain ⟨bs, tb, htouch⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok self x offset
    obtain ⟨w1, hloop1, hmem1⟩ :=
      loop0_loop0_mem bs.elems { elems := bs.elems } rfl whitelist
    obtain ⟨w2, self2, hrec, hmem2⟩ := ih it1 hval (tb bs) offset w1
    have hidem : ∀ (s y : MTState) (o : Std.I64),
        Triple (tb bs) s y o ↔ Triple self s y o :=
      fun s y o =>
        AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self x offset bs tb
          htouch s y o
    refine ⟨w2, self2, ?_, ?_⟩
    · rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1, hnext]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [htouch]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [show alloc.collections.btree.set.BTreeSet.iter
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs
          = Result.ok ({ elems := bs.elems } : SetIter) from rfl]
      simp only [Aeneas.Std.bind_ok]
      rw [hloop1]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact hrec
    · intro tn c
      rw [hmem2 tn c]
      have hconv : (∃ (src tgt : MTState), src ∈ tl ∧ Triple (tb bs) src tgt offset ∧
            tn = tgt.tape_no ∧ c = tgt.tape_cell_state) ↔
          (∃ (src tgt : MTState), src ∈ tl ∧ Triple self src tgt offset ∧
            tn = tgt.tape_no ∧ c = tgt.tape_cell_state) := by
        constructor
        · rintro ⟨src, tgt, h1, h2, h3, h4⟩
          exact ⟨src, tgt, h1, (hidem src tgt offset).mp h2, h3, h4⟩
        · rintro ⟨src, tgt, h1, h2, h3, h4⟩
          exact ⟨src, tgt, h1, (hidem src tgt offset).mpr h2, h3, h4⟩
      rw [hconv]
      have hstep : c ∈ cellStates w1 tn ↔
          c ∈ cellStates whitelist tn ∨
            ∃ t : MTState, t ∈ bs.elems ∧ tn = t.tape_no ∧ c = t.tape_cell_state :=
        hmem1 tn c
      rw [hstep]
      have hslot : ∀ t : MTState, t ∈ bs.elems ↔ Triple self x t offset :=
        fun t =>
          (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff self x offset bs tb
            htouch t).symm
      constructor
      · rintro ((h | ⟨t, ht, h1, h2⟩) | ⟨src, tgt, hsrc, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, t, List.mem_cons_self, (hslot t).mp ht, h1, h2⟩
        · exact Or.inr ⟨src, tgt, List.mem_cons_of_mem _ hsrc, h2, h3, h4⟩
      · rintro (h | ⟨src, tgt, hsrc, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hsrc with rfl | hsrc'
          · exact Or.inl (Or.inr ⟨tgt, (hslot tgt).mpr h2, h3, h4⟩)
          · exact Or.inr ⟨src, tgt, hsrc', h2, h3, h4⟩

/-! ## §4 The whole function -/

/-- **`create_whitelist_for_offset`'s whitelist is the offset-`offset` target table.** -/
theorem create_whitelist_for_offset_mem (self : TO) (offset : Std.I64)
    (hbound : self.overlaps.entries.length ≤ Std.Usize.max) :
    ∃ (whitelist : STMap) (w : TO),
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
        = Result.ok (whitelist, w) ∧
      ∀ (tn : Std.U16) (c : Std.U32),
        c ∈ cellStates whitelist tn ↔
          ∃ (src : MTState) (om : OffMap) (tgt : MTState),
            (src, om) ∈ self.overlaps.entries ∧ Triple self src tgt offset ∧
              tn = tgt.tape_no ∧ c = tgt.tape_cell_state := by
  have hkeys : (self.overlaps.entries.map (fun p => p.1)).length ≤ Std.Usize.max := by
    rw [List.length_map]
    exact hbound
  obtain ⟨w, self', hloop, hmem⟩ :=
    loop0_mem (self.overlaps.entries.map (fun p => p.1))
      (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
      (alloc.vec.Vec.from_val _ _) self offset
      AutomataBuilder.TransitionProductSpecs.emptyStates
  refine ⟨w, self', ?_, ?_⟩
  · unfold automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset
    rw [AutomataBuilder.WhitelistContentSpecs.new_eq,
      AutomataBuilder.ContainersAeneas.BTreeMap.keys_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [show core.iter.traits.iterator.Iterator.map.default StKeysInst WLInst
        { keys := self.overlaps.entries.map (fun p => p.1) } ()
        = Result.ok ({ iter := { keys := self.overlaps.entries.map (fun p => p.1) }, f := () }
            : WLMapT) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rw [AutomataBuilder.OverlapWhitelistTotalSpecs.collect_map_keys
      (self.overlaps.entries.map (fun p => p.1)) hkeys]
    simp only [Aeneas.Std.bind_ok]
    rw [show alloc.vec.IntoIteratorVec.into_iter
        (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
        = Result.ok (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
        from rfl]
    simp only [Aeneas.Std.bind_ok]
    exact hloop
  · intro tn c
    rw [hmem tn c]
    have hempty : cellStates AutomataBuilder.TransitionProductSpecs.emptyStates tn = [] := by
      simp [cellStates, AutomataBuilder.TransitionProductSpecs.emptyStates, lookupBy]
    rw [hempty]
    have hkeymem : ∀ (src : MTState),
        src ∈ self.overlaps.entries.map (fun p => p.1) ↔
          ∃ om : OffMap, (src, om) ∈ self.overlaps.entries := by
      intro src
      rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, hps⟩
        exact ⟨p.2, hps ▸ hp⟩
      · rintro ⟨om, hom⟩
        exact ⟨(src, om), hom, rfl⟩
    constructor
    · rintro (h | ⟨src, tgt, hsrc, htri, h1, h2⟩)
      · exact absurd h (by simp)
      · obtain ⟨om, hom⟩ := (hkeymem src).mp hsrc
        exact ⟨src, om, tgt, hom, htri, h1, h2⟩
    · rintro ⟨src, om, tgt, hmem', htri, h1, h2⟩
      exact Or.inr ⟨src, tgt, (hkeymem src).mpr ⟨om, hmem'⟩, htri, h1, h2⟩

/-- **The forward direction at a call site**: a triple of the relation at the collected offset,
whose target sits on `tn`, puts the target's cell state in the whitelist. -/
theorem mem_cellStates_of {self : TO} {offset : Std.I64} {whitelist : STMap} {w : TO}
    (h : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
      = Result.ok (whitelist, w))
    (hbound : self.overlaps.entries.length ≤ Std.Usize.max)
    {src tgt : MTState} {tn : Std.U16}
    (htri : Triple self src tgt offset) (htn : tn = tgt.tape_no) :
    tgt.tape_cell_state ∈ cellStates whitelist tn := by
  obtain ⟨whitelist', w', heq, hmem⟩ := create_whitelist_for_offset_mem self offset hbound
  rw [h] at heq
  obtain ⟨rfl, rfl⟩ := Result.ok_injective heq
  obtain ⟨om, ts, hrow, hslot0, hmem0⟩ := htri
  obtain ⟨kv, hkv, heq, hv⟩ :=
    AutomataBuilder.RemapInvariants.lookupBy_some_witness
      AutomataBuilder.KeyEqSpecs.mtStateBEq src hrow
  have hkv1 : kv.1 = src := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff kv.1 src).mp heq
  refine (hmem tn tgt.tape_cell_state).mpr
    ⟨src, om, tgt, ?_, ⟨om, ts, hrow, hslot0, hmem0⟩, htn, rfl⟩
  rw [← hkv1, ← hv]
  exact hkv

/-- **The reverse direction at a call site**: a whitelisted cell state is the target of a triple
of the relation at the collected offset. -/
theorem exists_triple_of_mem_cellStates {self : TO} {offset : Std.I64} {whitelist : STMap}
    {w : TO}
    (h : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
      = Result.ok (whitelist, w))
    (hbound : self.overlaps.entries.length ≤ Std.Usize.max)
    {tn : Std.U16} {c : Std.U32} (hc : c ∈ cellStates whitelist tn) :
    ∃ (src tgt : MTState), Triple self src tgt offset ∧ tn = tgt.tape_no ∧
      c = tgt.tape_cell_state := by
  obtain ⟨whitelist', w', heq, hmem⟩ := create_whitelist_for_offset_mem self offset hbound
  rw [h] at heq
  obtain ⟨rfl, rfl⟩ := Result.ok_injective heq
  obtain ⟨src, om, tgt, -, htri, h1, h2⟩ := (hmem tn c).mp hc
  exact ⟨src, tgt, htri, h1, h2⟩

end AutomataBuilder.OverlapWhitelistValueSpecs
