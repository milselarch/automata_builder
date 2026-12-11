/-
`TapeOverlaps::create_whitelist_for_offset` is total and keeps `Good`/`RowFun` (the last piece of
handover item 2 of session 49).

```rust
pub fn create_whitelist_for_offset(&mut self, offset: i64) -> MultiTapeStatesMap {
    let mut whitelist = MultiTapeStatesMap::new();
    let source_states: Vec<MultiTapeState> = self.overlaps.keys().map(|k| *k).collect();
    for source_state in source_states {
        for offset_state_overlap in self.touch(source_state, offset).iter() {
            whitelist.insert(offset_state_overlap.tape_no, offset_state_overlap.tape_cell_state);
        }
    }
    whitelist
}
```

Unlike `TapeOverlaps::merge` (`OverlapMergeTotalSpecs`), this one *writes* the relation (`touch`),
but the write is the identity: the loop touches a slot, walks the set it read, and then writes that
same set straight back (`touch_back bs`).  So each iteration preserves `Good`/`RowFun` by
`MutexOK_touch`/`SymOK_touch`/`RowFun_touch`, and the accumulator invariants are uniform.

| § | lemma | content |
|---|---|---|
| 1 | `WL_call_mut`, `WLMap_next_cons`, `WLMap_next_nil` | the `\|k\| *k` closure is the identity, and one step of the `keys().map(…)` adapter |
| 1 | `iterToList_map_keys` | the fold over that adapter collects exactly the key list |
| 1 | `collect_map_keys` / `collect_map_keys_ok` | `self.overlaps.keys().map(\|k\| *k).collect::<Vec<_>>()` is the key vector (as an equation / as an existential) |
| 2 | `insert_total` | `MultiTapeStatesMap::insert` never fails (`multiTapeStatesMap_insert_eq`) |
| 2 | `loop0_loop0_ok` | the `BTreeSet::Iter` walk (one state's target set) |
| 3 | `loop0_ok` | the source-state walk: `touch` (identity write-back) plus §2 |
| 4 | **`create_whitelist_for_offset_ok`** | totality + `Good`/`RowFun` of the touched relation |

The only hypotheses are the relation's own invariants and the run-level bound that the key list
fits in a `Vec` (`Vec::from`'s capacity requirement).

Tooling note: the prefix's `collect` is typed at `alloc.vec.into_iter.IntoIter MTState` (a `def`
that unfolds to `alloc.vec.Vec MTState`), so composing it with `Iterator::collect.default`'s
`ok`-value needs unification at *default* transparency — hence
`set_option backward.isDefEq.respectTransparency false` at the top of this file (otherwise
`Aeneas.Std.bind_ok` reports "the target expression is not type-correct under the implicit
transparency level").

With `OverlapMergeTotalSpecs.fsm_merge_ok`, this closes handover item 2 of session 49;
`OverlapWhitelistChainSpecs.build_overlaps_fsm_statesClosed_ok` is the composed statement (the
`merge`/whitelist equations of `OverlapBuildFSMSpecs` §6 derived instead of assumed).
-/
import AutomataBuilder.OverlapMergeTotalSpecs
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.WhitelistContentSpecs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OverlapInsertInvSpecs

namespace AutomataBuilder.OverlapWhitelistTotalSpecs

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

/-! ## §1 The `keys().map(|k| *k)` adapter -/

/-- The `|k| *k` closure copies its argument and hands its own (unit) state back. -/
theorem WL_call_mut (c : WLClosure) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut c x
      = Result.ok (x, c) := rfl

/-- One step of the key-mapping adapter: the head of the key list. -/
theorem WLMap_next_cons (x : MTState) (rest : List MTState) :
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator StKeysInst WLInst).next
        ({ iter := { keys := x :: rest }, f := () } : WLMapT) =
      Result.ok (some x, { iter := { keys := rest }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq, List.head?_cons, List.tail_cons,
    Aeneas.Std.bind_ok]
  simp only [WL_call_mut, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]

/-- One step of the key-mapping adapter: exhausted. -/
theorem WLMap_next_nil :
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator StKeysInst WLInst).next
        ({ iter := { keys := [] }, f := () } : WLMapT) =
      Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq]
  simp

/-- **The fold over the key-mapping adapter** collects exactly the key list. -/
theorem iterToList_map_keys :
    ∀ (l : List MTState) (acc : List MTState),
      alloc.vec.FromIteratorVec.iterToList WLMapInst
        ({ iter := { keys := l }, f := () } : WLMapT) acc
        = Result.ok (acc.reverse ++ l) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, WLMap_next_nil]
    simp
  | cons x rest ih =>
    intro acc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, WLMap_next_cons]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih (x :: acc)]
    simp

/-- **`self.overlaps.keys().map(|k| *k).collect::<Vec<_>>()` is the key vector.** -/
theorem collect_map_keys (l : List MTState) (hlen : l.length ≤ Std.Usize.max) :
    core.iter.traits.iterator.Iterator.collect.default WLMapInst
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := { keys := l }, f := () } : WLMapT)
      = Result.ok (alloc.vec.Vec.from l hlen) := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok]
  rw [iterToList_map_keys l []]
  simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok]
  rw [dif_pos hlen]

/-- The same, as an existential: the collected `Vec` is the key list. -/
theorem collect_map_keys_ok (l : List MTState) (hlen : l.length ≤ Std.Usize.max) :
    ∃ v : IV, v.val = l ∧
      core.iter.traits.iterator.Iterator.collect.default WLMapInst
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := { keys := l }, f := () } : WLMapT) = Result.ok v :=
  ⟨alloc.vec.Vec.from l hlen, alloc.vec.Vec.from_val l hlen, collect_map_keys l hlen⟩

/-! ## §2 The `BTreeSet::Iter` walk (one source state's target set) -/

/-- `MultiTapeStatesMap::insert` never fails. -/
theorem insert_total (m : STMap) (tn : Std.U16) (c : Std.U32) :
    ∃ m' : STMap, automata.tape_overlaps.MultiTapeStatesMap.insert m tn c = Result.ok m' :=
  ⟨_, AutomataBuilder.BTreeEntrySpecs.multiTapeStatesMap_insert_eq m tn c⟩

/-- **`create_whitelist_for_offset_loop0_loop0` is total**: every step is one
`MultiTapeStatesMap::insert`, i.e. an `entry`/`or_default`/set-insert chain on the map. -/
theorem loop0_loop0_ok :
    ∀ (l : List MTState) (iter : SetIter), iter.elems = l →
      ∀ (whitelist : STMap),
        ∃ w : STMap,
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0 iter
            whitelist = Result.ok w := by
  intro l
  induction l with
  | nil =>
    intro iter hiter whitelist
    refine ⟨whitelist, ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x tl ih =>
    intro iter hiter whitelist
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    obtain ⟨w1, hins⟩ := insert_total whitelist x.tape_no x.tape_cell_state
    obtain ⟨w2, hrec⟩ := ih it1 hiter1 w1
    refine ⟨w2, ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0_loop0.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [hins]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact hrec

/-! ## §3 The source-state walk -/

/-- **`create_whitelist_for_offset_loop0` is total and keeps `Good`/`RowFun`**: each iteration
`touch`es a slot and writes the set it read straight back (`touch_back bs`), i.e. the relation is
unchanged (`MutexOK_touch`/`SymOK_touch`/`RowFun_touch`), and then only inserts into the whitelist
(§2). -/
theorem loop0_ok (hng : AutomataBuilder.OverlapMergeTotalSpecs.NegGlobal) :
    ∀ (l : List MTState) (iter : IV), iter.val = l →
      ∀ (self : TO) (offset : Std.I64) (whitelist : STMap),
        Good self → RowFun self →
        ∃ (w : STMap) (self' : TO),
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 iter self offset
            whitelist = Result.ok (w, self') ∧ Good self' ∧ RowFun self' := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self offset whitelist hgood hrow
    refine ⟨whitelist, self, ?_, hgood, hrow⟩
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x tl ih =>
    intro iter hiter self offset whitelist hgood hrow
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    obtain ⟨bs, tb, htouch⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok self x offset
    obtain ⟨w1, hloop1⟩ := loop0_loop0_ok bs.elems { elems := bs.elems } rfl whitelist
    have hgood1 : Good (tb bs) :=
      ⟨AutomataBuilder.OverlapInsertInvSpecs.MutexOK_touch self x offset bs tb htouch hgood.1,
       AutomataBuilder.OverlapInsertInvSpecs.SymOK_touch self x offset bs tb htouch hgood.2⟩
    have hrow1 : RowFun (tb bs) :=
      AutomataBuilder.OverlapInsertGoodSpecs.RowFun_touch self x offset bs tb htouch bs hrow
    obtain ⟨w2, self2, hrec, hgood2, hrow2⟩ := ih it1 hval (tb bs) offset w1 hgood1 hrow1
    refine ⟨w2, self2, ?_, hgood2, hrow2⟩
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1, hnext]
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

/-! ## §4 The whole function -/

/-- **`TapeOverlaps::create_whitelist_for_offset` is total and its touched relation still
satisfies `Good`/`RowFun`.**  The hypotheses are the input relation's invariants and the run-level
bound that the key list fits in a `Vec`. -/
theorem create_whitelist_for_offset_ok (hng : AutomataBuilder.OverlapMergeTotalSpecs.NegGlobal)
    (self : TO) (offset : Std.I64) (hgood : Good self) (hrow : RowFun self)
    (hbound : self.overlaps.entries.length ≤ Std.Usize.max) :
    ∃ (whitelist : STMap) (w : TO),
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
        = Result.ok (whitelist, w) ∧ Good w ∧ RowFun w := by
  have hkeys : (self.overlaps.entries.map (fun p => p.1)).length ≤ Std.Usize.max := by
    rw [List.length_map]
    exact hbound
  obtain ⟨w, self', hloop, hgood', hrow'⟩ :=
    loop0_ok hng (self.overlaps.entries.map (fun p => p.1))
      (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
      (alloc.vec.Vec.from_val _ _) self offset
      AutomataBuilder.TransitionProductSpecs.emptyStates hgood hrow
  refine ⟨w, self', ?_, hgood', hrow'⟩
  unfold automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset
  rw [AutomataBuilder.WhitelistContentSpecs.new_eq,
    AutomataBuilder.ContainersAeneas.BTreeMap.keys_eq]
  simp only [Aeneas.Std.bind_ok]
  rw [show core.iter.traits.iterator.Iterator.map.default StKeysInst WLInst
      { keys := self.overlaps.entries.map (fun p => p.1) } ()
      = Result.ok ({ iter := { keys := self.overlaps.entries.map (fun p => p.1) }, f := () }
          : WLMapT) from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [collect_map_keys (self.overlaps.entries.map (fun p => p.1)) hkeys]
  simp only [Aeneas.Std.bind_ok]
  rw [show alloc.vec.IntoIteratorVec.into_iter
      (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
      = Result.ok (alloc.vec.Vec.from (self.overlaps.entries.map (fun p => p.1)) hkeys)
      from rfl]
  simp only [Aeneas.Std.bind_ok]
  exact hloop

end AutomataBuilder.OverlapWhitelistTotalSpecs
