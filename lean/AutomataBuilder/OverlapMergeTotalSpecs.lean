/-
`TapeOverlaps::merge`'s walk is total, and keeps `Good`/`RowFun` (handover item 2 of session 49).

`OverlapInsertGoodSpecs.insert_direct_overlap_ok` is the only step of the whitelist route that
writes the overlap relation, so the four nested loops of `TapeOverlaps::merge` (and then
`TapeOverlapsFSM::merge` and `create_whitelist_for_offset`) are total as soon as each loop carries
`Good`/`RowFun` of its *accumulator* — the input relations are only ever read, which is why the
induction is uniform in the walked lists.

The three global facts about the program's two negations are threaded as one bundle,
`NegGlobal`:

* `tot`: the code's `-. off` (`IScalar.neg`) never fails on the offsets of the run — a *run-level*
  fact (it fails exactly at `i64::MIN`, so no loop invariant can carry it);
* `agree`: the axiom `Neg<&i64>` that the *assertion* uses answers the same value as the code's
  negation wherever the code's succeeds (`OverlapInsertGoodSpecs`'s finding 1');
* `spec`: `NegSpec` (`OverlapInsertInvSpecs`), the abstract involution/zero-preservation the
  symmetry argument needs.

| § | lemma | content |
|---|---|---|
| 1 | `NegGlobal` | the bundle above |
| 2 | `mergeLoop0Loop0Loop0Loop0_ok` | the innermost walk (one slot's set of targets) |
| 2 | `mergeLoop0Loop0Loop0_ok` | one source state's offset map |
| 2 | `mergeLoop0Loop0_ok` | the relation's own rows |
| 3 | `new_ok` | `TapeOverlaps::new` is the empty relation and satisfies both invariants |
| 3 | `mergeLoop0_ok` | the collect loop (`&Vec` instance, over `slice.iter.Iter`) |
| 3 | **`tapeOverlaps_merge_ok`** | **`TapeOverlaps::merge` is total and its result is `Good` and `RowFun`** — no hypothesis at all about the inputs: they are only read |
| 4 | `fsmMergeLoop_ok` | `TapeOverlapsFSM::merge_loop` (the `Vec::push` collection) is total under the run-level bound `len ≤ Usize.max` |
| 4 | **`fsm_merge_ok`** | **`TapeOverlapsFSM::merge`**: total and `Good`/`RowFun`, because `TapeOverlaps::merge` does not care what it is handed |

What remained of handover item 2 was `create_whitelist_for_offset` (the `keys`/`map`/`collect`
chain of `OverlapBuildFSMSpecs` §7 plus its two loops, which `touch` the relation) — done in
`OverlapWhitelistTotalSpecs`, whose write-back turned out to be the *identity* (`touch` then write
the set it read straight back), so its argument is this module's uniform one after all.
`OverlapWhitelistChainSpecs` composes the two Ok-forms with
`OverlapBuildFSMSpecs.build_overlaps_fsm_statesClosed`, so the `merge`/whitelist equations are no
longer hypotheses there.
-/
import AutomataBuilder.OverlapInsertGoodSpecs
import AutomataBuilder.OverlapInsertTotalSpecs
import AutomataBuilder.LoopSpecsMerge

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OverlapInsertInvSpecs

namespace AutomataBuilder.OverlapMergeTotalSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
noncomputable abbrev Neg := Shared0I64.Insts.CoreOpsArithNegI64.neg
abbrev SetIter := alloc.collections.btree.set.Iter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev SrcIter := alloc.collections.btree.map.Iter MTState OffMap

/-! ## §1 The bundle of global facts about the two negations -/

/-- The facts about `-` that the whole whitelist route needs (see the module docstring). -/
structure NegGlobal : Prop where
  /-- the code's negation `-. off` (`IScalar.neg`) succeeds on every offset of the run -/
  tot : ∀ off : Std.I64, ∃ i, Aeneas.Std.HNeg.hNeg off = Result.ok i
  /-- and where it succeeds, the assertion's axiom answers the same value -/
  agree : ∀ (off i : Std.I64), Aeneas.Std.HNeg.hNeg off = Result.ok i → Neg off = Result.ok i
  /-- the axiom's involution / zero-preservation / totality -/
  spec : NegSpec

/-! ## §2 The innermost walk: one slot's set of target states -/

/-- **`merge_loop0_loop0_loop0_loop0` is total and preserves `Good`/`RowFun`.**  Every step is one
`insert_direct_overlap` into the accumulator, whose invariants the induction hypothesis carries. -/
theorem mergeLoop0Loop0Loop0Loop0_ok (hng : NegGlobal) :
    ∀ (l : List MTState) (iter : SetIter), iter.elems = l →
      ∀ (new_overlaps : TO) (source_state : MTState) (offset : Std.I64),
        Good new_overlaps → RowFun new_overlaps →
        ∃ r, automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0 iter new_overlaps
            source_state offset = Result.ok r ∧ Good r ∧ RowFun r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state offset hgood hrow
    refine ⟨new_overlaps, ?_, hgood, hrow⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x tl ih =>
    intro iter hiter new_overlaps source_state offset hgood hrow
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    obtain ⟨i, hcode⟩ := hng.tot offset
    obtain ⟨b, no1, h1, hgood1, hrow1⟩ :=
      AutomataBuilder.OverlapInsertGoodSpecs.insert_direct_overlap_ok new_overlaps source_state x
        offset i hcode hng.spec (hng.agree offset i hcode) hgood hrow
    obtain ⟨r, h2, hgood2, hrow2⟩ := ih it1 hiter1 no1 source_state offset hgood1 hrow1
    refine ⟨r, ?_, hgood2, hrow2⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    simp only []
    rw [h1, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact h2

/-- **`merge_loop0_loop0_loop0` is total and preserves `Good`/`RowFun`**: the walk of one source
state's offset map, one slot at a time. -/
theorem mergeLoop0Loop0Loop0_ok (hng : NegGlobal) :
    ∀ (l : List (Std.I64 × MTSSet)) (iter : OffIter), iter.entries = l →
      ∀ (new_overlaps : TO) (source_state : MTState),
        Good new_overlaps → RowFun new_overlaps →
        ∃ r, automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0 iter new_overlaps
            source_state = Result.ok r ∧ Good r ∧ RowFun r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state hgood hrow
    refine ⟨new_overlaps, ?_, hgood, hrow⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (Std.I64 × MTSSet)) }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons kv rest ih =>
    intro iter hiter new_overlaps source_state hgood hrow
    obtain ⟨off0, ss⟩ := kv
    obtain ⟨no1, h3, hgood3, hrow3⟩ :=
      mergeLoop0Loop0Loop0Loop0_ok hng ss.elems { elems := ss.elems } rfl new_overlaps source_state
        off0 hgood hrow
    obtain ⟨r, h4, hgood4, hrow4⟩ := ih { entries := rest } rfl no1 source_state hgood3 hrow3
    refine ⟨r, ?_, hgood4, hrow4⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (off0, ss), { entries := rest }) := by
      rw [show iter = ({ entries := ((off0, ss) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [show alloc.collections.btree.set.BTreeSet.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        ss = Result.ok ({ elems := ss.elems } : SetIter) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rw [h3]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact h4

/-- **`merge_loop0_loop0` is total and preserves `Good`/`RowFun`**: the walk of the relation's own
rows (source state by source state). -/
theorem mergeLoop0Loop0_ok (hng : NegGlobal) :
    ∀ (l : List (MTState × OffMap)) (iter : SrcIter), iter.entries = l →
      ∀ (new_overlaps : TO),
        Good new_overlaps → RowFun new_overlaps →
        ∃ r, automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0 iter new_overlaps
            = Result.ok r ∧ Good r ∧ RowFun r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps hgood hrow
    refine ⟨new_overlaps, ?_, hgood, hrow⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (MTState × OffMap)) }) := by
      rw [show iter = ({ entries := ([] : List (MTState × OffMap)) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons kv rest ih =>
    intro iter hiter new_overlaps hgood hrow
    obtain ⟨src0, om0⟩ := kv
    obtain ⟨no1, h3, hgood3, hrow3⟩ :=
      mergeLoop0Loop0Loop0_ok hng om0.entries { entries := om0.entries } rfl new_overlaps src0 hgood
        hrow
    obtain ⟨r, h4, hgood4, hrow4⟩ := ih { entries := rest } rfl no1 hgood3 hrow3
    refine ⟨r, ?_, hgood4, hrow4⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (src0, om0), { entries := rest }) := by
      rw [show iter = ({ entries := ((src0, om0) :: rest) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [show alloc.collections.btree.map.BTreeMap.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        om0 = Result.ok ({ entries := om0.entries } : OffIter) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rw [h3]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact h4

/-! ## §3 The collect loop and `TapeOverlaps::merge` -/

/-- The `&Vec`-instance of `IntoIterator` that `TapeOverlaps::merge` is called at (the same one
`OverlapKeyFSMSpecs` uses). -/
abbrev TOInst :=
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter TO alloc.alloc.Global

/-- The empty relation satisfies both invariants (vacuously), and `TapeOverlaps::new` is it. -/
theorem new_ok : ∃ r : TO, automata.tape_overlaps.TapeOverlaps.new = Result.ok r ∧ Good r ∧ RowFun r := by
  refine ⟨({ overlaps := { entries := ([] : List (MTState × OffMap)) } } : TO), ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold automata.tape_overlaps.TapeOverlaps.new
    rw [show alloc.collections.btree.map.BTreeMapKVGlobal.new
        automata.terms_multitape.MultiTapeState
        (alloc.collections.btree.map.BTreeMap Std.I64
        (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeState
          alloc.alloc.Global) alloc.alloc.Global)
        = Result.ok ({ entries := [] } : alloc.collections.btree.map.BTreeMap
            automata.terms_multitape.MultiTapeState
            (alloc.collections.btree.map.BTreeMap Std.I64
              (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeState
                alloc.alloc.Global) alloc.alloc.Global) alloc.alloc.Global) from rfl]
    simp only [Aeneas.Std.bind_ok]
  · rintro s x ⟨om, ts, hg, -⟩
    simp [lookupBy] at hg
  · rintro s x o i - ⟨om, ts, hg, -⟩
    simp [lookupBy] at hg
  · rintro s om hg
    simp [lookupBy] at hg

/-- **`merge_loop0` is total and preserves `Good`/`RowFun`** (the walk of the collected
relations). -/
theorem mergeLoop0_ok (hng : NegGlobal) :
    ∀ (l : List TO) (it : core.slice.iter.Iter TO),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (new_overlaps : TO), Good new_overlaps → RowFun new_overlaps →
        ∃ r, automata.tape_overlaps.TapeOverlaps.merge_loop0 TOInst it new_overlaps
            = Result.ok r ∧ Good r ∧ RowFun r := by
  intro l
  induction l with
  | nil =>
    intro it hit new_overlaps hgood hrow
    have hnext : TOInst.iteratorInst.next it = Result.ok (none, it) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rename_i hlt
        have hpos := AutomataBuilder.LoopSpecs.remaining_length_pos it hlt
        rw [hit] at hpos
        simp at hpos
      · rfl
    refine ⟨new_overlaps, ?_, hgood, hrow⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x tl ih =>
    intro it hit new_overlaps hgood hrow
    obtain ⟨it1, hnext, hrem⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_cons it x tl hit
    obtain ⟨no1, h3, hgood3, hrow3⟩ :=
      mergeLoop0Loop0_ok hng x.overlaps.entries { entries := x.overlaps.entries } rfl new_overlaps
        hgood hrow
    obtain ⟨r, h4, hgood4, hrow4⟩ := ih it1 hrem no1 hgood3 hrow3
    refine ⟨r, ?_, hgood4, hrow4⟩
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1]
    rw [show TOInst.iteratorInst.next it = Result.ok (some x, it1) from hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [show alloc.collections.btree.map.BTreeMap.iter alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        x.overlaps = Result.ok ({ entries := x.overlaps.entries } : SrcIter) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rw [h3]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact h4

/-- **`TapeOverlaps::merge` is total and its result satisfies `Good`/`RowFun`** — no hypothesis
about the inputs at all: they are only read. -/
theorem tapeOverlaps_merge_ok (hng : NegGlobal) (v : alloc.vec.Vec TO) :
    ∃ r, automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r ∧ Good r ∧ RowFun r := by
  obtain ⟨r0, hnew, hgood0, hrow0⟩ := new_ok
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) = v.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  obtain ⟨r, h4, hgood4, hrow4⟩ :=
    mergeLoop0_ok hng v.val ⟨alloc.vec.Vec.deref v, 0⟩ hrem r0 hgood0 hrow0
  refine ⟨r, ?_, hgood4, hrow4⟩
  unfold automata.tape_overlaps.TapeOverlaps.merge
  rw [hnew]
  simp only [Aeneas.Std.bind_ok]
  rw [show SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global v
      = Result.ok (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) from rfl]
  simp only [Aeneas.Std.bind_ok]
  exact h4

/-! ## §4 `TapeOverlapsFSM::merge`

`merge` collects every state's `TapeOverlaps` into a `Vec` (`LoopSpecsMerge.merge_loop`) and hands
it to `TapeOverlaps::merge`, which §3 shows total and invariant-preserving *regardless* of its
argument.  So the only work here is the collection loop's totality — its `Vec::push` needs the
run-level bound `length ≤ Usize.max` (`LoopSpecsMerge.merge_loop_length_spec` has the `dspec` form
of the same fact). -/

abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM

/-- **`TapeOverlapsFSM::merge_loop` is total**, given the run-level length bound. -/
theorem fsmMergeLoop_ok :
    ∀ (l : List TOFSMState) (it : core.slice.iter.Iter TOFSMState)
      (overlaps : alloc.vec.Vec TO),
      AutomataBuilder.LoopSpecs.remaining it = l →
      overlaps.val.length + l.length ≤ Std.Usize.max →
      ∃ r, automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop it overlaps = Result.ok r := by
  intro l
  induction l with
  | nil =>
    intro it overlaps hrem hb
    refine ⟨overlaps, ?_⟩
    rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop.eq_1]
    have hnext : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rename_i hlt
        have hpos := AutomataBuilder.LoopSpecs.remaining_length_pos it hlt
        rw [hrem] at hpos
        simp at hpos
      · rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x tl ih =>
    intro it overlaps hrem hb
    obtain ⟨it1, hnext, hrem1⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_cons it x tl hrem
    have hb1 : overlaps.val.length + 1 ≤ Std.Usize.max := by
      simp only [List.length_cons] at hb
      omega
    obtain ⟨ov1, hpush⟩ := AutomataBuilder.OverlapInsertTotalSpecs.vecPush_total overlaps
      x.tape_overlaps hb1
    have hlen : ov1.val.length = overlaps.val.length + 1 := by
      rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush]
      simp
    have hb2 : ov1.val.length + tl.length ≤ Std.Usize.max := by
      rw [hlen]
      simp only [List.length_cons] at hb
      omega
    obtain ⟨r, hrec⟩ := ih it1 ov1 hrem1 hb2
    refine ⟨r, ?_⟩
    rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.merge_loop.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [show automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps x
        = Result.ok x.tape_overlaps from rfl]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [hpush]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    exact hrec

/-- **`TapeOverlapsFSM::merge` is total and its result satisfies `Good`/`RowFun`**, under the
run-level bound that the state list fits in a `Vec`. -/
theorem fsm_merge_ok (hng : NegGlobal) (self : TOFSM)
    (hbound : self.fsm_states.val.length ≤ Std.Usize.max) :
    ∃ r, automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r ∧ Good r ∧ RowFun r := by
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ : core.slice.iter.Iter TOFSMState)
      = self.fsm_states.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  obtain ⟨ov, hloop⟩ :=
    fsmMergeLoop_ok self.fsm_states.val ⟨alloc.vec.Vec.deref self.fsm_states, 0⟩
      (alloc.vec.Vec.new TO) hrem (by
        have hz : (alloc.vec.Vec.new TO).val.length = 0 := by simp [alloc.vec.Vec.new]
        rw [hz, Nat.zero_add]
        exact hbound)
  obtain ⟨r, h4, hgood4, hrow4⟩ := tapeOverlaps_merge_ok hng ov
  refine ⟨r, ?_, hgood4, hrow4⟩
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.merge
  simp only []
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref self.fsm_states)
      = Result.ok (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ : core.slice.iter.Iter TOFSMState)
      from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [hloop]
  simp only [Aeneas.Std.bind_ok]
  exact h4

end AutomataBuilder.OverlapMergeTotalSpecs
