/-
`TapeOverlapsFSM::merge` at the **triple** level: a mutex-free triple of a state's relation is a
triple of the merged relation.

`OverlapKeyFSMSpecs` proved the *key* statement (`fsm_merge_key`): every mutex-free triple
contributes both of its states to the merged relation's key set.  The pair route
(`PairClosedRoundSpecs`) needs more: `PairClosed`'s `overlaps` is read through
`BuildRemapStatePathsSpecs.allowed`, i.e. it reads the offset-`0` **slot**, so the *triple* itself
has to survive the union, not just its endpoints.  This module is exactly `OverlapKeyFSMSpecs` §2-§4
with `KeyMem` replaced by `Triple`, so the loop skeletons are line-for-line copies; the two leaf
steps are

* `insert_direct_overlap_triple_preserve` — the merge never loses a triple (both branches of
  `insert_direct_overlap`: the mutex branch returns the relation unchanged, the other branch's two
  `touch`-write-backs are the identity on other slots);
* `insert_direct_overlap_triple` — the mutex-free branch inserts its own triple;

both already in `TapeOverlapsTripleInsertSpecs`.

| lemma | content |
|---|---|
| `mergeLoop0Loop0Loop0Loop0_triple` (§1) | one offset slot's set walk: the accumulator's triples survive, a mutex-free member's triple is added |
| `mergeLoop0Loop0Loop0_triple` (§2) | the row walk (offset map) |
| `mergeLoop0Loop0_triple` (§3) | the source-state walk |
| `mergeLoop0_triple` (§4) | the walk over the collected relations |
| **`tapeOverlaps_merge_triple`** (§5) | `TapeOverlaps::merge` |
| **`fsm_merge_triple`** (§6) | `TapeOverlapsFSM::merge`: every state's mutex-free triples are triples of the merge |

Note the `Good`-ness of the *source* relation is not needed: a triple that is in a relation is
handed to `insert_direct_overlap` again, and if it is mutex-free it is re-inserted; if it is not,
it was never in the source's relation to begin with (the source's triples are the ones the walk
reads off the row).  What is used is only that *the walk walks them*, i.e. `Triple`'s
`lookupBy`-form matches the loop's iterator (`mergeLoop0...`'s hypotheses read the same
`lookupBy`s out of `entries`/`elems`).
-/
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.OverlapKeyFSMSpecs
import AutomataBuilder.CompileTapesCombos
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.WhitelistContentSpecs (mem_of_lookupBy)

namespace AutomataBuilder.MergeTripleSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev SrcIter := alloc.collections.btree.map.Iter MTState OffMap
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOInst :=
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter TO alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 One offset slot: the set walk -/

theorem mergeLoop0Loop0Loop0Loop0_triple :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState),
      iter.elems = l → ∀ (new_overlaps : TO) (source_state : MTState) (offset : Std.I64)
        (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0 iter new_overlaps
            source_state offset = Result.ok r →
        (∀ (s x : MTState) (o : Std.I64), Triple new_overlaps s x o → Triple r s x o) ∧
        (∀ x ∈ l, HTME source_state x offset = Result.ok false →
            Triple r source_state x offset) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state offset r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s x o ht => ht, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x tl ih =>
    intro iter hiter new_overlaps source_state offset r h
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, no1⟩ := v1
    obtain ⟨hmono, htri⟩ := ih it1 hiter1 no1 source_state offset r h2
    constructor
    · intro s y o ht
      exact hmono s y o
        (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insert_direct_overlap_triple_preserve
          new_overlaps source_state x offset (b1, no1) h1 s y o ht)
    · intro y hy hmt
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hmono source_state y offset
          (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insert_direct_overlap_triple
            new_overlaps source_state y offset hmt (b1, no1) h1)
      · exact htri y hy' hmt

/-! ## §2 The row walk -/

theorem mergeLoop0Loop0Loop0_triple :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (new_overlaps : TO) (source_state : MTState) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0 iter new_overlaps
            source_state = Result.ok r →
        (∀ (s x : MTState) (o : Std.I64), Triple new_overlaps s x o → Triple r s x o) ∧
        (∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ l → ∀ x ∈ ts.elems,
            HTME source_state x off = Result.ok false →
            Triple r source_state x off) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (Std.I64 × MTSSet)) }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s x o ht => ht, fun off ts hmem => absurd hmem List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter new_overlaps source_state r h
    obtain ⟨off0, ss⟩ := kv
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (off0, ss), { entries := rest }) := by
      rw [show iter = ({ entries := ((off0, ss) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2 = ({ elems := ss.elems } : alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih { entries := rest } rfl no1 source_state r h5
    have hinner := mergeLoop0Loop0Loop0Loop0_triple ss.elems it2 (by rw [hit2]) new_overlaps
      source_state off0 no1 h4
    constructor
    · intro s x o ht
      exact hmono s x o (hinner.1 s x o ht)
    · intro off ts hmem x hx hmt
      rcases List.mem_cons.mp hmem with heq | hmem'
      · injection heq with hoff hts
        subst hoff
        subst hts
        exact hmono source_state x off (hinner.2 x hx hmt)
      · exact htri off ts hmem' x hx hmt

/-! ## §3 The source-state walk -/

theorem mergeLoop0Loop0_triple :
    ∀ (l : List (MTState × OffMap)), ∀ (iter : SrcIter), iter.entries = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0 iter new_overlaps
            = Result.ok r →
        (∀ (s x : MTState) (o : Std.I64), Triple new_overlaps s x o → Triple r s x o) ∧
        (∀ (src : MTState) (om : OffMap), (src, om) ∈ l →
          ∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ om.entries → ∀ x ∈ ts.elems,
            HTME src x off = Result.ok false → Triple r src x off) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (MTState × OffMap)) }) := by
      rw [show iter = ({ entries := ([] : List (MTState × OffMap)) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s x o ht => ht, fun src om hmem => absurd hmem List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter new_overlaps r h
    obtain ⟨src0, om0⟩ := kv
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (src0, om0), { entries := rest }) := by
      rw [show iter = ({ entries := ((src0, om0) :: rest) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2 = ({ entries := om0.entries } : OffIter) := (Result.ok_injective h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih { entries := rest } rfl no1 r h5
    have hinner := mergeLoop0Loop0Loop0_triple om0.entries it2 (by rw [hit2]) new_overlaps src0
      no1 h4
    constructor
    · intro s x o ht
      exact hmono s x o (hinner.1 s x o ht)
    · intro src om hmem off ts hts x hx hmt
      rcases List.mem_cons.mp hmem with heq | hmem'
      · injection heq with hsrc hom
        subst hsrc
        subst hom
        exact hmono src x off (hinner.2 off ts hts x hx hmt)
      · exact htri src om hmem' off ts hts x hx hmt

/-! ## §4 The walk over the collected relations -/

theorem mergeLoop0_triple :
    ∀ (l : List TO), ∀ (it : core.slice.iter.Iter TO),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0 TOInst it new_overlaps = Result.ok r →
        (∀ (s x : MTState) (o : Std.I64), Triple new_overlaps s x o → Triple r s x o) ∧
        (∀ t ∈ l, ∀ (src : MTState) (om : OffMap), (src, om) ∈ t.overlaps.entries →
          ∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ om.entries → ∀ x ∈ ts.elems,
            HTME src x off = Result.ok false → Triple r src x off) := by
  intro l
  induction l with
  | nil =>
    intro it hit new_overlaps r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1] at h
    have hnext : TOInst.iteratorInst.next it = Result.ok (none, it) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rename_i hlt
        have hpos := AutomataBuilder.LoopSpecs.remaining_length_pos it hlt
        rw [hit] at hpos
        simp at hpos
      · rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    exact ⟨fun s x o ht => by rw [← Result.ok_injective h]; exact ht,
      fun t ht => absurd ht List.not_mem_nil⟩
  | cons x tl ih =>
    intro it hit new_overlaps r h
    obtain ⟨it1, hnext, hrem⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons it x tl hit
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1] at h
    rw [show TOInst.iteratorInst.next it = Result.ok (some x, it1) from hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2.entries = x.overlaps.entries := by
      unfold alloc.collections.btree.map.BTreeMap.iter at h2
      simp only [Result.ok.injEq] at h2
      exact (congrArg (fun (m : SrcIter) => m.entries) h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih it1 hrem no1 r h5
    have hinner := mergeLoop0Loop0_triple x.overlaps.entries it2 hit2 new_overlaps no1 h4
    constructor
    · intro s y o ht
      exact hmono s y o (hinner.1 s y o ht)
    · intro t ht src om hom off ts hts y hy hmt
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hmono src y off (hinner.2 src om hom off ts hts y hy hmt)
      · exact htri t ht' src om hom off ts hts y hy hmt

/-! ## §5 `TapeOverlaps::merge` -/

/-- **Every mutex-free triple of an input relation is a triple of the merge.** -/
theorem tapeOverlaps_merge_triple (v : alloc.vec.Vec TO) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r) :
    ∀ t ∈ v.val, ∀ (src x : MTState) (off : Std.I64),
      Triple t src x off → HTME src x off = Result.ok false → Triple r src x off := by
  unfold automata.tape_overlaps.TapeOverlaps.merge at h
  obtain ⟨no, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  have hiter : iter = (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) := by
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      Result.ok.injEq] at h3
    exact h3.symm
  rw [hiter] at h4
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) = v.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  intro t ht src x off htri hmt
  obtain ⟨om, ts, hom, hts, hx⟩ := htri
  exact (mergeLoop0_triple v.val ⟨alloc.vec.Vec.deref v, 0⟩ hrem no r h4).2 t ht src om
    (mem_of_lookupBy _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff src hom) off ts
    (mem_of_lookupBy _ AutomataBuilder.OverlapKeyFSMSpecs.eqI64_true_iff off hts) x hx hmt

/-! ## §6 `TapeOverlapsFSM::merge` -/

/-- **Every mutex-free triple of every state's relation is a triple of the FSM's merge.** -/
theorem fsm_merge_triple (self : TOFSM) (r : TO)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r) :
    ∀ st ∈ self.fsm_states.val, ∀ (src x : MTState) (off : Std.I64),
      Triple st.tape_overlaps src x off → HTME src x off = Result.ok false →
      Triple r src x off := by
  -- `TapeOverlapsFSM::merge` is `Slice::iter` → `merge_loop` (collect) → `TapeOverlaps::merge`
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.merge at h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hiter : iter =
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ : core.slice.iter.Iter TOFSMState) := by
    unfold core.slice.Slice.iter at h3
    simp only [Result.ok.injEq] at h3
    exact h3.symm
  rw [hiter] at h4
  obtain ⟨ov, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
        core.slice.iter.Iter TOFSMState) = self.fsm_states.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  have hbound : (alloc.vec.Vec.new TO).val.length +
      (AutomataBuilder.LoopSpecs.remaining
        (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
          core.slice.iter.Iter TOFSMState)).length ≤ Std.Usize.max := by
    rw [hrem]
    have := self.fsm_states.property
    simp
  have hspec := AutomataBuilder.LoopSpecs.merge_loop_content_spec
    (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
      core.slice.iter.Iter TOFSMState) (alloc.vec.Vec.new TO) hbound
  have hov : ov.val = (self.fsm_states.val).map (fun st => st.tape_overlaps) := by
    have := AutomataBuilder.OverlapKeyFSMSpecs.dspec_value hspec h5
    rwa [hrem] at this
  intro st hst src x off htri hmt
  exact tapeOverlaps_merge_triple ov r h6 st.tape_overlaps
    (by rw [hov]; exact List.mem_map_of_mem (f := fun st => st.tape_overlaps) hst)
    src x off htri hmt

end AutomataBuilder.MergeTripleSpecs
