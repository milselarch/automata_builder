/-
The overlap analysis' **`merge`**, backwards: the keys of a union come from its inputs.

`OverlapKeyFSMSpecs` proved the survival direction (`tapeOverlaps_merge_key`: every mutex-free
triple of every input relation contributes both of its states to the merge's key set).  The reverse
direction is what the `hkeys` chain needs to carry "every key is covered by `pw`" from the merged
relation back to the relations it was built from:

| lemma | content |
|---|---|
| `keyMem_insertDirectOverlap_rev` (§1) | one insertion adds at most its own two endpoints |
| `keyMem_mergeLoop0Loop0Loop0Loop0_rev` (§2) | the target-set walk: keys of the output are keys of the accumulator, the source state, or a walked target |
| `keyMem_mergeLoop0Loop0Loop0_rev` (§2) | the offset-map walk |
| `keyMem_mergeLoop0Loop0_rev` (§2) | the source-map walk: keys are the accumulator's, or a key **or a raw row member** of the relation being walked |
| `keyMem_mergeLoop0_rev` (§2) | the relations' walk |
| **`keyMem_merge_rev`** (§3) | **`TapeOverlaps::merge`, backwards** |
| **`keysCovered_merge`** (§3) | hence `KeysCovered` transports through a merge, given coverage of each input's keys *and* of its raw row members |

The shape of the conclusion is `OverlapKeyReverseSpecs.MentionedList`: a key **or** a raw (list)
row member (`RawMember`).  That is exactly what a merge can say — it walks the raw entry lists of
its inputs, so a state it inserts is either a key of the walked relation (the loop's `source_state`,
which is an entry's key) or a member of one of that entry's inner sets — and it is exactly what the
fixpoint needs to consume, since the two residues it carries are `hkeys`
(`KeysCovered`, one per relation) and the row-member coverage (`hws`-flavoured).
-/
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.OverlapKeySourceSpecs
import AutomataBuilder.OverlapKeyFSMSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.OverlapKeyReverseSpecs (RawMember Mentioned mentionedList_of_mentioned
  mentioned_of_keyMem rawMember_of_triple)

namespace AutomataBuilder.OverlapMergeReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev BTreeIter := alloc.collections.btree.map.Iter
abbrev OffIter := BTreeIter Std.I64 MTSSet
abbrev SrcIter := BTreeIter MTState OffMap
abbrev TOInst :=
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter TO alloc.alloc.Global

/-- A state is a key **or** a raw row member of `r` (`OverlapKeyReverseSpecs.MentionedList`). -/
abbrev MentionedList (r : TO) (s : MTState) : Prop := KeyMem r s ∨ RawMember r s

/-! ## §1 One insertion -/

/-- **`insert_direct_overlap`, backwards**: the only states it can add to the key set are its two
endpoints (in the mutual-exclusion branch it adds nothing). -/
theorem keyMem_insertDirectOverlap_rev (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) {s : MTState} (hs : KeyMem r.2 s) :
    KeyMem self s ∨ s = src ∨ s = tgt := by
  obtain ⟨b, hb⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  cases b with
  | false =>
    exact (AutomataBuilder.OverlapKeySpecs.keyMem_insertDirectOverlap_of_no_mutex self src tgt off
      hb r hr s).mp hs
  | true =>
    exact Or.inl ((AutomataBuilder.OverlapKeySpecs.keyMem_insertDirectOverlap_of_mutex self src tgt
      off hb r hr s).mp hs)

/-! ## §2 The four loops of `TapeOverlaps::merge`, backwards -/

/-- **One target state**: the set walk of a single offset slot, backwards. -/
theorem keyMem_mergeLoop0Loop0Loop0Loop0_rev :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState),
      iter.elems = l → ∀ (new_overlaps : TO) (source_state : MTState) (offset : Std.I64)
        (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0 iter new_overlaps
            source_state offset = Result.ok r →
        ∀ s : MTState, KeyMem r s → KeyMem new_overlaps s ∨ s = source_state ∨ s ∈ l := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state offset r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hs
    exact Or.inl hs
  | cons x tl ih =>
    intro iter hiter new_overlaps source_state offset r h s hs
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, no1⟩ := v1
    rcases ih it1 hiter1 no1 source_state offset r h2 s hs with h' | h' | h'
    · rcases keyMem_insertDirectOverlap_rev new_overlaps source_state x offset (b1, no1) h1 h'
        with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr (h''.symm ▸ List.mem_cons_self))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))

/-- **One source state**: the walk of its offset map, backwards.  The walked targets are recorded
by their *offset slot* (`∃ q ∈ l, s ∈ q.2.elems`), which is what the source-map level turns into a
raw row member of the relation being walked. -/
theorem keyMem_mergeLoop0Loop0Loop0_rev :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (new_overlaps : TO) (source_state : MTState) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0 iter new_overlaps
            source_state = Result.ok r →
        ∀ s : MTState, KeyMem r s →
          KeyMem new_overlaps s ∨ s = source_state ∨ ∃ q ∈ l, s ∈ q.2.elems := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            iter = Result.ok (none, { entries := ([] : List (Std.I64 × MTSSet)) }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hs
    exact Or.inl hs
  | cons kv rest ih =>
    obtain ⟨off0, ss⟩ := kv
    intro iter hiter new_overlaps source_state r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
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
    rcases ih { entries := rest } rfl no1 source_state r h5 s hs with h' | h' | ⟨q, hq, hsq⟩
    · rcases keyMem_mergeLoop0Loop0Loop0Loop0_rev ss.elems it2 (by rw [hit2]) new_overlaps
        source_state off0 no1 h4 s h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr ⟨(off0, ss), List.mem_cons_self, h''⟩)
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨q, List.mem_cons_of_mem _ hq, hsq⟩)

/-- **The source map**: the walk of the relation's keys, backwards.  Every key of the output is a
key of the accumulator, or a key **or a raw row member** of the relation `t` whose entries were
walked. -/
theorem keyMem_mergeLoop0Loop0_rev :
    ∀ (l : List (MTState × OffMap)), ∀ (iter : SrcIter), iter.entries = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0 iter new_overlaps = Result.ok r →
        ∀ (t : TO),
          (∀ (src : MTState) (om : OffMap), (src, om) ∈ l → KeyMem t src) →
          (∀ (src : MTState) (om : OffMap), (src, om) ∈ l → ∀ (off : Std.I64) (ts : MTSSet),
            (off, ts) ∈ om.entries → ∀ x : MTState, x ∈ ts.elems → RawMember t x) →
          ∀ s : MTState, KeyMem r s → KeyMem new_overlaps s ∨ MentionedList t s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps r h t hkey hraw s hs
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            iter = Result.ok (none, { entries := ([] : List (MTState × OffMap)) }) := by
      rw [show iter = ({ entries := ([] : List (MTState × OffMap)) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hs
    exact Or.inl hs
  | cons kv rest ih =>
    obtain ⟨src0, om0⟩ := kv
    intro iter hiter new_overlaps r h t hkey hraw s hs
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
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
    rcases ih { entries := rest } rfl no1 r h5 t
      (fun src om hmem => hkey src om (List.mem_cons_of_mem _ hmem))
      (fun src om hmem => hraw src om (List.mem_cons_of_mem _ hmem)) s hs with h' | h'
    · rcases keyMem_mergeLoop0Loop0Loop0_rev om0.entries it2 (by rw [hit2]) new_overlaps src0 no1
        h4 s h' with h'' | h'' | ⟨q, hq, hsq⟩
      · exact Or.inl h''
      · exact Or.inr (Or.inl (h'' ▸ hkey src0 om0 List.mem_cons_self))
      · exact Or.inr (Or.inr (hraw src0 om0 List.mem_cons_self q.1 q.2 hq s hsq))
    · exact Or.inr h'

/-- **The relations' walk**: the keys of the accumulated union are the accumulator's, or come from
one of the remaining input relations. -/
theorem keyMem_mergeLoop0_rev :
    ∀ (l : List TO), ∀ (it : core.slice.iter.Iter TO),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0 TOInst it new_overlaps = Result.ok r →
        ∀ s : MTState, KeyMem r s →
          KeyMem new_overlaps s ∨ ∃ t ∈ l, MentionedList t s := by
  intro l
  induction l with
  | nil =>
    intro it hit new_overlaps r h s hs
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
    rw [← Result.ok_injective h] at hs
    exact Or.inl hs
  | cons x tl ih =>
    intro it hit new_overlaps r h s hs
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
    rcases ih it1 hrem no1 r h5 s hs with h' | ⟨t, ht, htl⟩
    · rcases keyMem_mergeLoop0Loop0_rev x.overlaps.entries it2 hit2 new_overlaps no1 h4 x
        (fun src om hmem => (keysMem_iff_mem x.overlaps.entries src).mpr
          (List.mem_map.mpr ⟨(src, om), hmem, rfl⟩))
        (fun src om hmem off ts hts y hy => ⟨(src, om), hmem, (off, ts), hts, hy⟩) s h'
        with h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨x, List.mem_cons_self, h''⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, htl⟩

/-! ## §3 `TapeOverlaps::merge` -/

/-- **`TapeOverlaps::merge`, backwards**: every key of the union is a key **or a raw row member**
of one of the merged relations. -/
theorem keyMem_merge_rev (v : alloc.vec.Vec TO) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r) :
    ∀ s : MTState, KeyMem r s → ∃ t ∈ v.val, MentionedList t s := by
  intro s hs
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
  rcases keyMem_mergeLoop0_rev v.val ⟨alloc.vec.Vec.deref v, 0⟩ hrem no r h4 s hs with h' | h'
  · exact absurd h' (AutomataBuilder.OverlapKeyFSMSpecs.tapeOverlaps_new_no_key no h1 s)
  · exact h'

/-- **`KeysCovered` transports backwards through a merge**: it is enough that every input
relation's keys are covered, and that every *raw row member* of every input relation is covered
(the latter is the `hws`-flavoured residue, at the relation rather than at `sem`). -/
theorem keysCovered_merge (pw : AutomataBuilder.OverlapKeySourceSpecs.PWMap)
    {v : alloc.vec.Vec TO} {r : TO}
    (h : automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r)
    (hkey : ∀ t ∈ v.val, AutomataBuilder.OverlapKeySourceSpecs.KeysCovered pw t)
    (hraw : ∀ t ∈ v.val, ∀ s : MTState, RawMember t s →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state) :
    AutomataBuilder.OverlapKeySourceSpecs.KeysCovered pw r := by
  intro s hs
  obtain ⟨t, ht, h' | h'⟩ := keyMem_merge_rev v r h s hs
  · exact hkey t ht s h'
  · exact hraw t ht s h'

end AutomataBuilder.OverlapMergeReverseSpecs
