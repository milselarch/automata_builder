/-
The overlap analysis' round, at the key level: **the phases that remove keys**, backwards.

`OverlapKeySourceSpecs` (`hkeys`, session 114) closed the seed: every key of the builder's initial
relation is `(tape_no, VOID_STATE)`.  The relation `compile_tapes` is handed is then obtained by
running rounds (`transition_overlaps`) and `merge`, and those phases *remove* keys
(`transition_overlaps_loop1` deletes `disappeared_states`, `apply_whitelist` prunes the offset sets,
`merge` unions rows).  So carrying "every key is covered by `pw`" forward to the final relation
needs the direction the tree had never stated: the *output*'s keys are among the *input*'s.

| lemma | content |
|---|---|
| `lookupBy_map_snd` | rescanning a list whose second components were rewritten finds the same keys |
| `keyMem_deleteState_rev` (§1) | **`delete_state` only removes**: every key of the output is a key of the input |
| `keyMem_transitionLoop1_rev` (§1) | hence the disposal loop: every key of the output is an input key or a disappeared state |
| `keyMem_removeOverlapsFor_rev` (§2) | `remove_overlaps_for`, backwards: the only states it can add are its two endpoints |
| (*finding*) `Mentioned` | the invariant the `apply_whitelist` half needs is "a key **or** a row member" — see below |
| `keyMem_applyWhitelistLoop0Loop0Loop0_rev` (§3) | the innermost loop of `apply_whitelist`: output keys are input keys, the source state, or one of the walked target states |
| `touch_set_mentioned` (§4) | **`touch` hands out a set `self` already had**: every member of the returned set is `Mentioned` by `self` (so the walked targets are `Mentioned`) |

This is the dual of `OverlapKeyRoundSpecs.keyMem_{deleteState_of_ne,transitionLoop1}`, and it is
cheaper than the survival direction: `KeyMem` is membership in the key list
(`WhitelistContentSpecs.keysMem_iff_mem`), so the whole of `delete_state` is
`_removeEntries`'s `∃ v', lookupBy … es = some v'` half (`OverlapKeyRoundSpecs.removeEntries_lookup`),
with no duplicate-freeness hypothesis (`KeyNodup` is *not* needed here, unlike
`btreeRemove_keyFacts`).

**The finding of this module (why the chain cannot stay at the key level).**  A pure key-level
reverse does *not* compose: `apply_whitelist` calls `remove_overlaps_for src tgt off` where `tgt` is
a **member of `src`'s row** (the `offset_states` it builds from `touch`'s `bs`), not a key of the
relation.  `remove_overlaps_for`'s first two steps are `touch_state src` / `touch_state tgt`, and
`touch_state` is `entry.or_default` on the outer map: so `tgt` gets a row and becomes a **new key
that was only ever a row member**.  Hence the invariant that can travel backwards is

    Mentioned r s := KeyMem r s ∨ ∃ p ∈ r.overlaps.entries, s ∈ p.2.elems

("`s` is a key *or* a row member").  This is where the §36c coherence reappears in the *reverse*
direction: row members are exactly the **targets of the relation's triples**, i.e. the states the
products write, so `Mentioned`-coverage is what `hws` (`WritesCovered pw sem`, session 109) is
about.  The reverse chain therefore needs no semantic hypothesis beyond `hws` — but it needs `hws`
**at every round's relation**, not only at the end.

**What is not here yet** (the next session's list, in the order it blocks):

1. **`apply_whitelist`**, in the `Mentioned` form.  The innermost loop is
   `keyMem_applyWhitelistLoop0Loop0Loop0_rev` (§3); the two outer ones need, in addition:
   the iterated target states of `_loop0_loop0` are the members of `touch`'s returned set `bs`, so
   one wants `∀ s ∈ bs.elems, Mentioned self s` (a `touch`-membership lemma: `bs` is `self`'s row
   at `offset`, or `∅` when the offset is absent); and `_loop0` iterates the relation's own **keys**
   (`get whitelist_overlaps source_state`), which are `KeyMem in` by
   `OverlapKeyRoundSpecs.keyMem_{createWhitelistLoop0,create_whitelist_for_offset}`'s dual.
2. **`TapeOverlaps::merge`**, whose keys are the sources/targets of its inputs' mutex-free triples
   (`OverlapKeyFSMSpecs.tapeOverlaps_merge_key` is the survival half); the inclusion is
   `mergeLoop`-shaped and, again, has to land in `Mentioned`.
3. The round's composition (`transition_overlaps` = `loop0` (insertions, §6 of
   `OverlapKeySourceSpecs`) then `loop1` then `apply_whitelist`) into one statement, and the
   fixpoint over rounds (`OffZeroAccFixpointSpecs.{XAll, WfAll}` are the template).
-/
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.OverlapKeyRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.OverlapKeyRoundSpecs (removeEntries_lookup)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_nil vecIter_next_cons)

namespace AutomataBuilder.OverlapKeyReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global

/-! ## §1 The removals -/

/-- **Rewriting the second components keeps the key set**: rescanning
`es.map (fun p => (p.1, f p.2))` finds the same keys as `es` (with the value mapped by `f`). -/
theorem lookupBy_map_snd {K V W : Type _} (eq : K → K → Bool) (f : V → W) (k : K) :
    ∀ es : List (K × V),
      lookupBy eq k (es.map (fun p => (p.1, f p.2))) = (lookupBy eq k es).map f := by
  intro es
  induction es with
  | nil => simp [lookupBy]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, lookupBy]
    by_cases hc : eq k' k = true
    · simp [hc]
    · simp [hc, ih]

/-- **`delete_state` only removes**: every key of the output is a key of the input. -/
theorem keyMem_deleteState_rev (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    {s : MTState} (hm : KeyMem self' s) : KeyMem self s := by
  obtain ⟨m, hlk⟩ := hm
  obtain ⟨o, bm, hrm, hentries⟩ :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.deleteState_rows self state self' h
  rw [hentries, lookupBy_map_snd] at hlk
  obtain ⟨w, hw⟩ : ∃ w, lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s bm.entries = some w := by
    cases hlk' : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s bm.entries with
    | none => rw [hlk'] at hlk; simp at hlk
    | some w => exact ⟨w, rfl⟩
  -- the removal's own equation
  unfold alloc.collections.btree.map.BTreeMap.remove at hrm
  obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hrm
  obtain ⟨oo, es'⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  obtain ⟨-, hsome⟩ :=
    removeEntries_lookup automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd AutomataBuilder.KeyEqSpecs.mtStateBEq
      AutomataBuilder.KeyEqSpecs.mtStateBEq_iff AutomataBuilder.VecOrdSpecs.mtState_cmpEq
      state self.overlaps.entries oo es' hpr
  obtain ⟨w', hw'⟩ := hsome s w hw
  exact ⟨w', hw'⟩

/-- **The disposal loop**: every key of `transition_overlaps_loop1`'s output is a key of its input,
or one of the states it deleted. -/
theorem keyMem_transitionLoop1_rev :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      ∀ s : MTState, KeyMem r s → KeyMem overlaps s ∨ s ∈ l := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : overlaps = r := Result.ok_injective h
    rw [← hoi] at hm
    exact Or.inl hm
  | cons x tl ih =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rcases ih { elems := tl } rfl ov1 r h2 s hm with h' | h'
    · exact Or.inl (keyMem_deleteState_rev overlaps x ov1 h1 h')
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ## §2 `remove_overlaps_for` -/

/-- **`remove_overlaps_for`, backwards**: the only states it can *add* to the key set are its two
endpoints (the two `touch_state`s create their rows, and the `touch`es and the validation only
re-touch those same two). -/
theorem keyMem_removeOverlapsFor_rev (self : TO) (src tgt : MTState) (offset : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt offset
      = Result.ok r) :
    ∀ s : MTState, KeyMem r.2 s → KeyMem self s ∨ s = src ∨ s = tgt := by
  unfold automata.tape_overlaps.TapeOverlaps.remove_overlaps_for at h
  obtain ⟨bm, tsb, h1, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm : OffMap) (tsb : OffMap → TO) => (do
        let self1 := tsb bm
        let (bm1, touch_state_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch_state self1 tgt
        let self2 := touch_state_back1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src offset
        let self3 := touch_back bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h
  obtain ⟨bm1, tsb1, h3, h4⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm1 : OffMap) (tsb1 : OffMap → TO) => (do
        let self2 := tsb1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src offset
        let self3 := touch_back bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h2
  -- the four `touch`es and the removal, peeled step by step
  obtain ⟨bs, tb, h5, h6⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs : MTSSet) (tb : MTSSet → TO) => (do
        let self3 := tb bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨bs1, tb1, h9, h10⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs1 : MTSSet) (tb1 : MTSSet → TO) => (do
        let self4 := tb1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h8
  obtain ⟨bs2, tb2, h11, h12⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs2 : MTSSet) (tb2 : MTSSet → TO) => (do
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := tb2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := tb2 bs3
             Result.ok (false, self5))) h10
  obtain ⟨b, bs3, h13, h14⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (b : Bool) (bs3 : MTSSet) => (if b
        then (do
          let self5 := tb2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))
        else (do
          let self5 := tb2 bs3
          Result.ok (false, self5)))) h12
  -- the two `touch_state`s touch `src`/`tgt`; the `touch`es re-touch them; the validation
  -- touches `src`.  So nothing outside `{src, tgt}` can appear.
  have step1 : ∀ s : MTState, KeyMem (tsb bm) s → KeyMem self s ∨ s = src ∨ s = tgt := by
    intro s h'
    rcases (AutomataBuilder.OverlapKeyLoopSpecs.keyMem_touchState self src bm tsb h1 bm s).mp
      h' with h'' | h''
    · exact Or.inl h''
    · exact Or.inr (Or.inl h'')
  have step2 : ∀ s : MTState, KeyMem (tsb1 bm1) s → KeyMem self s ∨ s = src ∨ s = tgt := by
    intro s h'
    rcases (AutomataBuilder.OverlapKeyLoopSpecs.keyMem_touchState (tsb bm) tgt bm1 tsb1 h3 bm1
      s).mp h' with h'' | h''
    · exact step1 s h''
    · exact Or.inr (Or.inr h'')
  have step3 : ∀ s : MTState, KeyMem (tb bs) s → KeyMem self s ∨ s = src ∨ s = tgt := by
    intro s h'
    rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack (tsb1 bm1) src offset bs tb h5 bs
      s).mp h' with h'' | h''
    · exact step2 s h''
    · exact Or.inr (Or.inl h'')
  have step4 : ∀ s : MTState, KeyMem (tb1 bs1) s → KeyMem self s ∨ s = src ∨ s = tgt := by
    intro s h'
    rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack (tb bs) tgt i bs1 tb1 h9 bs1
      s).mp h' with h'' | h''
    · exact step3 s h''
    · exact Or.inr (Or.inr h'')
  have step5 : ∀ s : MTState, KeyMem (tb2 bs3) s → KeyMem self s ∨ s = src ∨ s = tgt := by
    intro s h'
    rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack (tb1 bs1) src offset bs2 tb2 h11 bs3
      s).mp h' with h'' | h''
    · exact step4 s h''
    · exact Or.inr (Or.inl h'')
  intro s hs
  cases b with
  | false =>
    have hr : r.2 = tb2 bs3 := by
      rw [show r = (false, tb2 bs3) from (Result.ok_injective h14).symm]
    rw [hr] at hs
    exact step5 s hs
  | true =>
    -- the mutual-exclusion-free branch: one more `touch`, a removal, and a validation
    obtain ⟨bs4, tb3, h15, h16⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (bs4 : MTSSet) (tb3 : MTSSet → TO) => (do
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := tb3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))) h14
    obtain ⟨_, bs5, h17, h18⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (_ : Bool) (bs5 : MTSSet) => (do
          let self6 := tb3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))) h16
    obtain ⟨self6, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    have hr : r.2 = self6 := by
      rw [show r = (true, self6) from (Result.ok_injective h22).symm]
    rw [hr] at hs
    rcases (AutomataBuilder.OverlapKeySpecs.keyMem_validate (tb3 bs5) src self6 h19 s).mp hs with
      h' | h'
    · rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack (tb2 bs3) tgt i bs4 tb3 h15 bs5
        s).mp h' with h'' | h''
      · exact step5 s h''
      · exact Or.inr (Or.inr h'')
    · exact Or.inr (Or.inl h')

/-! ## §3 The invariant `apply_whitelist` needs: keys **or** row members -/

/-- A state is **mentioned** by a relation when it is a key, or a member of one of the relation's
rows.  This is the invariant that travels backwards through `apply_whitelist`: its
`remove_overlaps_for src tgt off` calls have `tgt` ranging over *row members* of `src`, and the
`touch_state` they start with makes such a `tgt` a new key.  Row members are exactly the targets of
the relation's triples, i.e. the states the products write, so `Mentioned`-coverage is what
`WritesCovered`/`hws` provides. -/
def Mentioned (r : TO) (s : MTState) : Prop :=
  KeyMem r s ∨ ∃ p ∈ r.overlaps.entries, ∃ q ∈ p.2.entries, s ∈ q.2.elems

/-- A key is mentioned. -/
theorem mentioned_of_keyMem {r : TO} {s : MTState} (h : KeyMem r s) : Mentioned r s :=
  Or.inl h

/-- **`apply_whitelist`'s innermost loop, backwards**: the keys of the output are keys of the input,
or its source state, or one of the target states it walked. -/
theorem keyMem_applyWhitelistLoop0Loop0Loop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ s : MTState, KeyMem r s → KeyMem self s ∨ s = source_state ∨ s ∈ l := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : self = r := Result.ok_injective h
    rw [← hoi] at hs
    exact Or.inl hs
  | cons x tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true =>
      rcases ih it1 hval self verbose source_state wos offset wot r h2 s hs with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false =>
        rcases ih it1 hval self verbose source_state wos offset wot r h3 s hs with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))
      | true =>
        -- the verbose print, then the removal
        obtain ⟨it2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        have hiter2 : it2.val = tl := by
          by_cases hvb : verbose
          · rw [if_pos hvb] at h4
            obtain ⟨a, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
            obtain ⟨a1, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
            obtain ⟨a2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
            obtain ⟨a3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
            obtain ⟨u, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
            have : it1 = it2 := Result.ok_injective h15
            rw [← this]
            exact hval
          · rw [if_neg hvb] at h4
            have : it1 = it2 := Result.ok_injective h4
            rw [← this]
            exact hval
        obtain ⟨brm, self1, h5', h6⟩ :=
          AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
            (k := fun (_ : Bool) (self1 : TO) =>
              automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 it2 self1
                verbose source_state wos offset wot) h5
        rcases ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s hs with h' | h' | h'
        · rcases keyMem_removeOverlapsFor_rev self source_state x offset (brm, self1) h5' s h' with
            h'' | h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
          · exact Or.inr (Or.inr (h''.symm ▸ List.mem_cons_self))
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))

/-! ## §4 The leaf the offset loop needs: `touch`'s handed-out set is a row of the input -/

/-- **`touch` hands out a set that `self` already had**: the set it returns is `self`'s row for that
state at that offset (`∅` when either the state or the offset is absent).  Hence every member of it
is `Mentioned` by `self` — which is what `apply_whitelist`'s offset loop consumes. -/
theorem touch_set_mentioned (self : TO) (st : MTState) (off : Std.I64)
    (bs : MTSSet) (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb)) :
    ∀ s : MTState, s ∈ bs.elems → Mentioned self s := by
  intro s hs
  cases hk : AutomataBuilder.BTreeEntrySpecs.entryIndexBy
      AutomataBuilder.KeyEqSpecs.mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk] at h
    obtain ⟨hbs, -⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h)
    have hnil : bs.elems = [] := by rw [← hbs]; rfl
    rw [hnil] at hs
    cases hs
  | some p =>
    obtain ⟨bm, i⟩ := p
    cases hk2 : AutomataBuilder.BTreeEntrySpecs.entryIndexBy
        AutomataBuilder.MapSpecs.eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk
        hk2] at h
      obtain ⟨hbs, -⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h)
      have hnil : bs.elems = [] := by rw [← hbs]; rfl
      rw [hnil] at hs
      cases hs
    | some q =>
      obtain ⟨bs', j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs' j hk
        hk2] at h
      obtain ⟨hbs, -⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h)
      obtain ⟨pre, post, hes, -, -⟩ :=
        AutomataBuilder.WhitelistContentSpecs.entryIndexBy_some_decomp
          AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.KeyEqSpecs.mtStateBEq_iff st hk
      obtain ⟨pre2, post2, hes2, -, -⟩ :=
        AutomataBuilder.WhitelistContentSpecs.entryIndexBy_some_decomp
          AutomataBuilder.MapSpecs.eqI64 AutomataBuilder.TapeOverlapsTripleSpecs.eqI64_iff off hk2
      refine Or.inr ⟨(st, bm), ?_, (off, bs'), ?_, ?_⟩
      · rw [hes]; exact List.mem_append_right _ List.mem_cons_self
      · rw [hes2]; exact List.mem_append_right _ List.mem_cons_self
      · simp only []
        rw [← hbs] at hs
        exact hs

end AutomataBuilder.OverlapKeyReverseSpecs
