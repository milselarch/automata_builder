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
| (*finding*) `Mentioned` (§3) | the invariant the reverse chain needs is "a key **or** a triple target" — see below |
| `touch_set_mentioned` (§3) | **`touch` hands out a set `self` already had**: every member of the returned set is `Mentioned` by `self` |
| `mentioned_touchBack_rev` (§3) | a `touch` write-back mentions nothing new past the touched state and the set it is handed |
| `mentioned_removeOverlapsFor_rev` (§3) | the removal at the `Mentioned` level (key level §2, triple level from the triple layer's `_subset`) |
| `keyMem_applyWhitelistLoop0Loop0Loop0_rev` (§4) | the innermost loop of `apply_whitelist`: output keys are input keys, the source state, or one of the walked target states |
| `mentioned_applyWhitelistLoop0Loop0Loop0_rev` (§4) | the same at the `Mentioned` level |
| `mentioned_applyWhitelistLoop0Loop0_rev` (§4) | the offset loop, backwards: only the source state can be added (the walked targets are `touch`'s `bs`) |
| `mentioned_applyWhitelistLoop0_rev` (§4) | the source-state loop, backwards: it iterates the relation's own keys |
| `keys_collect` (§5) | the `keys().map(id).collect()` prefix is the relation's key list |
| **`mentioned_apply_whitelist_rev`** (§5) | **`apply_whitelist`, backwards**: every state the output mentions is mentioned by the input |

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

    Mentioned r s := KeyMem r s ∨ ∃ s0 o, Triple r s0 s o

("`s` is a key *or* the target of a triple" — the triple form of s114's "row member"; the two are
the same set of states under `Wf`'s `KeyNodup`, and the triple form is the one the triple layer
computes with, and the one a `touch` can *produce* — see §3).  This is where the §36c coherence
reappears in the *reverse* direction: the targets of a relation's triples are exactly the states
the products write, so `Mentioned`-coverage is what `hws` (`WritesCovered pw sem`, session 109) is
about.  The reverse chain therefore needs no semantic hypothesis beyond `hws` — but it needs `hws`
**at every round's relation**, not only at the end.

**The rest of the chain lives in the two sibling modules.**

* `OverlapMergeReverseSpecs` — `TapeOverlaps::merge` backwards (`keyMem_merge_rev`: a key of a
  union is a key *or a raw row member* of one of the merged relations, `RawMember`/`MentionedList`
  here; and `keysCovered_merge`).  Merge is where the **raw** form of a row member is what is
  available — the loops walk the raw entry lists — and the raw form is also what a coverage
  hypothesis at the fixpoint is stated over, so no nodup bridge is needed anywhere in the chain.
* `OverlapRoundReverseSpecs` — the round `transition_overlaps` backwards
  (`mentioned_transitionOverlaps_rev`: old mention, or `AllowedRound`, or a disappeared state) and
  its induced step for the fixpoint (`MentionedCovered`/`mentionedCovered_round_rev`).

What is *not* here: the fixpoint over rounds itself (`compile_tapes`' loop over
`transition_overlaps`, `OffZeroAccFixpointSpecs.{XAll, WfAll}` are the template), and the insert's
reachability residue (s100 finding 4, `sat g g = .Ok true` per group path).
-/
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.OverlapKeyRoundSpecs
import AutomataBuilder.TapeOverlapsTripleRemoveSpecs
import AutomataBuilder.TapeOverlapsRoundOccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.OverlapKeyRoundSpecs (removeEntries_lookup)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_nil vecIter_next_cons)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)

namespace AutomataBuilder.OverlapKeyReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global

abbrev AKeysT := alloc.collections.btree.map.Keys MTState OffMap
abbrev AKeysInst :=
  alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTState OffMap
abbrev AClosure := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure
abbrev AClosure1 := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1
abbrev AClosureInst :=
  automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev AMapT := core.iter.adapters.map.Map AKeysT AClosure
noncomputable abbrev AMapInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := AKeysT) (F := AClosure) (B := MTState) (Clause0_Item := MTState) AKeysInst AClosureInst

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

/-! ## §3 The invariant the reverse half needs: keys **or** triple targets -/

/-- A state is **mentioned** by a relation when it is a key, or the target of one of the relation's
triples.

This is the invariant that travels backwards through `apply_whitelist`: its
`remove_overlaps_for src tgt off` calls have `tgt` ranging over *row members* of `src` (exactly the
set `touch` hands out), and the `touch_state`s a removal starts with make such a `tgt` a **new
key** that the input relation did not have — so the key set alone is not preserved backwards.

The second disjunct is the *triple* form of "row member".  s114 stated it as the raw list

    ∃ p ∈ r.overlaps.entries, ∃ q ∈ p.2.entries, s ∈ q.2.elems

which is the same set of states (`lookupBy` finds the pair whenever the keys are `KeyNodup`, i.e.
under `Wf`; the bridge is the nodup-requiring direction, and nothing in the reverse chain needs
it).  The reverse chain needs the *triple* form, for two reasons:

* the triple layer already computes with it (`touchBack_triple_{self,other_state,other_off}_iff`,
  `removeOverlapsFor_triple_subset`, `applyWhitelistLoop0{Loop0,Loop0Loop0}_subset`), so the
  removals' reverse direction is free at this level, with no peel of its own;
* and — unlike the raw form — it can be *produced* from nothing but a set membership
  (`touch_triple_slot_iff`), which is exactly what `touch`'s leaf has to do.

Row members are the targets of the relation's triples, i.e. the states the products write, so
`Mentioned`-coverage is what `WritesCovered`/`hws` (session 109) is about. -/
def Mentioned (r : TO) (s : MTState) : Prop :=
  KeyMem r s ∨ ∃ (s0 : MTState) (o : Std.I64), Triple r s0 s o

/-- A key is mentioned. -/
theorem mentioned_of_keyMem {r : TO} {s : MTState} (h : KeyMem r s) : Mentioned r s :=
  Or.inl h

/-- The **raw (list) form** of a row member: `s` occurs in the inner set of some offset of some
row of the relation.  This is the form the *merge* loops consume — they walk the raw entry lists
of the relations they union, so the only thing they can prove about the states they insert is this
`∃ p ∈ entries, ∃ q ∈ p.2.entries` — and it needs no lookup at all.  `Mentioned`'s row-member
disjunct (a triple target) implies it (`rawMember_of_triple`); the converse needs the key and
offset distinctness that `Wf` carries. -/
def RawMember (r : TO) (s : MTState) : Prop :=
  ∃ p ∈ r.overlaps.entries, ∃ q ∈ p.2.entries, s ∈ q.2.elems

/-- A triple's target is a raw row member. -/
theorem rawMember_of_triple {r : TO} {s0 x : MTState} {o : Std.I64} (h : Triple r s0 x o) :
    RawMember r x := by
  obtain ⟨om, ts, hom, hts, hx⟩ := h
  obtain ⟨p, hp, hpv⟩ :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_exists_mem
      AutomataBuilder.KeyEqSpecs.mtStateBEq s0 r.overlaps.entries om hom
  obtain ⟨q, hq, hqv⟩ :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_exists_mem
      AutomataBuilder.MapSpecs.eqI64 o om.entries ts hts
  exact ⟨p, hp, q, by rw [hpv]; exact hq, by rw [hqv]; exact hx⟩

/-- A mentioned state is a key or a raw row member.  (The *converse* implication is the one that
needs `Wf`: a raw member is a triple target only if the lookups cannot land on an earlier entry
of the same key.) -/
theorem mentionedList_of_mentioned {r : TO} {s : MTState} (h : Mentioned r s) :
    KeyMem r s ∨ RawMember r s := by
  rcases h with hk | ⟨s0, o, ht⟩
  · exact Or.inl hk
  · exact Or.inr (rawMember_of_triple ht)

/-- A triple's target is mentioned. -/
theorem mentioned_of_triple {r : TO} {s0 s : MTState} {o : Std.I64} (h : Triple r s0 s o) :
    Mentioned r s :=
  Or.inr ⟨s0, o, h⟩

/-- **`touch` hands out a set that mentions nothing new**: the set it returns is `self`'s slot at
that offset (`∅` when either the state or the offset is absent), so every member of it is the
target of a triple of `self` — which is what `apply_whitelist`'s offset loop consumes. -/
theorem touch_set_mentioned (self : TO) (st : MTState) (off : Std.I64)
    (bs : MTSSet) (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb)) :
    ∀ s : MTState, s ∈ bs.elems → Mentioned self s :=
  fun s hs => mentioned_of_triple
    ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff self st off bs tb h
      s).mpr hs)

/-- **A `touch` write-back mentions nothing new** past the state it touched and the set it is
handed: it rewrites exactly the slot `(st, off)` and leaves every other row alone. -/
theorem mentioned_touchBack_rev (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTSSet) {s : MTState} (hm : Mentioned (tb x) s) :
    Mentioned self s ∨ s = st ∨ s ∈ x.elems := by
  rcases hm with hk | ⟨s0, o, ht⟩
  · rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self st off bs tb h x s).mp hk with
      h' | h'
    · exact Or.inl (mentioned_of_keyMem h')
    · exact Or.inr (Or.inl h')
  · by_cases hs : AutomataBuilder.KeyEqSpecs.mtStateBEq s0 st = true
    · have hs' : s0 = st := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s0 st).mp hs
      subst s0
      by_cases ho : MapSpecs.eqI64 o off = true
      · have ho' : o = off := (AutomataBuilder.TapeOverlapsTripleSpecs.eqI64_iff o off).mp ho
        subst o
        exact Or.inr (Or.inr
          ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff self st off bs
            tb h x s).mp ht))
      · have ho' : MapSpecs.eqI64 o off = false := by
          cases h' : MapSpecs.eqI64 o off with
          | false => rfl
          | true => exact absurd h' ho
        exact Or.inl (mentioned_of_triple
          ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_off_iff self st off
            bs tb h x s o ho').mp ht))
    · have hne : AutomataBuilder.KeyEqSpecs.mtStateBEq s0 st = false := by
        cases h' : AutomataBuilder.KeyEqSpecs.mtStateBEq s0 st with
        | false => rfl
        | true => exact absurd h' hs
      exact Or.inl (mentioned_of_triple
        ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_state_iff self st s0
          off bs tb h x s o hne).mp ht))

/-- **`remove_overlaps_for`, backwards, at the `Mentioned` level**: the only states it can add are
its two endpoints.  Key level: §2 (`keyMem_removeOverlapsFor_rev`); triple level: a removal only
shrinks the relation (`removeOverlapsFor_triple_subset`). -/
theorem mentioned_removeOverlapsFor_rev (self : TO) (src tgt : MTState) (offset : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt offset
      = Result.ok r)
    {s : MTState} (hm : Mentioned r.2 s) :
    Mentioned self s ∨ s = src ∨ s = tgt := by
  rcases hm with hk | ⟨s0, o, ht⟩
  · rcases keyMem_removeOverlapsFor_rev self src tgt offset r h s hk with h' | h' | h'
    · exact Or.inl (mentioned_of_keyMem h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · exact Or.inl (mentioned_of_triple
      (AutomataBuilder.TapeOverlapsTripleRemoveSpecs.removeOverlapsFor_triple_subset self src tgt
        offset r h ht))

/-! ## §4 `apply_whitelist`'s loops, backwards -/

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

/-- **The innermost loop at the `Mentioned` level** (the key level plus the triple level: the only
relation-changing call in the body is the removal of the two endpoints). -/
theorem mentioned_applyWhitelistLoop0Loop0Loop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ s : MTState, Mentioned r s → Mentioned self s ∨ s = source_state ∨ s ∈ l := by
  intro l iter hiter self verbose source_state wos offset wot r h s hm
  rcases hm with hk | ⟨s0, o, ht⟩
  · rcases keyMem_applyWhitelistLoop0Loop0Loop0_rev l iter hiter self verbose source_state wos
      offset wot r h s hk with h' | h' | h'
    · exact Or.inl (mentioned_of_keyMem h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · exact Or.inl (mentioned_of_triple
      (AutomataBuilder.TapeOverlapsTripleRemoveSpecs.applyWhitelistLoop0Loop0Loop0_subset l iter
        hiter self verbose source_state wos offset wot r h s0 s o ht))

/-- **`apply_whitelist`'s offset loop, backwards**: it walks the slots of *one* source state's row
(whose members `touch` hands out), calling the innermost loop on the relation its own `touch`
produced.  So the only state it can add is the source state itself. -/
theorem mentioned_applyWhitelistLoop0Loop0_rev :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ s : MTState, Mentioned r s → Mentioned self s ∨ s = source_state := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : OffIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hm
    exact Or.inl hm
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : OffIter) = Result.ok (some (off, wos), { entries := rest }) := by
      rw [show iter = ({ entries := ((off, wos) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    -- the `touch` of the source state, then the two collected vectors
    obtain ⟨p, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨os_, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨i1, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨m1, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
    obtain ⟨wot, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
    obtain ⟨iter2, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    obtain ⟨self1, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
    -- the states the innermost loop walks are the members of the set `touch` handed out
    have hi : i = ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective (h3 : alloc.collections.btree.set.BTreeSet.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs = Result.ok i)).symm
    have hmk : m = ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := (() : AClosure1) } : core.iter.adapters.map.Map _ _) := by
      rw [← hi]
      exact (Result.ok_injective (h5 : core.iter.traits.iterator.Iterator.map.default
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
        (automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState)
        i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hmk] at h7
      exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    rcases ih { entries := rest } rfl self1 verbose source_state r h18 s hm with h' | h'
    · rcases mentioned_applyWhitelistLoop0Loop0Loop0_rev bs.elems iter2 hiter2val (tb bs) verbose
        source_state wos off wot self1 h17 s h' with h'' | h'' | h''
      · rcases mentioned_touchBack_rev self source_state off bs tb h1 bs h'' with h3' | h3' | h3'
        · exact Or.inl h3'
        · exact Or.inr h3'
        · exact Or.inl (touch_set_mentioned self source_state off bs tb h1 s h3')
      · exact Or.inr h''
      · exact Or.inl (touch_set_mentioned self source_state off bs tb h1 s h'')
    · exact Or.inr h'

/-- **`apply_whitelist`'s source-state loop, backwards**: it iterates the relation's own keys and
only *reads* the whitelist (`get`), so the only states it can add are those keys. -/
theorem mentioned_applyWhitelistLoop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ s : MTState, Mentioned r s → Mentioned self s ∨ s ∈ l := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self whitelist_overlaps verbose r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hm
    exact Or.inl hm
  | cons x tl ih =>
    intro iter hiter self whitelist_overlaps verbose r h s hm
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨o1, -, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none =>
      rcases ih it1 hval self whitelist_overlaps verbose r h2 s hm with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | some wsos =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      rcases ih it1 hval self1 whitelist_overlaps verbose r h6 s hm with h' | h'
      · rcases mentioned_applyWhitelistLoop0Loop0_rev iter2.entries iter2 rfl self verbose x self1
          h5 s h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (h''.symm ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ## §5 The prefix: `keys → map → collect` is the relation's key list -/

/-- `apply_whitelist`'s map closure is the identity. -/
theorem aClosure_call_mut (c : AClosure) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut
      c x = Result.ok (x, c) := rfl

/-- One step of the `map` adapter over the key iterator. -/
theorem aMap_next_cons {B : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F MTState B) (φ : MTState → B) (f : F)
    (hf : ∀ (x : MTState), fnInst.call_mut f x = Result.ok (φ x, f))
    (x : MTState) (rest : List MTState) :
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst fnInst).next
        ({ iter := ({ keys := x :: rest } : AKeysT), f := f } : core.iter.adapters.map.Map _ F) =
      Result.ok (some (φ x),
        ({ iter := ({ keys := rest } : AKeysT), f := f } : core.iter.adapters.map.Map _ F)) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq]
  simp [hf]

/-- The exhausted step of the `map` adapter over the key iterator. -/
theorem aMap_next_nil {B : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F MTState B) (f : F) :
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst fnInst).next
        ({ iter := ({ keys := ([] : List MTState) } : AKeysT), f := f } :
          core.iter.adapters.map.Map _ F) =
      Result.ok (none,
        ({ iter := ({ keys := ([] : List MTState) } : AKeysT), f := f } :
          core.iter.adapters.map.Map _ F)) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq]
  simp

/-- **The fold over `keys().map(id)` collects the key list.** -/
theorem iterToList_map_keys {B : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F MTState B) (φ : MTState → B) (f : F)
    (hf : ∀ (x : MTState), fnInst.call_mut f x = Result.ok (φ x, f)) :
    ∀ (l : List MTState) (acc : List B),
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst fnInst)
            ({ iter := ({ keys := l } : AKeysT), f := f } : core.iter.adapters.map.Map _ F) acc
          = Result.ok (acc.reverse ++ l.map φ) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, aMap_next_nil fnInst f]
    simp
  | cons x rest ih =>
    intro acc
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, aMap_next_cons fnInst φ f hf x rest]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [ih]
    simp

/-- **`keys().map(id).collect::<Vec<_>>()` is the key list**: the `collect` of the key iterator. -/
theorem keys_collect (l : List MTState) (c : AClosure) (v : alloc.vec.Vec MTState)
    (h : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst AClosureInst)
          (core.iter.traits.collect.FromIteratorVec MTState)
          ({ iter := ({ keys := l } : AKeysT), f := c } : AMapT)
        = Result.ok v) :
    v.val = l := by
  by_cases hlen : l.length ≤ Std.Usize.max
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst AClosureInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ keys := l } : AKeysT), f := c } : AMapT)
        = Result.ok (alloc.vec.Vec.from l hlen) from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [iterToList_map_keys AClosureInst id c (fun x => aClosure_call_mut c x) l []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_pos hlen]] at h
    have hv : v = alloc.vec.Vec.from l hlen := (Result.ok_injective h).symm
    rw [hv]
    simp [alloc.vec.Vec.from_val]
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator AKeysInst AClosureInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ keys := l } : AKeysT), f := c } : AMapT)
        = Result.fail Error.panic from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [iterToList_map_keys AClosureInst id c (fun x => aClosure_call_mut c x) l []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_neg hlen]] at h
    simp at h

/-- **`apply_whitelist` itself, backwards**: its source states are the relation's own keys, so
every state the output mentions is mentioned by the input. -/
theorem mentioned_apply_whitelist_rev (self : TO) (whitelist_overlaps : TO) (verbose : Bool)
    (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r) :
    ∀ s : MTState, Mentioned r s → Mentioned self s := by
  intro s hm
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨ss, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  -- the three steps are the key iterator, its identity map, and the collect
  have hk : k = ({ keys := keysOf self.overlaps.entries } : AKeysT) :=
    (Result.ok_injective (h1 : alloc.collections.btree.map.BTreeMap.keys
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.overlaps
      = Result.ok k)).symm
  have hmk : m = ({ iter := ({ keys := keysOf self.overlaps.entries } : AKeysT), f := (() : AClosure) } : AMapT) := by
    rw [← hk]
    exact (Result.ok_injective (h3 : core.iter.traits.iterator.Iterator.map.default
      AKeysInst AClosureInst k () = Result.ok m)).symm
  have hss : ss.val = keysOf self.overlaps.entries := by
    rw [hmk] at h5
    exact keys_collect (keysOf self.overlaps.entries) () ss h5
  have hval : iter.val = ss.val := by
    rw [show iter = ⟨ss.slice⟩ from (Result.ok_injective (h7 :
      alloc.vec.IntoIteratorVec.into_iter ss = Result.ok iter)).symm]
  rcases mentioned_applyWhitelistLoop0_rev ss.val iter hval self whitelist_overlaps verbose r h8 s
    hm with h' | h'
  · exact h'
  · refine mentioned_of_keyMem ?_
    refine (AutomataBuilder.WhitelistContentSpecs.keysMem_iff_mem self.overlaps.entries s).mpr ?_
    rw [← hss]
    exact h'

end AutomataBuilder.OverlapKeyReverseSpecs
