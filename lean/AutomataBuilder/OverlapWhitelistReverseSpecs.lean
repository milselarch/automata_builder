/-
`TapeOverlaps::create_whitelist_for_offset`, backwards at the key level.

`compile_tapes` ends the overlap analysis with `TapeOverlapsFSM::merge` and then
`create_whitelist_for_offset global_overlaps 0`: the projection into the whitelist's
`MultiTapeStatesMap` **re-`touch`es every key** of the relation it walks
(`OverlapKeyRoundSpecs.keyMem_create_whitelist_for_offset` is the survival half: every key of the
input is a key of the output).  The `hkeys` chain needs the other direction — a key of the
*written-back* relation is a key of the relation it was computed from:

| lemma | content |
|---|---|
| `keyMem_createWhitelistLoop0_rev` (§1) | one pass of the loop: keys of the result are keys of the input, given that the walked states are already keys |
| **`keyMem_create_whitelist_for_offset_rev`** (§2) | **the projection**: `KeyMem (whitelist projection) s → KeyMem r s` |

Why the walked list is needed: each step is `touch self x off` followed by the write-back `tb bs`,
and `keyMem_touchBack` (`OverlapKeySpecs`) says

    KeyMem (tb x) s ↔ KeyMem self s ∨ s = st

so the *only* new keys a step can add are the walked state itself (`st`, the loop's current
`source_state`) — which is a key of the relation the walk started from (`keys_collect`,
`OverlapKeyReverseSpecs` §5).  Keys also never disappear (`keyMem_touchBack_old`), which is what
makes the induction go through: the remaining list stays a list of keys of the *current*
write-back, so the induction hypothesis applies at each step.

The `Mentioned`-level statement is deliberately not proved: the final `hkeys` consumer
(`SameWritesEndpointCombosSpecs`' `hkeys`) is a statement about `overlaps.overlaps.entries`, i.e.
about the *key set*, and the merge's reverse (`OverlapMergeReverseSpecs.keyMem_merge_rev`) lands in
`KeyMem ∨ RawMember` — no raw row member of the *whitelisted* relation is ever needed.
-/
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.OverlapKeyRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_nil vecIter_next_cons)

namespace AutomataBuilder.OverlapWhitelistReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap

abbrev WKeysT := alloc.collections.btree.map.Keys MTState OffMap
abbrev WKeysInst :=
  alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTState OffMap
abbrev WClosure := automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset.closure
abbrev WClosureInst :=
  automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev WMapT := core.iter.adapters.map.Map WKeysT WClosure

/-! ## §1 The loop, backwards

The loop is `for source_state in source_states { let (bs, touch_back) = touch self source_state
offset; project bs; self = touch_back bs }`; `touch` is applied to the *current* relation, but its
write-back only ever *adds* keys, so the walked list (the starting relation's keys) stays a list of
keys all the way down. -/

/-- **`create_whitelist_for_offset_loop0`, backwards**: every key of the write-back is a key of the
relation the walk started from.  The side condition is exactly "the walked states are keys of the
starting relation" — at the call site they are its key list (`keys_collect`). -/
theorem keyMem_createWhitelistLoop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (offset : Std.I64) (whitelist : MTStatesMap) (r : MTStatesMap × TO),
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 iter self offset
          whitelist = Result.ok r →
      (∀ x : MTState, x ∈ l → KeyMem self x) →
      ∀ s : MTState, KeyMem r.2 s → KeyMem self s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self offset whitelist r h hkeys s hs
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = (whitelist, self) := (Result.ok_injective h).symm
    rw [hr] at hs
    exact hs
  | cons x tl ih =>
    intro iter hiter self offset whitelist r h hkeys s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨p, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨it2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨wl1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    -- the recursion runs on the write-back `tb bs`, whose keys are the ones it was handed
    have hkeys' : ∀ y : MTState, y ∈ tl → KeyMem (tb bs) y :=
      fun y hy =>
        AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h1 bs
          (hkeys y (List.mem_cons_of_mem _ hy))
    have h' : KeyMem (tb bs) s := ih it1 hval (tb bs) offset wl1 r h6 hkeys' s hs
    -- a key of the write-back is an old key, or the touched state (a walked key)
    rcases (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self x offset bs tb h1 bs
      s).mp h' with h'' | h''
    · exact h''
    · rw [h'']
      exact hkeys x (List.mem_cons_self)

/-- The projection's `map` closure is the identity (`keys()` hands it a state and it hands it
back). -/
theorem wClosure_call_mut (c : WClosure) (x : MTState) :
    WClosureInst.call_mut c x = Result.ok (x, c) := rfl

/-- **`keys().map(id).collect::<Vec<_>>()` is the key list**, for the projection's own closure
(`OverlapKeyReverseSpecs.keys_collect` is the same lemma at `apply_whitelist`'s). -/
theorem wKeys_collect (l : List MTState) (c : WClosure) (v : alloc.vec.Vec MTState)
    (h : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator WKeysInst WClosureInst)
          (core.iter.traits.collect.FromIteratorVec MTState)
          ({ iter := ({ keys := l } : WKeysT), f := c } : WMapT)
        = Result.ok v) :
    v.val = l := by
  by_cases hlen : l.length ≤ Std.Usize.max
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator WKeysInst WClosureInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ keys := l } : WKeysT), f := c } : WMapT)
        = Result.ok (alloc.vec.Vec.from l hlen) from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [AutomataBuilder.OverlapKeyReverseSpecs.iterToList_map_keys WClosureInst id c
        (fun x => wClosure_call_mut c x) l []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_pos hlen]] at h
    have hv : v = alloc.vec.Vec.from l hlen := (Result.ok_injective h).symm
    rw [hv]
    simp [alloc.vec.Vec.from_val]
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator WKeysInst WClosureInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ keys := l } : WKeysT), f := c } : WMapT)
        = Result.fail Error.panic from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [AutomataBuilder.OverlapKeyReverseSpecs.iterToList_map_keys WClosureInst id c
        (fun x => wClosure_call_mut c x) l []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_neg hlen]] at h
    simp at h

/-! ## §2 The projection -/

/-- **`create_whitelist_for_offset`, backwards**: the whitelist projection cannot lose a key.  The
prefix (`keys → map → collect`) is `OverlapKeyReverseSpecs.keys_collect`, its closure the identity
(`wClosure_call_mut`), and the walk is over the relation's own key list. -/
theorem keyMem_create_whitelist_for_offset_rev (self : TO) (offset : Std.I64)
    (r : MTStatesMap × TO)
    (h : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
      = Result.ok r) :
    ∀ s : MTState, KeyMem r.2 s → KeyMem self s := by
  intro s hs
  unfold automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset at h
  obtain ⟨wl, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨k, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ss, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  -- the three prefix steps: the key iterator, its identity map, and the collect
  have hk : k = ({ keys := keysOf self.overlaps.entries } : WKeysT) :=
    (Result.ok_injective h3).symm
  have hmk : m = ({ iter := ({ keys := keysOf self.overlaps.entries } : WKeysT), f := (() : WClosure) } : WMapT) := by
    rw [← hk]
    exact (Result.ok_injective h5).symm
  have hss : ss.val = keysOf self.overlaps.entries := by
    rw [hmk] at h7
    exact wKeys_collect (keysOf self.overlaps.entries) () ss h7
  have hval : iter.val = ss.val := by
    rw [show iter = ⟨ss.slice⟩ from (Result.ok_injective (h9 :
      alloc.vec.IntoIteratorVec.into_iter ss = Result.ok iter)).symm]
  refine keyMem_createWhitelistLoop0_rev ss.val iter hval self offset wl r h10 ?_ s hs
  intro x hx
  refine (keysMem_iff_mem self.overlaps.entries x).mpr ?_
  rw [← hss]
  exact hx

end AutomataBuilder.OverlapWhitelistReverseSpecs
