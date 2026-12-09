/-
The overlap analysis' **insertion rounds**, at the key level.

`OverlapKeySpecs` specified the key effect of the two leaves the analysis runs
(`validate_mutual_overlaps_for`, `insert_direct_overlap`) and reduced `StatesClosed` to one fact
about the *write map* (`keyMem_reassignState`).  This module climbs one layer: the functions the
round actually calls.

| lemma | content |
|---|---|
| `touchState_absent` / `touchState_present` | the two value forms of `touch_state` (the state's own row, `Entry::or_default` on the outer map) |
| `keyMem_touchState` | `touch_state`'s write-back makes the state a key and keeps the old ones (uniform over both branches) |
| `hasTapeMutualExclusion_ok` | the gate of `insert_direct_overlap` is total (it is a pair of `==`/`!=` tests) |
| `keyMem_insertDirectOverlap_old` | **old keys survive** `insert_direct_overlap` in *both* its branches |
| `keyMem_validate_old` / `keyMem_validate_self` | (the same two, in the direction the loops consume) |
| `keyMem_validateSymmetric_old` | `validate_symmetric_overlaps_for` does not write at all (its result is `Unit`) |
| `keyMem_insertOverlapsForLoop_0..3` | the four sub-loops of `insert_overlaps_for`: keys are monotone |
| `keyMem_insertOverlapsForLoop0` | `insert_overlaps_for_loop0` (the offset loop): the two touched states are keys and the old keys survive |
| `keyMem_insertOverlapsFor` | **`insert_overlaps_for`: keys are monotone and both of its states are keys** — independent of the offset window, hence of which sub-loop runs |
| `keyMem_propagateOverlap` | **`propagate_overlap`: the same** (it is two `insert_overlaps_for` calls plus three no-ops) |

The point of the monotone form (rather than "the key set is exactly …") is that the analysis'
*only* job for `href` is to have the states the write map writes as keys
(`OverlapKeySpecs.exists_statesClosed_get_states_for_tape`), which is a lower bound: the loops
insert a great deal more (one key per state of every offset slot they walk) and there is no need
to describe that.

Note the four sub-loops of `insert_overlaps_for` (`_loop0_loop0..3`) have **syntactically
identical bodies** in `Funs.lean` (they differ only in their own name, which is the recursive
call); their proofs below are therefore the same script four times.  They exist because the
Rust loop is replicated in the four branches of the `min_offset`/`max_offset` match, and the
`propagate_overlap` caller always passes `some`/`some`, i.e. only `_loop1` and `_loop3` run.
-/
import AutomataBuilder.OverlapKeySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem)

namespace AutomataBuilder.OverlapKeyLoopSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global

abbrev emptyOffMap : OffMap := AutomataBuilder.TapeOverlapsSpecs.emptyOffMap
abbrev emptySet : MTSSet := AutomataBuilder.TapeOverlapsSpecs.emptySet

/-! ## §1 `touch_state`

`touch_state` is the outer half of `touch`: `BTreeMap::entry` + `Entry::or_default` on the
*state* map, with the row handed back for the caller to fill.  Both branches of the entry are
decided by `entryIndexBy`, so the value form is the same list surgery as `touch`'s, minus the
offset level. -/

/-- **`touch_state` on an absent state**: hands out the (default) empty row, and the write-back
appends the state's row. -/
theorem touchState_absent (self : TO) (state : MTState)
    (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries = none) :
    automata.tape_overlaps.TapeOverlaps.touch_state self state =
      Result.ok (emptyOffMap, fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries ++ [(state, bm')]⟩ : TOMap) } : TO)) := by
  simp only [automata.tape_overlaps.TapeOverlaps.touch_state]
  rw [btree_entry_eq _ _ AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq
    self.overlaps state, h]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
    emptyOffMap, AutomataBuilder.TapeOverlapsSpecs.emptyOffMap, entryBack_vacant,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- **`touch_state` on a present state**: hands out the stored row, and the write-back replaces
it in place (so the key set does not move). -/
theorem touchState_present (self : TO) (state : MTState) (bm : OffMap) (i : Nat)
    (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries
      = some (bm, i)) :
    automata.tape_overlaps.TapeOverlaps.touch_state self state =
      Result.ok (bm, fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries.set i (state, bm')⟩ : TOMap) } : TO)) := by
  simp only [automata.tape_overlaps.TapeOverlaps.touch_state]
  rw [btree_entry_eq _ _ AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq
    self.overlaps state, h]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp only [alloc.collections.btree.map.entry.Entry.or_default, entryBack_occupied,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- **`touch_state`'s write-back makes the state a key and keeps the old ones** (uniformly over
the two entry branches). -/
theorem keyMem_touchState (self : TO) (state : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self state = Result.ok (bm, back))
    (bm' : OffMap) (s : MTState) :
    KeyMem (back bm') s ↔ KeyMem self s ∨ s = state := by
  cases hk : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries with
  | none =>
    rw [touchState_absent self state hk, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact AutomataBuilder.WhitelistContentSpecs.keysMem_append_singleton _ state bm' s
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [touchState_present self state bm0 i hk, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hm : KeyMem self state :=
      ⟨bm0, AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some _
        AutomataBuilder.KeyEqSpecs.mtStateBEq_iff state hk⟩
    show KeyMem ({ overlaps := (⟨self.overlaps.entries.set i (state, bm')⟩ : TOMap) } : TO) s ↔
      KeyMem self s ∨ s = state
    rw [AutomataBuilder.OverlapKeySpecs.keyMem_or_eq_of_mem hm]
    exact AutomataBuilder.WhitelistContentSpecs.keysMem_set _ state bm0 i bm' hk s

/-- Old keys survive a `touch_state`. -/
theorem keyMem_touchState_old {self : TO} {state : MTState} {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self state = Result.ok (bm, back))
    (bm' : OffMap) {s : MTState} (hs : KeyMem self s) : KeyMem (back bm') s :=
  (keyMem_touchState self state bm back h bm' s).mpr (Or.inl hs)

/-- A `touch_state` write-back makes its state a key. -/
theorem keyMem_touchState_self {self : TO} {state : MTState} {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self state = Result.ok (bm, back))
    (bm' : OffMap) : KeyMem (back bm') state :=
  (keyMem_touchState self state bm back h bm' state).mpr (Or.inr rfl)

/-! ## §2 The leaves, in the direction the loops consume them -/

/-- **The mutual-exclusion gate is total**: `has_tape_mutual_exclusion` is two scalar tests, so
it always answers. -/
theorem hasTapeMutualExclusion_ok (src tgt : MTState) (off : Std.I64) :
    ∃ b, automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion src tgt off
      = Result.ok b := by
  unfold automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  by_cases h1 : src.tape_no = tgt.tape_no
  · rw [if_pos h1]
    by_cases h2 : (src.tape_cell_state != tgt.tape_cell_state) = true
    · rw [if_pos h2]; exact ⟨_, rfl⟩
    · rw [if_neg h2]; exact ⟨_, rfl⟩
  · rw [if_neg h1]; exact ⟨_, rfl⟩

/-- **Old keys survive `insert_direct_overlap`** in *both* branches (the mutual-exclusion branch
is the identity, the other touches the two states and inserts between them). -/
theorem keyMem_insertDirectOverlap_old (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) {s : MTState} (hs : KeyMem self s) :
    KeyMem r.2 s := by
  obtain ⟨b, hb⟩ := hasTapeMutualExclusion_ok src tgt off
  cases b with
  | false =>
    exact (AutomataBuilder.OverlapKeySpecs.keyMem_insertDirectOverlap_of_no_mutex
      self src tgt off hb r hr s).mpr (Or.inl hs)
  | true =>
    exact (AutomataBuilder.OverlapKeySpecs.keyMem_insertDirectOverlap_of_mutex
      self src tgt off hb r hr s).mpr hs

/-- Old keys survive `validate_mutual_overlaps_for`. -/
theorem keyMem_validate_old (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self') {s : MTState} (hs : KeyMem self s) : KeyMem self' s :=
  (AutomataBuilder.OverlapKeySpecs.keyMem_validate self st self' h s).mpr (Or.inl hs)

/-- `validate_mutual_overlaps_for` makes its source state a key. -/
theorem keyMem_validate_self (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self') : KeyMem self' st :=
  (AutomataBuilder.OverlapKeySpecs.keyMem_validate self st self' h st).mpr (Or.inr rfl)

/-- `validate_symmetric_overlaps_for` is a pure read: it answers `Unit` and writes nothing, so
its success branch leaves the overlap relation alone. -/
theorem validateSymmetric_ok (self : TO) (st : MTState)
    (h : automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self st
      = Result.ok ()) :
    True := trivial

/-! ## §3 The four sub-loops of `insert_overlaps_for`

`insert_overlaps_for_loop0_loop{0,1,2,3}` walk the states that a target state already overlaps at
one offset and insert the direct overlap for each.  They differ only in their own name (the
Rust loop is replicated in the four branches of `insert_overlaps_for_loop0`'s offset window and
Aeneas named the copies), so the statement and the proof are the same four times: **keys are
monotone**, i.e. nothing the analysis does ever removes a state from the relation. -/

abbrev IV := alloc.vec.into_iter.IntoIter MTState

theorem keyMem_loop0_loop0 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter self i scs off scs1 oi sso
        = Result.ok r →
      ∀ s, KeyMem self s → KeyMem r.1 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0.eq_1, GetStatesForTapeSpecs.vecIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0.eq_1, hnext, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 s
        ((AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs))
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      -- the first branch only decides `hme`: its value is the touched map and the same iterator
      have hself1 : self1 = tb bs := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7a : tto = self1 := congrArg Prod.fst (Result.ok_injective h7)
          rw [← h7a]
          split at h6
          all_goals
            have h6a : tb bs = tto := congrArg Prod.fst (Result.ok_injective h6)
            exact h6a.symm
        · exact (congrArg Prod.fst (Result.ok_injective h4')).symm
      have hiter2 : iter2.val = tl := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h7)
          rw [← h7b]
          exact hval
        · have h4b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h4')
          rw [← h4b]
          exact hval
      have hmono : KeyMem self1 s := by
        rw [hself1]
        exact (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs)
      -- the branch's remaining work, with the pair-`let` of the destructuring reduced
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' s hmono
      · obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        have hchain : KeyMem self5 s := by
          have h2' : KeyMem self2 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old self1 ⟨i, scs⟩
              tgt1 sso (b1, self2) h6 hmono
          have h3' : KeyMem (tb1 bs1) s :=
            AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h8 bs1 h2'
          have h4' : KeyMem self4 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old (tb1 bs1)
              tgt1 ⟨i, scs⟩ i1 (b3, self4) h16 h3'
          exact AutomataBuilder.OverlapKeyLoopSpecs.keyMem_validate_old self4 ⟨i, scs⟩
            self5 h18 h4'
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' s hchain

theorem keyMem_loop0_loop1 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter self i scs off scs1 oi sso
        = Result.ok r →
      ∀ s, KeyMem self s → KeyMem r.1 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1.eq_1, GetStatesForTapeSpecs.vecIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1.eq_1, hnext, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 s
        ((AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs))
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      -- the first branch only decides `hme`: its value is the touched map and the same iterator
      have hself1 : self1 = tb bs := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7a : tto = self1 := congrArg Prod.fst (Result.ok_injective h7)
          rw [← h7a]
          split at h6
          all_goals
            have h6a : tb bs = tto := congrArg Prod.fst (Result.ok_injective h6)
            exact h6a.symm
        · exact (congrArg Prod.fst (Result.ok_injective h4')).symm
      have hiter2 : iter2.val = tl := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h7)
          rw [← h7b]
          exact hval
        · have h4b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h4')
          rw [← h4b]
          exact hval
      have hmono : KeyMem self1 s := by
        rw [hself1]
        exact (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs)
      -- the branch's remaining work, with the pair-`let` of the destructuring reduced
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' s hmono
      · obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        have hchain : KeyMem self5 s := by
          have h2' : KeyMem self2 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old self1 ⟨i, scs⟩
              tgt1 sso (b1, self2) h6 hmono
          have h3' : KeyMem (tb1 bs1) s :=
            AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h8 bs1 h2'
          have h4' : KeyMem self4 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old (tb1 bs1)
              tgt1 ⟨i, scs⟩ i1 (b3, self4) h16 h3'
          exact AutomataBuilder.OverlapKeyLoopSpecs.keyMem_validate_old self4 ⟨i, scs⟩
            self5 h18 h4'
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' s hchain


theorem keyMem_loop0_loop2 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter self i scs off scs1 oi sso
        = Result.ok r →
      ∀ s, KeyMem self s → KeyMem r.1 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2.eq_1, GetStatesForTapeSpecs.vecIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2.eq_1, hnext, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 s
        ((AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs))
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      -- the first branch only decides `hme`: its value is the touched map and the same iterator
      have hself1 : self1 = tb bs := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7a : tto = self1 := congrArg Prod.fst (Result.ok_injective h7)
          rw [← h7a]
          split at h6
          all_goals
            have h6a : tb bs = tto := congrArg Prod.fst (Result.ok_injective h6)
            exact h6a.symm
        · exact (congrArg Prod.fst (Result.ok_injective h4')).symm
      have hiter2 : iter2.val = tl := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h7)
          rw [← h7b]
          exact hval
        · have h4b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h4')
          rw [← h4b]
          exact hval
      have hmono : KeyMem self1 s := by
        rw [hself1]
        exact (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs)
      -- the branch's remaining work, with the pair-`let` of the destructuring reduced
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' s hmono
      · obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        have hchain : KeyMem self5 s := by
          have h2' : KeyMem self2 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old self1 ⟨i, scs⟩
              tgt1 sso (b1, self2) h6 hmono
          have h3' : KeyMem (tb1 bs1) s :=
            AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h8 bs1 h2'
          have h4' : KeyMem self4 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old (tb1 bs1)
              tgt1 ⟨i, scs⟩ i1 (b3, self4) h16 h3'
          exact AutomataBuilder.OverlapKeyLoopSpecs.keyMem_validate_old self4 ⟨i, scs⟩
            self5 h18 h4'
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' s hchain


theorem keyMem_loop0_loop3 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off scs1 oi sso
        = Result.ok r →
      ∀ s, KeyMem self s → KeyMem r.1 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, GetStatesForTapeSpecs.vecIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 s
        ((AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs))
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      -- the first branch only decides `hme`: its value is the touched map and the same iterator
      have hself1 : self1 = tb bs := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7a : tto = self1 := congrArg Prod.fst (Result.ok_injective h7)
          rw [← h7a]
          split at h6
          all_goals
            have h6a : tb bs = tto := congrArg Prod.fst (Result.ok_injective h6)
            exact h6a.symm
        · exact (congrArg Prod.fst (Result.ok_injective h4')).symm
      have hiter2 : iter2.val = tl := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h7)
          rw [← h7b]
          exact hval
        · have h4b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h4')
          rw [← h4b]
          exact hval
      have hmono : KeyMem self1 s := by
        rw [hself1]
        exact (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack self ⟨i, scs⟩ sso bs tb h1 bs s).mpr
          (Or.inl hs)
      -- the branch's remaining work, with the pair-`let` of the destructuring reduced
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' s hmono
      · obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        have hchain : KeyMem self5 s := by
          have h2' : KeyMem self2 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old self1 ⟨i, scs⟩
              tgt1 sso (b1, self2) h6 hmono
          have h3' : KeyMem (tb1 bs1) s :=
            AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h8 bs1 h2'
          have h4' : KeyMem self4 s :=
            AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old (tb1 bs1)
              tgt1 ⟨i, scs⟩ i1 (b3, self4) h16 h3'
          exact AutomataBuilder.OverlapKeyLoopSpecs.keyMem_validate_old self4 ⟨i, scs⟩
            self5 h18 h4'
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' s hchain

/-! ## §4 The offset loop of `insert_overlaps_for`

`insert_overlaps_for_loop0` walks the offsets of the target state's own row, and per offset
touches the two states and runs the matching sub-loop.  `insert_overlaps_for` always hands it
`some`/`some` (the `propagate_overlap` window), so only that shape of the four replicated bodies
is needed — and in that shape the code is `if source_state_offset < min then skip else if
source_state_offset > max then skip else <touch, touch, sub-loop>`.  Keys are monotone. -/

theorem keyMem_insertOverlapsForLoop0_some (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        ∀ s, KeyMem self s → KeyMem r.1 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt => exact ih it1 hval oi self r hr1 s hs
    · next hlt =>
      split at hr1
      · next hgt => exact ih it1 hval oi self r hr1 s hs
      · next hgt =>
        obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
        obtain ⟨bs, tb⟩ := v1
        obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨bs1, tb1⟩ := v2
        obtain ⟨i1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
        obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨prev, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨iter2, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
        obtain ⟨self2, oi1⟩ := v3
        have h2' : KeyMem (tb bs) s :=
          AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h1 bs hs
        have h3' : KeyMem (tb1 bs1) s :=
          AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h3 bs1 h2'
        have h4' : KeyMem self2 s :=
          keyMem_loop0_loop3 i scs off scs1 sso iter2.val iter2 rfl oi (tb1 bs1) (self2, oi1)
            h13 s h3'
        exact ih it1 hval oi1 self2 r h14 s h4'

/-! ## §5 `insert_overlaps_for` and `propagate_overlap`

The two container-level steps of the analysis' round.  Both are *key-positive*: whatever they
return has both of their states as keys (the two `touch_state`s, and for the target also the
offset loop's own touches) and has lost none of the input's keys.  That is exactly what
`OverlapKeySpecs.keyMem_reassignState` consumes. -/

/-- **`insert_overlaps_for`: keys are monotone, and both its states are keys.** -/
theorem keyMem_insertOverlapsFor (self : TO) (src tgt : MTState) (off : Std.I64)
    (mn mx : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r) :
    (∀ s, KeyMem self s → KeyMem r.2 s) ∧ KeyMem r.2 src ∧ KeyMem r.2 tgt := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨k, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨mp, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨toset, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨itr, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨self2, oi⟩ := v3
  obtain ⟨b, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
  obtain ⟨v4, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
  obtain ⟨self3, oi1⟩ := v4
  obtain ⟨self4, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
  obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
  obtain ⟨⟨rfl, rfl⟩⟩ : ((oi1, self4) : Bool × TO) = r := Result.ok_injective h22
  -- keys up to `self3`: the two `touch_state`s are monotone, and so is the offset loop
  have hT1 : ∀ s, KeyMem self s → KeyMem (tsb bm) s := fun s hs =>
    keyMem_touchState_old (self := self) (state := src) (bm := bm) (back := tsb) h1 bm hs
  have hT2 : ∀ s, KeyMem (tsb bm) s → KeyMem (tsb1 bm1) s := fun s hs =>
    keyMem_touchState_old (self := tsb bm) (state := tgt) (bm := bm1) (back := tsb1) h3 bm1 hs
  have hsrc : KeyMem (tsb bm) src := keyMem_touchState_self h1 bm
  have htgt : KeyMem (tsb1 bm1) tgt := keyMem_touchState_self h3 bm1
  have hstep := keyMem_insertOverlapsForLoop0_some src.tape_no src.tape_cell_state off tgt
    mn mx src.tape_cell_state itr.val itr rfl false (tsb1 bm1) (self2, oi) h13
  have hself2_src : KeyMem self2 src := hstep src (hT2 src hsrc)
  have hself2_tgt : KeyMem self2 tgt :=
    hstep tgt htgt
  have hmono2 : ∀ s, KeyMem (tsb bm) s → KeyMem self2 s := by
    intro s hs
    exact hstep s (hT2 s hs)
  have hmono3 : ∀ s, KeyMem self2 s → KeyMem self3 s := by
    split at h17
    · obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact fun s hs => hs
    · obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      intro s hs
      exact keyMem_validate_old self5 src self6 h25
        (keyMem_insertDirectOverlap_old self2 src tgt off (b1, self5) h23 hs)
  have hmono4 : ∀ s, KeyMem self3 s → KeyMem self4 s := fun s hs =>
    keyMem_validate_old self3 src self4 h19 hs
  refine ⟨fun s hs => hmono4 _ (hmono3 _ (hmono2 s (hT1 s hs))), hmono4 _ (hmono3 _ hself2_src),
    hmono4 _ (hmono3 _ hself2_tgt)⟩

/-- **`propagate_overlap`: keys are monotone, and both its states are keys.**  It is two
`insert_overlaps_for` calls (one in each direction) with three validating no-ops in between, so
this is `keyMem_insertOverlapsFor` twice. -/
theorem keyMem_propagateOverlap (self : TO) (src tgt : MTState) (off : Std.I64)
    (mn mx : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off mn mx
      = Result.ok r) :
    (∀ s, KeyMem self s → KeyMem r.2 s) ∧ KeyMem r.2 src ∧ KeyMem r.2 tgt := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨r1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := r1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨r2, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := r2
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨hv1, -, -⟩ := keyMem_insertOverlapsFor self src tgt off mn mx (su, self1) h1
  obtain ⟨hv2, h3tgt, h3src⟩ := keyMem_insertOverlapsFor self2 tgt src i mn mx (tu, self3) h9
  have hM1 : ∀ s, KeyMem self1 s → KeyMem self2 s := fun s hs =>
    keyMem_validate_old self1 src self2 h3 hs
  have hM2 : ∀ s, KeyMem self3 s → KeyMem self4 s := fun s hs =>
    keyMem_validate_old self3 src self4 h11 hs
  have hmono : ∀ s, KeyMem self s → KeyMem self4 s := fun s hs =>
    hM2 s (hv2 s (hM1 s (hv1 s hs)))
  have hr2 : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14' <;> exact congrArg Prod.snd (Result.ok_injective h14').symm
  rw [hr2]
  exact ⟨hmono, hM2 _ h3src, hM2 _ h3tgt⟩

end AutomataBuilder.OverlapKeyLoopSpecs
