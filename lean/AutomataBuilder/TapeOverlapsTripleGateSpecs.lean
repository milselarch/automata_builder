/-
The whitelist's **tape gate**, threaded through the keep-side chain.

`TapeOverlapsTripleRemoveSpecs` §4 states "the whitelist keeps every triple it does not remove" with
the exclusions only conditional on `t ∉ wos` (the member is not whitelisted at that slot).  That is
what `remove_overlaps_for` does, but not what `apply_whitelist` does: the call is gated twice
(`tape_overlaps.rs:515-531`),

    if whitelisted_offset_states.contains(target) { continue }
    else if !whitelisted_offset_tapes.contains(target.tape_no) { continue }   // "no claims"
    remove_overlaps_for(source_state, target, offset)

with `whitelisted_offset_tapes = whitelisted_offset_states.map(|s| s.tape_no)`.  So at a slot whose
state set is *empty* nothing is removed at all — and the offset-`0` slots of a whitelist built by
`build_whitelist_overlaps` are exactly that (`OffZeroAccWhitelistZeroSpecs.OffsetZeroEmpty`).

This module is the same chain with the gate in the hypotheses:

    ∀ t ∈ l, t ∉ wos.elems → t.tape_no ∈ tapes(wos) → NotRemovedNeg … t …

At the innermost loop the tape set is a parameter (`wot`), so the premise is `t.tape_no ∈ wot.elems`
there; above it the set is the `collect` over `closure_2` (`apply_whitelist.closure_2 = |s| s.tape_no`),
so the premise is `t.tape_no ∈ wos.elems.map (·.tape_no)` and the transfer is
`collect_map_tape_no_mem` (`BTreeSet::collect` of `setInsertBy` contains every tape number of the
iterated set).  The ungated forms of §4 are *strictly stronger*, so they cannot be derived from these
(they are kept for the callers that can pay them); the gate is what makes the residue payable.

| lemma | content |
|---|---|
| `cmp_eq_iff_u16` / `btreeSet_contains_u16` | the gate's own test: `contains` is membership |
| `from_iter_map_tape_no_mem` / `collect_map_tape_no_mem` | `tapes(slot) ⊇ slot.map (·.tape_no)` |
| `applyWhitelistLoop0Loop0Loop0_triple_gate` | the innermost loop (one slot's states) |
| `applyWhitelistLoop0Loop0_triple_gate` | the offset loop (the whitelist row's slots) |
| `applyWhitelistLoop0_triple_gate` | the source-state loop |
| `apply_whitelist_triple_gate` | **`apply_whitelist` keeps every triple its gate lets through** |
-/
import AutomataBuilder.TapeOverlapsTripleRemoveSpecs
import AutomataBuilder.GetStatesForTapeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot triple_slot_iff)
open AutomataBuilder.GetStatesForTapeSpecs (mem_setInsertBy)

namespace AutomataBuilder.TapeOverlapsTripleGateSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev MTSetIterInst :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState
abbrev WTape := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1
abbrev WTapeInst :=
  automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev WLSetClosure := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_2
abbrev WTapeTapeInst :=
  automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateU16
abbrev MapU16T := core.iter.adapters.map.Map MTSetIter WLSetClosure
noncomputable abbrev MapU16Inst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := MTSetIter) (F := WLSetClosure) (B := Std.U16) (Clause0_Item := MTState)
    MTSetIterInst WTapeTapeInst
noncomputable abbrev FromIterU16Inst :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
    (T := Std.U16) core.cmp.OrdU16

/-! ## §1 The gate's test, and the tape set it reads -/

/-- `u16`'s `Ord` instance decides equality. -/
theorem cmp_eq_iff_u16 (a b : Std.U16) :
    (core.cmp.OrdU16.cmp a b = Result.ok Ordering.eq) ↔ a = b := by
  rw [cmpEq_u16, eqU16, decide_eq_true_eq, Aeneas.Std.UScalar.eq_equiv]

/-- `BTreeSet::contains` at `u16` (the gate's second test): `true` exactly on list membership. -/
theorem btreeSet_contains_u16 (s : U16Set) (q : Std.U16) (b : Bool) :
    alloc.collections.btree.set.BTreeSet.contains
        allocInst (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16 s q
      = Result.ok b ↔
      (b = true ↔ q ∈ s.elems) := by
  simp only [alloc.collections.btree.set.BTreeSet.contains]
  exact AutomataBuilder.BuildRemapStatePathsSpecs.containsGo_blanket _ totalOrd_u16
    (fun a b => cmp_eq_iff_u16 a b) q s.elems b

/-- The gate's closure `|s| s.tape_no` does not touch its environment (`closure_2 = Unit`). -/
theorem closure2_call_mut (c : WLSetClosure) (x : MTState) :
    WTapeTapeInst.call_mut c x = Result.ok (x.tape_no, c) := rfl

theorem MTSetIter_next_cons (x : MTState) (rest : List MTState) :
    MTSetIterInst.next ({ elems := x :: rest } : MTSetIter) =
      Result.ok (some x, ({ elems := rest } : MTSetIter)) := rfl

theorem MapU16_next_cons (x : MTState) (rest : List MTState) :
    MapU16Inst.next
        ({ iter := ({ elems := x :: rest } : MTSetIter), f := () } : MapU16T) =
      Result.ok (some x.tape_no,
        ({ iter := ({ elems := rest } : MTSetIter), f := () } : MapU16T)) := by
  simp only [MapU16Inst,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]
  -- the closure call at the head of the `bind`: named in full, `rw` does not key on the abbrev
  rw [show automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateU16.call_mut
      Unit.unit x = Result.ok (x.tape_no, ()) from rfl]
  simp

theorem MapU16_next_nil (c : WLSetClosure) :
    MapU16Inst.next ({ iter := ({ elems := [] } : MTSetIter), f := c } : MapU16T) =
      Result.ok (none, ({ iter := ({ elems := [] } : MTSetIter), f := c } : MapU16T)) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- **The tape set's content**: the `collect` of `|s| s.tape_no` over a set is (up to the
`BTreeSet` fold) the mapped list of the set's tape numbers. -/
theorem from_iter_map_tape_no_mem :
    ∀ (l : List MTState) (s : U16Set),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux core.cmp.OrdU16 MapU16Inst
          ({ iter := ({ elems := l } : MTSetIter), f := () } : MapU16T) s = Result.ok s' ∧
        (∀ x : Std.U16, x ∈ s'.elems ↔ x ∈ s.elems ∨ x ∈ l.map (fun m => m.tape_no)) := by
  intro l
  induction l with
  | nil =>
    intro s
    refine ⟨s, ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1, MapU16_next_nil]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    · intro x; simp
  | cons x rest ih =>
    intro s
    obtain ⟨s', hs', hmem⟩ := ih { elems := (setInsertBy eqU16 x.tape_no s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1, MapU16_next_cons]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16]
      cases hins : setInsertBy eqU16 x.tape_no s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · intro y
      rw [hmem y, mem_setInsertBy eqU16 (by intro a b; simp [eqU16, UScalar.eq_equiv])
        x.tape_no s.elems y]
      constructor
      · intro h
        rcases h with (rfl | h) | h
        · exact Or.inr (by simp)
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h

/-- **The gate's tape set is exactly the slot's tape numbers**, at the level `apply_whitelist`
computes it: `collect` of `|s| s.tape_no` over the slot's set.  Both directions are used: the loops
below transfer an exclusion premised on `tapes(slot)` to the innermost loop's `wot`, so they need
`wot.elems ⊆ slot.map (·.tape_no)`. -/
theorem collect_map_tape_no_iff (bs : MTSSet) (c : WLSetClosure) (s : U16Set)
    (h : core.iter.traits.iterator.Iterator.collect.default MapU16Inst FromIterU16Inst
          ({ iter := ({ elems := bs.elems } : MTSetIter), f := c } : MapU16T) = Result.ok s) :
    ∀ x : Std.U16, x ∈ s.elems ↔ x ∈ bs.elems.map (fun m => m.tape_no) := by
  obtain ⟨s', hs', hmem⟩ := from_iter_map_tape_no_mem bs.elems { elems := [] }
  have hcollapse : core.iter.traits.iterator.Iterator.collect.default MapU16Inst FromIterU16Inst
      ({ iter := ({ elems := bs.elems } : MTSetIter), f := c } : MapU16T) = Result.ok s' := by
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      FromIterU16Inst,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      Aeneas.Std.bind_ok]
    exact hs'
  have hs : s' = s := Result.ok_injective (hcollapse.symm.trans h)
  intro x
  rw [← hs, hmem x]
  simp

/-! ## §2 The whitelist loops with the gate -/

/-- **`apply_whitelist`'s innermost loop keeps every triple its gate lets through.**

The loop walks the relation's `(source_state, offset)` slot and removes a member `t` only when it is
*not* whitelisted (`t ∉ wos`) **and** the whitelist's tape set `wot` sanctions `t.tape_no`; so the
exclusion only has to be supplied for such a member. -/
theorem applyWhitelistLoop0Loop0Loop0_triple_gate :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ t : MTState, t ∈ l → t ∉ wos.elems → t.tape_no ∈ wot.elems →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg
            source_state offset t s x o) →
        Triple self s x o → Triple r s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h s x o hkeep ht
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ht
  | cons t0 tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h s x o hkeep ht
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter t0 tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hkeep' : ∀ t : MTState, t ∈ tl → t ∉ wos.elems → t.tape_no ∈ wot.elems →
        AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg
          source_state offset t s x o :=
      fun t ht' => hkeep t (List.mem_cons_of_mem _ ht')
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true => exact ih it1 hval self verbose source_state wos offset wot r h2 s x o hkeep' ht
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false => exact ih it1 hval self verbose source_state wos offset wot r h3 s x o hkeep' ht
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
        have hnot : t0 ∉ wos.elems := by
          intro hmem
          have hcontra : (false : Bool) = true :=
            ((AutomataBuilder.BuildRemapStatePathsSpecs.btreeSet_contains_mtState wos t0
              false).mp hb).mpr hmem
          exact absurd hcontra (by simp)
        have hgate : t0.tape_no ∈ wot.elems :=
          ((btreeSet_contains_u16 wot t0.tape_no true).mp hb1).mp rfl
        have hNR : AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg
            source_state offset t0 s x o :=
          hkeep t0 (List.mem_cons_self ..) hnot hgate
        exact ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s x o hkeep'
          (AutomataBuilder.TapeOverlapsTripleRemoveSpecs.removeOverlapsFor_triple_neg self
            source_state t0 offset (brm, self1) h5' ht hNR.1 hNR.2)

/-- **`apply_whitelist`'s offset loop keeps every triple its gate lets through.**

The gate's tape set is the `collect` over the slot's states, so the premise is stated against the
slot itself (`t.tape_no ∈ wos.elems.map (·.tape_no)`); `collect_map_tape_no_mem` transfers it to the
innermost loop's set. -/
theorem applyWhitelistLoop0Loop0_triple_gate :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ l → ∀ t : MTState,
          Triple self source_state t off → t ∉ wos.elems →
          t.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off t s x o) →
        Triple self s x o → Triple r s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h s x o hkeep ht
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
    rw [← Result.ok_injective h]
    exact ht
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h s x o hkeep ht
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
    -- the collected snapshot is the slot's content
    have hi : i = ({ elems := bs.elems } :
        alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective (h3 : alloc.collections.btree.set.BTreeSet.iter
        allocInst bs = Result.ok i)).symm
    have hm : m = ({ iter := ({ elems := bs.elems } :
        alloc.collections.btree.set.Iter MTState), f := (() : WTape) } :
        core.iter.adapters.map.Map _ _) := by
      rw [← hi]
      exact (Result.ok_injective (h5 : core.iter.traits.iterator.Iterator.map.default
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
        WTapeInst i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hm] at h7
      exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    -- the gate's tape set: the whitelist slot's tape numbers
    have hi1 : i1 = ({ elems := wos.elems } : MTSetIter) :=
      (Result.ok_injective (h9 : alloc.collections.btree.set.BTreeSet.iter
        allocInst wos = Result.ok i1)).symm
    have hm1 : m1 = ({ iter := ({ elems := wos.elems } : MTSetIter), f := () } : MapU16T) := by
      rw [← hi1]
      exact (Result.ok_injective (h11 : core.iter.traits.iterator.Iterator.map.default
        MTSetIterInst WTapeTapeInst i1 () = Result.ok m1)).symm
    have htapes : ∀ x : Std.U16, x ∈ wot.elems → x ∈ wos.elems.map (fun m => m.tape_no) := by
      rw [hm1] at h13
      exact fun x => (collect_map_tape_no_iff wos () wot h13 x).mp
    -- (a) the inner loop's exclusion hypothesis
    have hinner : ∀ t : MTState, t ∈ iter2.val → t ∉ wos.elems → t.tape_no ∈ wot.elems →
        AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off t s x o := by
      intro t ht' hnot hgt
      have hmem : t ∈ bs.elems := by rw [hiter2val] at ht'; exact ht'
      have hgate : t.tape_no ∈ wos.elems.map (fun m => m.tape_no) := htapes t.tape_no hgt
      exact hkeep off wos (List.mem_cons_self ..) t
        ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff self source_state off
          bs tb h1 t).mpr hmem) hnot hgate
    -- (b) the tail's exclusion hypothesis (the inner loop only removes)
    have hsub1 : ∀ (a b : MTState) (c : Std.I64), Triple self1 a b c → Triple self a b c := by
      intro a b c htr
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self source_state
        off bs tb h1 a b c).mp
        (AutomataBuilder.TapeOverlapsTripleRemoveSpecs.applyWhitelistLoop0Loop0Loop0_subset
          bs.elems iter2 hiter2val (tb bs) verbose source_state wos off wot self1 h17 a b c htr)
    have hkeep' : ∀ (off' : Std.I64) (wos' : MTSSet), (off', wos') ∈ rest → ∀ t : MTState,
        Triple self1 source_state t off' → t ∉ wos'.elems →
        t.tape_no ∈ wos'.elems.map (fun m => m.tape_no) →
        AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off' t s x o := by
      intro off' wos' hmem t ht' hnot hgate
      exact hkeep off' wos' (List.mem_cons_of_mem _ hmem) t (hsub1 source_state t off' ht') hnot
        hgate
    exact ih { entries := rest } rfl self1 verbose source_state r h18 s x o hkeep'
      (applyWhitelistLoop0Loop0Loop0_triple_gate iter2.val iter2 rfl (tb bs) verbose source_state
        wos off wot self1 h17 s x o hinner
        ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self source_state off
          bs tb h1 s x o).mpr ht))

/-- **`apply_whitelist`'s outer loop keeps every triple its gate lets through.**

For every state the whitelist has a row for, the row's slots drive the offset loop, so the
exclusions are stated over the whitelist's own row (`lookupBy` of `whitelist_overlaps`), and the
gate's tape set is the row slot's own (`wos.elems.map (·.tape_no)`). -/
theorem applyWhitelistLoop0_triple_gate :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (source_state : MTState), source_state ∈ l → ∀ (wrow : OffMap),
          lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
          ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ t : MTState,
            Triple self source_state t off → t ∉ wos.elems →
            t.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
            AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg
              source_state off t s x o) →
        Triple self s x o → Triple r s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self whitelist_overlaps verbose r h s x o hkeep ht
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ht
  | cons ss tl ih =>
    intro iter hiter self whitelist_overlaps verbose r h s x o hkeep ht
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter ss tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hkeep' : ∀ (source_state : MTState), source_state ∈ tl → ∀ (wrow : OffMap),
        lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ t : MTState,
          Triple self source_state t off → t ∉ wos.elems →
          t.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off t s x o :=
      fun ss' hmem => hkeep ss' (List.mem_cons_of_mem _ hmem)
    obtain ⟨o1, hget, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none => exact ih it1 hval self whitelist_overlaps verbose r h2 s x o hkeep' ht
    | some wrow =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      have hlook : lookupBy mtStateBEq ss whitelist_overlaps.overlaps.entries = some wrow := by
        rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_get_eq] at hget
        exact Result.ok_injective hget
      have hentries : iter2.entries = wrow.entries := by
        rw [AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq] at h3
        exact (congrArg (fun m => m.entries) (Result.ok_injective h3)).symm
      -- the offset loop's hypothesis: transfer the exclusions to the relation it is handed
      have hsub1 : ∀ (a b : MTState) (c : Std.I64), Triple self1 a b c → Triple self a b c := by
        intro a b c htr
        exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.applyWhitelistLoop0Loop0_subset
          wrow.entries iter2 hentries self verbose ss self1 h5 a b c htr
      have hkeep'' : ∀ (source_state : MTState), source_state ∈ tl → ∀ (wrow' : OffMap),
          lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow' →
          ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow'.entries → ∀ t : MTState,
            Triple self1 source_state t off → t ∉ wos.elems →
            t.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
            AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg
              source_state off t s x o := by
        intro ss' hmem wrow' hlk off wos hin t ht' hnot hgate
        exact hkeep' ss' hmem wrow' hlk off wos hin t (hsub1 ss' t off ht') hnot hgate
      exact ih it1 hval self1 whitelist_overlaps verbose r h6 s x o hkeep''
        (applyWhitelistLoop0Loop0_triple_gate wrow.entries iter2 hentries self verbose ss self1 h5
          s x o
          (fun off wos hin t ht' hnot hgate => hkeep ss (List.mem_cons_self ..) wrow hlook off wos
            hin t ht' hnot hgate)
          ht)

/-- **`apply_whitelist` keeps every triple the whitelist's gate lets through.**

The hypothesis is the caller's obligation *given the gate*: for every slot `(off, wos)` of the
whitelist's row for a state, a member of the slot's content that is not in `wos` **and** whose tape
number is one the whitelist sanctions at that slot must be outside the two triples a
`remove_overlaps_for` call kills (`NotRemovedNeg`).  A slot with an *empty* state set (in particular
the offset-`0` slots, `OffZeroAccWhitelistZeroSpecs.OffsetZeroEmpty`) has no such member, so its
exclusions are vacuous — which is what makes the round's keep side payable. -/
theorem apply_whitelist_triple_gate (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r)
    {s x : MTState} {o : Std.I64}
    (hkeep : ∀ (source_state : MTState) (wrow : OffMap),
      lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
      ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ (t : MTState),
        Triple self source_state t off → t ∉ wos.elems →
        t.tape_no ∈ wos.elems.map (fun m => m.tape_no) →
        AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off t s x o)
    (ht : Triple self s x o) :
    Triple r s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨ss, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  exact applyWhitelistLoop0_triple_gate iter.val iter rfl self whitelist_overlaps verbose r h8 s x o
    (fun source_state _ wrow hlk off wos hin t ht' hnot hgate =>
      hkeep source_state wrow hlk off wos hin t ht' hnot hgate) ht

end AutomataBuilder.TapeOverlapsTripleGateSpecs
