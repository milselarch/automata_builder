/-
The **whitelist (removal) layer keeps `Wf`** — the missing half of the round's representation
invariant.

`TapeOverlapsWfInsertSpecs` closed the insertion phase (`transition_overlaps_loop0`); the deletions
are `TapeOverlapsSetNodupSpecs.deleteState_wf` (through
`TapeOverlapsRoundOccSpecs.transitionLoop1_wf`).  What is left for

    Wf st.tape_overlaps → Wf (round st).tape_overlaps

is `apply_whitelist`, whose loops call `remove_overlaps_for` — the `remove`-flavoured mirror of
`insert_direct_overlap`.  This module is that mirror: `remove_overlaps_for` performs the *same* four
`touch`es/`touch_state`s as `insert_direct_overlap` (the write-backs hand the set they read back, so
`Wf_touchBack`/`Wf_touchStateBack` apply unchanged) and replaces the two `BTreeSet::insert`s by two
`BTreeSet::remove`s.  A removal hands back a `setRemoveBy` of the set it read, which is duplicate-free
by `TapeOverlapsSetNodupSpecs.setRemoveBy_nodup`, so `Wf_touchBackSet` still applies — nothing else in
the layer touches the representation.

| lemma | content |
|---|---|
| `Wf_removeOverlapsFor` | **one whitelist removal keeps `Wf`** (`Wf_insertDirect`'s mirror) |
| `wf_applyWhitelistLoop0Loop0Loop0` / `…_loop0` / `wf_applyWhitelistLoop0` | the three whitelist loops (`wf_loop0_*`'s mirrors) |
| **`apply_whitelist_wf`** | `apply_whitelist` keeps `Wf` |
| **`round_wf`** | **the round keeps `Wf`**: insertion (`wf_transitionLoop0`) → deletions (`transitionLoop1_wf`) → whitelist (`apply_whitelist_wf`) |

With `round_wf`, the loop's per-round hypothesis `OffZeroAccFixpointSpecs.RoundStepXW` is discharged
from the round's success alone (`OffZeroAccFixpointWfSpecs.roundStepXW_of_rounds`).
-/
import AutomataBuilder.TapeOverlapsRoundOccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.TapeOverlapsSetNodupSpecs
  (RowSetNodup SetNodup KeyNodup Wf SetNodup_touch SetNodup_touchState KeyNodup_touchState
   setRemoveBy_nodup)
open AutomataBuilder.TapeOverlapsTripleDeleteSpecs (setRemoveBy btreeSet_remove_eq)
open AutomataBuilder.TapeOverlapsWfInsertSpecs
  (SetNodup_read RowSetNodup_read Wf_touchBack Wf_touchBackSet Wf_touchStateBack Wf_validateMutual)

namespace AutomataBuilder.TapeOverlapsWfWhitelistSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev WTape := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
    alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-! ## §1 One whitelist removal -/

/-- **`remove_overlaps_for` keeps `Wf`** — `Wf_insertDirect`'s mirror.

The two `touch_state`s and the three `touch`es are the same write-backs as in
`insert_direct_overlap` (each hands the row/set it read back, so `Wf_touchStateBack`/`Wf_touchBack`
apply); the two removals hand `setRemoveBy`s of the sets they read
(`btreeSet_remove_eq`), which stay duplicate-free (`setRemoveBy_nodup`), so the write-backs that
follow them are `Wf_touchBackSet`s.  `validate_mutual_overlaps_for` is `Wf_validateMutual` and
`validate_symmetric_overlaps_for` *reads only* (it returns `Unit`), so it leaves the relation
alone. -/
theorem Wf_removeOverlapsFor (self : TO) (src tgt : MTState) (off : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt off = Result.ok r)
    (hwf : Wf self) : Wf r.2 := by
  unfold automata.tape_overlaps.TapeOverlaps.remove_overlaps_for at h
  obtain ⟨v0, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tb⟩ := v0
  obtain ⟨v1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tb1⟩ := v1
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨bs, tb2⟩ := v2
  obtain ⟨i, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
  obtain ⟨bs1, tb3⟩ := v3
  obtain ⟨v4, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨bs2, tb4⟩ := v4
  obtain ⟨v5, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  obtain ⟨b, bs3⟩ := v5
  -- the two `touch_state`s and the three `touch`es: each hands back what it read
  have w1 : Wf (tb bm) :=
    Wf_touchStateBack self src bm tb h1 bm (RowSetNodup_read self src bm tb h1 hwf.1) hwf
  have w2 : Wf (tb1 bm1) :=
    Wf_touchStateBack (tb bm) tgt bm1 tb1 h3 bm1
      (RowSetNodup_read (tb bm) tgt bm1 tb1 h3 w1.1) w1
  have w3 : Wf (tb2 bs) := Wf_touchBack (tb1 bm1) src off bs tb2 h5 w2
  have w4 : Wf (tb3 bs1) := Wf_touchBack (tb2 bs) tgt i bs1 tb3 h8 w3
  have w5 : Wf (tb4 bs2) := Wf_touchBack (tb3 bs1) src off bs2 tb4 h10 w4
  -- the first removal: a `setRemoveBy` of the set `bs2`
  have hnd2 : bs2.elems.Nodup := SetNodup_read (tb3 bs1) src off bs2 tb4 h10 w4.1
  rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h12
  obtain ⟨-, hbs3⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h12).symm
  have hy3 : bs3.elems.Nodup := by
    rw [hbs3]
    exact setRemoveBy_nodup mtStateBEq tgt bs2.elems hnd2
  have w6 : Wf (tb4 bs3) := Wf_touchBackSet (tb3 bs1) src off bs2 tb4 h10 bs3 hy3 w4
  have h13' : (if b = true then
      (do
      let (bs4, touch_back3) ←
        automata.tape_overlaps.TapeOverlaps.touch (tb4 bs3) tgt i
      let (_, bs5) ←
        alloc.collections.btree.set.BTreeSet.remove
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
      let self6 := touch_back3 bs5
      let self7 ←
        automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
      let _ ←
        automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
      Result.ok (true, self7))
    else Result.ok (false, tb4 bs3)) = Result.ok r := h13
  split at h13'
  · next hb =>
    obtain ⟨v6, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13'
    obtain ⟨bs4, tb5⟩ := v6
    obtain ⟨v7, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
    obtain ⟨b5, bs5⟩ := v7
    obtain ⟨self6, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
    obtain ⟨u, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
    have h21' : (true, self6) = r := Result.ok_injective h21
    have hself6 : self6 = r.2 := by rw [← h21']
    -- the write-back of `bs3`, then the second removal and its write-back
    have hnd4 : bs4.elems.Nodup := SetNodup_read (tb4 bs3) tgt i bs4 tb5 h14 w6.1
    rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h16
    obtain ⟨-, hbs5⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h16).symm
    have hy5 : bs5.elems.Nodup := by
      rw [hbs5]
      exact setRemoveBy_nodup mtStateBEq src bs4.elems hnd4
    have w7 : Wf (tb5 bs5) := Wf_touchBackSet (tb4 bs3) tgt i bs4 tb5 h14 bs5 hy5 w6
    have w8 : Wf self6 := Wf_validateMutual (tb5 bs5) src self6 h18 w7
    rw [← hself6]
    exact w8
  · next hb =>
    have h13'' : (false, tb4 bs3) = r := Result.ok_injective h13'
    have hself : tb4 bs3 = r.2 := by rw [← h13'']
    rw [← hself]
    exact w6

/-! ## §2 The whitelist loops -/

/-- **The innermost whitelist loop keeps `Wf`** (`wf_loop0_loop0`'s mirror): each member is either
skipped (the set contains it, or its tape is whitelisted) or removed by one `remove_overlaps_for`
call. -/
theorem wf_applyWhitelistLoop0Loop0Loop0 :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      Wf self → Wf r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hwf
  | cons t0 tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter t0 tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true => exact ih it1 hval self verbose source_state wos offset wot r h2 hwf
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false => exact ih it1 hval self verbose source_state wos offset wot r h3 hwf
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
        exact ih it2 hiter2 self1 verbose source_state wos offset wot r h6
          (Wf_removeOverlapsFor self source_state t0 offset (brm, self1) h5' hwf)

/-- **The offset loop keeps `Wf`** (`wf_loop0_loop1`'s mirror): one `touch` write-back of the set it
read, then the innermost loop and the recursion. -/
theorem wf_applyWhitelistLoop0Loop0 :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      Wf self → Wf r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h hwf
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
    exact hwf
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h hwf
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
    have hi : i = ({ elems := bs.elems } :
        alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective (h3 : alloc.collections.btree.set.BTreeSet.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs = Result.ok i)).symm
    have hm : m = ({ iter := ({ elems := bs.elems } :
        alloc.collections.btree.set.Iter MTState), f := (() : WTape) } :
        core.iter.adapters.map.Map _ _) := by
      rw [← hi]
      exact (Result.ok_injective (h5 : core.iter.traits.iterator.Iterator.map.default
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
        automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
        i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hm] at h7
      exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    exact ih { entries := rest } rfl self1 verbose source_state r h18
      (wf_applyWhitelistLoop0Loop0Loop0 bs.elems iter2 hiter2val (tb bs) verbose source_state wos
        off wot self1 h17 (Wf_touchBack self source_state off bs tb h1 hwf))

/-- **The state loop keeps `Wf`** (`wf_loop0_loop2`/`wf_loop0_loop3`'s mirror): a state with no
whitelist row is skipped, one with a row goes through the offset loop. -/
theorem wf_applyWhitelistLoop0 :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      Wf self → Wf r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self wl verbose r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hwf
  | cons ss tl ih =>
    intro iter hiter self wl verbose r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter ss tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨o1, hget, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none => exact ih it1 hval self wl verbose r h2 hwf
    | some wrow =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      have hentries : iter2.entries = wrow.entries := by
        rw [AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq] at h3
        exact (congrArg (fun m => m.entries) (Result.ok_injective h3)).symm
      exact ih it1 hval self1 wl verbose r h6
        (wf_applyWhitelistLoop0Loop0 wrow.entries iter2 hentries self verbose ss self1 h5 hwf)

/-- **`apply_whitelist` keeps `Wf`**: the state list is `self`'s own keys (`keys` → `map id` →
`collect`), so the loop starts at `self`. -/
theorem apply_whitelist_wf (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r)
    (hwf : Wf self) : Wf r := by
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨src, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  have hval : iter.val = src.val := by
    rw [show alloc.vec.IntoIteratorVec.into_iter src = Result.ok (⟨src.slice⟩ : IVState)
      from rfl] at h7
    have h7' : iter = (⟨src.slice⟩ : IVState) := (Result.ok_injective h7).symm
    rw [h7']
  exact wf_applyWhitelistLoop0 src.val iter hval self whitelist_overlaps verbose r h8 hwf

/-! ## §3 The round -/

/-- **The round keeps `Wf`** — the representation half of `RoundStepXW`.

`transition_overlaps` is the insertion phase (`transition_overlaps_loop0`, `wf_transitionLoop0`),
the deletions (`transition_overlaps_loop1`, `transitionLoop1_wf`) and `apply_whitelist`
(`apply_whitelist_wf`, §2).  The peel is `TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs`'s
(which reads the `disappeared_states` list out of the same bind chain). -/
theorem round_wf (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) : Wf tof.tape_overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  rw [hswv] at hco
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  rw [hswv] at h20
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := (Result.ok_injective h20).symm
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  -- the three phases
  rw [hiter0, hov] at h22
  have hwf1 : Wf ov1 := AutomataBuilder.TapeOverlapsRoundOccSpecs.insWf self st verbose sw
    istm nrip0 ({ entries := sw.entries } : BMAPIter) nrip1 ov1 rfl h22 hwf
  have hwf2 : Wf ov2 := AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_wf
    val.disappeared_states.elems ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26 hwf1
  have hwf3 : Wf ov3 := apply_whitelist_wf ov2 val.whitelist_overlaps verbose ov3 h30 hwf2
  rw [htof', htof]
  exact hwf3

end AutomataBuilder.TapeOverlapsWfWhitelistSpecs
