/-
The overlap relation's **triples under `remove_overlaps_for`** (handover item 1, the last missing
leaf of the triple layer).

`TapeOverlapsTripleDeleteSpecs` did `delete_state`; `apply_whitelist`/`build_whitelist_overlaps`
are folds of `remove_overlaps_for` calls, so the last leaf before the round-level assembly
(`keyMem_round_written_triple`) is what one such call does to the relation's triples.

The function (`Funs.lean:16196`, `tape_overlaps.rs:294`) is a `remove`-flavoured mirror of
`insert_direct_overlap`: two `touch_state`s (slot-identity, `touchState_triple_idem`), four
`touch`es (slot-identity, `touchBack_triple_idem`), then

* `BTreeSet::remove (slot (src, off)) tgt` written back into `(src, off)`;
* **only if that removed something**, `BTreeSet::remove (slot (tgt, -off)) src` written back into
  `(tgt, -off)`;
* two validations (slot-identity, `validate_triple`).

So exactly two triples can die: `(src, tgt, off)` and `(tgt, src, -off)`.  Both forms below are
"unless" statements; they differ in how the *second* removal is excluded:

* the **offset-aware** form (`…_neg`, §1 and §4) says `s = tgt → o = i → x ≠ src`, where `i` is the
  code's own negated offset, i.e. it excludes exactly the triples the second removal targets.  This
  is the sharp form: a caller whose triple sits at `o = 0#i64` discharges it by knowing `i ≠ 0`
  (`NegSpec` in `OverlapInsertInvSpecs`: the axiom is total, involutive and `i = 0 ↔ off = 0`);
* the **offset-free** form drops `o = i` (the negation `-. off` is an **axiom**,
  `FunsExternal.I64.Insts.CoreOpsArithNegI64.neg`, so `i` is not comparable with anything at a call
  site).  It is *strictly stronger*: it excludes `(tgt, src, ·)` at every offset, which a caller can
  only supply for a triple whose state is neither `src` nor `tgt` — or, as
  `OffZeroAccWhitelistZeroSpecs` shows, when the whitelist it walks has no slot at the offset that
  `-. o` could name.

| lemma | content |
|---|---|
| `removeOverlapsFor_triple_neg` | **a triple survives unless it is `(src, tgt, off)` or `(tgt, src, i)`** (offset kept) |
| `removeOverlapsFor_triple` | the offset-free form (from the sharp one) |
| `removeOverlapsFor_triple_ne` | the special case a loop call site has: the triple's state is neither |
| `touchBack_triple_rev` / `validate_triple_rev` | the reverse dispatches (a write-back of a *subset* loses nothing) |
| `removeOverlapsFor_triple_subset` | **a removal only shrinks the relation** |
| `closure1_wl_call_mut` / `snapshot_collect_wl` | the whitelist loop's `touch → iter → map → collect` is the set `touch` handed out |
| `NotRemoved` / `NotRemovedNeg` | the two triples a whitelist call may kill: `(source_state, t, off)`, `(t, source_state, ·)` / `(t, source_state, i)` |
| `applyWhitelistLoop0Loop0Loop0_triple_neg` / `…_triple` / `…_subset` | the innermost loop (one slot's states) |
| `applyWhitelistLoop0Loop0_triple_neg` / `…_triple` / `…_subset` | the offset loop (the whitelist row's slots) |
| `applyWhitelistLoop0_triple_neg` / `…_triple` | the source-state loop |
| `apply_whitelist_triple_neg` / `apply_whitelist_triple` | **`apply_whitelist` keeps every triple its whitelist row sanctions** |

A caller-facing note: the loops only *remove* members the whitelist's set at that offset does not
contain, so the exclusion hypotheses are conditional on `t ∉ wos.elems`; a caller whose member is
in `wos` (the whitelist claims the overlap) discharges them by contradiction.  The *first* conjunct
is what a whitelist built by `build_whitelist_overlaps` makes vacuous at `off = 0` (it only ever
inserts at `write_offset != 0`); the *second* conjunct is what the round used to carry as its
semantic residue (`SingleTapeCompilationCoverage.Whitelist.closed`, the whitelist's symmetry) — with
the offset kept it follows from the same "no offset-`0` slot" fact, which is
`OffZeroAccWhitelistZeroSpecs`.
-/
import AutomataBuilder.TapeOverlapsTripleDeleteSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot triple_slot_iff)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.TapeOverlapsTripleDeleteSpecs
  (setRemoveBy btreeSet_remove_eq mem_setRemoveBy_of_ne removeFromSet)

namespace AutomataBuilder.TapeOverlapsTripleRemoveSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone

/-! ## §1 The leaf: a `remove_overlaps_for` call keeps every triple it does not target -/

/-- **`remove_overlaps_for` keeps every triple except the two it removes.**

`hsrc` excludes the triple removed from `src`'s slot (the `(src, tgt, off)` one) and `htgt` the
one removed from `tgt`'s slot (the `(tgt, src, -. off)` one, with the code's own negated offset `i`
named by the hypothesis). -/
theorem removeOverlapsFor_triple_neg (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt off
      = Result.ok r)
    {s x : MTState} {o : Std.I64} (ht : Triple self s x o)
    (hsrc : s = src → o = off → x ≠ tgt)
    (htgt : ∀ (i : Std.I64), (-. off) = Result.ok i → s = tgt → o = i → x ≠ src) :
    Triple r.2 s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.remove_overlaps_for at hr
  obtain ⟨bm, tsb, h1, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm : OffMap) (tsb : OffMap → TO) => (do
        let self1 := tsb bm
        let (bm1, touch_state_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch_state self1 tgt
        let self2 := touch_state_back1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src off
        let self3 := touch_back bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
             Result.ok (false, self5))) hr
  obtain ⟨bm1, tsb1, h3, h4⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm1 : OffMap) (tsb1 : OffMap → TO) => (do
        let self2 := tsb1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src off
        let self3 := touch_back bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  obtain ⟨bs, tb, h5, h6⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs : MTSSet) (tb : MTSSet → TO) => (do
        let self3 := tb bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  obtain ⟨i, hneg, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨bs1, tb1, h9, h10⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs1 : MTSSet) (tb1 : MTSSet → TO) => (do
        let self4 := tb1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  -- the two `touch_state`s and the two written-back `touch`es are slot-identity
  have hT1 : Triple (tsb bm) s x o :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem self src bm tsb h1 s x
      o).mpr ht
  have hT2 : Triple (tsb1 bm1) s x o :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3
      s x o).mpr hT1
  have hT3 : Triple (tb bs) s x o :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tsb1 bm1) src off bs tb
      h5 s x o).mpr hT2
  have hT4 : Triple (tb1 bs1) s x o :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tb bs) tgt i bs1 tb1 h9
      s x o).mpr hT3
  -- the first removal, read off `setRemoveBy`
  rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h13
  obtain ⟨hb, hbs3⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h13).symm
  -- the element the write-back into `(src, off)` has to keep
  have hstep : Triple (tb2 bs3) s x o := by
    refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple (tb1 bs1) src off bs2 tb2
      h11 bs3 x s o ?_ hT4
    intro hs ho
    have hss : s = src := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s src).mp hs
    have hoo : o = off := (eqI64_iff o off).mp ho
    have hx2 : x ∈ bs2.elems :=
      (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff (tb1 bs1) src off bs2
        tb2 h11 x).mp (by rw [hss, hoo] at hT4; exact hT4)
    have hxne : x ≠ tgt := hsrc hss hoo
    rw [hbs3]
    exact mem_setRemoveBy_of_ne mtStateBEq AutomataBuilder.KeyEqSpecs.mtStateBEq_iff tgt x hxne
      bs2.elems hx2
  cases b with
  | false =>
    have hr' : r = (false, tb2 bs3) := (Result.ok_injective h14).symm
    rw [hr']
    exact hstep
  | true =>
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
    obtain ⟨self7, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    have hr' : r = (true, self7) := (Result.ok_injective h22).symm
    rw [hr']
    rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h17
    have hbs5 : bs5 = (⟨(setRemoveBy mtStateBEq src bs4.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h17)).symm
    have hstep2 : Triple (tb3 bs5) s x o := by
      refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple (tb2 bs3) tgt i bs4 tb3
        h15 bs5 x s o ?_ hstep
      intro hs ho
      have hss : s = tgt := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s tgt).mp hs
      have hoo : o = i := (eqI64_iff o i).mp ho
      have hxne : x ≠ src := htgt i hneg hss hoo
      have hx4 : x ∈ bs4.elems :=
        (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff (tb2 bs3) tgt i bs4
          tb3 h15 x).mp (by rw [hss, hoo] at hstep; exact hstep)
      rw [hbs5]
      exact mem_setRemoveBy_of_ne mtStateBEq AutomataBuilder.KeyEqSpecs.mtStateBEq_iff src x hxne
        bs4.elems hx4
    exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple (tb3 bs5) src self7 h19 s x
      o hstep2

/-- **`removeOverlapsFor_triple`, from the offset-aware form.**  The offset-free exclusion
`s = tgt → x ≠ src` is stronger than what the second removal needs (it kills `(tgt, src, ·)` only
at `-. off`), so it instantiates the offset-aware second hypothesis. -/
theorem removeOverlapsFor_triple (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt off
      = Result.ok r)
    {s x : MTState} {o : Std.I64} (ht : Triple self s x o)
    (hsrc : s = src → o = off → x ≠ tgt)
    (htgt : s = tgt → x ≠ src) :
    Triple r.2 s x o :=
  removeOverlapsFor_triple_neg self src tgt off r hr ht hsrc (fun _ _ h2 _ => htgt h2)

/-- **The form a loop call site uses**: a triple whose state is neither `src` nor `tgt` survives.
(One of the two `removeOverlapsFor_triple` exclusions is `s = src` and the other `s = tgt`, so
"`s` is neither" discharges both, and the element `x` never has to be compared.) -/
theorem removeOverlapsFor_triple_ne (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt off
      = Result.ok r)
    {s x : MTState} {o : Std.I64} (ht : Triple self s x o)
    (hs : s ≠ src) (hs' : s ≠ tgt) :
    Triple r.2 s x o :=
  removeOverlapsFor_triple self src tgt off r hr ht
    (fun h _ => absurd h hs) (fun h _ => absurd h hs')

/-! ## §2 The reverse direction: removals only *shrink* the relation

The whitelist loops state their exclusions against the relation the loop was *handed*, while each
removal runs against the relation the previous iterations produced.  Bridging the two needs the
reverse of §1: a triple of the output was a triple of the input.  The ingredients are the two
`↔`s of `TapeOverlapsTripleInsertSpecs` (a `touch_state`/`touch`-written-back slot is unchanged in
*both* directions) plus the reverse dispatch below, which replaces the forward one's "the element
is in the written set" by "the written set is contained in the read one"
(`TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset`). -/

/-- A write-back whose set is a subset of the read set does not lose a triple. -/
theorem touchBack_triple_rev (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (hsub : ∀ x : MTState, x ∈ y.elems → x ∈ bs.elems)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple (tb y) s x o) :
    Triple self s x o := by
  by_cases hs : mtStateBEq s st = true
  · have hss : s = st := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s st).mp hs
    subst s
    by_cases ho : eqI64 o off = true
    · have hoo : o = off := (eqI64_iff o off).mp ho
      subst o
      rw [triple_slot_iff] at ht
      obtain ⟨ts, hts, hx⟩ := ht
      rw [AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_slot_self self st off bs tb h y]
        at hts
      obtain rfl := Option.some.inj hts
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff self st off bs tb
        h x).mpr (hsub x hx)
    · have ho' : eqI64 o off = false := by
        cases h' : eqI64 o off with
        | false => rfl
        | true => exact absurd h' ho
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_off_iff self st
        off bs tb h y x o ho').mp ht
  · have hne : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd h' hs
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_state_iff self st s
      off bs tb h y x o hne).mp ht

/-- `validate_mutual_overlaps_for` keeps no triple it did not find (the `↔` of `validate_triple`). -/
theorem validate_triple_rev (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple self' s x o) :
    Triple self s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bs, tb⟩ := v1
  obtain ⟨it, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨b, c⟩ := v2
  have h6' : (if b = true then Result.ok (tb bs) else _) = Result.ok self' := h6
  split at h6'
  · next hb =>
    rw [← Result.ok_injective h6'] at ht
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self st 0#i64 bs tb
      h1 s x o).mp ht
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-- **`remove_overlaps_for` only shrinks the relation**: every triple of the output was one of
the input.  (The whitelist loops need this to translate their exclusion hypotheses, which are
stated against the relation the loop was handed, to the relation a later iteration runs on.) -/
theorem removeOverlapsFor_triple_subset (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt off
      = Result.ok r)
    {s x : MTState} {o : Std.I64} (ht : Triple r.2 s x o) :
    Triple self s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.remove_overlaps_for at hr
  obtain ⟨bm, tsb, h1, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm : OffMap) (tsb : OffMap → TO) => (do
        let self1 := tsb bm
        let (bm1, touch_state_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch_state self1 tgt
        let self2 := touch_state_back1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src off
        let self3 := touch_back bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
             Result.ok (false, self5))) hr
  obtain ⟨bm1, tsb1, h3, h4⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm1 : OffMap) (tsb1 : OffMap → TO) => (do
        let self2 := tsb1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src off
        let self3 := touch_back bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  obtain ⟨bs, tb, h5, h6⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs : MTSSet) (tb : MTSSet → TO) => (do
        let self3 := tb bs
        let i ← -.off
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  obtain ⟨i, hneg, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨bs1, tb1, h9, h10⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs1 : MTSSet) (tb1 : MTSSet → TO) => (do
        let self4 := tb1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src off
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
  rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h13
  have hbs3 : bs3 = (⟨(setRemoveBy mtStateBEq tgt bs2.elems).2⟩ : MTSSet) :=
    (congrArg Prod.snd (Result.ok_injective h13)).symm
  have hsub3 : ∀ x : MTState, x ∈ bs3.elems → x ∈ bs2.elems := by
    intro x hx
    rw [hbs3] at hx
    exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq tgt
      bs2.elems x hx
  cases b with
  | false =>
    have hr' : r = (false, tb2 bs3) := (Result.ok_injective h14).symm
    rw [hr'] at ht
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem self src bm tsb
      h1 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem (tsb bm) tgt bm1 tsb1
        h3 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tsb1 bm1) src off bs
        tb h5 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tb bs) tgt i bs1 tb1
        h9 s x o).mp
      (touchBack_triple_rev (tb1 bs1) src off bs2 tb2 h11 bs3 hsub3 s x o ht))))
  | true =>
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
    obtain ⟨self7, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    have hr' : r = (true, self7) := (Result.ok_injective h22).symm
    rw [hr'] at ht
    rw [btreeSet_remove_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h17
    have hbs5 : bs5 = (⟨(setRemoveBy mtStateBEq src bs4.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h17)).symm
    have hsub5 : ∀ x : MTState, x ∈ bs5.elems → x ∈ bs4.elems := by
      intro x hx
      rw [hbs5] at hx
      exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq src
        bs4.elems x hx
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem self src bm tsb
      h1 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem (tsb bm) tgt bm1 tsb1
        h3 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tsb1 bm1) src off bs
        tb h5 s x o).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem (tb bs) tgt i bs1 tb1
        h9 s x o).mp
      (touchBack_triple_rev (tb1 bs1) src off bs2 tb2 h11 bs3 hsub3 s x o
      (touchBack_triple_rev (tb2 bs3) tgt i bs4 tb3 h15 bs5 hsub5 s x o
      (validate_triple_rev (tb3 bs5) src self7 h19 s x o ht))))))


/-! ## §3 `apply_whitelist`'s loops

`apply_whitelist` is a fold of `remove_overlaps_for` calls: for every `source_state` of the
whitelist and every `(offset, whitelisted states)` slot of its row, the innermost loop walks the
*relation's* `(source_state, offset)` slot and removes every member that the whitelist does not
sanction (and whose tape the whitelist does not sanction).

So the survival statement has to say *which* triples a call may kill (`NotRemoved`) and the
hypotheses are stated per removal, conditional on the member not being whitelisted
(`t ∉ wos.elems`).  The hypotheses are stated against the relation the *loop* was handed; the
subset lemmas below (`…_subset`) transfer them across the removals the earlier iterations made.

| lemma | content |
|---|---|
| `closure1_wl_call_mut` / `snapshot_collect_wl` | the whitelist loop's `touch → iter → map → collect` is the set `touch` handed out |
| `applyWhitelistLoop0Loop0Loop0_triple` | **the innermost loop keeps every triple it does not remove** |
| `applyWhitelistLoop0Loop0Loop0_subset` | … and it removes only |
-/

abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global
abbrev WTape := automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1
abbrev WTapeInst :=
  automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev WTapeTapeInst :=
  automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateU16

/-- **The triples a whitelist removal step may kill**: `(source_state, t, offset)` (read off
`source_state`'s slot) and `(t, source_state, -offset)` (read off `t`'s slot at the negated
offset). -/
def NotRemoved (source_state : MTState) (offset : Std.I64) (t : MTState)
    (s x : MTState) (o : Std.I64) : Prop :=
  (s = source_state → o = offset → x ≠ t) ∧ (s = t → x ≠ source_state)
/-- **The triples a whitelist removal step may kill, with the offset kept**: `(source_state, t,
offset)` and `(t, source_state, -. offset)` — the second one *at the negated offset*, which is what
`remove_overlaps_for`'s second `BTreeSet::remove` actually targets.  `NotRemoved` drops that offset
(the negation is an opaque axiom there, so no caller could compare an offset with it); with
`NegSpec` (`OverlapInsertInvSpecs`: the axiom is total, involutive and `i = 0 ↔ off = 0`) the
offset is what makes the second conjunct *vacuous* at `o = 0#i64` for a whitelist with no
offset-`0` slot — see `OffZeroAccWhitelistZeroSpecs`. -/
def NotRemovedNeg (source_state : MTState) (offset : Std.I64) (t : MTState)
    (s x : MTState) (o : Std.I64) : Prop :=
  (s = source_state → o = offset → x ≠ t) ∧
    (∀ (i : Std.I64), (-. offset) = Result.ok i → s = t → o = i → x ≠ source_state)

/-- The offset-free exclusion implies the offset-aware one. -/
theorem notRemovedNeg_of_notRemoved {source_state : MTState} {offset : Std.I64} {t : MTState}
    {s x : MTState} {o : Std.I64} (h : NotRemoved source_state offset t s x o) :
    NotRemovedNeg source_state offset t s x o :=
  ⟨h.1, fun _ _ h2 _ => h.2 h2⟩

theorem closure1_wl_call_mut (c : WTape) (x : MTState) :
    WTapeInst.call_mut c x = Result.ok (x, c) := rfl

/-- **The whitelist loop's snapshot, value form**: `touch(bs) → iter → map(|x| *x) → collect`
produces a vector of exactly `bs.elems`.  (The `apply_whitelist` twin of
`TapeOverlapsTripleLoopSpecs.snapshot_collect`: the closures differ only in their type.) -/
theorem snapshot_collect_wl (bs : MTSSet) (c : WTape) (v : alloc.vec.Vec MTState)
    (h : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
            WTapeInst)
          (core.iter.traits.collect.FromIteratorVec MTState)
          ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := c } :
            core.iter.adapters.map.Map _ _)
        = Result.ok v) :
    v.val = bs.elems := by
  by_cases hlen : bs.elems.length ≤ Std.Usize.max
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
          WTapeInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := c } :
          core.iter.adapters.map.Map _ _)
        = Result.ok (alloc.vec.Vec.from bs.elems hlen) from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [AutomataBuilder.TapeOverlapsTripleLoopSpecs.iterToList_map_set WTapeInst id c
        (fun x => closure1_wl_call_mut c x) bs.elems
        { elems := bs.elems } rfl []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_pos hlen]] at h
    have hv : v = alloc.vec.Vec.from bs.elems hlen := (Result.ok_injective h).symm
    rw [hv]
    simp [alloc.vec.Vec.from_val]
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
          WTapeInst)
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := c } :
          core.iter.adapters.map.Map _ _)
        = Result.fail Error.panic from by
      simp only [core.iter.traits.iterator.Iterator.collect.default,
        core.iter.traits.collect.FromIteratorVec,
        alloc.vec.FromIteratorVec.from_iter,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter,
        Aeneas.Std.bind_ok]
      rw [AutomataBuilder.TapeOverlapsTripleLoopSpecs.iterToList_map_set WTapeInst id c
        (fun x => closure1_wl_call_mut c x) bs.elems
        { elems := bs.elems } rfl []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_neg hlen]] at h
    simp at h

/-! ## §4 The offset-aware forms: the whitelist loops with the negated offset kept -/

/-- **`apply_whitelist`'s innermost loop keeps every triple it does not remove.**

The loop walks the relation's `(source_state, offset)` slot; a member `t` it removes (it is in the
slot and not in the whitelist's set `wos`) is exactly a `remove_overlaps_for source_state t offset`
call, so `NotRemovedNeg` is the exclusion a caller has to supply. -/
theorem applyWhitelistLoop0Loop0Loop0_triple_neg :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ t : MTState, t ∈ l → t ∉ wos.elems →
          NotRemovedNeg source_state offset t s x o) →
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
    have hkeep' : ∀ t : MTState, t ∈ tl → t ∉ wos.elems →
        NotRemovedNeg source_state offset t s x o :=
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
        have hNR : NotRemovedNeg source_state offset t0 s x o :=
          hkeep t0 (List.mem_cons_self ..) hnot
        exact ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s x o hkeep'
          (removeOverlapsFor_triple_neg self source_state t0 offset (brm, self1) h5' ht hNR.1 hNR.2)

/-- **`apply_whitelist`'s innermost loop keeps every triple it does not remove** (the offset-free
form, from §4). -/
theorem applyWhitelistLoop0Loop0Loop0_triple :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ t : MTState, t ∈ l → t ∉ wos.elems →
          NotRemoved source_state offset t s x o) →
        Triple self s x o → Triple r s x o :=
  fun l iter hiter self verbose source_state wos offset wot r h s x o hkeep ht =>
    applyWhitelistLoop0Loop0Loop0_triple_neg l iter hiter self verbose source_state wos offset wot r
      h s x o (fun t ht' hn => notRemovedNeg_of_notRemoved (hkeep t ht' hn)) ht

/-- **`apply_whitelist`'s innermost loop only removes triples** (the reverse direction, which the
offset loop needs to carry its exclusions across iterations). -/
theorem applyWhitelistLoop0Loop0Loop0_subset :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64), Triple r s x o → Triple self s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h s x o ht
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at ht
    exact ht
  | cons t0 tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h s x o ht
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter t0 tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true => exact ih it1 hval self verbose source_state wos offset wot r h2 s x o ht
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false => exact ih it1 hval self verbose source_state wos offset wot r h3 s x o ht
      | true =>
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
        exact removeOverlapsFor_triple_subset self source_state t0 offset (brm, self1) h5'
          (ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s x o ht)


/-- **`apply_whitelist`'s offset loop keeps every triple it does not remove.**

For every slot `(off, wos)` of the *whitelist's* row for `source_state` the loop walks the
relation's own `(source_state, off)` slot and removes the members the whitelist's set `wos` does
not contain, so the exclusion is stated over `wos` and the relation's triples at that slot. -/
theorem applyWhitelistLoop0Loop0_triple_neg :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ l → ∀ t : MTState,
          Triple self source_state t off → t ∉ wos.elems →
          NotRemovedNeg source_state off t s x o) →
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
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs = Result.ok i)).symm
    have hm : m = ({ iter := ({ elems := bs.elems } :
        alloc.collections.btree.set.Iter MTState), f := (() : WTape) } :
        core.iter.adapters.map.Map _ _) := by
      rw [← hi]
      exact (Result.ok_injective (h5 : core.iter.traits.iterator.Iterator.map.default
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
        WTapeInst i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hm] at h7
      exact snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    -- (a) the inner loop's exclusion hypothesis
    have hinner : ∀ t : MTState, t ∈ iter2.val → t ∉ wos.elems →
        NotRemovedNeg source_state off t s x o := by
      intro t ht' hnot
      have hmem : t ∈ bs.elems := by rw [hiter2val] at ht'; exact ht'
      exact hkeep off wos (List.mem_cons_self ..) t
        ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touch_triple_slot_iff self source_state off
          bs tb h1 t).mpr hmem) hnot
    -- (b) the tail's exclusion hypothesis (the inner loop only removes)
    have hsub1 : ∀ (a b : MTState) (c : Std.I64), Triple self1 a b c → Triple self a b c := by
      intro a b c htr
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self source_state
        off bs tb h1 a b c).mp
        (applyWhitelistLoop0Loop0Loop0_subset bs.elems iter2 hiter2val (tb bs) verbose source_state
          wos off wot self1 h17 a b c htr)
    have hkeep' : ∀ (off' : Std.I64) (wos' : MTSSet), (off', wos') ∈ rest → ∀ t : MTState,
        Triple self1 source_state t off' → t ∉ wos'.elems →
        NotRemovedNeg source_state off' t s x o := by
      intro off' wos' hmem t ht' hnot
      exact hkeep off' wos' (List.mem_cons_of_mem _ hmem) t (hsub1 source_state t off' ht') hnot
    exact ih { entries := rest } rfl self1 verbose source_state r h18 s x o hkeep'
      (applyWhitelistLoop0Loop0Loop0_triple_neg iter2.val iter2 rfl (tb bs) verbose source_state
        wos off wot self1 h17 s x o hinner
        ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self source_state off
          bs tb h1 s x o).mpr ht))

/-- **`apply_whitelist`'s offset loop keeps every triple it does not remove** (offset-free form). -/
theorem applyWhitelistLoop0Loop0_triple :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ l → ∀ t : MTState,
          Triple self source_state t off → t ∉ wos.elems →
          NotRemoved source_state off t s x o) →
        Triple self s x o → Triple r s x o :=
  fun l iter hiter self verbose source_state r h s x o hkeep ht =>
    applyWhitelistLoop0Loop0_triple_neg l iter hiter self verbose source_state r h s x o
      (fun off wos hin t ht' hn => notRemovedNeg_of_notRemoved (hkeep off wos hin t ht' hn)) ht

/-- **`apply_whitelist`'s offset loop only removes triples.** -/
theorem applyWhitelistLoop0Loop0_subset :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64), Triple r s x o → Triple self s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h s x o ht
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
    rw [← Result.ok_injective h] at ht
    exact ht
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h s x o ht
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
        WTapeInst i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hm] at h7
      exact snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self source_state off
      bs tb h1 s x o).mp
      (applyWhitelistLoop0Loop0Loop0_subset bs.elems iter2 hiter2val
        (tb bs) verbose source_state wos off wot self1 h17 s x o
        (ih { entries := rest } rfl self1 verbose source_state r h18 s x o ht))


/-- **`apply_whitelist`'s outer loop keeps every triple it does not remove.**

For every state the whitelist has a row for, the row's slots drive the offset loop, so the
exclusions are stated over the whitelist's own row (`lookupBy` of `whitelist_overlaps`). -/
theorem applyWhitelistLoop0_triple_neg :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (source_state : MTState), source_state ∈ l → ∀ (wrow : OffMap),
          lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
          ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ t : MTState,
            Triple self source_state t off → t ∉ wos.elems →
            NotRemovedNeg source_state off t s x o) →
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
          NotRemovedNeg source_state off t s x o :=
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
        exact applyWhitelistLoop0Loop0_subset wrow.entries iter2 hentries self verbose ss self1 h5
          a b c htr
      have hkeep'' : ∀ (source_state : MTState), source_state ∈ tl → ∀ (wrow' : OffMap),
          lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow' →
          ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow'.entries → ∀ t : MTState,
            Triple self1 source_state t off → t ∉ wos.elems →
            NotRemovedNeg source_state off t s x o := by
        intro ss' hmem wrow' hlk off wos hin t ht' hnot
        exact hkeep' ss' hmem wrow' hlk off wos hin t (hsub1 ss' t off ht') hnot
      exact ih it1 hval self1 whitelist_overlaps verbose r h6 s x o hkeep''
        (applyWhitelistLoop0Loop0_triple_neg wrow.entries iter2 hentries self verbose ss self1 h5
          s x o
          (fun off wos hin t ht' hnot => hkeep ss (List.mem_cons_self ..) wrow hlook off wos hin t
            ht' hnot)
          ht)

/-- **`apply_whitelist`'s outer loop keeps every triple it does not remove** (offset-free form). -/
theorem applyWhitelistLoop0_triple :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64),
        (∀ (source_state : MTState) (wrow : OffMap),
          lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
          ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ (t : MTState),
            Triple self source_state t off → t ∉ wos.elems →
            NotRemoved source_state off t s x o) →
        Triple self s x o → Triple r s x o :=
  fun l iter hiter self whitelist_overlaps verbose r h s x o hkeep ht =>
    applyWhitelistLoop0_triple_neg l iter hiter self whitelist_overlaps verbose r h s x o
      (fun ss _ wrow hlk off wos hin t ht' hn =>
        notRemovedNeg_of_notRemoved (hkeep ss wrow hlk off wos hin t ht' hn)) ht

/-- **`apply_whitelist` keeps every triple the whitelist's own row sanctions**, with the *offset*
kept in both exclusions.

The hypothesis is the caller's whole obligation: for every slot `(off, wos)` of the whitelist's
row for a state, every member of that slot that is *not* in `wos` must be outside the two triples
a `remove_overlaps_for` call can kill (`NotRemovedNeg`).  A caller whose triple's member *is* in
`wos` (the whitelist claims the overlap) discharges it by contradiction; a caller whose target
triple sits at offset `0#i64` discharges the *second* conjunct from the whitelist having no
offset-`0` slot at all (with `NegSpec`, `-. off = ok 0 ↔ off = 0`) — that is what
`OffZeroAccWhitelistZeroSpecs` does. -/
theorem apply_whitelist_triple_neg (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r)
    {s x : MTState} {o : Std.I64}
    (hkeep : ∀ (source_state : MTState) (wrow : OffMap),
      lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
      ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ (t : MTState),
        Triple self source_state t off → t ∉ wos.elems → NotRemovedNeg source_state off t s x o)
    (ht : Triple self s x o) :
    Triple r s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨ss, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  exact applyWhitelistLoop0_triple_neg iter.val iter rfl self whitelist_overlaps verbose r h8 s x o
    (fun source_state _ wrow hlk off wos hin t ht' hnot =>
      hkeep source_state wrow hlk off wos hin t ht' hnot) ht

/-- **`apply_whitelist` keeps every triple the whitelist's own row sanctions** (offset-free form;
the offset-aware one, which is what a residue on a whitelist without offset-`0` slots discharges, is
`apply_whitelist_triple_neg`). -/
theorem apply_whitelist_triple (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r)
    {s x : MTState} {o : Std.I64}
    (hkeep : ∀ (source_state : MTState) (wrow : OffMap),
      lookupBy mtStateBEq source_state whitelist_overlaps.overlaps.entries = some wrow →
      ∀ (off : Std.I64) (wos : MTSSet), (off, wos) ∈ wrow.entries → ∀ (t : MTState),
        Triple self source_state t off → t ∉ wos.elems → NotRemoved source_state off t s x o)
    (ht : Triple self s x o) :
    Triple r s x o :=
  apply_whitelist_triple_neg self whitelist_overlaps verbose r h
    (fun source_state wrow hlk off wos hin t ht' hn =>
      notRemovedNeg_of_notRemoved (hkeep source_state wrow hlk off wos hin t ht' hn)) ht

end AutomataBuilder.TapeOverlapsTripleRemoveSpecs
