/-
The overlap relation's **triples through the offset loop**, i.e. FINDING 3 of session 32.

`insert_direct_overlap` refuses a *mutually exclusive* triple
(`has_tape_mutual_exclusion source target offset = true`), and `propagate_overlap`'s direct call
is skipped in that case (`insert_overlaps_for`'s final `if`).  So for a written state `s` the
triple that survives `TapeOverlaps::merge` cannot come from `propagate_overlap_triple`; it has to
come from the **loop** of the reverse call `insert_overlaps_for (s, input, -off)`, which walks
`input`'s row and, for every state `Y` of the set at offset `m`, calls
`insert_direct_overlap s Y (-off + m)` — and every triple that function inserts is non-mutex by
its own guard.

This module supplies exactly that, in three steps:

| lemma | content |
|---|---|
| `iterToList_map_set` | the fold over `set.iter().map(f)` collects `l.map φ` |
| `snapshot_collect` | the body's snapshot (`touch → iter → map → collect → into_iter`) is the set `touch` handed out |
| `insertOverlapsForLoop3_insert` | **the loop inserts every non-mutex member of the snapshot** |
| `insertOverlapsForLoop0_some_insert` | **the offset loop inserts `(source, x, off + d)`** for any triple `(target, x, d)` of its input, at a non-mutex shifted offset inside the window |

The unit is `Triple` of `TapeOverlapsTripleInsertSpecs` (`∃ om ts, …`), with the `slot` projection
the previous session introduced; the membership obligations are all `x ∈ l` or `x ∈ bs.elems`.
-/
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.BuildRemapStatePathsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet btreeSet_contains_mtState)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_cons vecIter_next_nil)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple eqI64_false_symm eqI64_ne_of_false slot triple_slot_iff
   touch_triple_slot_iff touchBack_slot_self touchBack_slot_other_state touchBack_slot_other_off
   touchBack_triple touchBack_triple_idem validate_triple insert_direct_overlap_triple
   touchState_slot_idem touchState_triple_idem insert_direct_overlap_triple_preserve
   insertOverlapsForLoop3_triple insertOverlapsForLoop0_some_triple)

namespace AutomataBuilder.TapeOverlapsTripleLoopSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev IVi := alloc.vec.into_iter.IntoIter Std.I64
abbrev MTSetIterInst :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState
abbrev C1Inst :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState

/-- `Triple` depends on its offset only through the slot, so an equation of offsets transports it
(`rw` cannot: the `∃` of `Triple` hides the very occurrence). -/
theorem triple_offset_congr (r : TO) (s x : MTState) {o o' : Std.I64} (h : o = o') :
    Triple r s x o ↔ Triple r s x o' := by
  rw [triple_slot_iff, triple_slot_iff, h]

/-! ## §1 The snapshot: `touch(tgt, m).iter().map(|x| *x).collect()`

The loop's body hands the set of `touch(target_state, target_state_offset)` to a
`Vec`-producing iterator chain and then walks the vector, so the only thing a caller needs to know
is that the vector holds *exactly that set's elements*.  The map's closure is `|x| *x`
(`closure_1 = Unit`), so `φ` is the identity. -/

/-- The closure `|x| *x` of `insert_overlaps_for` is the identity, and it does not touch its
environment. -/
theorem closure1_call_mut (c : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1)
    (x : MTState) :
    C1Inst.call_mut c x = Result.ok (x, c) := rfl

/-- **The fold over `set.iter().map(f)`**: it collects the set's elements mapped by `φ`, for a
state-preserving closure.  (The `Map`/`BTreeSet::Iter` twin of
`IteratorCollectSpecs.iterToList_map`.) -/
theorem iterToList_map_set {B : Type _} {F : Type _}
    (fnInst : core.ops.function.FnMut F MTState B) (φ : MTState → B) (f : F)
    (hf : ∀ (x : MTState), fnInst.call_mut f x = Result.ok (φ x, f)) :
    ∀ (l : List MTState) (it : alloc.collections.btree.set.Iter MTState), it.elems = l →
      ∀ acc : List B,
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              MTSetIterInst fnInst)
            ({ iter := it, f := f } : core.iter.adapters.map.Map _ F) acc
          = Result.ok (acc.reverse ++ l.map φ) := by
  intro l
  induction l with
  | nil =>
    intro it h acc
    have hidx : ∀ (m : core.iter.adapters.map.Map _ F),
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator MTSetIterInst fnInst).next m
        = core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next MTSetIterInst fnInst m :=
      fun m => rfl
    have hnil : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        MTSetIterInst fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
        = Result.ok (none, ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)) := by
      rw [hidx, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next]
      simp only [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        h]
      simp
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnil]
    simp
  | cons x rest ih =>
    intro it h acc
    have hidx : ∀ (m : core.iter.adapters.map.Map _ F),
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator MTSetIterInst fnInst).next m
        = core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next MTSetIterInst fnInst m :=
      fun m => rfl
    have hnext : (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        MTSetIterInst fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
        = Result.ok (some (φ x),
            ({ iter := ({ elems := rest } : alloc.collections.btree.set.Iter MTState), f := f } :
              core.iter.adapters.map.Map _ F)) := by
      rw [hidx, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next]
      rw [show MTSetIterInst.next it
          = Result.ok (some x, ({ elems := rest } : alloc.collections.btree.set.Iter MTState)) from by
        simp only [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          h]]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [hf x]
      simp
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih ({ elems := rest }) rfl (φ x :: acc)]
    simp

/-- **The snapshot, value form**: the body's `touch(bs) → iter → map(|x| *x) → collect::<Vec<_>>()`
produces a vector of exactly `bs.elems`. -/
theorem snapshot_collect (bs : MTSSet)
    (c : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1)
    (v : alloc.vec.Vec MTState)
    (h : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator MTSetIterInst C1Inst)
          (core.iter.traits.collect.FromIteratorVec MTState)
          ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := c } :
            core.iter.adapters.map.Map _ _)
        = Result.ok v) :
    v.val = bs.elems := by
  by_cases hlen : bs.elems.length ≤ Std.Usize.max
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator MTSetIterInst C1Inst)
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
      rw [iterToList_map_set C1Inst id c (fun x => closure1_call_mut c x) bs.elems
        { elems := bs.elems } rfl []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_pos hlen]] at h
    have hv : v = alloc.vec.Vec.from bs.elems hlen := (Result.ok_injective h).symm
    rw [hv]
    simp [alloc.vec.Vec.from_val]
  · rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator MTSetIterInst C1Inst)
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
      rw [iterToList_map_set C1Inst id c (fun x => closure1_call_mut c x) bs.elems
        { elems := bs.elems } rfl []]
      simp only [List.reverse_nil, List.nil_append, List.map_id, Aeneas.Std.bind_ok]
      rw [dif_neg hlen]] at h
    simp at h
/-! ## §2 The loop `insert_overlaps_for_loop0_loop3` inserts every non-mutex snapshot member

The body of the loop walks the snapshot vector and, for a member it has not already recorded,
either skips it (its own mutual-exclusion test — the same predicate as
`has_tape_mutual_exclusion`) or calls `insert_direct_overlap`, whose non-mutex branch inserts
exactly the triple `(source, member, shift)`.  So the loop *establishes* a triple for every
non-mutex member of its input. -/

/-- The loop's own mutual-exclusion test, read as `has_tape_mutual_exclusion`: the test is `true`
only in the mutually exclusive case. -/
theorem htme_eq_true {i : Std.U16} {scs1 : Std.U32} {x : MTState} {sso : Std.I64}
    (h : (if sso = 0#i64 then
            (if x.tape_cell_state != scs1 then decide (x.tape_no = i) else false) else false)
          = true) :
    HTME ⟨i, scs1⟩ x sso = Result.ok true := by
  by_cases h0 : sso = 0#i64
  · rw [if_pos h0] at h
    by_cases hc : (x.tape_cell_state != scs1) = true
    · rw [if_pos hc] at h
      have ht : x.tape_no = i := of_decide_eq_true h
      unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
      have h1 : i = x.tape_no := ht.symm
      have h2 : (scs1 != x.tape_cell_state) = true := by
        rw [bne_iff_ne] at hc ⊢
        exact fun he => hc he.symm
      rw [if_pos h1, if_pos h2]
      simp [h0]
    · rw [if_neg hc] at h
      simp at h
  · rw [if_neg h0] at h
    simp at h

/-- The destructuring `let` of the loop's body, read off: the touched map, the *same* iterator,
the head itself, and the mutual-exclusion test's value. -/
theorem body_parts {i : Std.U16} {scs1 : Std.U32} {y : MTState} {sso : Std.I64}
    {tbbs : TO} {it1 : IV} {self1 : TO} {iter2 : IV} {tgt1 : MTState} {hme : Bool}
    (h4 : (if sso = 0#i64 then
            (do let («to», b1) ←
                  (if y.tape_cell_state != scs1 then Result.ok (tbbs, decide (y.tape_no = i))
                   else Result.ok (tbbs, false))
                Result.ok («to», it1, y, b1))
          else Result.ok (tbbs, it1, y, false))
        = Result.ok (self1, iter2, tgt1, hme)) :
    self1 = tbbs ∧ iter2 = it1 ∧ tgt1 = y ∧
      hme = (if sso = 0#i64 then
        (if y.tape_cell_state != scs1 then decide (y.tape_no = i) else false) else false) := by
  by_cases h0 : sso = 0#i64
  · rw [if_pos h0] at h4
    obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨tto, b1⟩ := v3
    have h7' : (tto, it1, y, b1) = (self1, iter2, tgt1, hme) := Result.ok_injective h7
    have h1 : tto = self1 := congrArg Prod.fst h7'
    have h2 : it1 = iter2 := congrArg (fun p => p.2.1) h7'
    have h3 : y = tgt1 := congrArg (fun p => p.2.2.1) h7'
    have h4' : b1 = hme := congrArg (fun p => p.2.2.2) h7'
    by_cases hc : (y.tape_cell_state != scs1) = true
    · rw [if_pos hc] at h6
      have h6' : (tbbs, decide (y.tape_no = i)) = (tto, b1) := Result.ok_injective h6
      have hfs : tbbs = tto := congrArg Prod.fst h6'
      have hsn : decide (y.tape_no = i) = b1 := congrArg Prod.snd h6'
      refine ⟨h1.symm.trans hfs.symm, h2.symm, h3.symm, ?_⟩
      rw [if_pos h0, if_pos hc]
      exact (hsn.trans h4').symm
    · rw [if_neg hc] at h6
      have h6' : (tbbs, false) = (tto, b1) := Result.ok_injective h6
      have hfs : tbbs = tto := congrArg Prod.fst h6'
      have hsn : false = b1 := congrArg Prod.snd h6'
      refine ⟨h1.symm.trans hfs.symm, h2.symm, h3.symm, ?_⟩
      rw [if_pos h0, if_neg hc]
      exact (hsn.trans h4').symm
  · rw [if_neg h0] at h4
    have h4'' : (tbbs, it1, y, false) = (self1, iter2, tgt1, hme) := Result.ok_injective h4
    refine ⟨(congrArg Prod.fst h4'').symm, (congrArg (fun p => p.2.1) h4'').symm,
      (congrArg (fun p => p.2.2.1) h4'').symm, ?_⟩
    rw [if_neg h0]
    exact (congrArg (fun p => p.2.2.2) h4'').symm

/-- **The loop establishes a triple for every non-mutex member of its input.**  `hmt` is the
`insert_direct_overlap` guard (the triple that gets inserted), `hmt1` the loop's own skip test
(same predicate, with the `source_cell_state1` the call site passes). -/
theorem insertOverlapsForLoop3_insert (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (scs1 : Std.U32) (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO)
      (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off scs1 oi
        sso = Result.ok r →
      ∀ (x : MTState), x ∈ l → HTME ⟨i, scs⟩ x sso = Result.ok false →
        HTME ⟨i, scs1⟩ x sso = Result.ok false → Triple r.1 ⟨i, scs⟩ x sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h x hx
    simp at hx
  | cons y tl ih =>
    intro iter hiter oi self r h x hout hmt hmt1
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter y tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      rcases List.mem_cons.mp hout with rfl | hx'
      · -- the member was already in the slot: its triple already holds
        have hin : x ∈ bs.elems := ((btreeSet_contains_mtState bs x true).mp hb).mp rfl
        have ht : Triple self ⟨i, scs⟩ x sso :=
          (touch_triple_slot_iff self ⟨i, scs⟩ sso bs tb h1 x).mpr hin
        exact insertOverlapsForLoop3_triple i scs off scs1 sso tl it1 hval oi (tb bs) r h3
          ⟨i, scs⟩ x sso
          ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ x sso).mpr ht)
      · exact ih it1 hval oi (tb bs) r h3 x hx' hmt hmt1
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      obtain ⟨hself1, hiter2, htgt1, hme_eq⟩ := body_parts (y := y) h4'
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
      by_cases hmeT : hme = true
      · rw [if_pos hmeT] at h5'
        rcases List.mem_cons.mp hout with rfl | hx'
        · -- the loop's own mutex test fired, contradicting the hypothesis
          have htest : (if sso = 0#i64 then
              (if x.tape_cell_state != scs1 then decide (x.tape_no = i) else false) else false)
              = true := by
            rw [← hme_eq]
            exact hmeT
          have htrue := htme_eq_true (i := i) (scs1 := scs1) (x := x) (sso := sso) htest
          rw [hmt1] at htrue
          simp at htrue
        · exact ih iter2 (by rw [hiter2]; exact hval) oi self1 r h5' x hx' hmt hmt1
      · rw [if_neg hmeT] at h5'
        obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        rcases List.mem_cons.mp hout with rfl | hx'
        · -- the insert branch: `insert_direct_overlap` inserts `(source, x, sso)`
          have hmt' : HTME ⟨i, scs⟩ tgt1 sso = Result.ok false := by
            rw [htgt1]; exact hmt
          have hins : Triple self2 ⟨i, scs⟩ x sso := by
            rw [← htgt1]
            exact insert_direct_overlap_triple self1 ⟨i, scs⟩ tgt1 sso hmt' (b1, self2) h6
          have hchain : Triple self5 ⟨i, scs⟩ x sso := by
            have h2' : Triple (tb1 bs1) ⟨i, scs⟩ x sso :=
              (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 ⟨i, scs⟩ x sso).mpr hins
            have h3' : Triple self4 ⟨i, scs⟩ x sso :=
              insert_direct_overlap_triple_preserve (tb1 bs1) tgt1 ⟨i, scs⟩ i1 (b3, self4) h16
                ⟨i, scs⟩ x sso h2'
            exact validate_triple self4 ⟨i, scs⟩ self5 h18 ⟨i, scs⟩ x sso h3'
          exact insertOverlapsForLoop3_triple i scs off scs1 sso tl iter2
            (by rw [hiter2]; exact hval) ((oi || b1) || b3) self5 r h19' ⟨i, scs⟩ x sso hchain
        · exact ih iter2 (by rw [hiter2]; exact hval) ((oi || b1) || b3) self5 r h19' x hx' hmt hmt1

/-! ## §3 The offset loop inserts the shifted triple

`insert_overlaps_for`'s offset loop walks the *keys* of the target's row; at the key `d` inside
the window it hands the target's slot to the snapshot loop of §2, which inserts `(src, y, off+d)`
for every non-mutex snapshot member `y`.  Hence: **a triple `(tgt, y, d)` of the input whose
shifted offset `off + d` is non-mutex and inside the window becomes a triple `(src, y, off + d)`
of the output** — the fact `fsm_merge_key` needs for a written state (FINDING 3 of session 32). -/

/-- **The offset loop establishes the shifted triple.** -/
theorem insertOverlapsForLoop0_some_insert (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) :
    ∀ (l : List Std.I64), ∀ (iter : IVi), iter.val = l → ∀ (oi : Bool) (self : TO)
      (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
        (some lo) (some hi) scs1 oi = Result.ok r →
      ∀ (y : MTState) (d sso : Std.I64), d ∈ l → Triple self tgt y d →
        (off + d : Result Std.I64) = Result.ok sso →
        lo ≤ sso → sso ≤ hi → HTME ⟨i, scs⟩ y sso = Result.ok false →
        HTME ⟨i, scs1⟩ y sso = Result.ok false → Triple r.1 ⟨i, scs⟩ y sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h y d sso hd ht hsso hlo hhi hmt hmt1
    simp at hd
  | cons xh tl ih =>
    intro iter hiter oi self r h y d sso hd ht hsso hlo hhi hmt hmt1
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter xh tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso_d, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + xh : Result Std.I64)) h
    split at hr1
    · next hlt =>
      -- the shifted offset is below the window: the recursion keeps everything
      rcases List.mem_cons.mp hd with heq | hd'
      · exfalso
        rw [heq] at hsso
        have h1 : sso_d = sso := Result.ok_injective (hss.symm.trans hsso)
        rw [h1] at hlt
        exact (not_le.mpr hlt) hlo
      · exact ih it1 hval oi self r hr1 y d sso hd' ht hsso hlo hhi hmt hmt1
    · next hlt =>
      split at hr1
      · next hgt =>
        -- … or above it: same
        rcases List.mem_cons.mp hd with heq | hd'
        · exfalso
          rw [heq] at hsso
          have h1 : sso_d = sso := Result.ok_injective (hss.symm.trans hsso)
          rw [h1] at hgt
          exact (not_le.mpr hgt) hhi
        · exact ih it1 hval oi self r hr1 y d sso hd' ht hsso hlo hhi hmt hmt1
      · next hgt =>
        -- inside the window: the body runs the snapshot loop on `(tgt, xh)`'s slot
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
        -- the snapshot's content: `iter2.val = bs1.elems`
        have hi1 : i1 = ({ elems := bs1.elems } : alloc.collections.btree.set.Iter MTState) :=
          (Result.ok_injective (h5 : alloc.collections.btree.set.BTreeSet.iter
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs1 = Result.ok i1)).symm
        have hm : m = ({ iter := ({ elems := bs1.elems } :
            alloc.collections.btree.set.Iter MTState), f :=
            (() : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1) } :
            core.iter.adapters.map.Map _ _) := by
          rw [← hi1]
          exact (Result.ok_injective (h7 : core.iter.traits.iterator.Iterator.map.default
            (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
            C1Inst i1 () = Result.ok m)).symm
        have hprev : prev.val = bs1.elems := by
          rw [hm] at h9
          exact snapshot_collect bs1 () prev h9
        have hiter2val : iter2.val = bs1.elems := by
          rw [show iter2 = prev from (Result.ok_injective (h11 :
            alloc.vec.IntoIteratorVec.into_iter prev = Result.ok iter2)).symm]
          exact hprev
        rcases List.mem_cons.mp hd with heq | hd'
        · -- the triple's own offset: `y` is in the snapshot, so the loop inserts
          rw [heq] at hsso
          have hsso' : sso = sso_d := (Result.ok_injective (hss.symm.trans hsso)).symm
          rw [hsso'] at hmt hmt1
          have ht1 : Triple (tb bs) tgt y xh := by
            obtain ⟨ts, hslot, hy⟩ := (triple_slot_iff (tb bs) tgt y d).mp
              ((touchBack_triple_idem self ⟨i, scs⟩ sso_d bs tb h1 tgt y d).mpr ht)
            rw [heq] at hslot
            exact (triple_slot_iff (tb bs) tgt y xh).mpr ⟨ts, hslot, hy⟩
          have hmem : y ∈ bs1.elems :=
            (touch_triple_slot_iff (tb bs) tgt xh bs1 tb1 h3 y).mp ht1
          have hins : Triple self2 ⟨i, scs⟩ y sso_d :=
            insertOverlapsForLoop3_insert i scs off scs1 sso_d iter2.val iter2 rfl oi
              (tb1 bs1) (self2, oi1) h13 y (by rw [hiter2val]; exact hmem) hmt hmt1
          exact (triple_offset_congr r.1 ⟨i, scs⟩ y hsso').mpr
            (insertOverlapsForLoop0_some_triple i scs off tgt lo hi scs1 tl it1 hval oi1
              self2 r h14 ⟨i, scs⟩ y sso_d hins)
        · -- another offset: transport the triple through the body and recurse
          have h1' : Triple (tb bs) tgt y d :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso_d bs tb h1 tgt y d).mpr ht
          have h2' : Triple (tb1 bs1) tgt y d :=
            (touchBack_triple_idem (tb bs) tgt xh bs1 tb1 h3 tgt y d).mpr h1'
          have h3' : Triple self2 tgt y d :=
            insertOverlapsForLoop3_triple i scs off scs1 sso_d iter2.val iter2 rfl oi
              (tb1 bs1) (self2, oi1) h13 tgt y d h2'
          exact ih it1 hval oi1 self2 r h14 y d sso hd' h3' hsso hlo hhi hmt hmt1


end AutomataBuilder.TapeOverlapsTripleLoopSpecs
