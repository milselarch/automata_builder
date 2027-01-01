/-
The chain ladder's **mirror**: the loop's second `insert_direct_overlap` write.

`insert_overlaps_for(src, tgt, off)` inserts **two** triples for every triple `(tgt, z, k)` of the
target's row (`tape_overlaps.rs:415` and `:428`):

    (src, z, off + k)          and          (z, src, -off)

`TapeOverlapsTripleChainSpecs` / `TapeOverlapsTripleChainRoundSpecs` only ever track the first; the
second is what an offset-`0` triple of the *opposite* orientation needs (`TapeOverlapsTripleChainZeroSpecs`
calls them shapes B and D).  This module tracks it, at the level of the chain lemmas.

Why the mirror is not just "the same lemma with `src` and `tgt` swapped": the second triple's offset
is `-off` — the **call's** offset, not the shifted `off + k` — and the loop's short-circuits are all
about the *first* orientation.  Concretely, the inner state loop does

    1. `insert_direct_overlap src z sso`            (the first orientation)
    2. `insert_direct_overlap z src (-offset)`      (the mirror)

but before 1. it `continue`s if `(src, z, sso)` is already in the relation; and 1. itself returns
without doing anything if `(src, z, sso)` was already there.  So "the mirror exists" is *not*
automatic: it needs the extra hypothesis that the first-orientation triple was **not** already
present — and that hypothesis cannot be maintained across the loop's iterations without relating the
pair `(src, v, sso)` to the mirror `(v, src, -off)`.  This module therefore works in the case
`off = sso` (which is exactly the position-`0` case: `off = 0` and `k = 0`), where the two slots of
the first insert coincide, and carries the coupling

    **`v ∈ slot (src, sso)` ⟹ the mirror `(v, src, i1)` is already there, or `v`'s pair came from
    the base relation `R₀`**

as an explicit hypothesis, plus the (also explicit) hypothesis `¬ Triple R₀ src z sso` for the
element being chained.  The conclusion is therefore a disjunction:

    Triple r z src i1   ∨   Triple R₀ src z sso

— the right disjunct being exactly what the caller's `¬ StateMem`-shaped hypothesis excludes.

| lemma | content |
|---|---|
| `HTME_mirror_of_MutexL` (§0) | at offset `0` the mutex test is symmetric: the loop's inline `MutexL` gives `has_tape_mutual_exclusion z ⟨i, scs⟩ 0 = ok false`, i.e. the mirror insert's guard |
| `validate_triple_back` (§1) | `validate_mutual_overlaps_for` only *touches* `(source, 0)` and writes it back, so it removes no triple — the converse of `TapeOverlapsTripleInsertSpecs.validate_triple` |
| `insert_direct_overlap_row_back` (§1) | `insert_direct_overlap` grows the **source's** row only by `(tgt, off)`: a triple of `r.2`'s source row is a triple of `self`'s, or is exactly the inserted one |
| `insert_direct_overlap_self_back` (§1) | the `src = tgt` case of the two above: every write lands in that one row and writes the state itself, so the row grows only by `s` |
| `insert_direct_overlap_row_back_any` / `_col_back_any` (§1) | the two row-effect lemmas **without** the `src ≠ tgt` side condition (cased on it) — the form the loop needs, which has no information about its head |
| `touchBack_triple_back` (§1) | the backward dispatch of a write-back (dual to `touchBack_triple`): a triple of `tb y` is a triple of `self`, or it sits in the slot the write-back was handed |
| `insert_direct_overlap_pair` / `_source_pair` (§1) | `insert_direct_overlap`'s two sub-writes come as a pair, in both directions — the guard-free way to attribute a new triple to one of them |
| `insert_direct_overlap_symm_triple` (§1) | the second sub-write's triple on its own |
| `insert_direct_overlap_col_back_off` (§1) | the offset-sharp version of `_col_back`: the target's row grows **only** at `-. off`, and only by the source state (no `src ≠ tgt` hypothesis) |
| `neg_neg_i64` (§1) | `-.` is involutive on offsets that negate successfully (write 2's symmetric write lands at `-. i1 = off`) |
| **`insertOverlapsForLoop3_ins_mirror`** (§2) | the inner state loop inserts `(z, src, i1)` — with the side conditions for the *goal* state only, plus three conjunctions about what it adds to the source's row: the element is in the loop's snapshot; an `off`-offset one comes with its mirror `(v, src, i1)`; and **every** new one is at `sso` or `off` (or has element `src`) |
| **`insertOverlapsForLoop0_ins_mirror`** (§3) | the offset loop: `(tgt, z, k)` of the relation, `off + k = sso`, window, mutex-free, plus the coupling of `(src, z, sso)` ⇒ `(z, src, i1)` (or `R0` already held the pair) |
| `add_right_cancel` (§3 prep) | `off + ·` is injective on successful additions — the offset arithmetic the offset loop's case analysis needs |
| **`insert_overlaps_for_ins_mirror`** (§4) | the same at the function level (the offsets snapshot walks `k`) |
| `insert_direct_overlap_untouched` (§1) | a row that is neither `src`'s nor `tgt`'s is untouched (the "and nothing else changes" half the element-growth lemmas lack) |
| `insert_direct_overlap_symm0` (§1) | at offset `0` the two sub-writes land at the *same* offset, so `insert_direct_overlap` preserves `INV₀` (`∀ u v, (u,v,0) ∈ R → (v,u,0) ∈ R`) |
| `insertOverlapsForLoop3_symm0` / `insertOverlapsForLoop0_symm0` / `insert_overlaps_for_symm0` / `validate_symm0` / `propagate_overlap_symm0` (§2b) | the same for the two loops, the two functions and the validates: `INV₀` is preserved by the whole insertion code |
| **`propagate_overlap_ins_mirror`** (§5) | its second call: `(S, z, k)` ⇒ `(z, T, -.(-.off))`, i.e. shape B; its first call's twin (shape D) is the same lemma with the arguments swapped.  Its coupling hypothesis is quantified over **call 1's result relation** (the one bound inside the `do`-block), which makes it nameable and turns the obligation into “wherever call 1 lands, the pair comes with its mirror” — exactly call 1's target-row growth |
| **`propagate_overlap_ins_mirror_pos0`** (§5) | shape B at offset `0`, with `INV₀` in place of the coupling: the coupling of §5 is discharged from `insert_overlaps_for_symm0` because at offset `0` an existing pair *is* its own mirror |
| **`insert_overlaps_for_ins_mirror_pos0`** (§5) | shape D at offset `0`: §4's mirror for the *first* call, the same `INV₀` trade |
| `transitionLoop0Loop0Loop0_symm0` / `transitionLoop0Loop0_symm0` / **`transitionLoop0_symm0`** (§6) | the **round's insertion phase** (`transition_overlaps_loop0`) preserves `INV₀`: the only writer of the relation in the whole phase is `propagate_overlap`, so the three loops of `TapeOverlapsTripleChainRoundSpecs`'s ladder carry the invariant.  With it the offset-`0` *mirror* shapes are the chain lemmas' conclusions swapped — see `TapeOverlapsTripleChainZeroMirrorSpecs` |
-/
import AutomataBuilder.TapeOverlapsTripleChainSpecs
import AutomataBuilder.TapeOverlapsWfInsertSpecs
import AutomataBuilder.TapeOverlapsTripleChainRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.BuildRemapStatePathsSpecs (memB memB_iff)
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy setInsertBy btreeSet_insert_eq)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple slot triple_slot_iff touch_triple_slot_iff touchBack_triple_idem
   touchBack_slot_self touchBack_slot_other_state touchBack_slot_other_off
   touchBack_triple_other_state_iff touchBack_triple_other_off_iff touchBack_triple
   insert_direct_overlap_triple insert_direct_overlap_triple_preserve
   insertOverlapsForLoop3_triple insertOverlapsForLoop0_some_triple insertOverlapsFor_mono
   validate_triple touchState_triple_idem)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL HTME_of_MutexL add_ok_val
  SetIterMT MapMT iterToList_map KeysIter KClos KMapMT iterToList_keys mem_keys_of_lookupBy
  touchState_row_self OffMap)

namespace AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone

/-! ## §0 The mutex test in the other order

`has_tape_mutual_exclusion` asks "same tape, different cell states, offset `0`", which is symmetric
in its two states — while the loop's inline `MutexL` fixes `⟨i, scs⟩` as the source.  The mirror
insert is `insert_direct_overlap z src i1`, so its guard is `has_tape_mutual_exclusion z src i1` with
the *chained* state first; at offset `0` (the position-`0` case) the loop's test gives it. -/

/-- **The mutex test at offset `0`, read in the other order.** -/
theorem HTME_mirror_of_MutexL (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState)
    (hsso : sso = 0#i64) (h : MutexL i scs sso w = false) :
    HTME w ⟨i, scs⟩ sso = Result.ok false := by
  subst hsso
  by_cases hcell : w.tape_cell_state = scs
  · have hb : (w.tape_cell_state != scs) = false := by simp [hcell]
    unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
    by_cases htape : w.tape_no = i <;> simp [hb, htape]
  · have hb : (w.tape_cell_state != scs) = true :=
      bne_iff_ne.mpr hcell
    have hne : w.tape_no ≠ i := by
      intro hh
      have hmut : MutexL i scs 0#i64 w = true := by unfold MutexL; simp [hb, hh]
      rw [hmut] at h
      exact absurd h (by simp)
    unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
    by_cases htape : w.tape_no = i
    · exact absurd htape hne
    · simp [hb, htape]

/-! ## §1 The source row grows only by the inserted pair

Two facts about `insert_direct_overlap self src tgt off`: the trailing
`validate_mutual_overlaps_for` removes nothing (it touches `(src, 0)` and writes the slot back), and
the *only* element the call adds to `src`'s row is `tgt`, at offset `off`.  Together they say: a
triple of the result that is not the inserted one was already there. -/

/-- **`validate_mutual_overlaps_for` removes no triple** (the converse of
`TapeOverlapsTripleInsertSpecs.validate_triple`). -/
theorem validate_triple_back (self : TO) (st : MTState) (self' : TO)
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
    have hself' : self' = tb bs := (Result.ok_injective h6').symm
    have ht' : Triple (tb bs) s x o := by rwa [hself'] at ht
    exact (touchBack_triple_idem self st 0#i64 bs tb h1 s x o).mp ht'
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-- **The *symmetric* write of `insert_direct_overlap`**: in the non-mutex branch its second
`BTreeSet::insert` puts `src` into the target's slot at `-. off`, so the call establishes
`(tgt, src, -. off)` as well as its first-orientation triple.  `insert_direct_overlap_triple` only
tracks the first of the two; this is the other one, and it is what pairs the loop's
`(src, x, off)` write — the second sub-write is reached only once the first one succeeded. -/
theorem insert_direct_overlap_symm_triple (self : TO) (src tgt : MTState) (off i : Std.I64)
    (hmt : HTME src tgt off = Result.ok false)
    (hneg : (-. off : Result Std.I64) = Result.ok i) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (hb : r.1 = true) :
    Triple r.2 tgt src i := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  unfold HTME at hmt
  rw [hmt] at hr
  simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false] at hr
  obtain ⟨v1, h1, hr1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  obtain ⟨bs1, tb1⟩ := v1
  obtain ⟨i0, h2, hr2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
  obtain ⟨v3, h3, hr3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr2
  obtain ⟨bsT, tbT⟩ := v3
  obtain ⟨v4, h4, hr4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr3
  obtain ⟨bsS, tbS⟩ := v4
  obtain ⟨v5, h5, hr5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr4
  obtain ⟨b1, bs6⟩ := v5
  have hi0 : i0 = i := Result.ok_injective (h2.symm.trans hneg)
  cases b1 with
  | false =>
    have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
    have hb0 : r.1 = false := (congrArg Prod.fst (Result.ok_injective hfin)).symm
    rw [hb] at hb0
    exact absurd hb0 (by simp)
  | true =>
    obtain ⟨v6, h6, hr6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr5
    obtain ⟨bs7, tb7⟩ := v6
    obtain ⟨b7, bs8, h7, hr7⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok hr6
    obtain ⟨self', h8, hr8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr7
    obtain ⟨u, h9, hr9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr8
    have hfin : Result.ok (true, self') = Result.ok r := hr9
    have hr2' : r.2 = self' := (congrArg Prod.snd (Result.ok_injective hfin)).symm
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs7 src] at h7
    have hb8 : bs8 = (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h7)).symm
    rw [hb8] at h8
    rw [hr2']
    have hslot : slot (tb7 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet)) tgt i0
        = some (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) :=
      touchBack_slot_self (tbS bs6) tgt i0 bs7 tb7 h6
        (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet)
    have hmem : src ∈ (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet).elems :=
      AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_self mtStateBEq mtStateBEq_iff
        src bs7.elems
    refine validate_triple (tb7 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet)) src self'
      h8 tgt src i ?_
    rw [← hi0]
    exact (triple_slot_iff _ tgt src i0).mpr
      ⟨(⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet), hslot, hmem⟩

/-- **`insert_direct_overlap`'s two writes are paired.**  If the target's row ends up holding
`(src, -. off)` — the offset its *second* sub-write uses — then either it was there before, or the
call inserted, in which case its first sub-write also put `(src, tgt, off)` in the source's row.
This is the fact the loop's *second* `insert_direct_overlap` (the mirror insert) turns on: the new
offset-`off` triple it leaves in the source's row is always accompanied by the mirror triple. -/
theorem insert_direct_overlap_pair (self : TO) (src tgt : MTState) (off i : Std.I64)
    (hneg : (-. off : Result Std.I64) = Result.ok i) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (h : Triple r.2 tgt src i) :
    Triple self tgt src i ∨ Triple r.2 src tgt off := by
  have hrcopy := hr
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hrcopy
  obtain ⟨b, hg, hrcopy⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hrcopy
  cases b with
  | true =>
    simp only [if_true] at hrcopy
    have hr2 : r = (false, self) := (Result.ok_injective hrcopy).symm
    exact Or.inl (by rw [hr2] at h; exact h)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrcopy
    have hmt : HTME src tgt off = Result.ok false := hg
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hrcopy
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i0, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i0
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · exact Or.inr (insert_direct_overlap_triple self src tgt off hmt r hr)
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      -- the insert reported "not added", so the slot it wrote back is content-identical
      have h9' := h9
      rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h9'
      have hp := Result.ok_injective h9'
      have hbs3 : bs3 = (⟨(setInsertBy mtStateBEq tgt bs2.elems).2⟩ : MTSSet) :=
        congrArg Prod.snd hp.symm
      have hb1f : (setInsertBy mtStateBEq tgt bs2.elems).1 = false := by
        have h1' : b1 = (setInsertBy mtStateBEq tgt bs2.elems).1 := congrArg Prod.fst hp.symm
        rw [h1'] at hb1
        cases h : (setInsertBy mtStateBEq tgt bs2.elems).1 with
        | true => exact absurd h hb1
        | false => rfl
      have hsnd := AutomataBuilder.TapeOverlapsWfInsertSpecs.setInsertBy_snd_of_fst_false
        mtStateBEq tgt bs2.elems hb1f
      have hbs3' : bs3 = bs2 := by rw [hbs3, hsnd]
      rw [hr2, hbs3'] at h
      exact Or.inl ((touchBack_triple_idem self src off bs tb h1 tgt src i).mp
        ((touchBack_triple_idem (tb bs) tgt i0 bs1 tb1 h5 tgt src i).mp
          ((touchBack_triple_idem (tb1 bs1) src off bs2 tb2 h7 tgt src i).mp h)))

/-- **The dual pairing**: if the *source* row of `insert_direct_overlap`'s result holds its own
`(src, tgt, off)` write, then either that was there before, or the call inserted and the target row
holds the mirror `(tgt, src, -. off)`.  Together with `insert_direct_overlap_pair` this says the two
sub-writes of a successful call always come as a pair, which is what the loop's second
`insert_direct_overlap` contributes to the source's row. -/
theorem insert_direct_overlap_source_pair (self : TO) (src tgt : MTState) (off i : Std.I64)
    (hneg : (-. off : Result Std.I64) = Result.ok i) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (h : Triple r.2 src tgt off) :
    Triple self src tgt off ∨ Triple r.2 tgt src i := by
  have hrcopy := hr
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hrcopy
  obtain ⟨b, hg, hrcopy⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hrcopy
  cases b with
  | true =>
    simp only [if_true] at hrcopy
    have hr2 : r = (false, self) := (Result.ok_injective hrcopy).symm
    exact Or.inl (by rw [hr2] at h; exact h)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrcopy
    have hmt : HTME src tgt off = Result.ok false := hg
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hrcopy
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i0, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i0
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨u6, bs5⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u7, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u8, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr1 : r.1 = true := by
        rw [← Result.ok_injective h18]
      exact Or.inr (insert_direct_overlap_symm_triple self src tgt off i hmt hneg r hr hr1)
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      have h9' := h9
      rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h9'
      have hp := Result.ok_injective h9'
      have hbs3 : bs3 = (⟨(setInsertBy mtStateBEq tgt bs2.elems).2⟩ : MTSSet) :=
        congrArg Prod.snd hp.symm
      have hb1f : (setInsertBy mtStateBEq tgt bs2.elems).1 = false := by
        have h1' : b1 = (setInsertBy mtStateBEq tgt bs2.elems).1 := congrArg Prod.fst hp.symm
        rw [h1'] at hb1
        cases h : (setInsertBy mtStateBEq tgt bs2.elems).1 with
        | true => exact absurd h hb1
        | false => rfl
      have hsnd := AutomataBuilder.TapeOverlapsWfInsertSpecs.setInsertBy_snd_of_fst_false
        mtStateBEq tgt bs2.elems hb1f
      have hbs3' : bs3 = bs2 := by rw [hbs3, hsnd]
      rw [hr2, hbs3'] at h
      exact Or.inl ((touchBack_triple_idem self src off bs tb h1 src tgt off).mp
        ((touchBack_triple_idem (tb bs) tgt i0 bs1 tb1 h5 src tgt off).mp
          ((touchBack_triple_idem (tb1 bs1) src off bs2 tb2 h7 src tgt off).mp h)))

/-- **The code's `Neg<i64>` is involutive on offsets that negate successfully.**  Needed because
`insert_direct_overlap`'s *own* second write goes to `-. offset`: for the mirror insert
`insert_direct_overlap z src i1` that symmetric write lands at `-. i1 = off`, i.e. at the same offset
the loop's first insert uses. -/
theorem neg_neg_i64 {off i1 : Std.I64} (h : (-. off : Result Std.I64) = Result.ok i1) :
    (-. i1 : Result Std.I64) = Result.ok off := by
  have hv : i1.val = -off.val := by
    have h2 : Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (-off.val)) Error.integerOverflow
        = Result.ok i1 := h
    have h3 := IScalar.tryMkOpt_eq IScalarTy.I64 (-off.val)
    cases hk : IScalar.tryMkOpt IScalarTy.I64 (-off.val) with
    | none => rw [hk] at h2; simp [Result.ofOption] at h2
    | some y =>
      rw [hk] at h2
      rw [hk] at h3
      obtain ⟨hyv, -⟩ := h3
      simp only [Result.ofOption, Result.ok.injEq] at h2
      rw [← h2]
      exact hyv
  show Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (-i1.val)) Error.integerOverflow
      = Result.ok off
  rw [hv, neg_neg]
  have h3 := IScalar.tryMkOpt_eq IScalarTy.I64 off.val
  cases hk : IScalar.tryMkOpt IScalarTy.I64 off.val with
  | none =>
    rw [hk] at h3
    exact absurd (IScalar.hBounds off) h3
  | some y =>
    rw [hk] at h3
    obtain ⟨hyv, -⟩ := h3
    simp only [Result.ofOption, Result.ok.injEq]
    exact IScalar.eq_of_val_eq hyv

/-- **The backward dispatch of a write-back** (dual to `touchBack_triple`): a triple of `tb y` is a
triple of `self`, unless it sits in the slot the write-back was handed — and then its element is in
`y` itself.  No side condition on offsets, so this covers the write-back's *own* slot. -/
theorem touchBack_triple_back (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (x : MTState) (o : Std.I64) (ht : Triple (tb y) st x o) :
    Triple self st x o ∨ (o = off ∧ x ∈ y.elems) := by
  by_cases ho : eqI64 o off = true
  · have hoo : o = off := (eqI64_iff o off).mp ho
    refine Or.inr ⟨hoo, ?_⟩
    obtain ⟨ts, hsl, hx⟩ := (triple_slot_iff (tb y) st x o).mp ht
    rw [hoo, touchBack_slot_self self st off bs tb h y] at hsl
    obtain rfl := Option.some.inj hsl
    exact hx
  · have hof : eqI64 o off = false := by
      by_cases h' : eqI64 o off = true
      · exact absurd h' ho
      · simpa using h'
    exact Or.inl ((touchBack_triple_other_off_iff self st off bs tb h y x o hof).mp ht)

/-- **`insert_direct_overlap` grows the source's row only by `(tgt, off)`.**  Any triple
`(src, v, o)` of the result is a triple of `self` — unless it is exactly the pair the call inserts.
The hypothesis `src ≠ tgt` only keeps the call's *other* write (into `tgt`'s row) away from `src`'s
row. -/
theorem insert_direct_overlap_row_back (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (hne : mtStateBEq src tgt = false)
    (v : MTState) (o : Std.I64) (h : Triple r.2 src v o) :
    Triple self src v o ∨ (v = tgt ∧ o = off) := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, hb, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h
    exact Or.inl h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    -- the two facts about `bs3`, the set written back into the slot `(src, off)`
    have hbs3 : bs3 = (⟨(setInsertBy mtStateBEq tgt bs2.elems).2⟩ : MTSSet) := by
      have h9' := h9
      rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h9'
      exact (congrArg Prod.snd (Result.ok_injective h9')).symm
    have hself : slot (tb2 bs3) src off = some bs3 :=
      touchBack_slot_self (tb1 bs1) src off bs2 tb2 h7 bs3
    -- `v ∈ bs3` reads as the inserted element, or as an element of the pre-existing slot
    have hmem : ∀ hv3 : v ∈ bs3.elems,
        Triple self src v off ∨ (v = tgt ∧ off = off) := by
      intro hv3
      rw [hbs3] at hv3
      rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
        mtStateBEq_iff tgt v bs2.elems).mp hv3 with heq | hmem
      · exact Or.inr ⟨heq, rfl⟩
      · refine Or.inl ?_
        exact (touchBack_triple_idem self src off bs tb h1 src v off).mp
          ((touchBack_triple_idem (tb bs) tgt i bs1 tb1 h5 src v off).mp
            ((touch_triple_slot_iff (tb1 bs1) src off bs2 tb2 h7 v).mpr hmem))
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · -- `b1 = true`: the write into `tgt`'s row keeps `src`'s, and the validates keep everything
      rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨bs4, tb3⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u5, bs5⟩ := v5
      obtain ⟨self5, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u7, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr2 : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective h18)).symm
      have hsl : Triple self5 src v o := by rw [hr2] at h; exact h
      have hT4 : Triple (tb3 bs5) src v o := validate_triple_back (tb3 bs5) src self5 h15
        src v o hsl
      by_cases ho : eqI64 o off = true
      · have hoo : o = off := (eqI64_iff o off).mp ho
        obtain ⟨ts', hsl', hv'⟩ := (triple_slot_iff (tb3 bs5) src v off).mp (by rw [hoo] at hT4; exact hT4)
        have hpres : slot (tb3 bs5) src off = slot (tb2 bs3) src off :=
          touchBack_slot_other_state (tb2 bs3) tgt src i bs4 tb3 h11 bs5 off hne
        rw [hpres, hself] at hsl'
        obtain rfl := Option.some.inj hsl'
        rcases hmem hv' with hok | ⟨heq, -⟩
        · exact Or.inl (by rw [hoo]; exact hok)
        · exact Or.inr ⟨heq, hoo⟩
      · have hoff : eqI64 o off = false := by
          by_cases h' : eqI64 o off = true
          · exact absurd h' ho
          · simpa using h'
        have h1' : slot (tb3 bs5) src o = slot (tb2 bs3) src o :=
          touchBack_slot_other_state (tb2 bs3) tgt src i bs4 tb3 h11 bs5 o hne
        have h2' : slot (tb2 bs3) src o = slot (tb1 bs1) src o :=
          touchBack_slot_other_off (tb1 bs1) src off bs2 tb2 h7 bs3 o hoff
        have h3' : slot (tb1 bs1) src o = slot (tb bs) src o :=
          touchBack_slot_other_state (tb bs) tgt src i bs1 tb1 h5 bs1 o hne
        have h4' : slot (tb bs) src o = slot self src o :=
          touchBack_slot_other_off self src off bs tb h1 bs o hoff
        obtain ⟨ts'', hsl'', hv''⟩ := (triple_slot_iff (tb3 bs5) src v o).mp hT4
        have hchain : slot (tb3 bs5) src o = slot self src o := by rw [h1', h2', h3', h4']
        exact Or.inl ((triple_slot_iff self src v o).mpr ⟨ts'', by rw [← hchain]; exact hsl'', hv''⟩)
    · -- `b1 = false`: the result is `tb2 bs3` itself
      rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      by_cases ho : eqI64 o off = true
      · have hoo : o = off := (eqI64_iff o off).mp ho
        have h3 : Triple (tb2 bs3) src v off := by
          rw [hoo] at h
          rw [hr2] at h
          exact h
        obtain ⟨ts', hsl', hv'⟩ := (triple_slot_iff (tb2 bs3) src v off).mp h3
        rw [hself] at hsl'
        obtain rfl := Option.some.inj hsl'
        rcases hmem hv' with hok | ⟨heq, -⟩
        · exact Or.inl (by rw [hoo]; exact hok)
        · exact Or.inr ⟨heq, hoo⟩
      · have hoff : eqI64 o off = false := by
          by_cases h' : eqI64 o off = true
          · exact absurd h' ho
          · simpa using h'
        have h3 : Triple (tb2 bs3) src v o := by rw [hr2] at h; exact h
        obtain ⟨ts, hslot, hv⟩ := (triple_slot_iff (tb2 bs3) src v o).mp h3
        have h1' : slot (tb2 bs3) src o = slot (tb1 bs1) src o :=
          touchBack_slot_other_off (tb1 bs1) src off bs2 tb2 h7 bs3 o hoff
        have h2' : slot (tb1 bs1) src o = slot (tb bs) src o :=
          touchBack_slot_other_state (tb bs) tgt src i bs1 tb1 h5 bs1 o hne
        have h3' : slot (tb bs) src o = slot self src o :=
          touchBack_slot_other_off self src off bs tb h1 bs o hoff
        have hchain : slot (tb2 bs3) src o = slot self src o := by rw [h1', h2', h3']
        exact Or.inl ((triple_slot_iff self src v o).mpr ⟨ts, by rw [← hchain]; exact hslot, hv⟩)

/-- **`mtStateBEq` is symmetric.** -/
theorem mtStateBEq_false_symm {a b : MTState} (h : mtStateBEq a b = false) :
    mtStateBEq b a = false := by
  by_cases h' : mtStateBEq b a = true
  · have hba : b = a := (mtStateBEq_iff b a).mp h'
    have hab : mtStateBEq a b = true := (mtStateBEq_iff a b).mpr hba.symm
    rw [hab] at h
    exact absurd h (by simp)
  · simpa using h'

/-- **`insert_direct_overlap` grows the target's row only by the source state.**  The dual of
`insert_direct_overlap_row_back`, with the offset dropped: the only *element* the call adds to
`tgt`'s row is `src` (at offset `-off`, but that is not needed here). -/
theorem insert_direct_overlap_col_back (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (hne : mtStateBEq src tgt = false)
    (w : MTState) (o : Std.I64) (h : Triple r.2 tgt w o) :
    Triple self tgt w o ∨ w = src := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, hb, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h
    exact Or.inl h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    have hne' : mtStateBEq tgt src = false := mtStateBEq_false_symm hne
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    -- back from `tb2 bs3` to `self` at the state `tgt`: the write-back there is at `src`
    have hstep0 : Triple (tb2 bs3) tgt w o → Triple self tgt w o := by
      intro ht
      have hA : Triple (tb1 bs1) tgt w o :=
        (touchBack_triple_other_state_iff (tb1 bs1) src tgt off bs2 tb2 h7 bs3 w o hne').mp ht
      exact (touchBack_triple_idem self src off bs tb h1 tgt w o).mp
        ((touchBack_triple_idem (tb bs) tgt i bs1 tb1 h5 tgt w o).mp hA)
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨bs4, tb3⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u5, bs5⟩ := v5
      obtain ⟨self5, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u7, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr2 : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective h18)).symm
      have hsl : Triple self5 tgt w o := by rw [hr2] at h; exact h
      have hT4 : Triple (tb3 bs5) tgt w o := validate_triple_back (tb3 bs5) src self5 h15
        tgt w o hsl
      have hbs5 : bs5 = (⟨(setInsertBy mtStateBEq src bs4.elems).2⟩ : MTSSet) := by
        have h13' := h13
        rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
          mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h13'
        exact (congrArg Prod.snd (Result.ok_injective h13')).symm
      have hsl5 : slot (tb3 bs5) tgt i = some bs5 :=
        touchBack_slot_self (tb2 bs3) tgt i bs4 tb3 h11 bs5
      by_cases ho : eqI64 o i = true
      · have hoo : o = i := (eqI64_iff o i).mp ho
        obtain ⟨ts', hsl', hv'⟩ := (triple_slot_iff (tb3 bs5) tgt w i).mp (by rw [hoo] at hT4; exact hT4)
        rw [hsl5] at hsl'
        obtain rfl := Option.some.inj hsl'
        rw [hbs5] at hv'
        rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
          mtStateBEq_iff src w bs4.elems).mp hv' with heq | hmem
        · exact Or.inr heq
        · refine Or.inl (hstep0 ?_)
          rw [hoo]
          exact (touch_triple_slot_iff (tb2 bs3) tgt i bs4 tb3 h11 w).mpr hmem
      · have hof : eqI64 o i = false := by
          by_cases h' : eqI64 o i = true
          · exact absurd h' ho
          · simpa using h'
        have h1' : slot (tb3 bs5) tgt o = slot (tb2 bs3) tgt o :=
          touchBack_slot_other_off (tb2 bs3) tgt i bs4 tb3 h11 bs5 o hof
        obtain ⟨ts', hsl', hv'⟩ := (triple_slot_iff (tb3 bs5) tgt w o).mp hT4
        exact Or.inl (hstep0 ((triple_slot_iff (tb2 bs3) tgt w o).mpr
          ⟨ts', by rw [← h1']; exact hsl', hv'⟩))
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      have h3 : Triple (tb2 bs3) tgt w o := by rw [hr2] at h; exact h
      exact Or.inl (hstep0 h3)

/-- **`insert_direct_overlap self s s off` grows row `s` only by `s`.**  The `src = tgt` case of
`insert_direct_overlap_row_back`/`_col_back` — the one those lemmas' `src ≠ tgt` hypothesis excludes.
Every write the call makes lands in row `s` (at the two offsets `off` and `-off`), and each of them
writes the *state* `s` into its slot, so no element other than `s` can appear. -/
theorem insert_direct_overlap_self_back (self : TO) (s : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self s s off = Result.ok r)
    (v : MTState) (o : Std.I64) (h : Triple r.2 s v o) :
    Triple self s v o ∨ v = s := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, hb, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h
    exact Or.inl h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    have hbs3 : bs3 = (⟨(setInsertBy mtStateBEq s bs2.elems).2⟩ : MTSSet) := by
      have h9' := h9
      rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 s] at h9'
      exact (congrArg Prod.snd (Result.ok_injective h9')).symm
    -- the four write-backs, innermost first: each one either leaves the slot alone, or is the slot
    -- the triple sits in, in which case the element is one of the set that write-back was handed
    have stepD : Triple (tb bs) s v o → Triple self s v o ∨ v = s := by
      intro ht
      rcases touchBack_triple_back self s off bs tb h1 bs v o ht with h' | ⟨ho', hv⟩
      · exact Or.inl h'
      · exact Or.inl (ho' ▸ ((touch_triple_slot_iff self s off bs tb h1 v).mpr hv))
    have stepC : Triple (tb1 bs1) s v o → Triple (tb bs) s v o ∨ v = s := by
      intro ht
      rcases touchBack_triple_back (tb bs) s i bs1 tb1 h5 bs1 v o ht with h' | ⟨ho', hv⟩
      · exact Or.inl h'
      · exact Or.inl (ho' ▸ ((touch_triple_slot_iff (tb bs) s i bs1 tb1 h5 v).mpr hv))
    have stepB : Triple (tb2 bs3) s v o → Triple (tb1 bs1) s v o ∨ v = s := by
      intro ht
      rcases touchBack_triple_back (tb1 bs1) s off bs2 tb2 h7 bs3 v o ht with h' | ⟨ho', hv⟩
      · exact Or.inl h'
      · rw [hbs3] at hv
        rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
          mtStateBEq_iff s v bs2.elems).mp hv with heq | hmem
        · exact Or.inr heq
        · exact Or.inl (ho' ▸ ((touch_triple_slot_iff (tb1 bs1) s off bs2 tb2 h7 v).mpr hmem))
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch s i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 s
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for s
          self5.validate_symmetric_overlaps_for s
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨bs4, tb3⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u5, bs5⟩ := v5
      obtain ⟨self5, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u7, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr2 : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective h18)).symm
      have hbs5 : bs5 = (⟨(setInsertBy mtStateBEq s bs4.elems).2⟩ : MTSSet) := by
        have h13' := h13
        rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
          mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 s] at h13'
        exact (congrArg Prod.snd (Result.ok_injective h13')).symm
      have hT4 : Triple (tb3 bs5) s v o :=
        validate_triple_back (tb3 bs5) s self5 h15 s v o (by rw [hr2] at h; exact h)
      have stepA : Triple (tb2 bs3) s v o ∨ v = s := by
        rcases touchBack_triple_back (tb2 bs3) s i bs4 tb3 h11 bs5 v o hT4 with h' | ⟨ho', hv⟩
        · exact Or.inl h'
        · rw [hbs5] at hv
          rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
            mtStateBEq_iff s v bs4.elems).mp hv with heq | hmem
          · exact Or.inr heq
          · exact Or.inl (ho' ▸ ((touch_triple_slot_iff (tb2 bs3) s i bs4 tb3 h11 v).mpr hmem))
      rcases stepA with hA | hA
      · rcases stepB hA with hB | hB
        · rcases stepC hB with hC | hC
          · exact stepD hC
          · exact Or.inr hC
        · exact Or.inr hB
      · exact Or.inr hA
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      rcases stepB (by rw [hr2] at h; exact h) with hB | hB
      · rcases stepC hB with hC | hC
        · exact stepD hC
        · exact Or.inr hC
      · exact Or.inr hB

/-- **The target row grows only at `-. off`, and only by the source state.**  The offset-sharpening
of `insert_direct_overlap_col_back`: the call's *second* sub-write is the only write into `tgt`'s row,
and it is at offset `-. off`.  When `src = tgt` that row is also the source's, so the call's *first*
sub-write lands there too — hence the `src = tgt` escape hatch (in which case the element is `src`
anyway) instead of a `src ≠ tgt` hypothesis. -/
theorem insert_direct_overlap_col_back_off (self : TO) (src tgt : MTState) (off i : Std.I64)
    (hneg : (-. off : Result Std.I64) = Result.ok i) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (w : MTState) (o : Std.I64) (h : Triple r.2 tgt w o) :
    Triple self tgt w o ∨ (w = src ∧ (o = i ∨ src = tgt)) := by
  by_cases hne : mtStateBEq src tgt = false
  swap
  · have heq : src = tgt := by
      have ht : mtStateBEq src tgt = true := by
        by_cases h' : mtStateBEq src tgt = false
        · exact absurd h' hne
        · simpa using h'
      exact (mtStateBEq_iff src tgt).mp ht
    subst heq
    rcases insert_direct_overlap_self_back self src off r hr w o h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', Or.inr rfl⟩
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, hb, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h
    exact Or.inl h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i0, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    have hi0 : i0 = i := Result.ok_injective (h3.symm.trans hneg)
    -- back from `tb2 bs3` to `self` in the *target*'s row: the write-back at `(src, off)` is at
    -- another state, so it leaves that row alone at every offset
    have hstep0 : Triple (tb2 bs3) tgt w o → Triple self tgt w o := by
      intro ht
      have hne' : mtStateBEq tgt src = false := mtStateBEq_false_symm hne
      have hA : Triple (tb1 bs1) tgt w o :=
        (touchBack_triple_other_state_iff (tb1 bs1) src tgt off bs2 tb2 h7 bs3 w o hne').mp ht
      exact (touchBack_triple_idem self src off bs tb h1 tgt w o).mp
        ((touchBack_triple_idem (tb bs) tgt i0 bs1 tb1 h5 tgt w o).mp hA)
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i0
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨bs4, tb3⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u5, bs5⟩ := v5
      obtain ⟨self5, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u7, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr2 : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective h18)).symm
      have hT4 : Triple (tb3 bs5) tgt w o :=
        validate_triple_back (tb3 bs5) src self5 h15 tgt w o (by rw [hr2] at h; exact h)
      have hbs5 : bs5 = (⟨(setInsertBy mtStateBEq src bs4.elems).2⟩ : MTSSet) := by
        have h13' := h13
        rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
          mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h13'
        exact (congrArg Prod.snd (Result.ok_injective h13')).symm
      by_cases ho : eqI64 o i0 = true
      · -- the one slot the call writes: `-. off`'s content is `src` inserted into the old one
        have hoo : o = i0 := (eqI64_iff o i0).mp ho
        obtain ⟨ts', hsl', hv'⟩ :=
          (triple_slot_iff (tb3 bs5) tgt w i0).mp (by rw [hoo] at hT4; exact hT4)
        rw [touchBack_slot_self (tb2 bs3) tgt i0 bs4 tb3 h11 bs5] at hsl'
        obtain rfl := Option.some.inj hsl'
        rw [hbs5] at hv'
        rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
          mtStateBEq_iff src w bs4.elems).mp hv' with heq | hmem
        · exact Or.inr ⟨heq, Or.inl (by rw [hoo, ← hi0])⟩
        · refine Or.inl (hstep0 ?_)
          rw [hoo]
          exact (touch_triple_slot_iff (tb2 bs3) tgt i0 bs4 tb3 h11 w).mpr hmem
      · have hof : eqI64 o i0 = false := by
          by_cases h' : eqI64 o i0 = true
          · exact absurd h' ho
          · simpa using h'
        have h1' : slot (tb3 bs5) tgt o = slot (tb2 bs3) tgt o :=
          touchBack_slot_other_off (tb2 bs3) tgt i0 bs4 tb3 h11 bs5 o hof
        obtain ⟨ts', hsl', hv'⟩ := (triple_slot_iff (tb3 bs5) tgt w o).mp hT4
        exact Or.inl (hstep0 ((triple_slot_iff (tb2 bs3) tgt w o).mpr
          ⟨ts', by rw [← h1']; exact hsl', hv'⟩))
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      exact Or.inl (hstep0 (by rw [hr2] at h; exact h))

/-- **`insert_direct_overlap` grows the source's row only by `(tgt, off)`, with no side condition on
the two states.**  The `src = tgt` case only adds the state `src` itself (which the disjunct covers). -/
theorem insert_direct_overlap_row_back_any (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (v : MTState) (o : Std.I64) (h : Triple r.2 src v o) :
    Triple self src v o ∨ (v = tgt ∧ (o = off ∨ src = tgt)) := by
  by_cases hne : mtStateBEq src tgt = false
  · rcases insert_direct_overlap_row_back self src tgt off r hr hne v o h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, Or.inl h'.2⟩
  · have heq : src = tgt := by
      have ht : mtStateBEq src tgt = true := by
        by_cases h' : mtStateBEq src tgt = false
        · exact absurd h' hne
        · simpa using h'
      exact (mtStateBEq_iff src tgt).mp ht
    subst heq
    rcases insert_direct_overlap_self_back self src off r hr v o h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', Or.inr rfl⟩

/-- **`insert_direct_overlap` grows the target's row only by the source state, with no side condition
on the two states.** -/
theorem insert_direct_overlap_col_back_any (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (w : MTState) (o : Std.I64) (h : Triple r.2 tgt w o) :
    Triple self tgt w o ∨ w = src := by
  by_cases hne : mtStateBEq src tgt = false
  · exact insert_direct_overlap_col_back self src tgt off r hr hne w o h
  · have heq : src = tgt := by
      have ht : mtStateBEq src tgt = true := by
        by_cases h' : mtStateBEq src tgt = false
        · exact absurd h' hne
        · simpa using h'
      exact (mtStateBEq_iff src tgt).mp ht
    subst heq
    exact insert_direct_overlap_self_back self src off r hr w o h

/-- **A row the call works on is `src`'s or `tgt`'s.**  `insert_direct_overlap` writes (`BTreeSet::insert`)
only slots of the two rows it is handed, and every write-back on the way touches one of them; so a
triple of a *third* row is a triple of the input relation.  This is the "and nothing else changes"
half that the element-growth lemmas (`_row_back_any` / `_col_back_any`) lack, and what the loops need
to attribute a new triple to an iteration at all. -/
theorem insert_direct_overlap_untouched (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (w : MTState) (hws : mtStateBEq w src = false) (hwt : mtStateBEq w tgt = false)
    (v : MTState) (o : Std.I64) (h : Triple r.2 w v o) :
    Triple self w v o := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, -, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h
    exact h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    -- back from `tb2 bs3` to `self`: both write-backs are at another state than `w`
    have hstep0 : Triple (tb2 bs3) w v o → Triple self w v o := by
      intro ht
      have hA : Triple (tb1 bs1) w v o :=
        (touchBack_triple_other_state_iff (tb1 bs1) src w off bs2 tb2 h7 bs3 v o hws).mp ht
      have hB : Triple (tb bs) w v o :=
        (touchBack_triple_other_state_iff (tb bs) tgt w i bs1 tb1 h5 bs1 v o hwt).mp hA
      exact (touchBack_triple_idem self src off bs tb h1 w v o).mp hB
    have h10' : (if b1 = true then
        (do
          let (bs4, touch_back3) ← (tb2 bs3).touch tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self5 ← (touch_back3 bs5).validate_mutual_overlaps_for src
          self5.validate_symmetric_overlaps_for src
          Result.ok (true, self5))
        else Result.ok (false, tb2 bs3)) = Result.ok r := h10
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h10'
      obtain ⟨v6, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10'
      obtain ⟨bs4, tb3⟩ := v6
      obtain ⟨v5, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
      obtain ⟨u5, bs5⟩ := v5
      obtain ⟨self5, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
      obtain ⟨u7, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
      have hr2 : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective h18)).symm
      have hsl : Triple self5 w v o := by rw [hr2] at h; exact h
      have hT4 : Triple (tb3 bs5) w v o := validate_triple_back (tb3 bs5) src self5 h15 w v o hsl
      -- the write-back at `tgt` leaves `w`'s slot alone (and the inserted set is another row's)
      have hslw : slot (tb3 bs5) w o = slot (tb2 bs3) w o :=
        touchBack_slot_other_state (tb2 bs3) tgt w i bs4 tb3 h11 bs5 o hwt
      obtain ⟨ts, hsl', hv'⟩ := (triple_slot_iff (tb3 bs5) w v o).mp hT4
      exact hstep0 ((triple_slot_iff (tb2 bs3) w v o).mpr
        ⟨ts, by rw [← hslw]; exact hsl', hv'⟩)
    · rw [if_neg hb1] at h10'
      have hr2 : r.2 = tb2 bs3 := (congrArg Prod.snd (Result.ok_injective h10')).symm
      exact hstep0 (by rw [hr2] at h; exact h)

/-- **`-.` pins the value**: wherever it succeeds, the result's value is the negation.  (The
`Neg<i64>` of the model is opaque, so this has to go through `IScalar.tryMkOpt`.) -/
theorem neg_val {v w : Std.I64} (h : (-. v : Result Std.I64) = Result.ok w) :
    w.val = -v.val := by
  have h2 : Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (-v.val)) Error.integerOverflow
      = Result.ok w := h
  have h3 := IScalar.tryMkOpt_eq IScalarTy.I64 (-v.val)
  cases hk : IScalar.tryMkOpt IScalarTy.I64 (-v.val) with
  | none => rw [hk] at h2; simp [Result.ofOption] at h2
  | some y =>
    rw [hk] at h2
    rw [hk] at h3
    obtain ⟨hyv, -⟩ := h3
    simp only [Result.ofOption, Result.ok.injEq] at h2
    rw [← h2]
    exact hyv

/-- **`insert_direct_overlap` preserves offset-`0` symmetry.**  Every write it makes comes with its
own mirror at the *same* offset when that offset is `0` (`off = 0` for the first sub-write, `-. 0 = 0`
for the second), and the early returns write nothing at all.  This is the invariant the round's
mirror shapes want: at position `0` the insertion phase's pairs are symmetric, so the loop's
`contains` short-circuit can never strand a first-orientation triple without its mirror. -/
theorem insert_direct_overlap_symm0 (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64)
    (u v : MTState) (h : Triple r.2 u v 0#i64) :
    Triple r.2 v u 0#i64 := by
  have hr0 : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r := hr
  have hmono : ∀ (a b : MTState) (o : Std.I64), Triple self a b o → Triple r.2 a b o :=
    fun a b o ht => insert_direct_overlap_triple_preserve self src tgt off r hr0 a b o ht
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨b, hb, hr⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases b with
  | true =>
    simp only [if_true] at hr
    have hr2 : r.2 = self := (congrArg Prod.snd (Result.ok_injective hr)).symm
    rw [hr2] at h ⊢
    exact hinv u v h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨b1, bs3⟩ := v4
    -- the offset the second sub-write uses is `i = -. off`
    have hneg : (-. off : Result Std.I64) = Result.ok i := h3
    -- **row `tgt`**: the only new element is `src`, at offset `i = -. off`
    have hcol : ∀ (w : MTState) (o : Std.I64), Triple r.2 tgt w o →
        Triple self tgt w o ∨ (w = src ∧ (o = i ∨ src = tgt)) :=
      fun w o ht => insert_direct_overlap_col_back_off self src tgt off i hneg r hr0 w o ht
    -- **row `src`**: a new `(src, tgt, off)` comes with the mirror `(tgt, src, i)`
    have hpair : Triple r.2 src tgt off → Triple self src tgt off ∨ Triple r.2 tgt src i :=
      fun ht => insert_direct_overlap_source_pair self src tgt off i hneg r hr0 ht
    by_cases hus : mtStateBEq u src = true
    · -- **`u` is the source row**
      rw [(mtStateBEq_iff u src).mp hus] at h ⊢
      rcases insert_direct_overlap_row_back_any self src tgt off r hr0 v 0#i64 h with
        hA | ⟨hvt, hoff | heq⟩
      · exact hmono _ _ _ (hinv src v hA)
      · rw [hvt] at h ⊢
        have hoff0 : off = 0#i64 := hoff.symm
        have hi0 : i = 0#i64 := by
          apply IScalar.eq_of_val_eq
          rw [neg_val hneg, hoff0]
          simp
        have hE : Triple r.2 src tgt off := by rw [← hoff0] at h; exact h
        rcases hpair hE with hB | hB
        · exact hmono _ _ _ (hinv src tgt (by rw [hoff0] at hB; exact hB))
        · rw [hi0] at hB
          exact hB
      · rw [hvt, heq] at h ⊢
        exact h
    · have hus1 : mtStateBEq u src = false := by
        by_cases h' : mtStateBEq u src = false
        · exact h'
        · exact absurd (by simpa using h') hus
      by_cases hut : mtStateBEq u tgt = true
      · -- **`u` is the target row**
        rw [(mtStateBEq_iff u tgt).mp hut] at h ⊢
        rcases hcol v 0#i64 h with hA | ⟨hvs, hi0 | heq⟩
        · exact hmono _ _ _ (hinv tgt v hA)
        · rw [hvs] at h ⊢
          have hoff0 : off = 0#i64 := by
            have h1' : (-. i : Result Std.I64) = Result.ok off := neg_neg_i64 hneg
            apply IScalar.eq_of_val_eq
            rw [neg_val h1', ← hi0]
            simp
          have hmt : HTME src tgt 0#i64 = Result.ok false := by rw [← hoff0]; exact hb
          have htri := insert_direct_overlap_triple self src tgt 0#i64 hmt r
            (by rw [← hoff0]; exact hr0)
          exact htri
        · rw [hvs, heq] at h ⊢
          exact h
      · have hut1 : mtStateBEq u tgt = false := by
          by_cases h' : mtStateBEq u tgt = false
          · exact h'
          · exact absurd (by simpa using h') hut
        -- neither row: the call did not touch `u` at all
        exact hmono _ _ _ (hinv u v
          (insert_direct_overlap_untouched self src tgt off r hr0 u hus1 hut1 v 0#i64 h))

/-! ## §2 The inner (state) loop inserts its mirror triples

The loop body inserts `(src, z, sso)` and then `(z, src, -off)` for the state `z` it visits — but it
`continue`s when `(src, z, sso)` is already in the relation, and the first insert itself does nothing
in that case either.  So the conclusion is a disjunction: either the mirror triple is there, or the
first-orientation triple came from the caller's base relation `R0` (which a `¬ StateMem`-shaped
hypothesis excludes).  The hypothesis `hz` is what carries that through the loop's iterations.

The two side conditions the previous version of this lemma carried for *every* state of the snapshot
now hang off the conclusion instead, so the caller only owes them for the state it wants:

* `hneW : mtStateBEq ⟨i, scs⟩ w = false` — no visited state may *be* the source state (otherwise the
  body would add entries to the source's own row and `hz` could not be maintained);
* `hmirW : HTME w ⟨i, scs⟩ i1 = ok false` — the mirror insert's own guard for `w`.

Only the *goal* state needs them: what the body adds to the source's row is at most the head `x`, and
the facts about `x` are re-derived from `w`'s in the branch where `w` *is* `x`. -/

/-- **The inner loop inserts its mirror triples.** -/
theorem insertOverlapsForLoop3_ins_mirror (i : Std.U16) (scs : Std.U32) (off sso : Std.I64)
    (scs1 : Std.U32) (hcs : scs1 = scs) (i1 : Std.I64)
    (hneg : (-. off : Result Std.I64) = Result.ok i1) (R0 : TO) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
            scs1 oi sso = Result.ok r →
      (∀ (v : MTState) (o : Std.I64),
          Triple r.1 ⟨i, scs⟩ v o → Triple self ⟨i, scs⟩ v o ∨ v ∈ l) ∧
      (∀ (v : MTState), Triple r.1 ⟨i, scs⟩ v off →
          Triple self ⟨i, scs⟩ v off ∨ Triple r.1 v ⟨i, scs⟩ i1 ∨ v = ⟨i, scs⟩) ∧
      (∀ (v : MTState) (o : Std.I64), Triple r.1 ⟨i, scs⟩ v o →
          Triple self ⟨i, scs⟩ v o ∨ v = ⟨i, scs⟩ ∨ o = sso ∨ o = off) ∧
      ∀ (w : MTState), w ∈ l → MutexL i scs1 sso w = false →
        (Triple self ⟨i, scs⟩ w sso → Triple self w ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ w sso) →
        mtStateBEq ⟨i, scs⟩ w = false →
        HTME w ⟨i, scs⟩ i1 = Result.ok false →
        Triple r.1 w ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ w sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = (self, oi) := (Result.ok_injective h).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v o hv
      exact Or.inl (by rw [hr] at hv; exact hv)
    · intro v hv
      exact Or.inl (by rw [hr] at hv; exact hv)
    · intro v o hv
      exact Or.inl (by rw [hr] at hv; exact hv)
    · intro w hw
      exact absurd hw (by simp)
  | cons x tl ih =>
    intro iter hiter oi self r h
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    -- the growth conjunct of the induction hypothesis, read through the identity write-back the body
    -- starts with (nothing is written before the `contains` test)
    have hgr_touch : ∀ (r' : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 (tb bs) i scs off
          scs1 oi sso = Result.ok r' →
        ∀ (v : MTState) (o : Std.I64), Triple r'.1 ⟨i, scs⟩ v o →
          Triple self ⟨i, scs⟩ v o ∨ v ∈ x :: tl := by
      intro r' h' v o hv
      rcases (ih it1 hval oi (tb bs) r' h').1 v o hv with hc | hc
      · exact Or.inl ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v o).mp hc)
      · exact Or.inr (List.mem_cons_of_mem _ hc)
    -- the pairing conjunct of the induction hypothesis, likewise through the identity write-back
    have hpair_touch : ∀ (r' : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 (tb bs) i scs off
          scs1 oi sso = Result.ok r' →
        ∀ (v : MTState), Triple r'.1 ⟨i, scs⟩ v off →
          Triple self ⟨i, scs⟩ v off ∨ Triple r'.1 v ⟨i, scs⟩ i1 ∨ v = ⟨i, scs⟩ := by
      intro r' h' v hv
      obtain ⟨-, hpih, -⟩ := ih it1 hval oi (tb bs) r' h'
      rcases hpih v hv with hc | hc | hc
      · exact Or.inl ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v off).mp hc)
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    -- the *offset* conjunct of the induction hypothesis: only the two offsets the body writes at
    have hgr_off_touch : ∀ (r' : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 (tb bs) i scs off
          scs1 oi sso = Result.ok r' →
        ∀ (v : MTState) (o : Std.I64), Triple r'.1 ⟨i, scs⟩ v o →
          Triple self ⟨i, scs⟩ v o ∨ v = ⟨i, scs⟩ ∨ o = sso ∨ o = off := by
      intro r' h' v o hv
      obtain ⟨-, -, hoffih, -⟩ := ih it1 hval oi (tb bs) r' h'
      rcases hoffih v o hv with hc | hc | hc | hc
      · exact Or.inl ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v o).mp hc)
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr hc))
    -- `hz`, transported through the identity write-back the body starts with
    have hz_of : ∀ (w : MTState),
        (Triple self ⟨i, scs⟩ w sso → Triple self w ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ w sso) →
        Triple (tb bs) ⟨i, scs⟩ w sso →
          Triple (tb bs) w ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ w sso := by
      intro w hz hs
      rcases hz ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ w sso).mp hs)
        with hA | hB
      · exact Or.inl ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 w ⟨i, scs⟩ i1).mpr hA)
      · exact Or.inr hB
    cases b with
    | true =>
      rw [if_pos rfl] at h3
      have hxin : x ∈ bs.elems :=
        ((AutomataBuilder.BuildRemapStatePathsSpecs.btreeSet_contains_mtState bs x true).mp
          hb).mp rfl
      have hcontT : Triple self ⟨i, scs⟩ x sso :=
        (touch_triple_slot_iff self ⟨i, scs⟩ sso bs tb h1 x).mpr hxin
      refine ⟨hgr_touch r h3, hpair_touch r h3, hgr_off_touch r h3, ?_⟩
      intro w hw hmx hz hneW hmirW
      rcases List.mem_cons.mp hw with heq2 | hw'
      · have hcontT' : Triple self ⟨i, scs⟩ w sso := heq2.symm ▸ hcontT
        rcases hz hcontT' with hA | hB
        · exact Or.inl (insertOverlapsForLoop3_triple i scs off scs1 sso tl it1 hval oi (tb bs) r
            h3 w ⟨i, scs⟩ i1
            ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 w ⟨i, scs⟩ i1).mpr hA))
        · exact Or.inr hB
      · exact (ih it1 hval oi (tb bs) r h3).2.2.2 w hw' hmx (hz_of w hz) hneW hmirW
    | false =>
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then
          (do
            let (v, b1) ← (if x.tape_cell_state != scs1 then
                (let self2 := tb bs
                 Result.ok (self2, (x.tape_no = i : Bool)))
              else (let self2 := tb bs
                    Result.ok (self2, false)))
            Result.ok (v, it1, x, b1))
        else
          (let self2 := tb bs
           Result.ok (self2, it1, x, false))) = Result.ok (self1, iter2, tgt1, hme) := h4
      have hcomp : self1 = tb bs ∧ tgt1 = x ∧ iter2 = it1 ∧ hme = MutexL i scs1 sso x := by
        have hM : MutexL i scs1 sso x =
            (if sso = 0#i64 then
              (if x.tape_cell_state != scs1 then (x.tape_no = i : Bool) else false) else false) := rfl
        split at h4'
        · next h0 =>
          obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7' := Result.ok_injective h7
          refine ⟨?_, congrArg (fun p => p.2.2.1) h7'.symm,
            congrArg (fun p => p.2.1) h7'.symm, ?_⟩
          · have htto : tto = tb bs := by
              have h6' := h6
              split at h6'
              · exact (congrArg Prod.fst (Result.ok_injective h6')).symm
              · exact (congrArg Prod.fst (Result.ok_injective h6')).symm
            exact ((congrArg (fun p => p.1) h7').symm).trans htto
          have hbb : hme = bb1 := congrArg (fun p => p.2.2.2) h7'.symm
          rw [hM, hbb]
          simp only [h0, if_true]
          split at h6
          · next hne2 =>
            have hb1 : bb1 = (x.tape_no = i : Bool) :=
              (congrArg Prod.snd (Result.ok_injective h6)).symm
            rw [hb1]
            simp [hne2]
          · next hne2 =>
            have hb1 : bb1 = false :=
              (congrArg Prod.snd (Result.ok_injective h6)).symm
            rw [hb1]
            simp [hne2]
        · next h0 =>
          have h4'' := Result.ok_injective h4'
          refine ⟨?_, congrArg (fun p => p.2.2.1) h4''.symm,
            congrArg (fun p => p.2.1) h4''.symm, ?_⟩
          · exact (congrArg (fun p => p.1) h4'').symm
          have hf : hme = false := (congrArg (fun p => p.2.2.2) h4'').symm
          rw [hM, hf]
          simp [h0]
      obtain ⟨hself1, htgt1, hiter2, hmeEq⟩ := hcomp
      have h5' : (if hme = true then
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs
              off scs1 oi sso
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
            let i1' ← -. off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1'
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      rw [hself1, htgt1, hiter2] at h5'
      by_cases hmeT : hme = true
      · -- the mutex test fired: nothing is inserted, so `w = x` is excluded by `hmx`
        have h5r : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 (tb bs)
            i scs off scs1 oi sso = Result.ok r := by
          rw [hmeT] at h5'
          simp only [eq_self_iff_true, if_true] at h5'
          exact h5'
        refine ⟨hgr_touch r h5r, hpair_touch r h5r, hgr_off_touch r h5r, ?_⟩
        intro w hw hmx hz hneW hmirW
        rcases List.mem_cons.mp hw with heq2 | hw'
        · have hT0 : MutexL i scs1 sso x = true := by rw [← hmeEq]; exact hmeT
          have hT : MutexL i scs1 sso w = true := heq2.symm ▸ hT0
          rw [hmx] at hT
          exact absurd hT (by simp)
        · exact (ih it1 hval oi (tb bs) r h5r).2.2.2 w hw' hmx (hz_of w hz) hneW hmirW
      · -- the insert path
        have hmeF : hme = false := by cases hv : hme <;> simp_all
        rw [hmeF] at h5'
        obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1', h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        obtain ⟨u', hvs, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        have hi1 : i1' = i1 := Result.ok_injective (h14.symm.trans hneg)
        -- the mirror triple the second insert establishes, and it survives the validates; it turns
        -- on the mirror insert's own guard for the head `x`, which the caller only owes for `w`
        have hmirt5 : HTME x ⟨i, scs⟩ i1 = Result.ok false → Triple self5 x ⟨i, scs⟩ i1 := by
          intro hH
          have hmt : HTME x ⟨i, scs⟩ i1' = Result.ok false := by
            rw [hi1]; exact hH
          have hT4 : Triple self4 x ⟨i, scs⟩ i1' :=
            insert_direct_overlap_triple (tb1 bs1) x ⟨i, scs⟩ i1' hmt (b3, self4) h16
          rw [hi1] at hT4
          exact validate_triple self4 ⟨i, scs⟩ self5 h18 x ⟨i, scs⟩ i1 hT4
        -- everything the body had survives it (forward monotonicity)
        have hmono5 : ∀ (s v : MTState) (o : Std.I64), Triple self s v o → Triple self5 s v o := by
          intro s v o hs
          have hs1 : Triple (tb bs) s v o :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 s v o).mpr hs
          have hs2 : Triple self2 s v o :=
            insert_direct_overlap_triple_preserve (tb bs) ⟨i, scs⟩ x sso (b1, self2) h6 s v o hs1
          have hs3 : Triple (tb1 bs1) s v o :=
            (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 s v o).mpr hs2
          have hs4 : Triple self4 s v o :=
            insert_direct_overlap_triple_preserve (tb1 bs1) x ⟨i, scs⟩ i1' (b3, self4) h16
              s v o hs3
          exact validate_triple self4 ⟨i, scs⟩ self5 h18 s v o hs4
        -- what the body adds to the *source's* row: only the visited state `x`
        have hnew : ∀ (v : MTState) (o : Std.I64),
            Triple self5 ⟨i, scs⟩ v o → Triple self ⟨i, scs⟩ v o ∨ v = x := by
          intro v o hs
          have hs4 : Triple self4 ⟨i, scs⟩ v o :=
            validate_triple_back self4 ⟨i, scs⟩ self5 h18 ⟨i, scs⟩ v o hs
          rcases insert_direct_overlap_col_back_any (tb1 bs1) x ⟨i, scs⟩ i1' (b3, self4) h16
            v o hs4 with hc | hc
          · have hc2 : Triple self2 ⟨i, scs⟩ v o :=
              (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 ⟨i, scs⟩ v o).mp hc
            rcases insert_direct_overlap_row_back_any (tb bs) ⟨i, scs⟩ x sso (b1, self2) h6
              v o hc2 with hb | ⟨heq, -⟩
            · exact Or.inl
                ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v o).mp hb)
            · exact Or.inr heq
          · exact Or.inr hc
        -- the offset conjunct: which offsets the body can write at all
        have hnew_off : ∀ (v : MTState) (o : Std.I64), Triple self5 ⟨i, scs⟩ v o →
            Triple self ⟨i, scs⟩ v o ∨ v = ⟨i, scs⟩ ∨ o = sso ∨ o = off := by
          intro v o hs
          have hs4 : Triple self4 ⟨i, scs⟩ v o :=
            validate_triple_back self4 ⟨i, scs⟩ self5 h18 ⟨i, scs⟩ v o hs
          rcases insert_direct_overlap_col_back_off (tb1 bs1) x ⟨i, scs⟩ i1' off
            (neg_neg_i64 h14) (b3, self4) h16 v o hs4 with hc | ⟨hvx, hoff | hxs⟩
          · have hc2 : Triple self2 ⟨i, scs⟩ v o :=
              (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 ⟨i, scs⟩ v o).mp hc
            rcases insert_direct_overlap_row_back_any (tb bs) ⟨i, scs⟩ x sso (b1, self2) h6
              v o hc2 with hb | ⟨hveq, hsso | hsrc⟩
            · exact Or.inl
                ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v o).mp hb)
            · exact Or.inr (Or.inr (Or.inl hsso))
            · exact Or.inr (Or.inl (hveq.trans hsrc.symm))
          · exact Or.inr (Or.inr (Or.inr hoff))
          · exact Or.inr (Or.inl (hvx.trans hxs))
        -- the pairing conjunct: a *new* offset-`off` triple in the source's row can only be the
        -- mirror insert's own second sub-write, whose first sub-write put the mirror in `x`'s row
        have hpair5 : ∀ (v : MTState), Triple self5 ⟨i, scs⟩ v off →
            Triple self ⟨i, scs⟩ v off ∨ Triple self5 v ⟨i, scs⟩ i1 ∨ v = ⟨i, scs⟩ := by
          intro v hv
          have hs4 : Triple self4 ⟨i, scs⟩ v off :=
            validate_triple_back self4 ⟨i, scs⟩ self5 h18 ⟨i, scs⟩ v off hv
          by_cases hbefore : Triple (tb1 bs1) ⟨i, scs⟩ v off
          · -- it predates the mirror insert: the first insert's own two writes, or earlier
            have hc2 : Triple self2 ⟨i, scs⟩ v off :=
              (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 ⟨i, scs⟩ v off).mp hbefore
            rcases insert_direct_overlap_row_back_any (tb bs) ⟨i, scs⟩ x sso (b1, self2) h6
              v off hc2 with hb | ⟨hveq, hoff | hxs⟩
            · exact Or.inl
                ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ v off).mp hb)
            · -- `off = sso`: the first insert's two writes are at `sso` and `-sso = i1`
              have hs1 : Triple self2 ⟨i, scs⟩ x sso := by rw [← hveq, ← hoff]; exact hc2
              rcases insert_direct_overlap_source_pair (tb bs) ⟨i, scs⟩ x sso i1
                (by rw [← hoff]; exact hneg) (b1, self2) h6 hs1 with hp | hp
              · exact Or.inl (by
                  rw [hveq, hoff]
                  exact (touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 ⟨i, scs⟩ x sso).mp hp)
              · refine Or.inr (Or.inl (by
                  rw [hveq]
                  have hp2 : Triple (tb1 bs1) x ⟨i, scs⟩ i1 :=
                    (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 x ⟨i, scs⟩ i1).mpr hp
                  exact validate_triple self4 ⟨i, scs⟩ self5 h18 x ⟨i, scs⟩ i1
                    (insert_direct_overlap_triple_preserve (tb1 bs1) x ⟨i, scs⟩ i1'
                      (b3, self4) h16 x ⟨i, scs⟩ i1 hp2)))
            · -- the degenerate `src = tgt` insert: the element is the source state itself
              exact Or.inr (Or.inr (by rw [hveq, ← hxs]))
          · -- new: only the mirror insert can do that, and its two writes are paired
            rcases insert_direct_overlap_col_back_any (tb1 bs1) x ⟨i, scs⟩ i1' (b3, self4) h16
              v off hs4 with hb | hb
            · exact absurd hb hbefore
            · have hs4' : Triple self4 ⟨i, scs⟩ x off := by rw [← hb]; exact hs4
              have hbw : ¬ Triple (tb1 bs1) ⟨i, scs⟩ x off := by rw [← hb]; exact hbefore
              rcases insert_direct_overlap_pair (tb1 bs1) x ⟨i, scs⟩ i1' off
                (neg_neg_i64 h14) (b3, self4) h16 hs4' with hp | hp
              · exact absurd hp hbw
              · exact Or.inr (Or.inl (by
                  rw [hb]
                  exact validate_triple self4 ⟨i, scs⟩ self5 h18 x ⟨i, scs⟩ i1
                    (by rw [← hi1]; exact hp)))
        have hpair_r : ∀ (v : MTState), Triple r.1 ⟨i, scs⟩ v off →
            Triple self ⟨i, scs⟩ v off ∨ Triple r.1 v ⟨i, scs⟩ i1 ∨ v = ⟨i, scs⟩ := by
          intro v hv
          obtain ⟨-, hpih, -⟩ := ih it1 hval ((oi || b1) || b3) self5 r h20
          rcases hpih v hv with hc | hc | hc
          · rcases hpair5 v hc with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl (insertOverlapsForLoop3_triple i scs off scs1 sso tl it1 hval
                ((oi || b1) || b3) self5 r h20 v ⟨i, scs⟩ i1 h'))
            · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr hc)
        -- the growth conjunct in this branch: the body added at most `x` to the source's row
        refine ⟨?_, hpair_r, ?_, ?_⟩
        · intro v o hv
          rcases (ih it1 hval ((oi || b1) || b3) self5 r h20).1 v o hv with hc | hc
          · rcases hnew v o hc with hd | hd
            · exact Or.inl hd
            · exact Or.inr (hd ▸ List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem _ hc)
        · intro v o hv
          obtain ⟨-, -, hoffih, -⟩ := ih it1 hval ((oi || b1) || b3) self5 r h20
          rcases hoffih v o hv with hc | hc | hc | hc
          · rcases hnew_off v o hc with hd | hd | hd | hd
            · exact Or.inl hd
            · exact Or.inr (Or.inl hd)
            · exact Or.inr (Or.inr (Or.inl hd))
            · exact Or.inr (Or.inr (Or.inr hd))
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr (Or.inl hc))
          · exact Or.inr (Or.inr (Or.inr hc))
        · intro w hw hmx hz hneW hmirW
          have hz5 : Triple self5 ⟨i, scs⟩ w sso →
              Triple self5 w ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ w sso := by
            intro hs
            rcases hnew w sso hs with hback | hwx
            · rcases hz hback with hA | hB
              · exact Or.inl (hmono5 w ⟨i, scs⟩ i1 hA)
              · exact Or.inr hB
            · -- `w` *is* the head: the mirror is the one the body just inserted
              exact Or.inl (hwx ▸ hmirt5 (hwx ▸ hmirW))
          rcases List.mem_cons.mp hw with heq2 | hw'
          · have hmirt : Triple self5 w ⟨i, scs⟩ i1 := heq2 ▸ hmirt5 (heq2 ▸ hmirW)
            exact Or.inl (insertOverlapsForLoop3_triple i scs off scs1 sso tl it1 hval
              ((oi || b1) || b3) self5 r h20 w ⟨i, scs⟩ i1 hmirt)
          · exact (ih it1 hval ((oi || b1) || b3) self5 r h20).2.2.2 w hw' hmx hz5 hneW hmirW

/-! ## §2b The offset-`0` symmetry invariant

Nothing in the mirror ladder above needs `off = 0`, which is what makes it uniform in the call's
offset — but it also pays for that with the coupling hypothesis (`hz` in §2/§3/§4): the loop's
`contains` short-circuit skips the mirror insert whenever the first-orientation pair is already there,
so "the mirror exists" is only derivable for pairs that predate the call.

At the offsets the round actually uses everything is `0`, and there a much stronger statement is an
*invariant* of the insertion code rather than a hypothesis:

    INV₀ R  :  ∀ u v, Triple R u v 0 → Triple R v u 0

Every `insert_direct_overlap` call makes its two writes at `off` and `-. off`, so at `off = 0` they
land at the *same* offset (`insert_direct_overlap_symm0`); the loops only chain that
(`insertOverlapsForLoop3_symm0`, `insertOverlapsForLoop0_symm0`), and so do the two functions
(`insert_overlaps_for_symm0`, `propagate_overlap_symm0`; `validate_symm0` for the validates).  With
`INV₀` the short-circuit can never strand a pair — the pair is already symmetric — which is what
`propagate_overlap_ins_mirror_pos0` (§5) uses to discharge the coupling for shape B. -/

/-- **The inner loop preserves offset-`0` symmetry.**  Every iteration writes nothing at all (the
`contains` short-circuit, and the mutex branch) or writes its two triples as a pair at the *same*
offset when that offset is `0` — `insert_direct_overlap_symm0` — so offset-`0` symmetry is an
invariant of the loop.  This is the property the round's mirror shapes need for the loop's
`contains` short-circuit: an offset-`0` pair that is already there never strands its mirror. -/
theorem insertOverlapsForLoop3_symm0 (i : Std.U16) (scs : Std.U32) (off sso : Std.I64)
    (scs1 : Std.U32) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
            scs1 oi sso = Result.ok r →
      (∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64) →
      ∀ (u v : MTState), Triple r.1 u v 0#i64 → Triple r.1 v u 0#i64 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hinv u v hv
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = (self, oi) := (Result.ok_injective h).symm
    rw [hr] at hv ⊢
    exact hinv u v hv
  | cons x tl ih =>
    intro iter hiter oi self r h hinv u v hv
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    -- the invariant, read through the identity write-back the body starts with
    have hinv_touch : ∀ (a c : MTState), Triple (tb bs) a c 0#i64 → Triple (tb bs) c a 0#i64 := by
      intro a c ht
      exact (touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 c a 0#i64).mpr
        (hinv a c ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 a c 0#i64).mp ht))
    cases b with
    | true => exact ih it1 hval oi (tb bs) r h3 hinv_touch u v hv
    | false =>
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then
          (do
            let (v, b1) ← (if x.tape_cell_state != scs1 then
                (let self2 := tb bs
                 Result.ok (self2, (x.tape_no = i : Bool)))
              else (let self2 := tb bs
                    Result.ok (self2, false)))
            Result.ok (v, it1, x, b1))
        else
          (let self2 := tb bs
           Result.ok (self2, it1, x, false))) = Result.ok (self1, iter2, tgt1, hme) := h4
      have hcomp : self1 = tb bs ∧ tgt1 = x ∧ iter2 = it1 ∧ hme = MutexL i scs1 sso x := by
        have hM : MutexL i scs1 sso x =
            (if sso = 0#i64 then
              (if x.tape_cell_state != scs1 then (x.tape_no = i : Bool) else false) else false) := rfl
        split at h4'
        · next h0 =>
          obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7' := Result.ok_injective h7
          refine ⟨?_, congrArg (fun p => p.2.2.1) h7'.symm,
            congrArg (fun p => p.2.1) h7'.symm, ?_⟩
          · have htto : tto = tb bs := by
              have h6' := h6
              split at h6'
              · exact (congrArg Prod.fst (Result.ok_injective h6')).symm
              · exact (congrArg Prod.fst (Result.ok_injective h6')).symm
            exact ((congrArg (fun p => p.1) h7').symm).trans htto
          have hbb : hme = bb1 := congrArg (fun p => p.2.2.2) h7'.symm
          rw [hM, hbb]
          simp only [h0, if_true]
          split at h6
          · next hne2 =>
            have hb1 : bb1 = (x.tape_no = i : Bool) :=
              (congrArg Prod.snd (Result.ok_injective h6)).symm
            rw [hb1]
            simp [hne2]
          · next hne2 =>
            have hb1 : bb1 = false :=
              (congrArg Prod.snd (Result.ok_injective h6)).symm
            rw [hb1]
            simp [hne2]
        · next h0 =>
          have h4'' := Result.ok_injective h4'
          refine ⟨?_, congrArg (fun p => p.2.2.1) h4''.symm,
            congrArg (fun p => p.2.1) h4''.symm, ?_⟩
          · exact (congrArg (fun p => p.1) h4'').symm
          have hf : hme = false := (congrArg (fun p => p.2.2.2) h4'').symm
          rw [hM, hf]
          simp [h0]
      obtain ⟨hself1, htgt1, hiter2, hmeEq⟩ := hcomp
      have h5' : (if hme = true then
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs
              off scs1 oi sso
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
            let i1' ← -. off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1'
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      rw [hself1, htgt1, hiter2] at h5'
      by_cases hmeT : hme = true
      · -- the mutex test fired: nothing is written
        have h5r : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 (tb bs)
            i scs off scs1 oi sso = Result.ok r := by
          rw [hmeT] at h5'
          simp only [eq_self_iff_true, if_true] at h5'
          exact h5'
        exact ih it1 hval oi (tb bs) r h5r hinv_touch u v hv
      · -- the insert path: the two writes come as a pair
        have hmeF : hme = false := by cases hv' : hme <;> simp_all
        rw [hmeF] at h5'
        obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u0, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1', h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        obtain ⟨u1, hvs, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        -- the invariant through the body's two inserts and the write-back between them
        have hinv2 : ∀ (a c : MTState),
            Triple self2 a c 0#i64 → Triple self2 c a 0#i64 :=
          fun a c ht => insert_direct_overlap_symm0 (tb bs) ⟨i, scs⟩ x sso (b1, self2) h6
            hinv_touch a c ht
        have hinv3 : ∀ (a c : MTState),
            Triple (tb1 bs1) a c 0#i64 → Triple (tb1 bs1) c a 0#i64 := by
          intro a c ht
          exact (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 c a 0#i64).mpr
            (hinv2 a c ((touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 a c 0#i64).mp ht))
        have hinv4 : ∀ (a c : MTState),
            Triple self4 a c 0#i64 → Triple self4 c a 0#i64 :=
          fun a c ht => insert_direct_overlap_symm0 (tb1 bs1) x ⟨i, scs⟩ i1' (b3, self4) h16
            hinv3 a c ht
        have hinv5 : ∀ (a c : MTState),
            Triple self5 a c 0#i64 → Triple self5 c a 0#i64 := by
          intro a c ht
          exact validate_triple self4 ⟨i, scs⟩ self5 h18 c a 0#i64
            (hinv4 a c (validate_triple_back self4 ⟨i, scs⟩ self5 h18 a c 0#i64 ht))
        exact ih it1 hval _ self5 r h20 hinv5 u v hv


/-- **The offsets loop preserves offset-`0` symmetry.**  The window's two comparisons only *skip*
iterations, and a run iteration hands its relation to the inner loop (whose own invariant is
`insertOverlapsForLoop3_symm0`) after two identity write-backs. -/
theorem insertOverlapsForLoop0_symm0 (i : Std.U16) (scs scs1 : Std.U32)
    (off mn mx : Std.I64) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (tgt : MTState) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
            (some mn) (some mx) scs1 oi = Result.ok r →
      (∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64) →
      ∀ (u v : MTState), Triple r.1 u v 0#i64 → Triple r.1 v u 0#i64 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self tgt r h hinv u v hv
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = (self, oi) := (Result.ok_injective h).symm
    rw [hr] at hv ⊢
    exact hinv u v hv
  | cons x tl ih =>
    intro iter hiter oi self tgt r h hinv u v hv
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso', hss', hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt =>
      exact ih it1 hval oi self tgt r hr1 hinv u v hv
    · next hlt =>
      split at hr1
      · next hgt =>
        exact ih it1 hval oi self tgt r hr1 hinv u v hv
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
        -- the invariant through the two identity write-backs the run iteration starts with
        have hinv1 : ∀ (a c : MTState), Triple (tb bs) a c 0#i64 → Triple (tb bs) c a 0#i64 := by
          intro a c ht
          exact (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 c a 0#i64).mpr
            (hinv a c ((touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 a c 0#i64).mp ht))
        have hinv2 : ∀ (a c : MTState),
            Triple (tb1 bs1) a c 0#i64 → Triple (tb1 bs1) c a 0#i64 := by
          intro a c ht
          exact (touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 c a 0#i64).mpr
            (hinv1 a c ((touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 a c 0#i64).mp ht))
        have hinv3 : ∀ (a c : MTState),
            Triple self2 a c 0#i64 → Triple self2 c a 0#i64 :=
          insertOverlapsForLoop3_symm0 i scs off sso' scs1 iter2.val iter2 rfl oi (tb1 bs1)
            (self2, oi1) h13 hinv2
        exact ih it1 hval oi1 self2 tgt r h14 hinv3 u v hv


/-- **`insert_overlaps_for` preserves offset-`0` symmetry.**  The two `touch_state`s and the offsets
snapshot pass the invariant through unchanged (they only write slots back), the offsets loop is
`insertOverlapsForLoop0_symm0`, and the tail is at most one `insert_direct_overlap` plus the two
validates. -/
theorem insert_overlaps_for_symm0 (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64)
    (u v : MTState) (hv : Triple r.2 u v 0#i64) :
    Triple r.2 v u 0#i64 := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨kvec, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨toset, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨itr, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨self2, oi⟩ := v3
  obtain ⟨b, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
  obtain ⟨v4, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
  obtain ⟨self3, oi1⟩ := v4
  obtain ⟨self4, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
  have hitr : itr.val = toset.val := by
    have := h11
    rw [show (alloc.vec.IntoIteratorVec.into_iter toset) = Result.ok toset from rfl] at this
    exact congrArg (fun v => v.val) (Result.ok_injective this).symm
  -- the invariant through the two `touch_state`s
  have hinv_bm : ∀ (a c : MTState), Triple (tsb bm) a c 0#i64 → Triple (tsb bm) c a 0#i64 := by
    intro a c ht
    exact (touchState_triple_idem self src bm tsb h1 c a 0#i64).mpr
      (hinv a c ((touchState_triple_idem self src bm tsb h1 a c 0#i64).mp ht))
  have hinv_bm1 : ∀ (a c : MTState),
      Triple (tsb1 bm1) a c 0#i64 → Triple (tsb1 bm1) c a 0#i64 := by
    intro a c ht
    exact (touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 c a 0#i64).mpr
      (hinv_bm a c ((touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 a c 0#i64).mp ht))
  -- the invariant through the offsets loop
  have hinv2 : ∀ (a c : MTState), Triple self2 a c 0#i64 → Triple self2 c a 0#i64 :=
    insertOverlapsForLoop0_symm0 src.tape_no src.tape_cell_state src.tape_cell_state off mn mx
      toset.val itr hitr false (tsb1 bm1) tgt (self2, oi) h13 hinv_bm1
  -- and through the tail: the tail's `insert_direct_overlap` (when the mutex test is `false`)
  have hinv3 : ∀ (a c : MTState), Triple self3 a c 0#i64 → Triple self3 c a 0#i64 := by
    intro a c ht
    have h17' : (if b = true then Result.ok (self2, oi)
        else
          (do
            let (b1, self4) ← automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self2
              src tgt off
            let self5 ← self4.validate_mutual_overlaps_for src
            Result.ok (self5, oi || b1))) = Result.ok (self3, oi1) := h17
    split at h17'
    · next hb =>
      have h3' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17')
      rw [← h3'] at ht ⊢
      exact hinv2 a c ht
    · next hb =>
      obtain ⟨v5, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17'
      obtain ⟨b1, self4'⟩ := v5
      obtain ⟨self5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h22
      have h3' : self5 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h24)
      rw [← h3'] at ht ⊢
      exact validate_triple self4' src self5 h23 c a 0#i64
        ((insert_direct_overlap_symm0 self2 src tgt off (b1, self4') h21 hinv2 a c
          (validate_triple_back self4' src self5 h23 a c 0#i64 ht)))
  -- and through the last two validates
  have hinv4 : ∀ (a c : MTState), Triple self4 a c 0#i64 → Triple self4 c a 0#i64 := by
    intro a c ht
    exact validate_triple self3 src self4 h19 c a 0#i64
      (hinv3 a c (validate_triple_back self3 src self4 h19 a c 0#i64 ht))
  have hr : r.2 = self4 := by
    obtain ⟨u5, -, h20'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    simpa using (congrArg Prod.snd (Result.ok_injective h20')).symm
  rw [hr] at hv ⊢
  exact hinv4 u v hv


/-- **`validate_mutual_overlaps_for` preserves offset-`0` symmetry** (it removes no triple, in either
direction). -/
theorem validate_symm0 (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64) :
    ∀ (u v : MTState), Triple self' u v 0#i64 → Triple self' v u 0#i64 := by
  intro u v hv
  exact validate_triple self st self' h v u 0#i64
    (hinv u v (validate_triple_back self st self' h u v 0#i64 hv))

/-- **`propagate_overlap` preserves offset-`0` symmetry.**  Two `insert_overlaps_for` calls and four
validates. -/
theorem propagate_overlap_symm0 (self : TO) (S T : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self S T off lo hi = Result.ok r)
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64) :
    ∀ (u v : MTState), Triple r.2 u v 0#i64 → Triple r.2 v u 0#i64 := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := v1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := v3
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  intro u v hv
  have hr : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14'
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
  rw [hr] at hv ⊢
  have hinv1 : ∀ (a c : MTState), Triple self1 a c 0#i64 → Triple self1 c a 0#i64 :=
    insert_overlaps_for_symm0 self S T off lo hi (su, self1) h1 hinv
  have hinv2 : ∀ (a c : MTState), Triple self2 a c 0#i64 → Triple self2 c a 0#i64 :=
    validate_symm0 self1 S self2 h3 hinv1
  have hinv3 : ∀ (a c : MTState), Triple self3 a c 0#i64 → Triple self3 c a 0#i64 :=
    insert_overlaps_for_symm0 self2 T S i lo hi (tu, self3) h9 hinv2
  exact validate_symm0 self3 S self4 h11 hinv3 u v hv


/-! ## §3 prep The offset arithmetic the offset loop needs

The offset loop (`insertOverlapsForLoop0`) walks the *target's* row offsets, and each iteration
writes its first-orientation triples at the shifted offset `off + x` — so "which iteration could have
created `(src, z, sso)`?" needs `off + ·` to be injective on successful additions. -/

/-- **`off + ·` is injective on successful additions.** -/
theorem add_right_cancel {o k k' r r' : Std.I64}
    (h : (o + k : Result Std.I64) = Result.ok r)
    (h' : (o + k' : Result Std.I64) = Result.ok r') (hr : r = r') : k = k' := by
  have h1 := add_ok_val h
  have h2 := add_ok_val h'
  rw [← hr] at h2
  exact Aeneas.Std.IScalar.eq_of_val_eq (by omega)

/-- **The offset loop inserts the mirror triples.**  The mirror of `insertOverlapsForLoop0_ins`: at an
offset `k` the loop walks (with `off + k = sso` inside the window and mutex-free), a triple
`(tgt, z, k)` of the relation yields the mirror `(z, src, i1)` — unless the first-orientation triple
came from the caller's base relation `R0`.

The coupling hypothesis is what the loop cannot establish by itself: the mirror insert is *skipped*
when `(src, z, sso)` is already there, so "the mirror exists" only follows for a `(src, z, sso)` that
predates the loop.  Carrying that from one iteration to the next is the substance of the proof, and it
turns on what one iteration can add to the source's row:

    (src, x, off + x)     write 1, at the shifted offset of its own row offset `x`
    (src, x, off)         write 2 (the mirror insert's symmetric half), paired with `(x, src, i1)`

— exactly `insertOverlapsForLoop3_ins_mirror`'s offset conjunct (`o = sso ∨ o = off`) and pairing
conjunct.  So a *new* `(src, z, sso)` at the iteration working on `x` needs `sso = off + x`, where the
inner loop's own conclusion at `z` applies (this is where `add_right_cancel` would say `x = k`), or
`sso = off`, where the pairing conjunct gives the mirror directly (its `v = src` disjunct being
excluded by `hneZ`). -/
theorem insertOverlapsForLoop0_ins_mirror (i : Std.U16) (scs scs1 : Std.U32)
    (off mn mx sso : Std.I64) (hcs : scs1 = scs) (i1 : Std.I64)
    (hneg : (-. off : Result Std.I64) = Result.ok i1) (R0 : TO) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (tgt : MTState) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
            (some mn) (some mx) scs1 oi = Result.ok r →
      ∀ (z : MTState) (k : Std.I64), k ∈ l → Triple self tgt z k →
        ((off + k : Result Std.I64) = Result.ok sso) →
        mn.val ≤ sso.val → sso.val ≤ mx.val →
        MutexL i scs1 sso z = false →
        mtStateBEq ⟨i, scs⟩ z = false →
        HTME z ⟨i, scs⟩ i1 = Result.ok false →
        (Triple self ⟨i, scs⟩ z sso → Triple self z ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ z sso) →
        Triple r.1 z ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ z sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self tgt r h z k hk htri hss hb1 hb2 hmx hneZ hmirZ hz
    exact absurd hk (by simp)
  | cons x tl ih =>
    intro iter hiter oi self tgt r h z k hk htri hss hb1 hb2 hmx hneZ hmirZ hz
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso', hss', hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    rcases List.mem_cons.mp hk with hxk | hk'
    · -- the head *is* the triple's offset: this is the iteration whose offset is `sso`
      cases hxk
      have hsso : sso' = sso := Result.ok_injective (hss'.symm.trans hss)
      split at hr1
      · next hlt =>
        exfalso
        rw [hsso] at hlt
        exact absurd hlt (by simpa [not_lt] using hb1)
      · next hlt =>
        split at hr1
        · next hgt =>
          exfalso
          rw [hsso] at hgt
          exact absurd hgt (by simpa [not_lt] using hb2)
        · next hgt =>
          obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
          obtain ⟨bs, tb⟩ := v1
          obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
          obtain ⟨bs1, tb1⟩ := v2
          obtain ⟨sit, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
          obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
          obtain ⟨prev, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
          obtain ⟨iter2, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
          obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
          obtain ⟨self2, oi1⟩ := v3
          have hi1 : sit = ({ elems := bs1.elems } : SetIterMT) :=
            Result.ok_injective (by rw [← h5]; rfl)
          have hm : m = ({ iter := sit, f := () } : MapMT) :=
            Result.ok_injective (by rw [← h7]; rfl)
          have hprev : prev.val = bs1.elems := by
            have h9' := h9
            simp only [core.iter.traits.iterator.Iterator.collect.default,
              core.iter.traits.collect.IntoIterator.Blanket,
              core.iter.traits.collect.IntoIterator.Blanket.into_iter,
              core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
              Aeneas.Std.bind_ok] at h9'
            rw [hm, hi1, iterToList_map] at h9'
            simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok] at h9'
            split at h9'
            · next hle =>
              have hp : prev = alloc.vec.Vec.from bs1.elems hle := (Result.ok_injective h9').symm
              rw [hp]
              simp [alloc.vec.Vec.from_val]
            · next hgt => exact absurd h9' (by simp)
          have hiter2 : iter2 = prev := Result.ok_injective (by rw [← h11]; rfl)
          -- the goal state is in the snapshot the inner loop walks
          have htri1 : Triple (tb bs) tgt z x :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 tgt z x).mpr htri
          have hmem : z ∈ bs1.elems :=
            (touch_triple_slot_iff (tb bs) tgt x bs1 tb1 h3 z).mp htri1
          have hmem' : z ∈ iter2.val := by
            rw [hiter2]
            exact hprev ▸ hmem
          have hmx' : MutexL i scs1 sso' z = false := by
            rw [hsso]
            exact hmx
          -- the coupling, read at the inner loop's start relation
          have hz1 : Triple (tb1 bs1) ⟨i, scs⟩ z sso' →
              Triple (tb1 bs1) z ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ z sso' := by
            intro hs1
            have hs0 : Triple self ⟨i, scs⟩ z sso := by
              rw [← hsso]
              exact (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 ⟨i, scs⟩ z sso').mp
                ((touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 ⟨i, scs⟩ z sso').mp hs1)
            rcases hz hs0 with hA | hB
            · exact Or.inl
                ((touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 z ⟨i, scs⟩ i1).mpr
                  ((touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 z ⟨i, scs⟩ i1).mpr hA))
            · exact Or.inr (by rw [hsso]; exact hB)
          obtain ⟨-, -, -, hperw⟩ :=
            insertOverlapsForLoop3_ins_mirror i scs off sso' scs1 hcs i1 hneg R0
              iter2.val iter2 rfl oi (tb1 bs1) (self2, oi1) h13
          rcases hperw z hmem' hmx' hz1 hneZ hmirZ with hA | hB
          · exact Or.inl
              (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsForLoop0_some_triple
                i scs off tgt mn mx scs1 tl it1 hval oi1 self2 r h14 z ⟨i, scs⟩ i1 hA)
          · exact Or.inr (hsso ▸ hB)
    · -- another offset of the row: the loop recurses with the coupling carried over one iteration
      split at hr1
      · next hlt =>
        exact ih it1 hval oi self tgt r hr1 z k hk' htri hss hb1 hb2 hmx hneZ hmirZ hz
      · next hlt =>
        split at hr1
        · next hgt =>
          exact ih it1 hval oi self tgt r hr1 z k hk' htri hss hb1 hb2 hmx hneZ hmirZ hz
        · next hgt =>
          obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
          obtain ⟨bs, tb⟩ := v1
          obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
          obtain ⟨bs1, tb1⟩ := v2
          obtain ⟨sit, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
          obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
          obtain ⟨prev, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
          obtain ⟨iter2, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
          obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
          obtain ⟨self2, oi1⟩ := v3
          -- the triple of the row survives the iteration
          have htri1 : Triple (tb bs) tgt z k :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 tgt z k).mpr htri
          have htri2 : Triple (tb1 bs1) tgt z k :=
            (touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 tgt z k).mpr htri1
          have htri3 : Triple self2 tgt z k :=
            insertOverlapsForLoop3_triple i scs off scs1 sso' iter2.val iter2 rfl oi (tb1 bs1)
              (self2, oi1) h13 tgt z k htri2
          -- the coupling, carried over the iteration
          have hz' : Triple self2 ⟨i, scs⟩ z sso →
              Triple self2 z ⟨i, scs⟩ i1 ∨ Triple R0 ⟨i, scs⟩ z sso := by
            intro hs
            have hzsrc : z ≠ ⟨i, scs⟩ := by
              intro he
              rw [← he] at hneZ
              rw [(mtStateBEq_iff z z).mpr rfl] at hneZ
              exact absurd hneZ (by simp)
            obtain ⟨hgr, hpair, hoff3, hperw⟩ :=
              insertOverlapsForLoop3_ins_mirror i scs off sso' scs1 hcs i1 hneg R0
                iter2.val iter2 rfl oi (tb1 bs1) (self2, oi1) h13
            by_cases hbefore : Triple (tb1 bs1) ⟨i, scs⟩ z sso
            · -- it predates the iteration: the coupling hypothesis applies verbatim
              have hs0 : Triple self ⟨i, scs⟩ z sso :=
                (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 ⟨i, scs⟩ z sso).mp
                  ((touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 ⟨i, scs⟩ z sso).mp hbefore)
              rcases hz hs0 with hA | hB
              · exact Or.inl (insertOverlapsForLoop3_triple i scs off scs1 sso' iter2.val iter2 rfl
                  oi (tb1 bs1) (self2, oi1) h13 z ⟨i, scs⟩ i1
                  ((touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 z ⟨i, scs⟩ i1).mpr
                    ((touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 z ⟨i, scs⟩ i1).mpr hA)))
              · exact Or.inr hB
            · -- the iteration just made it, so the offset conjunct says which write did
              rcases hgr z sso hs with hold | hmem
              · exact absurd hold hbefore
              · rcases hoff3 z sso hs with hold | hsrc | hso | hoffo
                · exact absurd hold hbefore
                · exact absurd hsrc hzsrc
                · -- write 1, at the iteration's own shifted offset: loop3's own conclusion
                  rcases hperw z hmem (by rw [← hso]; exact hmx)
                    (fun hs1 => absurd (by rw [← hso] at hs1; exact hs1) hbefore) hneZ hmirZ
                    with hC | hC
                  · exact Or.inl hC
                  · exact Or.inr (hso.symm ▸ hC)
                · -- write 2, at the call's `off`: the pairing conjunct gives the mirror
                  rcases hpair z (by rw [← hoffo]; exact hs) with h1' | h1' | h1'
                  · exact absurd (by rw [hoffo]; exact h1') hbefore
                  · exact Or.inl h1'
                  · exact absurd h1' hzsrc
          exact ih it1 hval oi1 self2 tgt r h14 z k hk' htri3 hss hb1 hb2 hmx hneZ hmirZ hz'


/-! ## §4 The offset snapshot, and the function level

`insert_overlaps_for` snapshots the target's row keys into a vector and hands it to the offset loop of
§3; the mirror lemma is therefore the same proof with the loop's mirror conclusion.  Everything before
the loop (`touch_state` twice, the snapshot) only touches slots it writes straight back, so the
coupling hypothesis and the triple `(tgt, z, k)` pass through unchanged. -/

/-- **`insert_overlaps_for` inserts the mirror triples.**  The mirror of `insert_overlaps_for_ins`, at
the function level: the target's row holding `(tgt, z, k)` yields, at a `k` the loop walks with
`off + k = sso` inside the window and mutex-free, the mirror `(z, src, i1)` — or the first-orientation
triple came from the base relation `R0` (see `insertOverlapsForLoop0_ins_mirror` for why the coupling
hypothesis is needed). -/
theorem insert_overlaps_for_ins_mirror (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (i1 : Std.I64) (hneg : (-. off : Result Std.I64) = Result.ok i1) (R0 : TO)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (z : MTState) (k sso : Std.I64) (htri : Triple self tgt z k)
    (hss : ((off + k : Result Std.I64) = Result.ok sso))
    (hb1 : mn.val ≤ sso.val) (hb2 : sso.val ≤ mx.val)
    (hmx : MutexL src.tape_no src.tape_cell_state sso z = false)
    (hneZ : mtStateBEq src z = false)
    (hmirZ : HTME z src i1 = Result.ok false)
    (hz : Triple self src z sso → Triple self z src i1 ∨ Triple R0 src z sso) :
    Triple r.2 z src i1 ∨ Triple R0 src z sso := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨kvec, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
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
  show Triple self4 z src i1 ∨ Triple R0 src z sso
  -- the triple survives the two `touch_state`s
  have hTa : Triple (tsb bm) tgt z k :=
    (touchState_triple_idem self src bm tsb h1 tgt z k).mpr htri
  have hTb : Triple (tsb1 bm1) tgt z k :=
    (touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 tgt z k).mpr hTa
  -- the offsets snapshot walks `k`
  have hrow : lookupBy mtStateBEq tgt (tsb1 bm1).overlaps.entries = some bm1 :=
    touchState_row_self (tsb bm) tgt bm1 tsb1 h3 bm1
  have hTbkeep : Triple (tsb1 bm1) tgt z k := hTb
  obtain ⟨om, os, hlk, hos, hmem⟩ := hTb
  have hom : om = bm1 := by
    rw [hrow] at hlk
    exact (Option.some.inj hlk).symm
  have hlook : lookupBy eqI64 k bm1.entries = some os := by
    rw [← hom]
    exact hos
  have hkkeys : k ∈ bm1.entries.map (fun p => p.1) :=
    mem_keys_of_lookupBy eqI64 eqI64_iff hlook
  have hkvec : Std.I64 := k
  have hkvecmem : k ∈ toset.val := by
    have hk2 : kvec = ({ keys := bm1.entries.map (fun p => p.1) } : KeysIter) :=
      Result.ok_injective (by rw [← h5]; rfl)
    have hm2 : m = ({ iter := kvec, f := () } : KMapMT) :=
      Result.ok_injective (by rw [← h7]; rfl)
    have h9' := h9
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
      Aeneas.Std.bind_ok] at h9'
    rw [hm2, hk2, iterToList_keys] at h9'
    simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok] at h9'
    split at h9'
    · next hle =>
      have hp : toset = alloc.vec.Vec.from (bm1.entries.map (fun p => p.1)) hle :=
        (Result.ok_injective h9').symm
      rw [hp]
      simpa [alloc.vec.Vec.from_val] using hkkeys
    · next hgt => exact absurd h9' (by simp)
  have hitr : itr.val = toset.val := by
    have := h11
    rw [show (alloc.vec.IntoIteratorVec.into_iter toset) = Result.ok toset from rfl] at this
    exact congrArg (fun v => v.val) (Result.ok_injective this).symm
  -- the offsets loop inserts it, with the coupling read at the loop's source state
  have hloop : Triple self2 z src i1 ∨ Triple R0 src z sso := by
    have hsrc : (⟨src.tape_no, src.tape_cell_state⟩ : MTState) = src := by
      obtain ⟨a, b⟩ := src
      rfl
    have hne' : mtStateBEq (⟨src.tape_no, src.tape_cell_state⟩ : MTState) z = false := by
      rw [hsrc]; exact hneZ
    have hmir' : HTME z (⟨src.tape_no, src.tape_cell_state⟩ : MTState) i1 = Result.ok false := by
      rw [hsrc]; exact hmirZ
    have hz' : Triple (tsb1 bm1) (⟨src.tape_no, src.tape_cell_state⟩ : MTState) z sso →
        Triple (tsb1 bm1) z (⟨src.tape_no, src.tape_cell_state⟩ : MTState) i1 ∨
          Triple R0 (⟨src.tape_no, src.tape_cell_state⟩ : MTState) z sso := by
      intro hs
      rw [hsrc] at hs ⊢
      rcases hz ((touchState_triple_idem self src bm tsb h1 src z sso).mp
        ((touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 src z sso).mp hs)) with hA | hB
      · exact Or.inl ((touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 z src i1).mpr
          ((touchState_triple_idem self src bm tsb h1 z src i1).mpr hA))
      · exact Or.inr hB
    have := insertOverlapsForLoop0_ins_mirror src.tape_no src.tape_cell_state
      src.tape_cell_state off mn mx sso rfl i1 hneg R0 toset.val itr hitr false (tsb1 bm1) tgt
      (self2, oi) h13 z k hkvecmem hTbkeep hss hb1 hb2 hmx hne' hmir' hz'
    rwa [hsrc] at this
  -- the tail of the function only grows slots
  have hfin : Triple self3 z src i1 ∨ Triple R0 src z sso := by
    split at h17
    · next hb =>
      obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rcases hloop with hA | hB
      · exact Or.inl (by rw [← h23']; exact hA)
      · exact Or.inr hB
    · next hb =>
      obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rcases hloop with hA | hB
      · exact Or.inl (by
          rw [← h3']
          exact validate_triple self5 src self6 h25 z src i1
            (insert_direct_overlap_triple_preserve self2 src tgt off (b1, self5) h23 z src i1 hA))
      · exact Or.inr hB
  rcases hfin with hA | hB
  · exact Or.inl (validate_triple self3 src self4 h19 z src i1 hA)
  · exact Or.inr hB


/-! ## §5 `propagate_overlap`: the second call's mirror (shape B)

`propagate_overlap(self, S, T, off)` runs `insert_overlaps_for(S, T, off)` (call 1), validates, then
`insert_overlaps_for(T, S, -. off)` (call 2).  Shape B of `TapeOverlapsTripleChainZeroSpecs`'s header
is call 2's *mirror*: a pair `(S, z, k)` of the relation gives `(z, T, -(-.off))` — offset `0` when
`off = 0`.

The obstacle session 72 identified is real: §4's coupling hypothesis is about the relation the *call*
starts from, and for call 2 that relation is bound inside `propagate_overlap`'s `do`-block, so a
statement of the form `propagate_overlap … = ok r → …` cannot name it.  The way out taken here is to
leave the discharge to the caller, as a hypothesis quantified over call 1's *result*:

    ∀ self1 o1, insert_overlaps_for self S T off (some lo) (some hi) = ok (o1, self1) →
      Triple self1 T z sso → Triple self1 z T i1 ∨ Triple R0 T z sso

("wherever call 1 lands, the pair `(T, z, sso)` comes with its mirror, or came from `R0`").  That is
nameable — only call 1's own arguments and its result occur — and it is exactly what call 1's
*target-row* growth supplies, since `insert_overlaps_for(S, T, off)` adds to `T`'s row only `(S, …)`.
It transports through call 1's `validate_mutual_overlaps_for` by `validate_triple_back` /
`validate_triple`.
-/

/-- **`propagate_overlap`'s second call inserts the mirror triples** (shape B): a pair `(S, z, k)` of
the relation, at a `k` with `-.off + k = sso` inside the window and mutex-free, yields
`(z, T, i1)` with `i1 = -.(-.off) = off` — or `R0` already held the first-orientation pair. -/
theorem propagate_overlap_ins_mirror (self : TO) (S T : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self S T off lo hi = Result.ok r)
    (nOff i1 : Std.I64) (hneg : (-. off : Result Std.I64) = Result.ok nOff)
    (hneg2 : (-. nOff : Result Std.I64) = Result.ok i1) (R0 : TO)
    (z : MTState) (k sso : Std.I64) (htri : Triple self S z k)
    (hss : ((nOff + k : Result Std.I64) = Result.ok sso))
    (hb1 : lo.val ≤ sso.val) (hb2 : sso.val ≤ hi.val)
    (hmx : MutexL T.tape_no T.tape_cell_state sso z = false)
    (hneZ : mtStateBEq T z = false)
    (hmirZ : HTME z T i1 = Result.ok false)
    (hcoupl : ∀ (self1 : TO) (o1 : Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self S T off (some lo) (some hi)
        = Result.ok (o1, self1) →
      Triple self1 T z sso → Triple self1 z T i1 ∨ Triple R0 T z sso) :
    Triple r.2 z T i1 ∨ Triple R0 T z sso := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := v1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := v3
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  have hr : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14'
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
  rw [hr]
  -- call 1's pair, and the coupling, both read at the relation call 2 starts from
  have hmono : Triple self2 S z k :=
    validate_triple self1 S self2 h3 S z k
      (insertOverlapsFor_mono self S T off lo hi (su, self1) h1 S z k htri)
  have hieq : i = nOff := Result.ok_injective (h7.symm.trans hneg)
  have hneg' : (-. i : Result Std.I64) = Result.ok i1 := by rw [hieq]; exact hneg2
  have hss' : ((i + k : Result Std.I64) = Result.ok sso) := by rw [hieq]; exact hss
  have hz : Triple self2 T z sso → Triple self2 z T i1 ∨ Triple R0 T z sso := by
    intro hT
    rcases hcoupl self1 su h1 (validate_triple_back self1 S self2 h3 T z sso hT) with hA | hB
    · exact Or.inl (validate_triple self1 S self2 h3 z T i1 hA)
    · exact Or.inr hB
  rcases insert_overlaps_for_ins_mirror self2 T S i lo hi i1 hneg' R0 (tu, self3) h9 z k sso
    hmono hss' hb1 hb2 hmx hneZ hmirZ hz with hA | hB
  · exact Or.inl (validate_triple self3 S self4 h11 z T i1 hA)
  · exact Or.inr hB


/-- **Shape B at position `0`, with the symmetry invariant instead of a coupling.**  Session 72
identified the obstacle to a mirror of `propagate_overlap_ins`: the coupling hypothesis of §4/§5 is
about the relation the *call* starts from, which `propagate_overlap`'s `do`-block binds unnamed.  The
way out: at offset `0` the coupling can be *replaced* by the invariant

    INV₀ R  :  ∀ u v, (u, v, 0) ∈ R → (v, u, 0) ∈ R

— `insert_overlaps_for` (and hence `propagate_overlap`) *preserves* it (`insert_overlaps_for_symm0`,
`propagate_overlap_symm0`), because at offset `0` each iteration's two writes land at the same offset.
With `INV₀` the loop's `contains` short-circuit can never strand a pair, so the coupling for the
`off = 0` case is discharged outright — and this covers the `z = src` coincidence that a target-row
growth fact would have to special-case. -/
theorem propagate_overlap_ins_mirror_pos0 (self : TO) (S T : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self S T off lo hi = Result.ok r)
    (nOff i1 : Std.I64) (hneg : (-. off : Result Std.I64) = Result.ok nOff)
    (hneg2 : (-. nOff : Result Std.I64) = Result.ok i1)
    (hnOff : nOff = 0#i64) (hi1 : i1 = 0#i64) (R0 : TO)
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64)
    (z : MTState) (k : Std.I64) (htri : Triple self S z k)
    (hss : ((nOff + k : Result Std.I64) = Result.ok 0#i64))
    (hb1 : lo.val ≤ 0) (hb2 : 0 ≤ hi.val)
    (hmx : MutexL T.tape_no T.tape_cell_state 0#i64 z = false)
    (hneZ : mtStateBEq T z = false)
    (hmirZ : HTME z T 0#i64 = Result.ok false) :
    Triple r.2 z T 0#i64 ∨ Triple R0 T z 0#i64 := by
  have := propagate_overlap_ins_mirror self S T off lo hi r h nOff i1 hneg hneg2 R0 z k 0#i64
    htri hss hb1 hb2 hmx hneZ (hi1 ▸ hmirZ) ?_
  · rwa [hi1] at this
  · intro self1 o1 h1 hT
    have hinv1 : ∀ (a c : MTState), Triple self1 a c 0#i64 → Triple self1 c a 0#i64 :=
      insert_overlaps_for_symm0 self S T off lo hi (o1, self1) h1 hinv
    exact Or.inl (by rw [hi1]; exact hinv1 T z hT)

/-- **Shape D at position `0`.**  The first call's mirror, with the same trade as
`propagate_overlap_ins_mirror_pos0`: `INV₀` instead of §4's coupling.  (Here §4's coupling is already
stated about the *pre-call* relation — the proof transports it backwards through the two
`touch_state`s — so `insert_overlaps_for_symm0` discharges it directly.) -/
theorem insert_overlaps_for_ins_mirror_pos0 (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (i1 : Std.I64) (hneg : (-. off : Result Std.I64) = Result.ok i1) (hi1 : i1 = 0#i64)
    (R0 : TO) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (hinv : ∀ (u v : MTState), Triple self u v 0#i64 → Triple self v u 0#i64)
    (z : MTState) (k : Std.I64) (htri : Triple self tgt z k)
    (hss : ((off + k : Result Std.I64) = Result.ok 0#i64))
    (hb1 : mn.val ≤ 0) (hb2 : 0 ≤ mx.val)
    (hmx : MutexL src.tape_no src.tape_cell_state 0#i64 z = false)
    (hneZ : mtStateBEq src z = false)
    (hmirZ : HTME z src 0#i64 = Result.ok false) :
    Triple r.2 z src 0#i64 ∨ Triple R0 src z 0#i64 := by
  have hmain := insert_overlaps_for_ins_mirror self src tgt off mn mx i1 hneg R0 r h z k 0#i64
    htri hss hb1 hb2 hmx hneZ (hi1 ▸ hmirZ) ?_
  · rwa [hi1] at hmain
  · intro hT
    exact Or.inl (by rw [hi1]; exact hinv src z hT)

/-! ## §6 The round's insertion phase preserves offset-`0` symmetry

`transition_overlaps_loop0` (the round's insertion phase of `TapeOverlapsTripleChainRoundSpecs`)
walks the `states_written` map and, per entry, the products writing that state, and per product its
terms, each of which is one `propagate_overlap` call — the *only* writer of the relation in the whole
phase (the `states_written` lookup and the `new_relevant_input_products` insertions touch no triple).
So `INV₀` climbs the same three loops as the chain ladder, but without carrying any conclusion about
the visited state: the invariant is enough.

Why the round wants it: at position `0` the chain lemmas' triples and the *mirror* shapes of
`TapeOverlapsTripleChainZeroSpecs`'s header are each other's swap, so `INV₀` turns shape A into shape
B (`transitionLoop0_chain_zero` + `transitionLoop0_symm0`) with **no** `mtStateBEq`/`HTME` side
conditions and no coupling — the `z = src` coincidence that defeats an element-growth argument is
exactly what the invariant absorbs. -/

/-- **The term loop preserves offset-`0` symmetry.**  Each iteration is one `propagate_overlap`
(`propagate_overlap_symm0`). -/
theorem transitionLoop0Loop0Loop0_symm0 (self : MTB) (output_state : MTState) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        (∀ (u v : MTState), Triple overlaps u v 0#i64 → Triple overlaps v u 0#i64) →
        ∀ (u v : MTState), Triple r.2.1 u v 0#i64 → Triple r.2.1 v u 0#i64 := by
  intro l
  induction l with
  | nil =>
    intro iter hrem ou overlaps r h hinv u v hv
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact hinv u v hv
  | cons xh rest ih =>
    intro iter hrem ou overlaps r h hinv u v hv
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter xh rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hinv1 : ∀ (a c : MTState), Triple ov1 a c 0#i64 → Triple ov1 c a 0#i64 :=
      propagate_overlap_symm0 overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) h5 hinv
    exact ih it' hrem' (ou || b) ov1 r h6 hinv1 u v hv

/-- **The per-product loop preserves offset-`0` symmetry.**  Each iteration is one term loop
(`transitionLoop0Loop0Loop0_symm0`). -/
theorem transitionLoop0Loop0_symm0 (ismap : ProdMap) (output_state : MTState) :
    ∀ (l : List MTP), ∀ (iter : alloc.collections.btree.set.Iter MTP), iter.elems = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        (∀ (u v : MTState), Triple overlaps u v 0#i64 → Triple overlaps v u 0#i64) →
        ∀ (u v : MTState), Triple r.2.2 u v 0#i64 → Triple r.2.2 v u 0#i64 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h hinv u v hv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact hinv u v hv
  | cons x rest ih =>
    intro iter hiter self nr overlaps r h hinv u v hv
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x rest hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, ov1, ou⟩ := v4
    have hit2 : it2 = { slice := x._terms.deref, i := 0#usize } :=
      Result.ok_injective (by rw [← h2]; exact AutomataBuilder.CompileTapesCombos.slice_iter_eq _)
    have hinv1 : ∀ (a c : MTState), Triple ov1 a c 0#i64 → Triple ov1 c a 0#i64 :=
      transitionLoop0Loop0Loop0_symm0 self output_state x._terms.val it2 (by
        rw [hit2]
        exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
          (AutomataBuilder.CompileTapesCombos.deref_val _))
        false overlaps (self1, ov1, ou) h4 hinv
    have h5' : (if ou = true then
        (do
          let o1 ← alloc.collections.btree.map.BTreeMap.get
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd ismap output_state
          let o2 ← core.option.OptionShared0T.cloned
            (core.clone.CloneallocvecVec
              automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone) o1
          let affected_products ← core.option.Option.unwrap_or_default
            (alloc.vec.Vec.Insts.CoreDefaultDefault automata.terms_multitape.MultiTapeProduct) o2
          let iter3 ← core.slice.Slice.iter affected_products.deref
          let new_relevant_input_products1 ←
            automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop1
              iter3 nr
          automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            it1 self1 ismap new_relevant_input_products1 ov1 output_state)
        else automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
          it1 self1 ismap nr ov1 output_state) = Result.ok r := h5
    split at h5'
    · obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr2, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      exact ih it1 helems self1 nr2 ov1 r h15 hinv1 u v hv
    · exact ih it1 helems self1 nr ov1 r h5' hinv1 u v hv

/-- **The round's insertion phase preserves offset-`0` symmetry**
(`transition_overlaps_loop0`): the map iteration's `states_written` lookup and
`new_relevant_input_products` update write no triple, and the relation is handed to the per-product
loop (`transitionLoop0Loop0_symm0`). -/
theorem transitionLoop0_symm0 (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        (∀ (u v : MTState), Triple overlaps u v 0#i64 → Triple overlaps v u 0#i64) →
        ∀ (u v : MTState), Triple r.2 u v 0#i64 → Triple r.2 v u 0#i64 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h hinv u v hv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (MTState × BSSet)) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (nr, overlaps) := (Result.ok_injective h).symm
    exact hinv u v hv
  | cons kv rest ih =>
    intro iter hiter self nr overlaps r h hinv u v hv
    obtain ⟨st, ps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (some (st, ps), { entries := rest }) := by
      rw [show iter = ({ entries := ((st, ps) :: rest) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, nr1, ov1⟩ := v4
    have hit2 : it2 = ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) :=
      (Result.ok_injective (show Result.ok ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) = Result.ok it2 from h2)).symm
    have hinv1 : ∀ (a c : MTState), Triple ov1 a c 0#i64 → Triple ov1 c a 0#i64 :=
      transitionLoop0Loop0_symm0 ismap st ps.elems it2 (by rw [hit2]) self nr overlaps
        (self1, nr1, ov1) h4 hinv
    exact ih { entries := rest } rfl self1 nr1 ov1 r h5 hinv1 u v hv

end AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs


