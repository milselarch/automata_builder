/-
The round's **raw** reverse, part 2: the insertion phase — the only place a raw member is added.

`OverlapRawDeleteReverseSpecs` did the phases that only *remove* (`delete_state`'s fold,
`remove_overlaps_for`, `apply_whitelist`, the two validations, the `touch`/`touch_state`
write-backs).  What is left for `RoundRaw` (`OverlapCovFixpointSpecs` §2) is the phase that
*adds*: `transition_overlaps_loop0`, the fold of `propagate_overlap` over the round's
`states_written` map.

The invariant is a single component — no row component is needed, unlike the triple form
(`TapeOverlapsTripleSourceLoopSpecs.Cov` = `Cov2 ∧ RowCov ∧ TgtCov`):

    RawCov base cur Q  :=  ∀ s, RawMember cur s → RawMember base s ∨ Q s

The reason `RowCov` is unnecessary here is that the raw invariant constrains *the relation the
loop is walking*, and the loop's members are read out of that very relation: a member `z` of the
slot the loop touches is a `RawMember` of the current relation (`rawMember_of_triple` on
`touchBack_triple_self_iff`), so the hypothesis applies to it directly.  The triple form cannot do
that because its invariant constrains *sources*, which is a statement about triples, not about the
slot's elements.

The conclusions are in the "old **or** `Q`" (disjunctive) form, not "`Q`": a member read out of a
row may be an old member of the base relation without being a state the phase may create (only
under the offset-key-duplicate-freeness that `Wf` does *not* carry — see
`OverlapKeyReverseSpecs`'s finding).

| lemma | content |
|---|---|
| `RawCov` (§1) | the invariant, and its transport through `touch`/`touch_state`/the validators |
| `rawMember_insertDirect_rev` (§2) | **`insert_direct_overlap` adds at most its two endpoints** |
| `insertOverlapsForLoop3_raw` (§3) | the snapshot loop (one insertion per member `z` of the slot) |
| `insertOverlapsForLoop0_some_raw` (§4) | the offset loop |
| `insertOverlapsFor_raw_rev`, `propagate_overlap_raw_rev` (§5) | **the function level**: `insert_overlaps_for` / `propagate_overlap` keep `RawCov` |
| `transitionLoop0Loop0Loop0_raw` … `transitionLoop0_raw` (§6) | the round's three loops, at `Q = RoundState l` |
| **`rawMember_round_rev`** (§7) | **the round**: a raw member of the round's output is an input member, or a state the round may create (`RoundState sw.entries`) — no `Wf`, no residue |

§7's statement is what discharges `RoundRaw`: `covR_round_map`'s raw case takes it and reads the
`RoundState` disjunct through the same analysis as the key half (`writtenKeyCovered` + `hmap` for
the `states_written` key, `writtenMemberMentioned` + `hin` for a product's term state).
-/
import AutomataBuilder.OverlapRawDeleteReverseSpecs
import AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem keysOf)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned RawMember mentioned_of_triple
  rawMember_of_triple)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_cons vecIter_next_nil)
open AutomataBuilder.OverlapRawDeleteReverseSpecs
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (RoundState AllowedRound)

namespace AutomataBuilder.OverlapRawInsertionSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev IVi := alloc.vec.into_iter.IntoIter Std.I64
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BTSIterP := alloc.collections.btree.set.Iter MTP
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev C1Inst :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState

/-! ## §1 The invariant -/

/-- **The raw loop invariant**: every raw row member of the current relation is one of the base
relation's, or is one of the states the phase may create (`Q`). -/
def RawCov (base cur : TO) (Q : MTState → Prop) : Prop :=
  ∀ s : MTState, RawMember cur s → RawMember base s ∨ Q s

theorem RawCov_mono {base cur cur' : TO} {Q : MTState → Prop}
    (hmono : ∀ s, RawMember cur' s → RawMember cur s) (h : RawCov base cur Q) :
    RawCov base cur' Q :=
  fun s hs => h s (hmono s hs)

/-- A `touch`-and-write-back step keeps the invariant. -/
theorem RawCov_touchBack {base self : TO} {Q : MTState → Prop} {st : MTState}
    {off : Std.I64} {bs : MTSSet} {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hc : RawCov base self Q) : RawCov base (tb bs) Q := by
  intro s hs
  rcases rawMember_touchBack_rev self st off bs tb h bs hs with h' | h' | h'
  · exact hc s h'
  · exact hc s (rawMember_touch_returned self st off bs tb h h')
  · exact hc s (rawMember_touch_returned self st off bs tb h h')

/-- A `touch_state`-and-write-back step keeps the invariant. -/
theorem RawCov_touchState {base self : TO} {Q : MTState → Prop} {st : MTState}
    {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (hc : RawCov base self Q) : RawCov base (back bm) Q := by
  intro s hs
  rcases rawMember_touchStateBack_rev self st bm back h bm hs with h' | h'
  · exact hc s h'
  · exact hc s (rawMember_touchState_row h h')

/-- `validate_mutual_overlaps_for` keeps the invariant. -/
theorem RawCov_validate {base self : TO} {Q : MTState → Prop} {st : MTState} {self' : TO}
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st = Result.ok self')
    (hc : RawCov base self Q) : RawCov base self' Q :=
  RawCov_mono (fun s hs => rawMember_validateMutual_rev self st self' h hs) hc

/-! ## §2 One insertion -/

/-- **`insert_direct_overlap` adds at most its two endpoints** (`src` and `tgt`): the mutual
exclusion branch returns the input, and the other one only writes back the sets it read (three
`touch`es) and inserts `tgt` into `(src, off)`'s set resp. `src` into `(tgt, -. off)`'s. -/
theorem rawMember_insertDirect_rev (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) :
    ∀ s : MTState, RawMember r.2 s → RawMember self s ∨ s = src ∨ s = tgt := by
  obtain ⟨b, hmt⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  cases b with
  | true =>
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
    rw [hmt] at hr
    simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq] at hr
    have hself : self = r.2 := congrArg Prod.snd hr
    intro s hs
    exact Or.inl (hself ▸ hs)
  | false =>
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
    rw [hmt] at hr
    simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false] at hr
    obtain ⟨v1, h1, hr1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
    obtain ⟨bs1, tb1⟩ := v1
    obtain ⟨i, h2, hr2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
    obtain ⟨v3, h3, hr3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr2
    obtain ⟨bsT, tbT⟩ := v3
    obtain ⟨v4, h4, hr4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr3
    obtain ⟨bsS, tbS⟩ := v4
    obtain ⟨v5, h5, hr5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr4
    obtain ⟨b1, bs6⟩ := v5
    rw [btreeSet_insert_eq allocInst MTStateOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
      AutomataBuilder.VecOrdSpecs.mtState_cmpEq bsS tgt] at h5
    have hb6 : bs6 =
        (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ :
          MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h5)).symm
    have step1 : ∀ s : MTState, RawMember (tb1 bs1) s → RawMember self s := by
      intro s h'
      rcases rawMember_touchBack_rev self src off bs1 tb1 h1 bs1 h' with h3' | h3' | h3'
      · exact h3'
      · exact rawMember_touch_returned self src off bs1 tb1 h1 h3'
      · exact rawMember_touch_returned self src off bs1 tb1 h1 h3'
    have step2 : ∀ s : MTState, RawMember (tbT bsT) s → RawMember self s := by
      intro s h'
      rcases rawMember_touchBack_rev (tb1 bs1) tgt i bsT tbT h3 bsT h' with h'' | h'' | h''
      · exact step1 s h''
      · exact step1 s (rawMember_touch_returned (tb1 bs1) tgt i bsT tbT h3 h'')
      · exact step1 s (rawMember_touch_returned (tb1 bs1) tgt i bsT tbT h3 h'')
    have step3 : ∀ s : MTState,
        RawMember (tbS bs6) s → RawMember self s ∨ s = src ∨ s = tgt := by
      intro s hs
      rcases rawMember_touchBack_rev (tbT bsT) src off bsS tbS h4 bs6 hs with h' | h' | h'
      · exact Or.inl (step2 s h')
      · rw [hb6] at h'
        rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
          mtStateBEq_iff tgt s bsS.elems).mp h' with he | hm
        · exact Or.inr (Or.inr he)
        · exact Or.inl (step2 s (rawMember_touch_returned (tbT bsT) src off bsS tbS h4 hm))
      · exact Or.inl (step2 s (rawMember_touch_returned (tbT bsT) src off bsS tbS h4 h'))
    cases b1 with
    | false =>
      have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
      have hr2' : r.2 = tbS bs6 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      intro s hs
      rw [hr2'] at hs
      exact step3 s hs
    | true =>
      obtain ⟨v6, h6, hr6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr5
      obtain ⟨bs7, tb7⟩ := v6
      obtain ⟨b7, bs8, h7, hr7⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok hr6
      obtain ⟨self', h8, hr8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr7
      obtain ⟨u, h9, hr9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr8
      have hfin : Result.ok (true, self') = Result.ok r := hr9
      have hr2' : r.2 = self' := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      rw [btreeSet_insert_eq allocInst MTStateOrd
        AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
        AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs7 src] at h7
      have hb8 : bs8 =
          (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ :
            MTSSet) :=
        (congrArg Prod.snd (Result.ok_injective h7)).symm
      rw [hr2']
      intro s hs
      have hs' : RawMember (tb7 bs8) s := rawMember_validateMutual_rev (tb7 bs8) src self' h8 hs
      rcases rawMember_touchBack_rev (tbS bs6) tgt i bs7 tb7 h6 bs8 hs' with h' | h' | h'
      · exact step3 s h'
      · rw [hb8] at h'
        rcases (AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
          mtStateBEq_iff src s bs7.elems).mp h' with he | hm
        · exact Or.inr (Or.inl he)
        · exact step3 s (rawMember_touch_returned (tbS bs6) tgt i bs7 tb7 h6 hm)
      · exact step3 s (rawMember_touch_returned (tbS bs6) tgt i bs7 tb7 h6 h')

/-- One `insert_direct_overlap` step keeps `RawCov`, provided its two endpoints are each already
"old or `Q`" — the disjunctive form is what the loops can supply: a member read out of a row may be
an old member of the base relation without being `Q`. -/
theorem RawCov_insert {base cur : TO} {Q : MTState → Prop} {a b : MTState} {off : Std.I64}
    {r : Bool × TO}
    (hc : RawCov base cur Q) (ha : RawMember base a ∨ Q a) (hb : RawMember base b ∨ Q b)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap cur a b off = Result.ok r) :
    RawCov base r.2 Q := by
  intro s hs
  rcases rawMember_insertDirect_rev cur a b off r hr s hs with h' | rfl | rfl
  · exact hc s h'
  · exact ha
  · exact hb
theorem insertOverlapsForLoop3_raw (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (scs1 : Std.U32) (sso : Std.I64) (base : TO) (Q : MTState → Prop) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      (∀ z ∈ l, RawMember base z ∨ Q z) → (RawMember base ⟨i, scs⟩ ∨ Q ⟨i, scs⟩) →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
          scs1 oi sso = Result.ok r →
        RawCov base self Q → RawCov base r.1 Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQl hQsrc oi self r h hc
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hc
  | cons y tl ih =>
    intro iter hiter hQl hQsrc oi self r h hc
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter y tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have hc1 : RawCov base (tb bs) Q := RawCov_touchBack h1 hc
    have hQtail : ∀ z ∈ tl, RawMember base z ∨ Q z :=
      fun z hz => hQl z (List.mem_cons_of_mem _ hz)
    have hQy : RawMember base y ∨ Q y := hQl y List.mem_cons_self
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval hQtail hQsrc oi (tb bs) r h3 hc1
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      obtain ⟨hself1, hiter2, htgt1, hme_eq⟩ := AutomataBuilder.TapeOverlapsTripleLoopSpecs.body_parts (y := y) h4'
      have hc1' : RawCov base self1 Q := by rw [hself1]; exact hc1
      have hiter2' : iter2.val = tl := by rw [hiter2]; exact hval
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
        exact ih iter2 hiter2' hQtail hQsrc oi self1 r h5' hc1'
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
        have hc2 : RawCov base self2 Q :=
          RawCov_insert hc1' hQsrc (by rw [htgt1]; exact hQy) h6
        have hc3 : RawCov base (tb1 bs1) Q := RawCov_touchBack h8 hc2
        have hc4 : RawCov base self4 Q :=
          RawCov_insert hc3 (by rw [htgt1]; exact hQy) hQsrc h16
        have hc5 : RawCov base self5 Q := RawCov_validate h18 hc4
        exact ih iter2 hiter2' hQtail hQsrc ((oi || b1) || b3) self5 r h19' hc5
/-! ## §4 The offset loop -/

/-- **The offset loop keeps `RawCov`.**  At each in-window offset it hands `tgt`'s slot out
(`touch`, written straight back), snapshots its members and runs §6.3 on them.  The members it
snapshots are raw members of the current relation, so the invariant gives their "old or `Q`"
status; no hypothesis about the base relation's rows is needed (unlike the triple form, whose
`RowCov` is what makes the *sources* of the re-inserted triples known). -/
theorem insertOverlapsForLoop0_some_raw (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) (base : TO) (Q : MTState → Prop)
    (hQsrc : RawMember base ⟨i, scs⟩ ∨ Q ⟨i, scs⟩) :
    ∀ (l : List Std.I64), ∀ (iter : IVi), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        RawCov base self Q → RawCov base r.1 Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hc
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hc
  | cons x tl ih =>
    intro iter hiter oi self r h hc
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt => exact ih it1 hval oi self r hr1 hc
    · next hlt =>
      split at hr1
      · next hgt => exact ih it1 hval oi self r hr1 hc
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
          exact AutomataBuilder.TapeOverlapsTripleLoopSpecs.snapshot_collect bs1 () prev h9
        have hiter2val : iter2.val = bs1.elems := by
          rw [show iter2 = prev from (Result.ok_injective (h11 :
            alloc.vec.IntoIteratorVec.into_iter prev = Result.ok iter2)).symm]
          exact hprev
        have hCto : RawCov base (tb1 bs1) Q := RawCov_touchBack h3 (RawCov_touchBack h1 hc)
        -- the slot's members are raw members of the current relation
        have hQl : ∀ z ∈ iter2.val, RawMember base z ∨ Q z := by
          intro z hz
          have hz1 : z ∈ bs1.elems := by rw [← hiter2val]; exact hz
          have ht1 : AutomataBuilder.TapeOverlapsTripleInsertSpecs.Triple (tb1 bs1) tgt z x :=
            (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff (tb bs) tgt x
              bs1 tb1 h3 bs1 z).mpr hz1
          exact hCto z
            (AutomataBuilder.OverlapKeyReverseSpecs.rawMember_of_triple ht1)
        have hC2 : RawCov base self2 Q :=
          insertOverlapsForLoop3_raw i scs off scs1 sso base Q iter2.val iter2 rfl hQl hQsrc
            oi (tb1 bs1) (self2, oi1) h13 hCto
        exact ih it1 hval oi1 self2 r h14 hC2

/-! ## §5 `insert_overlaps_for` and `propagate_overlap` -/

/-- **`insert_overlaps_for` keeps `RawCov`**: two `touch_state`s, the offset loop, an
`insert_direct_overlap` on the non-mutex branch, and two validations. -/
theorem insertOverlapsFor_raw_rev (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO) (base : TO) (Q : MTState → Prop)
    (hQsrc : RawMember base src ∨ Q src) (hQtgt : RawMember base tgt ∨ Q tgt)
    (hc : RawCov base self Q)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r) :
    RawCov base r.2 Q := by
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
  have hc2 : RawCov base (tsb1 bm1) Q := RawCov_touchState h3 (RawCov_touchState h1 hc)
  have hQsrc' : RawMember base (⟨src.tape_no, src.tape_cell_state⟩ : MTState) ∨
      Q (⟨src.tape_no, src.tape_cell_state⟩ : MTState) := hQsrc
  have hc3 : RawCov base self2 Q :=
    insertOverlapsForLoop0_some_raw src.tape_no src.tape_cell_state off tgt mn mx
      src.tape_cell_state base Q hQsrc' itr.val itr rfl false (tsb1 bm1) (self2, oi) h13 hc2
  have hc4 : RawCov base self3 Q := by
    split at h17
    · next hb =>
      obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact hc3
    · next hb =>
      obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      exact RawCov_validate h25 (RawCov_insert hc3 hQsrc hQtgt h23)
  exact RawCov_validate h19 hc4

/-- **`propagate_overlap` keeps `RawCov`** (its two `insert_overlaps_for`s, with the two
validations in between and the `source_updated` test at the end). -/
theorem propagate_overlap_raw_rev (self : TO) (src tgt : MTState) (off lo hi : Std.I64)
    (r : Bool × TO) (base : TO) (Q : MTState → Prop)
    (hQsrc : RawMember base src ∨ Q src) (hQtgt : RawMember base tgt ∨ Q tgt)
    (hc : RawCov base self Q)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r) :
    RawCov base r.2 Q := by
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
    split at h14
    · exact (congrArg Prod.snd (Result.ok_injective h14)).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14)).symm
  have hc1 : RawCov base self1 Q := insertOverlapsFor_raw_rev self src tgt off lo hi
    (su, self1) base Q hQsrc hQtgt hc h1
  have hc2 : RawCov base self2 Q := RawCov_validate h3 hc1
  have hc3 : RawCov base self3 Q :=
    insertOverlapsFor_raw_rev self2 tgt src i lo hi (tu, self3) base Q hQtgt hQsrc hc2 h9
  have hc4 : RawCov base self4 Q := RawCov_validate h11 hc3
  rw [hr]
  exact hc4
/-- **The term loop keeps `RawCov`**: each iteration is one `propagate_overlap` from the term's
input state to the state the product writes, both of which are `Q`. -/
theorem transitionLoop0Loop0Loop0_raw (self : MTB) (output_state : MTState) (base : TO)
    (Q : MTState → Prop) (hQout : Q output_state) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      (∀ t ∈ l, Q (termState t)) →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        RawCov base overlaps Q → RawCov base r.2.1 Q := by
  intro l
  induction l with
  | nil =>
    intro iter hrem hQt ou overlaps r h hc
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact hc
  | cons xh rest ih =>
    intro iter hrem hQt ou overlaps r h hc
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter xh rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have h1' : termState xh = inp := by
      simp only [automata.terms_multitape.MultiTapeState.new, Result.ok.injEq] at h1
      exact h1
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hC1 : RawCov base ov1 Q :=
      propagate_overlap_raw_rev overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) base Q
        (by rw [← h1']; exact Or.inr (hQt xh List.mem_cons_self)) (Or.inr hQout) hc h5
    exact ih it' hrem' (fun t ht => hQt t (List.mem_cons_of_mem _ ht))
      (ou || b) ov1 r h6 hC1

/-! ## §6 The round's three loops -/

/-- **The per-product loop keeps `RawCov`**: the product's terms are walked by the term loop (each
`propagate_overlap`'s two endpoints are `Q`), and the `if overlaps_updated` branch only grows
`new_relevant_input_products`. -/
theorem transitionLoop0Loop0_raw (ismap : ProdMap) (output_state : MTState) (base : TO)
    (Q : MTState → Prop) (hQout : Q output_state) :
    ∀ (l : List MTP), ∀ (iter : BTSIterP), iter.elems = l →
      (∀ p ∈ l, ∀ t ∈ p._terms.val, Q (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        RawCov base overlaps Q → RawCov base r.2.2 Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQt self nr overlaps r h hc
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact hc
  | cons x rest ih =>
    intro iter hiter hQt self nr overlaps r h hc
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
    have hC1 : RawCov base ov1 Q :=
      transitionLoop0Loop0Loop0_raw self output_state base Q hQout
        x._terms.val it2 (by
          rw [hit2]
          exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
            (AutomataBuilder.CompileTapesCombos.deref_val _))
        (fun t ht => hQt x List.mem_cons_self t ht)
        false overlaps (self1, ov1, ou) h4 hc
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
    · next hb =>
      obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      exact ih it1 helems (fun p hp t ht => hQt p (List.mem_cons_of_mem _ hp) t ht)
        self1 nr1 ov1 r h15 hC1
    · exact ih it1 helems (fun p hp t ht => hQt p (List.mem_cons_of_mem _ hp) t ht)
        self1 nr ov1 r h5' hC1

/-! ### the `states_written` loop, and the answer -/

/-- **The `states_written` loop keeps `RawCov`**: it walks the map's entries, handing each
`(output_state, writing_products)` pair to the per-product loop. -/
theorem transitionLoop0_raw (ismap : ProdMap) (base : TO) (Q : MTState → Prop) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      (∀ e ∈ l, Q e.1) →
      (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val, Q (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        RawCov base overlaps Q → RawCov base r.2 Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQe hQt self nr overlaps r h hc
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
    exact hc
  | cons kv rest ih =>
    intro iter hiter hQe hQt self nr overlaps r h hc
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
    have hC1 : RawCov base ov1 Q :=
      transitionLoop0Loop0_raw ismap st base Q (hQe (st, ps) List.mem_cons_self)
        ps.elems it2 (by rw [hit2])
        (fun p hp t ht => hQt (st, ps) List.mem_cons_self p hp t ht)
        self nr overlaps (self1, nr1, ov1) h4 hc
    exact ih { entries := rest } rfl (fun e he => hQe e (List.mem_cons_of_mem _ he))
      (fun e he p hp t ht => hQt e (List.mem_cons_of_mem _ he) p hp t ht)
      self1 nr1 ov1 r h5 hC1


/-- **The insertion phase, backwards**: a raw member of `transition_overlaps_loop0`'s output is one
of its input's, or is a **state the round may create** (`RoundState l` — a `states_written` key or a
product's term state).  The insertion is the *only* place a round adds a raw row member
(`propagate_overlap`'s `insert_direct_overlap` of its two endpoints). -/
theorem rawMember_transitionLoop0_rev (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
          nr overlaps = Result.ok r →
      ∀ s : MTState,
        RawMember r.2 s → RawMember overlaps s ∨
          RoundState l s := by
  intro l iter hiter self nr overlaps r h s hs
  rcases transitionLoop0_raw ismap overlaps (RoundState l) l iter hiter
    (fun e he => Or.inl ⟨e, he, rfl⟩)
    (fun e he p hp t ht => Or.inr ⟨e, he, p, hp, t, ht, rfl⟩)
    self nr overlaps r h (fun z hz => Or.inl hz) s hs with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
/-! ## §7 The round reverse -/

theorem rawMember_round_rev (self : MTB) (st : TOFSMState) (verbose : Bool)
    (sw : SWMap) (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ s : MTState, RawMember tof.tape_overlaps s →
      RawMember st.tape_overlaps s ∨ RoundState sw.entries s := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  -- `prev_overlaps` is the state's stored relation, the clone is the identity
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
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := by
    rw [hswv] at h20
    exact (Result.ok_injective h20).symm
  rw [hiter0] at h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } : MTSetIter) :=
    (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ⟨ov3, nrip1, v1, as_⟩ := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by
    simpa using (Result.ok_injective h33).symm
  rw [htof', htof]
  intro s hm
  -- `apply_whitelist`, then the deletions, then the insertion phase
  have h1' : RawMember ov2 s :=
    rawMember_apply_whitelist_rev ov2 val.whitelist_overlaps verbose ov3 h30 s hm
  have h2' : RawMember ov1 s :=
    rawMember_transitionLoop1_rev val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems }) rfl ov1 ov2 h26 s h1'
  rcases rawMember_transitionLoop0_rev istm sw.entries ({ entries := sw.entries }) rfl self nrip0
    ov (nrip1, ov1) h22 s h2' with h3' | h3'
  · exact Or.inl (by rw [← hov]; exact h3')
  · exact Or.inr h3'

end AutomataBuilder.OverlapRawInsertionSpecs
