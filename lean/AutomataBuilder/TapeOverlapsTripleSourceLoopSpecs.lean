/-
The **sources** an insertion can create, at the loop level (the "new endpoints" specification of
`TapeOverlapsTripleSourceSpecs`, filled in).

`OffZeroAccNewPairsInsSpecs.NewPairsIns` — the keep side's last semantic residue — asks which
states the round's *insertion phase* can add to the relation, and `TapeOverlapsTripleSourceSpecs`
supplied the bottom of that answer (`insert_direct_overlap` creates at most its own two states).
This module carries it through the loops, which is where the loop's *members* enter as sources:

| lemma | content |
|---|---|
| `touchBack_triple_grow` | one write-back whose set grew by one element adds exactly one triple |
| `insertDirect_triple_new` | **`insert_direct_overlap` adds exactly its own two triples** |
| `Cov` / `Cov2` / `RowCov` / `TgtCov` (§1) | the three loop invariants: "old, or an allowed source" (`Cov2`), "the row the loop walks holds only old-or-allowed targets" (`RowCov`), and "old, or an allowed **target**" (`TgtCov`) |
| `Cov_insert`, `Cov_touchBack`, `Cov_validate` (§2) | the invariants through one body step |
| `insertOverlapsForLoop3_cov` (§3) | the snapshot loop (the levels `loop0_loop0`…`loop0_loop3` are the same induction; `(some, some)` only reaches `loop0_loop3`, exactly as for the monotonicity lemma) |
| `insertOverlapsForLoop0_some_cov` (§4) | the offset loop: the snapshot's members are `Q` because its *row* was (`Cov`'s second component) |
| `insertOverlapsFor_cov_gen` (§5) | the function level, for an abstract `Q` |
| `insertOverlapsFor_cov` / `propagate_overlap_cov` (§5) | **the answer**: a triple of `insert_overlaps_for`'s output whose source is new is sourced at `source`, at `target`, or at an entry of the *input's* `target` row; `propagate_overlap`'s two calls make the same statement with both rows |

### Why the second component of `Cov` is unavoidable

The loop reads its members from the *current* target row and re-inserts them as sources
(`insert_direct_overlap z source …`, and, when `z = target`, `target`'s row at `-. off` — an offset
the loop may still visit).  So "every triple is old or has an allowed source" does not survive a
step whose inserted pair is `(source, z)` unless `z` itself is known to be allowed, and `z` is only
known to be allowed through *where it came from*: the row's slot.  Stating the row invariant
separately (`Cov`'s second component, over the row the loop walks) is what lets §4 discharge the
snapshot's membership hypothesis (`∀ z ∈ iter2.val, Q z`); the *source* invariant alone would only
say that the row's triples have an allowed **source**, which is the trivial `s = tgt` branch.

### Why the third component (`TgtCov`) is separate from the first

The row component constrains the triples of a *fixed* row (`rowp`); `TgtCov` constrains the
**target** of *any* triple of the relation, which is the dual of `Cov2` and what the
state-occurrence (`StateMem`) form needs for a state the output mentions as a *target*
(`TapeOverlapsTripleSourceSpecs`'s header calls this the missing half).  It is *not* derivable from
`Cov2` + `RowCov`: a triple the loop leaves alone keeps its target, so the target side has to be
carried — but it is carried by the same one lemma, `insertDirect_triple_new`'s second disjunct: an
insertion's new targets are its own two states.  `Cov_insert` is the only step that is not a
`Cov_iff` (`TgtCov`'s `touchBack`/`touch_state`/`validate` steps are its `Cov2` steps verbatim,
since those steps change no triple at all).
-/
import AutomataBuilder.TapeOverlapsTripleSourceSpecs
import AutomataBuilder.TapeOverlapsTripleLoopSpecs
import AutomataBuilder.OverlapInsertGoodSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_cons vecIter_next_nil)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple triple_slot_iff slot touch_triple_slot_iff touchBack_triple touchBack_slot_self
   touchBack_triple_idem touchBack_triple_self_iff touchBack_triple_other_state_iff
   touchBack_triple_other_off_iff validate_triple touchState_triple_idem
   insert_direct_overlap_triple_preserve)
open AutomataBuilder.TapeOverlapsTripleSourceSpecs (insertDirect_triple_source)
open AutomataBuilder.WhitelistContentSpecs (mem_setInsertBy_iff)
open AutomataBuilder.TapeOverlapsTripleLoopSpecs
  (snapshot_collect closure1_call_mut triple_offset_congr body_parts)

namespace AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev IVi := alloc.vec.into_iter.IntoIter Std.I64
abbrev MTSetIterInst :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState
abbrev C1Inst :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState

/-! ## §0 One write-back that grew a slot by one element -/

/-- **A write-back whose set grew by the single element `yv`** adds exactly the triple
`(st, yv, off)`: every other triple is a triple of the input.  (The `↔` forms of §1 of
`TapeOverlapsTripleInsertSpecs` give the two cases; `hsub` is the set-level growth.) -/
theorem touchBack_triple_grow (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (ys : MTSSet) (yv : MTState)
    (hsub : ∀ x : MTState, x ∈ ys.elems → x ∈ bs.elems ∨ x = yv)
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple (tb ys) s x o → Triple self s x o ∨ (s = st ∧ x = yv) := by
  intro ht
  by_cases hs : s = st
  · subst s
    by_cases ho : o = off
    · subst o
      have hx : x ∈ ys.elems := (touchBack_triple_self_iff self st off bs tb h ys x).mp ht
      rcases hsub x hx with hx' | hx'
      · exact Or.inl ((touch_triple_slot_iff self st off bs tb h x).mpr hx')
      · exact Or.inr ⟨rfl, hx'⟩
    · have ho' : eqI64 o off = false := by
        cases h' : eqI64 o off with
        | false => rfl
        | true => exact absurd ((eqI64_iff o off).mp h') ho
      exact Or.inl ((touchBack_triple_other_off_iff self st off bs tb h ys x o ho').mp ht)
  · have hne : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd ((mtStateBEq_iff s st).mp h') hs
    exact Or.inl ((touchBack_triple_other_state_iff self st s off bs tb h ys x o hne).mp ht)

/-- **`insert_direct_overlap` adds exactly its own two triples.**  It touches and writes back
twice (no change), then writes `bs ∪ {tgt}` into `(src, off)` and `bs' ∪ {src}` into
`(tgt, -. off)`; the two set inserts are the only growth, and each adds one element.  So a triple of
the output that is not a triple of the input has target `tgt` (if sourced at `src`) or target `src`
(if sourced at `tgt`). -/
theorem insertDirect_triple_new (self : TO) (src tgt : MTState) (off : Std.I64) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple r.2 s x o → Triple self s x o ∨ (s = src ∧ x = tgt) ∨ (s = tgt ∧ x = src) := by
  obtain ⟨b, hmt⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  cases b with
  | true =>
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
    rw [hmt] at hr
    simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq] at hr
    have hself : self = r.2 := congrArg Prod.snd hr
    intro ht
    exact Or.inl (hself ▸ ht)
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
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bsS tgt] at h5
    have hb6 : bs6 = (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h5)).symm
    -- the two `touch`-and-write-back steps are the identity, so `tbT bsT` has `self`'s triples
    have e1 : ∀ (s : MTState) (x : MTState) (o : Std.I64),
        Triple (tb1 bs1) s x o ↔ Triple self s x o :=
      fun s x o => touchBack_triple_idem self src off bs1 tb1 h1 s x o
    have e2 : ∀ (s : MTState) (x : MTState) (o : Std.I64),
        Triple (tbT bsT) s x o ↔ Triple self s x o :=
      fun s x o => (touchBack_triple_idem (tb1 bs1) tgt i bsT tbT h3 s x o).trans (e1 s x o)
    -- the first set insert: `(src, off)` gains `tgt`
    have grow1 : ∀ (s : MTState) (x : MTState) (o : Std.I64),
        Triple (tbS bs6) s x o → Triple self s x o ∨ (s = src ∧ x = tgt) := by
      intro s x o ht
      rcases touchBack_triple_grow (tbT bsT) src off bsS tbS h4 bs6 tgt
        (by
          rw [hb6]
          intro y hy
          rcases (mem_setInsertBy_iff mtStateBEq mtStateBEq_iff tgt y bsS.elems).mp hy with he | hm
          · exact Or.inr he
          · exact Or.inl hm)
        s x o ht with hold | hnew
      · exact Or.inl ((e2 s x o).mp hold)
      · exact Or.inr hnew
    cases b1 with
    | false =>
      have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
      have hr2' : r.2 = tbS bs6 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      intro ht
      rw [hr2'] at ht
      rcases grow1 s x o ht with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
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
      rw [hr2']
      intro ht
      -- the validation writes back the set it read, so it neither adds nor loses a triple
      have ht' : Triple (tb7 bs8) s x o :=
        (AutomataBuilder.OverlapInsertGoodSpecs.validate_triple_iff (tb7 bs8) src self' h8 s x o).mp
          ht
      -- the second set insert: `(tgt, i)` gains `src`
      rcases touchBack_triple_grow (tbS bs6) tgt i bs7 tb7 h6 bs8 src
        (by
          rw [hb8]
          intro y hy
          rcases (mem_setInsertBy_iff mtStateBEq mtStateBEq_iff src y bs7.elems).mp hy with he | hm
          · exact Or.inr he
          · exact Or.inl hm)
        s x o ht' with hold | ⟨hs, hx⟩
      · rcases grow1 s x o hold with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨hs, hx⟩)

/-! ## §1 The loop invariants -/

/-- **The states an insertion may create**: the pair being inserted, or an entry of `tgt`'s row in
the relation the insertion started from. -/
def Allowed (base : TO) (src tgt : MTState) (s : MTState) : Prop :=
  s = src ∨ s = tgt ∨ ∃ k : Std.I64, Triple base tgt s k

/-- Both `propagate_overlap` calls' shape: `source`, `target`, and the entries of *either* row
(the first call walks `target`'s row, the second `source`'s). -/
def Allowed2 (base : TO) (src tgt : MTState) (s : MTState) : Prop :=
  s = src ∨ s = tgt ∨ (∃ k : Std.I64, Triple base src s k) ∨
    ∃ k : Std.I64, Triple base tgt s k

/-- The rows `propagate_overlap`'s two calls walk. -/
def R2 (src tgt : MTState) (s : MTState) : Prop :=
  s = tgt ∨ s = src

/-- Every triple of `cur` is a triple of `base`, or has an `Allowed` source. -/
def Cov2 (base cur : TO) (Q : MTState → Prop) : Prop :=
  ∀ s x o, Triple cur s x o → Triple base s x o ∨ Q s

/-- The rows a loop has walked so far: a triple in one of them is old, or its *target* is `Q`.
This is the part that carries the entries the loop re-inserts as sources (module header). -/
def RowCov (base cur : TO) (rowp : MTState → Prop) (Q : MTState → Prop) : Prop :=
  ∀ row, rowp row → ∀ z k, Triple cur row z k → Triple base row z k ∨ Q z

/-- The dual of `Cov2`: every triple of `cur` is a triple of `base`, or has an `Allowed` **target**.
This is what the `StateMem` form of the answer needs for a state the output mentions as a *target*
(`TapeOverlapsTripleSourceSpecs`'s header calls this the missing half). -/
def TgtCov (base cur : TO) (Q : MTState → Prop) : Prop :=
  ∀ s x o, Triple cur s x o → Triple base s x o ∨ Q x

/-- All three components. -/
def Cov (base cur : TO) (rowp : MTState → Prop) (Q : MTState → Prop) : Prop :=
  Cov2 base cur Q ∧ RowCov base cur rowp Q ∧ TgtCov base cur Q

theorem Cov2_mono {base cur cur' : TO} {Q : MTState → Prop}
    (hmono : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : Cov2 base cur Q) :
    Cov2 base cur' Q :=
  fun s x o ht => h s x o (hmono s x o ht)

theorem RowCov_mono {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hmono : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : RowCov base cur rows Q) :
    RowCov base cur' rows Q :=
  fun row hrow z k ht => h row hrow z k (hmono row z k ht)

theorem TgtCov_mono {base cur cur' : TO} {Q : MTState → Prop}
    (hmono : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : TgtCov base cur Q) :
    TgtCov base cur' Q :=
  fun s x o ht => h s x o (hmono s x o ht)

theorem Cov_mono {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hmono : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : Cov base cur rowp Q) :
    Cov base cur' rowp Q :=
  ⟨Cov2_mono hmono h.1, fun row hrow z k ht => h.2.1 row hrow z k (hmono row z k ht),
    TgtCov_mono hmono h.2.2⟩

/-- The invariants depend on the relation only through its triples. -/
theorem Cov_iff {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (ht : ∀ s x o, Triple cur' s x o ↔ Triple cur s x o) (h : Cov base cur rowp Q) :
    Cov base cur' rowp Q :=
  Cov_mono (fun s x o hs => (ht s x o).mp hs) h

/-! ## §2 The invariants through one body step -/

/-- A `touch`-and-write-back step changes nothing. -/
theorem Cov_touchBack {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop} {st : MTState}
    {off : Std.I64} {bs : MTSSet} {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hc : Cov base self rowp Q) : Cov base (tb bs) rowp Q :=
  Cov_iff (fun s x o => touchBack_triple_idem self st off bs tb h s x o) hc

/-- A `touch_state`-and-write-back step changes nothing either. -/
theorem Cov_touchState {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop} {st : MTState}
    {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (hc : Cov base self rowp Q) : Cov base (back bm) rowp Q :=
  Cov_iff (fun s x o => touchState_triple_idem self st bm back h s x o) hc

/-- `validate_mutual_overlaps_for` changes no triple. -/
theorem Cov_validate {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop} {st : MTState}
    {self' : TO}
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st = Result.ok self')
    (hc : Cov base self rowp Q) : Cov base self' rowp Q :=
  Cov_mono (fun s x o ht =>
    (AutomataBuilder.OverlapInsertGoodSpecs.validate_triple_iff self st self' h s x o).mp ht) hc

/-- One `insert_direct_overlap` step keeps all three invariants, provided the two inserted states
are `Q` (`insertDirect_triple_source` for the source half, `insertDirect_triple_new` for the row and
target halves — the insertion's new triples are `(a, b, ·)` and `(b, a, ·)`, whose targets are `b`
and `a`). -/
theorem Cov_insert {base cur : TO} {rowp : MTState → Prop} {Q : MTState → Prop} {a b : MTState}
    {off : Std.I64} {r : Bool × TO}
    (hc : Cov base cur rowp Q) (ha : Q a) (hb : Q b)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap cur a b off = Result.ok r) :
    Cov base r.2 rowp Q := by
  refine ⟨fun s x o ht => ?_, fun row hrow z k ht => ?_, fun s x o ht => ?_⟩
  · rcases insertDirect_triple_source cur a b off r hr s x o ht with hold | rfl | rfl
    · exact hc.1 s x o hold
    · exact Or.inr ha
    · exact Or.inr hb
  · rcases insertDirect_triple_new cur a b off r hr row z k ht with hold | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.2.1 row hrow z k hold
    · exact Or.inr hb
    · exact Or.inr ha
  · rcases insertDirect_triple_new cur a b off r hr s x o ht with hold | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.2.2 s x o hold
    · exact Or.inr hb
    · exact Or.inr ha

/-! ## §3 The snapshot loop -/

/-- **The snapshot loop keeps both invariants.**  Each iteration either writes its set back (no
change) or inserts the pair `(source, member)`; the source is `Q` by hypothesis and the member by
the list hypothesis, which is all `Cov_insert` needs. -/
theorem insertOverlapsForLoop3_cov (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (scs1 : Std.U32) (sso : Std.I64) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → (∀ z ∈ l, Q z) → Q ⟨i, scs⟩ →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
          scs1 oi sso = Result.ok r →
        Cov base self rowp Q → Cov base r.1 rowp Q := by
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
    have hc1 : Cov base (tb bs) rowp Q := Cov_touchBack h1 hc
    have hQtail : ∀ z ∈ tl, Q z := fun z hz => hQl z (List.mem_cons_of_mem _ hz)
    have hQy : Q y := hQl y List.mem_cons_self
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval hQtail hQsrc oi (tb bs) r h3 hc1
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      obtain ⟨hself1, hiter2, htgt1, hme_eq⟩ := body_parts (y := y) h4'
      have hc1' : Cov base self1 rowp Q := by rw [hself1]; exact hc1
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
        have hc2 : Cov base self2 rowp Q :=
          Cov_insert hc1' hQsrc (by rw [htgt1]; exact hQy) h6
        have hc3 : Cov base (tb1 bs1) rowp Q := Cov_touchBack h8 hc2
        have hc4 : Cov base self4 rowp Q :=
          Cov_insert hc3 (by rw [htgt1]; exact hQy) hQsrc h16
        have hc5 : Cov base self5 rowp Q := Cov_validate h18 hc4
        exact ih iter2 hiter2' hQtail hQsrc ((oi || b1) || b3) self5 r h19' hc5


/-! ## §4 The offset loop -/

/-- **The offset loop.**  It hands `target`'s slot at every window offset to the snapshot loop of
§3; the slot's members are `Q` because `target`'s row was — exactly `Cov`'s second component, and
the reason the invariant carries the row at all. -/
theorem insertOverlapsForLoop0_some_cov (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) (base : TO) (rowp : MTState → Prop)
    (Q : MTState → Prop) (hQsrc : Q ⟨i, scs⟩) (hQtgt : Q tgt) (htgt : rowp tgt)
    (hrow : ∀ z k, Triple base tgt z k → Q z) :
    ∀ (l : List Std.I64), ∀ (iter : IVi), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        Cov base self rowp Q → Cov base r.1 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hc
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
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
          exact snapshot_collect bs1 () prev h9
        have hiter2val : iter2.val = bs1.elems := by
          rw [show iter2 = prev from (Result.ok_injective (h11 :
            alloc.vec.IntoIteratorVec.into_iter prev = Result.ok iter2)).symm]
          exact hprev
        have hCto : Cov base (tb1 bs1) rowp Q := Cov_touchBack h3 (Cov_touchBack h1 hc)
        -- the slot's members are `Q`: they were `target`'s row
        have hQl : ∀ z ∈ iter2.val, Q z := by
          intro z hz
          have hz1 : z ∈ bs1.elems := by rw [← hiter2val]; exact hz
          have ht1 : Triple (tb1 bs1) tgt z x :=
            (touchBack_triple_self_iff (tb bs) tgt x bs1 tb1 h3 bs1 z).mpr hz1
          rcases hCto.2.1 tgt htgt z x ht1 with h' | h'
          · exact hrow z x h'
          · exact h'
        have hC2 : Cov base self2 rowp Q :=
          insertOverlapsForLoop3_cov i scs off scs1 sso base rowp Q iter2.val iter2 rfl hQl hQsrc
            oi (tb1 bs1) (self2, oi1) h13 hCto
        exact ih it1 hval oi1 self2 r h14 hC2

/-! ## §5 `insert_overlaps_for` and `propagate_overlap` -/

/-- **The function level, for an abstract `Q`.**  `hrow` is what a caller has to know about the row
`tgt` of the *input*; the rest is bookkeeping (two `touch_state`s, the offset loop, the direct
insert of the non-mutex branch, two validations). -/
theorem insertOverlapsFor_cov_gen (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQsrc : Q src) (hQtgt : Q tgt) (htgt : rowp tgt)
    (hrow : ∀ z k, Triple base tgt z k → Q z)
    (hc : Cov base self rowp Q)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r) :
    Cov base r.2 rowp Q := by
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
  have hc0 : Cov base self rowp Q := hc
  have hc2 : Cov base (tsb1 bm1) rowp Q := Cov_touchState h3 (Cov_touchState h1 hc0)
  -- the loop's own source state `⟨tape_no, tape_cell_state⟩` is `src`
  have hQsrc' : Q (⟨src.tape_no, src.tape_cell_state⟩ : MTState) := hQsrc
  have hc3 : Cov base self2 rowp Q :=
    insertOverlapsForLoop0_some_cov src.tape_no src.tape_cell_state off tgt mn mx
      src.tape_cell_state base rowp Q hQsrc' hQtgt htgt hrow itr.val itr rfl false (tsb1 bm1)
      (self2, oi) h13 hc2
  have hc4 : Cov base self3 rowp Q := by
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
      exact Cov_validate h25 (Cov_insert hc3 hQsrc hQtgt h23)
  exact Cov_validate h19 hc4

/-- **`insert_overlaps_for`'s new sources.**  A triple of the output whose source is neither
`source` nor `target` is sourced at an entry of the *input's* `target` row — the answer
`NewPairsIns` needs for the insertion phase's "new endpoint". -/
theorem insertOverlapsFor_cov (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple r.2 s x o) :
    Triple self s x o ∨ s = src ∨ s = tgt ∨ ∃ k : Std.I64, Triple self tgt s k := by
  have hgen := (insertOverlapsFor_cov_gen self src tgt off mn mx r self
    (fun u => u = tgt)
    (Allowed self src tgt) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (fun z k hz => Or.inr (Or.inr ⟨k, hz⟩))
    ⟨fun s x o hs => Or.inl hs, (fun row hrow z k hz => Or.inl hz),
      fun s x o hs => Or.inl hs⟩ h).1 s x o ht
  rcases hgen with h' | h'
  · exact Or.inl h'
  · unfold Allowed at h'
    rcases h' with h' | h' | ⟨k, h'⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr ⟨k, h'⟩))

/-- **`propagate_overlap`'s new sources.**  Its two `insert_overlaps_for` calls walk `target`'s row
and then `source`'s, so the created states are the two endpoints or entries of *either* input row;
`Allowed2` is that set, and `Cov`'s row component is what carries the first call's new `source`-row
entries into the second call's `hrow`. -/
theorem propagate_overlap_cov (self : TO) (src tgt : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple r.2 s x o) :
    Triple self s x o ∨ s = src ∨ s = tgt ∨
      (∃ k : Std.I64, Triple self src s k) ∨ ∃ k : Std.I64, Triple self tgt s k := by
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
  rw [hr] at ht
  -- the first call: the two rows are the call's own endpoints, and both are `Allowed2`
  have hC1 : Cov self self1 (R2 src tgt) (Allowed2 self src tgt) :=
    insertOverlapsFor_cov_gen self src tgt off lo hi (su, self1) self (R2 src tgt)
      (Allowed2 self src tgt) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
      (fun z k hz => Or.inr (Or.inr (Or.inr ⟨k, hz⟩)))
      ⟨(fun s x o hs => Or.inl hs), (fun row hrow z k hz => Or.inr (by
        rcases hrow with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨k, hz⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨k, hz⟩)))),
        (fun s x o hs => Or.inl hs)⟩ h1
  have hC2 : Cov self self2 (R2 src tgt) (Allowed2 self src tgt) := Cov_validate h3 hC1
  -- the second call walks `src`'s row, whose entries the first call's row component covers
  have hC3 : Cov self self3 (R2 src tgt) (Allowed2 self src tgt) :=
    insertOverlapsFor_cov_gen self2 tgt src i lo hi (tu, self3) self (R2 src tgt)
      (Allowed2 self src tgt) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr rfl)
      (fun z k hz => Or.inr (Or.inr (Or.inl ⟨k, hz⟩)))
      hC2 h9
  have hC4 : Cov self self4 (R2 src tgt) (Allowed2 self src tgt) := Cov_validate h11 hC3
  rcases hC4.1 s x o ht with h' | h'
  · exact Or.inl h'
  · unfold Allowed2 at h'
    rcases h' with h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · obtain ⟨k, hk⟩ := h'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk⟩)))
    · obtain ⟨k, hk⟩ := h'
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk⟩)))

/-- **`propagate_overlap` for an abstract `Q` and a fixed base**: the same statement as
`propagate_overlap_cov`, but relative to a relation the call may only *grow* — which is what the
round's loops need, since each of them feeds the next iteration's map in. -/
theorem propagate_overlap_cov_gen (self : TO) (src tgt : MTState) (off lo hi : Std.I64)
    (r : Bool × TO) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQsrc : Q src) (hQtgt : Q tgt) (hsrc : rowp src) (htgt : rowp tgt)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z)
    (hc : Cov base self rowp Q)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r) :
    Cov base r.2 rowp Q := by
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
  -- the first call walks `target`'s row, the second `source`'s
  have hC1 : Cov base self1 rowp Q :=
    insertOverlapsFor_cov_gen self src tgt off lo hi (su, self1) base rowp Q hQsrc hQtgt htgt
      (hrow tgt htgt) hc h1
  have hC2 : Cov base self2 rowp Q := Cov_validate h3 hC1
  have hC3 : Cov base self3 rowp Q :=
    insertOverlapsFor_cov_gen self2 tgt src i lo hi (tu, self3) base rowp Q hQtgt hQsrc hsrc
      (hrow src hsrc) hC2 h9
  have hC4 : Cov base self4 rowp Q := Cov_validate h11 hC3
  rw [hr]
  exact hC4

end AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs
