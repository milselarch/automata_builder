/-
Which **sources** an insertion can create (the first leaf of a "new endpoints" specification).

The keep side is finished (`OffZeroAccKeepClosedSpecs`), and its last residue is
`OffZeroAccNewPairsInsSpecs.NewPairsIns`: a cross-tape pair of the round's *insertion phase*'s
output with an endpoint the round's input does not contain is an offset-`0` triple of that output.
Nothing in the tree says *which* states the insertion phase can add, so there is no way to case the
pair — the "a new endpoint is a state the round writes" reading of ho‑59/ho‑66 is unproved.

This module starts that specification at the bottom: the only primitive that puts a triple into the
relation is `TapeOverlaps::insert_direct_overlap`, and it writes at most the two slots
`(source, off)` and `(target, -. off)`.  So a triple of its output whose source is neither `source`
nor `target` is a triple of its input:

| lemma | content |
|---|---|
| `validate_triple_source` | `validate_mutual_overlaps_for` touches only `(source, ·)`, so a triple of another source survives |
| `insertDirect_triple_source` | **`insert_direct_overlap`'s triples**: old, or sourced at `source`/`target` |
| `insertDirect_stateMem` | the `StateMem` form: a state occurring in the output either occurred in the input, or is one of the two inserted states |


### The rest of the specification: where it now is

The round calls `propagate_overlap` (`insert_overlaps_for source target off` twice + the two
validations), and `insert_overlaps_for` chains: for each offset `k` of `target`'s row and each `z`
in that slot, it inserts `(source, z, off + k)` and `(z, source, -. off)` — so its new sources are
`source`, `target`, and the *entries* of `target`'s row (which is what makes a new state a row at
all: `insert_direct_overlap z source …` creates `z`'s row).  The bookkeeping is not the value layer's
`Triple` form but a *membership in the set a `touch` handed out*, and `target`'s row may grow during
the loop (`insert_direct_overlap z source …` writes `z`'s row, and when `z = target` it writes
`target`'s row at `-. off`, an offset the loop may still visit) — but only by adding `source`.  So
the intended statement is

    Triple r s x o →
      Triple self s x o ∨ s = source ∨ s = target ∨ ∃ z k, Triple self target z k ∧ s = z

and it is the same induction as `TapeOverlapsTripleInsertSpecs`'s monotonicity lemmas
(`insertOverlapsFor`, four loop levels) with the row-`k` set carried through.  Session 68 proved
it, and its round-level twin:

* `TapeOverlapsTripleSourceLoopSpecs.insertOverlapsFor_cov` / `propagate_overlap_cov` — this
  statement for `insert_overlaps_for` (whose `(some, some)` window only reaches the loop levels
  `loop0`/`loop0_loop3`, exactly as for the monotonicity lemma) and for `propagate_overlap`
  (whose second call walks `source`'s row, hence `Allowed2`);
* `TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_source` — the same through the round's three
  loops: a triple of `transition_overlaps_loop0`'s output whose source is new is sourced at a
  state the round writes, or at an entry of one of those states' rows in the round's input.

So `NewPairsIns`'s "new endpoint" now reads "a state the round writes, or a state the input's
relation already mentions", which is the form the product layer can attack.  Both halves of the
consuming statement exist as well:

* the **state-occurrence** (`StateMem`) form — `transitionLoop0_stateMem` — since `NewPairsIns`
  asks about a state that may occur **only as a target**;
* the **target** direction — `TgtCov` in `TapeOverlapsTripleSourceLoopSpecs` ("every target of a
  triple of the output is old, or an allowed state") and `transitionLoop0_target` at the round
  level, which is the dual of `Cov2` and comes from the same lemma (`insertDirect_triple_new`: an
  insertion's new triples are `(a, b, ·)` and `(b, a, ·)`, so its new targets are its own two
  states).

`OffZeroAccNewPairsInsCasesSpecs` then splits `NewPairsIns` itself into its two classes (one endpoint
old against one new; both endpoints new).
-/
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.OverlapKeyLoopSpecs
import AutomataBuilder.OffZeroAccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple slot triple_slot_iff touch_triple_slot_iff touchBack_slot_self
   touchBack_triple_idem touchBack_triple_other_state_iff touchBack_triple_other_off_iff
   touchBack_triple validate_triple touchState_triple_idem)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.OffZeroAccSpecs (StateMem)

namespace AutomataBuilder.TapeOverlapsTripleSourceSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 `validate_mutual_overlaps_for` only writes the validating state's own row -/

/-- **`validate_mutual_overlaps_for` creates no source other than the state it validates**: its
`touch self st 0#i64` write-back writes the slot it read back into the same slot, so every slot of
another row is untouched, and `touchBack_triple_idem` keeps the slot it does write. -/
theorem validate_triple_source (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple self' s x o → Triple self s x o ∨ s = st := by
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bs, tb⟩ := v1
  obtain ⟨it, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨b, c⟩ := v2
  have h6' : (if b = true then Result.ok (tb bs) else _) = Result.ok self' := h6
  intro ht
  split at h6'
  · next hb =>
    rw [← Result.ok_injective h6'] at ht
    by_cases hs : s = st
    · exact Or.inr hs
    · exact Or.inl ((touchBack_triple_other_state_iff self st s 0#i64 bs tb h1 bs x o
        (by
          have hne : mtStateBEq s st = false := by
            cases h' : mtStateBEq s st with
            | false => rfl
            | true => exact absurd ((mtStateBEq_iff s st).mp h') hs
          exact hne)).mp ht)
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §2 `insert_direct_overlap` writes at most two slots

The non-mutex branch touches `(source, off)` and `(target, -. off)` (both write-backs are the
identity on triples), inserts into both slots (a `touch`-write-back of `BTreeSet::insert`'s result,
which can only change the *targets* of those two slots, never a third slot), and validates; the
mutex branch returns the input.  So the *sources* of the output are the sources of the input plus the
two inserted states. -/

/-- **`insert_direct_overlap`'s triples: old, or sourced at `src`/`tgt`.** -/
theorem insertDirect_triple_source (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple r.2 s x o → Triple self s x o ∨ s = src ∨ s = tgt := by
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
    -- the third write-back targets `(src, off)`: a *different* source's slot is untouched
    have hstep3 :
        Triple (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet)) s x o →
          Triple (tbT bsT) s x o ∨ s = src := by
      intro h3
      by_cases hs : s = src
      · exact Or.inr hs
      · have hne : mtStateBEq s src = false := by
          cases h' : mtStateBEq s src with
          | false => rfl
          | true => exact absurd ((mtStateBEq_iff s src).mp h') hs
        exact Or.inl ((touchBack_triple_other_state_iff (tbT bsT) src s off bsS tbS h4
          (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) x o hne).mp h3)
    -- and back through the two idempotent write-backs
    have hidem : Triple (tbT bsT) s x o → Triple self s x o := by
      intro h4'
      exact (touchBack_triple_idem self src off bs1 tb1 h1 s x o).mp
        ((touchBack_triple_idem (tb1 bs1) tgt i bsT tbT h3 s x o).mp h4')
    cases b1 with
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
      rw [hb6] at h6
      rw [hb8] at h8
      intro ht
      rw [hr2'] at ht
      rcases validate_triple_source (tb7 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet))
        src self' h8 s x o ht with hold | hsr
      · -- the fourth write-back targets `(tgt, i)`, so a different source's slot is untouched
        by_cases hst : s = tgt
        · exact Or.inr (Or.inr hst)
        · have hne : mtStateBEq s tgt = false := by
            cases h' : mtStateBEq s tgt with
            | false => rfl
            | true => exact absurd ((mtStateBEq_iff s tgt).mp h') hst
          have hback :
              Triple (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet)) s x o :=
            (touchBack_triple_other_state_iff
              (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet)) tgt s i bs7 tb7 h6
              (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) x o hne).mp hold
          rcases hstep3 hback with hold' | hsr'
          · exact Or.inl (hidem hold')
          · exact Or.inr (Or.inl hsr')
      · exact Or.inr (Or.inl hsr)
    | false =>
      have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
      have hr2' : r.2 = tbS bs6 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      intro ht
      rw [hr2', hb6] at ht
      rcases hstep3 ht with hold | hsr
      · exact Or.inl (hidem hold)
      · exact Or.inr (Or.inl hsr)

/-- **`insert_direct_overlap`'s new states**: a state occurring in the output's relation either
occurred in the input's, or is the insertion's source or target. -/
theorem insertDirect_stateMem (self : TO) (src tgt : MTState) (off : Std.I64) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (s : MTState) :
    StateMem r.2 s → StateMem self s ∨ s = src ∨ s = tgt := by
  rintro ⟨x, o, ht⟩
  rcases insertDirect_triple_source self src tgt off r hr s x o ht with h | h | h
  · exact Or.inl ⟨x, o, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end AutomataBuilder.TapeOverlapsTripleSourceSpecs
