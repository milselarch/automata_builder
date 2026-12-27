/-
**The round's coverage residue, split**: `RoundCov` (`OverlapCovFixpointSpecs`) minus its two
provable halves.

`RoundCov` says every state the round *may create* (`AllowedRound`, the states the round's products
write and the entries of their rows) and every state it deletes (`disappeared_states`) is a write of
the query's table `pw`.  `AllowedRound`'s two disjuncts are about two very different things, and
`OverlapWrittenReverseSpecs` now tells them apart:

* the states of the round's `states_written` map are the **keys** of that map
  (`determine_state_written_keys`), i.e. `⟨tape_no, cell⟩` pairs out of the write tables the
  analysis' `ProductWritesMap` answers.  That is a statement about the *map*, not about the round:
  `MapAnswersCovered pw st.product_writes_map`, and it is the only residue left here;
* the **members** of those keys' sets are the products the insertion phase walks, and
  `writtenMemberMentioned` says every term state of such a product is `Mentioned` by the *input*
  relation — so `CovR` of the input (the fixpoint's own invariant, `hin` below) covers them.  No
  residue;
* and `AllowedRound`'s second disjunct (an entry of a `RoundState`'s row) is a `RawMember` of the
  input relation (`rawMember_of_triple`, the triple the disjunct carries) — again `hin`.

| item | content |
|---|---|
| `RoundDis` (§1) | **the `disappeared_states` half**, kept as a residue (it is about `create_optimizations`' deletions: a deleted state is a key of the input relation, so `hin` would cover it — given `AllStates = keys of tape_overlaps`, an invariant of the FSM states this module does not carry) |
| **`covR_round_map`** (§2) | **the round's step**: `CovR` + `Wf` + `MapAnswersCovered pw st.product_writes_map` in, `CovR` out (with `RoundDis` and `RoundRaw`) |

Two things this module deliberately does *not* do, in the order they block the fixpoint:

1. **`RoundCov` cannot be rebuilt from (`MapAnswersCovered`, `RoundDis`)** — its `AllowedRound` half
   also carries the *term states* of the products in `states_written`'s sets, and those are covered
   only through `CovR` of the round's *input* (`writtenMemberMentioned` + `hin`).  So the step above
   is the form the fixpoint has to consume: `CovR` and the map's coverage *together*.
2. **the fixpoint's third invariant.**  `OverlapCovFixpointSpecs`' `CovAll`/`WfAll` ladder has to gain
   `MapCovAll pw sts := ∀ st ∈ sts, MapAnswersCovered pw st.product_writes_map`, whose step is
   "`create_optimizations`' `new_prod_to_state_map` (a `to_unfrozen` and a
   `purge_unsatisfiable_products`) still answers the same tables" — and the *seed*
   `MapAnswersCovered pw fsm₀.product_writes_map` is the builder's own map, i.e.
   `BindingsCoveredStateEqMapSpecs.covered_of_get`'s shape (`TablesCovered pw (Bindings pwm)`), which
   is `hpwm` one layer down.
-/
import AutomataBuilder.OverlapCovFixpointSpecs
import AutomataBuilder.OverlapWrittenReverseSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.OverlapCovFixpointSpecs
  (CovR CovAll RoundCov RoundRaw RoundStepCov covR_round keysCovered_of_covR)
open AutomataBuilder.OverlapWrittenReverseSpecs
  (MapAnswersCovered writtenKeyCovered writtenMemberMentioned determine_state_written_keys)
open AutomataBuilder.OverlapKeyReverseSpecs
  (Mentioned RawMember mentioned_of_keyMem mentioned_of_triple mentionedList_of_mentioned
   rawMember_of_triple)
open AutomataBuilder.OverlapMergeReverseSpecs (MentionedList)
open AutomataBuilder.OverlapRoundReverseSpecs (mentioned_transitionOverlaps_rev)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (RoundState AllowedRound)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.OffZeroAccFixpointSpecs (round_peel WfAll)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)

namespace AutomataBuilder.OverlapRoundCovSplitSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-! ## §1 The `disappeared_states` half -/

/-- **`RoundCov`'s deletion half**, as a residue of its own: every state the round deletes is a write
of `pw`.  (A deleted state is a key of the relation the round started from — `st.all_states` is the
key list of `st.tape_overlaps` for every state `TapeOverlapsFSMState::create` builds — so `CovR` of
the input would cover it; carrying that fact is the fixpoint's third invariant, not this module's.) -/
def RoundDis (pw : PWMap) (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
        = Result.ok sw →
    automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
        = Result.ok (core.result.Result.Ok val) →
    automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
        = Result.ok (core.result.Result.Ok tof) →
    ∀ s : MTState, s ∈ val.disappeared_states.elems →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state

/-! ## §2 The round's step -/

/-- **One round, with the written-state residue reduced to the write map.**  `CovR` of the output's
mentions: a key is mentioned (`mentioned_of_keyMem`), so the triple-level reverse applies; its three
cases are the input's mentions (`hin`), `AllowedRound` and `disappeared_states` (`hdis`).  An
`AllowedRound` state is either a key of `states_written` (`writtenKeyCovered`, from `hmap`), a term
state of one of its members (`writtenMemberMentioned`, then `hin`), or a raw row member of the input
(`rawMember_of_triple`, then `hin`).  A raw member of the output is old (`hin`) or new (`hraw`). -/
theorem covR_round_map (pw : PWMap) (self : MTB) (verbose : Bool)
    (hdis : RoundDis pw self verbose) (hraw : RoundRaw pw self verbose)
    {st tof : TOFSMState}
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hin : CovR pw st.tape_overlaps)
    (hmap : MapAnswersCovered pw st.product_writes_map) :
    CovR pw tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  have hcov := determine_state_written_keys st verbose sw hsw
  intro s hs
  rcases hs with hk | hr
  · rcases mentioned_transitionOverlaps_rev self st verbose sw val tof hsw hco h hwf s
      (mentioned_of_keyMem hk) with h' | h' | h'
    · exact hin s (mentionedList_of_mentioned h')
    · -- the round may create it: a written key, a member's term state, or a row entry
      rcases h' with hu | ⟨u, hu, k, htri⟩
      · rcases hu with ⟨e, he, heu⟩ | ⟨e, he, p, hp, t, ht, htu⟩
        · -- a key of `states_written`
          rw [← heu]
          exact writtenKeyCovered pw st verbose sw hsw hmap e he
        · -- a term state of a member of one of its sets: mentioned by the *input*
          rw [← htu]
          exact hin _ (mentionedList_of_mentioned
            (writtenMemberMentioned st verbose sw hsw e he p hp t ht))
      · -- an entry of a `RoundState`'s row: a raw member of the input
        exact hin s (mentionedList_of_mentioned (mentioned_of_triple htri))
    · exact hdis st sw val tof hsw hco h s h'
  · -- a raw member of the output: an old one, or one the round introduced
    by_cases hold : RawMember st.tape_overlaps s
    · exact hin s (Or.inr hold)
    · exact hraw st sw val tof hsw hco h s hr hold

end AutomataBuilder.OverlapRoundCovSplitSpecs
