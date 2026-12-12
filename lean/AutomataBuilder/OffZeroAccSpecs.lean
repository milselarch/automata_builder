/-
`OffZeroTotalX` at the **merge**, from an accumulator over the FSM's state list.

`PairOffZeroSpecs` reduced the pair half of `OutputPathGlue.OverlapClosed` to
`OffZeroTotalX mtsm (merge fsm)`: every **cross-tape** pair of whitelisted states is an offset-`0`
triple of the merged relation (`pairClosedX_of_offZeroTotalX` then gives `PairClosedX` for *any*
write table, with no product, no cover and no mixed cases).  Its §2 offered
`offZeroTotalX_of_merge`: one **FSM state** whose relation is cross-tape total suffices, since the
merge unions the states.  This module is the missing layer: the fact is true at the **merge**, not
per state, so the residue has to be accumulated over the state list.

### Finding (measured, session 59): the per-state form is FALSE over the final state set

`offZeroTotalX_of_merge` asks for `OffZeroTotalX mtsm st.tape_overlaps` for *one* `st`.  With `mtsm`
the covering map of the `compile_tapes` call site (`cellStates mtsm tn` = the **merged** relation's
states on tape `tn`, handover-58 finding 4), that statement is false even on instances whose
`compile_tapes` succeeds: a state that `delete_state` removes from a round's relation is still in the
merged state set (`/workspace/measure58/last.py`):

```
counter base 2 (apply_reduction false):   fsm states 6, merged per-tape states 10
  merged relation: 0 missing cross-tape offset-0 pairs
  last FSM state:  16 missing   (its own state set is 8: (1,4) and (1,8) were deleted)
  own state set:   0 missing
```

So neither the first nor the last state is total over the merged state set, and no single state is:
`delete_state` (`tape_overlaps.rs:315-322`, called from the round's deletion loop,
`multi_tape_builder.rs:969-971`) removes a disappeared state from every row, and a *disappeared*
state is one with `instant_delete` that is not written this round
(`create_optimizations`, `multi_tape_builder.rs:807-826`) — exactly the transient states the counter
automata produce.

### What is true (measured) — the decomposition this module proves

Two statements, and they fail in **different places** (51 instances measured,
`/workspace/measure58/coexist.py` + `coexist2.py`):

* **`XTotal r`** (§1) — *each round's relation is internally cross-tape total*: every cross-tape
  pair of states that both **occur** in `r` is an offset-`0` triple of `r`.  Held in **all 51**
  instances, including the 3SAT encodings that `compile_tapes` **rejects**: 24 counter automata
  (bases 2/3/4/6/7/10 x two write windows x `apply_reduction`/`collapse_reduction_tape`, up to 22
  FSM states), 12 random compiling instances, 5 compiling 3SAT runs and 4 non-compiling ones — 0
  failing states everywhere.  So this is the residue that does *not* need the compiler's checks
  (its mechanism is handover-58 finding 3: a written state inherits its term state's cross-tape
  offset-`0` row, and `delete_state`/`apply_whitelist` only remove states resp. non-zero offsets).
* **`Cohab mtsm sts`** (§2) — *coexistence*: every cross-tape pair of the merged state set occurs
  **together** in some state of the list (a statement about *state sets* only, no relation).  Held
  on every **compiling** instance measured (24 counter automata + 12 random + 5 3SAT) and failed on
  exactly the ones whose `compile_tapes` errors — the 3SAT encodings ("conflicting writes on tape
  4"): their merged state set has `(3,2)` (states 2,3 only) and `(4,2)` (states 0,1 only), and the
  two never coexist, so `((3,2),(4,2))` is missing from the merge.  This is where the compiler's
  checks are expected to enter (handover-58 finding 2's failing instances).

Together they give the accumulator `OffZeroAcc mtsm sts` (§2), and the accumulator plus the merge
gives `OffZeroTotalX mtsm r` (§3) — one `fsm_merge_triple` per pair, with `HTME_pair` supplying the
mutex test.

### What is left — the two residues, and what each needs

`XTotal` (the semantics half).  Unfold `transition_overlaps` the way
`TapeOverlapsTripleChainRoundSpecs.triple_round_chain` does; the round is *insertions* (one
`propagate_overlap` per term of each satisfiable product writing a new state) → *deletions*
(`delete_state` on the disappeared states) → `apply_whitelist`.  Three pieces:

1. **old pairs survive.**  Insertions are monotone (`insertOverlapsFor_mono`;
   `transitionLoop0_chain`'s first component is the insertion phase's monotonicity), a deleted state
   leaves no occurrence behind (its row *and* its occurrences elsewhere are removed), and
   `apply_whitelist` rewrites only the slots whose offsets its rows mention — and
   `_insert_whitelisted_overlaps` is only called for `write_offset != 0`
   (`multi_tape_builder.rs:785`), so offset-`0` triples are untouched.  **That last step needs a
   spec of `build_whitelist_overlaps`' offsets that does not exist yet**
   (`OverlapKeyOptimizationsSpecs` only spec'd its *key* effect); the cheaper route is to take
   `apply_whitelist_triple`'s `NotRemoved` obligation as a residue, as `triple_round_chain` does.
2. **new state vs. old states.**  `triple_round_chain` at position `0`: the written state `w` gets
   `(w, q, sso)` from a previous triple `(termState t, q, k)` of the *same product's* term `t`, with
   `sso = -t.position + k`.  For `sso = 0` we need `k = t.position`; a term at position `0` makes
   `k = 0` and the previous round's `XTotal` supplies the row — that is handover-58 finding 3's
   mechanism.  A product **without** a position-`0` term would need a nonzero-offset fact, which
   `XTotal` does not carry: measure whether every written state has a writing product with a
   position-`0` term (the remap's combos all sit at offset `0`, so this is plausible for the
   call site), or strengthen `XTotal` to a set of offsets.
3. **two new states of one round.**  These come from composing **two** rounds
   (`PairClosedRoundSpecs.pairTriple_of_rounds`: the pair is chained out of the direct triple the
   previous round wrote), so this half of `XTotal` cannot be per-state — the invariant has to carry
   the round's *input* as well, i.e. `ReadyDZ`'s two-state shape.

`Cohab` (the state-set half).  This is the statement the compiler's checks have to enter: it fails
exactly on the non-compiling 3SAT encodings, where a state is deleted in the same round another is
written (no round contains both).  Route: `is_product_satisfiable`'s consequences plus
`purge_unsatisfiable_products`' (the products that would need both states alive).  If it turns out to
need more than that, state it as an explicit hypothesis of the `compile_tapes` theorem (with the
soundness note: measured on all compiling instances, false on the rejected 3SAT encodings).

| lemma | content |
|---|---|
| `StateMem` / `XTotal` / `Cohab` (§1/§2) | the three predicates above |
| `triple_merge_of_state` (§3) | `fsm_merge_triple` at a cross-tape pair (mutex test derived) |
| **`OffZeroAcc`** (§2) | the accumulator: every cross-tape pair has its offset-`0` triple in *some* state of the list |
| `offZeroAcc_mono` / `offZeroAcc_insert` / `offZeroAcc_push` (§2) | the container layer (`fsm_insert_spec`), so a fixpoint loop can carry it exactly as `PairAccFixpointSpecs` carries `PairAcc` |
| `offZeroAcc_of_xTotal_cohab` (§2) | **the decomposition**: `XTotal` for every state + `Cohab` ⟹ the accumulator |
| **`offZeroTotalX_of_acc`** (§3) | the accumulator ⟹ `OffZeroTotalX mtsm (merge fsm)` |
| `offZeroTotalX_of_xTotal_cohab` (§3) | the two residues ⟹ `OffZeroTotalX` at the merge |
| `pairClosedX_of_offZeroAcc_whitelist` / **`pairClosedX_of_merge_xTotal_cohab`** (§4) | the assembly-ready form: `PairClosedX` at the relation `compile_tapes` hands to the remap |
-/
import AutomataBuilder.PairOffZeroSpecs
import AutomataBuilder.MergeTripleSpecs
import AutomataBuilder.OverlapKeyFSMSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.OutputPathGluePairsSpecs (PairClosedX)
open AutomataBuilder.PairOffZeroSpecs (OffZeroTotalX)

namespace AutomataBuilder.OffZeroAccSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 The per-relation surface

`XTotal` speaks about the states a relation *contains* — the relation's own state set, not the
merged one.  That is the statement a round can preserve (a deletion shrinks the set and the
remaining pairs stay); the merged state set is recovered by `Cohab` (§2) instead. -/

/-- **A state occurs in a relation** — it is an endpoint of one of the relation's triples.  (Not
`has a row`: `touch_state` creates keys with no triples, and `merge` drops those.) -/
def StateMem (r : TO) (p : MTState) : Prop :=
  ∃ (q : MTState) (o : Std.I64), Triple r p q o

/-- **Internal cross-tape totality**: every cross-tape pair of states that both occur in `r` is an
offset-`0` triple of `r`.  Measured true for every round's relation on all 51 measured instances —
including the non-compiling 3SAT encodings, i.e. this half does not use the compiler's checks
(`/workspace/measure58/coexist.py`, `coexist2.py`); see the module docs. -/
noncomputable def XTotal (r : TO) : Prop :=
  ∀ (p q : MTState), StateMem r p → StateMem r q → p.tape_no ≠ q.tape_no → Triple r p q 0#i64

/-- **`XTotal` applied.** -/
theorem xTotal_triple {r : TO} (hx : XTotal r) {p q : MTState}
    (hp : StateMem r p) (hq : StateMem r q) (hne : p.tape_no ≠ q.tape_no) :
    Triple r p q 0#i64 :=
  hx p q hp hq hne

/-! ## §2 The accumulator

`TapeOverlapsFSM::merge` unions the states' relations, so a pair is a triple of the merge as soon as
it is a triple of **one** state — which is exactly the `∃ st ∈ list` shape `PairAccFixpointSpecs`
uses for `PairAcc`.  The list is the FSM's, so the accumulator is what a fixpoint loop can carry. -/

/-- **The accumulator**: every cross-tape pair of whitelisted states has its offset-`0` triple in
*some* state of the list. -/
def OffZeroAcc (mtsm : MTStatesMap) (sts : List TOFSMState) : Prop :=
  ∀ (p q : MTState),
    p.tape_cell_state ∈ cellStates mtsm p.tape_no →
    q.tape_cell_state ∈ cellStates mtsm q.tape_no →
    p.tape_no ≠ q.tape_no →
    ∃ st ∈ sts, Triple st.tape_overlaps p q 0#i64

/-- **Coexistence**: every cross-tape pair of whitelisted states occurs **together** in some state of
the list.  A statement about state sets only — the combinatorial half of the decomposition.  This is
the half that **fails** on the non-compiling 3SAT encodings (measured; see the module docs), so it is
where `compile_tapes`' success enters. -/
def Cohab (mtsm : MTStatesMap) (sts : List TOFSMState) : Prop :=
  ∀ (p q : MTState),
    p.tape_cell_state ∈ cellStates mtsm p.tape_no →
    q.tape_cell_state ∈ cellStates mtsm q.tape_no →
    p.tape_no ≠ q.tape_no →
    ∃ st ∈ sts, StateMem st.tape_overlaps p ∧ StateMem st.tape_overlaps q

/-- **The accumulator is monotone in the state list.** -/
theorem offZeroAcc_mono {mtsm : MTStatesMap} {sts sts' : List TOFSMState}
    (hsub : ∀ st ∈ sts, st ∈ sts') (h : OffZeroAcc mtsm sts) : OffZeroAcc mtsm sts' := by
  intro p q hp hq hne
  obtain ⟨st, hst, htri⟩ := h p q hp hq hne
  exact ⟨st, hsub st hst, htri⟩

/-- **A single state that already carries every pair makes the accumulator.** -/
theorem offZeroAcc_of_state {mtsm : MTStatesMap} {sts : List TOFSMState} {st : TOFSMState}
    (hst : st ∈ sts)
    (h : ∀ (p q : MTState),
      p.tape_cell_state ∈ cellStates mtsm p.tape_no →
      q.tape_cell_state ∈ cellStates mtsm q.tape_no →
      p.tape_no ≠ q.tape_no → Triple st.tape_overlaps p q 0#i64) :
    OffZeroAcc mtsm sts :=
  fun p q hp hq hne => ⟨st, hst, h p q hp hq hne⟩

/-- **`insert` keeps the accumulator** (`fsm_insert_spec`: the state list is unchanged or gains the
inserted state at its end). -/
theorem offZeroAcc_insert {mtsm : MTStatesMap} {fsm : TOFSM} {idx : Std.Usize}
    {st : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx st = Result.ok (r, fsm'))
    (hacc : OffZeroAcc mtsm fsm.fsm_states.val) :
    OffZeroAcc mtsm fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx st r fsm' h
  · rw [hkeep]
    exact hacc
  · rw [hpush]
    exact offZeroAcc_mono (fun s hs => List.mem_append_left _ hs) hacc

/-- **A `insert` that appends a state carrying every pair establishes the accumulator.** -/
theorem offZeroAcc_push {mtsm : MTStatesMap} {fsm : TOFSM} {st : TOFSMState} {fsm' : TOFSM}
    (hpush : fsm'.fsm_states.val = fsm.fsm_states.val ++ [st])
    (h : ∀ (p q : MTState),
      p.tape_cell_state ∈ cellStates mtsm p.tape_no →
      q.tape_cell_state ∈ cellStates mtsm q.tape_no →
      p.tape_no ≠ q.tape_no → Triple st.tape_overlaps p q 0#i64) :
    OffZeroAcc mtsm fsm'.fsm_states.val :=
  offZeroAcc_of_state
    (by rw [hpush]; exact List.mem_append_right _ (List.mem_singleton_self st)) h

/-- **`Cohab` is monotone in the state list.** -/
theorem cohab_mono {mtsm : MTStatesMap} {sts sts' : List TOFSMState}
    (hsub : ∀ st ∈ sts, st ∈ sts') (h : Cohab mtsm sts) : Cohab mtsm sts' := by
  intro p q hp hq hne
  obtain ⟨st, hst, hmem⟩ := h p q hp hq hne
  exact ⟨st, hsub st hst, hmem⟩

/-- **The decomposition**: internal cross-tape totality for every state of the list plus
coexistence gives the accumulator.  Both hypotheses are measured facts about the rounds; neither is
a container fact, and neither is derivable from the other. -/
theorem offZeroAcc_of_xTotal_cohab {mtsm : MTStatesMap} {sts : List TOFSMState}
    (hx : ∀ st ∈ sts, XTotal st.tape_overlaps) (hco : Cohab mtsm sts) :
    OffZeroAcc mtsm sts := by
  intro p q hp hq hne
  obtain ⟨st, hst, hpm, hqm⟩ := hco p q hp hq hne
  exact ⟨st, hst, xTotal_triple (hx st hst) hpm hqm hne⟩

/-! ## §3 The merge

`MergeTripleSpecs.fsm_merge_triple` turns one state's triple into the merge's, provided the mutex
test fails — which at a cross-tape pair it does (`HTME_pair`). -/

/-- **A cross-tape triple of one FSM state is a triple of the merge.** -/
theorem triple_merge_of_state {self : TOFSM} {r : TO}
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    {st : TOFSMState} (hst : st ∈ self.fsm_states.val) {p q : MTState}
    (hne : p.tape_no ≠ q.tape_no) (htri : Triple st.tape_overlaps p q 0#i64) :
    Triple r p q 0#i64 :=
  AutomataBuilder.MergeTripleSpecs.fsm_merge_triple self r hmerge st hst p q 0#i64 htri
    (AutomataBuilder.PairClosedRoundSpecs.HTME_pair hne p.tape_cell_state q.tape_cell_state 0#i64)

/-- **`OffZeroTotalX` at the merge, from the accumulator.** -/
theorem offZeroTotalX_of_acc {mtsm : MTStatesMap} {self : TOFSM} {r : TO}
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    (hacc : OffZeroAcc mtsm self.fsm_states.val) : OffZeroTotalX mtsm r := by
  intro p q hp hq hne
  obtain ⟨st, hst, htri⟩ := hacc p q hp hq hne
  exact triple_merge_of_state hmerge hst hne htri

/-- **`OffZeroTotalX` at the merge, from the two residues** (`XTotal` per state + `Cohab`). -/
theorem offZeroTotalX_of_xTotal_cohab {mtsm : MTStatesMap} {self : TOFSM} {r : TO}
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    (hx : ∀ st ∈ self.fsm_states.val, XTotal st.tape_overlaps)
    (hco : Cohab mtsm self.fsm_states.val) : OffZeroTotalX mtsm r :=
  offZeroTotalX_of_acc hmerge (offZeroAcc_of_xTotal_cohab hx hco)

/-! ## §4 The assembly

`PairOffZeroSpecs.pairClosedX_of_offZeroTotalX_whitelist` needs `OffZeroTotalX` at the merge; the
lemmas below are the same two assembly steps with the accumulator (resp. the two residues) in place
of the per-state hypothesis of `pairClosedX_of_merge_offZeroTotalX`. -/

/-- **`PairClosedX` at the relation `compile_tapes` hands to the remap, from the accumulator.** -/
theorem pairClosedX_of_offZeroAcc_whitelist {mtsm : MTStatesMap} {pw : PWMap} {self : TOFSM}
    {r w : TO} (mtsm0 : MTStatesMap)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    (hacc : OffZeroAcc mtsm self.fsm_states.val)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw) : PairClosedX mtsm w pw :=
  AutomataBuilder.PairOffZeroSpecs.pairClosedX_of_offZeroTotalX_whitelist mtsm0 hwl hw
    (offZeroTotalX_of_acc hmerge hacc)

/-- **The assembly-ready form**: `PairClosedX` at the relation `compile_tapes` hands to the remap,
from the two per-round residues.  No product, no cover, no mixed cases, no per-state hypothesis over
the merged state set (which is false — see the module docs). -/
theorem pairClosedX_of_merge_xTotal_cohab {mtsm : MTStatesMap} {pw : PWMap} {self : TOFSM}
    {r w : TO} (mtsm0 : MTStatesMap)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    (hx : ∀ st ∈ self.fsm_states.val, XTotal st.tape_overlaps)
    (hco : Cohab mtsm self.fsm_states.val)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw) : PairClosedX mtsm w pw :=
  AutomataBuilder.PairOffZeroSpecs.pairClosedX_of_offZeroTotalX_whitelist mtsm0 hwl hw
    (offZeroTotalX_of_xTotal_cohab hmerge hx hco)

end AutomataBuilder.OffZeroAccSpecs
