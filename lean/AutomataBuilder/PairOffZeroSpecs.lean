/-
`PairClosed` for a **general** write table, from one fact about the relation: offset-`0` totality.

Sessions 56-57 reduced the pair half of `OutputPathGlue.OverlapClosed` to `PairClosed` and built a
`PairAcc` fixpoint that produces the *written* pairs (both tapes written, `n₁ ≠ n₂`).  What was left
were the residues `pairClosed_of_cases` still took as hypotheses: the mixed cases
(`hmixedL`/`hmixedR`), the same-tape case (`hsame`), and - for the covering/neutral products of
`build_self_writes_map`/`build_product_same_writes_map`, whose `pw` is one cartesian combo of the
*merged* relation's states at offset `0` - the "cover" (`PairCover`) of handover-56 finding 3.

### Finding (measured, handover-58 finding 1): the all-pairs `PairClosed` is **false**

`build_overlaps_fsm`'s merged relation need **not** be closed under the covering products'
reassignment, and `compile_tapes` can succeed anyway.  A minimal instance (3 tapes, 3 transitions,
`declare_initial_group_overlaps` = the initial cells `{(0,2),(1,3),(2,3)}`,
`/workspace/measure58/counterexample_s58.txt`):

```
D(0,1,3) -> tape 1 state 2      D(0,1,1) -> tape 0 state 3      D(0,0,4) -> tape 1 state 1
compile_tapes: Ok (12 states, 4 transitions, 8 unrepresentable)
merged relation: 7 states; at offset 0 it misses exactly ((1,2),(1,2))
=> PairClosed fails for the covering product of combo ((0,0),(1,2),(2,0)):
   the pair (1,0),(1,0) at offset 0 reassigns to (1,2),(1,2), which is not in the relation.
```

The failure is precisely the **same-tape** case: `(s, s)` at offset `0` can be absent from the
merged relation when `s` is a state produced by a write (it is not in the initial group, so the seed
does not insert it, and `transition_overlaps` inserts only the overlaps the product supplies).  The
*cross-tape* pairs, by contrast, were present in **every** instance measured - counter automata
(bases 2/3/4/6 x `apply_reduction`/`collapse`), 3SAT encodings, 80 random transition groups, and
150 random instances filtered to those whose `compile_tapes` succeeds (0 cross-tape failures; the
one all-pairs failure above).  With the seed group = *every* cell state of the transition table, the
merged relation's offset-`0` slice is exactly the non-mutex pairs (i.e. all cross-tape pairs plus
`(s,s)`), for every instance measured (`/workspace/measure58/measure*.py`, `rand2.py`,
`search2.py`).

### What `mtsm`/`pw` are at the `compile_tapes` call site (measured this session)

`compile_tapes` calls `build_global_state_path_remap(&self_writes_map, &global_overlaps)`
(`multi_tape_builder.rs:2095`) — the *covering* map, whose products are one neutral product per
cartesian combo of the merged relation's per-tape states (`build_self_writes_map` /
`build_tape_state_combos`, `multi_tape_builder.rs:1211-1219`).  So at that call site

* `cellStates mtsm tn` is **exactly** the merged relation's states on tape `tn` (`mtsm`'s writes and
  input terms are the combos' states, and every relation state occurs in a combo), and
* `pw` is **one combo's** write table: one cell state per tape, every state a relation state.

Consequently `OffZeroTotalX mtsm (merge fsm)` is a statement about the relation's own state set (not
about arbitrary automata states), and the reassigned states are again relation states — which is
why the measurement above (totality over the relation's states) is the right statement to prove.
Preexisting/extended products' write tables are **not** passed to the remap, so their write states
need not be relation states and never enter `PairClosedX`.

So the residue worth carrying is the **cross-tape** one, and that is also the only case the consumer
reads: `_build_remap_state_paths` appends one state per tape, so `allowed`'s test compares
`pfx.getLast?` with a state on a *different* tape (`build_remap_state_paths`,
`multi_tape_builder.rs:1495-1535`), and `genList`'s tape list is a sorted key set (`Nodup`).
Restating `PairClosed` to quantify only `prev.tape_no ≠ s.tape_no` (and dropping `hsame`) therefore
loses nothing for `OutputPathGluePairsSpecs`' `allowed`/`genPathFrom` chain - and that rewiring is
done: `PairClosedX` lives in `OutputPathGluePairsSpecs` §1, the walk carries the tape list's
`Nodup`, and `WhitelistPairsSpecs.href_of_build_global_state_path_remap_pairs` consumes
`PairClosedX` (§2/§3 below).

This module:

| lemma | content |
|---|---|
| `OffZeroTotalX mtsm r` (§1) | every **cross-tape** pair of whitelisted states is a triple of `r` at offset `0` |
| **`pairClosedX_of_offZeroTotalX`** (§1) | `PairClosedX` (defined in `OutputPathGluePairsSpecs` §1, together with its bridge `pairClosedX_of_pairClosed`) for **every** `pw`, from `OffZeroTotalX` alone |
| `offZeroTotalX_of_merge` (§2) | one FSM state's cross-tape totality ⟹ the merged relation's (`fsm_merge_triple`); **its hypothesis is false** over the merged state set — the merge-level route is `OffZeroAccSpecs` (§2's caveat) |
| `offZeroTotalX_of_whitelist` (§3) | `OffZeroTotalX` transported through `create_whitelist_for_offset`'s `touch` |
| **`pairClosedX_of_offZeroTotalX_whitelist`** (§3) | `PairClosedX` at the relation `compile_tapes` hands to the remap |
| **`pairClosedX_of_merge_offZeroTotalX`** (§3) | the same, straight from one FSM state; the assembly-ready form that does *not* need a single total state is `OffZeroAccSpecs.pairClosedX_of_merge_xTotal_cohab` |
| `OffZeroTotal` / `pairClosed_of_offZeroTotal` (§4) | the *all-pairs* versions, kept as tools: they are true *given* the hypothesis, but the hypothesis is false in general (see above) |

Why the cross-tape residue is the right one: `reassignState pw s` only replaces `s`'s *cell state*
(`reassignState_tape_no`), so the tape numbers of a pair are untouched; a cross-tape pair therefore
stays cross-tape under **any** write table, and its reassignment is an instance of `htot`.  The two
mixed cases also become cross-tape pairs: if `pw` has a row for one tape and not the other, the
lookups' disagreement already forces the tapes to differ (`lookup_none_ne`).  No product, no cover,
no per-round work.
-/
import AutomataBuilder.PairAccFixpointSpecs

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

namespace AutomataBuilder.PairOffZeroSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev reassignState := AutomataBuilder.ComboLeafSpecs.reassignState

/-! ## §1 The cross-tape closure, from cross-tape offset-`0` totality

`PairClosedX` is `PairClosed` with the same-tape case dropped (it is the one that is false in
general).  `pairClosedX_of_offZeroTotalX` replaces `pairClosed_of_cases`' four hypotheses by `htot`
alone: `reassignState` keeps the tape numbers, so the reassigned pair is again a cross-tape pair of
whitelisted states, which `htot` covers. -/

/-- **Cross-tape offset-`0` totality.**  Every pair of whitelisted states on *different* tapes is a
triple of `r` at offset `0`.  This is the fact the merged relation supplies (measured on every
compiling instance; see the module docs). -/
noncomputable def OffZeroTotalX (mtsm : MTStatesMap) (r : TO) : Prop :=
  ∀ (p q : MTState),
    p.tape_cell_state ∈ cellStates mtsm p.tape_no →
    q.tape_cell_state ∈ cellStates mtsm q.tape_no →
    p.tape_no ≠ q.tape_no →
    Triple r p q 0#i64

/-- **A failed lookup implies a different tape** (the two lookups are on the same map). -/
theorem lookup_none_ne {pw : PWMap} {n m : Std.U16} {v : Std.U32}
    (h1 : lookupBy eqU16 n pw.entries = some v)
    (h2 : lookupBy eqU16 m pw.entries = none) : n ≠ m := by
  intro he
  rw [he] at h1
  rw [h1] at h2
  cases h2

/-- **`reassignState` keeps the tape number** (`OutputPathGlue.reassignState_tape_no`, restated here
to keep the module self-contained). -/
theorem reassignState_tape_no (pw : PWMap) (s : MTState) :
    (reassignState pw s).tape_no = s.tape_no :=
  AutomataBuilder.OutputPathGlue.reassignState_tape_no pw s

/-- **`PairClosedX` from cross-tape offset-`0` totality** - for an *arbitrary* write table `pw`.
Four cases (`pw`'s rows for the two tapes: none/some each); the two mixed cases get their tape
inequality from `lookup_none_ne`, and every case is `htot` at the reassigned pair, whose tapes are
the original ones (`reassignState_tape_no`). -/
theorem pairClosedX_of_offZeroTotalX {mtsm : MTStatesMap} {r : TO} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (htot : OffZeroTotalX mtsm r) :
    PairClosedX mtsm r pw := by
  intro prev s hprev hs hne htri
  show Triple r (AutomataBuilder.ComboLeafSpecs.reassignState pw prev)
    (AutomataBuilder.ComboLeafSpecs.reassignState pw s) 0#i64
  unfold AutomataBuilder.ComboLeafSpecs.reassignState
  split
  · rename_i hprev_none
    split
    · exact htri
    · rename_i v hs_some
      exact htot prev ⟨s.tape_no, v⟩ hprev (hw s.tape_no v hs_some) hne
  · rename_i v hprev_some
    split
    · rename_i hs_none
      exact htot ⟨prev.tape_no, v⟩ s (hw prev.tape_no v hprev_some) hs
        (lookup_none_ne hprev_some hs_none)
    · rename_i v' hs_some
      exact htot ⟨prev.tape_no, v⟩ ⟨s.tape_no, v'⟩
        (hw prev.tape_no v hprev_some) (hw s.tape_no v' hs_some) hne

/-! ## §2 From an FSM state to the merged relation

`TapeOverlapsFSM::merge` unions the states' relations (`MergeTripleSpecs.fsm_merge_triple`), so
cross-tape totality of **one** FSM state's relation suffices for the merged relation.

**Caveat (measured, session 59).**  The per-state hypothesis `OffZeroTotalX mtsm st.tape_overlaps`
is **false** when `mtsm` is the covering map of the `compile_tapes` call site (`cellStates mtsm tn`
= the *merged* relation's states on tape `tn`, handover-58 finding 4), even for instances whose
`compile_tapes` succeeds: a state that `delete_state` removes from a round
(`tape_overlaps.rs:315-322`, from the round's deletion loop, `multi_tape_builder.rs:969-971` —
`instant_delete` states that are not written that round) stays in the merged state set, and the
round's relation no longer holds pairs with it
(`/workspace/measure58/last.py`, `perstate2.py`, `perstate3.py`; counter base 2: the first *and*
the last of the 6 FSM states each miss 16 cross-tape pairs of the 10-state merged state set, while
the merged relation itself misses none).  So this lemma is a *tool*, not the route.  What a round
preserves is totality over the relation's **own** state set, and the merged state set is recovered
by an accumulator over the FSM's state list — `AutomataBuilder.OffZeroAccSpecs` (`XTotal` per
state + `Cohab`, then `offZeroTotalX_of_acc`). -/

/-- **`OffZeroTotalX` for the merge, from one FSM state.**  The merge unions all states'
relations, so a single state whose relation is cross-tape total already gives every cross-tape
triple of the merged relation (`fsm_merge_triple`; the mutex test is `HTME_pair`, since the tapes
differ).  See §2's caveat: no state of a counter automaton's FSM is total over the merged state
set, so the assembly uses `OffZeroAccSpecs.pairClosedX_of_merge_xTotal_cohab` instead. -/
theorem offZeroTotalX_of_merge {mtsm : MTStatesMap} {self : TOFSM} {r : TO}
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    {st : TOFSMState} (hst : st ∈ self.fsm_states.val)
    (h : OffZeroTotalX mtsm st.tape_overlaps) : OffZeroTotalX mtsm r := by
  intro p q hp hq hne
  exact AutomataBuilder.MergeTripleSpecs.fsm_merge_triple self r hmerge st hst p q 0#i64
    (h p q hp hq hne)
    (AutomataBuilder.PairClosedRoundSpecs.HTME_pair hne p.tape_cell_state q.tape_cell_state 0#i64)

/-! ## §3 Through `create_whitelist_for_offset`

`compile_tapes` hands `global_overlaps` (the merge) through `create_whitelist_for_offset(0)`, whose
loop only `touch`es rows (`PairAccFixpointSpecs.triple_create_whitelist_for_offset`), so
`OffZeroTotalX` transports along with the triples. -/

/-- **`OffZeroTotalX` transported through `create_whitelist_for_offset`** (the relation's pairs, hence
its offset-`0` totals, are unchanged; only empty offset slots are inserted). -/
theorem offZeroTotalX_of_whitelist {mtsm : MTStatesMap} {r w : TO} (mtsm0 : MTStatesMap)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (htot : OffZeroTotalX mtsm r) : OffZeroTotalX mtsm w := by
  intro p q hp hq hne
  exact AutomataBuilder.PairAccFixpointSpecs.triple_create_whitelist_for_offset
    r 0#i64 (mtsm0, w) hwl p q 0#i64 (htot p q hp hq hne)

/-- **`PairClosedX` at the relation `compile_tapes` hands to the remap**, from `OffZeroTotalX` at
the merge.  This is the replacement for `PairAccFixpointSpecs.pairClosed_of_merge_whitelist`: no
`PairCover`, no mixed cases, no `PairAcc`. -/
theorem pairClosedX_of_offZeroTotalX_whitelist {mtsm : MTStatesMap} {pw : PWMap} {r w : TO}
    (mtsm0 : MTStatesMap)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw) (htot : OffZeroTotalX mtsm r) :
    PairClosedX mtsm w pw :=
  pairClosedX_of_offZeroTotalX hw (offZeroTotalX_of_whitelist mtsm0 hwl htot)

/-- **`PairClosedX` at the relation `compile_tapes` hands to the remap, from one FSM state's
cross-tape totality.**  This is the assembly-ready form: `compile_tapes` has the merge equation
(`build_overlaps_fsm` then `merge`), the whitelist call, and the state list; the remaining
obligation is the per-state invariant `OffZeroTotalX` (the rounds preserve it). -/
theorem pairClosedX_of_merge_offZeroTotalX {mtsm : MTStatesMap} {pw : PWMap} {self : TOFSM}
    {r w : TO} (mtsm0 : MTStatesMap)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r)
    {st : TOFSMState} (hst : st ∈ self.fsm_states.val)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw) (htot : OffZeroTotalX mtsm st.tape_overlaps) :
    PairClosedX mtsm w pw :=
  pairClosedX_of_offZeroTotalX_whitelist mtsm0 hwl hw
    (offZeroTotalX_of_merge hmerge hst htot)

/-! ## §4 The all-pairs versions (hypothesis false in general)

These are the statements handover-57's plan pointed at.  They are true *from their hypothesis*, and
`pairClosed_of_offZeroTotal` is a clean replacement for `pairClosed_of_cases`' four residues, but
**their hypothesis is not a theorem about the merged relation**: the instance in the module docs
violates `OffZeroTotal` while `compile_tapes` succeeds.  Use §1 for `PairClosedX`; use these only if
a caller can supply totality for the same-tape pairs too (e.g. a seed group containing every state
of the transition table, where the measurement shows the offset-`0` slice *is* exactly the non-mutex
pairs). -/

/-- **Offset-`0` totality, modulo the mutex test** (the all-pairs form; see §4's caveat). -/
noncomputable def OffZeroTotal (mtsm : MTStatesMap) (r : TO) : Prop :=
  ∀ (p q : MTState),
    p.tape_cell_state ∈ cellStates mtsm p.tape_no →
    q.tape_cell_state ∈ cellStates mtsm q.tape_no →
    (p.tape_no ≠ q.tape_no ∨ p = q) →
    Triple r p q 0#i64

/-- **`PairClosed` from offset-`0` totality** - for an *arbitrary* write table `pw`.  Removes
`pairClosed_of_cases`' `hpair`/`hsame`/`hmixedL`/`hmixedR` in one go. -/
theorem pairClosed_of_offZeroTotal {mtsm : MTStatesMap} {r : TO} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (htot : OffZeroTotal mtsm r) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosed mtsm r pw := by
  intro prev s hprev hs htri
  show Triple r (AutomataBuilder.ComboLeafSpecs.reassignState pw prev)
    (AutomataBuilder.ComboLeafSpecs.reassignState pw s) 0#i64
  unfold AutomataBuilder.ComboLeafSpecs.reassignState
  split
  · rename_i hprev_none
    split
    · exact htri
    · rename_i v hs_some
      have hne : prev.tape_no ≠ s.tape_no := by
        intro he
        rw [he] at hprev_none
        rw [hs_some] at hprev_none
        cases hprev_none
      exact htot prev ⟨s.tape_no, v⟩ hprev (hw s.tape_no v hs_some) (Or.inl hne)
  · rename_i v hprev_some
    split
    · rename_i hs_none
      have hne : prev.tape_no ≠ s.tape_no := lookup_none_ne hprev_some hs_none
      exact htot ⟨prev.tape_no, v⟩ s (hw prev.tape_no v hprev_some) hs (Or.inl hne)
    · rename_i v' hs_some
      by_cases htn : prev.tape_no = s.tape_no
      · have hv'' : lookupBy eqU16 prev.tape_no pw.entries = some v' := by
          rw [htn]; exact hs_some
        have hvv : v = v' :=
          AutomataBuilder.OverlapClosedSpecs.lookupBy_some_unique eqU16 hprev_some hv''
        subst hvv
        simpa [htn] using
          htot ⟨prev.tape_no, v⟩ ⟨prev.tape_no, v⟩
            (hw prev.tape_no v hprev_some) (hw prev.tape_no v hprev_some) (Or.inr rfl)
      · exact htot ⟨prev.tape_no, v⟩ ⟨s.tape_no, v'⟩
          (hw prev.tape_no v hprev_some) (hw s.tape_no v' hs_some) (Or.inl htn)

/-- **`OffZeroTotal` implies `OffZeroTotalX`** (forgetting the same-tape half). -/
theorem offZeroTotalX_of_offZeroTotal {mtsm : MTStatesMap} {r : TO}
    (htot : OffZeroTotal mtsm r) : OffZeroTotalX mtsm r :=
  fun p q hp hq hne => htot p q hp hq (Or.inl hne)

end AutomataBuilder.PairOffZeroSpecs
