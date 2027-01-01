/-
`NewPairsIns`, case-split: **one endpoint old against one new**, and **both endpoints allowed**.

`OffZeroAccNewPairsInsSpecs.NewPairsIns` — the keep side's last semantic residue — is stated for an
*ordered* pair `p q` with the hypothesis "at least one endpoint is absent from the round's input", so
its instances fall into three classes:

| class | who owns it |
|---|---|
| both endpoints occur in the round's input | not an instance (`NewPairsIns` excludes it) — it is the keep side's `OldPairsKeep`/`XTotal` step |
| **one endpoint old, the other new** (`NewPairsInsOldNew`) | the chaining arithmetic `Triple st (termState t) z k → Triple ov1 out z (t.position + k)` (`TapeOverlapsTripleChainRoundSpecs.triple_round_chain`), i.e. session‑48 item 4's `hwf`/`ComboWellFormed` |
| **both endpoints new** (`NewPairsInsBothNew`) | the *next* round (ho‑64/ho‑65): an endpoint absent from the input cannot be the target of an input triple, so the pair has to be recovered once it is old — the half `Cohab` also owns |

This module states the two classes as separate residues and proves that they are enough:

| lemma | content |
|---|---|
| `NewPairsInsOldNew` / `NewPairsInsBothNew` (§1) | the two halves (both are *restricted instances* of `NewPairsIns`, so neither is a strengthening of it) |
| `newPairsIns_of_cases` (§2) | **`NewPairsIns` from the two halves**: `TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_stateMem` places each endpoint ("old, or one the round may create") and the three classes fall out |
| `newPairsWf_of_cases` (§2) | the same through `OffZeroAccNewPairsInsSpecs.newPairsWf_of_ins`, i.e. at the `NewPairsWf` level the middle layers consume |
| `pairClosedX_of_build_overlaps_fsm_cases` (§3) | the assembly (`pairClosedX_of_build_overlaps_fsm_ins`) with the two halves in place of `NewPairsIns`, so the final chain's semantic hypotheses are `NewPairsInsOldNew` + `NewPairsInsBothNew` + `Cohab` |

### Why "old/new" needs its own residue, and why the state-occurrence form is what makes the split

`transitionLoop0_stateMem` (session 69) is the missing prerequisite: it says a state occurring in
the insertion phase's output either occurred in the round's input, or is a state the round may
create (`AllowedRound` — a `states_written` key or a `termState`, or an entry of such a state's row
in the input).  So the split is *not* "case on `NewPairsIns`'s hypothesis": each endpoint is placed
first, and only then is the pair's class known.  That is also why the halves carry `AllowedRound` of
the *new* endpoint as a hypothesis: the round-level theorem supplies it, so the residue does not have
to re-derive where a new state comes from.

The one-new half is the interesting one.  Its new endpoint `y` is either a state the round writes
(`out`) or an entry `z` of such a state's row; in both cases the round's
`propagate_overlap (termState t) out (-. t.position)` reaches it, but the inserted triple's offset is
`t.position + k`, where `k` is the offset at which `z` sat in the input's row.  An offset-`0` triple
of the output therefore needs `k = -. t.position`, i.e. it needs the *product* layer to relate the
term's position to the input relation's offsets (`hwf`/`ComboWellFormed`, session‑48 item 4).  The
both-new half cannot use that argument at all: with both endpoints absent from the input there is no
input triple to chain through, and a state with no row in the input's relation cannot be the target
of an input triple either (`insert_direct_overlap` writes both rows), so the pair can only be
recovered in the *next* round, when one of the endpoints is old.  That is ho‑64/ho‑65's "two rounds
composed", the half `Cohab` owns.

Nothing here is proved about the two halves — this module *reduces* the residue, exactly as
`OffZeroAccNewPairsInsSpecs` reduced `NewPairs` to `NewPairsIns`.

**Session 75 update — the one-new half is not provable in this shape.**  `NewPairsInsOldNew`'s
hypotheses are about *occurrences* of the two endpoints, and nothing ties them to the term of a
product that chains them (`summaries/claim2_newpairs_ins_oldnew_finding.md`, session 69).  The
reachable form is product-level, with the phase input's `XTotal` **and** `INV₀` among its hypotheses:
`OffZeroAccNewPairsInsPos0Specs.InsOldNewPos0` (the residue), `newPairsInsOldNewX_of_pos0` /
`newPairsInsX_of_pos0` (the reductions), and the `X`-suffixed variants of the three residues here
(`NewPairsInsX`, `NewPairsInsOldNewX`, `NewPairsInsBothNewX`).  The occurrence-shaped statements of
this module stay as the map of the split; do not try to prove `NewPairsInsOldNew` itself.
-/
import AutomataBuilder.OffZeroAccNewPairsInsSpecs
import AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.OffZeroAccSpecs (StateMem)
open AutomataBuilder.OffZeroAccNewPairsInsSpecs
  (NewPairsIns NewPairsWf newPairsWf_of_ins)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (AllowedRound transitionLoop0_stateMem)

namespace AutomataBuilder.OffZeroAccNewPairsInsCasesSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTProd := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTProd alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTProd) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
noncomputable abbrev transition_overlaps_loop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0

/-! ## §1 The two halves

Both are stated with `NewPairsIns`'s parameter list (`TapeOverlapsRoundOccSpecs.InsWf`'s peel), so
either can be substituted for it at a call site once both are proved. -/

/-- **One endpoint old, one new.**  `p q` is a cross-tape pair of the insertion phase's output; one
endpoint occurs in the round's input (`StateMem st.tape_overlaps`), the other is *absent* from it and
is a state the round may create (`AllowedRound`, `TapeOverlapsTripleSourceRoundSpecs`).  Then the
output has the offset-`0` triple. -/
def NewPairsInsOldNew (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps
      = Result.ok (nrip1, ov1) →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      ((StateMem st.tape_overlaps p ∧ ¬ StateMem st.tape_overlaps q ∧
          AllowedRound st.tape_overlaps sw.entries q) ∨
        (StateMem st.tape_overlaps q ∧ ¬ StateMem st.tape_overlaps p ∧
          AllowedRound st.tape_overlaps sw.entries p)) →
      Triple ov1 p q 0#i64

/-- **Both endpoints new** (both allowed, and at least one absent from the round's input — which is
all `NewPairsIns` knows).  The one-new argument chains through an *input* triple, and a state with
no row in the input's relation cannot be the target of an input triple either
(`insert_direct_overlap` writes both rows): with both endpoints new there is nothing to chain
through, so this is the half that needs the *next* round (ho‑64/ho‑65) and that `Cohab` shares. -/
def NewPairsInsBothNew (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps
      = Result.ok (nrip1, ov1) →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      AllowedRound st.tape_overlaps sw.entries p →
      AllowedRound st.tape_overlaps sw.entries q →
      Triple ov1 p q 0#i64

/-! ## §2 The split -/

/-- **`NewPairsIns` from the two halves.**  Place each endpoint with
`transitionLoop0_stateMem`; of the four combinations, "both old" contradicts `NewPairsIns`'s
hypothesis and the other three are the two halves. -/
theorem newPairsIns_of_cases (self : MTB) (verbose : Bool)
    (h1 : NewPairsInsOldNew self verbose) (h2 : NewPairsInsBothNew self verbose) :
    NewPairsIns self verbose := by
  intro st sw istm nrip0 iter0 nrip1 ov1 hentries hloop p q hp hq hne hnew
  have hp' := transitionLoop0_stateMem istm sw.entries iter0 hentries self nrip0
    st.tape_overlaps (nrip1, ov1) hloop p hp
  have hq' := transitionLoop0_stateMem istm sw.entries iter0 hentries self nrip0
    st.tape_overlaps (nrip1, ov1) hloop q hq
  rcases hp' with hsp | hsp
  · rcases hq' with hsq | hsq
    · -- both old: `NewPairsIns`'s hypothesis says one of them is not
      rcases hnew with h | h
      · exact absurd hsp h
      · exact absurd hsq h
    · -- `p` old, `q` new (and `q` is not in the input, by `hnew`)
      have hnq : ¬ StateMem st.tape_overlaps q := by
        rcases hnew with h | h
        · exact absurd hsp h
        · exact h
      exact h1 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop p q hp hq hne
        (Or.inl ⟨hsp, hnq, hsq⟩)
  · rcases hq' with hsq | hsq
    · -- `p` new, `q` old
      have hnp : ¬ StateMem st.tape_overlaps p := by
        rcases hnew with h | h
        · exact h
        · exact absurd hsq h
      exact h1 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop p q hp hq hne
        (Or.inr ⟨hsq, hnp, hsp⟩)
    · exact h2 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop p q hp hq hne hnew hsp hsq

/-- **`NewPairsWf` from the two halves** — the level `OffZeroAccNewPairsInsSpecs`'s §4/§5 chain
consumes, so a caller can substitute the halves for `NewPairsIns` without redoing the peel. -/
theorem newPairsWf_of_cases (self : MTB) (verbose : Bool)
    (h1 : NewPairsInsOldNew self verbose) (h2 : NewPairsInsBothNew self verbose) :
    NewPairsWf self verbose :=
  newPairsWf_of_ins self verbose (newPairsIns_of_cases self verbose h1 h2)

/-! ## §3 The assembly, with the halves in place of `NewPairsIns`

`OffZeroAccNewPairsInsSpecs.pairClosedX_of_build_overlaps_fsm_ins`, so the final chain's semantic
hypotheses are `NewPairsInsOldNew` + `NewPairsInsBothNew` + `Cohab` (plus session 48's item-4
plumbing) rather than the undivided residue. -/

/-- **The assembly with the two halves.**  Same statement as
`OffZeroAccNewPairsInsSpecs.pairClosedX_of_build_overlaps_fsm_ins`, with `hnew` split. -/
theorem pairClosedX_of_build_overlaps_fsm_cases {self : MTB} {verbose : Bool}
    {fsm : automata.tape_overlaps_fsm.TapeOverlapsFSM}
    {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {r w : TO} {mtsm0 : automata.tape_overlaps.MultiTapeStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet)
      (pwm0 : automata.product_writes_map.ProductWritesMap) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → AutomataBuilder.OffZeroAccSpecs.XTotal initial.tape_overlaps)
    (hwf0 : AutomataBuilder.TapeOverlapsSetNodupSpecs.Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self prev verbose
        = Result.ok (core.result.Result.Ok val))
    (h1 : NewPairsInsOldNew self verbose) (h2 : NewPairsInsBothNew self verbose)
    (hpos : ∀ (fsm : automata.tape_overlaps_fsm.TapeOverlapsFSM) (val : TOFSMState)
      (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : automata.tape_overlaps_fsm.TapeOverlapsFSM) (idx : Std.Usize)
      (val : TOFSMState), AutomataBuilder.OffZeroAccFixpointSpecs.InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : automata.tape_overlaps_fsm.TapeOverlapsFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : automata.tape_overlaps_fsm.TapeOverlapsFSMError)
        (fsm1 : automata.tape_overlaps_fsm.TapeOverlapsFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : AutomataBuilder.OffZeroAccFixpointSpecs.CounterBoundX)
    (hco : AutomataBuilder.OffZeroAccSpecs.Cohab mtsm fsm.fsm_states.val)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwlr : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  AutomataBuilder.OffZeroAccNewPairsInsSpecs.pairClosedX_of_build_overlaps_fsm_ins hres hx0
    hwf0 hok (newPairsIns_of_cases self verbose h1 h2) hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccNewPairsInsCasesSpecs
