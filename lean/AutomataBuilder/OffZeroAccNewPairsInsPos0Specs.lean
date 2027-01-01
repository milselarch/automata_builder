/-
The one-new residue, **product-level and with `XTotal` in the hypotheses**.

`OffZeroAccNewPairsInsCasesSpecs.NewPairsInsOldNew` — the interesting half of `NewPairsIns`
(`PairClosedX`'s last semantic residue behind `Cohab`) — is stated with *occurrence* hypotheses only,
and session 69 showed that form is not reachable: the hypotheses say of `p` and `q` only that each is
the source of some triple of the insertion phase's output, and nothing ties those two triples
together.  This module does what that finding note's step 2 asks for:

| lemma | content |
|---|---|
| **`ins_pos0_both`** (§1) | **one input triple at position `0` gives *both* orientations of the output pair**: `(out, z, 0)` *and* `(z, out, 0)` — shape A (`transitionLoop0_chain_zero`) and shape B (its `INV₀` swap, `transitionLoop0_zero_mirror`) are fed by the same hypothesis, since at `t.position = 0` the mirror needs no condition on the input offset |
| **`ins_pos0_both_of_xTotal`** (§2) | the same with the input triple *free*: `XTotal st.tape_overlaps` supplies `Triple st (termState t) z 0` as soon as both states occur in `st` and are cross-tape |
| **`ins_pos0_both_inp`** / `ins_pos0_both_inp_of_xTotal` (§2b) | the same for shapes **C/D** — the *written* state's row chains into the term state's: `(termState t, z, 0)` **and** `(z, termState t, 0)` from one input triple `(out, z, 0)` (`transitionLoop0_zero_c` + `inv₀`-swapped `transitionLoop0_zero_d`), and the same with the triple free |
| `InsOldNewPos0` (§3) | **the restated residue**: for a cross-tape pair of the phase's output with one endpoint old and the other new, the new endpoint is a state the phase *writes*, and a product writing it has a term `t` at position `0` whose `termState t` occurs in the phase's input, cross-tape from the pair's old endpoint |
| `NewPairsInsX` / `NewPairsInsOldNewX` / `NewPairsInsBothNewX` (§3) | `NewPairsIns`, its one-old/one-new half and the both-new half, with the phase input's `XTotal` among the hypotheses (the carry the note asks for) |
| **`newPairsInsOldNewX_of_pos0`** (§3) | **the residue implies the one-new half** (with `XTotal`): `ins_pos0_both_of_xTotal` at the witness, then the order disjunction |
| `newPairsInsX_of_cases` (§3) | the s69 split at that level: the one-new half + the both-new half give `NewPairsInsX` (`transitionLoop0_stateMem` places each endpoint, exactly as `newPairsIns_of_cases`) |

### What the residue still asks, and why it is the product layer

`InsOldNewPos0`'s datum is `∃ t, t ∈ pr._terms ∧ t.position = 0 ∧ StateMem st (termState t)` with
`(termState t).tape_no ≠ z.tape_no` — i.e. *the existence of a position-`0` term of the written
state's product, on a tape other than the old endpoint's, whose term state occurs in the input*.
Nothing in the container layer supplies it (`Wf` is set/key nodup, `AllowedRound` names states, not
pairs, and `XTotal` gives a *conclusion* about occurring pairs, not this term); it is the fact about
the combos a product comes from, ho‑59's "position-`0` term in a writing rule" — the same datum
`OutputPathGluePairsSpecs.chained_pair_of_round` takes as its `hpos`/`ht`, and what
`/workspace/measure58/pos0.py` measures (`inherited ⊆ got` is `ins_pos0_both`'s content now).

Two honest caveats, both recorded in `summaries/claim2_newpairs_ins_oldnew_finding.md`:

* the residue is asked of the **insertion phase**, one step before the round's deletions and
  whitelist, so it is marginally stronger than `XTotal` of the round's output (which is what is
  measured): a pair that occurs only at a nonzero offset is a witness `InsOldNewPos0` must also
  provide for, and only the whitelist can remove it.  If that gap ever matters, restrict the residue
  to `p`, `q` not among `val.disappeared_states` and sanctioned — nothing below changes;
* `position = 0` is *not* the only way to reach offset `0`: shapes A and C reach it at
  `k = -. t.position` (resp. `k = t.position`) as well.  Those cases chain through an input triple at
  offset `k`, which `XTotal` does not name; the residue as stated covers the position-`0` route only
  — which the measurement did *not* vindicate: the `position = 0` hypothesis is fine (every new
  state's writing product has a position-`0` term), but the **cross-tape clause on the term state**
  is not.  Session 76 (`/workspace/summaries/claim2_ins_pos0_anyk_finding.md`,
  `measure58/pos0f.py`, counterexample `measure58/pos0_ce.py`) shows `InsOldNewPos0` is *false* as
  stated: the right datum is "the old endpoint is in the term state's row at some offset inside the
  extent window", which the mirror write supplies for every `k` at `t.position = 0`.  The residue is
  left as is until the closure-invariant rung exists, because the reduction below compiles only from
  this form.
-/
import AutomataBuilder.OffZeroAccNewPairsInsCasesSpecs
import AutomataBuilder.TapeOverlapsTripleChainZeroSpecs
import AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal xTotal_triple)
open AutomataBuilder.TapeOverlapsTripleChainZeroSpecs (MutexL_false_of_tape_ne
  transitionLoop0_chain_zero)
open AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs (INV0 transitionLoop0_zero_mirror
  transitionLoop0_zero_c transitionLoop0_zero_d)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (AllowedRound transitionLoop0_stateMem)
open AutomataBuilder.OffZeroAccNewPairsInsCasesSpecs (NewPairsInsOldNew NewPairsInsBothNew
  newPairsIns_of_cases)

namespace AutomataBuilder.OffZeroAccNewPairsInsPos0Specs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
noncomputable abbrev transition_overlaps_loop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0

/-! ## §1 One input triple at position `0` gives both orientations

Shapes A and B of the insertion phase are fed by the **same** hypothesis `Triple ov0 (termState t) z 0`
(a position-`0` term's row at offset `0`): shape A chains it into `(out, z, 0)` (`transitionLoop0_chain_zero`,
session 69) and shape B is its `INV₀` swap (`transitionLoop0_zero_mirror`, session 74).  That is the
observation `summaries/claim2_newpairs_ins_oldnew_finding.md` calls "the key to the restatement", in
one lemma. -/

/-- **Both orientations of the new pair, from one input triple at offset `0`.**  For a
`states_written` entry `(out, ps)`, a product `p ∈ ps`, a term `t ∈ p._terms` at position `0`, an
input triple `(termState t, z, 0)` and offset `0` inside the extent window, the phase's output holds
`(out, z, 0)` **and** `(z, out, 0)`.  The loop's mutex test is a hypothesis here (it is free for
cross-tape `z`, `MutexL_false_of_tape_ne`); `INV0 overlaps` is what turns shape A into shape B. -/
theorem ins_pos0_both (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        transition_overlaps_loop0 iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps →
        ∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps (termState t) z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL e.1.tape_no e.1.tape_cell_state 0#i64 z = false →
            Triple r.2 e.1 z 0#i64 ∧ Triple r.2 z e.1 0#i64 := by
  intro l iter hiter self nr overlaps r h hinv e he p hp t ht hpos z htri hlo hhi hmx
  refine ⟨transitionLoop0_chain_zero ismap l iter hiter self nr overlaps r h e he p hp t ht hpos z
    htri hlo hhi hmx, ?_⟩
  exact (transitionLoop0_zero_mirror ismap l iter hiter self nr overlaps r h hinv).2 e he p hp t ht
    hpos z htri hlo hhi hmx

/-! ## §2 The input triple from `XTotal`

`XTotal st.tape_overlaps` (the fixpoint invariant, `OffZeroAccFixpointSpecs.XAll`'s per-state form)
says every cross-tape pair of states *occurring* in `st` is an offset-`0` triple of `st`.  For a new
endpoint that is a written state, the old endpoint and the position-`0` term's state both occur, so
the input triple §1 needs costs nothing — this is the "XTotal in the hypotheses" of the finding note.
The mutex test is discharged by the same cross-tape fact. -/

/-- **Both orientations, with the input triple from `XTotal`.**  Same as `ins_pos0_both`, but the
input triple is not assumed: it is `xTotal_triple` at `(termState t)` and the old endpoint `z`, both
of which occur in the phase's input and are on different tapes. -/
theorem ins_pos0_both_of_xTotal (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        transition_overlaps_loop0 iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps → XTotal overlaps →
        ∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState), StateMem overlaps z → StateMem overlaps (termState t) →
            (termState t).tape_no ≠ z.tape_no → z.tape_no ≠ e.1.tape_no →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            Triple r.2 e.1 z 0#i64 ∧ Triple r.2 z e.1 0#i64 := by
  intro l iter hiter self nr overlaps r h hinv hx e he p hp t ht hpos z hz htm hne hzne hlo hhi
  exact ins_pos0_both ismap l iter hiter self nr overlaps r h hinv e he p hp t ht hpos z
    (xTotal_triple hx htm hz hne) hlo hhi
    (MutexL_false_of_tape_ne e.1.tape_no e.1.tape_cell_state 0#i64 z hzne)

/-! ## §2b Shapes C/D: the *written* state's row chains into the term's

Shapes A/B chain an entry of the term state's row into the written state (§1, §2).  Shapes C/D chain
the other way — an entry `z` of the **written** state's row at offset `0` (shape C/D need `k = t.position`
resp. nothing at `t.position = 0`) is inherited by the *term state's* row (`transitionLoop0_zero_c`,
session 74's §6), and shape D is C swapped by `INV₀` (`transitionLoop0_zero_d`).  So the same
"one input triple at offset `0` gives both orientations" holds with the roles of the two states
exchanged — which is what covers a pair whose *new* endpoint is a `termState` rather than a written
state. -/

/-- **Both orientations of the term state's pair, from one input triple at offset `0`** (shapes C and
D): for a written-state entry `(out, ps)`, a product `p ∈ ps`, a term `t ∈ p._terms` at position `0`,
and an input triple `(out, z, 0)`, the phase's output holds `(termState t, z, 0)` **and**
`(z, termState t, 0)`. -/
theorem ins_pos0_both_inp (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        transition_overlaps_loop0 iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps →
        ∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps e.1 z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL (termState t).tape_no (termState t).tape_cell_state 0#i64 z = false →
            Triple r.2 (termState t) z 0#i64 ∧ Triple r.2 z (termState t) 0#i64 := by
  intro l iter hiter self nr overlaps r h hinv e he p hp t ht hpos z htri hlo hhi hmx
  refine ⟨(transitionLoop0_zero_c ismap l iter hiter self nr overlaps r h).2 e he p hp t ht hpos z
    htri hlo hhi hmx, ?_⟩
  exact (transitionLoop0_zero_d ismap l iter hiter self nr overlaps r h hinv).2 e he p hp t ht hpos z
    htri hlo hhi hmx

/-- **The same, with the input triple from `XTotal`** (the written state's row at offset `0` is free
for a cross-tape pair of occurring states), and the mutex discharged by cross-tape `z`. -/
theorem ins_pos0_both_inp_of_xTotal (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        transition_overlaps_loop0 iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps → XTotal overlaps →
        ∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState), StateMem overlaps e.1 → StateMem overlaps z →
            e.1.tape_no ≠ z.tape_no → z.tape_no ≠ (termState t).tape_no →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            Triple r.2 (termState t) z 0#i64 ∧ Triple r.2 z (termState t) 0#i64 := by
  intro l iter hiter self nr overlaps r h hinv hx e he p hp t ht hpos z hout hz hne hzne hlo hhi
  exact ins_pos0_both_inp ismap l iter hiter self nr overlaps r h hinv e he p hp t ht hpos z
    (xTotal_triple hx hout hz hne) hlo hhi
    (MutexL_false_of_tape_ne (termState t).tape_no (termState t).tape_cell_state 0#i64 z hzne)

/-! ## §3 The restated residue, and the s69 split at that level

The three residues of the split, with the phase input's two invariants (`XTotal` and `INV0`) among
their hypotheses — those are the fixpoint's (`OffZeroAccFixpointSpecs.XAll`,
`OffZeroAccFixpointI0Specs.IAll`), not residues, and they are what makes the input triple free. -/

/-- **`NewPairsIns` with the phase input's invariants.**  `OffZeroAccNewPairsInsSpecs.NewPairsIns`
plus `XTotal`/`INV0` of the phase's *input*: the one-new half needs an input triple at offset `0`
(§2), and those two invariants are where it comes from. -/
def NewPairsInsX (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps = Result.ok (nrip1, ov1) →
    XTotal st.tape_overlaps → INV0 st.tape_overlaps →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      Triple ov1 p q 0#i64

/-- **The one-new half with the phase input's invariants** (`NewPairsInsOldNew` +
`XTotal`/`INV0`).  Its hypotheses are `NewPairsInsOldNew`'s, so the residue below does not weaken
them; what it adds is the product-level *witness* the container layer cannot supply. -/
def NewPairsInsOldNewX (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps = Result.ok (nrip1, ov1) →
    XTotal st.tape_overlaps → INV0 st.tape_overlaps →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      ((StateMem st.tape_overlaps p ∧ ¬ StateMem st.tape_overlaps q ∧
          AllowedRound st.tape_overlaps sw.entries q) ∨
        (StateMem st.tape_overlaps q ∧ ¬ StateMem st.tape_overlaps p ∧
          AllowedRound st.tape_overlaps sw.entries p)) →
      Triple ov1 p q 0#i64

/-- **The both-new half with the phase input's invariants** (`NewPairsInsBothNew` +
`XTotal`/`INV0`; both are unused by the half — ho‑64/65's "two rounds composed" — but the split
below is stated uniformly in one hypothesis list, and an unused hypothesis only makes a residue
weaker). -/
def NewPairsInsBothNewX (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps = Result.ok (nrip1, ov1) →
    XTotal st.tape_overlaps → INV0 st.tape_overlaps →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      (¬ StateMem st.tape_overlaps p ∨ ¬ StateMem st.tape_overlaps q) →
      AllowedRound st.tape_overlaps sw.entries p →
      AllowedRound st.tape_overlaps sw.entries q →
      Triple ov1 p q 0#i64

/-- **The restated one-new residue** (session 69's finding note, step 2, with all four shapes).  For a
cross-tape pair of the insertion phase's output with one endpoint old and the other new, one of the
two **product-level** witnesses holds:

* the new endpoint is a state the phase *writes*, and a product writing it has a term `t` at
  position `0` whose `termState t` occurs in the phase's input, on a tape other than the old
  endpoint's (shapes A/B, §1/§2);
* the new endpoint is the `termState t` of a term `t` at position `0` of a product writing a state
  `out`, and the old endpoint is an entry of `out`'s row at offset `0` in the phase's input (shapes
  C/D, §2b).

Both are "there is a position-`0` term of the written state's product, and the input relates the old
endpoint to one of the two states it chains" — the disjunction is what makes the residue cover a pair
whose new endpoint is a `termState` as well as one whose new endpoint is a written state.

That datum is the product layer's, not the containers': `p`, `q` are placed by
`transitionLoop0_stateMem` (`RoundState` — written state or `termState` — or an entry of such a
state's row), and none of `StateMem`, `AllowedRound`, `Wf` or `XTotal` says anything about the terms of
the product that writes the new endpoint.  With it in hand the pair's offset-`0` triples are
`ins_pos0_both_of_xTotal`'s (`(termState t).tape_no ≠ z.tape_no` is what makes the input triple free,
`z.tape_no ≠ out.tape_no` is free from the pair). -/
def InsOldNewPos0 (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter)
    (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    transition_overlaps_loop0 iter0 self istm nrip0 st.tape_overlaps = Result.ok (nrip1, ov1) →
    XTotal st.tape_overlaps → INV0 st.tape_overlaps →
    ∀ (p q : MTState), StateMem ov1 p → StateMem ov1 q → p.tape_no ≠ q.tape_no →
      ((StateMem st.tape_overlaps p ∧ ¬ StateMem st.tape_overlaps q ∧
          AllowedRound st.tape_overlaps sw.entries q) ∨
        (StateMem st.tape_overlaps q ∧ ¬ StateMem st.tape_overlaps p ∧
          AllowedRound st.tape_overlaps sw.entries p)) →
      ((∃ (out : MTState) (ps : BSSet) (pr : MTP) (t : MTT) (z : MTState),
          (out, ps) ∈ iter0.entries ∧ pr ∈ ps.elems ∧ t ∈ pr._terms.val ∧ t.position = 0#i64 ∧
            StateMem st.tape_overlaps z ∧ StateMem st.tape_overlaps (termState t) ∧
            (termState t).tape_no ≠ z.tape_no ∧
            ((out = p ∧ z = q) ∨ (out = q ∧ z = p))) ∨
        (∃ (out : MTState) (ps : BSSet) (pr : MTP) (t : MTT) (z : MTState),
          (out, ps) ∈ iter0.entries ∧ pr ∈ ps.elems ∧ t ∈ pr._terms.val ∧ t.position = 0#i64 ∧
            StateMem st.tape_overlaps out ∧ StateMem st.tape_overlaps z ∧
            out.tape_no ≠ z.tape_no ∧ z.tape_no ≠ (termState t).tape_no ∧
            ((termState t = p ∧ z = q) ∨ (termState t = q ∧ z = p))))

/-- **The residue implies the one-new half** (§2 at the witness). -/
theorem newPairsInsOldNewX_of_pos0 (self : MTB) (verbose : Bool)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hpos0 : InsOldNewPos0 self verbose) :
    NewPairsInsOldNewX self verbose := by
  intro st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne hcase
  rcases hpos0 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne hcase with
    ⟨out, ps, pr, t, z, he, hpr, ht, hpos, hz, htm, hneT, hwhich⟩ |
    ⟨out, ps, pr, t, z, he, hpr, ht, hpos, hout, hz, hneO, hneT, hwhich⟩
  · -- shapes A/B: the pair is the written state and an entry of the term state's row
    have hzne : z.tape_no ≠ out.tape_no := by
      rcases hwhich with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hne.symm
      · rw [h1, h2]; exact hne
    have hboth := ins_pos0_both_of_xTotal istm iter0.entries iter0 rfl self nrip0 st.tape_overlaps
      (nrip1, ov1) hloop hinv0 hx (out, ps) he pr hpr t ht hpos z hz htm hneT hzne hlo hhi
    rcases hwhich with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hboth.1
    · rw [← h1, ← h2]; exact hboth.2
  · -- shapes C/D: the pair is the term state and an entry of the written state's row
    have hboth := ins_pos0_both_inp_of_xTotal istm iter0.entries iter0 rfl self nrip0
      st.tape_overlaps (nrip1, ov1) hloop hinv0 hx (out, ps) he pr hpr t ht hpos z hout hz hneO hneT
      hlo hhi
    rcases hwhich with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hboth.1
    · rw [← h1, ← h2]; exact hboth.2

/-- **The s69 split at the `XTotal`/`INV0` level**: the restated one-new residue and the both-new half
give `NewPairsInsX` (`OffZeroAccNewPairsInsCasesSpecs.newPairsIns_of_cases`'s proof, with the two
invariants threaded). -/
theorem newPairsInsX_of_pos0 (self : MTB) (verbose : Bool)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hpos0 : InsOldNewPos0 self verbose) (h2 : NewPairsInsBothNewX self verbose) :
    NewPairsInsX self verbose := by
  have h1 : NewPairsInsOldNewX self verbose := newPairsInsOldNewX_of_pos0 self verbose hlo hhi hpos0
  intro st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne hnew
  have hp' := transitionLoop0_stateMem istm sw.entries iter0 hentries self nrip0
    st.tape_overlaps (nrip1, ov1) hloop p hp
  have hq' := transitionLoop0_stateMem istm sw.entries iter0 hentries self nrip0
    st.tape_overlaps (nrip1, ov1) hloop q hq
  rcases hp' with hsp | hsp
  · rcases hq' with hsq | hsq
    · rcases hnew with h | h
      · exact absurd hsp h
      · exact absurd hsq h
    · have hnq : ¬ StateMem st.tape_overlaps q := by
        rcases hnew with h | h
        · exact absurd hsp h
        · exact h
      exact h1 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne
        (Or.inl ⟨hsp, hnq, hsq⟩)
  · rcases hq' with hsq | hsq
    · have hnp : ¬ StateMem st.tape_overlaps p := by
        rcases hnew with h | h
        · exact h
        · exact absurd hsq h
      exact h1 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne
        (Or.inr ⟨hsq, hnp, hsp⟩)
    · exact h2 st sw istm nrip0 iter0 nrip1 ov1 hentries hloop hx hinv0 p q hp hq hne hnew hsp hsq

end AutomataBuilder.OffZeroAccNewPairsInsPos0Specs
