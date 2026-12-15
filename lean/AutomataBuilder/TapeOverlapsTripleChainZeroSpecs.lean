/-
The insertion phase at **position `0`**: the row of the state a product writes inherits the row of
its position-`0` term's state, at offset `0` — verbatim.

`TapeOverlapsTripleChainRoundSpecs.transitionLoop0_chain` carries the *chained* triple
`(output_state, z, sso)` with `sso = -. (-. t.position) + k`.  For the pairs `NewPairsIns` asks
about every offset involved is `0`: the term sits at position `0`, the round's input already holds the
pair at offset `0`, and `-. 0 + 0 = 0`.  This module fixes that instantiation for the **insertion
phase alone** — no deletions, no whitelist (those are one step later, in
`OutputPathGluePairsSpecs.chained_pair_of_round`):

| lemma | content |
|---|---|
| `neg_zero_i64` / `zero_add_zero_i64` | the two offset facts (`-. 0 = 0`, `0 + 0 = 0`) |
| `MutexL_false_of_tape_ne` | the loop's inline mutex test is `false` for any **cross-tape** pair, at any offset |
| **`propagate_overlap_pos0`** | the single `propagate_overlap` call: a position-`0` term's row at offset `0` is inherited by the output state's row |
| **`transitionLoop0_chain_zero`** | the same for the round's whole insertion phase `transition_overlaps_loop0`: for `(out, ps) ∈ sw.entries`, `p ∈ ps`, `t ∈ p._terms`, `t.position = 0`, `Triple ov0 (termState t) z 0` and `0` inside the extent window ⇒ `Triple ov1 out z 0` |

### Why this is the container half of `NewPairsInsOldNew`

`OffZeroAccNewPairsInsCasesSpecs.NewPairsInsOldNew` asks: an old endpoint `p` and a new endpoint `q`
of the insertion phase's output, both occurring there, are an offset-`0` triple of that output.
`TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_stateMem` places `q` (`RoundState` or an entry of
such a state's row).  `tape_overlaps.rs`'s `insert_overlaps_for(src, tgt, off)` inserts, for each `z`
of `tgt`'s row at offset `k` with `off + k` inside the window, **two** triples (`tape_overlaps.rs:415`
and `:428`):

    (src, z, off + k)      and      (z, src, -off)

and `propagate_overlap(src, tgt, off)` runs it twice (`(inp, out, -.t.position)` then
`(out, inp, t.position)`, `tape_overlaps.rs:324-353`).  So an offset-`0` triple of the insertion
phase has one of **four** shapes, all chained through a term `t` of a product writing `out`:

| shape | triple | offset `0` needs |
|---|---|---|
| A (`out`'s, second call, first orientation) | `(out, z, t.position + k)`, `z ∈ inp`'s row at `k` | `k = -. t.position` |
| B (second call, mirror) | `(z, out, -. t.position)`, `z ∈ inp`'s row at `k` | `t.position = 0` |
| C (first call, first orientation) | `(inp, z, -. t.position + k)`, `z ∈ out`'s row at `k` | `k = t.position` |
| D (first call, mirror) | `(z, inp, t.position)`, `z ∈ out`'s row at `k` | `t.position = 0` |

Note the mirrors use the *call's* offset, not the shifted one (`-offset`, not `-(off + k)`), so at
`t.position = 0` **shapes B and D need no condition on `k` at all** — while A and C need `k = 0`.
This module proves A at `t.position = k = 0`.  The mirrors B/D are not covered by any chain lemma
above (the loop's second `insert_direct_overlap` write has its own ladder):
`TapeOverlapsTripleChainMirrorSpecs.insertOverlapsForLoop3_ins_mirror` is its first two rungs, and
`/workspace/summaries/claim2_shape_b_mirror_finding.md` states the rest — note that the *existence*
of the mirror triple is not free (the loop's `contains` test and `insert_direct_overlap`'s early
return both skip it when the first-orientation pair is already there), so its conclusion is the
disjunction `Triple r z src i1 ∨ Triple R0 src z sso`.

**At offset `0` there is a shortcut, and it is the one the round takes.**
`TapeOverlapsTripleChainMirrorSpecs` §6 proves that the round's insertion phase preserves the
symmetry invariant `INV₀ R := ∀ u v, (u,v,0) ∈ R → (v,u,0) ∈ R`, and at offset `0` a chain shape
and its mirror are each other's **swap** — so shape B is `transitionLoop0_chain_zero` (shape A)
applied and then swapped by `INV₀` of the output: no `mtStateBEq`/`HTME` side condition, no coupling
and no disjunction.  See `TapeOverlapsTripleChainZeroMirrorSpecs`
(`propagate_overlap_pos0_mirror`, `transitionLoop0_zero_mirror`, and `round_symm0` for the whole
round including the deletions and the whitelist).  Shapes C/D (`inp`'s row) are **not** swaps of A
and still need their own rung there.

The container layer therefore fixes *which* input pairs each shape chains, and cannot supply the
term: what is left is the product-layer fact that a product has, on the tape it pairs on, a term at
a given `position` whose term state's row holds the old endpoint (ho‑59's "position-`0` term in a
writing rule" is its `position = 0` fragment, what `OutputPathGluePairsSpecs.chained_pair_of_round`
takes as its `hpos`/`ht`, and what `/workspace/measure58/pos0.py` measures).  With the fixpoint's
`XTotal` in hand that input triple is *free* for cross-tape pairs, which is why the one-new residue
should be stated with `XTotal` in its hypotheses — see
`/workspace/summaries/claim2_newpairs_ins_oldnew_finding.md` (session 69).

Session 75 put both pieces in one lemma: `OffZeroAccNewPairsInsPos0Specs.ins_pos0_both` is
`transitionLoop0_chain_zero` *and* its `INV₀` swap (shape B, from
`TapeOverlapsTripleChainZeroMirrorSpecs`) — so one input triple at position `0` gives both
orientations of the output pair — and `ins_pos0_both_of_xTotal` is the same with that triple free
and the mutex test discharged.
-/
import AutomataBuilder.TapeOverlapsTripleChainRoundSpecs
import AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL)
open AutomataBuilder.TapeOverlapsTripleChainRoundSpecs (transitionLoop0_chain)

namespace AutomataBuilder.TapeOverlapsTripleChainZeroSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet

/-! ## §0 The two offset facts and the mutex test -/

/-- `-. 0 = 0` (the round's `-term.position` when the term sits at position `0`). -/
theorem neg_zero_i64 : (-. (0#i64) : Result Std.I64) = Result.ok 0#i64 := by
  rw [show (-. (0#i64) : Result Std.I64) = IScalar.neg 0#i64 from rfl]
  unfold IScalar.neg
  rfl

/-- `0 + 0 = 0` (the chained offset at position `0`). -/
theorem zero_add_zero_i64 : ((0#i64 + 0#i64 : Result Std.I64) = Result.ok 0#i64) := rfl

/-- **The mutex test is free for cross-tape pairs.**  `MutexL` is `true` only at offset `0`, for
differing cell states on the *same* tape, so any pair of states on different tapes passes it at every
offset — which is exactly the case `NewPairsIns` is about (`p.tape_no ≠ q.tape_no`). -/
theorem MutexL_false_of_tape_ne (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState)
    (h : w.tape_no ≠ i) : MutexL i scs sso w = false := by
  unfold MutexL
  by_cases hs : sso = 0#i64
  · rw [if_pos hs]
    by_cases hc : (w.tape_cell_state != scs) = true
    · rw [if_pos hc]
      simp [h]
    · rw [if_neg hc]
  · rw [if_neg hs]

/-! ## §1 The insertion phase at position `0` -/

/-- **A position-`0` term's row at offset `0` is inherited by the state the product writes.**  The
`propagate_overlap` call the round makes for a term `t` inserts `(out, z, -. (-. t.position) + k)`
for each `z` in `termState t`'s row at offset `k`; at `t.position = 0` and `k = 0` that is
`(out, z, 0)` — the `insert_direct_overlap` whose offset arithmetic the chain lemma carries. -/
theorem propagate_overlap_pos0 (self : TO) (inp out : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self inp out off lo hi
      = Result.ok r)
    (hoff : off = 0#i64)
    (z : MTState)
    (htri : Triple self inp z 0#i64)
    (hlo : lo.val ≤ 0) (hhi : 0 ≤ hi.val)
    (hmx : MutexL out.tape_no out.tape_cell_state 0#i64 z = false) :
    Triple r.2 out z 0#i64 := by
  subst hoff
  have htri' : Triple self ⟨inp.tape_no, inp.tape_cell_state⟩ z 0#i64 := htri
  exact AutomataBuilder.TapeOverlapsTripleChainSpecs.propagate_overlap_ins self inp out 0#i64 lo hi
    r h z 0#i64 0#i64 0#i64 htri' neg_zero_i64 zero_add_zero_i64 hlo hhi hmx

/-- **The round's insertion phase inherits a position-`0` term's row at offset `0`.**  For a
`states_written` entry `(out, ps)`, a product `p ∈ ps`, a term `t ∈ p._terms` at position `0`, and an
input triple `(termState t, z, 0)`, the insertion phase's output holds `(out, z, 0)` — provided `0`
lies inside the builder's extent window (what makes the loop visit offset `0`) and the pair passes the
loop's mutex test (free for cross-tape `z`, `MutexL_false_of_tape_ne`). -/
theorem transitionLoop0_chain_zero (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
        ∀ (z : MTState),
          Triple overlaps (termState t) z 0#i64 →
          self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
          MutexL e.1.tape_no e.1.tape_cell_state 0#i64 z = false →
          Triple r.2 e.1 z 0#i64 := by
  intro l iter hiter self nr overlaps r h e he p hp t ht hpos z htri hlo hhi hmx
  exact (transitionLoop0_chain ismap l iter hiter self nr overlaps r h).2 e he p hp t ht 0#i64
    (by rw [hpos]; exact neg_zero_i64) z 0#i64 0#i64 0#i64 htri neg_zero_i64 zero_add_zero_i64
    hlo hhi hmx

end AutomataBuilder.TapeOverlapsTripleChainZeroSpecs
