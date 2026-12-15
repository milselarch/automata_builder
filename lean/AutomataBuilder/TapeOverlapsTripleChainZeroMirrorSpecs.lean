/-
The mirror shapes of `TapeOverlapsTripleChainZeroSpecs` — B and D — at **offset `0`**, from the
symmetry invariant.

Session 73 proved that the offset-`0` symmetry

    INV₀ R  :  ∀ u v, Triple R u v 0 → Triple R v u 0

is *preserved* by the whole insertion code (`TapeOverlapsTripleChainMirrorSpecs` §2b), and session
74 that the round's insertion phase preserves it too (`...MirrorSpecs` §6,
`transitionLoop0_symm0`).  That is all the mirror shapes need: at position `0` the chain lemma's
triple and the mirror triple are **each other's swap** —

| shape | chain lemma gives | mirror shape is |
|---|---|---|
| A (`out`'s row, first orientation) | `(out, z, 0)` | B `(z, out, 0)` |
| C (`inp`'s row, first orientation) | `(inp, z, 0)` | D `(z, inp, 0)` |

— so `INV₀` of the output relation turns A into B and C into D, with **no** `mtStateBEq` / `HTME`
side conditions, no coupling hypothesis, and no `z = src` case analysis.  That is why this module is
two lemmas rather than a second copy of the chain ladder: the ladder is already there
(`TapeOverlapsTripleChainZeroSpecs`), and the invariant is the only extra input.

| lemma | content |
|---|---|
| `propagate_overlap_pos0_mirror` | **shape B for one `propagate_overlap` call** at offset `0`: `(termState t, z, 0)` ⇒ `(z, out, 0)` — `propagate_overlap_pos0` (shape A) plus `propagate_overlap_symm0` |
| `transitionLoop0_zero_mirror` | **shape B for the round's insertion phase**: `(termState t, z, 0)` ⇒ `(z, e.1, 0)`, and `INV₀` carried from the phase's input to its output — `transitionLoop0_chain_zero` plus `transitionLoop0_symm0` |

`TapeOverlapsTripleChainZeroSpecs`'s shapes B/D were stated as disjunctions
(`Triple r.2 z T 0 ∨ Triple R0 T z 0`) because the route through
`insert_overlaps_for_ins_mirror_pos0`/`propagate_overlap_ins_mirror_pos0` can land in `R0` (the
loop's `contains` short-circuit, `z = src`).  With `INV₀` the right disjunct is never needed — a pair
that is already there *is* its own mirror — so the statements below are outright triples.  A consumer
holding the disjunctive form loses nothing: `Or.inl` is the lemma's conclusion.

Shape C/D (`inp`'s row) are `transitionLoop0_chain_zero`'s twin with the roles of the written state
and the term state exchanged, and the chain ladder has no rung for it (its §1–§5 all chain through
the *input* row into the *written* state).  Shape D at offset `0` therefore still needs that rung.
-/
import AutomataBuilder.TapeOverlapsTripleChainZeroSpecs
import AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL)
open AutomataBuilder.TapeOverlapsTripleChainZeroSpecs (propagate_overlap_pos0
  transitionLoop0_chain_zero)
open AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs (propagate_overlap_symm0
  transitionLoop0_symm0)

namespace AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet

/-- **Offset-`0` symmetry** of a relation: the invariant the insertion code preserves. -/
abbrev INV0 (R : TO) : Prop := ∀ (u v : MTState), Triple R u v 0#i64 → Triple R v u 0#i64

/-! ## §1 One `propagate_overlap` call: shape B at offset `0` -/

/-- **Shape B for a single `propagate_overlap` call.**  At `off = 0` a position-`0` term's row at
offset `0` is inherited *in the mirror orientation*: `(termState t, z, 0)` gives `(z, out, 0)`.
`propagate_overlap_pos0` (shape A) supplies `(out, z, 0)` under the same hypotheses, and
`propagate_overlap_symm0` is `INV₀` of the call's result — no mutex/`mtStateBEq` condition on the
mirror itself. -/
theorem propagate_overlap_pos0_mirror (self : TO) (inp out : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self inp out off lo hi
      = Result.ok r)
    (hoff : off = 0#i64)
    (z : MTState)
    (htri : Triple self inp z 0#i64)
    (hlo : lo.val ≤ 0) (hhi : 0 ≤ hi.val)
    (hmx : MutexL out.tape_no out.tape_cell_state 0#i64 z = false)
    (hinv : INV0 self) :
    Triple r.2 z out 0#i64 :=
  propagate_overlap_symm0 self inp out off lo hi r h hinv out z
    (propagate_overlap_pos0 self inp out off lo hi r h hoff z htri hlo hhi hmx)

/-! ## §2 The round's insertion phase: shape B at offset `0` -/

/-- **Shape B for the round's insertion phase** (`transition_overlaps_loop0`).  For a
`states_written` entry `(out, ps)`, a product `p ∈ ps`, a term `t ∈ p._terms` at position `0`, an
input triple `(termState t, z, 0)` and offset `0` inside the extent window, the phase's output holds
`(z, out, 0)`: `transitionLoop0_chain_zero` gives `(out, z, 0)` and the phase preserves offset-`0`
symmetry (`transitionLoop0_symm0`), which the caller supplies for the phase's input relation.

The conclusion is the whole `INV₀` of the output as well, so rounds can be chained: the next round
needs the same hypothesis. -/
theorem transitionLoop0_zero_mirror (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps →
        INV0 r.2 ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps (termState t) z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL e.1.tape_no e.1.tape_cell_state 0#i64 z = false →
            Triple r.2 z e.1 0#i64) := by
  intro l iter hiter self nr overlaps r h hinv
  refine ⟨transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv,
    fun e he p hp t ht hpos z htri hlo hhi hmx =>
      transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv e.1 z
        (transitionLoop0_chain_zero ismap l iter hiter self nr overlaps r h e he p hp t ht hpos
          z htri hlo hhi hmx)⟩

end AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs
