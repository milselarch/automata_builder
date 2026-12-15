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
such a state's row).  The insertion can put an offset-`0` triple on the relation in exactly two
shapes, and both are chained through the *product's* terms:

* **shape A** (`propagate_overlap`'s second call, walking the term's row): `(out, z, t.position + k)`
  from `Triple ov0 (termState t) z k` — offset `0` needs `k = -. t.position`, and this module proves
  the `t.position = k = 0` instance;
* **shape B** (`propagate_overlap`'s first call, walking `out`'s row): the mirrored pair
  `(z, inp, ·)`/`(inp, z, ·)` at `-. t.position + k'`, i.e. offset `0` needs the input row of `out` to
  hold `z` at offset `t.position` — the *term's own position*, again a product-layer quantity.

So the container layer fixes *what offsets* the input has to supply (`± t.position`), and cannot
supply the term: what is left is the product-layer fact that a product has, on the tape it pairs on,
a term whose `position` matches the offset at which the input relation holds the pair.  Its
`position = 0` fragment ("position-`0` term in a writing rule", ho‑59) is exactly what
`OutputPathGluePairsSpecs.chained_pair_of_round` takes as its `hpos`/`ht` and what
`/workspace/measure58/pos0.py` measures; it is **not** a container fact.  See
`/workspace/summaries/claim2_newpairs_ins_oldnew_finding.md` (session 69) for the full argument,
including why `NewPairsInsOldNew` as posed (occurrence hypotheses only) should be re-stated over the
map's products and terms rather than over `AllowedRound`.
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
