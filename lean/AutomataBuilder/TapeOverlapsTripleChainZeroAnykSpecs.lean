/-
The **shape B/D rung at a nonzero input offset**: the pieces, and the arithmetic.

`TapeOverlapsTripleChainZeroSpecs`/`...ZeroMirrorSpecs` handle a position-`0` term whose *input*
triple is at offset `0`: shapes A/C at `k = 0`, shapes B/D by `INV₀` of those.  But the mirror insert
is at the **call's** offset, not the shifted one

    insert_direct_overlap (target_overlap_state) (source_state) (-offset)      (tape_overlaps.rs:428)

so at `t.position = 0` (call offset `0`) it inserts the pair at offset **`0`** for *every* `z` in the
term state's row at *any* offset `k` inside the extent window — a case `XTotal` does not name, since
`XTotal` only speaks about offset `0`.  Session 76's measurement (`measure58/pos0d.py`, `pos0e.py`,
`pos0f.py`) found it: of 1906 one-old/one-new cross-tape pairs, 1894 are covered by the proved shapes
and **12 are covered only here** — 6 with the term state *equal* to the old endpoint (a reflexive
`(z, z, 0)` triple) and 6 with a different state on the old endpoint's tape (only `k = -1` works) —
and none by neither, so `OffZeroAccNewPairsInsPos0Specs.InsOldNewPos0` is **false as stated**
(`summaries/claim2_ins_pos0_anyk_finding.md`).

This module holds the rung's ingredients that are independent of the loop structure:

| lemma | content |
|---|---|
| **`zero_add_i64`** | `0 + k = ok k` — the arithmetic the rung needs (`TapeOverlapsTripleChainZeroSpecs` only had `0 + 0`) |
| `MutexL_false_of_off_ne` | the mutex test is `false` at every nonzero offset |
| `mtStateBEq_false_of_tape_ne` | `insert_overlaps_for_ins_mirror`'s `hneZ`, from cross-tape |
| `HTME_comm` / `HTME_false_of_tape_ne` | the same for its `hmirZ` (`HTME` is symmetric in its two states) |

**What is not here, and why:** the rung itself is *not* a one-shot triple.  The loop's `contains`
short-circuit (`if row(src, sso) ∋ z then continue`, `tape_overlaps.rs:399-404`) skips **both** inserts,
so a propagate-level lemma reads

    Triple r.2 z out 0 ∨ Triple self2 out z k          (`self2` = the relation at the call)

and the second disjunct is about an *intermediate* relation, not the phase's input — so it cannot be
discharged by `¬ StateMem st out` at the ladder's end.  The rung has to be stated as the **closure
invariant**

    ∀ w o, w.tape_no ≠ out.tape_no → Triple ov out w o → Triple ov w out 0

which *is* maintainable (every pair the propagate call adds with source `out` is either at offset `0`
or comes with its offset-`0` partner: the loop's forward insert at `sso` is accompanied by
`insert_direct_overlap z out (-offset) = (z, out, 0)`, and `insert_direct_overlap` writes both
orientations — `TapeOverlapsTripleChainMirrorSpecs.insert_direct_overlap_pair` is the per-insert form
of that), and whose base case is vacuous exactly when `out` does not occur in the phase's input.  See
the finding note for the ladder plan.
-/
import AutomataBuilder.TapeOverlapsTripleChainZeroSpecs
import AutomataBuilder.KeyEqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL HTME_of_MutexL)
open AutomataBuilder.TapeOverlapsTripleChainZeroSpecs (MutexL_false_of_tape_ne neg_zero_i64)

namespace AutomataBuilder.TapeOverlapsTripleChainZeroAnykSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 The arithmetic and the two side conditions -/

/-- **`0 + k = k`** for `i64`: `IScalar.add` is `tryMk ty (x.val + y.val)`, and `k` is already inside
the bounds (its value is `k.bv.toInt`). -/
theorem zero_add_i64 (k : Std.I64) : ((0#i64 + k : Result Std.I64) = Result.ok k) := by
  have h := IScalar.add_equiv (0#i64) k
  simp only [IScalar.val] at h
  split at h
  · rename_i z heq
    rw [Result.match.isOk] at heq
    have hbv : z = k := by
      have h' := h.2.2
      simp only [IScalar.zero_bv, BitVec.zero_add] at h'
      exact IScalar.eq_equiv_bv_eq _ _ |>.2 h'
    rw [heq, hbv]
  · rename_i e f heq
    rw [Result.match.isVis] at heq
    exfalso
    have h0 : (0#i64 : IScalar IScalarTy.I64).bv.toInt = 0 := by simp [IScalar.zero_bv]
    have hb1 : -(2^63:Int) ≤ (k : Int) := by
      show -(2^63:Int) ≤ (k.bv.toInt : Int)
      simpa [IScalarTy.numBits] using BitVec.le_toInt (x := k.bv)
    have hb2 : (k : Int) < 2^63 := by
      show (k.bv.toInt : Int) < 2^63
      simpa [IScalarTy.numBits] using BitVec.toInt_lt (x := k.bv)
    rw [h0] at h
    simp only [IScalarTy.numBits] at h
    norm_num at h
    omega
  · exact absurd h (by simp)

/-- **The mutex test is `false` at every nonzero offset.** -/
theorem MutexL_false_of_off_ne (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState)
    (h : sso ≠ 0#i64) : MutexL i scs sso w = false := by
  unfold MutexL
  rw [if_neg h]

/-- **`mtStateBEq` is `false` for states on different tapes.** -/
theorem mtStateBEq_false_of_tape_ne (a b : MTState) (h : a.tape_no ≠ b.tape_no) :
    KeyEqSpecs.mtStateBEq a b = false := by
  by_cases hb : KeyEqSpecs.mtStateBEq a b = true
  · have hab : a = b := (KeyEqSpecs.mtStateBEq_iff a b).1 hb
    exact absurd (by rw [hab]) h
  · simpa using hb

/-- **`has_tape_mutual_exclusion` is symmetric in its two states** (its offset is the same). -/
theorem HTME_comm (a b : MTState) (off : Std.I64) :
    HTME a b off = HTME b a off := by
  unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  by_cases h1 : a.tape_no = b.tape_no
  · have h2 : b.tape_no = a.tape_no := h1.symm
    rw [if_pos h1, if_pos h2]
    by_cases hc : a.tape_cell_state = b.tape_cell_state
    · have hc' : b.tape_cell_state = a.tape_cell_state := hc.symm
      rw [if_neg (by simp [bne_iff_ne, hc]), if_neg (by simp [bne_iff_ne, hc'])]
    · have hc' : ¬ b.tape_cell_state = a.tape_cell_state := fun h' => hc h'.symm
      rw [if_pos (by simp [bne_iff_ne, hc]), if_pos (by simp [bne_iff_ne, hc'])]
  · have h2 : ¬ b.tape_no = a.tape_no := fun h' => h1 h'.symm
    rw [if_neg h1, if_neg h2]

/-- **The mirror's mutex side condition is free for cross-tape states.** -/
theorem HTME_false_of_tape_ne (a b : MTState) (off : Std.I64) (h : a.tape_no ≠ b.tape_no) :
    HTME a b off = Result.ok false := by
  rw [HTME_comm a b off]
  refine HTME_of_MutexL b.tape_no b.tape_cell_state off a ?_
  exact MutexL_false_of_tape_ne b.tape_no b.tape_cell_state off a h

end AutomataBuilder.TapeOverlapsTripleChainZeroAnykSpecs
