/-
The **invariants `insert_direct_overlap` preserves**, and their behaviour under one write-back
(handover item 1 of session 49).

`OverlapAssertTotalSpecs` proved that the two `debug_assert!`s inside
`insert_direct_overlap` (`validate_mutual_overlaps_for`, `validate_symmetric_overlaps_for`) return
their `ok` values as soon as the relation satisfies the property each of them checks.  This module
fixes the vocabulary of those properties, so the next step (`insert_direct_overlap`'s own
`Ok`-form) is a statement about *named* predicates:

| name | content |
|---|---|
| `MutexOK r` | no offset-`0` triple of `r` joins two mutually exclusive states (the first assertion) |
| `SymOK r` | every triple `(s, x, o)` has a mirror `(x, s, i)` at the code's own negation `i` (the second assertion) |
| `RowFun r` | each row of `r` is duplicate-free in its offsets (the bridge from the row *iteration* the assertion walks to the `lookupBy` form of the two invariants; see `lookupBy_eq_of_mem`) |
| `Good r` | `MutexOK r ∧ SymOK r` |
| `NegSpec` | the Rust `Neg<i64>` **axiom** is total, involutive, and zero-preserving |

Three findings are baked into those definitions:

* the negated offset is the *axiom* `Shared0I64.Insts.CoreOpsArithNegI64.neg` (session 49), so the
  mirror's offset is an existential `i` with `neg o = ok i`, and the caller must supply totality,
  involution (`insert` writes both `(src,tgt,off)` and `(tgt,src,i)`, so the second one's mirror
  has to be at `neg i`) and `i = 0 ↔ off = 0` (otherwise the symmetric write puts a triple at
  offset `0` whose pair the mutex gate never checked — `HTME_zero_comm` below is what closes that
  case);
* `RowFun` is unavoidable because the symmetric assertion walks the row's *entry list* while
  `SymOK` talks about `lookupBy` (which is first-match);
* `MutexOK`/`SymOK` are **monotone in the relation**: a write-back of the set it read changes
  nothing (`touchBack_triple_idem`), and a write-back that only *adds* members preserves both as
  long as the added members are fine (`touchBack_triple_forward` splits exactly those two cases).

What is left for the next session: `SymOK` under the two set-inserting writes (they must be done
*together*: the mirror of `(src,tgt,off)` is the second write's new triple), `RowFun`'s
preservation (the *strict* index form — the value form is not preserved by a slot-value
replacement, see `RowFun`'s docstring), and then the composite `insert_direct_overlap_ok` /
`Good`-preservation — see the handover.
-/
import AutomataBuilder.OverlapAssertTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple touch_triple_slot_iff)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)

namespace AutomataBuilder.OverlapInsertInvSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 The vocabulary -/

/-- **The Rust `Neg<i64>` axiom behaves like `i64::neg`** where it succeeds: it is total (the Rust
one panics only at `i64::MIN`), involutive, and maps `0` to `0` and only `0` to `0`.  Everything
about the insertion step's offsets is stated against this. -/
def NegSpec : Prop :=
  (∀ off : Std.I64, ∃ i, Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i) ∧
    (∀ (off i : Std.I64), Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i →
      Shared0I64.Insts.CoreOpsArithNegI64.neg i = Result.ok off ∧ (i = 0#i64 ↔ off = 0#i64))

/-- **The first assertion's invariant**: no offset-`0` triple joins mutually exclusive states. -/
def MutexOK (r : TO) : Prop :=
  ∀ (s x : MTState), Triple r s x 0#i64 → HTME s x 0#i64 = Result.ok false

/-- **The second assertion's invariant**: every triple has a mirror triple at the code's
negation. -/
def SymOK (r : TO) : Prop :=
  ∀ (s x : MTState) (o i : Std.I64), Shared0I64.Insts.CoreOpsArithNegI64.neg o = Result.ok i →
    Triple r s x o → Triple r x s i

/-- **Every offset occurs at most once in a row.**  (The symmetric assertion iterates the row's
entry list; `MutexOK`/`SymOK` are stated with `lookupBy`, which is first-match, so the two only
meet on a row with no repeated offset.)

The *strict* (index) form is the one to preserve: the weaker form — `(o,v1) ∈ entries →
(o,v2) ∈ entries → v1 = v2`, which is what `OverlapAssertTotalSpecs.validate_symmetric_overlaps_for_ok`
takes — is implied (`RowFun_weak` below) but is **not** preserved by the write-back that replaces a
slot's value (`bm.entries.set j (off, x)`: the replaced entry and a duplicate elsewhere with the
same offset would then hold different values). -/
def RowFun (r : TO) : Prop :=
  ∀ (s : MTState) (om : OffMap), lookupBy mtStateBEq s r.overlaps.entries = some om →
    ∀ (i j : Nat) (o : Std.I64) (v v' : MTSSet),
      om.entries[i]? = some (o, v) → om.entries[j]? = some (o, v') → i = j

/-- The two assertion invariants together. -/
def Good (r : TO) : Prop := MutexOK r ∧ SymOK r

/-- **`RowFun` in the value form** `validate_symmetric_overlaps_for_ok` consumes: an offset that
occurs twice in a row's entry list occurs twice *with the same value*. -/
theorem RowFun_weak {r : TO} (h : RowFun r) {s : MTState} {om : OffMap}
    (hget : lookupBy mtStateBEq s r.overlaps.entries = some om) :
    ∀ (o : Std.I64) (v1 v2 : MTSSet), (o, v1) ∈ om.entries → (o, v2) ∈ om.entries → v1 = v2 := by
  intro o v1 v2 h1 h2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h2
  have hij : i = j := h s om hget i j o v1 v2 hi hj
  subst hij
  rw [hi] at hj
  exact (Prod.mk.injEq .. ▸ Option.some.inj hj).2

/-! ## §2 The mutual-exclusion gate at offset `0` is symmetric -/

/-- **`has_tape_mutual_exclusion` at offset `0` does not care about the argument order** (all three
conjuncts are symmetric there).  This is the case that the symmetric write's `i = 0` sub-case
needs: the gate only saw the pair at `off`, and the mirror triple lands at `0`. -/
theorem HTME_zero_comm (s x : MTState) :
    HTME s x 0#i64 = HTME x s 0#i64 := by
  show automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion s x 0#i64
      = automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion x s 0#i64
  unfold automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  by_cases h1 : s.tape_no = x.tape_no
  · have h1' : x.tape_no = s.tape_no := h1.symm
    rw [if_pos h1, if_pos h1']
    by_cases h2 : (s.tape_cell_state != x.tape_cell_state) = true
    · have h2' : (x.tape_cell_state != s.tape_cell_state) = true := by
        rw [bne_comm]; exact h2
      rw [if_pos h2, if_pos h2']
    · have h2' : (x.tape_cell_state != s.tape_cell_state) = false := by
        cases h : (x.tape_cell_state != s.tape_cell_state) with
        | false => rfl
        | true =>
          rw [bne_comm, h] at h2
          exact absurd h2 (by simp)
      rw [if_neg h2, if_neg (by rw [h2']; simp)]
  · have h1' : ¬ (x.tape_no = s.tape_no) := fun h => h1 h.symm
    rw [if_neg h1, if_neg h1']

/-! ## §3 What a write-back does to a triple -/

/-- **The two ways a write-back can hold a triple**: it was already there, or it is the written
slot (`(st, off)`) with a member of the set handed to the write-back. -/
theorem touchBack_triple_forward (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (s : MTState) (x : MTState) (o : Std.I64)
    (ht : Triple (tb y) s x o) :
    Triple self s x o ∨
      (mtStateBEq s st = true ∧ eqI64 o off = true ∧ x ∈ y.elems) := by
  by_cases hs : mtStateBEq s st = true
  · have hss : s = st := (mtStateBEq_iff s st).mp hs
    rw [hss] at hs ht ⊢
    by_cases ho : eqI64 o off = true
    · refine Or.inr ⟨hs, ho, ?_⟩
      have hoo : o = off := (eqI64_iff o off).mp ho
      rw [hoo] at ht
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff
        self st off bs tb h y x).mp ht
    · refine Or.inl ?_
      have ho' : eqI64 o off = false := by
        cases h' : eqI64 o off with
        | false => rfl
        | true => exact absurd h' ho
      exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_off_iff
        self st off bs tb h y x o ho').mp ht
  · refine Or.inl ?_
    have hne : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd h' hs
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_other_state_iff
      self st s off bs tb h y x o hne).mp ht

/-! ## §4 The invariants under a write-back of the set it read -/

/-- **A `touch` written straight back changes no triple** (`touchBack_triple_idem`), so it is the
identity on both invariants — every `touch`/write-back pair in `insert_direct_overlap` except the
two set-inserting ones. -/
theorem MutexOK_touch (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hok : MutexOK self) : MutexOK (tb bs) :=
  fun s x ht => hok s x
    ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem
      self st off bs tb h s x 0#i64).mp ht)

/-- The same for the symmetry invariant. -/
theorem SymOK_touch (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hok : SymOK self) : SymOK (tb bs) := by
  intro s x o i hneg ht
  exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem
      self st off bs tb h x s i).mpr
    (hok s x o i hneg
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem
        self st off bs tb h s x o).mp ht))

/-! ## §5 The mutex invariant under one set-inserting write-back -/

/-- **Writing `y` into the slot `(st, off)` keeps `MutexOK`** as long as the write-back is the only
change and every member of `y` is mutex-free with `st` at offset `0` (the only case that matters:
the new triples of the written slot). -/
theorem MutexOK_write (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (hok : MutexOK self)
    (hy : ∀ x : MTState, x ∈ y.elems → off = 0#i64 → HTME st x 0#i64 = Result.ok false) :
    MutexOK (tb y) := by
  intro s x ht
  rcases touchBack_triple_forward self st off bs tb h y s x 0#i64 ht with h1 | ⟨hs', ho, hx⟩
  · exact hok s x h1
  · have hss : s = st := (mtStateBEq_iff s st).mp hs'
    have hoo : off = 0#i64 := ((eqI64_iff 0#i64 off).mp ho).symm
    rw [hss]
    exact hy x hx hoo

end AutomataBuilder.OverlapInsertInvSpecs
