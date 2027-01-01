/-
The seed's coverage is **exactly** "`pw` is void at every tape": `hv` is not a hypothesis that can
be discharged, it *is* `hcov0`.

`OverlapSeedSpecs.covR_of_from_parts` produces `CovR pw self.initial_overlaps` from

    hv : ∀ t ∈ tape_nos.val, lookupBy eqU16 t pw.entries = some VOID_STATE

and session 121's handover flagged the question this module answers: is `hv` a residue a caller can
discharge, or is it the *content* of the seed's coverage?  It is the content, in the sharpest
possible sense:

| § | lemma | content |
|---|---|---|
| 1 | `hvOf_iff_covers_void` | `hv` is the same statement as "every `VoidIn tns` state is a `Covered` pair" — the shape `CovR`/`KeysCovered` reads the seed's states in |
| 2 | `hvOf_of_covR` | hence a relation that *has* the void states as keys and is covered forces `hv` (one instantiation of `KeysCovered`, no induction) |
| 3 | **`covR_of_from_parts_iff`** | **`CovR pw self.initial_overlaps ↔ hv`** at the builder `from_parts` builds, given only that the seed holds its own void states as keys (`hkey`) |
| 3 | **`not_covR_of_from_parts_of_write`** | so a `pw` that answers a *non-void* state on one of the builder's tapes **cannot** cover the seed: `hcov0` is unsatisfiable at the write table of any product that really writes |

The last row is the handover's item 1, resolved negatively: `hv` cannot be discharged for a general
`pw`, so the chain's base is not a premise a caller can supply.  `hkey` is a property of the
construction (the seed's loop1 inserts `(state, (tape_no, VOID_STATE))` at every offset it visits,
and `insert_direct_overlap` makes both endpoints keys), not of `pw`; §4 records the shape it has to
take, and what the degenerate exception is.

Why the *consumer* meets this: `Covered pw (t, c)` is `lookupBy eqU16 t pw.entries = some c` and a
`WriteMap` is a `BTreeMap U16 U32`, so a table answers **one state per tape**.  `CovR` at the seed
therefore says `pw` answers `VOID_STATE` on every one of the builder's tapes — a table that writes
nothing anywhere.  A product's table (a singleton `[(out.tape_no, out.tape_cell_state)]` for a
`reverse_state_eq_map` binding, or the one-entry-per-tape neutral table
`insert_neutral_product`/`_insert_writes` build) answers a real state on the tape the product
writes, so at such a `pw` the seed's `hcov0` is *false*; `hcov0` is only satisfiable at the all-void
neutral product (the combo of the void states), for which it is a theorem-shaped statement and
nothing else.  See `summaries/claim2_hv_finding.md` for the consequences and the two candidate
restatements.
-/
import AutomataBuilder.OverlapCovMapFixpointSpecs
import AutomataBuilder.OverlapSeedSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs (lookupBy eqU16)
open AutomataBuilder.OverlapKeySourceSpecs (VoidIn PWMap KeysCovered)
open AutomataBuilder.OverlapCovFixpointSpecs (CovR keysCovered_of_covR)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)

namespace AutomataBuilder.OverlapSeedCoverageSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder

/-- The seed's coverage premise, as a predicate: "`pw` answers the void state on every one of the
tapes `tns`". -/
def hvOf (pw : PWMap) (tns : List Std.U16) : Prop :=
  ∀ t ∈ tns, lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE

/-! ## §1 `hv` read as "`pw` covers the void states"

`VoidIn tns s` is `s = ⟨t, VOID_STATE⟩` for some `t ∈ tns` (`OverlapKeySourceSpecs` §8), so the
two statements are the same one, up to the pair `Covered` takes. -/

/-- A void state of a tape list is the pair `Covered` reads. -/
theorem voidIn_iff (tns : List Std.U16) (s : MTState) :
    VoidIn tns s ↔ ∃ t ∈ tns, s = (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState) :=
  Iff.rfl

/-- **`hv` *is* "`pw` covers the relation's void states"** — the statement `CovR`/`KeysCovered` make
about the seed's states, one unfolding away. -/
theorem hvOf_iff_covers_void {pw : PWMap} {tns : List Std.U16} :
    hvOf pw tns ↔ ∀ s : MTState, VoidIn tns s → Covered pw (s.tape_no, s.tape_cell_state) := by
  constructor
  · rintro h s ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h _ ⟨t, ht, rfl⟩

/-! ## §2 A covered relation holding a void state forces `hv`

`KeysCovered pw r` is `∀ s, KeyMem r s → lookupBy eqU16 s.tape_no pw.entries = some
s.tape_cell_state`, so the void state `⟨t, VOID_STATE⟩` reads `pw`'s answer at `t` *as*
`VOID_STATE`.  No induction over the construction is involved: the seed's key set is where the
content sits. -/

/-- **A covered relation's void key is a void entry of `pw`.** -/
theorem hvOf_of_keyMem {pw : PWMap} {r : TO} {t : Std.U16}
    (h : KeysCovered pw r)
    (hk : AutomataBuilder.WhitelistContentSpecs.KeyMem r
      (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState)) :
    lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE :=
  h _ hk

/-- The same from `CovR` (`CovR`'s key half is `KeysCovered`). -/
theorem hvOf_of_keyMem_of_covR {pw : PWMap} {r : TO} {t : Std.U16}
    (h : CovR pw r)
    (hk : AutomataBuilder.WhitelistContentSpecs.KeyMem r
      (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState)) :
    lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE :=
  hvOf_of_keyMem (keysCovered_of_covR h) hk

/-- **`CovR` at a relation that holds its void states as keys *is* `hv`.** -/
theorem hvOf_of_covR {pw : PWMap} {r : TO} {tns : List Std.U16}
    (hkey : ∀ t ∈ tns, AutomataBuilder.WhitelistContentSpecs.KeyMem r
      (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState))
    (h : CovR pw r) : hvOf pw tns :=
  fun t ht => hvOf_of_keyMem_of_covR h (hkey t ht)

/-! ## §3 The equivalence at `from_parts`, and its negative face

`covR_of_from_parts` is the `⟸` direction, §2 the `⟹`.  The hypothesis `hkey` is the only thing the
equivalence asks for beyond `from_parts`' own equation: the seed's relation holds each `⟨t,
VOID_STATE⟩` as a key (`KeyMem`).  §4 records where it comes from. -/

/-- **The seed's coverage is `hv`** — `hcov0` and "`pw` is void on the builder's tapes" are the same
proposition, so `hcov0` cannot be weaker than the all-void requirement. -/
theorem covR_of_from_parts_iff (pw : PWMap)
    (psm : automata.product_writes_map.ProductWritesMap)
    (ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState)
    (tg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (tape_nos : alloc.vec.Vec Std.U16) (lme rme : Std.I64) (self : MTB)
    (h : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self)
    (hkey : ∀ t ∈ tape_nos.val, AutomataBuilder.WhitelistContentSpecs.KeyMem
      self.initial_overlaps (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState)) :
    CovR pw self.initial_overlaps ↔ hvOf pw tape_nos.val := by
  constructor
  · intro hc
    exact hvOf_of_covR hkey hc
  · intro hv
    exact AutomataBuilder.OverlapSeedSpecs.covR_of_from_parts pw psm ppm tg tape_nos lme rme
      self hv h

/-- **No table with a real write on one of the builder's tapes covers the seed.**  This is the
shape that blocks the chain's instantiation: at `pw` = the write table of a product that writes
`c ≠ VOID_STATE` on its own tape `t` (and `t` is a builder tape), `hcov0` is false. -/
theorem not_covR_of_from_parts_of_write (pw : PWMap)
    (psm : automata.product_writes_map.ProductWritesMap)
    (ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState)
    (tg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (tape_nos : alloc.vec.Vec Std.U16) (lme rme : Std.I64) (self : MTB)
    (h : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self)
    (hkey : ∀ t ∈ tape_nos.val, AutomataBuilder.WhitelistContentSpecs.KeyMem
      self.initial_overlaps (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState))
    {t : Std.U16} {c : Std.U32} (ht : t ∈ tape_nos.val)
    (hlook : lookupBy eqU16 t pw.entries = some c)
    (hc : c ≠ automata.rule_generator.VOID_STATE) :
    ¬ CovR pw self.initial_overlaps := by
  intro hcov
  have hv := (covR_of_from_parts_iff pw psm ppm tg tape_nos lme rme self h hkey).1 hcov
  have hboth : (some c : Option Std.U32)
      = some automata.rule_generator.VOID_STATE := by
    rw [← hlook]
    exact hv t ht
  exact hc (Option.some.inj hboth)

/-! ## §4 Where `hkey` has to come from

`hkey` is about the *construction*, not about `pw`: `_declare_overlaps_for_state` inserts
`insert_direct_overlap state (MultiTapeState::new tape_no VOID_STATE) offset` for every
`tape_no ∈ tape_nos` (skipping only the same-tape/offset-`0` pair, which is the mutual-exclusion
case), and `OverlapKeySpecs.keyMem_insertDirectOverlap_of_no_mutex`'s `↔` makes both endpoints keys
(`keyMem_insertDirectOverlap_new` is the forward direction `OverlapKeySourceSpecs` §8 uses).

Two caveats for the statement of `hkey` (recorded, not needed for §3):

* it needs the seed's set to *contain* a void state per builder tape
  (`collect_void_spec` gives only `⊆`), and
* the degenerate automaton with one tape and `leftmost_extent = rightmost_extent = 0` inserts
  nothing at all (the same-tape/offset-`0` pair is the one `has_tape_mutual_exclusion` skips), so
  the seed's relation is empty there and `CovR` is vacuous while `hv` is not.  In that case — and
  only there — the two sides of §3's equivalence differ; every automaton with two tapes, or with a
  nonzero offset in the range, is covered by the equivalence.

`hkey`'s proof is the key-set twin of `OverlapKeySourceSpecs` §8's inductions with the *insertion*
direction of the same `↔` leaves; it is not needed for the obstruction above, which is why this
module states it and not proves it. -/

end AutomataBuilder.OverlapSeedCoverageSpecs
