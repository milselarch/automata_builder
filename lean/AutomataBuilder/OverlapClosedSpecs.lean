/-
`OutputPathGlue.OverlapClosed`, at the container level: what its proof needs, and where the
content actually lives.

`OverlapKeySpecs` closed `StatesClosed` (the *key* half of `allowed`'s closure) down to one
code-level fact ("the write map's images are keys"), and said of `OverlapClosed` that "it
additionally reads the offset-`0` slots, which is the next layer".  This module is that layer, in
the same style:

| lemma | content |
|---|---|
| `lookupBy_some_unique` | `lookupBy` is a function (two `some`s at the same key agree) |
| `triple_of_slots` / `slots_of_triple` | the two directions between `Triple` and "row + slot + member" |
| `slot0_of_some` | an offset-`0` slot holds exactly the offset-`0` triples of that state |
| **`TripleClosed`** (§2) | the *triple-level* closure: a reassigned offset-`0` pair is an offset-`0` pair |
| **`overlapClosed_of_tripleClosed`** | `OverlapClosed` from three container facts: rows of reassigned keys, an offset-`0` slot at every key, and `TripleClosed` |
| `overlapClosed_of_keyImages` | the same with the row half replaced by `OverlapKeySpecs`' `hkey` ("the write map's images are keys") |
| `tripleClosed_of_cases` (§3) | `TripleClosed` from the four `reassignState` cases, i.e. the exact surface a caller has to cover |
| `exists_row_slot0_of_touch` (§1) | the `hslot` half: a `touch` at offset `0` gives the state a row with an offset-`0` slot (so `create_whitelist_for_offset` hands it out on every key) |

### What is *not* here, and why (read this before planning the round-side proof)

`TripleClosed` is **not** a theorem about `build_overlaps_fsm`'s merged relation: the mixed cases
(one tape written, the other not) and the same-tape case are *false* in general.  A three-rule
two-tape automata (see `/workspace/summaries/claim2_overlap_closed_finding.md`) has
`Triple M (0,2) (1,3) 0` and a product whose write table is `{1 ↦ 4}`, while
`Triple M (0,2) (1,4) 0` is *not* in the merged relation — and `compile_tapes` on that automata
still returns `Ok`, because that pair never occurs as a combo of the product that is applied
(the product `{1 ↦ 4}` has `(0,3)` on tape `0`).  So `OverlapClosed` as stated in
`OutputPathGlue` §9 is stronger than the pipeline needs and is not derivable from the rounds; the
honest residue is the `RemapInvariants.href_of_genList_mem` form (the *specific* reassigned path
is one the enumeration produced), and `hpair` of `tripleClosed_of_cases` is the case the rounds
do establish (`triple_round_written` + `insert_overlaps_for`'s chaining).
-/
import AutomataBuilder.TapeOverlapsTripleRoundSpecs
import AutomataBuilder.OverlapKeySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet memB memB_iff)
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot triple_slot_iff)

namespace AutomataBuilder.OverlapClosedSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev reassign := AutomataBuilder.ComboLeafSpecs.reassignState

/-! ## §1 `lookupBy` is a function, and `Triple` ⟷ slots -/

/-- Two successful lookups at the same key agree. -/
theorem lookupBy_some_unique {K V : Type _} (eq : K → K → Bool) {es : List (K × V)}
    {k : K} {v w : V} (h1 : lookupBy eq k es = some v) (h2 : lookupBy eq k es = some w) :
    v = w := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- **A slot's members are the triples of the relation** (the `∃`-form of `Triple`, with the row
and the slot named). -/
theorem triple_of_slots {r : TO} {s x : MTState} {o : Std.I64} {m : OffMap} {os : MTSSet}
    (hm : lookupBy mtStateBEq s r.overlaps.entries = some m)
    (ho : lookupBy eqI64 o m.entries = some os) (hx : x ∈ os.elems) : Triple r s x o :=
  ⟨m, os, hm, ho, hx⟩

/-- The converse: a triple names a row, a slot and a member. -/
theorem slots_of_triple {r : TO} {s x : MTState} {o : Std.I64} (h : Triple r s x o) :
    ∃ m os, lookupBy mtStateBEq s r.overlaps.entries = some m ∧
      lookupBy eqI64 o m.entries = some os ∧ x ∈ os.elems := h

/-- A key of the relation has a row. -/
theorem row_of_keyMem {r : TO} {s : MTState} (h : KeyMem r s) :
    ∃ m, lookupBy mtStateBEq s r.overlaps.entries = some m := h

/-- **The offset-`0` slot of a row holds exactly that state's offset-`0` triples** — the set
`allowed` reads, as a `Triple`. -/
theorem slot0_of_some {r : TO} (s : MTState) {m : OffMap} {os : MTSSet}
    (hm : lookupBy mtStateBEq s r.overlaps.entries = some m)
    (ho : lookupBy eqI64 0#i64 m.entries = some os) :
    ∀ x : MTState, Triple r s x 0#i64 ↔ x ∈ os.elems := by
  intro x
  constructor
  · rintro ⟨m', os', hm', ho', hx⟩
    have hmm : m' = m := lookupBy_some_unique mtStateBEq hm' hm
    subst hmm
    have hoo : os' = os := lookupBy_some_unique eqI64 ho' ho
    subst hoo
    exact hx
  · exact fun hx => triple_of_slots hm ho hx

/-- **A `touch` at offset `0` gives the state a row with an offset-`0` slot** — the `hslot`
hypothesis of `overlapClosed_of_tripleClosed`, for any relation a `touch` was written back on (so
`create_whitelist_for_offset`, which `touch`es offset `0` on every key it walks, hands it out). -/
theorem exists_row_slot0_of_touch (self : TO) (st : MTState) (bs : MTSSet) (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st 0#i64 = Result.ok (bs, tb))
    (y : MTSSet) :
    ∃ m os, lookupBy mtStateBEq st (tb y).overlaps.entries = some m ∧
      lookupBy eqI64 0#i64 m.entries = some os := by
  obtain ⟨om, hrow, hoff⟩ :=
    AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_set self st 0#i64 bs tb h y
  exact ⟨om, y, hrow, hoff⟩

/-! ## §2 `OverlapClosed` from the triple-level closure

`OutputPathGlue.OverlapClosed` has three existentials and one `∀`; each is one of the three
hypotheses below:

* the reassigned key has a row (`hrow`, or `himg` when the rows come from the write table's
  images being keys — `OverlapKeySpecs.keyMem_reassignState`);
* that row has an offset-`0` slot (`hslot`; for the relation `create_whitelist_for_offset`
  returns this holds by construction, since that function `touch`es offset `0` on every key);
* the reassigned pair is a triple of the relation (`hclosed`). -/

/-- **The triple-level closure**: reassigning an offset-`0` pair gives an offset-`0` pair. -/
noncomputable def TripleClosed (overlaps : TO) (pw : PWMap) : Prop :=
  ∀ (prev s : MTState), Triple overlaps prev s 0#i64 →
    Triple overlaps (reassign pw prev) (reassign pw s) 0#i64

/-- **`OverlapClosed` from the container facts.** -/
theorem overlapClosed_of_tripleClosed {overlaps : TO} {pw : PWMap}
    (hrow : ∀ s : MTState, KeyMem overlaps s → KeyMem overlaps (reassign pw s))
    (hslot : ∀ s : MTState, KeyMem overlaps s →
      ∃ m os, lookupBy mtStateBEq s overlaps.overlaps.entries = some m ∧
        lookupBy eqI64 0#i64 m.entries = some os)
    (hclosed : TripleClosed overlaps pw) :
    AutomataBuilder.OutputPathGlue.OverlapClosed overlaps pw := by
  intro prev m os hm ho
  obtain ⟨m', hm'⟩ := hrow prev ⟨m, hm⟩
  obtain ⟨m'', os', hm'', ho'⟩ := hslot (reassign pw prev) ⟨m', hm'⟩
  have hmm : m' = m'' := lookupBy_some_unique mtStateBEq hm' hm''
  have ho₂ : lookupBy eqI64 0#i64 m'.entries = some os' := by rw [hmm]; exact ho'
  refine ⟨m', os', hm', ho₂, ?_⟩
  intro s hs
  rw [memB_iff] at hs ⊢
  have htri : Triple overlaps prev s 0#i64 := (slot0_of_some prev hm ho s).mpr hs
  exact (slot0_of_some (reassign pw prev) hm' ho₂ (reassign pw s)).mp (hclosed prev s htri)

/-- The same, with the row half taken from the write table: every image of `pw` is a key. -/
theorem overlapClosed_of_keyImages {overlaps : TO} {pw : PWMap}
    (himg : ∀ (tn : Std.U16) (v : Std.U32), lookupBy eqU16 tn pw.entries = some v →
      KeyMem overlaps (⟨tn, v⟩ : MTState))
    (hslot : ∀ s : MTState, KeyMem overlaps s →
      ∃ m os, lookupBy mtStateBEq s overlaps.overlaps.entries = some m ∧
        lookupBy eqI64 0#i64 m.entries = some os)
    (hclosed : TripleClosed overlaps pw) :
    AutomataBuilder.OutputPathGlue.OverlapClosed overlaps pw :=
  overlapClosed_of_tripleClosed
    (fun s hs => AutomataBuilder.OverlapKeySpecs.keyMem_reassignState overlaps himg s hs)
    hslot hclosed

/-! ## §3 The case surface of `TripleClosed`

`reassignState pw s` is `s` when `pw` has no entry for `s.tape_no`, and `⟨s.tape_no, v⟩`
otherwise (`ComboLeafSpecs.reassignState`'s `split`).  So a triple `(prev, s, 0)` reassigns to one
of four shapes, and each needs its own hypothesis:

* `hpair` — both tapes written, **distinct** tapes: the case the rounds establish;
* `hsame` — both written on the *same* tape (then the write map's value is the same on both
  sides, since the two lookups are the same lookup);
* `hmixedL` / `hmixedR` — exactly one side written (the other state stays as it is).

The last three are the *false* ones for the merged relation of a general automata (see the
module header); a caller whose paths are the products' own combos does not need them. -/
theorem tripleClosed_of_cases {overlaps : TO} {pw : PWMap}
    (hpair : ∀ (n1 n2 : Std.U16) (v v' : Std.U32), n1 ≠ n2 →
      lookupBy eqU16 n1 pw.entries = some v →
      lookupBy eqU16 n2 pw.entries = some v' →
      Triple overlaps (⟨n1, v⟩ : MTState) ⟨n2, v'⟩ 0#i64)
    (hsame : ∀ (n : Std.U16) (v : Std.U32),
      lookupBy eqU16 n pw.entries = some v →
      Triple overlaps (⟨n, v⟩ : MTState) ⟨n, v⟩ 0#i64)
    (hmixedL : ∀ (prev s : MTState) (v : Std.U32), Triple overlaps prev s 0#i64 →
      lookupBy eqU16 prev.tape_no pw.entries = some v →
      Triple overlaps (⟨prev.tape_no, v⟩ : MTState) s 0#i64)
    (hmixedR : ∀ (prev s : MTState) (v : Std.U32), Triple overlaps prev s 0#i64 →
      lookupBy eqU16 s.tape_no pw.entries = some v →
      Triple overlaps prev (⟨s.tape_no, v⟩ : MTState) 0#i64) :
    TripleClosed overlaps pw := by
  intro prev s htri
  show Triple overlaps (AutomataBuilder.ComboLeafSpecs.reassignState pw prev)
    (AutomataBuilder.ComboLeafSpecs.reassignState pw s) 0#i64
  unfold AutomataBuilder.ComboLeafSpecs.reassignState
  split
  · split
    · exact htri
    · rename_i h2
      exact hmixedR prev s _ htri h2
  · rename_i v hv
    split
    · exact hmixedL prev s v htri hv
    · rename_i v' hv'
      by_cases htn : prev.tape_no = s.tape_no
      · have hv'' : lookupBy eqU16 prev.tape_no pw.entries = some v' := by
          rw [htn]; exact hv'
        have hvv : v = v' := lookupBy_some_unique eqU16 hv hv''
        subst hvv
        simpa [htn] using hsame prev.tape_no v hv
      · exact hpair prev.tape_no s.tape_no v v' htn hv hv'

end AutomataBuilder.OverlapClosedSpecs
