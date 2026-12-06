/-
The `TapeOverlaps` container primitives (whitelist route of claim 2).

`TapeOverlaps` is the overlap relation of one source state: a `BTreeMap` from a state to a
`BTreeMap` from an offset to a `BTreeSet` of states. `build_overlaps_fsm` seeds it,
`insert_direct_overlap` extends it, and `apply_whitelist` reads it back; the whole whitelist
closure of `compile_tapes` runs through the four functions specified here.

| lemma | content |
|---|---|
| `tapeOverlaps_contains_eq` | `contains` is `(lookupBy …).isSome` |
| `tapeOverlaps_get_eq` | `get` is `lookupBy` |
| `tapeOverlaps_touch_absent` | `touch` on an absent state: the empty set, and a write-back appending the (state, offset) slot |
| `tapeOverlaps_touch_new_offset` | `touch` on a present state with an absent offset |
| `tapeOverlaps_touch_present` | `touch` on a present (state, offset) slot returns the stored set |

Nothing here is specific to the compile step: these are the value specs of the record surgery,
stated against the association-list bridge of `FunsExternal` (`lookupBy`/`entryIndexBy`).
-/
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.BTreeEntrySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.VecOrdSpecs (mtState_totalOrd mtState_cmpEq)

namespace AutomataBuilder.TapeOverlapsSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global

/-- The empty set that `BTreeSet::default` produces. -/
def emptySet : MTSSet := ⟨[]⟩

/-- The empty offset map that `BTreeMap::default` produces. -/
def emptyOffMap : OffMap := ⟨[]⟩

/-! ## §1 The two lookups -/

/-- **`TapeOverlaps::contains`** is `(lookupBy …).isSome`. -/
theorem tapeOverlaps_contains_eq (self : TO) (state : MTState) :
    automata.tape_overlaps.TapeOverlaps.contains self state =
      Result.ok (lookupBy mtStateBEq state self.overlaps.entries).isSome := by
  simp only [automata.tape_overlaps.TapeOverlaps.contains]
  exact btree_containsKey_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps state

/-- **`TapeOverlaps::get`** is `lookupBy`. -/
theorem tapeOverlaps_get_eq (self : TO) (state : MTState) :
    automata.tape_overlaps.TapeOverlaps.get self state =
      Result.ok (lookupBy mtStateBEq state self.overlaps.entries) := by
  simp only [automata.tape_overlaps.TapeOverlaps.get]
  exact btree_get_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps state

/-! ## §2 `touch` -/

/-- The write-back `touch` returns appends a binding to the offset map it is given: this is
how the vacant-entry write-back of `BTreeMap::entry` + `Entry::or_default` composes. -/
theorem entryBack_append {K V A : Type _} (k : K) (es : List (K × V)) (v' : V) :
    alloc.collections.btree.map.BTreeMap._entryBack
        (alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk (A := A) k (es ++ [(k, v')]))) =
      { entries := es ++ [(k, v')] } := rfl

/-- **`touch` on an absent state**: the set it hands out is the empty set (the default the
entry API creates), and the write-back inserts the (state, offset) slot with whatever set it
is given. -/
theorem tapeOverlaps_touch_absent (self : TO) (state : MTState) (offset : Std.I64)
    (h : entryIndexBy mtStateBEq state self.overlaps.entries = none) :
    automata.tape_overlaps.TapeOverlaps.touch self state offset =
      Result.ok (emptySet, fun bs' =>
        ({ overlaps := { entries := self.overlaps.entries ++ [(state, ({ entries := [(offset, bs')] } : OffMap))] } } : TO)) := by
  simp only [automata.tape_overlaps.TapeOverlaps.touch]
  rw [btree_entry_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps state, h]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
    emptyOffMap, Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [btree_entry_eq _ _ totalOrd_i64 eqI64 cmpEq_i64 (⟨[]⟩ : OffMap) offset]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    entryIndexBy, entryBack_vacant, List.nil_append,
    Aeneas.Std.bind_ok, uncurry_apply_pair, emptySet]

/-- **`touch` on a present state with an absent offset**: the set is the empty set, and the
write-back replaces the state's row by the one that gains the offset slot. -/
theorem tapeOverlaps_touch_new_offset (self : TO) (state : MTState) (offset : Std.I64)
    (bm : OffMap) (i : Nat)
    (h : entryIndexBy mtStateBEq state self.overlaps.entries = some (bm, i))
    (h2 : entryIndexBy eqI64 offset bm.entries = none) :
    automata.tape_overlaps.TapeOverlaps.touch self state offset =
      Result.ok (emptySet, fun bs' =>
        (⟨(⟨self.overlaps.entries.set i (state, (⟨bm.entries ++ [(offset, bs')]⟩ : OffMap))⟩ : TOMap)⟩ : TO)) := by
  simp only [automata.tape_overlaps.TapeOverlaps.touch]
  rw [btree_entry_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps state, h]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [btree_entry_eq _ _ totalOrd_i64 eqI64 cmpEq_i64 bm offset, h2]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    entryIndexBy, entryBack_vacant, entryBack_occupied, List.nil_append, List.set,
    Aeneas.Std.bind_ok, uncurry_apply_pair, emptySet]

/-- **`touch` on a present (state, offset) slot** hands out the stored set, and the write-back
replaces it. -/
theorem tapeOverlaps_touch_present (self : TO) (state : MTState) (offset : Std.I64)
    (bm : OffMap) (i : Nat) (bs : MTSSet) (j : Nat)
    (h : entryIndexBy mtStateBEq state self.overlaps.entries = some (bm, i))
    (h2 : entryIndexBy eqI64 offset bm.entries = some (bs, j)) :
    automata.tape_overlaps.TapeOverlaps.touch self state offset =
      Result.ok (bs, fun bs' =>
        (⟨(⟨self.overlaps.entries.set i (state, (⟨bm.entries.set j (offset, bs')⟩ : OffMap))⟩ : TOMap)⟩ : TO)) := by
  simp only [automata.tape_overlaps.TapeOverlaps.touch]
  rw [btree_entry_eq _ _ mtState_totalOrd mtStateBEq mtState_cmpEq self.overlaps state, h]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [btree_entry_eq _ _ totalOrd_i64 eqI64 cmpEq_i64 bm offset, h2]
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    entryIndexBy, entryBack_occupied, List.set, Aeneas.Std.bind_ok, uncurry_apply_pair]

end AutomataBuilder.TapeOverlapsSpecs
