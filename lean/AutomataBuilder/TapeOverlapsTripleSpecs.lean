/-
`TapeOverlaps::touch`'s write-back, at the **value** level (the offset slot it writes).

`WhitelistContentSpecs` §10 proved the *key* form (`keyMem_touchBack`: one `touch` grows the key
set by exactly the touched state), which is all the key-level residue needed.  `hkey` however is
finally consumed by `TapeOverlapsFSM::merge`, and `TapeOverlaps::merge` unions (source, target,
offset) *triples*: a state that is merely a key (with an empty, or offset-less, row — which is
exactly what `touch_state` creates) does not survive the merge. So the last layer has to carry a
triple, and the first ingredient of it is this module: what `touch`'s write-back leaves in the
`(state, offset)` slot, and what it does to the *other* states' rows.

Both facts are uniform over `touch`'s three branches (absent state, present state with absent
offset, present slot), which is the point of stating them against the returned write-back closure
`tb`: no call site ever has to case-split on `entryIndexBy`.

| lemma | content |
|---|---|
| `touchBack_set` | the write-back's `(st, off)` slot holds exactly the set it was handed |
| `touchBack_lookup_other` | another state's row is untouched by the write-back |
-/
import AutomataBuilder.TapeOverlapsSpecs
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_of_some lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match
   lookupBy_set_other lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none)

namespace AutomataBuilder.TapeOverlapsTripleSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global

/-! ## §0 Two `Bool` equalities of the keys -/

theorem eqI64_iff (a b : Std.I64) : eqI64 a b = true ↔ a = b := by
  simp only [MapSpecs.eqI64, decide_eq_true_eq]
  exact ⟨fun h => IScalar.eq_of_val_eq h, fun h => by rw [h]⟩

theorem eqI64_self (a : Std.I64) : eqI64 a a = true := by simp [MapSpecs.eqI64]

theorem mtStateBEq_self (a : MTState) : mtStateBEq a a = true := by
  simp [KeyEqSpecs.mtStateBEq]

theorem mtStateBEq_comm (a b : MTState) : mtStateBEq a b = mtStateBEq b a := by
  simp only [KeyEqSpecs.mtStateBEq, eq_comm]

/-! ## §1 What `touch`'s write-back leaves in the slot it was handed

The three branch equations are `TapeOverlapsSpecs`'s, so each proof below is "rewrite the branch
equation, then read the `(st, off)` slot off the entry list".  The three scans involved are
`lookupBy_append_none` (a `none` row is not disturbed by what follows), `lookupBy_set_first_match`
(the written slot) and `lookupBy_append_of_some` (what an existing binding holds). -/

/-- The row a `touch` write-back leaves for the state it touched, and the offset slot: **the slot
holds exactly the set the write-back was handed**. -/
theorem touchBack_set (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTSSet) :
    ∃ om : OffMap, lookupBy mtStateBEq st (tb x).overlaps.entries = some om ∧
      lookupBy eqI64 off om.entries = some x := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have htb : tb = (fun bs' =>
        ({ overlaps := { entries := self.overlaps.entries ++
            [(st, ({ entries := [(off, bs')] } : OffMap))] } } : TO)) :=
      (congrArg Prod.snd h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    refine ⟨⟨[(off, x)]⟩, ?_, ?_⟩
    · rw [htb]
      simp only []
      rw [lookupBy_append_none mtStateBEq st hrow]
      simp only [lookupBy, mtStateBEq_self, reduceIte]
    · simp only [lookupBy, eqI64_self, reduceIte]
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries ++ [(off, bs')]⟩ : OffMap))⟩ :
            TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      have hoff : lookupBy eqI64 off bm.entries = none :=
        lookupBy_none_of_entryIndexBy_none eqI64 eqI64_iff off hk2
      refine ⟨⟨bm.entries ++ [(off, x)]⟩, ?_, ?_⟩
      · rw [htb]
        simp only []
        exact lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _
      · rw [lookupBy_append_none eqI64 off hoff]
        simp only [lookupBy, eqI64_self, reduceIte]
    | some q =>
      obtain ⟨bs0, j⟩ : MTSSet × Nat := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries.set j (off, bs')⟩ :
            OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      refine ⟨⟨bm.entries.set j (off, x)⟩, ?_, ?_⟩
      · rw [htb]
        simp only []
        exact lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _
      · exact lookupBy_set_first_match eqI64 eqI64_iff off hk2 x

/-- **The write-back leaves every other state's row alone.** -/
theorem touchBack_lookup_other (self : TO) (st t : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTSSet) (hne : mtStateBEq t st = false) :
    lookupBy mtStateBEq t (tb x).overlaps.entries =
      lookupBy mtStateBEq t self.overlaps.entries := by
  have hne' : mtStateBEq st t = false := by rw [mtStateBEq_comm]; exact hne
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have htb : tb = (fun bs' =>
        ({ overlaps := { entries := self.overlaps.entries ++
            [(st, ({ entries := [(off, bs')] } : OffMap))] } } : TO)) :=
      (congrArg Prod.snd h).symm
    rw [htb]
    simp only []
    exact lookupBy_append_snoc mtStateBEq t st _ hne'
  | some p =>
    obtain ⟨bm, i⟩ := p
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries ++ [(off, bs')]⟩ : OffMap))⟩ :
            TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      rw [htb]
      simp only []
      have hne2 : t ≠ st := fun heq => by
        rw [show mtStateBEq t st = true from (mtStateBEq_iff t st).mpr heq] at hne
        exact absurd hne (by simp)
      exact lookupBy_set_other mtStateBEq mtStateBEq_iff st hk t _ hne2
    | some q =>
      obtain ⟨bs0, j⟩ : MTSSet × Nat := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries.set j (off, bs')⟩ :
            OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      rw [htb]
      simp only []
      have hne2 : t ≠ st := fun heq => by
        rw [show mtStateBEq t st = true from (mtStateBEq_iff t st).mpr heq] at hne
        exact absurd hne (by simp)
      exact lookupBy_set_other mtStateBEq mtStateBEq_iff st hk t _ hne2

end AutomataBuilder.TapeOverlapsTripleSpecs
