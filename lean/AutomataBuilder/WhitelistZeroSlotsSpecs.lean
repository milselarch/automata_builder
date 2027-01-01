/-
`OffsetZeroEmpty` of the whitelist: **`build_whitelist_overlaps`'s content fact**.

Session 65 closed the round's keep side on the whitelist's *content*: the assembly
`OffZeroAccTapeGateSpecs.pairClosedX_of_build_overlaps_fsm_zeroEmpty` takes

    hze : ∀ st sw val tof, … → OffsetZeroEmpty val.whitelist_overlaps

in place of the (unpayable) sanction `WhitelistOk`.  This module proves `hze`'s meat: the insertion
phase never puts *content* at offset `0`.  Nothing here is semantic — the statement is about the
relation the code builds, not about what it means:

| function | why the offset-`0` slots stay empty |
|---|---|
| `TapeOverlaps::new` | the relation is empty |
| `touch`'s write-back at `off ≠ 0` | the only *new* slot is at `off`; every other slot is the old one |
| `touch`'s write-back of the set it read | at `off = 0` it writes back what it read, which `hze` says is empty; a *new* slot gets the empty set `touch` hands out |
| `validate_mutual_overlaps_for` | one such idempotent `touch` at `0` |
| `insert_direct_overlap` | touches at `off` and `-. off` plus the `validate`; `-. off ≠ 0` is `neg_eq_zero_iff` |
| `_insert_whitelisted_overlaps` / `build_whitelist_overlaps_loop0_loop1` | the insert sits under the guard `write_offset != 0` |
| `build_whitelist_overlaps_loop0_loop0` | it fills the *covering* map, never the whitelist |

The one place where the invariant needs the slot's *content* rather than its absence is the
idempotent write-back: `touch` at `0` on an absent slot creates `(0, ⟨[]⟩)` — an **empty** slot — so
"the whitelist has no offset-`0` slot" is false and `OffsetZeroEmpty` is the statement that holds
(ho‑64 finding 2).

| lemma | content |
|---|---|
| `zeroSlots_touchBack_ne` | a write-back at `off ≠ 0` keeps `OffsetZeroEmpty` |
| `zeroSlots_touchBack_idem` | a write-back of the read set keeps it (any `off`) |
| `zeroSlots_validateMutual` | `validate_mutual_overlaps_for` keeps it |
| `zeroSlots_insertDirect` | `insert_direct_overlap` keeps it (given `off ≠ 0`) |
| `zeroSlots_insertWhitelisted` | `_insert_whitelisted_overlaps` keeps it (given `off ≠ 0`) |
| `zeroSlots_loop1` / `zeroSlots_loop0` | the two `build_whitelist_overlaps` loops |
| `offsetZeroEmpty_buildWhitelist` | **`build_whitelist_overlaps`'s output** |
-/
import AutomataBuilder.OffZeroAccWhitelistZeroSpecs
import AutomataBuilder.TapeOverlapsTripleSpecs
import AutomataBuilder.WhitelistContentSpecs
import AutomataBuilder.BuildRemapStatePathsLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty neg_eq_zero_iff)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_other lookupBy_set_first_match
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none mem_of_lookupBy)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)

namespace AutomataBuilder.WhitelistZeroSlotsSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTProd := automata.terms_multitape.MultiTapeProduct
abbrev SSetIter := alloc.collections.btree.set.Iter MTProd
abbrev SWIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 BSSet
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev CompileTapesError := automata.multi_tape_builder.CompileTapesError
abbrev BSSetState := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-! ## §1 `touch`'s write-back

The invariant is `OffsetZeroEmpty` (ho‑64): *the slot at offset `0` is empty*, not absent.  So a
write-back at `off ≠ 0` never has to look at what it writes, and the idempotent write-back at any
`off` only has to know that the set it writes is the one `touch` read — the empty set when the slot
is new.

Both proofs are the case split of `TapeOverlapsSpecs.tapeOverlaps_touch_{absent,new_offset,present}`
read at the level of the row's *entry list*: the absent branch replaces the row by a fresh one, the
other two keep the old entries (`++` / `List.set`). -/

/-- **A write-back at a nonzero offset keeps the offset-`0` slots empty.** -/
theorem zeroSlots_touchBack_ne (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hoff : off ≠ 0#i64) (y : MTSSet) (hze : OffsetZeroEmpty self) :
    OffsetZeroEmpty (tb y) := by
  intro s om wos hlk hmem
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
    rw [htb] at hlk
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss, lookupBy_append_none mtStateBEq st hrow] at hlk
      simp only [lookupBy, mtStateBEq_self, reduceIte] at hlk
      have hom : om = ({ entries := [(off, y)] } : OffMap) := (Option.some.inj hlk).symm
      rw [hom] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact absurd hmem.1.symm hoff
    · have hne : mtStateBEq st s = false := by
        cases h' : mtStateBEq st s with
        | false => rfl
        | true => rw [mtStateBEq_comm] at h'; exact absurd h' hs
      rw [lookupBy_append_snoc mtStateBEq s st _ hne] at hlk
      exact hze s om wos hlk hmem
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
      rw [htb] at hlk
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hlk
        have hom : om = (⟨bm.entries ++ [(off, y)]⟩ : OffMap) :=
          (Option.some.inj hlk).symm
        rw [hom] at hmem
        rcases List.mem_append.mp hmem with hmem' | hmem'
        · exact hze st bm wos hrow hmem'
        · simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
          exact absurd hmem'.1.symm hoff
      · have hne2 : s ≠ st := fun heq => by
          rw [show mtStateBEq s st = true from (mtStateBEq_iff s st).mpr heq] at hs
          exact absurd hs (by simp)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne2] at hlk
        exact hze s om wos hlk hmem
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries.set j (off, bs')⟩ :
            OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      rw [htb] at hlk
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hlk
        have hom : om = (⟨bm.entries.set j (off, y)⟩ : OffMap) :=
          (Option.some.inj hlk).symm
        rw [hom] at hmem
        rcases List.mem_or_eq_of_mem_set hmem with hmem' | hmem'
        · exact hze st bm wos hrow hmem'
        · simp only [Prod.mk.injEq] at hmem'
          exact absurd hmem'.1.symm hoff
      · have hne2 : s ≠ st := fun heq => by
          rw [show mtStateBEq s st = true from (mtStateBEq_iff s st).mpr heq] at hs
          exact absurd hs (by simp)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne2] at hlk
        exact hze s om wos hlk hmem

/-- **A write-back of the set it read keeps the offset-`0` slots empty** (any offset). -/
theorem zeroSlots_touchBack_idem (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hze : OffsetZeroEmpty self) : OffsetZeroEmpty (tb bs) := by
  intro s om wos hlk hmem
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet := (congrArg Prod.fst h).symm
    have htb : tb = (fun bs' =>
        ({ overlaps := { entries := self.overlaps.entries ++
            [(st, ({ entries := [(off, bs')] } : OffMap))] } } : TO)) :=
      (congrArg Prod.snd h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    have hlk' : lookupBy mtStateBEq s
        (((fun bs' => ({ overlaps := { entries := self.overlaps.entries ++
          [(st, ({ entries := [(off, bs')] } : OffMap))] } } : TO))
          AutomataBuilder.TapeOverlapsSpecs.emptySet).overlaps.entries) = some om := by
      rw [← htb, ← hbs]; exact hlk
    simp only [] at hlk'
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss, lookupBy_append_none mtStateBEq st hrow] at hlk'
      simp only [lookupBy, mtStateBEq_self, reduceIte] at hlk'
      have hom : om = ({ entries := [(off, AutomataBuilder.TapeOverlapsSpecs.emptySet)] } :
        OffMap) := (Option.some.inj hlk').symm
      rw [hom] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rw [hmem.2]
      rfl
    · have hne : mtStateBEq st s = false := by
        cases h' : mtStateBEq st s with
        | false => rfl
        | true => rw [mtStateBEq_comm] at h'; exact absurd h' hs
      rw [lookupBy_append_snoc mtStateBEq s st _ hne] at hlk'
      exact hze s om wos hlk' hmem
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet := (congrArg Prod.fst h).symm
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries ++ [(off, bs')]⟩ : OffMap))⟩ :
            TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      have hlk' : lookupBy mtStateBEq s
          (((fun bs' => (⟨(⟨self.overlaps.entries.set i
            (st, (⟨bm.entries ++ [(off, bs')]⟩ : OffMap))⟩ : TOMap)⟩ : TO))
            AutomataBuilder.TapeOverlapsSpecs.emptySet).overlaps.entries) = some om := by
        rw [← htb, ← hbs]; exact hlk
      simp only [] at hlk'
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hlk'
        have hom : om = (⟨bm.entries ++
          [(off, AutomataBuilder.TapeOverlapsSpecs.emptySet)]⟩ : OffMap) :=
          (Option.some.inj hlk').symm
        rw [hom] at hmem
        rcases List.mem_append.mp hmem with hmem' | hmem'
        · exact hze st bm wos hrow hmem'
        · simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
          rw [hmem'.2]
          rfl
      · have hne2 : s ≠ st := fun heq => by
          rw [show mtStateBEq s st = true from (mtStateBEq_iff s st).mpr heq] at hs
          exact absurd hs (by simp)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne2] at hlk'
        exact hze s om wos hlk' hmem
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = bs0 := (congrArg Prod.fst h).symm
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries.set j (off, bs')⟩ :
            OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      have hlk' : lookupBy mtStateBEq s
          (((fun bs' => (⟨(⟨self.overlaps.entries.set i
            (st, (⟨bm.entries.set j (off, bs')⟩ : OffMap))⟩ : TOMap)⟩ : TO)) bs0).overlaps.entries)
          = some om := by
        rw [← htb, ← hbs]; exact hlk
      simp only [] at hlk'
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hlk'
        have hom : om = (⟨bm.entries.set j (off, bs0)⟩ : OffMap) :=
          (Option.some.inj hlk').symm
        rw [hom] at hmem
        rcases List.mem_or_eq_of_mem_set hmem with hmem' | hmem'
        · exact hze st bm wos hrow hmem'
        · simp only [Prod.mk.injEq] at hmem'
          rw [hmem'.2]
          by_cases ho : off = 0#i64
          · have hlk0 : lookupBy eqI64 (0#i64) bm.entries = some bs0 := by
              rw [← ho]
              exact lookupBy_of_entryIndexBy_some eqI64 eqI64_iff off hk2
            exact hze st bm bs0 hrow (mem_of_lookupBy eqI64 eqI64_iff (0#i64) hlk0)
          · exact absurd hmem'.1.symm ho
      · have hne2 : s ≠ st := fun heq => by
          rw [show mtStateBEq s st = true from (mtStateBEq_iff s st).mpr heq] at hs
          exact absurd hs (by simp)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne2] at hlk'
        exact hze s om wos hlk' hmem

/-! ## §2 `validate_mutual_overlaps_for` and `insert_direct_overlap`

`validate_mutual_overlaps_for` is one `touch` at `0` whose write-back is handed the set it read, i.e.
§1's idempotent case; the `all` check's `false` branch is the panic, which a success excludes. -/

/-- **`validate_mutual_overlaps_for` keeps the offset-`0` slots empty.** -/
theorem zeroSlots_validateMutual (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (hze : OffsetZeroEmpty self) : OffsetZeroEmpty self' := by
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bs, tb⟩ := v1
  obtain ⟨it, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨b, c⟩ := v2
  have h6' : (if b = true then Result.ok (tb bs) else _) = Result.ok self' := h6
  split at h6'
  · next hb =>
    rw [← Result.ok_injective h6']
    exact zeroSlots_touchBack_idem self st 0#i64 bs tb h1 hze
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-- **`insert_direct_overlap` keeps the offset-`0` slots empty** when it inserts at `off ≠ 0`:
its writes are two touches at `off` and `-. off`, whose write-backs are §1's, plus the idempotent
`validate`.  The mutex branch returns the relation unchanged. -/
theorem zeroSlots_insertDirect (self : TO) (src tgt : MTState) (off : Std.I64) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (hoff : off ≠ 0#i64) (hze : OffsetZeroEmpty self) : OffsetZeroEmpty r.2 := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  obtain ⟨v0, h0, hr1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  cases v0 with
  | true =>
    have hfin : Result.ok (false, self) = Result.ok r := hr1
    obtain rfl := Result.ok_injective hfin
    exact hze
  | false =>
    obtain ⟨v1, h1, hr2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
    obtain ⟨bs, tb1⟩ := v1
    obtain ⟨i, h2, hr3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr2
    obtain ⟨v3, h3, hr4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr3
    obtain ⟨bs1, tb2⟩ := v3
    obtain ⟨v4, h4, hr5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr4
    obtain ⟨bs2, tb3⟩ := v4
    obtain ⟨v5, h5, hr6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr5
    obtain ⟨b1, bs3⟩ := v5
    have hine : i ≠ 0#i64 := fun hi => hoff ((neg_eq_zero_iff off i h2).mp hi)
    have hze1 : OffsetZeroEmpty (tb1 bs) :=
      zeroSlots_touchBack_idem self src off bs tb1 h1 hze
    have hze2 : OffsetZeroEmpty (tb2 bs1) :=
      zeroSlots_touchBack_idem (tb1 bs) tgt i bs1 tb2 h3 hze1
    have hze3 : OffsetZeroEmpty (tb3 bs3) :=
      zeroSlots_touchBack_ne (tb2 bs1) src off bs2 tb3 h4 hoff bs3 hze2
    cases b1 with
    | true =>
      obtain ⟨v6, h6, hr7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr6
      obtain ⟨bs4, tb4⟩ := v6
      obtain ⟨b7, bs5, h7, hr8⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok hr7
      obtain ⟨self5, h8, hr9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr8
      obtain ⟨u, h9, hr10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr9
      have hze4 : OffsetZeroEmpty (tb4 bs5) :=
        zeroSlots_touchBack_ne (tb3 bs3) tgt i bs4 tb4 h6 hine bs5 hze3
      have hze5 : OffsetZeroEmpty self5 := zeroSlots_validateMutual (tb4 bs5) src self5 h8 hze4
      have hfin : Result.ok (true, self5) = Result.ok r := hr10
      have hr2' : r.2 = self5 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      rw [hr2']
      exact hze5
    | false =>
      have hfin : Result.ok (false, tb3 bs3) = Result.ok r := hr6
      have hr2' : r.2 = tb3 bs3 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      rw [hr2']
      exact hze3

/-! ## §3 `_insert_whitelisted_overlaps`

The insert sits inside the loop under the caller's guard `write_offset != 0`, so the relation only
changes through `insert_direct_overlap` at that offset — every other step of the loop is a read
(`get_owned`, `BTreeMap::get`, `Option::map`), a print, or a bookkeeping failure. -/

/-- **The loop of `_insert_whitelisted_overlaps` keeps the offset-`0` slots empty** (given
`off ≠ 0`): its only relation-changing step is §2's `insert_direct_overlap`. -/
theorem zeroSlots_insertWhitelistedLoop :
    ∀ (l : List MTProd) (iter : SSetIter), iter.elems = l →
      ∀ (ptm : PWM) (sw : MTState) (off : Std.I64) (verbose : Bool) (wl : TO)
        (failure failure' : Option CompileTapesError) (wl' : TO),
        automata.multi_tape_builder.MultiTapeBuilder._insert_whitelisted_overlaps_loop iter ptm sw off verbose wl failure
          = Result.ok (wl', failure') →
        off ≠ 0#i64 → OffsetZeroEmpty wl → OffsetZeroEmpty wl' := by
  intro l
  induction l with
  | nil =>
    intro iter hiter ptm sw off verbose wl failure failure' wl' h hoff hze
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_whitelisted_overlaps_loop.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hwl : wl = wl' := congrArg Prod.fst (Result.ok_injective h)
    rw [← hwl]
    exact hze
  | cons x tl ih =>
    intro iter hiter ptm sw off verbose wl failure failure' wl' h hoff hze
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_whitelisted_overlaps_loop.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    by_cases hf : core.option.Option.is_none failure = true
    · rw [if_pos hf] at h
      obtain ⟨writes, hwrites, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨o1, ho1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
      obtain ⟨wts, hwts, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases wts with
      | none =>
        obtain ⟨q1, hq1, h3a⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        obtain ⟨q2, hq2, h3b⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3a
        obtain ⟨q3, hq3, h3c⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3b
        obtain ⟨q4, hq4, h3d⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3c
        obtain ⟨s1, hs1, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3d
        exact ih it1 hiter1 ptm sw off verbose wl _ failure' wl' hrec hoff hze
      | some cell_state =>
        obtain ⟨tgt, htgt, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        obtain ⟨iter2, hiter2, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
        have hiter2' : iter2 = it1 := by
          by_cases hv : verbose = true
          · rw [if_pos hv] at hiter2
            simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
              alloc.fmt.format, core.hint.must_use, std.io.stdio._print,
              Aeneas.Std.bind_ok] at hiter2
            exact (Result.ok_injective hiter2).symm
          · rw [if_neg hv] at hiter2
            exact (Result.ok_injective hiter2).symm
        obtain ⟨bins, wl1, hins, hrec0⟩ :=
          AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h5
        have hze1 : OffsetZeroEmpty wl1 :=
          zeroSlots_insertDirect wl sw tgt off (bins, wl1) hins hoff hze
        rw [hiter2'] at hrec0
        exact ih it1 hiter1 ptm sw off verbose wl1 failure failure' wl' hrec0 hoff hze1
    · rw [if_neg hf] at h
      exact ih it1 hiter1 ptm sw off verbose wl failure failure' wl' h hoff hze

/-- **`_insert_whitelisted_overlaps` keeps the offset-`0` slots empty** (given `off ≠ 0`). -/
theorem zeroSlots_insertWhitelisted (ptm : PWM) (sw : MTState) (tps : BSSet) (off : Std.I64)
    (verbose : Bool) (wl : TO) (r : core.result.Result Unit CompileTapesError) (wl' : TO)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_whitelisted_overlaps ptm sw tps off verbose wl = Result.ok (r, wl'))
    (hoff : off ≠ 0#i64) (hze : OffsetZeroEmpty wl) : OffsetZeroEmpty wl' := by
  unfold automata.multi_tape_builder.MultiTapeBuilder._insert_whitelisted_overlaps at h
  obtain ⟨iter, hiter, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨v, hloop, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
  obtain ⟨wl1, failure⟩ := v
  have hiter' : iter.elems = tps.elems := by
    unfold alloc.collections.btree.set.BTreeSet.iter at hiter
    simp only [Result.ok.injEq] at hiter
    exact (congrArg (fun (m : SSetIter) => m.elems) hiter).symm
  have hze1 : OffsetZeroEmpty wl1 :=
    zeroSlots_insertWhitelistedLoop tps.elems iter hiter' ptm sw off verbose wl none failure
      wl1 hloop hoff hze
  have hwl1 : wl1 = wl' := by
    rw [Aeneas.Std.uncurry_apply_pair] at h2
    split at h2 <;> exact congrArg Prod.snd (Result.ok_injective h2)
  rw [← hwl1]
  exact hze1

/-! ## §4 The two loops of `build_whitelist_overlaps`

`loop0_loop1` walks the covering map and is where the `write_offset != 0` guard lives;
`loop0_loop0` fills the covering map and never touches the whitelist. -/

/-- **The inner loop keeps the offset-`0` slots empty**: the insert is reached only under the
guard `write_offset != 0` (`bne_iff_ne`). -/
theorem zeroSlots_loop1 :
    ∀ (l : List (Std.I64 × BSSet)) (iter : OffIter), iter.entries = l →
      ∀ (verbose : Bool) (ptm : PWM) (wl : TO) (failure failure' : Option CompileTapesError)
        (i : Std.U16) (i1 : Std.U32) (wps : BSSet) (wl' : TO),
        automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0_loop1 iter verbose ptm wl failure i i1 wps
          = Result.ok (wl', failure') →
        OffsetZeroEmpty wl → OffsetZeroEmpty wl' := by
  intro l
  induction l with
  | nil =>
    intro iter hiter verbose ptm wl failure failure' i i1 wps wl' h hze
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0_loop1.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, ({ entries := ([] : List (Std.I64 × BSSet)) } : OffIter)) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × BSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hwl : wl = wl' := congrArg Prod.fst (Result.ok_injective h)
    rw [← hwl]
    exact hze
  | cons kv rest ih =>
    intro iter hiter verbose ptm wl failure failure' i i1 wps wl' h hze
    obtain ⟨off0, tps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0_loop1.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (off0, tps), ({ entries := rest } : OffIter)) := by
      rw [show iter = ({ entries := ((off0, tps) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [Aeneas.Std.uncurry_apply_pair] at h
    by_cases hf : core.option.Option.is_none failure = true
    · rw [if_pos hf] at h
      by_cases hoff : (off0 != 0#i64) = true
      · rw [if_pos hoff] at h
        have hoff' : off0 ≠ 0#i64 := bne_iff_ne.mp hoff
        obtain ⟨i2, hi2, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨i3, hi3, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
        by_cases hlen : i2 = i3
        · rw [if_pos hlen] at h2
          obtain ⟨rv, hins, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
          obtain ⟨res, wl1⟩ := rv
          have hze1 : OffsetZeroEmpty wl1 :=
            zeroSlots_insertWhitelisted ptm { tape_no := i, tape_cell_state := i1 } tps off0
              verbose wl res wl1 hins hoff' hze
          cases res with
          | Ok u =>
            exact ih { entries := rest } rfl verbose ptm wl1 failure failure' i i1 wps wl' h3 hze1
          | Err e =>
            exact ih { entries := rest } rfl verbose ptm wl1 (some e) failure' i i1 wps wl'
              h3 hze1
        · rw [if_neg hlen] at h2
          exact ih { entries := rest } rfl verbose ptm wl failure failure' i i1 wps wl' h2 hze
      · rw [if_neg hoff] at h
        exact ih { entries := rest } rfl verbose ptm wl failure failure' i i1 wps wl' h hze
    · rw [if_neg hf] at h
      exact ih { entries := rest } rfl verbose ptm wl failure failure' i i1 wps wl' h hze

/-- **The outer loop of `build_whitelist_overlaps` keeps the offset-`0` slots empty**: the covering
loop never touches the whitelist, and the inner loop is §4's. -/
theorem zeroSlots_loop0 :
    ∀ (l : List (MTState × BSSet)) (iter : SWIter), iter.entries = l →
      ∀ (verbose : Bool) (ptm : PWM) (aps : BSSetState) (wl : TO)
        (failure failure' : Option CompileTapesError) (wl' : TO),
        automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0 iter verbose ptm aps wl failure
          = Result.ok (wl', failure') →
        OffsetZeroEmpty wl → OffsetZeroEmpty wl' := by
  intro l
  induction l with
  | nil =>
    intro iter hiter verbose ptm aps wl failure failure' wl' h hze
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, ({ entries := ([] : List (MTState × BSSet)) } : SWIter)) := by
      rw [show iter = ({ entries := ([] : List (MTState × BSSet)) } : SWIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hwl : wl = wl' := congrArg Prod.fst (Result.ok_injective h)
    rw [← hwl]
    exact hze
  | cons kv rest ih =>
    intro iter hiter verbose ptm aps wl failure failure' wl' h hze
    obtain ⟨swt, wps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (swt, wps), ({ entries := rest } : SWIter)) := by
      rw [show iter = ({ entries := ((swt, wps) :: rest) } : SWIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨bc, hbc, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases bc with
    | true =>
      have hrec : automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps_loop0 { entries := rest } verbose ptm aps wl failure
          = Result.ok (wl', failure') := h1
      exact ih { entries := rest } rfl verbose ptm aps wl failure failure' wl' hrec hze
    | false =>
      by_cases hf : core.option.Option.is_none failure = true
      · rw [if_pos hf] at h1
        obtain ⟨it1, hit1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
        have hit1' : it1 = ({ entries := rest } : SWIter) := by
          by_cases hv : verbose = true
          · rw [if_pos hv] at hit1
            simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
              std.io.stdio._print, Aeneas.Std.bind_ok] at hit1
            exact (Result.ok_injective hit1).symm
          · rw [if_neg hv] at hit1
            exact (Result.ok_injective hit1).symm
        obtain ⟨cp, hcp, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨iter2, hiter2, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        obtain ⟨v0, hcp0, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
        obtain ⟨failure1, cp1⟩ := v0
        obtain ⟨iter3, hiter3, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5
        have hiter3e : iter3.entries = cp1.entries := by
          unfold alloc.collections.btree.map.BTreeMap.iter at hiter3
          simp only [Result.ok.injEq] at hiter3
          exact (congrArg (fun (m : OffIter) => m.entries) hiter3).symm
        obtain ⟨v, hloop1, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨wl1, failure2⟩ := v
        have hze1 : OffsetZeroEmpty wl1 :=
          zeroSlots_loop1 cp1.entries iter3 hiter3e verbose ptm wl failure1 failure2
            swt.tape_no swt.tape_cell_state wps wl1 hloop1 hze
        rw [hit1'] at h7
        exact ih { entries := rest } rfl verbose ptm aps wl1 failure2 failure' wl' h7 hze1
      · rw [if_neg hf] at h1
        exact ih { entries := rest } rfl verbose ptm aps wl failure failure' wl' h1 hze

/-- **`build_whitelist_overlaps`'s output has empty offset-`0` slots**: `TapeOverlaps::new` is
empty and the loop is §4's. -/
theorem offsetZeroEmpty_buildWhitelist (ofs : TOFSMState) (swm : SWMap) (verbose : Bool)
    (w : TO)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps ofs swm verbose
      = Result.ok (core.result.Result.Ok w)) :
    OffsetZeroEmpty w := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_whitelist_overlaps at h
  obtain ⟨ptm, hptm, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨aps, haps, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
  obtain ⟨wl0, hwl0, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  have hze0 : OffsetZeroEmpty wl0 := by
    unfold automata.tape_overlaps.TapeOverlaps.new at hwl0
    obtain ⟨bm, hbm, hrest⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hwl0
    have hrest' : wl0 = { overlaps := bm } := (Result.ok_injective hrest).symm
    have hbm' : bm = ({ entries := [] } : TOMap) := by
      have h := hbm
      unfold alloc.collections.btree.map.BTreeMapKVGlobal.new at h
      exact (Result.ok_injective h).symm
    rw [hrest', hbm']
    intro st om wos hlk hmem
    simp only [lookupBy] at hlk
    exact absurd hlk (by simp)
  obtain ⟨iter, hiter, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
  obtain ⟨v, hloop, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨wl1, failure⟩ := v
  have hiterE : iter.entries = swm.entries := by
    unfold alloc.collections.btree.map.BTreeMap.iter at hiter
    simp only [Result.ok.injEq] at hiter
    exact (congrArg (fun (m : SWIter) => m.entries) hiter).symm
  have hze1 : OffsetZeroEmpty wl1 :=
    zeroSlots_loop0 swm.entries iter hiterE verbose ptm aps wl0 none failure wl1 hloop hze0
  have hwl1 : wl1 = w := by
    rw [Aeneas.Std.uncurry_apply_pair] at h5
    split at h5
    · have hh := Result.ok_injective h5
      cases hh
      rfl
    · exact absurd (Result.ok_injective h5) (by simp)
  rw [← hwl1]
  exact hze1

/-! ## §5 `create_optimizations`

`val.whitelist_overlaps` *is* `build_whitelist_overlaps`'s output on the success path, so the
assembly's `hze` (`OffZeroAccTapeGateSpecs.pairClosedX_of_build_overlaps_fsm_zeroEmpty`) follows
from §4's `offsetZeroEmpty_buildWhitelist` with no further content: the peel is the one
`OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written` runs, read at the
`whitelist_overlaps` field instead of the disappeared set. -/

/-- **`create_optimizations`'s `whitelist_overlaps` has empty offset-`0` slots** — the keep side's
last content residue, discharged. -/
theorem offsetZeroEmpty_createOptimizations (st : TOFSMState) (sw : SWMap) (verbose : Bool)
    (val : OptRes)
    (h : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val)) :
    OffsetZeroEmpty val.whitelist_overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.create_optimizations at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨all, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ds, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨ds1, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨r0, hr0, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  revert h13
  cases r0 with
  | Ok w =>
    intro h13
    have hwl : OffsetZeroEmpty w := offsetZeroEmpty_buildWhitelist st sw verbose w hr0
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok w)
        = Result.ok (core.ops.control_flow.ControlFlow.Continue w) from rfl] at h13
    obtain ⟨cf, hcf, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
    have hcfv : cf = core.ops.control_flow.ControlFlow.Continue w :=
      (Result.ok_injective hcf).symm
    rw [hcfv] at h14
    simp only [] at h14
    obtain ⟨ptsm, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    obtain ⟨attrm, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
    obtain ⟨p1, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨r1, ptsm1⟩ := p1
    simp only [Aeneas.Std.uncurry_apply_pair] at h20
    revert h20
    cases r1 with
    | Ok r1v =>
      intro h20
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok r1v)
          = Result.ok (core.ops.control_flow.ControlFlow.Continue r1v) from rfl] at h20
      obtain ⟨cf1, hcf1, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
      have hcf1v : cf1 = core.ops.control_flow.ControlFlow.Continue r1v :=
        (Result.ok_injective hcf1).symm
      rw [hcf1v] at h21
      simp only [] at h21
      have hval : val = ({ disappeared_states := ds1, new_prod_to_state_map := ptsm1, whitelist_overlaps := w } : OptRes) := by
        split at h21
        · obtain ⟨it, _, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
          obtain ⟨u, _, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h22
          exact (core.result.Result.Ok.injEq _ _).mp (Result.ok_injective h23).symm
        · exact (core.result.Result.Ok.injEq _ _).mp (Result.ok_injective h21).symm
      rw [hval]
      exact hwl
    | Err e1 =>
      intro h20
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e1)
          = Result.ok (core.ops.control_flow.ControlFlow.Break
            (core.result.Result.Err e1)) from rfl] at h20
      obtain ⟨cf1, hcf1, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
      have hcf1v : cf1 = core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err e1) := (Result.ok_injective hcf1).symm
      rw [hcf1v] at h21
      simp only [] at h21
      obtain ⟨v, _, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
      simp at h22
  | Err e =>
    intro h13
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e)
        = Result.ok (core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err e)) from rfl] at h13
    obtain ⟨cf, hcf, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
    have hcfv : cf = core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err e) := (Result.ok_injective hcf).symm
    rw [hcfv] at h14
    simp only [] at h14
    obtain ⟨v, _, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    simp at h15

end AutomataBuilder.WhitelistZeroSlotsSpecs
