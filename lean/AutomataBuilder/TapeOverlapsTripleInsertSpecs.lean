/-
The overlap relation's **triples**, at the value level: what `insert_direct_overlap` writes, and
what the `touch` write-backs of `validate_mutual_overlaps_for` do to them.

Why a triple and not a key: `TapeOverlaps::merge` unions (source, target, offset) triples, so a
state that is only a *key* (with an empty row, which is exactly what `touch_state` creates) leaves
no trace in the merged relation (`OverlapKeyFSMSpecs.fsm_merge_key`'s statement is stated over
triples for this reason).  `TapeOverlapsTripleSpecs` gave `touch`'s write-back; this module adds
the two functions the analysis actually runs, in the same "uniform over the branches" style.

The unit of the layer is

```
Triple r s x o  :=  ∃ om ts, lookupBy mtStateBEq s r.overlaps.entries = some om ∧
                             lookupBy eqI64 o om.entries = some ts ∧ x ∈ ts.elems
```

and the whole difficulty is that every write-back rewrites one *slot* `(state, offset)` with
whatever set it is handed.  So the lemmas below come in the two shapes a call site needs:

* `touch_triple_slot_iff` / `touchBack_triple_self_iff` — what the slot holds before and after,
  as an `↔` with *set membership* (`x ∈ bs.elems`), which is what the caller can compute;
* `touchBack_triple_{other_state,other_off}_iff` — a slot elsewhere is untouched;
* `touchBack_triple` — the dispatch a call site uses when the slot may or may not be the one it
  cares about (the membership obligation is a *hypothesis*, so no call site has to case-split).

| lemma | content |
|---|---|
| `touchBack_triple_idem` | a `touch` immediately written back leaves every triple alone |
| `validate_triple` | `validate_mutual_overlaps_for` keeps every triple |
| `insert_direct_overlap_triple` | **the non-mutex branch inserts its own triple** `(src, tgt, off)` |
-/
import AutomataBuilder.TapeOverlapsTripleSpecs
import AutomataBuilder.OverlapKeySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_other lookupBy_set_first_match
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none mem_setInsertBy_self)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self)

namespace AutomataBuilder.TapeOverlapsTripleInsertSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §0 The unit: a triple of the relation -/

/-- A (source, target, offset) triple of the overlap relation: the source has a row, the row has
the offset slot, and the target is in the slot's set.  This is the value `TapeOverlaps::merge`
unions. -/
def Triple (r : TO) (s x : MTState) (o : Std.I64) : Prop :=
  ∃ (om : OffMap) (ts : MTSSet),
    lookupBy mtStateBEq s r.overlaps.entries = some om ∧
      lookupBy eqI64 o om.entries = some ts ∧ x ∈ ts.elems

theorem eqI64_comm (a b : Std.I64) : eqI64 a b = eqI64 b a := by
  simp only [MapSpecs.eqI64, eq_comm]

theorem eqI64_false_symm {a b : Std.I64} (h : eqI64 a b = false) : eqI64 b a = false := by
  rw [eqI64_comm]; exact h

theorem eqI64_ne_of_false {a b : Std.I64} (h : eqI64 a b = false) : a ≠ b := by
  intro he
  rw [he, eqI64_self] at h
  exact absurd h (by simp)

/-! ## §1 `touch`'s write-back, as an `↔` between slots and set membership

`touch` reads the slot, hands the set out, and the write-back writes a set of the caller's
choice into the same slot.  So there are exactly two things to know: what the *read* set is worth
(`touch_triple_slot_iff`), and what a written back set is worth (`touchBack_triple_self_iff`).
Both are `↔ x ∈ bs.elems`, which is what a caller can compute with `setInsertBy`.

The proofs go through `slot`, the "one slot of the relation" projection: it turns the `∃` in
`Triple` into an `Option` equality, which is what `rw` can handle. -/

/-- The `(s, o)` slot of the relation (`none` when either lookup misses). -/
def slot (r : TO) (s : MTState) (o : Std.I64) : Option MTSSet :=
  match lookupBy mtStateBEq s r.overlaps.entries with
  | none => none
  | some om => lookupBy eqI64 o om.entries

theorem triple_slot_iff (r : TO) (s x : MTState) (o : Std.I64) :
    Triple r s x o ↔ ∃ ts, slot r s o = some ts ∧ x ∈ ts.elems := by
  constructor
  · rintro ⟨om, ts, h1, h2, hx⟩
    exact ⟨ts, by unfold slot; rw [h1]; exact h2, hx⟩
  · rintro ⟨ts, h, hx⟩
    unfold slot at h
    cases h1 : lookupBy mtStateBEq s r.overlaps.entries with
    | none => rw [h1] at h; cases h
    | some om => rw [h1] at h; exact ⟨om, ts, h1, h, hx⟩

/-- **What a `touch` hands out**: the slot `(st, off)` holds exactly the set `touch` returned. -/
theorem touch_triple_slot_iff (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTState) :
    Triple self st x off ↔ x ∈ bs.elems := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet := (congrArg Prod.fst h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    rw [hbs]
    constructor
    · rintro ⟨om, ts, h1, -, -⟩
      rw [hrow] at h1
      cases h1
    · intro hx
      exact absurd hx (by simp [AutomataBuilder.TapeOverlapsSpecs.emptySet])
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet := (congrArg Prod.fst h).symm
      have hoff : lookupBy eqI64 off bm.entries = none :=
        lookupBy_none_of_entryIndexBy_none eqI64 eqI64_iff off hk2
      rw [hbs]
      constructor
      · rintro ⟨om, ts, h1, h2, -⟩
        rw [hrow] at h1
        obtain rfl := Option.some.inj h1
        rw [hoff] at h2
        cases h2
      · intro hx
        exact absurd hx (by simp [AutomataBuilder.TapeOverlapsSpecs.emptySet])
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = bs0 := (congrArg Prod.fst h).symm
      have hoff : lookupBy eqI64 off bm.entries = some bs0 :=
        lookupBy_of_entryIndexBy_some eqI64 eqI64_iff off hk2
      rw [hbs]
      constructor
      · rintro ⟨om, ts, h1, h2, hx⟩
        rw [hrow] at h1
        obtain rfl := Option.some.inj h1
        rw [hoff] at h2
        obtain rfl := Option.some.inj h2
        exact hx
      · intro hx
        exact ⟨bm, bs0, hrow, hoff, hx⟩

/-- **What a write-back leaves in the slot it was handed**: exactly the set it was handed. -/
theorem touchBack_slot_self (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) :
    slot (tb y) st off = some y := by
  obtain ⟨om, h1, h2⟩ :=
    AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_set self st off bs tb h y
  unfold slot
  rw [h1]
  exact h2

/-- A write-back at another state leaves the slot alone. -/
theorem touchBack_slot_other_state (self : TO) (st s : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (o : Std.I64) (hne : mtStateBEq s st = false) :
    slot (tb y) s o = slot self s o := by
  have hrow :=
    AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_lookup_other self st s off bs tb h y hne
  unfold slot
  rw [hrow]

/-- A write-back at the same state, at a *different* offset, leaves the slot alone. -/
theorem touchBack_slot_other_off (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (o : Std.I64) (ho : eqI64 o off = false) :
    slot (tb y) st o = slot self st o := by
  have hoff : eqI64 off o = false := eqI64_false_symm ho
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
    have hnew : lookupBy mtStateBEq st (tb y).overlaps.entries
        = some (⟨[(off, y)]⟩ : OffMap) := by
      rw [htb]
      simp only []
      rw [lookupBy_append_none mtStateBEq st hrow]
      simp only [lookupBy, mtStateBEq_self, reduceIte]
    unfold slot
    rw [hnew, hrow]
    simp only [lookupBy, hoff, Bool.false_eq_true, ite_false]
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
      have hnew : lookupBy mtStateBEq st (tb y).overlaps.entries
          = some (⟨bm.entries ++ [(off, y)]⟩ : OffMap) := by
        rw [htb]
        simp only []
        exact lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _
      unfold slot
      rw [hnew, hrow]
      simp only []
      rw [lookupBy_append_snoc eqI64 o off y hoff]
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have htb : tb = (fun bs' =>
          (⟨(⟨self.overlaps.entries.set i (st, (⟨bm.entries.set j (off, bs')⟩ :
            OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      have hnew : lookupBy mtStateBEq st (tb y).overlaps.entries
          = some (⟨bm.entries.set j (off, y)⟩ : OffMap) := by
        rw [htb]
        simp only []
        exact lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _
      unfold slot
      rw [hnew, hrow]
      simp only []
      rw [lookupBy_set_other eqI64 eqI64_iff off hk2 o y (eqI64_ne_of_false ho)]

/-- **What a write-back leaves in the slot it was handed**: exactly the set it was handed. -/
theorem touchBack_triple_self_iff (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (x : MTState) :
    Triple (tb y) st x off ↔ x ∈ y.elems := by
  rw [triple_slot_iff]
  constructor
  · rintro ⟨ts, hts, hx⟩
    rw [touchBack_slot_self self st off bs tb h y] at hts
    obtain rfl := Option.some.inj hts
    exact hx
  · intro hx
    exact ⟨y, touchBack_slot_self self st off bs tb h y, hx⟩

/-- A write-back at another state leaves the triple alone. -/
theorem touchBack_triple_other_state_iff (self : TO) (st s : MTState) (off : Std.I64)
    (bs : MTSSet) (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (x : MTState) (o : Std.I64) (hne : mtStateBEq s st = false) :
    Triple (tb y) s x o ↔ Triple self s x o := by
  rw [triple_slot_iff, triple_slot_iff, touchBack_slot_other_state self st s off bs tb h y o hne]

/-- A write-back at the same state, at a *different* offset, leaves the triple alone. -/
theorem touchBack_triple_other_off_iff (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (x : MTState) (o : Std.I64) (ho : eqI64 o off = false) :
    Triple (tb y) st x o ↔ Triple self st x o := by
  rw [triple_slot_iff, triple_slot_iff, touchBack_slot_other_off self st off bs tb h y o ho]

/-- **The dispatch a call site uses**: a write-back keeps a triple unless it writes the triple's
own slot, in which case the caller has to supply the membership. -/
theorem touchBack_triple (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (x : MTState) (s : MTState) (o : Std.I64)
    (hneed : mtStateBEq s st = true → eqI64 o off = true → x ∈ y.elems) :
    Triple self s x o → Triple (tb y) s x o := by
  intro ht
  by_cases hs : mtStateBEq s st = true
  · have hs' : s = st := (mtStateBEq_iff s st).mp hs
    subst s
    by_cases ho : eqI64 o off = true
    · have ho' : o = off := (eqI64_iff o off).mp ho
      subst o
      exact (touchBack_triple_self_iff self st off bs tb h y x).mpr (hneed hs ho)
    · have ho' : eqI64 o off = false := by
        cases h' : eqI64 o off with
        | false => rfl
        | true => exact absurd h' ho
      exact (touchBack_triple_other_off_iff self st off bs tb h y x o ho').mpr ht
  · have hne : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd h' hs
    exact (touchBack_triple_other_state_iff self st s off bs tb h y x o hne).mpr ht

/-- **A `touch` immediately written back changes nothing** (it writes the set it read back into
the slot it read it from). -/
theorem touchBack_triple_idem (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple (tb bs) s x o ↔ Triple self s x o := by
  by_cases hs : mtStateBEq s st = true
  · have hss : s = st := (mtStateBEq_iff s st).mp hs
    subst s
    by_cases ho : eqI64 o off = true
    · have ho' : o = off := (eqI64_iff o off).mp ho
      subst o
      exact (touchBack_triple_self_iff self st off bs tb h bs x).trans
        (touch_triple_slot_iff self st off bs tb h x).symm
    · have ho' : eqI64 o off = false := by
        cases h' : eqI64 o off with
        | false => rfl
        | true => exact absurd h' ho
      exact touchBack_triple_other_off_iff self st off bs tb h bs x o ho'
  · have hne : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd h' hs
    exact touchBack_triple_other_state_iff self st s off bs tb h bs x o hne

/-! ## §2 `validate_mutual_overlaps_for`

The function touches `(source, 0)` and writes the slot it read straight back, so no triple is lost
— the `all` check's `false` branch is the panic, which the caller's hypothesis excludes. -/
theorem validate_triple (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple self s x o) :
    Triple self' s x o := by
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
    exact (touchBack_triple_idem self st 0#i64 bs tb h1 s x o).mpr ht
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §3 `insert_direct_overlap`

The body touches `(source, off)` and `(target, -off)` *before* the set insert (so those two
write-backs are the identity on triples), then writes `insert bs target` into the source's slot
and `insert bs source` into the target's slot.  So in the non-mutex branch the slot
`(source, off)` ends up holding the target, which is the triple `TapeOverlaps::merge` needs. -/

/-- **The non-mutex branch of `insert_direct_overlap` inserts its own triple.** -/
theorem insert_direct_overlap_triple (self : TO) (src tgt : MTState) (off : Std.I64)
    (hmt : HTME src tgt off = Result.ok false) (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) :
    Triple r.2 src tgt off := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  unfold HTME at hmt
  rw [hmt] at hr
  simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false] at hr
  obtain ⟨v1, h1, hr1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  obtain ⟨bs1, tb1⟩ := v1
  obtain ⟨i, h2, hr2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
  obtain ⟨v3, h3, hr3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr2
  obtain ⟨bsT, tbT⟩ := v3
  obtain ⟨v4, h4, hr4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr3
  obtain ⟨bsS, tbS⟩ := v4
  obtain ⟨v5, h5, hr5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr4
  obtain ⟨b1, bs6⟩ := v5
  have hmemT : tgt ∈ (setInsertBy mtStateBEq tgt bsS.elems).2 :=
    mem_setInsertBy_self mtStateBEq mtStateBEq_iff tgt bsS.elems
  have hmemS : src ∈ (setInsertBy mtStateBEq src bsS.elems).2 :=
    mem_setInsertBy_self mtStateBEq mtStateBEq_iff src bsS.elems
  cases b1 with
  | true =>
    obtain ⟨v6, h6, hr6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr5
    obtain ⟨bs7, tb7⟩ := v6
    obtain ⟨b7, bs8, h7, hr7⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok hr6
    obtain ⟨self', h8, hr8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr7
    obtain ⟨u, h9, hr9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr8
    have hfin : Result.ok (true, self') = Result.ok r := hr9
    have hr2' : r.2 = self' := (congrArg Prod.snd (Result.ok_injective hfin)).symm
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bsS tgt] at h5
    have hb6 : bs6 = (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h5)).symm
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs7 src] at h7
    have hb8 : bs8 = (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h7)).symm
    rw [hr2']
    rw [hb8] at h8
    rw [hb6] at h6
    refine validate_triple (tb7 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet)) src self'
      h8 src tgt off ?_
    exact touchBack_triple (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet)) tgt i
      bs7 tb7 h6 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) tgt src off
      (by
        intro hs ho
        have hst : src = tgt := (mtStateBEq_iff src tgt).mp hs
        rw [← hst]
        exact mem_setInsertBy_self mtStateBEq mtStateBEq_iff src bs7.elems)
      ((touchBack_triple_self_iff (tbT bsT) src off bsS tbS h4
        (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) tgt).mpr hmemT)
  | false =>
    have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
    have hr2' : r.2 = tbS bs6 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bsS tgt] at h5
    have hb6 : bs6 = (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h5)).symm
    rw [hr2', hb6]
    exact (touchBack_triple_self_iff (tbT bsT) src off bsS tbS h4
      (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) tgt).mpr hmemT

end AutomataBuilder.TapeOverlapsTripleInsertSpecs
