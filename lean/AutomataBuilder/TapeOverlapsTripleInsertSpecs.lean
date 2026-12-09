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
import AutomataBuilder.OverlapKeyLoopSpecs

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
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none mem_setInsertBy_self
   mem_setInsertBy_of_mem)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)

namespace AutomataBuilder.TapeOverlapsTripleInsertSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev IV := alloc.vec.into_iter.IntoIter MTState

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

/-! ## §4 `touch_state`, and the monotone direction of `insert_direct_overlap`

`insert_overlaps_for` (and hence `propagate_overlap`, hence the analysis' round) only ever *grows*
slots: a `touch` that is written back re-writes the set it read, a `BTreeSet::insert` only adds,
and `validate_mutual_overlaps_for` writes back what it read.  So a triple that is there stays
there — which is what lets a triple established by one `insert_direct_overlap` survive the rest of
the round. -/

/-- **`touch_state`'s write-back changes no slot** (`Entry::or_default` on the state map: either it
hands out the row it found, or it appends the state's row — which is not a slot yet). -/
theorem touchState_slot_idem (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (s : MTState) (o : Std.I64) :
    slot (back bm) s o = slot self s o := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq] at h
    have hbm : bm = AutomataBuilder.TapeOverlapsSpecs.emptyOffMap := (congrArg Prod.fst h).symm
    have hback : back = (fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries ++ [(st, bm')]⟩ : TOMap) } : TO)) :=
      (congrArg Prod.snd h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    rw [hback, hbm]
    change (match lookupBy mtStateBEq s (self.overlaps.entries ++ [(st, (⟨[]⟩ : OffMap))]) with
        | none => none
        | some om => lookupBy eqI64 o om.entries)
      = (match lookupBy mtStateBEq s self.overlaps.entries with
        | none => none
        | some om => lookupBy eqI64 o om.entries)
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      subst s
      rw [lookupBy_append_none mtStateBEq st hrow, hrow]
      simp only [lookupBy, mtStateBEq_self, reduceIte]
    · have hne : mtStateBEq s st = false := by
        cases h' : mtStateBEq s st with
        | false => rfl
        | true => exact absurd h' hs
      rw [lookupBy_append_snoc mtStateBEq s st (⟨[]⟩ : OffMap)
        (by rw [mtStateBEq_comm, hne])]
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk,
      Result.ok.injEq] at h
    have hbm : bm = bm0 := (congrArg Prod.fst h).symm
    have hback : back = (fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries.set i (st, bm')⟩ : TOMap) } : TO)) :=
      (congrArg Prod.snd h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm0 :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    rw [hback]
    simp only []
    rw [hbm]
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      subst s
      unfold slot
      rw [lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk bm0, hrow]
    · have hne : mtStateBEq s st = false := by
        cases h' : mtStateBEq s st with
        | false => rfl
        | true => exact absurd h' hs
      have hne' : s ≠ st := fun he => by
        rw [show mtStateBEq s st = true from (mtStateBEq_iff s st).mpr he] at hne
        exact absurd hne (by simp)
      unfold slot
      rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s bm0 hne']

/-- **`touch_state`'s write-back keeps every triple.** -/
theorem touchState_triple_idem (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple (back bm) s x o ↔ Triple self s x o := by
  rw [triple_slot_iff, triple_slot_iff, touchState_slot_idem self st bm back h s o]

/-- **`insert_direct_overlap` keeps every triple** (both branches: the mutual-exclusion branch
returns the input, and the other one only writes back read sets and inserts into sets). -/
theorem insert_direct_overlap_triple_preserve (self : TO) (src tgt : MTState) (off : Std.I64)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple self s x o) :
    Triple r.2 s x o := by
  obtain ⟨b, hmt⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  cases b with
  | true =>
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
    rw [hmt] at hr
    simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq] at hr
    have hself : self = r.2 := congrArg Prod.snd hr
    rw [← hself]
    exact ht
  | false =>
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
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
      -- the two `touch`-and-write-back steps are the identity
    have ht1 : Triple (tb1 bs1) s x o :=
      (touchBack_triple_idem self src off bs1 tb1 h1 s x o).mpr ht
    have ht2 : Triple (tbT bsT) s x o :=
      (touchBack_triple_idem (tb1 bs1) tgt i bsT tbT h3 s x o).mpr ht1
    rw [btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
      mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bsS tgt] at h5
    have hb6 : bs6 = (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) :=
      (congrArg Prod.snd (Result.ok_injective h5)).symm
    have hstep : Triple (tbS bs6) s x o := by
      rw [hb6]
      refine touchBack_triple (tbT bsT) src off bsS tbS h4
        (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet) x s o ?_ ht2
      intro hs ho
      have hss : s = src := (mtStateBEq_iff s src).mp hs
      have hoo : o = off := (eqI64_iff o off).mp ho
      subst s
      subst o
      exact mem_setInsertBy_of_mem mtStateBEq tgt x
        ((touch_triple_slot_iff (tbT bsT) src off bsS tbS h4 x).mp ht2)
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
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs7 src] at h7
      have hb8 : bs8 = (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) :=
        (congrArg Prod.snd (Result.ok_injective h7)).symm
      rw [hr2']
      rw [hb8] at h8
      rw [hb6] at h6 hstep
      refine validate_triple (tb7 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet)) src
        self' h8 s x o ?_
      refine touchBack_triple (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet)) tgt i
        bs7 tb7 h6 (⟨(setInsertBy mtStateBEq src bs7.elems).2⟩ : MTSSet) x s o ?_ ?_
      · intro hs ho
        have hss : s = tgt := (mtStateBEq_iff s tgt).mp hs
        have hoo : o = i := (eqI64_iff o i).mp ho
        subst s
        subst o
        exact mem_setInsertBy_of_mem mtStateBEq src x
          ((touch_triple_slot_iff (tbS (⟨(setInsertBy mtStateBEq tgt bsS.elems).2⟩ : MTSSet))
            tgt i bs7 tb7 h6 x).mp hstep)
      · exact hstep
    | false =>
      have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
      have hr2' : r.2 = tbS bs6 := (congrArg Prod.snd (Result.ok_injective hfin)).symm
      rw [hr2']
      exact hstep

/-! ## §4b The two `insert_overlaps_for` loops (`some`/`some`: the `propagate_overlap` window) -/

theorem insertOverlapsForLoop3_triple (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (scs1 : Std.U32) (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off scs1 oi sso
        = Result.ok r →
      ∀ (s w : MTState) (o : Std.I64), Triple self s w o → Triple r.1 s w o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s w o hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, GetStatesForTapeSpecs.vecIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s w o hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 s w o
        ((touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 s w o).mpr hs)
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      -- the first branch only decides `hme`: its value is the touched map and the same iterator
      have hself1 : self1 = tb bs := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7a : tto = self1 := congrArg Prod.fst (Result.ok_injective h7)
          rw [← h7a]
          split at h6
          all_goals
            have h6a : tb bs = tto := congrArg Prod.fst (Result.ok_injective h6)
            exact h6a.symm
        · exact (congrArg Prod.fst (Result.ok_injective h4')).symm
      have hiter2 : iter2.val = tl := by
        split at h4'
        · obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
          obtain ⟨tto, bb1⟩ := v3
          have h7b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h7)
          rw [← h7b]
          exact hval
        · have h4b : it1 = iter2 := congrArg (fun p => p.2.1) (Result.ok_injective h4')
          rw [← h4b]
          exact hval
      have hmono : Triple self1 s w o := by
        rw [hself1]
        exact (touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 s w o).mpr hs
      -- the branch's remaining work, with the pair-`let` of the destructuring reduced
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' s w o hmono
      · obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        have hchain : Triple self5 s w o := by
          have h2' : Triple self2 s w o :=
            insert_direct_overlap_triple_preserve self1 ⟨i, scs⟩ tgt1 sso (b1, self2) h6 s w o hmono
          have h3' : Triple (tb1 bs1) s w o :=
            (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 s w o).mpr h2'
          have h4' : Triple self4 s w o :=
            insert_direct_overlap_triple_preserve (tb1 bs1) tgt1 ⟨i, scs⟩ i1 (b3, self4) h16 s w o
              h3'
          exact validate_triple self4 ⟨i, scs⟩ self5 h18 s w o h4'
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' s w o hchain

theorem insertOverlapsForLoop0_some_triple (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        ∀ (s w : MTState) (o : Std.I64), Triple self s w o → Triple r.1 s w o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h s w o hs
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hs
  | cons x tl ih =>
    intro iter hiter oi self r h s w o hs
    obtain ⟨it1, hnext, hval⟩ := GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt => exact ih it1 hval oi self r hr1 s w o hs
    · next hlt =>
      split at hr1
      · next hgt => exact ih it1 hval oi self r hr1 s w o hs
      · next hgt =>
        obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
        obtain ⟨bs, tb⟩ := v1
        obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨bs1, tb1⟩ := v2
        obtain ⟨i1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
        obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨prev, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨iter2, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
        obtain ⟨self2, oi1⟩ := v3
        have h2' : Triple (tb bs) s w o :=
          (touchBack_triple_idem self ⟨i, scs⟩ sso bs tb h1 s w o).mpr hs
        have h3' : Triple (tb1 bs1) s w o :=
          (touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 s w o).mpr h2'
        have h4' : Triple self2 s w o :=
          insertOverlapsForLoop3_triple i scs off scs1 sso iter2.val iter2 rfl oi (tb1 bs1)
            (self2, oi1) h13 s w o h3'
        exact ih it1 hval oi1 self2 r h14 s w o h4'

/-! ## §5 `insert_overlaps_for` and `propagate_overlap`

Two statements per function, matching the two things the round needs: the function never loses a
triple (`*_mono`), and — in the non-mutex case — `insert_overlaps_for` *establishes* the direct
triple `(source, target, offset)` (`insert_overlaps_for_triple`, `propagate_overlap_triple`).  The
two are separate because the second `insert_overlaps_for` call of `propagate_overlap` runs in the
*reverse* direction, where only monotonicity is available. -/

/-- **`insert_overlaps_for` keeps every triple** (the two `touch_state`s, the offset loop, the two
set inserts and the two validations only ever grow slots). -/
theorem insertOverlapsFor_mono (self : TO) (src tgt : MTState) (off : Std.I64)
    (mn mx : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple self s x o) :
    Triple r.2 s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨k, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨mp, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨toset, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨itr, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨self2, oi⟩ := v3
  obtain ⟨b, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
  obtain ⟨v4, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
  obtain ⟨self3, oi1⟩ := v4
  obtain ⟨self4, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
  obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
  obtain ⟨⟨rfl, rfl⟩⟩ : ((oi1, self4) : Bool × TO) = r := Result.ok_injective h22
  show Triple self4 s x o
  have hTa : Triple (tsb bm) s x o :=
    (touchState_triple_idem self src bm tsb h1 s x o).mpr ht
  have hTb : Triple (tsb1 bm1) s x o :=
    (touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3 s x o).mpr hTa
  have hTc : Triple self2 s x o :=
    insertOverlapsForLoop0_some_triple src.tape_no src.tape_cell_state off tgt mn mx
      src.tape_cell_state itr.val itr rfl false (tsb1 bm1) (self2, oi) h13 s x o hTb
  have hmono3 : Triple self3 s x o := by
    split at h17
    · next hb =>
      obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact hTc
    · next hb =>
      obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      exact validate_triple self5 src self6 h25 s x o
        (insert_direct_overlap_triple_preserve self2 src tgt off (b1, self5) h23 s x o hTc)
  exact validate_triple self3 src self4 h19 s x o hmono3

/-- **`insert_overlaps_for` establishes its direct triple** in the non-mutex case. -/
theorem insert_overlaps_for_triple (self : TO) (src tgt : MTState) (off : Std.I64)
    (mn mx : Std.I64) (hmt : HTME src tgt off = Result.ok false) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r) :
    Triple r.2 src tgt off := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨k, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨mp, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨toset, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨itr, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨self2, oi⟩ := v3
  obtain ⟨b, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
  obtain ⟨v4, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
  obtain ⟨self3, oi1⟩ := v4
  obtain ⟨self4, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
  obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
  obtain ⟨⟨rfl, rfl⟩⟩ : ((oi1, self4) : Bool × TO) = r := Result.ok_injective h22
  show Triple self4 src tgt off
  unfold HTME at hmt
  rw [hmt] at h15
  have hb : b = false := (Result.ok_injective h15).symm
  subst hb
  split at h17
  · next hb => simp at hb
  · next hb =>
    obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
    obtain ⟨b1, self5⟩ := v5
    obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
    have h3' : self6 = self3 := by
      simpa using congrArg Prod.fst (Result.ok_injective h26)
    refine validate_triple self3 src self4 h19 src tgt off ?_
    rw [← h3']
    exact validate_triple self5 src self6 h25 src tgt off
      (insert_direct_overlap_triple self2 src tgt off hmt (b1, self5) h23)

/-- **`propagate_overlap` establishes its direct triple** in the non-mutex case: the first
`insert_overlaps_for` inserts it and the rest of the function only grows slots. -/
theorem propagate_overlap_triple (self : TO) (src tgt : MTState) (off : Std.I64)
    (lo hi : Std.I64) (hmt : HTME src tgt off = Result.ok false) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r) :
    Triple r.2 src tgt off := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := v1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := v3
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  have hT1 : Triple self1 src tgt off := insert_overlaps_for_triple self src tgt off lo hi hmt
    (su, self1) h1
  have hT2 : Triple self2 src tgt off := validate_triple self1 src self2 h3 src tgt off hT1
  have hT3 : Triple self3 src tgt off :=
    insertOverlapsFor_mono self2 tgt src i lo hi (tu, self3) h9 src tgt off hT2
  have hT4 : Triple self4 src tgt off := validate_triple self3 src self4 h11 src tgt off hT3
  have hr : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14'
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
  rw [hr]
  exact hT4

end AutomataBuilder.TapeOverlapsTripleInsertSpecs
