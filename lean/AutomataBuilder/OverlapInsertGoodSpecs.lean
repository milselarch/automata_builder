/-
`insert_direct_overlap` **preserves the invariants** its two assertions check (handover item 1 of
session 49), and is itself total.  That closes item 1, so what is left of the whitelist route is
the six loop `Ok`-forms (item 2 of the handover), which each carry `Good`/`RowFun` in their
induction hypothesis and consume this theorem at their step.

`OverlapInsertInvSpecs` fixed the vocabulary (`MutexOK`, `SymOK`, `RowFun`, `Good`, `NegSpec`).
The composite is

```
theorem insert_direct_overlap_ok (self : TO) (src tgt : MTState) (off i : Std.I64)
  (hcode : HNeg.hNeg off = Result.ok i)     -- the code's own negation (`-. off`)
  (hns : NegSpec) (hneg : Neg off = Result.ok i)   -- the assertion's negation, agreeing at (off,i)
  (hgood : Good self) (hrow : RowFun self) :
  ∃ (b : Bool) (self' : TO),
    insert_direct_overlap self src tgt off = Result.ok (b, self') ∧ Good self' ∧ RowFun self'
```

The two writes of `insert_direct_overlap` are *not* individually invariant-preserving: the first
one adds the triple `(src, tgt, off)` while its mirror `(tgt, src, i)` only appears in the
*second* one.  So the symmetry statement is about the **pair** of writes (`SymOK_two_writes`),
stated with the new members of both writes as hypotheses about the *final* relation — the same
shape `merge`'s steps will need.  The degenerate case "both writes hit the same slot"
(`src = tgt ∧ off = i`, which `NegSpec` does not exclude) is handled by *membership* rather than
by an extra hypothesis: the second write's set contains the first one's (`hsub5`), so the triple
the first write added survives (`Triple_second`).

### Finding 1' — the program uses *two different* negations

Handover finding 1 says `let i ← -. offset` is the axiom `Shared0I64…NegI64.neg`.  It is not: it
elaborates to `Aeneas.Std.HNeg.hNeg` = `IScalar.neg`, the *real* `Neg<i64>` (a total function
except at `i64::MIN`), because `offset : i64` there.  The *assertion*
`validate_symmetric_overlaps_for` does use the axiom — `-offset` on a `&i64` is the separate
`Neg<&i64>`, which `FunsExternal.lean:789` leaves axiomatic (`Funs.lean:11627`).  So

* `SymOK` (the assertion's invariant) is stated with the **axiom** — that is what the assertion
  checks;
* the write in the body lands the mirror at the **`IScalar.neg`** value, so the proof needs the
  two to agree at `(off, i)`: that is the `hneg : Neg off = Result.ok i` hypothesis, and it is a
  genuine residue of the extraction (not provable from `hcode` alone).  `NegSpec` stays the
  abstract bundle (totality, involution, zero-preservation) the previous session introduced.

| § | lemma | content |
|---|---|---|
| 1 | `Neg_invol`, `Neg_det`, `Neg_inj`, `Neg_zero`, `HTME_comm` | what `NegSpec` gives, in usable form, and the gate's symmetry at *every* offset |
| 2 | `SymOK_two_writes` / `SymOK_write` | **`SymOK` under a pair / one write-back** |
| 3 | `NoDupKeys`, `RowNodup`, `RowFun_touch` | `RowFun` under one write-back (it only ever changes a row's *values*, never its keys); the index form is bridged to `List.Nodup` of the key list, which is what the row surgery preserves |
| 4 | `validate_triple_iff`, `RowFun_validateMutual`, `rows_preserved_by_validate`, `slot_writeBack_other` | transport through `validate_mutual_overlaps_for` |
| 5 | `MutexOK_first`, `MutexOK_second`, `SymOK_pair`, `Triple_second`, `RowFun_pair`, `mem_of_setInsertBy_fst_false` | the invariants through the two set-inserting writes |
| 6 | `insert_direct_overlap_ok` | the composite |
-/
import AutomataBuilder.OverlapInsertInvSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple touch_triple_slot_iff)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.OverlapInsertInvSpecs

namespace AutomataBuilder.OverlapInsertGoodSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev Touch := automata.tape_overlaps.TapeOverlaps.touch
noncomputable abbrev Neg := Shared0I64.Insts.CoreOpsArithNegI64.neg
/-- The negation **the code actually performs** at `let i ← -. offset`: `Aeneas.Std.HNeg.hNeg`,
i.e. `IScalar.neg`, the real `Neg<i64>` (which fails only at `i64::MIN`).  Note that it is *not*
the axiom `Shared0I64…NegI64.neg` that `validate_symmetric_overlaps_for` uses for the *same* Rust
operation — see finding 1' in the docstring of `insert_direct_overlap_ok`. -/
noncomputable abbrev CNeg : Std.I64 → Result Std.I64 := fun x => Aeneas.Std.HNeg.hNeg x
noncomputable abbrev InsertDirect := automata.tape_overlaps.TapeOverlaps.insert_direct_overlap

/-! ## §1 What `NegSpec` gives -/

/-- `Neg` is an involution on the pairs it succeeds on. -/
theorem Neg_invol (hns : NegSpec) {a b : Std.I64} (h : Neg a = Result.ok b) : Neg b = Result.ok a :=
  (hns.2 a b h).1

/-- `Neg` is injective on successful values (a consequence of the involution). -/
theorem Neg_inj (hns : NegSpec) {a b i : Std.I64} (h1 : Neg a = Result.ok i) (h2 : Neg b = Result.ok i) :
    a = b := by
  have h1' := Neg_invol hns h1
  have h2' := Neg_invol hns h2
  rw [h1'] at h2'
  exact Result.ok_injective h2'

/-- `Neg` is *deterministic*: two successful values at the same argument are equal. -/
theorem Neg_det (hns : NegSpec) {a i j : Std.I64} (h1 : Neg a = Result.ok i) (h2 : Neg a = Result.ok j) :
    i = j := by
  rw [h1] at h2
  exact Result.ok_injective h2

/-- `Neg` sends `0` to `0`. -/
theorem Neg_zero (hns : NegSpec) : Neg 0#i64 = Result.ok 0#i64 := by
  obtain ⟨i, hi⟩ := hns.1 0#i64
  have hiff := (hns.2 0#i64 i hi).2
  have hi0 : i = 0#i64 := hiff.mpr rfl
  rw [hi0] at hi
  exact hi

/-- **`has_tape_mutual_exclusion` is symmetric at every offset** (its three conditions are:
equal tape numbers, different cell states, `offset = 0` — all symmetric). -/
theorem HTME_comm (s x : MTState) (off : Std.I64) : HTME s x off = HTME x s off := by
  show automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion s x off
      = automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion x s off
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

/-! ## §2 `SymOK` under a pair of write-backs -/

/-- **The symmetry invariant survives a pair of write-backs.**  Neither write preserves it on its
own (the first one adds a triple whose mirror the second one creates), so the statement is about
the composite, with the new members of each write related to the *final* relation:

* `hsub1`/`hsub2`: each write-back keeps the set it read (a slot's own members are never dropped);
* `hmir1`/`hmir2`: the mirror of every *new* member of a write-back is a triple of the final
  relation.

A triple of the final relation is then either old (`hok`, transported through both write-backs —
the only transport obligations are memberships, supplied by `hsub1`/`hsub2`), new at the first
write (`hmir1`), or new at the second (`hmir2`, with the "new at the first, kept by the second"
case falling back to `hmir1`). -/
theorem SymOK_two_writes (r0 : TO) (st1 : MTState) (o1 : Std.I64) (bs1 : MTSSet)
    (tb1 : MTSSet → TO) (A : MTSSet)
    (h1 : automata.tape_overlaps.TapeOverlaps.touch r0 st1 o1 = Result.ok (bs1, tb1))
    (st2 : MTState) (o2 : Std.I64) (bs2 : MTSSet) (tb2 : MTSSet → TO) (B : MTSSet)
    (h2 : automata.tape_overlaps.TapeOverlaps.touch (tb1 A) st2 o2
      = Result.ok (bs2, tb2))
    (hsub1 : ∀ x : MTState, x ∈ bs1.elems → x ∈ A.elems)
    (hsub2 : ∀ x : MTState, x ∈ bs2.elems → x ∈ B.elems)
    (hok : SymOK r0)
    (hmir1 : ∀ (x : MTState), x ∈ A.elems → x ∉ bs1.elems → ∀ (j : Std.I64),
      Neg o1 = Result.ok j → Triple (tb2 B) x st1 j)
    (hmir2 : ∀ (x : MTState), x ∈ B.elems → x ∉ bs2.elems → ∀ (j : Std.I64),
      Neg o2 = Result.ok j → Triple (tb2 B) x st2 j) :
    SymOK (tb2 B) := by
  -- the two transports: a triple of `r0` stays through the first write, and through the second
  have step1 : ∀ (s x : MTState) (o : Std.I64), Triple r0 s x o → Triple (tb1 A) s x o := by
    intro s x o ht
    refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple r0 st1 o1 bs1 tb1 h1 A
      x s o ?_ ht
    intro hs ho
    have ht' : Triple r0 st1 x o1 := by
      rw [(mtStateBEq_iff s st1).mp hs, (eqI64_iff o o1).mp ho] at ht
      exact ht
    exact hsub1 x ((touch_triple_slot_iff r0 st1 o1 bs1 tb1 h1 x).mp ht')
  have step2 : ∀ (s x : MTState) (o : Std.I64), Triple (tb1 A) s x o → Triple (tb2 B) s x o := by
    intro s x o ht
    refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple (tb1 A) st2 o2 bs2 tb2 h2 B
      x s o ?_ ht
    intro hs ho
    have ht' : Triple (tb1 A) st2 x o2 := by
      rw [(mtStateBEq_iff s st2).mp hs, (eqI64_iff o o2).mp ho] at ht
      exact ht
    exact hsub2 x ((touch_triple_slot_iff (tb1 A) st2 o2 bs2 tb2 h2 x).mp ht')
  intro s x o j hneg ht
  rcases AutomataBuilder.OverlapInsertInvSpecs.touchBack_triple_forward (tb1 A) st2 o2 bs2 tb2 h2 B
    s x o ht with hA | ⟨hs2, ho2, hx2⟩
  · -- the triple is not in the second write's slot
    rcases AutomataBuilder.OverlapInsertInvSpecs.touchBack_triple_forward r0 st1 o1 bs1 tb1 h1 A
      s x o hA with h0 | ⟨hs1, ho1, hx1⟩
    · exact step2 x s j (step1 x s j (hok s x o j hneg h0))
    · -- new at the first write
      have hss : s = st1 := (mtStateBEq_iff s st1).mp hs1
      have hoo : o = o1 := (eqI64_iff o o1).mp ho1
      rw [hss] at ⊢
      rw [hoo] at hneg
      by_cases hxb : x ∈ bs1.elems
      · exact step2 x st1 j
          (step1 x st1 j (hok st1 x o1 j hneg
            ((touch_triple_slot_iff r0 st1 o1 bs1 tb1 h1 x).mpr hxb)))
      · exact hmir1 x hx1 hxb j hneg
  · -- new at the second write
    have hss : s = st2 := (mtStateBEq_iff s st2).mp hs2
    have hoo : o = o2 := (eqI64_iff o o2).mp ho2
    rw [hss] at ⊢
    rw [hoo] at hneg
    by_cases hxb : x ∈ bs2.elems
    · -- it was already in the second write's set; either old, or new at the first write
      have hB : Triple (tb1 A) st2 x o2 :=
        (touch_triple_slot_iff (tb1 A) st2 o2 bs2 tb2 h2 x).mpr hxb
      by_cases hold : Triple r0 st2 x o2
      · exact step2 x st2 j (step1 x st2 j (hok st2 x o2 j hneg hold))
      · rcases AutomataBuilder.OverlapInsertInvSpecs.touchBack_triple_forward r0 st1 o1 bs1 tb1 h1 A
          st2 x o2 hB with h0 | ⟨hs1, ho1, hx1⟩
        · exact absurd h0 hold
        · have hss1 : st2 = st1 := (mtStateBEq_iff st2 st1).mp hs1
          have hoo1 : o2 = o1 := (eqI64_iff o2 o1).mp ho1
          rw [hoo1] at hneg
          rw [hss1, hoo1] at hold
          rw [hss1]
          exact hmir1 x hx1
            (fun hxx => hold ((touch_triple_slot_iff r0 st1 o1 bs1 tb1 h1 x).mpr hxx)) j hneg
    · exact hmir2 x hx2 hxb j hneg

/-! ## §3 `RowFun` under one write-back

`RowFun` is the per-row "no offset occurs twice" fact (`OverlapInsertInvSpecs`), in the index form
`NoDupKeys`.  A write-back only ever touches a row's *values*: the offset list is either kept
(`bm.entries.set j (off, y)` — the key at `j` is already `off`) or *grown* by a fresh offset
(`bm.entries ++ [(off, y)]` with `off` absent).  Both are `List.Nodup`-preserving, which is why the
row-level predicate is developed in the key-list form `RowNodup` and bridged to the index form
once. -/

/-- One row of the offset map, duplicate-free in its keys (index form) — the row-level part of
`RowFun`. -/
abbrev RowEntry := Std.I64 × MTSSet

/-- The index form of "no offset occurs twice in a row". -/
def NoDupKeys (es : List RowEntry) : Prop :=
  ∀ (i j : Nat) (o : Std.I64) (v v' : MTSSet),
    es[i]? = some (o, v) → es[j]? = some (o, v') → i = j

/-- The same in the key-list form, which is what is preserved by the row surgery. -/
def RowNodup (es : List RowEntry) : Prop := (es.map Prod.fst).Nodup

theorem RowFun_iff (r : TO) :
    RowFun r ↔ ∀ (s : MTState) (om : OffMap),
      lookupBy mtStateBEq s r.overlaps.entries = some om → NoDupKeys om.entries :=
  Iff.rfl

theorem NoDupKeys_of_RowNodup {es : List RowEntry} (h : RowNodup es) : NoDupKeys es := by
  intro i j o v v' h1 h2
  have h' : (es.map Prod.fst).Nodup := h
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp h1).1
  have hki : (es.map Prod.fst)[i]? = some o := by rw [List.getElem?_map, h1]; rfl
  have hkj : (es.map Prod.fst)[j]? = some o := by rw [List.getElem?_map, h2]; rfl
  have hi' : i < (es.map Prod.fst).length := by rw [List.length_map]; exact hi
  exact (List.Nodup.getElem?_inj (xs := es.map Prod.fst) hi' h').mp (by rw [hki, hkj])

theorem RowNodup_of_NoDupKeys : ∀ es : List RowEntry, NoDupKeys es → RowNodup es := by
  intro es
  induction es with
  | nil => intro _; exact List.nodup_nil
  | cons p rest ih =>
    obtain ⟨o, v⟩ := p
    intro h
    rw [RowNodup, List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
      rw [List.getElem?_map] at hk
      obtain ⟨q, hq, hfq⟩ := Option.map_eq_some_iff.mp hk
      have hq' : rest[k]? = some (o, q.2) := by
        have hqe : q = (o, q.2) := Prod.ext hfq rfl
        rw [← hqe]; exact hq
      exact absurd (h 0 (k + 1) o v q.2 List.getElem?_cons_zero
        (by rw [List.getElem?_cons_succ]; exact hq')) (by omega)
    · refine ih ?_
      intro i j o' v1 v2 h1 h2
      have h1' : ((o, v) :: rest)[i + 1]? = some (o', v1) := by
        rw [List.getElem?_cons_succ]; exact h1
      have h2' : ((o, v) :: rest)[j + 1]? = some (o', v2) := by
        rw [List.getElem?_cons_succ]; exact h2
      exact Nat.succ.inj (h (i + 1) (j + 1) o' v1 v2 h1' h2')

/-- Writing a *new value* into a slot whose key is already the written one does not change the
key list at all. -/
theorem RowNodup_set {es : List RowEntry} {j : Nat} {o : Std.I64}
    (hj : (es.map Prod.fst)[j]? = some o) (w : MTSSet) :
    RowNodup (es.set j (o, w)) ↔ RowNodup es := by
  unfold RowNodup
  rw [List.map_set, AutomataBuilder.TransitionProductKeys.set_eq_self_of_getElem? hj]

/-- Appending a *fresh* offset keeps the row duplicate-free. -/
theorem RowNodup_append {es : List RowEntry} {o : Std.I64} (w : MTSSet)
    (hfresh : ∀ v : MTSSet, (o, v) ∉ es) : RowNodup (es ++ [(o, w)]) ↔ RowNodup es := by
  unfold RowNodup
  rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  constructor
  · rintro ⟨h1, -, -⟩; exact h1
  · intro h1
    refine ⟨h1, List.nodup_singleton o, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    intro hab
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
    rw [List.getElem?_map] at hk
    obtain ⟨q, hq, hfq⟩ := Option.map_eq_some_iff.mp hk
    have hqe : q = (o, q.2) := Prod.ext (hfq.trans (hab.trans hb)) rfl
    exact hfresh q.2 (List.mem_iff_getElem?.mpr ⟨k, by rw [← hqe]; exact hq⟩)

theorem RowNodup_singleton (o : Std.I64) (w : MTSSet) : RowNodup [(o, w)] := by
  unfold RowNodup
  simp

/-- **`RowFun` survives one write-back** (whatever set is written in: the write-back only ever
changes a row's values, never its keys). -/
theorem RowFun_touch (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb)) (y : MTSSet)
    (hrow : RowFun self) : RowFun (tb y) := by
  intro s om hget
  have old : ∀ (om : OffMap), lookupBy mtStateBEq s self.overlaps.entries = some om →
      NoDupKeys om.entries := fun om ho => hrow s om ho
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [] at hget
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss] at hget
      have hrow0 : lookupBy mtStateBEq st self.overlaps.entries = none :=
        AutomataBuilder.WhitelistContentSpecs.lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
      rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_append_none mtStateBEq st hrow0] at hget
      simp only [lookupBy, AutomataBuilder.TapeOverlapsTripleSpecs.mtStateBEq_self, reduceIte] at hget
      have hom : om = (⟨[(off, y)]⟩ : OffMap) := (Option.some.inj hget).symm
      rw [hom]
      exact NoDupKeys_of_RowNodup (RowNodup_singleton off y)
    · have hne : mtStateBEq st s = false := by rw [AutomataBuilder.TapeOverlapsTripleSpecs.mtStateBEq_comm]; exact (by
        cases h' : mtStateBEq s st with
        | false => rfl
        | true => exact absurd h' hs)
      rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_append_snoc mtStateBEq s st (⟨[(off, y)]⟩ : OffMap) hne] at hget
      exact old om hget
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow_bm : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    have hnd : RowNodup bm.entries :=
      RowNodup_of_NoDupKeys bm.entries (hrow st bm hrow_bm)
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [] at hget
      have hoff : lookupBy eqI64 off bm.entries = none :=
        AutomataBuilder.WhitelistContentSpecs.lookupBy_none_of_entryIndexBy_none eqI64 eqI64_iff off hk2
      have hfresh : ∀ v : MTSSet, (off, v) ∉ bm.entries := fun v hv =>
        absurd (AutomataBuilder.RemapCodeGlue.lookupBy_some_of_mem eqI64 eqI64_iff hv) (by rw [hoff]; simp)
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss] at hget
        rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hget
        have hom : om = (⟨bm.entries ++ [(off, y)]⟩ : OffMap) := (Option.some.inj hget).symm
        rw [hom]
        exact NoDupKeys_of_RowNodup ((RowNodup_append y hfresh).mpr hnd)
      · have hne : s ≠ st := fun he => hs ((mtStateBEq_iff s st).mpr he)
        rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne] at hget
        exact old om hget
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [] at hget
      have hkey : (bm.entries.map Prod.fst)[j]? = some off :=
        AutomataBuilder.TransitionProductKeys.entryIndexBy_some_getElem? eqI64 eqI64_iff off hk2
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss] at hget
        rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hget
        have hom : om = (⟨bm.entries.set j (off, y)⟩ : OffMap) := (Option.some.inj hget).symm
        rw [hom]
        exact NoDupKeys_of_RowNodup ((RowNodup_set hkey y).mpr hnd)
      · have hne : s ≠ st := fun he => hs ((mtStateBEq_iff s st).mpr he)
        rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne] at hget
        exact old om hget

/-! ## §4 Transport of the invariants, and the pieces of the composite -/

/-- The invariants depend on the relation only through its triples. -/
theorem MutexOK_mono {r r' : TO} (h : MutexOK r)
    (ht : ∀ (s x : MTState) (o : Std.I64), Triple r' s x o ↔ Triple r s x o) : MutexOK r' :=
  fun s x hT => h s x ((ht s x 0#i64).mp hT)

theorem SymOK_mono {r r' : TO} (h : SymOK r)
    (ht : ∀ (s x : MTState) (o : Std.I64), Triple r' s x o ↔ Triple r s x o) : SymOK r' :=
  fun s x o i hneg hT => (ht x s i).mpr (h s x o i hneg ((ht s x o).mp hT))

theorem RowFun_mono {r r' : TO}
    (h : ∀ (s : MTState) (om : OffMap), lookupBy mtStateBEq s r'.overlaps.entries = some om →
      lookupBy mtStateBEq s r.overlaps.entries = some om) (hr : RowFun r) : RowFun r' :=
  fun s om hg => hr s om (h s om hg)

/-- **`validate_mutual_overlaps_for` changes no triple** (it touches a slot and writes the set it
read straight back), so both directions of the triple relation survive it. -/
theorem validate_triple_iff (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (s : MTState) (x : MTState) (o : Std.I64) :
    Triple self' s x o ↔ Triple self s x o := by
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
    exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self st 0#i64 bs tb
      h1 s x o
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-- `RowFun` survives `validate_mutual_overlaps_for` as well (same write-back shape as a `touch`
written straight back). -/
theorem RowFun_validateMutual (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (hrow : RowFun self) : RowFun self' := by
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
    exact RowFun_touch self st 0#i64 bs tb h1 bs hrow
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-- A slot of a relation names the row it belongs to. -/
theorem exists_row_of_slot {r : TO} {s : MTState} {o : Std.I64} {ts : MTSSet}
    (h : AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot r s o = some ts) :
    ∃ om : OffMap, lookupBy mtStateBEq s r.overlaps.entries = some om := by
  unfold AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot at h
  cases h1 : lookupBy mtStateBEq s r.overlaps.entries with
  | none => rw [h1] at h; cases h
  | some om => exact ⟨om, rfl⟩

/-- A write-back leaves every slot other than the one it writes alone. -/
theorem slot_writeBack_other (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (s : MTState) (o : Std.I64)
    (hne : ¬ (mtStateBEq s st = true ∧ eqI64 o off = true)) :
    AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot (tb y) s o
      = AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot self s o := by
  by_cases hs : mtStateBEq s st = true
  · have ho : eqI64 o off = false := by
      cases h' : eqI64 o off with
      | false => rfl
      | true => exact absurd ⟨hs, h'⟩ hne
    have hss : s = st := (mtStateBEq_iff s st).mp hs
    rw [hss]
    exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_slot_other_off self st off bs tb h y
      o ho
  · have hne' : mtStateBEq s st = false := by
      cases h' : mtStateBEq s st with
      | false => rfl
      | true => exact absurd h' hs
    exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_slot_other_state self st s off bs tb h
      y o hne'

/-! ## §5 The invariants through `insert_direct_overlap`'s writes -/

/-- **`MutexOK` after the first set-inserting write** (`src`'s slot at `off` becomes
`bs2 ∪ {tgt}`): its old members are guarded by `MutexOK`, and the new one by the gate that let the
non-mutex branch run. -/
theorem MutexOK_first (self : TO) (src tgt : MTState) (off i : Std.I64)
    (bs bs1 bs2 bs3 : MTSSet) (tb0 tb1 tb2 : MTSSet → TO)
    (hmt : HTME src tgt off = Result.ok false)
    (h1 : automata.tape_overlaps.TapeOverlaps.touch self src off = Result.ok (bs, tb0))
    (h3 : automata.tape_overlaps.TapeOverlaps.touch (tb0 bs) tgt i = Result.ok (bs1, tb1))
    (h4 : automata.tape_overlaps.TapeOverlaps.touch (tb1 bs1) src off
      = Result.ok (bs2, tb2))
    (hnew : ∀ x : MTState, x ∈ bs3.elems → x ∈ bs2.elems ∨ x = tgt)
    (hm : MutexOK self) : MutexOK (tb2 bs3) := by
  refine MutexOK_write (tb1 bs1) src off bs2 tb2 h4 bs3
    (MutexOK_touch (tb0 bs) tgt i bs1 tb1 h3 (MutexOK_touch self src off bs tb0 h1 hm)) ?_
  intro x hx hoff
  rcases hnew x hx with h | rfl
  · have ht : Triple (tb1 bs1) src x off :=
      (touch_triple_slot_iff (tb1 bs1) src off bs2 tb2 h4 x).mpr h
    rw [hoff] at ht
    exact MutexOK_touch (tb0 bs) tgt i bs1 tb1 h3
      (MutexOK_touch self src off bs tb0 h1 hm) src x ht
  · rw [← hoff]
    exact hmt

/-- **`MutexOK` after the second set-inserting write** (`tgt`'s slot at `i` becomes
`bs4 ∪ {src}`).  The new member is `src`, whose gate value at `0` the caller has to supply: it
follows from the gate at `off` together with `i = 0 → off = 0` (`NegSpec`) and the symmetry of the
gate. -/
theorem MutexOK_second (r : TO) (tgt src : MTState) (i : Std.I64) (bs4 bs5 : MTSSet)
    (tb3 : MTSSet → TO)
    (h6 : automata.tape_overlaps.TapeOverlaps.touch r tgt i = Result.ok (bs4, tb3))
    (hnew : ∀ x : MTState, x ∈ bs5.elems → x ∈ bs4.elems ∨ x = src)
    (hsrc : i = 0#i64 → HTME tgt src 0#i64 = Result.ok false)
    (hm : MutexOK r) : MutexOK (tb3 bs5) := by
  refine MutexOK_write r tgt i bs4 tb3 h6 bs5 hm ?_
  intro x hx hi0
  rcases hnew x hx with h | rfl
  · have ht : Triple r tgt x i := (touch_triple_slot_iff r tgt i bs4 tb3 h6 x).mpr h
    rw [hi0] at ht
    exact hm tgt x ht
  · exact hsrc hi0

/-- **`SymOK` after both set-inserting writes.**  The two writes have to be done together: the
first one adds `(src, tgt, off)`, whose mirror `(tgt, src, i)` is the *second* one's new member.
The caller supplies that mirror (`htgt`) and the fact that it is a triple of the final relation,
plus `src ∈ bs5` for the mirror of the first write's new member. -/
theorem SymOK_pair (r : TO) (src tgt : MTState) (off i : Std.I64)
    (bs2 bs3 bs4 bs5 : MTSSet) (tb2 tb3 : MTSSet → TO)
    (hns : NegSpec) (hneg : Neg off = Result.ok i)
    (h4 : automata.tape_overlaps.TapeOverlaps.touch r src off = Result.ok (bs2, tb2))
    (h6 : automata.tape_overlaps.TapeOverlaps.touch (tb2 bs3) tgt i = Result.ok (bs4, tb3))
    (hsub3 : ∀ x : MTState, x ∈ bs2.elems → x ∈ bs3.elems)
    (hsub5 : ∀ x : MTState, x ∈ bs4.elems → x ∈ bs5.elems)
    (hnew3 : ∀ x : MTState, x ∈ bs3.elems → x ∈ bs2.elems ∨ x = tgt)
    (hnew5 : ∀ x : MTState, x ∈ bs5.elems → x ∈ bs4.elems ∨ x = src)
    (htgt : Triple (tb3 bs5) src tgt off)
    (hsrc5 : src ∈ bs5.elems)
    (hs : SymOK r) : SymOK (tb3 bs5) := by
  refine SymOK_two_writes r src off bs2 tb2 bs3 h4 tgt i bs4 tb3 bs5 h6 hsub3 hsub5 hs ?_ ?_
  · -- the mirror of the first write's new member is the second write's new member
    intro x hx hnx j hj
    have hx' : x = tgt := by
      rcases hnew3 x hx with h | h
      · exact absurd h hnx
      · exact h
    have hji : j = i := Neg_det hns hj hneg
    rw [hx', hji]
    exact (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff (tb2 bs3) tgt i bs4 tb3 h6 bs5 src).mpr hsrc5
  · -- the mirror of the second write's new member is the triple the first write added
    intro x hx hnx j hj
    have hx' : x = src := by
      rcases hnew5 x hx with h | h
      · exact absurd h hnx
      · exact h
    have hjoff : j = off := Neg_det hns hj (Neg_invol hns hneg)
    rw [hx', hjoff]
    exact htgt

/-- **The mirror triple of the first write survives the second one.**  `tgt ∈ (src, off)` after
the first write, and the second write only touches the `(tgt, i)` slot; if the two slots coincide
the second write's set contains the first one's. -/
theorem Triple_second (r : TO) (src tgt : MTState) (off i : Std.I64) (bs3 bs4 bs5 : MTSSet)
    (tb3 : MTSSet → TO)
    (h6 : automata.tape_overlaps.TapeOverlaps.touch r tgt i = Result.ok (bs4, tb3))
    (hsub5 : ∀ x : MTState, x ∈ bs4.elems → x ∈ bs5.elems)
    (hslot : AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot r src off = some bs3)
    (htgt3 : tgt ∈ bs3.elems) : Triple (tb3 bs5) src tgt off := by
  by_cases hne : mtStateBEq src tgt = true ∧ eqI64 off i = true
  · obtain ⟨hs, ho⟩ := hne
    have hss : src = tgt := (mtStateBEq_iff src tgt).mp hs
    have hoo : off = i := (eqI64_iff off i).mp ho
    have hself : AutomataBuilder.TapeOverlapsTripleInsertSpecs.slot r tgt i = some bs3 := by
      rw [← hss, ← hoo]; exact hslot
    rw [hss, hoo]
    refine (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff r tgt i bs4 tb3
      h6 bs5 tgt).mpr ?_
    exact hsub5 tgt ((touch_triple_slot_iff r tgt i bs4 tb3 h6 tgt).mp
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.triple_slot_iff r tgt tgt i).mpr
        ⟨bs3, hself, htgt3⟩))
  · refine (AutomataBuilder.TapeOverlapsTripleInsertSpecs.triple_slot_iff (tb3 bs5) src tgt
      off).mpr ⟨bs3, ?_, htgt3⟩
    rw [slot_writeBack_other r tgt i bs4 tb3 h6 bs5 src off hne]
    exact hslot

/-- **`RowFun` through the four write-backs.** -/
theorem RowFun_pair (r : TO) (src tgt : MTState) (off i : Std.I64)
    (bs bs1 bs2 bs3 bs4 bs5 : MTSSet) (tb0 tb1 tb2 tb3 : MTSSet → TO)
    (h1 : automata.tape_overlaps.TapeOverlaps.touch r src off = Result.ok (bs, tb0))
    (h3 : automata.tape_overlaps.TapeOverlaps.touch (tb0 bs) tgt i = Result.ok (bs1, tb1))
    (h4 : automata.tape_overlaps.TapeOverlaps.touch (tb1 bs1) src off = Result.ok (bs2, tb2))
    (h6 : automata.tape_overlaps.TapeOverlaps.touch (tb2 bs3) tgt i = Result.ok (bs4, tb3))
    (hrow : RowFun r) : RowFun (tb3 bs5) := by
  refine RowFun_touch (tb2 bs3) tgt i bs4 tb3 h6 bs5 ?_
  refine RowFun_touch (tb1 bs1) src off bs2 tb2 h4 bs3 ?_
  exact RowFun_touch (tb0 bs) tgt i bs1 tb1 h3 bs1 (RowFun_touch r src off bs tb0 h1 bs hrow)

/-- **`SymOK` under *one* write-back** (the single-write half of `SymOK_two_writes`, needed for
the branch in which the set insert adds nothing). -/
theorem SymOK_write (r : TO) (st : MTState) (off : Std.I64) (bs A : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch r st off = Result.ok (bs, tb))
    (hsub : ∀ x : MTState, x ∈ bs.elems → x ∈ A.elems)
    (hok : SymOK r)
    (hnew : ∀ (x : MTState), x ∈ A.elems → x ∉ bs.elems → ∀ (j : Std.I64),
      Neg off = Result.ok j → Triple (tb A) x st j) :
    SymOK (tb A) := by
  intro s x o j hneg ht
  rcases AutomataBuilder.OverlapInsertInvSpecs.touchBack_triple_forward r st off bs tb h A s x o ht
    with h1 | ⟨hs, ho, hx⟩
  · have hm := hok s x o j hneg h1
    refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple r st off bs tb h A
      (x := s) (s := x) (o := j) ?_ hm
    intro hxs hjs
    have ht' : Triple r st s off := by
      rw [(mtStateBEq_iff x st).mp hxs, (eqI64_iff j off).mp hjs] at hm
      exact hm
    exact hsub s ((touch_triple_slot_iff r st off bs tb h s).mp ht')
  · have hss : s = st := (mtStateBEq_iff s st).mp hs
    have hoo : o = off := (eqI64_iff o off).mp ho
    rw [hss] at ⊢
    rw [hoo] at hneg
    by_cases hxb : x ∈ bs.elems
    · have hm : Triple r x st j := hok st x off j hneg
        ((touch_triple_slot_iff r st off bs tb h x).mpr hxb)
      refine AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple r st off bs tb h A
        (x := st) (s := x) (o := j) ?_ hm
      intro hxs hjs
      rw [(mtStateBEq_iff x st).mp hxs, (eqI64_iff j off).mp hjs] at hm
      exact hsub st ((touch_triple_slot_iff r st off bs tb h st).mp hm)
    · exact hnew x hx hxb j hneg

/-- The set insert really added nothing (its `Bool` is `false`): the element was there. -/
theorem mem_of_setInsertBy_fst_false {α : Type _} (eq : α → α → Bool)
    (heq : ∀ a b : α, eq a b = true ↔ a = b) (x : α) :
    ∀ {l : List α}, (setInsertBy eq x l).1 = false → x ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [setInsertBy])
  | cons t' rest ih =>
    intro h
    by_cases hc : eq x t' = true
    · have hx : x = t' := (heq x t').mp hc
      rw [hx]
      exact List.mem_cons_self ..
    · have hcf : eq x t' = false := by
        cases h' : eq x t' with
        | false => rfl
        | true => exact absurd h' hc
      rw [setInsertBy, if_neg (by rw [hcf]; simp)] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- `validate_mutual_overlaps_for` does not destroy any row (it writes back a set into the slot it
read, which leaves every row's *key* list alone). -/
theorem rows_preserved_by_validate (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (s : MTState) :
    (∃ om : OffMap, lookupBy mtStateBEq s self.overlaps.entries = some om) →
      ∃ om : OffMap, lookupBy mtStateBEq s self'.overlaps.entries = some om := by
  intro hex
  obtain ⟨om0, hget0⟩ := hex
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
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss]
      obtain ⟨om, hlt, -⟩ :=
        AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_set self st 0#i64 bs tb h1 bs
      exact ⟨om, hlt⟩
    · have hne : mtStateBEq s st = false := by
        cases h' : mtStateBEq s st with
        | false => rfl
        | true => exact absurd h' hs
      refine ⟨om0, ?_⟩
      rw [AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_lookup_other self st s 0#i64 bs tb h1 bs
        hne]
      exact hget0
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §6 `insert_direct_overlap` is total, and keeps `Good` and `RowFun` -/

/-- **`insert_direct_overlap` succeeds and preserves the invariants** (handover item 1 of
session 49).  The two `debug_assert!`s are `OverlapAssertTotalSpecs`'s lemmas, applied at the
relation the two writes leave behind (`tb3 bs5`); `Good`/`RowFun` are transported through the
`validate_mutual_overlaps_for` call (which writes back the set it read) via
`validate_triple_iff`.

The `Neg` axiom is passed as `NegSpec` (`hns`), together with the equation `Neg off = Result.ok i`
that the `let i ← -. offset` step produces (`hneg`): nothing about `i` is otherwise available. -/
theorem insert_direct_overlap_ok (self : TO) (src tgt : MTState) (off i : Std.I64)
    (hcode : Aeneas.Std.HNeg.hNeg off = Result.ok i) (hns : NegSpec) (hneg : Neg off = Result.ok i)
    (hgood : Good self) (hrow : RowFun self) :
    ∃ (b : Bool) (self' : TO),
      automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
        = Result.ok (b, self') ∧ Good self' ∧ RowFun self' := by
  obtain ⟨hm0, hs0⟩ := hgood
  obtain ⟨b0, hmt⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  cases b0 with
  | true =>
    refine ⟨false, self, ?_, ⟨hm0, hs0⟩, hrow⟩
    unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap
    rw [hmt]
    simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq]
  | false =>
    obtain ⟨bs, tb0, h1⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok self src off
    obtain ⟨bs1, tb1, h3⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok (tb0 bs) tgt i
    obtain ⟨bs2, tb2, h4⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok (tb1 bs1) src off
    set bs3 : MTSSet := ⟨(setInsertBy mtStateBEq tgt bs2.elems).2⟩ with hbs3def
    have h5 : alloc.collections.btree.set.BTreeSet.insert allocInst MTStateOrd bs2 tgt
        = Result.ok ((setInsertBy mtStateBEq tgt bs2.elems).1, bs3) := by
      rw [hbs3def]
      exact btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt
    have hsub3 : ∀ x : MTState, x ∈ bs2.elems → x ∈ bs3.elems := by
      intro x hx
      rw [hbs3def]
      exact AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_of_mem mtStateBEq tgt x hx
    have hnew3 : ∀ x : MTState, x ∈ bs3.elems → x ∈ bs2.elems ∨ x = tgt := by
      intro x hx
      rw [hbs3def] at hx
      exact ((AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq mtStateBEq_iff tgt
        x _).mp hx).symm
    have htgt3 : tgt ∈ bs3.elems := by
      rw [hbs3def]
      exact AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_self mtStateBEq mtStateBEq_iff tgt _
    have hs1 : SymOK (tb1 bs1) :=
      SymOK_touch (tb0 bs) tgt i bs1 tb1 h3 (SymOK_touch self src off bs tb0 h1 hs0)
    have hm3 : MutexOK (tb2 bs3) :=
      MutexOK_first self src tgt off i bs bs1 bs2 bs3 tb0 tb1 tb2 hmt h1 h3 h4 hnew3 hm0
    by_cases hb1 : (setInsertBy mtStateBEq tgt bs2.elems).1 = true
    · -- the insert added the target: both writes happen
      obtain ⟨bs4, tb3, h6⟩ := AutomataBuilder.OverlapAssertTotalSpecs.touch_ok (tb2 bs3) tgt i
      set bs5 : MTSSet := ⟨(setInsertBy mtStateBEq src bs4.elems).2⟩ with hbs5def
      have h7 : alloc.collections.btree.set.BTreeSet.insert allocInst MTStateOrd bs4 src
          = Result.ok ((setInsertBy mtStateBEq src bs4.elems).1, bs5) := by
        rw [hbs5def]
        exact btreeSet_insert_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
          mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src
      have hsub5 : ∀ x : MTState, x ∈ bs4.elems → x ∈ bs5.elems := by
        intro x hx
        rw [hbs5def]
        exact AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_of_mem mtStateBEq src x hx
      have hnew5 : ∀ x : MTState, x ∈ bs5.elems → x ∈ bs4.elems ∨ x = src := by
        intro x hx
        rw [hbs5def] at hx
        exact ((AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq mtStateBEq_iff src
          x _).mp hx).symm
      have hsrc5 : src ∈ bs5.elems := by
        rw [hbs5def]
        exact AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_self mtStateBEq mtStateBEq_iff src _
      have hsrcgate : i = 0#i64 → HTME tgt src 0#i64 = Result.ok false := by
        intro hi0
        have hoff0 : off = 0#i64 := (hns.2 off i hneg).2.mp hi0
        rw [HTME_comm, ← hoff0]
        exact hmt
      have hm4 : MutexOK (tb3 bs5) :=
        MutexOK_second (tb2 bs3) tgt src i bs4 bs5 tb3 h6 hnew5 hsrcgate hm3
      have htgt : Triple (tb3 bs5) src tgt off := by
        refine Triple_second (tb2 bs3) src tgt off i bs3 bs4 bs5 tb3 h6 hsub5 ?_ htgt3
        exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_slot_self (tb1 bs1) src off bs2
          tb2 h4 bs3
      have hs4 : SymOK (tb3 bs5) :=
        SymOK_pair (tb1 bs1) src tgt off i bs2 bs3 bs4 bs5 tb2 tb3 hns hneg h4 h6 hsub3 hsub5
          hnew3 hnew5 htgt hsrc5 hs1
      have hrow4 : RowFun (tb3 bs5) :=
        RowFun_pair self src tgt off i bs bs1 bs2 bs3 bs4 bs5 tb0 tb1 tb2 tb3 h1 h3 h4 h6 hrow
      obtain ⟨self5, h8⟩ :=
        AutomataBuilder.OverlapAssertTotalSpecs.validate_mutual_overlaps_for_ok (tb3 bs5) src
          (fun x hx => hm4 src x hx)
      have hiff : ∀ (s x : MTState) (o : Std.I64), Triple self5 s x o ↔ Triple (tb3 bs5) s x o :=
        fun s x o => validate_triple_iff (tb3 bs5) src self5 h8 s x o
      have hrow5 : RowFun self5 := RowFun_validateMutual (tb3 bs5) src self5 h8 hrow4
      have hgood5 : Good self5 := ⟨MutexOK_mono hm4 hiff, SymOK_mono hs4 hiff⟩
      have hex : ∃ om : OffMap, lookupBy mtStateBEq src (tb3 bs5).overlaps.entries = some om := by
        by_cases hst : mtStateBEq src tgt = true
        · have hsr : src = tgt := (mtStateBEq_iff src tgt).mp hst
          obtain ⟨om, hlt, -⟩ :=
            AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_set (tb2 bs3) tgt i bs4 tb3 h6 bs5
          exact ⟨om, by rw [hsr]; exact hlt⟩
        · have hne : mtStateBEq src tgt = false := by
            cases h' : mtStateBEq src tgt with
            | false => rfl
            | true => exact absurd h' hst
          obtain ⟨om, hlt, -⟩ :=
            AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_set (tb1 bs1) src off bs2 tb2 h4 bs3
          refine ⟨om, ?_⟩
          rw [AutomataBuilder.TapeOverlapsTripleSpecs.touchBack_lookup_other (tb2 bs3) tgt src i
            bs4 tb3 h6 bs5 hne]
          exact hlt
      obtain ⟨om4, hget4⟩ := hex
      obtain ⟨om, hget⟩ := rows_preserved_by_validate (tb3 bs5) src self5 h8 src ⟨om4, hget4⟩
      have hnd : ∀ (o : Std.I64) (v1 v2 : MTSSet), (o, v1) ∈ om.entries →
          (o, v2) ∈ om.entries → v1 = v2 :=
        RowFun_weak hrow5 hget
      obtain ⟨u, h9⟩ :=
        AutomataBuilder.OverlapAssertTotalSpecs.validate_symmetric_overlaps_for_ok self5 src om
          hget hnd hns.1 hgood5.2
      refine ⟨true, self5, ?_, hgood5, hrow5⟩
      unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap
      rw [hmt]
      simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false]
      rw [h1]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [hcode]; simp only [Aeneas.Std.bind_ok]
      rw [h3]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h4]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h5]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [if_pos hb1]
      rw [h6]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h7]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h8]; simp only [Aeneas.Std.bind_ok]
      rw [h9]; simp only [Aeneas.Std.bind_ok]
    · -- the insert added nothing: the relation before it is the final one
      have hb1' : (setInsertBy mtStateBEq tgt bs2.elems).1 = false := by
        cases h' : (setInsertBy mtStateBEq tgt bs2.elems).1 with
        | false => rfl
        | true => exact absurd h' hb1
      have htgt_in : tgt ∈ bs2.elems :=
        mem_of_setInsertBy_fst_false mtStateBEq mtStateBEq_iff tgt hb1'
      have hback : ∀ x : MTState, x ∈ bs3.elems → x ∈ bs2.elems := by
        intro x hx
        rcases hnew3 x hx with h | h
        · exact h
        · rw [h]; exact htgt_in
      have hs3 : SymOK (tb2 bs3) :=
        SymOK_write (tb1 bs1) src off bs2 bs3 tb2 h4 hsub3 hs1
          (fun x hx hnb _ _ => absurd (hback x hx) hnb)
      have hrow3 : RowFun (tb2 bs3) :=
        RowFun_touch (tb1 bs1) src off bs2 tb2 h4 bs3
          (RowFun_touch (tb0 bs) tgt i bs1 tb1 h3 bs1
            (RowFun_touch self src off bs tb0 h1 bs hrow))
      refine ⟨false, tb2 bs3, ?_, ⟨hm3, hs3⟩, hrow3⟩
      unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap
      rw [hmt]
      simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false]
      rw [h1]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [hcode]; simp only [Aeneas.Std.bind_ok]
      rw [h3]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h4]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [h5]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      rw [if_neg hb1]

end AutomataBuilder.OverlapInsertGoodSpecs
