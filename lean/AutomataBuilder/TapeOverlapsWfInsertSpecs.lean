/-
The **insertion phase** keeps the relation's representation invariants (`Wf`).

`TapeOverlapsSetNodupSpecs` carried `Wf` through the round's *deletions* (`deleteState_wf`) and
through a single `touch`/`touch_state` write-back; this module does the other half: the whole
insertion layer the analysis runs before the deletions.

Nothing here uses the *semantics* of the analysis (no `MutexOK`/`SymOK`/`Neg` hypothesis): `Wf` is
about the relation's representation, and every write-back in this layer either hands back the set
it read or an `insert` of that set, which is exactly the two cases `SetNodup_touch`/`KeyNodup_touch`
cover.

| § | lemma | content |
|---|---|---|
| 1 | `SetNodup_read` / `RowSetNodup_read` | the set (row) a `touch` (`touch_state`) hands out is duplicate-free |
| 2 | `KeyNodup_touch` | a `touch` write-back keeps the rows' keys duplicate-free |
| 3 | `Wf_touchBackSet` / `Wf_touchBack` / `Wf_touchStateBack` | `Wf` under one write-back |
| 4 | `Wf_validateMutual` | `Wf` through `validate_mutual_overlaps_for` |
-/
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.EntryTermsValueSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.TapeOverlapsSetNodupSpecs
  (RowSetNodup SetNodup KeyNodup Wf SetNodup_touch SetNodup_touchState KeyNodup_touchState
   rowSetNodup_singleton key_ne_of_lookupBy_none)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match lookupBy_set_other
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none)

namespace AutomataBuilder.TapeOverlapsWfInsertSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev emptySet : MTSSet := AutomataBuilder.TapeOverlapsSpecs.emptySet
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone

/-- The empty row is duplicate-free. -/
theorem rowSetNodup_empty : RowSetNodup ({ entries := [] } : OffMap) := by
  intro o ts hlk
  exact absurd hlk (by simp [lookupBy])

/-! ## §1 The set a `touch` hands out -/

/-- **The set `touch` returns is duplicate-free**, provided the relation is (the branches hand
out the empty set, the empty set, and the stored set). -/
theorem SetNodup_read (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hnd : SetNodup self) : bs.elems.Nodup := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hbs, -⟩ := h
    rw [← hbs]
    exact List.nodup_nil
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow_bm : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hbs, -⟩ := h
      rw [← hbs]
      exact List.nodup_nil
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hbs, -⟩ := h
      rw [← hbs]
      exact hnd st bm hrow_bm off bs0 (lookupBy_of_entryIndexBy_some eqI64 eqI64_iff off hk2)

/-- The same for the row `touch_state` hands out. -/
theorem RowSetNodup_read (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (hnd : SetNodup self) : RowSetNodup bm := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hbm, -⟩ := h
    rw [← hbm]
    show RowSetNodup ({ entries := [] } : OffMap)
    exact rowSetNodup_empty
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hbm, -⟩ := h
    rw [← hbm]
    exact hnd st bm0 (lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk)

/-! ## §2 `KeyNodup` under a `touch` write-back -/

/-- **A `touch` write-back keeps `KeyNodup`** (`touch` appends a row only when the key is absent,
and otherwise rewrites the row in place) — the `touch` mirror of `KeyNodup_touchState`. -/
theorem KeyNodup_touch (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (hnd : KeyNodup self) : KeyNodup (tb y) := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    show ((self.overlaps.entries ++
      [(st, ({ entries := [(off, y)] } : OffMap))]).map (fun p => p.1)).Nodup
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton st, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    intro hab
    obtain ⟨p, hp, hpa⟩ := List.mem_map.mp ha
    exact key_ne_of_lookupBy_none mtStateBEq mtStateBEq_iff st self.overlaps.entries hrow p hp
      (by rw [hpa, hab, hb])
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hkey : (self.overlaps.entries.map (fun p => p.1))[i]? = some st :=
      AutomataBuilder.TransitionProductKeys.entryIndexBy_some_getElem? mtStateBEq mtStateBEq_iff
        st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      show ((self.overlaps.entries.set i
        (st, ({ entries := bm.entries ++ [(off, y)] } : OffMap))).map (fun p => p.1)).Nodup
      rw [List.map_set, AutomataBuilder.TransitionProductKeys.set_eq_self_of_getElem? hkey]
      exact hnd
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      show ((self.overlaps.entries.set i
        (st, ({ entries := bm.entries.set j (off, y) } : OffMap))).map (fun p => p.1)).Nodup
      rw [List.map_set, AutomataBuilder.TransitionProductKeys.set_eq_self_of_getElem? hkey]
      exact hnd

/-! ## §3 `Wf` under one write-back -/

/-- **`Wf` after a `touch` write-back** of a duplicate-free set. -/
theorem Wf_touchBackSet (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (hy : y.elems.Nodup) (hwf : Wf self) : Wf (tb y) :=
  ⟨SetNodup_touch self st off bs tb h y hy hwf.1,
   KeyNodup_touch self st off bs tb h y hwf.2⟩

/-- **`Wf` after a `touch` write-back of the set it read** — the shape every call site in the
insertion layer has. -/
theorem Wf_touchBack (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hwf : Wf self) : Wf (tb bs) :=
  Wf_touchBackSet self st off bs tb h bs (SetNodup_read self st off bs tb h hwf.1) hwf

/-- **`Wf` after a `touch_state` write-back** of a duplicate-free row. -/
theorem Wf_touchStateBack (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (y : OffMap) (hy : RowSetNodup y) (hwf : Wf self) : Wf (back y) :=
  ⟨SetNodup_touchState self st bm back h y hy hwf.1,
   KeyNodup_touchState self st bm back h y hwf.2⟩

/-! ## §4 `validate_mutual_overlaps_for`

It is a `touch` at offset `0` whose write-back is handed the set it read, so `Wf` goes through
`Wf_touchBack` — the `Wf` mirror of `OverlapInsertGoodSpecs.RowFun_validateMutual`. -/

theorem Wf_validateMutual (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (hwf : Wf self) : Wf self' := by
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
    exact Wf_touchBack self st 0#i64 bs tb h1 hwf
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §5 The set insert -/

/-- When the insert reports "not added" the element was already there and the list is unchanged. -/
theorem setInsertBy_snd_of_fst_false {T : Type _} (eq : T → T → Bool) (t : T) :
    ∀ l : List T, (setInsertBy eq t l).1 = false → (setInsertBy eq t l).2 = l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [setInsertBy])
  | cons t' rest ih =>
    intro h
    by_cases hc : eq t t' = true
    · simp only [setInsertBy, hc, if_pos]
    · have hcf : eq t t' = false := by
        cases h' : eq t t' with
        | false => rfl
        | true => exact absurd h' hc
      rw [setInsertBy, if_neg (by rw [hcf]; simp)] at h ⊢
      simp only [] at h ⊢
      rw [ih h]

/-- **`Wf` after a `touch` write-back of an `insert`ed set** — the shape of
`insert_direct_overlap`'s two inserts. -/
theorem Wf_touchBackInsert (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTState) (hwf : Wf self) :
    Wf (tb (⟨(setInsertBy mtStateBEq x bs.elems).2⟩ : MTSSet)) :=
  Wf_touchBackSet self st off bs tb h _
    (AutomataBuilder.EntryTermsValueSpecs.setInsertBy_nodup mtStateBEq mtStateBEq_iff x bs.elems
      (SetNodup_read self st off bs tb h hwf.1)) hwf

/-! ## §6 `insert_direct_overlap` -/

/-- **`insert_direct_overlap` keeps `Wf`** (the `Wf` half of
`OverlapInsertGoodSpecs.insert_direct_overlap_ok`): each of the four write-backs hands back the set
it read, and the two set inserts hand back an `insert` of it, so no slot ever becomes
duplicate-filled and no row is created twice. -/
theorem Wf_insertDirect (self : TO) (src tgt : MTState) (off : Std.I64) (b : Bool) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok (b, self'))
    (hwf : Wf self) : Wf self' := by
  obtain ⟨b0, hmt⟩ := AutomataBuilder.OverlapKeyLoopSpecs.hasTapeMutualExclusion_ok src tgt off
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at h
  rw [hmt] at h
  cases b0 with
  | true =>
    simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hwf
  | false =>
    simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb0⟩ := v1
    obtain ⟨i, hcode, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨bs1, tb1⟩ := v2
    obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5
    obtain ⟨bs2, tb2⟩ := v3
    obtain ⟨v4, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    obtain ⟨b1, bs3⟩ := v4
    -- the three read-sets, and the insert of the target
    have w1 : Wf (tb0 bs) := Wf_touchBack self src off bs tb0 h1 hwf
    have w2 : Wf (tb1 bs1) := Wf_touchBack (tb0 bs) tgt i bs1 tb1 h4 w1
    have w3 : Wf (tb2 bs2) := Wf_touchBack (tb1 bs1) src off bs2 tb2 h6 w2
    have hnd2 : bs2.elems.Nodup := SetNodup_read (tb1 bs1) src off bs2 tb2 h6 w2.1
    have hins := btreeSet_insert_eq (A := alloc.alloc.Global) allocInst MTStateOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
      AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt
    rw [hins, Result.ok.injEq, Prod.mk.injEq] at h8
    obtain ⟨hb1, hbs3⟩ := h8
    have hy3 : bs3.elems.Nodup := by
      rw [← hbs3]
      exact AutomataBuilder.EntryTermsValueSpecs.setInsertBy_nodup mtStateBEq mtStateBEq_iff tgt
        bs2.elems hnd2
    have h9' : (if b1 = true then
        (do
        let (bs4, touch_back3) ←
          automata.tape_overlaps.TapeOverlaps.touch (tb2 bs3) tgt i
        let (_, bs5) ←
          alloc.collections.btree.set.BTreeSet.insert allocInst MTStateOrd bs4 src
        let self4 := touch_back3 bs5
        let self5 ←
          automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self4 src
        let _ ←
          automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self5 src
        Result.ok (true, self5))
      else Result.ok (false, tb2 bs3)) = Result.ok (b, self') := h9
    split at h9'
    · next hb =>
      obtain ⟨v5, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9'
      obtain ⟨bs4, tb3⟩ := v5
      obtain ⟨v6, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨b2, bs5⟩ := v6
      obtain ⟨self5, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      obtain ⟨u, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
      simp only [Result.ok.injEq, Prod.mk.injEq] at h17
      obtain ⟨-, hself5⟩ := h17
      -- the insert of the target happened: the write-back of `bs3` comes first
      have w4 : Wf (tb2 bs3) := Wf_touchBackSet (tb1 bs1) src off bs2 tb2 h6 bs3 hy3 w2
      have hnd4 : bs4.elems.Nodup := SetNodup_read (tb2 bs3) tgt i bs4 tb3 h10 w4.1
      have hins2 := btreeSet_insert_eq (A := alloc.alloc.Global) allocInst MTStateOrd
        AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
        AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src
      rw [hins2, Result.ok.injEq, Prod.mk.injEq] at h12
      obtain ⟨-, hbs5⟩ := h12
      have hy5 : bs5.elems.Nodup := by
        rw [← hbs5]
        exact AutomataBuilder.EntryTermsValueSpecs.setInsertBy_nodup mtStateBEq mtStateBEq_iff src
          bs4.elems hnd4
      have w6 : Wf (tb3 bs5) := Wf_touchBackSet (tb2 bs3) tgt i bs4 tb3 h10 bs5 hy5 w4
      have w7 : Wf self5 := Wf_validateMutual (tb3 bs5) src self5 h14 w6
      rw [← hself5]
      exact w7
    · next hb =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h9'
      obtain ⟨-, hself'⟩ := h9'
      have hbf : b1 = false := by
        cases h' : b1 with
        | false => rfl
        | true => exact absurd h' hb
      have hflag : (setInsertBy mtStateBEq tgt bs2.elems).1 = false := by
        rw [hb1]; exact hbf
      have hy3' : bs3.elems.Nodup := by
        rw [← hbs3, setInsertBy_snd_of_fst_false mtStateBEq tgt bs2.elems hflag]
        exact hnd2
      have w4 : Wf (tb2 bs3) := Wf_touchBackSet (tb1 bs1) src off bs2 tb2 h6 bs3 hy3' w2
      rw [← hself']
      exact w4

/-! ## §7 The four sub-loops of `insert_overlaps_for`

`insert_overlaps_for_loop0_loop{0,1,2,3}` walk the states a target state already overlaps at one
offset; they differ only in their own name (Aeneas named the four copies of the Rust loop that
`insert_overlaps_for_loop0`'s offset window replicates).  Each step is one `touch` write-back, the
`if source_state_offset = 0` block (which writes the same set straight back), and — in the
non-mutex branch — `insert_direct_overlap`, a `touch` write-back, a second
`insert_direct_overlap`, and `validate_mutual_overlaps_for`; `Wf` goes through each by §§3–6. -/

abbrev IV := alloc.vec.into_iter.IntoIter MTState

theorem wf_loop0_loop0 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter self i scs off
          scs1 oi sso = Result.ok r →
      Wf self → Wf r.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hwf
  | cons x tl ih =>
    intro iter hiter oi self r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have w0 : Wf (tb bs) := Wf_touchBack self ⟨i, scs⟩ sso bs tb h1 hwf
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 w0
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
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
      have w1 : Wf self1 := by rw [hself1]; exact w0
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter2 self1 i scs
            off scs1 oi sso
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
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop0 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' w1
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
        have w2 : Wf self2 :=
          Wf_insertDirect self1 ⟨i, scs⟩ tgt1 sso b1 self2 h6 w1
        have w3 : Wf (tb1 bs1) := Wf_touchBack self2 ⟨i, scs⟩ sso bs1 tb1 h8 w2
        have w4 : Wf self4 :=
          Wf_insertDirect (tb1 bs1) tgt1 ⟨i, scs⟩ i1 b3 self4 h16 w3
        have w5 : Wf self5 := Wf_validateMutual self4 ⟨i, scs⟩ self5 h18 w4
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' w5


theorem wf_loop0_loop1 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter self i scs off
          scs1 oi sso = Result.ok r →
      Wf self → Wf r.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hwf
  | cons x tl ih =>
    intro iter hiter oi self r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have w0 : Wf (tb bs) := Wf_touchBack self ⟨i, scs⟩ sso bs tb h1 hwf
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 w0
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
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
      have w1 : Wf self1 := by rw [hself1]; exact w0
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter2 self1 i scs
            off scs1 oi sso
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
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop1 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' w1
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
        have w2 : Wf self2 :=
          Wf_insertDirect self1 ⟨i, scs⟩ tgt1 sso b1 self2 h6 w1
        have w3 : Wf (tb1 bs1) := Wf_touchBack self2 ⟨i, scs⟩ sso bs1 tb1 h8 w2
        have w4 : Wf self4 :=
          Wf_insertDirect (tb1 bs1) tgt1 ⟨i, scs⟩ i1 b3 self4 h16 w3
        have w5 : Wf self5 := Wf_validateMutual self4 ⟨i, scs⟩ self5 h18 w4
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' w5


theorem wf_loop0_loop2 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter self i scs off
          scs1 oi sso = Result.ok r →
      Wf self → Wf r.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hwf
  | cons x tl ih =>
    intro iter hiter oi self r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have w0 : Wf (tb bs) := Wf_touchBack self ⟨i, scs⟩ sso bs tb h1 hwf
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 w0
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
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
      have w1 : Wf self1 := by rw [hself1]; exact w0
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter2 self1 i scs
            off scs1 oi sso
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
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop2 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      split at h5'
      · exact ih iter2 hiter2 oi self1 r h5' w1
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
        have w2 : Wf self2 :=
          Wf_insertDirect self1 ⟨i, scs⟩ tgt1 sso b1 self2 h6 w1
        have w3 : Wf (tb1 bs1) := Wf_touchBack self2 ⟨i, scs⟩ sso bs1 tb1 h8 w2
        have w4 : Wf self4 :=
          Wf_insertDirect (tb1 bs1) tgt1 ⟨i, scs⟩ i1 b3 self4 h16 w3
        have w5 : Wf self5 := Wf_validateMutual self4 ⟨i, scs⟩ self5 h18 w4
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' w5


theorem wf_loop0_loop3 (i : Std.U16) (scs : Std.U32) (off : Std.I64) (scs1 : Std.U32)
    (sso : Std.I64) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
      automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
          scs1 oi sso = Result.ok r →
      Wf self → Wf r.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hwf
  | cons x tl ih =>
    intro iter hiter oi self r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have w0 : Wf (tb bs) := Wf_touchBack self ⟨i, scs⟩ sso bs tb h1 hwf
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval oi (tb bs) r h3 w0
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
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
      have w1 : Wf self1 := by rw [hself1]; exact w0
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs
            off scs1 oi sso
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
      · exact ih iter2 hiter2 oi self1 r h5' w1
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
        have w2 : Wf self2 :=
          Wf_insertDirect self1 ⟨i, scs⟩ tgt1 sso b1 self2 h6 w1
        have w3 : Wf (tb1 bs1) := Wf_touchBack self2 ⟨i, scs⟩ sso bs1 tb1 h8 w2
        have w4 : Wf self4 :=
          Wf_insertDirect (tb1 bs1) tgt1 ⟨i, scs⟩ i1 b3 self4 h16 w3
        have w5 : Wf self5 := Wf_validateMutual self4 ⟨i, scs⟩ self5 h18 w4
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        exact ih iter2 hiter2 ((oi || b1) || b3) self5 r h19' w5

/-! ## §8 The offset loop of `insert_overlaps_for`

`insert_overlaps_for_loop0` walks the offsets of the target state's own row, touches the two
states per offset and runs the matching sub-loop.  `insert_overlaps_for` always hands it
`some`/`some` (the `propagate_overlap` window), so only that shape of the four replicated bodies
is needed — and in that shape the code is `if source_state_offset < min then skip else if
source_state_offset > max then skip else <touch, touch, sub-loop>`. -/

theorem wf_loop0_some (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        Wf self → Wf r.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hwf
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hwf
  | cons x tl ih =>
    intro iter hiter oi self r h hwf
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt => exact ih it1 hval oi self r hr1 hwf
    · next hlt =>
      split at hr1
      · next hgt => exact ih it1 hval oi self r hr1 hwf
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
        have h2' : Wf (tb bs) := Wf_touchBack self ⟨i, scs⟩ sso bs tb h1 hwf
        have h3' : Wf (tb1 bs1) := Wf_touchBack (tb bs) tgt x bs1 tb1 h3 h2'
        have h4' : Wf self2 :=
          wf_loop0_loop3 i scs off scs1 sso iter2.val iter2 rfl oi (tb1 bs1) (self2, oi1)
            h13 h3'
        exact ih it1 hval oi1 self2 r h14 h4'

/-! ## §9 `insert_overlaps_for` -/

/-- **`insert_overlaps_for` keeps `Wf`**: two `touch_state` write-backs (rows it read), the offset
loop (§8), `insert_direct_overlap` in the non-mutex branch, and two `validate_*` calls. -/
theorem wf_insertOverlapsFor (self : TO) (src tgt : MTState) (off mn mx : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (hwf : Wf self) : Wf r.2 := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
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
  have w1 : Wf (tsb bm) :=
    Wf_touchStateBack self src bm tsb h1 bm
      (RowSetNodup_read self src bm tsb h1 hwf.1) hwf
  have w2 : Wf (tsb1 bm1) :=
    Wf_touchStateBack (tsb bm) tgt bm1 tsb1 h3 bm1
      (RowSetNodup_read (tsb bm) tgt bm1 tsb1 h3 w1.1) w1
  have w3 : Wf self2 :=
    wf_loop0_some src.tape_no src.tape_cell_state off tgt mn mx src.tape_cell_state itr.val itr
      rfl false (tsb1 bm1) (self2, oi) h13 w2
  have w4 : Wf self3 := by
    split at h17
    · obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact w3
    · obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      exact Wf_validateMutual self5 src self6 h25
        (Wf_insertDirect self2 src tgt off b1 self5 h23 w3)
  have w5 : Wf self4 := Wf_validateMutual self3 src self4 h19 w4
  exact w5

/-! ## §10 `propagate_overlap` -/

/-- **`propagate_overlap` keeps `Wf`**: two `insert_overlaps_for` calls (one in each direction)
with the validating no-ops in between. -/
theorem wf_propagateOverlap (self : TO) (src tgt : MTState) (off mn mx : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off mn mx
      = Result.ok r)
    (hwf : Wf self) : Wf r.2 := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨r1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := r1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨r2, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := r2
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  have w1 : Wf self1 := wf_insertOverlapsFor self src tgt off mn mx (su, self1) h1 hwf
  have w2 : Wf self2 := Wf_validateMutual self1 src self2 h3 w1
  have w3 : Wf self3 := wf_insertOverlapsFor self2 tgt src i mn mx (tu, self3) h9 w2
  have w4 : Wf self4 := Wf_validateMutual self3 src self4 h11 w3
  have hr2 : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14' <;> exact congrArg Prod.snd (Result.ok_injective h14').symm
  rw [hr2]
  exact w4

/-! ## §11 The analysis' insertion phase (`transition_overlaps_loop0`)

`transition_overlaps` walks `states_written` (state → the products that write it); per written
state it walks the products, and per product its terms, running `propagate_overlap` with the
term's input state and the written state.  `Wf` is threaded through the three loops: each step is
one `propagate_overlap` (§10). -/

abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTProduct := automata.terms_multitape.MultiTapeProduct

/-- **The per-product term loop keeps `Wf`.** -/
theorem wf_transitionLoop0Loop0Loop0 (self : MTB) (output_state : MTState) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        Wf overlaps → Wf r.2.1 := by
  intro l
  induction l with
  | nil =>
    intro iter hrem ou overlaps r h hwf
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact hwf
  | cons x rest ih =>
    intro iter hrem ou overlaps r h hwf
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter x rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok
      (x := automata.terms_multitape.MultiTapeState.new x.state.1 x.state.2) h
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hmono : Wf ov1 :=
      wf_propagateOverlap overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) h5 hwf
    exact ih it' hrem' (ou || b) ov1 r h6 hmono

abbrev BSSet := alloc.collections.btree.set.BTreeSet MTProduct alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTProduct) alloc.alloc.Global
abbrev BTSIterP := alloc.collections.btree.set.Iter MTProduct

/-- **The per-product loop keeps `Wf`** (the `affected_products` bookkeeping in the `ou` branch
only touches the *product* set, never the relation). -/
theorem wf_transitionLoop0Loop0 (ismap : ProdMap) (output_state : MTState) :
    ∀ (l : List MTProduct), ∀ (iter : BTSIterP), iter.elems = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        Wf overlaps → Wf r.2.2 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h hwf
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact hwf
  | cons x rest ih =>
    intro iter hiter self nr overlaps r h hwf
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x rest hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, ov1, ou⟩ := v4
    have hit2 : it2 = { slice := x._terms.deref, i := 0#usize } :=
      Result.ok_injective (by rw [← h2]; exact AutomataBuilder.CompileTapesCombos.slice_iter_eq _)
    have hstep : Wf ov1 :=
      wf_transitionLoop0Loop0Loop0 self output_state x._terms.val it2 (by
        rw [hit2]
        exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
          (AutomataBuilder.CompileTapesCombos.deref_val _))
        false overlaps (self1, ov1, ou) h4 hwf
    have h5' : (if ou = true then
        (do
          let o1 ← alloc.collections.btree.map.BTreeMap.get
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd ismap output_state
          let o2 ← core.option.OptionShared0T.cloned
            (core.clone.CloneallocvecVec
              automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone) o1
          let affected_products ← core.option.Option.unwrap_or_default
            (alloc.vec.Vec.Insts.CoreDefaultDefault automata.terms_multitape.MultiTapeProduct) o2
          let iter3 ← core.slice.Slice.iter affected_products.deref
          let new_relevant_input_products1 ←
            automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop1
              iter3 nr
          automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            it1 self1 ismap new_relevant_input_products1 ov1 output_state)
        else automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
          it1 self1 ismap nr ov1 output_state) = Result.ok r := h5
    split at h5'
    · obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      exact ih it1 helems self1 nr1 ov1 r h15 hstep
    · exact ih it1 helems self1 nr ov1 r h5' hstep

abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet

/-- **The round's insertion phase keeps `Wf`** — the statement `InsWf`
(`TapeOverlapsRoundOccSpecs`) is the hypothesis form of. -/
theorem wf_transitionLoop0 (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        Wf overlaps → Wf r.2 := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h hwf
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (MTState × BSSet)) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (nr, overlaps) := (Result.ok_injective h).symm
    exact hwf
  | cons kv rest ih =>
    intro iter hiter self nr overlaps r h hwf
    obtain ⟨st, ps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (some (st, ps), { entries := rest }) := by
      rw [show iter = ({ entries := ((st, ps) :: rest) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, nr1, ov1⟩ := v4
    have hit2 : it2 = ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTProduct) :=
      (Result.ok_injective (show Result.ok ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTProduct) = Result.ok it2 from h2)).symm
    have hstep : Wf ov1 :=
      wf_transitionLoop0Loop0 ismap st ps.elems it2 (by rw [hit2]) self nr overlaps
        (self1, nr1, ov1) h4 hwf
    exact ih { entries := rest } rfl self1 nr1 ov1 r h5 hstep

end AutomataBuilder.TapeOverlapsWfInsertSpecs
