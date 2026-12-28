/-
The round's **raw** reverse, part 1: the phases that only *remove* row members.

`OverlapCovFixpointSpecs.CovR` carries two halves: the relation's keys (`KeyMem`) and its *raw* row
members (`RawMember`, an element of an inner offset set).  The raw half cannot be reduced to the
triple form without a duplicate-freeness hypothesis on the rows' *offset* keys (`Wf` is
`SetNodup`/`KeyNodup` only — see `OverlapKeyReverseSpecs`'s finding and
`OverlapCovFixpointSpecs`'s header), so the fixpoint carries a residue for the member a round
*introduces*:

    RoundRaw pw self verbose

("a raw member of the round's output that is not one of its input is a write of `pw`").  Discharging
it needs the raw-level reverses of the round's four phases — `transition_overlaps_loop0` (insertion),
`transition_overlaps_loop1` (deletions), `apply_whitelist`, `TapeOverlapsFSMState::create`.  This
module starts with the phases that provably **only remove**:

| lemma | content |
|---|---|
| `removeEntries_mem_sub` (§1) | `BTreeMap::_removeEntries` drops one binding: its result's bindings are the input's |
| `btreeRemove_mem_sub` (§1) | hence so does `BTreeMap::remove` (no `Nodup` hypothesis — membership only) |
| **`rawMember_deleteState_rev`** (§1) | **`delete_state` only removes**: a raw row member of the output was one of the input's (`deleteState_rows` + `setRemoveBy_subset`) |
| **`rawMember_transitionLoop1_rev`** (§2) | **the deletions, backwards**: the disposal loop cannot introduce a raw member either (session 119, the raw twin of `OverlapRoundReverseSpecs.keyMem_transitionLoop1_rev_sharp`) |
| `RowMem` / `rowMem_append` / `rowMem_set` / `rawMember_of_row` (§3) | the list surgery the write-backs do (membership only, no `Nodup`) |
| **`rawMember_touchBack_rev`** (§3) | **`touch`'s write-back**: a raw member of the result is the input's, or a member of the set the *caller* handed back, or one of the set `touch` returned |
| **`rawMember_touch_returned`** (§3) | what `touch` hands out is already a raw member of the input |
| `rawMember_touchStateBack_rev` / `rawMember_touchState_row` (§3) | the same for `touch_state` (a row handed out and written back) |

§4 lists what is left for `RoundRaw` (s120) and the peeling pitfall that blocks it.
-/
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.TapeOverlapsTripleDeleteSpecs
import AutomataBuilder.TapeOverlapsTripleSpecs
import AutomataBuilder.TapeStateCombosSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem keysOf)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned RawMember mentioned_of_triple)
open AutomataBuilder.OverlapKeyReverseSpecs (AKeysT AKeysInst AClosure AClosure1 AClosureInst
  AMapT keys_collect)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_cons vecIter_next_nil)

namespace AutomataBuilder.OverlapRawDeleteReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global
abbrev IVState := alloc.vec.into_iter.IntoIter MTState

/-! ## §1 `delete_state` only removes -/

/-- **`_removeEntries` drops one binding**: every binding of its result is a binding of its input
(membership only, so no duplicate-freeness hypothesis is needed — unlike `lookupBy`-level
statements, which must pick the first match). -/
theorem removeEntries_mem_sub {K V : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (q : K) :
    ∀ (es : List (K × V)) (o : Option V) (es' : List (K × V)),
      alloc.collections.btree.map.BTreeMap._removeEntries
          (core.borrow.Borrow.Blanket K) ord q es = Result.ok (o, es') →
      ∀ p ∈ es', p ∈ es := by
  intro es
  induction es with
  | nil =>
    intro o es' h
    simp only [alloc.collections.btree.map.BTreeMap._removeEntries, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun p hp => absurd hp (by simp)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro o es' h
    obtain ⟨o1, ho1⟩ := hT k' q
    simp only [alloc.collections.btree.map.BTreeMap._removeEntries,
      core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok, ho1] at h
    by_cases hq : o1 = Ordering.eq
    · -- the removed binding is the head: `es' = rest`
      rw [if_pos hq, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact fun p hp => List.mem_cons_of_mem _ hp
    · -- the binding is kept, then the recursion runs on the tail
      rw [if_neg hq] at h
      obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨oo, es''⟩ := pr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, hes⟩ := h2
      intro p hp
      rw [← hes] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih oo es'' hpr p hp)

/-- **`BTreeMap::remove` only drops bindings.** -/
theorem btreeRemove_mem_sub (m : TOMap) (q : MTState) (o : Option OffMap) (m' : TOMap)
    (h : alloc.collections.btree.map.BTreeMap.remove
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket MTState) MTStateOrd MTStateOrd m q
        = Result.ok (o, m')) :
    ∀ p ∈ m'.entries, p ∈ m.entries := by
  simp only [alloc.collections.btree.map.BTreeMap.remove] at h
  obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨oo, es'⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  exact removeEntries_mem_sub MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    q m.entries oo es' hpr

/-- **`delete_state` only removes raw row members**: its write-back drops one row
(`deleteState_rows`) and removes `state` from every remaining row's sets
(`setRemoveBy_subset`), so a member of the output is a member of the input. -/
theorem rawMember_deleteState_rev (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    {s : MTState} (hm : RawMember self' s) : RawMember self s := by
  obtain ⟨o', bm, hrm, hrows⟩ :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.deleteState_rows self state self' h
  have hsub := btreeRemove_mem_sub self.overlaps state o' bm hrm
  obtain ⟨p, hp, q, hq, hs⟩ := hm
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [hrows] at hp
  -- the row is a row of `bm`, rewritten by `removeFromOffMap state`
  obtain ⟨p0, hp0, hpv⟩ := List.mem_map.mp hp
  injection hpv with hkey hval
  rw [← hval] at hq
  obtain ⟨q0, hq0, hqv⟩ := List.mem_map.mp hq
  injection hqv with hk0 hset
  rw [← hset] at hs
  refine ⟨p0, hsub p0 hp0, q0, hq0, ?_⟩
  exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq state
    q0.2.elems s hs

/-! ## §2 The disposal loop -/

/-- **`transition_overlaps_loop1`, backwards**: the deletions cannot introduce a raw row member. -/
theorem rawMember_transitionLoop1_rev :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      ∀ s : MTState, RawMember r s → RawMember overlaps s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : MTSetIter) = Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } : MTSetIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : overlaps = r := Result.ok_injective h
    rw [← hoi] at hm
    exact hm
  | cons x tl ih =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : MTSetIter) = Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } : MTSetIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact rawMember_deleteState_rev overlaps x ov1 h1
      (ih { elems := tl } rfl ov1 r h2 s hm)

/-! ## §3 `touch`'s write-back: the caller is the only source of new members

Every phase that adds a raw member does it by handing `touch` a set it has *inserted into* and
writing it back; `touch_state` (a row handed out and written back unchanged) and the two
`validate_*_overlaps_for` (a `touch` write-back of the set it was handed, plus a check) add nothing.
This section is the primitive, at the level of the binding list. -/

/-- A raw member of a row: an element of one of the row's offset sets. -/
def RowMem (bm : OffMap) (s : MTState) : Prop := ∃ q ∈ bm.entries, s ∈ q.2.elems

/-- The same for the row's own binding list. -/
theorem rowMem_append {es : List (Std.I64 × MTSSet)} {kv : Std.I64 × MTSSet} {s : MTState}
    (h : ∃ q ∈ es ++ [kv], s ∈ q.2.elems) :
    s ∈ kv.2.elems ∨ ∃ q ∈ es, s ∈ q.2.elems := by
  obtain ⟨q, hq, hs⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inr ⟨q, hq, hs⟩
  · rw [List.mem_singleton] at hq
    subst hq
    exact Or.inl hs

/-- The same for `List.set` at the row level. -/
theorem rowMem_set {es : List (Std.I64 × MTSSet)} {j : Nat} {kv : Std.I64 × MTSSet}
    {s : MTState} (h : ∃ q ∈ es.set j kv, s ∈ q.2.elems) :
    s ∈ kv.2.elems ∨ ∃ q ∈ es, s ∈ q.2.elems := by
  obtain ⟨q, hq, hs⟩ := h
  rcases AutomataBuilder.TapeStateCombosSpecs.mem_set_cases hq with hq | rfl
  · exact Or.inr ⟨q, hq, hs⟩
  · exact Or.inl hs

/-- A row member is a raw member, provided the row is the one the scan finds. -/
theorem rawMember_of_row {self : TO} {st : MTState} {bm : OffMap} {s : MTState}
    (hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm) (h : RowMem bm s) :
    RawMember self s := by
  obtain ⟨q, hq, hs⟩ := h
  obtain ⟨p, hp, hpv⟩ :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_exists_mem mtStateBEq st
      self.overlaps.entries bm hrow
  exact ⟨p, hp, q, by rw [hpv]; exact hq, hs⟩

/-- **`touch`'s write-back**: a raw member of the result was one of the input's, or a member of the
set the caller handed back (`y` — the only place the caller can have inserted), or a member of the
set `touch` itself returned (`bs`, which is the slot's stored set). -/
theorem rawMember_touchBack_rev (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) {s : MTState} (hm : RawMember (tb y) s) :
    RawMember self s ∨ s ∈ y.elems ∨ s ∈ bs.elems := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet :=
      (congrArg Prod.fst h).symm
    have htb : tb = (fun bs' => ({ overlaps := { entries := self.overlaps.entries ++
        [(st, ({ entries := [(off, bs')] } : OffMap))] } } : TO)) :=
      (congrArg Prod.snd h).symm
    rw [htb] at hm
    obtain ⟨p, hp, q, hq, hs⟩ := hm
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, q, hq, hs⟩
    · rw [List.mem_singleton] at hp
      rw [hp] at hq
      rw [List.mem_singleton] at hq
      rw [hq] at hs
      exact Or.inr (Or.inl hs)
  | some pr =>
    obtain ⟨bm, i⟩ := pr
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some mtStateBEq
        mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet :=
        (congrArg Prod.fst h).symm
      rw [hbs]
      have htb : tb = (fun bs' => (⟨(⟨self.overlaps.entries.set i
          (st, (⟨bm.entries ++ [(off, bs')]⟩ : OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      rw [htb] at hm
      obtain ⟨p, hp, q, hq, hs⟩ := hm
      rcases AutomataBuilder.TapeStateCombosSpecs.mem_set_cases hp with hp | rfl
      · exact Or.inl ⟨p, hp, q, hq, hs⟩
      · rcases rowMem_append (es := bm.entries) (kv := (off, y)) ⟨q, hq, hs⟩ with hq | hq
        · exact Or.inr (Or.inl hq)
        · exact Or.inl (rawMember_of_row hrow hq)
    | some pr2 =>
      obtain ⟨bs0, j⟩ := pr2
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = bs0 := (congrArg Prod.fst h).symm
      rw [hbs]
      have htb : tb = (fun bs' => (⟨(⟨self.overlaps.entries.set i
          (st, (⟨bm.entries.set j (off, bs')⟩ : OffMap))⟩ : TOMap)⟩ : TO)) :=
        (congrArg Prod.snd h).symm
      rw [htb] at hm
      obtain ⟨p, hp, q, hq, hs⟩ := hm
      rcases AutomataBuilder.TapeStateCombosSpecs.mem_set_cases hp with hp | rfl
      · exact Or.inl ⟨p, hp, q, hq, hs⟩
      · rcases rowMem_set (es := bm.entries) (j := j) (kv := (off, y)) ⟨q, hq, hs⟩
          with hq | hq
        · exact Or.inr (Or.inl hq)
        · exact Or.inl (rawMember_of_row hrow hq)

/-- **What `touch` itself hands out is already in the relation**: a member of the returned set is a
raw member of the input (the set is the slot's stored set). -/
theorem rawMember_touch_returned (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    {s : MTState} (hs : s ∈ bs.elems) : RawMember self s := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet :=
      (congrArg Prod.fst h).symm
    rw [hbs] at hs
    exact absurd hs (by simp [AutomataBuilder.TapeOverlapsSpecs.emptySet])
  | some pr =>
    obtain ⟨bm, i⟩ := pr
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some mtStateBEq
        mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = AutomataBuilder.TapeOverlapsSpecs.emptySet :=
        (congrArg Prod.fst h).symm
      rw [hbs] at hs
      exact absurd hs (by simp [AutomataBuilder.TapeOverlapsSpecs.emptySet])
    | some pr2 =>
      obtain ⟨bs0, j⟩ := pr2
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      have hbs : bs = bs0 := (congrArg Prod.fst h).symm
      obtain ⟨q0, hq0, hq0v⟩ :=
        AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_exists_mem eqI64 off bm.entries bs0
          (AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some eqI64 eqI64_iff
            off hk2)
      refine rawMember_of_row hrow ⟨q0, hq0, ?_⟩
      rw [hq0v]
      rw [hbs] at hs
      exact hs

/-- **`touch_state`'s write-back**: a raw member of the result is the input's, or a member of the
row the caller handed back (`bm'` — the caller fills the row it was given; the write-back of a
*new* row appends it, of a present one replaces it in place). -/
theorem rawMember_touchStateBack_rev (self : TO) (st : MTState) (bm : OffMap)
    (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (bm' : OffMap) {s : MTState} (hm : RawMember (back bm') s) :
    RawMember self s ∨ RowMem bm' s := by
  obtain ⟨p, hp, q, hq, hs⟩ := hm
  obtain ⟨p1, p2⟩ := p
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq] at h
    have hback : back = (fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries ++ [(st, bm')]⟩ : TOMap) } : TO)) :=
      (congrArg Prod.snd h).symm
    rw [hback] at hp
    simp only [] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl ⟨(p1, p2), hp, q, hq, hs⟩
    · rw [List.mem_singleton] at hp
      simp only [Prod.mk.injEq] at hp
      rw [hp.2] at hq
      exact Or.inr ⟨q, hq, hs⟩
  | some pr =>
    obtain ⟨bm0, i⟩ := pr
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk,
      Result.ok.injEq] at h
    have hback : back = (fun bm' =>
        ({ overlaps := (⟨self.overlaps.entries.set i (st, bm')⟩ : TOMap) } : TO)) :=
      (congrArg Prod.snd h).symm
    rw [hback] at hp
    simp only [] at hp
    rcases AutomataBuilder.TapeStateCombosSpecs.mem_set_cases hp with hp | hp
    · exact Or.inl ⟨(p1, p2), hp, q, hq, hs⟩
    · simp only [Prod.mk.injEq] at hp
      rw [hp.2] at hq
      exact Or.inr ⟨q, hq, hs⟩

/-- **The row `touch_state` hands out is a row of the input**: whatever the caller puts into it was
going into a row of `self` (a *new* row is handed out empty, so nothing can be put into one). -/
theorem rawMember_touchState_row {self : TO} {st : MTState} {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    {s : MTState} (hm : RowMem bm s) : RawMember self s := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq] at h
    have hbm : bm = AutomataBuilder.TapeOverlapsSpecs.emptyOffMap := (congrArg Prod.fst h).symm
    obtain ⟨q, hq, hs⟩ := hm
    rw [hbm] at hq
    exact absurd hq (by simp [AutomataBuilder.TapeOverlapsSpecs.emptyOffMap])
  | some pr =>
    obtain ⟨bm0, i⟩ := pr
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk,
      Result.ok.injEq] at h
    have hbm : bm = bm0 := (congrArg Prod.fst h).symm
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = some bm0 :=
      AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some mtStateBEq
        mtStateBEq_iff st hk
    rw [hbm] at hm
    exact rawMember_of_row hrow hm

/-- **What `touch_state` hands out is already in the relation**: the row is the one `self` stores
at `st`. -/
theorem rawMember_touchState_returned {self : TO} {st : MTState} {bm : OffMap}
    {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    {s : MTState} (hm : RowMem bm s) : RawMember self s :=
  rawMember_touchState_row h hm

/-- **`validate_mutual_overlaps_for` only removes raw members**: it touches a slot and writes the
very set it read straight back, so every raw member of the result was one of the input's.  (The
triple-level statement is `OverlapInsertGoodSpecs.validate_triple_iff`; the raw form has no
"added" direction to worry about because the write-back leaves the slot's set as it was.) -/
theorem rawMember_validateMutual_rev (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    {s : MTState} (hm : RawMember self' s) : RawMember self s := by
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bs, tb⟩ := v1
  obtain ⟨it, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨b, c⟩ := v2
  have h6' : (if b = true then Result.ok (tb bs) else _) = Result.ok self' := h6
  split at h6'
  · next hb =>
    rw [← Result.ok_injective h6'] at hm
    rcases rawMember_touchBack_rev self st 0#i64 bs tb h1 bs hm with h' | h' | h'
    · exact h'
    · exact rawMember_touch_returned self st 0#i64 bs tb h1 h'
    · exact rawMember_touch_returned self st 0#i64 bs tb h1 h'
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §4 `remove_overlaps_for` only removes

`remove_overlaps_for` hands a row out and takes it back (`touch_state`, twice), touches three slots
and writes each set back *as it read it* (`touch`), removes `tgt` resp. `src` from two of them
(`BTreeSet::remove`, monotone), and validates (`validate_mutual_overlaps_for` writes the set it read
straight back, `validate_symmetric_overlaps_for` is a pure check).  So — unlike the key set, which
gains its two endpoints — **the raw row members cannot grow at all**.  The peel is
`OverlapKeyReverseSpecs.keyMem_removeOverlapsFor_rev`'s, verbatim; only the leaf reasoning differs.
-/

/-- **`remove_overlaps_for` only removes raw members** (sharp, no endpoints). -/
theorem rawMember_removeOverlapsFor_rev (self : TO) (src tgt : MTState) (offset : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt offset
      = Result.ok r) :
    ∀ s : MTState, RawMember r.2 s → RawMember self s := by
  unfold automata.tape_overlaps.TapeOverlaps.remove_overlaps_for at h
  obtain ⟨bm, tsb, h1, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm : OffMap) (tsb : OffMap → TO) => (do
        let self1 := tsb bm
        let (bm1, touch_state_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch_state self1 tgt
        let self2 := touch_state_back1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src offset
        let self3 := touch_back bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h
  obtain ⟨bm1, tsb1, h3, h4⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bm1 : OffMap) (tsb1 : OffMap → TO) => (do
        let self2 := tsb1 bm1
        let (bs, touch_back) ←
          automata.tape_overlaps.TapeOverlaps.touch self2 src offset
        let self3 := touch_back bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h2
  -- the four `touch`es and the removal, peeled step by step
  obtain ⟨bs, tb, h5, h6⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs : MTSSet) (tb : MTSSet → TO) => (do
        let self3 := tb bs
        let i ← -.offset
        let (bs1, touch_back1) ←
          automata.tape_overlaps.TapeOverlaps.touch self3 tgt i
        let self4 := touch_back1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨bs1, tb1, h9, h10⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs1 : MTSSet) (tb1 : MTSSet → TO) => (do
        let self4 := tb1 bs1
        let (bs2, touch_back2) ←
          automata.tape_overlaps.TapeOverlaps.touch self4 src offset
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := touch_back2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := touch_back2 bs3
             Result.ok (false, self5))) h8
  obtain ⟨bs2, tb2, h11, h12⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (bs2 : MTSSet) (tb2 : MTSSet → TO) => (do
        let (b, bs3) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs2 tgt
        if b
        then
          let self5 := tb2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7)
        else let self5 := tb2 bs3
             Result.ok (false, self5))) h10
  obtain ⟨b, bs3, h13, h14⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (b : Bool) (bs3 : MTSSet) => (if b
        then (do
          let self5 := tb2 bs3
          let (bs4, touch_back3) ←
            automata.tape_overlaps.TapeOverlaps.touch self5 tgt i
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := touch_back3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))
        else (do
          let self5 := tb2 bs3
          Result.ok (false, self5)))) h12
  -- the two `BTreeSet::remove`s only shrink, so the `touch_state`/`touch` write-backs are the only
  -- places a member could appear — and each of them is handed back the very set it handed out
  have hbs3 : bs3 = (⟨(AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy mtStateBEq tgt bs2.elems).2⟩ : MTSSet) := by
    rw [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.btreeSet_remove_eq
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone MTStateOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
      AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs2 tgt] at h13
    exact (congrArg Prod.snd (Result.ok_injective h13)).symm
  have step1 : ∀ s : MTState, RawMember (tsb bm) s → RawMember self s := by
    intro s h'
    rcases rawMember_touchStateBack_rev self src bm tsb h1 bm h' with h'' | h''
    · exact h''
    · exact rawMember_touchState_row h1 h''
  have step2 : ∀ s : MTState, RawMember (tsb1 bm1) s → RawMember self s := by
    intro s h'
    rcases rawMember_touchStateBack_rev (tsb bm) tgt bm1 tsb1 h3 bm1 h' with h'' | h''
    · exact step1 s h''
    · exact step1 s (rawMember_touchState_row h3 h'')
  have step3 : ∀ s : MTState, RawMember (tb bs) s → RawMember self s := by
    intro s h'
    rcases rawMember_touchBack_rev (tsb1 bm1) src offset bs tb h5 bs h' with h'' | h'' | h''
    · exact step2 s h''
    · exact step2 s (rawMember_touch_returned (tsb1 bm1) src offset bs tb h5 h'')
    · exact step2 s (rawMember_touch_returned (tsb1 bm1) src offset bs tb h5 h'')
  have step4 : ∀ s : MTState, RawMember (tb1 bs1) s → RawMember self s := by
    intro s h'
    rcases rawMember_touchBack_rev (tb bs) tgt i bs1 tb1 h9 bs1 h' with h'' | h'' | h''
    · exact step3 s h''
    · exact step3 s (rawMember_touch_returned (tb bs) tgt i bs1 tb1 h9 h'')
    · exact step3 s (rawMember_touch_returned (tb bs) tgt i bs1 tb1 h9 h'')
  have step5 : ∀ s : MTState, RawMember (tb2 bs3) s → RawMember self s := by
    intro s h'
    rcases rawMember_touchBack_rev (tb1 bs1) src offset bs2 tb2 h11 bs3 h' with h'' | h'' | h''
    · exact step4 s h''
    · exact step4 s (rawMember_touch_returned (tb1 bs1) src offset bs2 tb2 h11 (by
        rw [hbs3] at h''
        exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq tgt
          bs2.elems s h''))
    · exact step4 s (rawMember_touch_returned (tb1 bs1) src offset bs2 tb2 h11 h'')
  intro s hs
  cases b with
  | false =>
    have hr : r.2 = tb2 bs3 := by
      rw [show r = (false, tb2 bs3) from (Result.ok_injective h14).symm]
    rw [hr] at hs
    exact step5 s hs
  | true =>
    -- the mutual-exclusion-free branch: one more `touch`, a removal, and a validation
    obtain ⟨bs4, tb3, h15, h16⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (bs4 : MTSSet) (tb3 : MTSSet → TO) => (do
          let (_, bs5) ←
            alloc.collections.btree.set.BTreeSet.remove
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs4 src
          let self6 := tb3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))) h14
    obtain ⟨_, bs5, h17, h18⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (_ : Bool) (bs5 : MTSSet) => (do
          let self6 := tb3 bs5
          let self7 ←
            automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self6 src
          let u ←
            automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self7 src
          Result.ok (true, self7))) h16
    obtain ⟨self6, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    have hr : r.2 = self6 := by
      rw [show r = (true, self6) from (Result.ok_injective h22).symm]
    rw [hr] at hs
    have hs' : RawMember (tb3 bs5) s := rawMember_validateMutual_rev (tb3 bs5) src self6 h19 hs
    have hbs5 : bs5 = (⟨(AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy mtStateBEq src bs4.elems).2⟩ : MTSSet) := by
      rw [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.btreeSet_remove_eq
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone MTStateOrd
        AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
        AutomataBuilder.VecOrdSpecs.mtState_cmpEq bs4 src] at h17
      exact (congrArg Prod.snd (Result.ok_injective h17)).symm
    rcases rawMember_touchBack_rev (tb2 bs3) tgt i bs4 tb3 h15 bs5 hs' with h' | h' | h'
    · exact step5 s h'
    · exact step5 s (rawMember_touch_returned (tb2 bs3) tgt i bs4 tb3 h15 (by
        rw [hbs5] at h'
        exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq src
          bs4.elems s h'))
    · exact step5 s (rawMember_touch_returned (tb2 bs3) tgt i bs4 tb3 h15 h')


/-! ## §5 `apply_whitelist` only removes

`apply_whitelist` walks the relation's own keys and, for each, its row's slots; the only
relation-changing call in the whole tower is `remove_overlaps_for` (§4), which is raw-monotone.  So
the raw rows of the whitelisted relation are the input's — **no** `∃ s ∈ keys` disjunct and no
endpoint disjunct (a `touch_state` of a fresh state hands out an *empty* row, so it adds no member).
-/

/-- **The innermost loop only removes raw members** (`remove_overlaps_for` plus the verbose
print). -/
theorem rawMember_applyWhitelistLoop0Loop0Loop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ s : MTState, RawMember r s → RawMember self s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : self = r := Result.ok_injective h
    rw [← hoi] at hs
    exact hs
  | cons x tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true =>
      exact ih it1 hval self verbose source_state wos offset wot r h2 s hs
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false =>
        exact ih it1 hval self verbose source_state wos offset wot r h3 s hs
      | true =>
        -- the verbose print, then the removal
        obtain ⟨it2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        have hiter2 : it2.val = tl := by
          by_cases hvb : verbose
          · rw [if_pos hvb] at h4
            obtain ⟨a, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
            obtain ⟨a1, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
            obtain ⟨a2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
            obtain ⟨a3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
            obtain ⟨u, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
            have : it1 = it2 := Result.ok_injective h15
            rw [← this]
            exact hval
          · rw [if_neg hvb] at h4
            have : it1 = it2 := Result.ok_injective h4
            rw [← this]
            exact hval
        obtain ⟨brm, self1, h5', h6⟩ :=
          AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
            (k := fun (_ : Bool) (self1 : TO) =>
              automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 it2 self1
                verbose source_state wos offset wot) h5
        exact rawMember_removeOverlapsFor_rev self source_state x offset (brm, self1) h5' s
          (ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s hs)

/-- **The innermost loop at the `Mentioned` level** (the key level plus the triple level: the only
relation-changing call in the body is the removal of the two endpoints). -/

theorem rawMember_applyWhitelistLoop0Loop0_rev :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ s : MTState, RawMember r s → RawMember self s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : OffIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hm
    exact hm
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : OffIter) = Result.ok (some (off, wos), { entries := rest }) := by
      rw [show iter = ({ entries := ((off, wos) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    -- the `touch` of the source state, then the two collected vectors
    obtain ⟨p, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨os_, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
    obtain ⟨i1, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
    obtain ⟨m1, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
    obtain ⟨wot, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
    obtain ⟨iter2, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
    obtain ⟨self1, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
    -- the states the innermost loop walks are the members of the set `touch` handed out
    have hi : i = ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective (h3 : alloc.collections.btree.set.BTreeSet.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs = Result.ok i)).symm
    have hmk : m = ({ iter := ({ elems := bs.elems } : alloc.collections.btree.set.Iter MTState), f := (() : AClosure1) } : core.iter.adapters.map.Map _ _) := by
      rw [← hi]
      exact (Result.ok_injective (h5 : core.iter.traits.iterator.Iterator.map.default
        (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
        (automata.tape_overlaps.TapeOverlaps.apply_whitelist.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState)
        i () = Result.ok m)).symm
    have hos : os_.val = bs.elems := by
      rw [hmk] at h7
      exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.snapshot_collect_wl bs () os_ h7
    have hiter2val : iter2.val = bs.elems := by
      rw [show iter2 = os_ from (Result.ok_injective (h15 :
        alloc.vec.IntoIteratorVec.into_iter os_ = Result.ok iter2)).symm]
      exact hos
    rcases rawMember_touchBack_rev self source_state off bs tb h1 bs
      (rawMember_applyWhitelistLoop0Loop0Loop0_rev bs.elems iter2 hiter2val (tb bs) verbose
        source_state wos off wot self1 h17 s
        (ih { entries := rest } rfl self1 verbose source_state r h18 s hm)) with h3' | h3' | h3'
    · exact h3'
    · exact rawMember_touch_returned self source_state off bs tb h1 h3'
    · exact rawMember_touch_returned self source_state off bs tb h1 h3'

/-- **`apply_whitelist`'s source-state loop, backwards**: it iterates the relation's own keys and
only *reads* the whitelist (`get`), so the only states it can add are those keys. -/
theorem rawMember_applyWhitelistLoop0_rev :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ s : MTState, RawMember r s → RawMember self s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self whitelist_overlaps verbose r h s hm
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h] at hm
    exact hm
  | cons x tl ih =>
    intro iter hiter self whitelist_overlaps verbose r h s hm
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨o1, -, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none =>
      exact ih it1 hval self whitelist_overlaps verbose r h2 s hm
    | some wsos =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      exact rawMember_applyWhitelistLoop0Loop0_rev iter2.entries iter2 rfl self verbose x self1
        h5 s (ih it1 hval self1 whitelist_overlaps verbose r h6 s hm)

theorem rawMember_apply_whitelist_rev (self : TO) (whitelist_overlaps : TO) (verbose : Bool)
    (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r) :
    ∀ s : MTState, RawMember r s → RawMember self s := by
  intro s hm
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨ss, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  -- the three steps are the key iterator, its identity map, and the collect
  have hk : k = ({ keys := keysOf self.overlaps.entries } : AKeysT) :=
    (Result.ok_injective (h1 : alloc.collections.btree.map.BTreeMap.keys
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.overlaps
      = Result.ok k)).symm
  have hmk : m = ({ iter := ({ keys := keysOf self.overlaps.entries } : AKeysT), f := (() : AClosure) } : AMapT) := by
    rw [← hk]
    exact (Result.ok_injective (h3 : core.iter.traits.iterator.Iterator.map.default
      AKeysInst AClosureInst k () = Result.ok m)).symm
  have hss : ss.val = keysOf self.overlaps.entries := by
    rw [hmk] at h5
    exact keys_collect (keysOf self.overlaps.entries) () ss h5
  have hval : iter.val = ss.val := by
    rw [show iter = ⟨ss.slice⟩ from (Result.ok_injective (h7 :
      alloc.vec.IntoIteratorVec.into_iter ss = Result.ok iter)).symm]
  exact rawMember_applyWhitelistLoop0_rev ss.val iter hval self whitelist_overlaps verbose r h8 s
    hm

/-! ## §4 What is left of `RoundRaw` (session 120)

The remaining phases, with the analysis done in s119 — **none of it proved yet**, and the peels are
where the work is:

* **`remove_overlaps_for` only removes** (`RawMember out s → RawMember in s`; sharp, no endpoints).
  Its two `touch_state`s hand a row out and write it back unchanged (the caller hands it back
  as-is), its three `touch`es write back the very set they returned (`touchBack_slot_self` /
  `rawMember_touch_returned`), the two `BTreeSet::remove`s only shrink, and the two validations add
  nothing: `validate_mutual_overlaps_for` writes back the set its `touch` returned
  (`OverlapInsertGoodSpecs.validate_triple_iff` is the pattern — it proves *both* directions of the
  triple relation survive it), and `validate_symmetric_overlaps_for` is a pure check returning
  `Unit` (no relation at all).
* **`apply_whitelist`'s three loops** are therefore raw-monotone too
  (`RawMember out s → RawMember in s`): the walked `source_state` is a key of the relation being
  peeled and the walked `target_state` is a member of its row.
* **`transition_overlaps_loop0`** (`…_loop0_loop0_loop0`, one step per product term) is the only
  phase that *adds* raw members: `propagate_overlap` inserts the pair (`input_state`,
  `output_state`) = (a product's term state, the `states_written` key it writes), i.e.
  `RoundState sw.entries`.  Composing with §1–§2 and `covR_round_map`'s `AllowedRound` analysis
  (`writtenKeyCovered` + `hmap`, `writtenMemberMentioned` + `hin`, `rawMember_of_triple` + `hin`)
  discharges `RoundRaw` with no new residue.

**Peeling pitfall (cost a session's debugging).**  Aeneas emits `let (a, b) ← …` as a *curried*
two-argument lambda, so `ResultLaws.bind_eq_ok` does **not** apply (and the bindings it does give are
misleading); use `AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok (k := fun a b => (do …))` with
the continuation restated verbatim, exactly as `OverlapKeyReverseSpecs.keyMem_removeOverlapsFor_rev`
does — its peel of `remove_overlaps_for` can be copied block by block.  For a single-step function
(`validate_mutual_overlaps_for`, `touch`) `bind_eq_ok` is fine, but the `if` needs
`have h6' : (if b = true then Result.ok … else _) = Result.ok … := h6; split at h6'` (that is
`OverlapInsertGoodSpecs.validate_triple_iff`'s shape).  `bind_eq_ok` on the *pair-valued* step
(`Iter.all`) then gives `⟨v, h1, h2⟩` with `v : Bool × Iter`.
-/

end AutomataBuilder.OverlapRawDeleteReverseSpecs
