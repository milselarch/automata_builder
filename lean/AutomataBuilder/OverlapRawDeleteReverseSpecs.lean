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
open AutomataBuilder.WhitelistContentSpecs (KeyMem)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned RawMember mentioned_of_triple)

namespace AutomataBuilder.OverlapRawDeleteReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd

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
