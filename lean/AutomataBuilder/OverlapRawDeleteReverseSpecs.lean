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

What is left for `RoundRaw` (session 120's list, in the order they block):

1. **`apply_whitelist`** — `remove_overlaps_for` *does* add: its `validate_{mutual,symmetric}_overlaps_for`
   re-establish the symmetric pairs after a removal, i.e. it inserts `insert_direct_overlap` of the
   two endpoints it was handed (`source_state` and a member of its row's set, both of which the
   relation already mentions).  So the raw reverse is
   `RawMember out s → RawMember in s ∨ Mentioned in s`, and the three nested whitelist loops need the
   same shape (the walked `target_state` is a member of the source's row, hence mentioned).
2. **`transition_overlaps_loop0`** — the insertion phase's only set-writes are
   `insert_direct_overlap self input_state output_state off` for the products of `states_written`'s
   sets, i.e. its new raw members are `AllowedRound` states (`RoundState`'s term-state disjunct).
3. Composing 1–2 with §1–§2 and `covR_round_map`'s `AllowedRound` analysis (`writtenKeyCovered` /
   `writtenMemberMentioned` / `rawMember_of_triple`) discharges `RoundRaw` — no new residue.
-/
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.TapeOverlapsTripleDeleteSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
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

end AutomataBuilder.OverlapRawDeleteReverseSpecs
