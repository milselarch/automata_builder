/-
The relation's **representation invariants**, and what `delete_state` leaves behind.

`TapeOverlapsTripleDeleteSpecs.deleteState_triple` shows that a triple whose two endpoints are
*not* the deleted state survives the deletion.  The round's `XTotal` step needs the *converse*
(`OffZeroAccSpecs.xTotal_keep_old` takes the non-disappearance of the endpoints as a hypothesis,
and `StateMem tof p` — "`p` occurs in the round's output" — is the only thing a round can observe):

> after `delete_state self state`, the `state` occurs **nowhere**: neither as a row's key nor as a
> member of any slot.

That is *not* dedup-free, and the reason is the model, not the program:

* `BTreeMap` is modelled as an association list, so `_removeEntries` drops only the **first**
  binding whose key compares equal — a second binding with the same key survives;
* `BTreeSet::remove` is `setRemoveBy`, which drops only the **first** element the order compares
  equal to its argument — a duplicated set member survives.

Both are invisible in the real `BTreeMap`/`BTreeSet` (keys and elements are unique there), so this
module states the two invariants that make them true and carries them through `delete_state`:

| predicate | content |
|---|---|
| `RowSetNodup` | every offset slot of one row holds a duplicate-free set |
| `SetNodup` | the same for every row of the relation (`lookupBy`-addressed) |
| `KeyNodup` | the rows' state keys are duplicate-free |
| `Wf` | `SetNodup` and `KeyNodup` |

and the facts about them:

| lemma | content |
|---|---|
| `setRemoveBy_nodup` / `mem_setRemoveBy_nodup` | a duplicate-free list stays duplicate-free under the first-match removal, and the removed element is gone |
| `lookupBy_append_fresh` | appending a *fresh* binding is what the scan reports |
| `rowSetNodup_singleton` / `rowSetNodup_append_fresh` / `rowSetNodup_removeFromOffMap` | the row surgery of `touch`/`delete_state` keeps `RowSetNodup` |
| `SetNodup_touch` / `SetNodup_touchState` | a write-back keeps `SetNodup`, provided the set (resp. row) it is handed is duplicate-free |
| `KeyNodup_touchState` | a write-back keeps `KeyNodup` (`touch_state` appends only when the key is absent) |
| `removeEntries_keyFacts` / `btreeRemove_keyFacts` (§5) | `_removeEntries`/`BTreeMap::remove` keep the key list duplicate-free, *delete the key completely*, and only delete |
| `deleteState_rows` | **`delete_state`'s output rows, explicitly**: the removal's `bm`, each row rewritten by `removeFromOffMap` |
| `deleteState_wf` / `deleteState_no_occurrence` | `delete_state` keeps `Wf`, and after it the deleted state occurs nowhere |

The remaining work for the round (not in this module): the *insertion* phase's preservation of
`Wf` (`touch`/`insert_direct_overlap`/`insert_overlaps_for`'s three loops/`propagate_overlap`/
`transition_overlaps_loop0`) and `apply_whitelist`'s (a removal, so it needs a *sublist* form
rather than the `Triple`-level `_subset` lemmas of `TapeOverlapsTripleRemoveSpecs`).  With `Wf`
carried through the round, `RoundOcc` — `StateMem tof p → p ∉ disappeared_states` — is a fold of
`deleteState_no_occurrence` over `transition_overlaps_loop1`, mirroring `transitionLoop1_triple`.
-/
import AutomataBuilder.TapeOverlapsTripleDeleteSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.ContainersAeneas (TotalOrd)
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match lookupBy_set_other
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none)
open AutomataBuilder.TapeOverlapsTripleDeleteSpecs
  (setRemoveBy removeFromOffMap removeFromSet keepKey lookupBy_map_snd lookupBy_zipWith_snd
   zipWith_map_snd setRemoveBy_subset deleteStateLoop0_content)

namespace AutomataBuilder.TapeOverlapsSetNodupSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev VMOff := alloc.collections.btree.map.ValuesMut MTState OffMap

/-! ## §1 The set removal at the `Nodup` level -/

/-- A duplicate-free list stays duplicate-free under the first-match removal. -/
theorem setRemoveBy_nodup {T : Type _} (eq : T → T → Bool) (x : T) :
    ∀ l : List T, l.Nodup → (setRemoveBy eq x l).2.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons t' rest ih =>
    intro hnd
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    by_cases ht : eq t' x = true
    · simp only [setRemoveBy, ht, if_pos]
      exact hrest
    · simp only [setRemoveBy, ht, Bool.false_eq_true, if_neg, not_false_eq_true]
      exact List.nodup_cons.mpr
        ⟨fun hmem => hnot (setRemoveBy_subset eq x rest t' hmem), ih hrest⟩

/-- **The removed element is gone** (from a duplicate-free list): this is the half that
`mem_setRemoveBy_of_ne` cannot give, and the reason the round needs `Wf`. -/
theorem mem_setRemoveBy_nodup {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) (x : T) :
    ∀ l : List T, l.Nodup → ∀ y : T, y ∈ (setRemoveBy eq x l).2 → y ≠ x := by
  intro l
  induction l with
  | nil => intro _ y h; exact absurd h (by simp [setRemoveBy])
  | cons t' rest ih =>
    intro hnd y h
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    by_cases ht : eq t' x = true
    · have hx : t' = x := (heq t' x).mp ht
      simp only [setRemoveBy, ht, if_pos] at h
      intro hy
      exact hnot (by rw [hx, ← hy]; exact h)
    · have hne : t' ≠ x := fun he => ht ((heq t' x).mpr he)
      simp only [setRemoveBy, ht, Bool.false_eq_true, if_neg, not_false_eq_true] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact hne
      · exact ih hrest y h'

/-- **The scan of a freshly appended binding** (when the key is absent): this is what a `touch`
that creates a slot reads back. -/
theorem lookupBy_append_fresh {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) (v : V) :
    ∀ es : List (K × V), lookupBy eq k es = none → lookupBy eq k (es ++ [(k, v)]) = some v := by
  intro es
  induction es with
  | nil =>
    intro _
    simp only [List.nil_append, lookupBy, (heq k k).mpr rfl, if_pos]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    have hg : eq k' k = false := by
      cases h' : eq k' k with
      | false => rfl
      | true => rw [lookupBy, if_pos h'] at h; exact absurd h (by simp)
    have hrest : lookupBy eq k rest = none := by
      rw [lookupBy, if_neg (by rw [hg]; simp)] at h
      exact h
    show (if eq k' k = true then some v' else lookupBy eq k (rest ++ [(k, v)])) = some v
    rw [if_neg (by rw [hg]; simp), ih hrest]

/-- No entry of a list whose scan misses has the key. -/
theorem key_ne_of_lookupBy_none {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ (es : List (K × V)), lookupBy eq k es = none → ∀ p ∈ es, p.1 ≠ k := by
  intro es
  induction es with
  | nil => intro _ p hp; exact absurd hp List.not_mem_nil
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · intro hkk
      have h1 : eq k' k = true := (heq k' k).mpr hkk
      simp only [lookupBy, h1, if_pos] at h
      exact absurd h (by simp)
    · by_cases hg : eq k' k = true
      · rw [lookupBy, if_pos hg] at h
        exact absurd h (by simp)
      · exact ih (by rw [lookupBy, if_neg hg] at h; exact h) p hp'

/-! ## §2 The predicates -/

/-- Every offset slot of one row holds a duplicate-free set. -/
def RowSetNodup (om : OffMap) : Prop :=
  ∀ (o : Std.I64) (ts : MTSSet), lookupBy eqI64 o om.entries = some ts → ts.elems.Nodup

/-- The relation's slots are all duplicate-free. -/
def SetNodup (r : TO) : Prop :=
  ∀ (s : MTState) (om : OffMap), lookupBy mtStateBEq s r.overlaps.entries = some om →
    RowSetNodup om

/-- The rows' state keys are duplicate-free (the real `BTreeMap`'s key invariant). -/
def KeyNodup (r : TO) : Prop := (r.overlaps.entries.map (fun p => p.1)).Nodup

/-- **The relation's representation well-formedness.** -/
def Wf (r : TO) : Prop := SetNodup r ∧ KeyNodup r

theorem wf_set {r : TO} (h : Wf r) : SetNodup r := h.1

theorem wf_keys {r : TO} (h : Wf r) : KeyNodup r := h.2

/-- A fresh slot's row: the single slot the scan reports. -/
theorem rowSetNodup_singleton (o : Std.I64) (w : MTSSet) (hw : w.elems.Nodup) :
    RowSetNodup ({ entries := [(o, w)] } : OffMap) := by
  intro o' ts hlk
  simp only [lookupBy] at hlk
  by_cases hg : eqI64 o o' = true
  · rw [if_pos hg] at hlk
    exact (Option.some.inj hlk) ▸ hw
  · rw [if_neg hg] at hlk
    exact absurd hlk (by simp)

/-- Appending a **fresh** slot keeps the row duplicate-free. -/
theorem rowSetNodup_append_fresh {es : List (Std.I64 × MTSSet)} {o : Std.I64} {w : MTSSet}
    (h : RowSetNodup ({ entries := es } : OffMap)) (hoff : lookupBy eqI64 o es = none)
    (hw : w.elems.Nodup) : RowSetNodup ({ entries := es ++ [(o, w)] } : OffMap) := by
  intro o' ts hlk
  by_cases hg : eqI64 o o' = true
  · have ho'o : o' = o := ((eqI64_iff o o').mp hg).symm
    rw [ho'o, lookupBy_append_fresh eqI64 eqI64_iff o w es hoff] at hlk
    exact (Option.some.inj hlk) ▸ hw
  · have hf : eqI64 o o' = false := by
      cases h' : eqI64 o o' with
      | false => rfl
      | true => exact absurd h' hg
    rw [lookupBy_append_snoc eqI64 o' o w hf] at hlk
    exact h o' ts hlk

/-- **`delete_state`'s row surgery keeps `RowSetNodup`** (it only removes an element from each
slot). -/
theorem rowSetNodup_removeFromOffMap (state : MTState) {om : OffMap}
    (h : RowSetNodup om) : RowSetNodup (removeFromOffMap state om) := by
  intro o ts hlk
  simp only [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromOffMap,
    AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromSet] at hlk
  have hmap := lookupBy_map_snd eqI64 (removeFromSet state) o om.entries
  simp only [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromSet] at hmap
  cases h0 : lookupBy eqI64 o om.entries with
  | none =>
    rw [h0] at hmap
    simp only [Option.map_none] at hmap
    rw [hmap] at hlk
    exact absurd hlk (by simp)
  | some ts0 =>
    rw [h0] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    rw [hmap] at hlk
    rw [Option.some.injEq] at hlk
    exact hlk ▸ setRemoveBy_nodup mtStateBEq state ts0.elems (h o ts0 h0)

/-- The value a scan reports is the value of one of the list's bindings. -/
theorem lookupBy_exists_mem {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ (es : List (K × V)) (v : V), lookupBy eq k es = some v → ∃ p ∈ es, p.2 = v := by
  intro es
  induction es with
  | nil => intro v h; exact absurd h (by simp [lookupBy])
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h
    by_cases hg : eq k' k = true
    · rw [lookupBy, if_pos hg] at h
      exact ⟨(k', v'), List.mem_cons_self .., Option.some.inj h⟩
    · rw [lookupBy, if_neg hg] at h
      obtain ⟨p, hp, hpv⟩ := ih v h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩

/-- **A binding of a duplicate-free-keyed list is what its key's scan reports** (so a row can be
addressed by *membership* when the key list is good). -/
theorem lookupBy_of_mem_key_nodup {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) :
    ∀ (es : List (K × V)), (es.map (fun p => p.1)).Nodup →
      ∀ p ∈ es, lookupBy eq p.1 es = some p.2 := by
  intro es
  induction es with
  | nil => intro _ p hp; exact absurd hp List.not_mem_nil
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro hnd p hp
    obtain ⟨hk'not, hrest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · show (if eq k' k' = true then some v' else lookupBy eq k' rest) = some v'
      rw [if_pos ((heq k' k').mpr rfl)]
    · have hne : eq k' p.1 = false := by
        cases he : eq k' p.1 with
        | false => rfl
        | true =>
          exact absurd (List.mem_map.mpr ⟨p, hp', ((heq k' p.1).mp he).symm⟩) hk'not
      show (if eq k' p.1 = true then some v' else lookupBy eq p.1 rest) = some p.2
      rw [if_neg (by rw [hne]; simp)]
      exact ih hrest p hp'

/-! ## §3 `SetNodup` under the write-backs

`touch`/`touch_state` only ever rewrite *one* slot (resp. one row) with the value handed to the
write-back, so the invariant survives as soon as that value is duplicate-free.  The cases are
`TapeOverlapsSpecs.tapeOverlaps_touch_{absent,new_offset,present}` and
`OverlapKeyLoopSpecs.touchState_{absent,present}`. -/

/-- **A `touch` write-back keeps `SetNodup`**, provided the set it is handed is duplicate-free. -/
theorem SetNodup_touch (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (y : MTSSet) (hy : y.elems.Nodup) (hnd : SetNodup self) : SetNodup (tb y) := by
  intro s om hget
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    simp only [] at hget
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss, lookupBy_append_none mtStateBEq st hrow] at hget
      simp only [lookupBy, mtStateBEq_self, reduceIte] at hget
      have hom : om = ({ entries := [(off, y)] } : OffMap) := (Option.some.inj hget).symm
      rw [hom]
      exact rowSetNodup_singleton off y hy
    · have hne : mtStateBEq st s = false := by
        cases h' : mtStateBEq st s with
        | false => rfl
        | true => exact absurd ((mtStateBEq_comm st s) ▸ h') hs
      rw [lookupBy_append_snoc mtStateBEq s st ({ entries := [(off, y)] } : OffMap) hne] at hget
      exact hnd s om hget
  | some p =>
    obtain ⟨bm, i⟩ := p
    have hrow_bm : lookupBy mtStateBEq st self.overlaps.entries = some bm :=
      lookupBy_of_entryIndexBy_some mtStateBEq mtStateBEq_iff st hk
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hoff : lookupBy eqI64 off bm.entries = none :=
        lookupBy_none_of_entryIndexBy_none eqI64 eqI64_iff off hk2
      simp only [] at hget
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hget
        have hom : om = (⟨bm.entries ++ [(off, y)]⟩ : OffMap) := (Option.some.inj hget).symm
        rw [hom]
        exact rowSetNodup_append_fresh (hnd st bm hrow_bm) hoff hy
      · have hne : s ≠ st := fun he => hs ((mtStateBEq_iff s st).mpr he)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne] at hget
        exact hnd s om hget
    | some q =>
      obtain ⟨bs0, j⟩ := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk
        hk2, Result.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [] at hget
      by_cases hs : mtStateBEq s st = true
      · have hss : s = st := (mtStateBEq_iff s st).mp hs
        rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk _] at hget
        have hom : om = (⟨bm.entries.set j (off, y)⟩ : OffMap) := (Option.some.inj hget).symm
        rw [hom]
        intro o' ts hlk
        simp only [] at hlk
        by_cases hg : eqI64 off o' = true
        · have ho'o : o' = off := ((eqI64_iff off o').mp hg).symm
          rw [ho'o, lookupBy_set_first_match eqI64 eqI64_iff off hk2 y] at hlk
          exact (Option.some.inj hlk) ▸ hy
        · have hne' : o' ≠ off := fun he => hg ((eqI64_iff off o').mpr he.symm)
          rw [lookupBy_set_other eqI64 eqI64_iff off hk2 o' y hne'] at hlk
          exact hnd st bm hrow_bm o' ts hlk
      · have hne : s ≠ st := fun he => hs ((mtStateBEq_iff s st).mpr he)
        rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s _ hne] at hget
        exact hnd s om hget

/-- **A `touch_state` write-back keeps `SetNodup`**, provided the row it is handed is
duplicate-free. -/
theorem SetNodup_touchState (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (y : OffMap) (hy : RowSetNodup y) (hnd : SetNodup self) : SetNodup (back y) := by
  intro s om hget
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    simp only [] at hget
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss, lookupBy_append_none mtStateBEq st hrow] at hget
      simp only [lookupBy, mtStateBEq_self, reduceIte] at hget
      have hom : om = y := (Option.some.inj hget).symm
      rw [hom]
      exact hy
    · have hne : mtStateBEq st s = false := by
        cases h' : mtStateBEq st s with
        | false => rfl
        | true => exact absurd ((mtStateBEq_comm st s) ▸ h') hs
      rw [lookupBy_append_snoc mtStateBEq s st y hne] at hget
      exact hnd s om hget
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [] at hget
    by_cases hs : mtStateBEq s st = true
    · have hss : s = st := (mtStateBEq_iff s st).mp hs
      rw [hss, lookupBy_set_first_match mtStateBEq mtStateBEq_iff st hk y] at hget
      have hom : om = y := (Option.some.inj hget).symm
      rw [hom]
      exact hy
    · have hne : s ≠ st := fun he => hs ((mtStateBEq_iff s st).mpr he)
      rw [lookupBy_set_other mtStateBEq mtStateBEq_iff st hk s y hne] at hget
      exact hnd s om hget

/-- **A `touch_state` write-back keeps `KeyNodup`** (`touch_state` appends a row only when the key
is absent, and otherwise rewrites the row in place). -/
theorem KeyNodup_touchState (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (y : OffMap) (hnd : KeyNodup self) : KeyNodup (back y) := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      lookupBy_none_of_entryIndexBy_none mtStateBEq mtStateBEq_iff st hk
    show ((self.overlaps.entries ++ [(st, y)]).map (fun p => p.1)).Nodup
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton st, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    intro hab
    obtain ⟨p, hp, hpa⟩ := List.mem_map.mp ha
    exact key_ne_of_lookupBy_none mtStateBEq mtStateBEq_iff st self.overlaps.entries hrow p hp
      (by rw [hpa, hab, hb])
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hkey : (self.overlaps.entries.map (fun p => p.1))[i]? = some st :=
      AutomataBuilder.TransitionProductKeys.entryIndexBy_some_getElem? mtStateBEq mtStateBEq_iff
        st hk
    show ((self.overlaps.entries.set i (st, y)).map (fun p => p.1)).Nodup
    rw [List.map_set, AutomataBuilder.TransitionProductKeys.set_eq_self_of_getElem? hkey]
    exact hnd

/-! ## §4 `delete_state`'s rows, and what it leaves behind

`delete_state` = `BTreeMap::remove` of the state's row, then `removeFromOffMap` on every row (the
`delete_state_loop0` content lemma of `TapeOverlapsTripleDeleteSpecs`).  The key facts are the
`_removeEntries` ones: the remaining keys stay duplicate-free, the removed key is **gone** (which
is what the association-list model needs `KeyNodup` for), and nothing else is dropped. -/

/-- **`_removeEntries`' key facts**: the remaining keys are duplicate-free, the removed key is
gone, and no other binding is dropped. -/
theorem removeEntries_keyFacts {K V : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (eq : K → K → Bool) (heq : ∀ a b : K, eq a b = true ↔ a = b) (hc : CmpEq ord eq) (q : K) :
    ∀ (es : List (K × V)) (o : Option V) (es' : List (K × V)),
      (es.map (fun p => p.1)).Nodup →
      alloc.collections.btree.map.BTreeMap._removeEntries
          (core.borrow.Borrow.Blanket K) ord q es = Result.ok (o, es') →
      (es'.map (fun p => p.1)).Nodup ∧ (∀ p ∈ es', eq p.1 q = false) ∧
        (∀ p ∈ es', p ∈ es) := by
  intro es
  induction es with
  | nil =>
    intro o es' _ h
    simp only [alloc.collections.btree.map.BTreeMap._removeEntries, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.nodup_nil, fun p hp => absurd hp List.not_mem_nil,
      fun p hp => absurd hp List.not_mem_nil⟩
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro o es' hnd h
    obtain ⟨o1, ho1⟩ := hT k' q
    obtain ⟨hk'not, hrestnd⟩ := List.nodup_cons.mp hnd
    simp only [alloc.collections.btree.map.BTreeMap._removeEntries,
      core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok, ho1] at h
    by_cases hq : o1 = Ordering.eq
    · rw [if_pos hq, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hkq : k' = q := (heq k' q).mp ((hc k' q).mp (by rw [ho1, hq]))
      refine ⟨hrestnd, ?_, fun p hp => List.mem_cons_of_mem _ hp⟩
      intro p hp
      have hne : p.1 ≠ q := by
        intro he
        have hmem' : p.1 ∈ rest.map (fun p => p.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [he, ← hkq] at hmem'
        exact hk'not hmem'
      cases he : eq p.1 q with
      | false => rfl
      | true => exact absurd ((heq p.1 q).mp he) hne
    · rw [if_neg hq] at h
      obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨oo, es''⟩ := pr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hnd'', hkey, hmem⟩ := ih oo es'' hrestnd hpr
      have hk'q : eq k' q = false := by
        cases he : eq k' q with
        | false => rfl
        | true =>
          have h1 : ord.cmp k' q = Result.ok Ordering.eq := (hc k' q).mpr he
          rw [ho1] at h1
          exact absurd (Result.ok_injective h1) hq
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd''⟩, ?_, ?_⟩
      · intro hmemk
        obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hmemk
        exact hk'not (List.mem_map.mpr ⟨p, hmem p hp, hpv⟩)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hk'q
        · exact hkey p hp'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem p hp')

/-- **`BTreeMap::remove`'s key facts**, in the association-list form the relation uses. -/
theorem btreeRemove_keyFacts (m : TOMap) (q : MTState) (o : Option OffMap) (m' : TOMap)
    (hnd : (m.entries.map (fun p => p.1)).Nodup)
    (h : alloc.collections.btree.map.BTreeMap.remove
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket MTState)
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd m q = Result.ok (o, m')) :
    (m'.entries.map (fun p => p.1)).Nodup ∧ (∀ p ∈ m'.entries, mtStateBEq p.1 q = false) ∧
      (∀ p ∈ m'.entries, p ∈ m.entries) := by
  simp only [alloc.collections.btree.map.BTreeMap.remove] at h
  obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨oo, es'⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  exact removeEntries_keyFacts automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
    AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq mtStateBEq_iff
    AutomataBuilder.VecOrdSpecs.mtState_cmpEq q m.entries oo es' hnd hpr

/-- **`delete_state`'s rows**: the removal's `bm`, with every row rewritten by
`removeFromOffMap state` (and the state's own binding dropped by the removal). -/
theorem deleteState_rows (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self') :
    ∃ (o : Option OffMap) (bm : TOMap),
      alloc.collections.btree.map.BTreeMap.remove
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket MTState)
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd self.overlaps state
        = Result.ok (o, bm) ∧
      self'.overlaps.entries = bm.entries.map (fun p => (p.1, removeFromOffMap state p.2)) := by
  unfold automata.tape_overlaps.TapeOverlaps.delete_state at h
  obtain ⟨o', bm, hrm, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (_ : Option OffMap) (bm : TOMap) => (do
        let (iter, values_mut_back) ←
          alloc.collections.btree.map.BTreeMap.values_mut
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone bm
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := values_mut_back back
        Result.ok ({ overlaps := bm1 } : TO))) h
  obtain ⟨iter, vmb, hvm, h3⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (iter : VMOff) (vmb : VMOff → TOMap) => (do
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := vmb back
        Result.ok ({ overlaps := bm1 } : TO))) h2
  obtain ⟨back, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
  have hself' : self' = ({ overlaps := vmb back } : TO) := (Result.ok_injective h5).symm
  obtain ⟨hit, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective hvm).symm)
  have hvals : back.values = (bm.entries.map (fun p => p.2)).map (removeFromOffMap state) := by
    have hlen := deleteStateLoop0_content state (iter.values) iter (fun vm => vm) [] back
      (by intro w; simp) rfl h4
    rw [hlen, hit]
    simp
  have hentries : vmb back = { entries := List.zipWith keepKey bm.entries back.values } := by
    rw [hvmb]
    rfl
  refine ⟨o', bm, hrm, ?_⟩
  rw [hself']
  simp only []
  rw [hentries, hvals]
  simp only [List.map_map, Function.comp_def]
  rw [zipWith_map_snd keepKey (fun _ _ => rfl) (removeFromOffMap state)]
  rfl

/-- **`delete_state` keeps `KeyNodup`.** -/
theorem deleteState_keyNodup (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hnd : KeyNodup self) : KeyNodup self' := by
  obtain ⟨o, bm, hrm, hrows⟩ := deleteState_rows self state self' h
  obtain ⟨hbm, -, -⟩ := btreeRemove_keyFacts self.overlaps state o bm hnd hrm
  show (self'.overlaps.entries.map (fun p => p.1)).Nodup
  rw [hrows]
  simp only [List.map_map, Function.comp_def]
  exact hbm

/-- **`delete_state` keeps `SetNodup`** (it only removes one element from each slot; membership of
the surviving rows needs `KeyNodup`, `lookupBy_of_mem_key_nodup` supplies the scan). -/
theorem deleteState_setNodup (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hnd : SetNodup self) (hkeys : KeyNodup self) : SetNodup self' := by
  obtain ⟨o, bm, hrm, hrows⟩ := deleteState_rows self state self' h
  obtain ⟨-, -, hbmmem⟩ := btreeRemove_keyFacts self.overlaps state o bm hkeys hrm
  intro s om hlk
  rw [hrows, lookupBy_map_snd mtStateBEq (removeFromOffMap state) s bm.entries] at hlk
  cases h0 : lookupBy mtStateBEq s bm.entries with
  | none =>
    rw [h0] at hlk
    exact absurd hlk (by simp)
  | some om0 =>
    rw [h0] at hlk
    simp only [Option.map_some, Option.some.injEq] at hlk
    rw [← hlk]
    obtain ⟨p0, hp0, hpv⟩ := lookupBy_exists_mem mtStateBEq s bm.entries om0 h0
    rw [← hpv]
    exact rowSetNodup_removeFromOffMap state
      (hnd p0.1 p0.2 (lookupBy_of_mem_key_nodup mtStateBEq mtStateBEq_iff
        self.overlaps.entries hkeys p0 (hbmmem p0 hp0)))

/-- **`delete_state` keeps `Wf`.** -/
theorem deleteState_wf (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hwf : Wf self) : Wf self' :=
  ⟨deleteState_setNodup self state self' h hwf.1 hwf.2,
    deleteState_keyNodup self state self' h hwf.2⟩

/-- A list none of whose keys match scans to `none`. -/
theorem lookupBy_none_of_no_key {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ es : List (K × V), (∀ p ∈ es, eq p.1 k = false) → lookupBy eq k es = none := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    have hg : eq k' k = false := h (k', v') (List.mem_cons_self ..)
    rw [lookupBy, if_neg (by rw [hg]; simp)]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **After `delete_state`, the deleted state occurs nowhere**: no row of the result has its key,
so no triple of the result starts at it.  This is the converse of
`TapeOverlapsTripleDeleteSpecs.deleteState_triple`, and the reason the round needs `KeyNodup`. -/
theorem deleteState_no_occurrence (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hwf : Wf self) : ¬ ∃ (y : MTState) (o : Std.I64), Triple self' state y o := by
  obtain ⟨o, bm, hrm, hrows⟩ := deleteState_rows self state self' h
  obtain ⟨-, hbmneq, -⟩ := btreeRemove_keyFacts self.overlaps state o bm hwf.2 hrm
  have hnone : lookupBy mtStateBEq state bm.entries = none :=
    lookupBy_none_of_no_key mtStateBEq state bm.entries hbmneq
  rintro ⟨y, o', om, ts, hrow, -, -⟩
  rw [hrows, lookupBy_map_snd mtStateBEq (removeFromOffMap state) state bm.entries, hnone] at hrow
  exact absurd hrow (by simp)

end AutomataBuilder.TapeOverlapsSetNodupSpecs
