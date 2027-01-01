/-
The overlap analysis' round, at the key level: **the steps that are not insertions**.

`OverlapKeyLoopSpecs` §6 shows that the round's *insertion* phase (`transition_overlaps_loop0`)
makes every written state a key.  The round then does three further things, and the residue for
`StatesClosed` is exactly that the keys inserted survive them:

1. `transition_overlaps_loop1` runs `delete_state` over `val.disappeared_states`;
2. `apply_whitelist` walks the keys of the relation and prunes their offset sets;
3. `build_overlaps_fsm_loop` (the fixpoint), `merge` and `create_whitelist_for_offset`.

This module does 1 and 2, composes them with §6 of `OverlapKeyLoopSpecs` into the round's key
statement (§5), and does the final projection (§6).  What is left is the fixpoint and `merge`.

| lemma | content |
|---|---|
| `removeEntries_lookup` | `BTreeMap::_removeEntries`: for a *different* key the scan is untouched; for any key it can only go from `some` to `none` |
| `btreeRemove_keyMem` (§1) | `BTreeMap::remove` drops exactly its argument from the key set |
| `lookupBy_zipWith` | `lookupBy` only reads the keys, so rebuilding the rows from a key-preserving list keeps the key set |
| `valuesMut_next_nil` / `valuesMut_next_cons` | the two `ValuesMut::next` steps (generic in `K`, `V`) |
| `deleteStateLoop0Loop0_len` / `deleteStateLoop0_len` (§2) | the two `ValuesMut` loops of `delete_state` only *remove from the inner sets*, so the outer key list keeps its length |
| `keyMem_deleteState_of_ne` (§3) | **`delete_state` keeps every key other than its argument** (the exact `↔` would need duplicate-free keys, which the model's association list does not guarantee) |
| `keyMem_removeOverlapsFor` / `keyMem_applyWhitelist` (§4) | `remove_overlaps_for` and `apply_whitelist` are key-monotone: they only ever *remove inner set elements*, and `touch` re-marks its states |
| `keyMem_transitionLoop1` (§5) | `transition_overlaps_loop1` (the deletions): every key that is not a disappeared state survives |
| `keyMem_transitionOverlaps` (§5) | **the round**: every written state with a writing product that has a term is a key of the round's result, and every key that is not a disappeared state survives the round |
| `keyMem_createWhitelistLoop0` / `keyMem_create_whitelist_for_offset` (§6) | the final projection into the whitelist's `MultiTapeStatesMap` re-`touch`es every key, so it keeps them all |

The finding of this round: `apply_whitelist` does **not** need the "closed under the writes"
content the previous session expected — it removes `(source, target)` pairs from the *offset
sets* only, and its per-state filter (`whitelisted_offset_states`/`whitelisted_offset_tapes`)
decides which `remove_overlaps_for` calls run, never whether a *state* stays a key.  So the whole
of `apply_whitelist` is key-monotone, and the residual content of `StatesClosed` is only
`delete_state`'s argument (`disappeared_states`), plus the fixpoint and the `merge` projection.
-/
import AutomataBuilder.OverlapKeyLoopSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf)

namespace AutomataBuilder.OverlapKeyRoundSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev VMOff := alloc.collections.btree.map.ValuesMut MTState OffMap
abbrev VMSet := alloc.collections.btree.map.ValuesMut Std.I64 MTSSet

/-! ## §1 `BTreeMap::remove`

`delete_state` starts with `BTreeMap::remove self.overlaps state`, whose value is the
association-list scan `_removeEntries`.  The two facts we need are about `lookupBy`:

* for a key that is *not* the removed one, the scan is unchanged (the removed binding's key
  never matches, so the scan walks past it in both lists);
* for any key, a hit after the removal was already a hit before it (`es'` is `es` with one
  binding deleted).

The statements are *dedup-free*: the model's association list may in principle repeat a key, so
`_removeEntries` only guarantees "the first match is gone", which is exactly the two facts
above. -/

/-- **`_removeEntries`: the removed key's occurrences are the only thing that changes.** -/
theorem removeEntries_lookup {K V : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (eq : K → K → Bool) (heq : ∀ a b : K, eq a b = true ↔ a = b)
    (hc : CmpEq ord eq) (q : K) :
    ∀ (es : List (K × V)) (o : Option V) (es' : List (K × V)),
      alloc.collections.btree.map.BTreeMap._removeEntries
          (core.borrow.Borrow.Blanket K) ord q es = Result.ok (o, es') →
      (∀ s : K, s ≠ q → lookupBy eq s es' = lookupBy eq s es) ∧
      (∀ (s : K) (v : V), lookupBy eq s es' = some v → ∃ v', lookupBy eq s es = some v') := by
  intro es
  induction es with
  | nil =>
    intro o es' h
    simp only [alloc.collections.btree.map.BTreeMap._removeEntries, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun s _ => rfl, fun s v hv => absurd hv (by simp [lookupBy])⟩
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
      have hkq : k' = q := (heq k' q).mp ((hc k' q).mp (by rw [ho1, hq]))
      have hks : ∀ s : K, s ≠ q → eq k' s = false := by
        intro s hs
        cases he : eq k' s with
        | false => rfl
        | true => exact absurd ((heq k' s).mp he ▸ hkq) hs
      constructor
      · intro s hs
        show lookupBy eq s rest = (if eq k' s = true then some v' else lookupBy eq s rest)
        rw [hks s hs]
        simp
      · intro s v hv
        by_cases hkss : eq k' s = true
        · exact ⟨v', by
            show (if eq k' s = true then some v' else lookupBy eq s rest) = some v'
            rw [if_pos hkss]⟩
        · exact ⟨v, by
            show (if eq k' s = true then some v' else lookupBy eq s rest) = some v
            rw [if_neg hkss]
            exact hv⟩
    · -- the binding is kept: `es' = (k', v') :: es''`
      rw [if_neg hq] at h
      obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨oo, es''⟩ := pr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hne, hmem⟩ := ih oo es'' hpr
      constructor
      · intro s hs
        show (if eq k' s = true then some v' else lookupBy eq s es'')
            = (if eq k' s = true then some v' else lookupBy eq s rest)
        rw [hne s hs]
      · intro s v hv
        by_cases hks : eq k' s = true
        · exact ⟨v', by
            show (if eq k' s = true then some v' else lookupBy eq s rest) = some v'
            rw [if_pos hks]⟩
        · have hv' : lookupBy eq s es'' = some v := by
            have h3 : (if eq k' s = true then some v' else lookupBy eq s es'') = some v := hv
            rw [if_neg hks] at h3
            exact h3
          obtain ⟨w, hw⟩ := hmem s v hv'
          exact ⟨w, by
            show (if eq k' s = true then some v' else lookupBy eq s rest) = some w
            rw [if_neg hks]
            exact hw⟩

/-- **`BTreeMap::remove` drops exactly its argument from the key set.** -/
theorem btreeRemove_lookup {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord K) (hT : TotalOrd K ord) (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (hc : CmpEq ord eq)
    (m m' : alloc.collections.btree.map.BTreeMap K V A) (q : K) (o : Option V)
    (h : alloc.collections.btree.map.BTreeMap.remove allocInst
      (core.borrow.Borrow.Blanket K) ord ord m q = Result.ok (o, m')) :
    (∀ s : K, s ≠ q → lookupBy eq s m'.entries = lookupBy eq s m.entries) := by
  simp only [alloc.collections.btree.map.BTreeMap.remove] at h
  obtain ⟨pr, hpr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨oo, es'⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  exact (removeEntries_lookup ord hT eq heq hc q m.entries oo es' hpr).1

/-! ## §2 The two `ValuesMut` loops of `delete_state`

After the removal, `delete_state` walks the *values* of the map (the per-offset sets) and
removes the state from each of them.  That surgery never touches the outer keys, but the write
back (`values_mut_back`) rebuilds the rows by zipping the original key list with the values the
iteration produced, so the *length* of the produced value list is what preserves the key list.

Both loops are accumulators of "processed values ++ the remaining iterator's values" (`ValuesMut`
rebuilds in order), so the length statement is the same shape at both levels:
`(back w).values.length = w.values.length + k` propagates. -/

/-- `lookupBy` only reads the keys: rebuilding the rows from a key-preserving value list keeps
the key set. -/
theorem lookupBy_zipWith {K V W : Type _} (eq : K → K → Bool)
    (f : K × V → W → K × V) (hf : ∀ (p : K × V) (w : W), (f p w).1 = p.1) (s : K) :
    ∀ (es : List (K × V)) (vs : List W), vs.length = es.length →
      ((∃ v, lookupBy eq s (List.zipWith f es vs) = some v) ↔
        ∃ v, lookupBy eq s es = some v) := by
  intro es
  induction es with
  | nil =>
    intro vs h
    cases vs with
    | nil => simp
    | cons y ys => simp at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro vs h
    cases vs with
    | nil => simp at h
    | cons w ws =>
      have h' : ws.length = rest.length := by
        simp only [List.length_cons] at h
        omega
      show ((∃ v, (if eq (f (k', v') w).1 s = true then some (f (k', v') w).2
          else lookupBy eq s (List.zipWith f rest ws)) = some v) ↔
        ∃ v, (if eq k' s = true then some v' else lookupBy eq s rest) = some v)
      rw [hf (k', v') w]
      by_cases hg : eq k' s = true
      · simp [hg]
      · simp only [if_neg hg]
        exact ih ws h'

/-- The `ValuesMut::next` step, on the empty iterator. -/
theorem valuesMut_next_nil {K V : Type _} (v : alloc.collections.btree.map.ValuesMut K V)
    (h : v.values = []) :
    ∃ (it1 : alloc.collections.btree.map.ValuesMut K V)
      (nb : alloc.collections.btree.map.ValuesMut K V → Option V →
        alloc.collections.btree.map.ValuesMut K V),
      alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next v =
        Result.ok (none, it1, nb) ∧
      it1.values = [] ∧ (∀ vm, nb vm none = vm) := by
  simp only [alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,
    h]
  exact ⟨_, (fun vm _ => vm), rfl, rfl, fun _ => rfl⟩

/-- The `ValuesMut::next` step, on a non-empty iterator. -/
theorem valuesMut_next_cons {K V : Type _} (v : alloc.collections.btree.map.ValuesMut K V)
    (x : V) (tl : List V) (h : v.values = x :: tl) :
    ∃ (it1 : alloc.collections.btree.map.ValuesMut K V)
      (nb : alloc.collections.btree.map.ValuesMut K V → Option V →
        alloc.collections.btree.map.ValuesMut K V),
      alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next v =
        Result.ok (some x, it1, nb) ∧
      it1.values = tl ∧
      (∀ vm, nb vm none = { values := x :: vm.values }) ∧
      (∀ (vm : alloc.collections.btree.map.ValuesMut K V) (y : V),
        nb vm (some y) = { values := y :: vm.values }) := by
  simp only [alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,
    h]
  exact ⟨_, (fun vm o => match o with
    | none => { values := x :: vm.values }
    | some y => { values := y :: vm.values }), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **The inner `ValuesMut` loop of `delete_state`** (over one state's offset map): it consumes
the iterator and returns a write-back continuation that prepends exactly the processed values. -/
theorem deleteStateLoop0Loop0_len (state : MTState) :
    ∀ (l : List MTSSet) (iter : VMSet) (back : VMSet → VMSet) (k : Nat) (it1 : VMSet)
      (nb : VMSet → VMSet),
      (∀ (vm : VMSet), (back vm).values.length = vm.values.length + k) →
      iter.values = l →
      automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 iter back state
        = Result.ok (it1, nb) →
      it1.values = [] ∧ ∀ w : VMSet, (nb w).values.length = w.values.length + k + l.length := by
  intro l
  induction l with
  | nil =>
    intro iter back k it1 nb hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb⟩ := valuesMut_next_nil iter hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [hit1] at h
    have h' : Result.ok (it1', fun vm => back (nb' vm none)) = Result.ok (it1, nb) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h')
    refine ⟨hit1, fun w => ?_⟩
    simp only []
    rw [hnb, hbk]
    simp
  | cons x rest ih =>
    intro iter back k it1 nb hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb_none, hnb_some⟩ := valuesMut_next_cons iter x rest hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    -- the `let` Aeneas leaves around `next`'s pair must be written out before peeling
    have h' : (do
        let (_, offset_overlaps1) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd x state
        automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 it1'
          (fun vm => back (nb' vm (some offset_overlaps1))) state) = Result.ok (it1, nb) := h
    obtain ⟨_, bs', hrm, hstep⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (_ : Bool) (offset_overlaps1 : MTSSet) =>
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 it1'
            (fun vm => back (nb' vm (some offset_overlaps1))) state) h'
    have hbk' : ∀ (vm : VMSet),
        (back (nb' vm (some bs'))).values.length = vm.values.length + (k + 1) := by
      intro vm
      rw [hbk, hnb_some]
      simp only [List.length_cons]
      omega
    obtain ⟨hit1', hlen⟩ := ih it1' (fun vm => back (nb' vm (some bs'))) (k + 1) it1 nb
      hbk' hit1 hstep
    refine ⟨hit1', fun w => ?_⟩
    have hlen' := hlen w
    simp only [List.length_cons] at hlen' ⊢
    omega


/-- **The outer `ValuesMut` loop of `delete_state`** (over the state map's rows): the result's value
list has the length of the input's, so the write-back's `zipWith` keeps every key. -/
theorem deleteStateLoop0_len (state : MTState) :
    ∀ (l : List OffMap) (iter : VMOff) (back : VMOff → VMOff) (k : Nat) (vm : VMOff),
      (∀ w : VMOff, (back w).values.length = w.values.length + k) →
      iter.values = l →
      automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter back state = Result.ok vm →
      vm.values.length = l.length + k := by
  intro l
  induction l with
  | nil =>
    intro iter back k vm hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb⟩ := valuesMut_next_nil iter hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [hit1] at h
    have h' : back (nb' it1' none) = vm := Result.ok_injective h
    rw [← h', hnb, hbk, hit1]
  | cons x rest ih =>
    intro iter back k vm hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb_none, hnb_some⟩ := valuesMut_next_cons iter x rest hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    -- the `ValuesMut` of the row, and then the inner loop over it
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨it2, vmb⟩ := v1
    obtain ⟨hit2, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective h1).symm)
    obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨vmi, back1⟩ := v2
    -- the inner loop's write-back has the length of the row
    have hit2' : it2.values = x.entries.map (fun p => p.2) := by
      rw [hit2]
    obtain ⟨-, hlen⟩ := deleteStateLoop0Loop0_len state (x.entries.map (fun p => p.2)) it2
      (fun vm1 => vm1) 0 vmi back1 (by intro w; simp) hit2' h3
    -- the composed write-back adds one value per row
    have hbk' : ∀ w : VMOff,
        (back (nb' w (some (vmb (back1 vmi))))).values.length = w.values.length + (k + 1) := by
      intro w
      rw [hbk, hnb_some]
      simp only [List.length_cons]
      omega
    have hfin := ih it1' (fun vm1 => back (nb' vm1 (some (vmb (back1 vmi))))) (k + 1) vm
      hbk' hit1 h4
    simp only [List.length_cons] at hfin ⊢
    omega


/-! ## §3 `delete_state`

`delete_state` is the round's only *removal*: `BTreeMap::remove` drops the state's own row, and
then the two `ValuesMut` loops strip the state out of every offset set.  The key set therefore
loses exactly the argument — and only for a *different* state do we need the survival direction,
which is what the round consumes (a written state that is not a disappeared state stays a key).

The exact `↔` would need the key list to be duplicate-free (the model's association list is not
constrained to be); the monotone statement below is dedup-free and is the one `StatesClosed`
uses. -/
theorem keyMem_deleteState_of_ne (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    {s : MTState} (hs : s ≠ state) (hm : KeyMem self s) : KeyMem self' s := by
  obtain ⟨m, hlk⟩ := hm
  unfold automata.tape_overlaps.TapeOverlaps.delete_state at h
  -- the removal
  obtain ⟨o, bm, hrm, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (_ : Option OffMap) (bm : TOMap) => (do
        let (iter, values_mut_back) ←
          alloc.collections.btree.map.BTreeMap.values_mut
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone bm
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := values_mut_back back
        Result.ok ({ overlaps := bm1 } : TO))) h
  -- the values iteration
  obtain ⟨iter, vmb, hvm, h3⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (iter : VMOff) (vmb : VMOff → TOMap) => (do
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := vmb back
        Result.ok ({ overlaps := bm1 } : TO))) h2
  -- the loop, and the write-back
  obtain ⟨back, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
  have hself' : self' = ({ overlaps := vmb back } : TO) := (Result.ok_injective h5).symm
  obtain ⟨hit, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective hvm).symm)
  -- the loop preserves the length, so the write-back preserves the key list
  have hlen : back.values.length = bm.entries.length := by
    have hlen' := deleteStateLoop0_len state (bm.entries.map (fun p => p.2)) iter
      (fun vm => vm) 0 back (by intro w; simp) (by rw [hit]) h4
    rw [hlen']
    simp
  -- the removal keeps the scans of every other key
  have hlookup : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s bm.entries
      = lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s self.overlaps.entries :=
    btreeRemove_lookup alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd AutomataBuilder.KeyEqSpecs.mtStateBEq
      AutomataBuilder.KeyEqSpecs.mtStateBEq_iff AutomataBuilder.VecOrdSpecs.mtState_cmpEq
      self.overlaps bm state o hrm s hs
  have hbm : ∃ m', lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s bm.entries = some m' :=
    ⟨m, by rw [hlookup]; exact hlk⟩
  rw [hself']
  have hentries : ({ overlaps := vmb back } : TO).overlaps.entries
      = List.zipWith (fun p (v : OffMap) => (p.1, v)) bm.entries back.values := by
    rw [hvmb]
  show ∃ m', lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s
    (({ overlaps := vmb back } : TO)).overlaps.entries = some m'
  rw [hentries]
  exact (lookupBy_zipWith AutomataBuilder.KeyEqSpecs.mtStateBEq
    (fun p (v : OffMap) => (p.1, v)) (fun _ _ => rfl) s bm.entries back.values hlen).mpr hbm


/-! ## §4 `remove_overlaps_for` and `apply_whitelist`

Neither of these can *drop* a key: `remove_overlaps_for` touches both states before removing the
pair from their offset sets, and `apply_whitelist` only reaches `remove_overlaps_for` (after a
`touch` of its own) for the states its whitelist rejects.  So both are key-monotone, which is all
`StatesClosed`'s `hkey` needs. -/

/-- **`remove_overlaps_for` is key-monotone.** -/
theorem keyMem_removeOverlapsFor (self : TO) (src tgt : MTState) (offset : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.remove_overlaps_for self src tgt offset
      = Result.ok r) :
    ∀ s : MTState, KeyMem self s → KeyMem r.2 s := by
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
  -- the two `touch_state`s and the first `touch` are monotone
  have hS1 : ∀ s, KeyMem self s → KeyMem (tsb bm) s := fun s hs =>
    AutomataBuilder.OverlapKeyLoopSpecs.keyMem_touchState_old h1 bm hs
  have hS2 : ∀ s, KeyMem (tsb bm) s → KeyMem (tsb1 bm1) s := fun s hs =>
    AutomataBuilder.OverlapKeyLoopSpecs.keyMem_touchState_old h3 bm1 hs
  have hS3 : ∀ s, KeyMem (tsb1 bm1) s → KeyMem (tb bs) s := fun s hs =>
    AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h5 bs hs
  have hS4 : ∀ s, KeyMem (tb bs) s → KeyMem (tb1 bs1) s := fun s hs =>
    AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h9 bs1 hs
  have hS5 : ∀ s, KeyMem (tb1 bs1) s → KeyMem (tb2 bs3) s := fun s hs =>
    AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h11 bs3 hs
  have hmono : ∀ s, KeyMem self s → KeyMem (tb2 bs3) s := fun s hs =>
    hS5 s (hS4 s (hS3 s (hS2 s (hS1 s hs))))
  intro s hs
  cases b with
  | false =>
    have hr : r = (false, tb2 bs3) := (Result.ok_injective h14).symm
    rw [hr]
    exact hmono s hs
  | true =>
    -- the mutual-exclusion-free branch: two more touches and a validation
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
    obtain ⟨self7, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
    obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
    have hr : r = (true, self7) := (Result.ok_injective h22).symm
    rw [hr]
    have h4' : KeyMem (tb3 bs5) s :=
      AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h15 bs5 (hmono s hs)
    exact AutomataBuilder.OverlapKeyLoopSpecs.keyMem_validate_old (tb3 bs5) src self7 h19 h4'


open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_nil vecIter_next_cons)

abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global

/-- **`apply_whitelist`'s innermost loop** (over one offset's set of states): the only thing it
does to the relation is `remove_overlaps_for`, which is key-monotone. -/
theorem keyMem_applyWhitelistLoop0Loop0Loop0 :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (wos : MTSSet)
        (offset : Std.I64) (wot : U16Set) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0 iter self verbose
          source_state wos offset wot = Result.ok r →
      ∀ s : MTState, KeyMem self s → KeyMem r s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hs
  | cons x tl ih =>
    intro iter hiter self verbose source_state wos offset wot r h s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true => exact ih it1 hval self verbose source_state wos offset wot r h2 s hs
    | false =>
      obtain ⟨b1, hb1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      cases b1 with
      | false => exact ih it1 hval self verbose source_state wos offset wot r h3 s hs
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
        exact ih it2 hiter2 self1 verbose source_state wos offset wot r h6 s
          (keyMem_removeOverlapsFor self source_state x offset (brm, self1) h5' s hs)


/-- **`apply_whitelist`'s offset loop**: it only calls the innermost loop (on the relation its own
`touch` produced) for every offset slot of the source state. -/
theorem keyMem_applyWhitelistLoop0Loop0 :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (self : TO) (verbose : Bool) (source_state : MTState) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0_loop0 iter self verbose
          source_state = Result.ok r →
      ∀ s : MTState, KeyMem self s → KeyMem r s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self verbose source_state r h s hs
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
    rw [← Result.ok_injective h]
    exact hs
  | cons kv rest ih =>
    obtain ⟨off, wos⟩ := kv
    intro iter hiter self verbose source_state r h s hs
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
    exact ih { entries := rest } rfl self1 verbose source_state r h18 s
      (keyMem_applyWhitelistLoop0Loop0Loop0 iter2.val iter2 rfl (tb bs) verbose source_state
        wos off wot self1 h17 s
        (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h1 bs hs))


/-- **`apply_whitelist`: key-monotone.** -/
theorem keyMem_applyWhitelist :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ s : MTState, KeyMem self s → KeyMem r s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self whitelist_overlaps verbose r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hs
  | cons x tl ih =>
    intro iter hiter self whitelist_overlaps verbose r h s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨o1, hget, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none => exact ih it1 hval self whitelist_overlaps verbose r h2 s hs
    | some wsos =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      exact ih it1 hval self1 whitelist_overlaps verbose r h6 s
        (keyMem_applyWhitelistLoop0Loop0 iter2.entries iter2 rfl self verbose x self1 h5 s hs)

/-- **`apply_whitelist` itself** (the `keys` → `map` → `collect` → `into_iter` prefix does not
touch the relation). -/
theorem keyMem_apply_whitelist (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r) :
    ∀ s : MTState, KeyMem self s → KeyMem r s := by
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨ss, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  exact keyMem_applyWhitelist iter.val iter rfl self whitelist_overlaps verbose r h8


/-! ## §5 The round `transition_overlaps`

The round is `determine_state_written` → `loop0` (the insertion phase, §6 of
`OverlapKeyLoopSpecs`) → `loop1` (the deletions) → `apply_whitelist`.  Composing §3, §4 and the
insertion phase gives the statement the fixpoint consumes: **every written state with a writing
product that has a term is a key of the round's result**, provided it is not a disappeared state,
and **every key that is not a disappeared state survives the round**. -/

/-- **`transition_overlaps_loop1`**: deleting the disappeared states keeps every other key. -/
theorem keyMem_transitionLoop1 :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      ∀ s : MTState, s ∉ l → KeyMem overlaps s → KeyMem r s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h s hs hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hm
  | cons x tl ih =>
    intro iter hiter overlaps r h s hs hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact ih { elems := tl } rfl ov1 r h2 s
      (fun htl => hs (List.mem_cons_of_mem _ htl))
      (keyMem_deleteState_of_ne overlaps x ov1 h1
        (fun heq => hs (heq ▸ List.mem_cons_self)) hm)


abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet
    automata.terms_multitape.MultiTapeProduct alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-- **The round**: `transition_overlaps`'s result keeps every key that is not a disappeared state,
and every written state that a product with a term writes is a key of it. -/
theorem keyMem_transitionOverlaps (self : AutomataBuilder.OverlapKeyLoopSpecs.MTB)
    (st : TOFSMState) (verbose : Bool) (sw : SWMap) (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    (∀ e ∈ sw.entries, ∀ p ∈ e.2.elems, p._terms.val ≠ [] →
        e.1 ∉ val.disappeared_states.elems → KeyMem tof.tape_overlaps e.1) ∧
    (∀ s : MTState, s ∉ val.disappeared_states.elems → KeyMem st.tape_overlaps s →
        KeyMem tof.tape_overlaps s) := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  -- `prev_overlaps` is the state's stored relation, the clone is the identity
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } :
      alloc.collections.btree.map.Iter MTState
        (alloc.collections.btree.set.BTreeSet
          automata.terms_multitape.MultiTapeProduct alloc.alloc.Global)) := by
    rw [hswv] at h20
    exact (Result.ok_injective h20).symm
  rw [hiter0] at h22
  obtain ⟨hmono1, hkey1⟩ :=
    AutomataBuilder.OverlapKeyLoopSpecs.keyMem_transitionLoop0 istm sw.entries
      ({ entries := sw.entries }) rfl self nrip0 _ (nrip1, ov1) h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have hov3 : ∀ s : MTState, s ∉ val.disappeared_states.elems → KeyMem ov1 s → KeyMem ov3 s := by
    intro s hs hm
    exact keyMem_apply_whitelist ov2 val.whitelist_overlaps verbose ov3 h30 s
      (keyMem_transitionLoop1 val.disappeared_states.elems
        ({ elems := val.disappeared_states.elems }) rfl ov1 ov2 h26 s hs hm)
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by
    simpa using (Result.ok_injective h33).symm
  rw [htof', htof]
  exact ⟨fun e he p hp hne hdis => hov3 e.1 hdis (hkey1 e he p hp hne),
    fun s hs hm => hov3 s hs (hmono1 s (by rw [hov]; exact hm))⟩


/-! ## §6 The final projection `create_whitelist_for_offset`

`compile_tapes` ends the overlap analysis with `TapeOverlapsFSM::merge` (the union of the rounds'
relations, `LoopSpecsMerge`) and then `create_whitelist_for_offset global_overlaps 0`, which
projects the offset-`0` slots into a `MultiTapeStatesMap` (that is the *whitelist* the combos use)
while `touch`-ing every key of the relation it walks.  The relation it returns is therefore again
key-monotone — the projection cannot lose a key. -/

abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap

/-- **`create_whitelist_for_offset_loop0`**: the per-key `touch` only re-marks the key, and the
slot projection (`loop0_loop0`) does not touch the relation at all. -/
theorem keyMem_createWhitelistLoop0 :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (offset : Std.I64) (whitelist : MTStatesMap) (r : MTStatesMap × TO),
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 iter self offset
          whitelist = Result.ok r →
      ∀ s : MTState, KeyMem self s → KeyMem r.2 s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self offset whitelist r h s hs
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hs
  | cons x tl ih =>
    intro iter hiter self offset whitelist r h s hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨p, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨it2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨wl1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    have h6' : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 it1
        (tb bs) offset wl1 = Result.ok r := h6
    exact ih it1 hval (tb bs) offset wl1 r h6' s
      (AutomataBuilder.OverlapKeySpecs.keyMem_touchBack_old h1 bs hs)

/-- **`create_whitelist_for_offset`: the whitelist projection keeps every key.** -/
theorem keyMem_create_whitelist_for_offset (self : TO) (offset : Std.I64)
    (r : MTStatesMap × TO)
    (h : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
      = Result.ok r) :
    ∀ s : MTState, KeyMem self s → KeyMem r.2 s := by
  unfold automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset at h
  obtain ⟨wl, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨k, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ss, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  exact keyMem_createWhitelistLoop0 iter.val iter rfl self offset wl r h10

end AutomataBuilder.OverlapKeyRoundSpecs
