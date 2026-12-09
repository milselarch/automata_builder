/-
`create_optimizations`': the disappeared states are never states the round wrote.

`determine_state_written` (`OverlapKeyWrittenSpecs`) says which states a round writes; the round
then *deletes* the states it thinks cease to exist, and `keyMem_transitionOverlaps`'s second
conjunct (old keys survive) is only usable for the states that are **not** deleted.  So the two
have to be tied together:

```
disappeared_states = { s | attrs(s).instant_delete ∧ ¬ states_written.contains_key s }
```

i.e. a state that the round wrote is *never* a disappeared state — regardless of what
`instant_delete` says about it.  That is the whole content of this module:

```
createOptimizationsLoop0_disappeared_not_written   -- the loop, over any starting set of
create_optimizations_disappeared_not_written       -- `create_optimizations`, i.e. any `s ∈ val.disappeared_states.elems`
                                                      has `lookupBy mtStateBEq s sw.entries = none`
```

so nothing about `get_state_attributes` (`instant_delete`, `writable`, `is_idempotent_transition`,
…) is needed: the guard is peeled as an opaque `Bool` and the `contains_key` half is what decides
the only interesting branch.
-/
import AutomataBuilder.OverlapKeyWrittenSpecs
import AutomataBuilder.OverlapKeySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_of_some lookupBy_none_of_absent lookupBy_append_none
   lookupBy_append_no_match mem_setInsertBy_of_mem lookupBy_none_of_entryIndexBy_none)

namespace AutomataBuilder.OverlapKeyOptimizationsSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState PSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev WriteIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev ProdIter := alloc.collections.btree.set.Iter MTP
abbrev MTSSIter := alloc.collections.btree.set.Iter MTState

abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone

/-- `(lookupBy …).isSome = false` means the scan found nothing. -/
theorem lookupBy_eq_none_of_isSome_false {K V : Type _} (eq : K → K → Bool) (k : K)
    (es : List (K × V)) (h : (lookupBy eq k es).isSome = false) : lookupBy eq k es = none := by
  cases hl : lookupBy eq k es with
  | none => rfl
  | some v => rw [hl] at h; simp at h

/-- The insert the loop performs keeps the invariant: it only adds `x`, which is not a key. -/
theorem insertSet (sw : SWMap) (ds : MTSSet) (x : MTState) (b : Bool) (ds2 : MTSSet)
    (hx : lookupBy mtStateBEq x sw.entries = none)
    (hinv : ∀ s ∈ ds.elems, lookupBy mtStateBEq s sw.entries = none)
    (h : alloc.collections.btree.set.BTreeSet.insert allocInst MTStateOrd ds x
      = Result.ok (b, ds2)) :
    ∀ s ∈ ds2.elems, lookupBy mtStateBEq s sw.entries = none := by
  rw [btreeSet_insert_eq allocInst MTStateOrd
    AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
    AutomataBuilder.VecOrdSpecs.mtState_cmpEq ds x] at h
  have hes : ds2.elems = (setInsertBy mtStateBEq x ds.elems).2 :=
    (congrArg (fun p : Bool × MTSSet => p.2.elems) (Result.ok_injective h)).symm
  intro s hs
  rw [hes, AutomataBuilder.WhitelistContentSpecs.mem_setInsertBy_iff mtStateBEq
    mtStateBEq_iff x s ds.elems] at hs
  rcases hs with hEq | hmem
  · rw [hEq]; exact hx
  · exact hinv s hmem

/-! ## §1 The loop -/

/-- **`create_optimizations_loop0`**: it only inserts states that are *not* keys of
`states_written`, so every state it reports has no `states_written` row. -/
theorem createOptimizationsLoop0_disappeared_not_written :
    ∀ (l : List MTState) (iter : MTSSIter), iter.elems = l →
      ∀ (sw : SWMap) (verbose : Bool) (po : TO) (ppm : PWM) (all ds r : MTSSet),
      automata.multi_tape_builder.MultiTapeBuilder.create_optimizations_loop0 iter sw verbose po ppm all ds = Result.ok r →
      (∀ s ∈ ds.elems, lookupBy mtStateBEq s sw.entries = none) →
      ∀ s ∈ r.elems, lookupBy mtStateBEq s sw.entries = none := by
  intro l
  induction l with
  | nil =>
    intro iter hiter sw verbose po ppm all ds r h hinv
    rw [automata.multi_tape_builder.MultiTapeBuilder.create_optimizations_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : MTSSIter) = Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } : MTSSIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = ds := (Result.ok_injective h).symm
    rw [hr]
    exact hinv
  | cons x tl ih =>
    intro iter hiter sw verbose po ppm all ds r h hinv
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.create_optimizations_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    -- the attributes
    obtain ⟨attrs, hattrs, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    -- the `instant_delete && !contains_key` guard
    split at h
    · -- `instant_delete`: the guard is `! contains_key`
      obtain ⟨g, hg, h1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨bk, hbk, hg2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hg
      have hck : alloc.collections.btree.map.BTreeMap.contains_key allocInst
          (core.borrow.Borrow.Blanket MTState) MTStateOrd MTStateOrd sw x
          = Result.ok (lookupBy mtStateBEq x sw.entries).isSome :=
        btree_containsKey_eq allocInst MTStateOrd
          AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
          AutomataBuilder.VecOrdSpecs.mtState_cmpEq sw x
      rw [hck] at hbk
      have hbkval : bk = (lookupBy mtStateBEq x sw.entries).isSome :=
        (Result.ok_injective hbk).symm
      have hgval : g = (! bk) := (Result.ok_injective hg2).symm
      cases hlk : lookupBy mtStateBEq x sw.entries with
      | some v =>
        -- the state *is* a key of `states_written`: nothing is inserted
        have hbt : bk = true := by rw [hbkval, hlk]; rfl
        have hgf : g = false := by rw [hgval, hbt]; rfl
        simp only [hgf, Bool.false_eq_true, if_false] at h1
        exact ih it1 helems sw verbose po ppm all ds r h1 hinv
      | none =>
        have hbf : bk = false := by rw [hbkval, hlk]; rfl
        have hgt : g = true := by rw [hgval, hbf]; rfl
        simp only [hgt, if_true] at h1
        -- the insert branch (the `verbose` print is in front of it and only hands back `()`)
        by_cases hvb : verbose
        · rw [if_pos hvb] at h1
          obtain ⟨u, _, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h1
          obtain ⟨bins, ds2, hins, h6⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h2
          exact ih it1 helems sw verbose po ppm all ds2 r h6
            (insertSet sw ds x bins ds2 hlk hinv hins)
        · rw [if_neg hvb] at h1
          simp only [Aeneas.Std.bind_ok] at h1
          obtain ⟨bins, ds2, hins, h6⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h1
          exact ih it1 helems sw verbose po ppm all ds2 r h6
            (insertSet sw ds x bins ds2 hlk hinv hins)
    · -- `¬ instant_delete`: nothing is inserted
      simp only [Aeneas.Std.bind_ok] at h
      simp only [Bool.false_eq_true, if_false] at h
      exact ih it1 helems sw verbose po ppm all ds r h hinv

/-! ## §2 `create_optimizations` -/

/-- `BTreeSet::new` is the empty set. -/
theorem btreeSet_new_eq (T : Type _) :
    alloc.collections.btree.set.BTreeSetTGlobal.new T = Result.ok { elems := [] } := rfl

/-- **`create_optimizations`**: a state that is a key of `states_written` is never reported as
disappeared.  The whole content is the loop's guard (`! states_written.contains_key`); the
`instant_delete` half is peeled as an opaque `Bool`. -/
theorem create_optimizations_disappeared_not_written (st : TOFSMState) (sw : SWMap)
    (verbose : Bool) (val : OptRes)
    (h : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val)) :
    ∀ s ∈ val.disappeared_states.elems, lookupBy mtStateBEq s sw.entries = none := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.create_optimizations at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨all, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ds, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨ds1, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  have hds : ds.elems = [] := by
    simp only [alloc.collections.btree.set.BTreeSetTGlobal.new, Result.ok.injEq] at h7
    rw [← h7]
  have hiter : iter = ({ elems := all.elems } : MTSSIter) := by
    unfold alloc.collections.btree.set.BTreeSet.iter at h9
    simp only [Result.ok.injEq] at h9
    exact h9.symm
  rw [hiter] at h11
  have hloop := createOptimizationsLoop0_disappeared_not_written all.elems
    { elems := all.elems } rfl sw verbose po ppm all ds ds1 h11
    (by rw [hds]; intro s hs; simp at hs)
  obtain ⟨r0, hr0, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  revert h13
  cases r0 with
  | Ok w =>
    intro h13
    -- `build_whitelist_overlaps` succeeded: the success path builds `val`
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
      exact hloop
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
    -- `build_whitelist_overlaps` failed: the function returns an error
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

end AutomataBuilder.OverlapKeyOptimizationsSpecs
