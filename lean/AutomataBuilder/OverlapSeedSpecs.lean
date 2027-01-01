/-
The **seed's wiring**: `hcov0` and `hwf0` at the builder `compile_tapes` is handed.

`OverlapRawSourceSpecs.covR_of_declareInitial` and
`OverlapKeySourceSpecs.keysCovered_of_declareInitial` carry `CovR`/`KeysCovered` across
`declare_initial_group_overlaps`, given `CovR` of the relation it starts from and the premise
"`pw` covers every state of `overlap_states`".  This module supplies both of those premises for the
*actual* construction:

`MultiTapeBuilder::from_parts` (`multi_tape_builder.rs:547`) is

    initial_overlaps = TapeOverlaps::new()
    void_overlap_states = tape_nos.iter().map(|t| MultiTapeState::new(t, VOID_STATE))
                                       .collect::<BTreeSet<_>>()
    declare_initial_group_overlaps(&void_overlap_states)

so the missing pieces are

| § | lemma | content |
|---|---|---|
| 0 | `voidState` / `fpClosure_call_mut` | the closure of the map step is state-preserving and inserts `(t, VOID_STATE)` |
| 1 | `from_iter_aux_void` / `collect_void_spec` | the `map`+`collect` fold inserts *only* `(t, VOID_STATE)` for the `t` it has yet to walk — the `hos` premise, with `tns := tape_nos.val` |
| 2 | `wf_new` / `declareOverlapsLoop0_wf` … / `wf_of_declareInitial` | **`hwf0`**: `Wf` starts at the empty relation and every `insert_direct_overlap` the seed runs keeps it (`TapeOverlapsWfInsertSpecs.Wf_insertDirect`) — the `Wf` twin of `OverlapRawSourceSpecs` §1–§2 |
| 3 | **`covR_of_from_parts`** / **`wf_of_from_parts`** | **`hcov0` / `hwf0`**, peeled out of `from_parts` |
| 3 | `prod_to_state_map_of_from_parts` | `from_parts` keeps the product-writes map it was handed, so `hbc0` (`CoveredBindings` of that map) is `hbc0` of the builder |

`OverlapCovMapFixpointSpecs.keysCovered_of_from_parts`/`hkeys_of_from_parts` are the headlines with
`hcov0`, `hwf0` and `hbc0` replaced by §3 and a `CoveredBindings` of the argument map.

The `Wf` half is new work (the tree had no travel lemma for `Wf` at the seed): it is the raw half's
induction with `RawMember overlaps s → RawMember initial s ∨ VoidIn tns s` replaced by
`Wf initial → Wf overlaps`, which removes every side condition (no `VoidIn`, no `tns`), and
`rawMember_insertDirect_rev` replaced by `Wf_insertDirect`.
-/
import AutomataBuilder.OverlapRawSourceSpecs
import AutomataBuilder.TapeOverlapsWfInsertSpecs
import AutomataBuilder.TrieExternalsSpecs
import AutomataBuilder.IteratorCollectSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.RangeI64Specs (OffsetsLeft offsetsLeft_some offsetsLeft_last next_I64_none
  next_I64_some next_I64_last)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (RowSetNodup SetNodup KeyNodup Wf)
open AutomataBuilder.TapeOverlapsWfInsertSpecs (Wf_insertDirect)
open AutomataBuilder.OverlapKeySourceSpecs (VoidIn PWMap keysCovered_of_declareInitial)
open AutomataBuilder.OverlapRawSourceSpecs (covR_of_new covR_of_declareInitial)
open AutomataBuilder.OverlapCovFixpointSpecs (CovR keysCovered_of_covR)
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)

namespace AutomataBuilder.OverlapSeedSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev BTreeSetMT := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global

/-! ## §0 The `from_parts` map closure -/

/-- The closure of the `void_overlap_states` `map` step. -/
abbrev FPClosure := automata.multi_tape_builder.MultiTapeBuilder.from_parts.closure

abbrev FPClosureInst :=
  automata.multi_tape_builder.MultiTapeBuilder.from_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared0U16MultiTapeState

/-- The `Map` adapter instance `from_parts` collects over. -/
abbrev FPInst : core.iter.traits.iterator.Iterator
    (core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16) FPClosure) MTState :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Std.U16) FPClosureInst

/-- The state the seed's map closure builds from a tape number. -/
def voidState (t : Std.U16) : MTState := ⟨t, automata.rule_generator.VOID_STATE⟩

theorem fpClosure_call_mut (c : FPClosure) (x : Std.U16) :
    FPClosureInst.call_mut c x = Result.ok (voidState x, c) := by
  obtain ⟨⟩ := c
  simp only [FPClosureInst, voidState,
    automata.multi_tape_builder.MultiTapeBuilder.from_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared0U16MultiTapeState.call_mut,
    automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok]

/-! ## §1 The `map` + `collect` fold: only void states land in the set -/

/-- The fold stops at an exhausted iterator. -/
theorem from_iter_aux_void_exhausted (it : core.slice.iter.Iter Std.U16) (f : FPClosure)
    (v : BTreeSetMT) (h : ¬ it.i < it.slice.len) :
    alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd FPInst
      ({ iter := it, f := f } : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16)
        FPClosure) v = Result.ok v := by
  have hnext : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
    unfold core.slice.iter.IteratorSliceIter.next
    split
    · rename_i hlt
      exact absurd hlt h
    · rfl
  rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
  rw [show (TrieExternalsSpecs.MapInst MTState Std.U16 FPClosure FPClosureInst).next
      ({ iter := it, f := f } : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16)
        FPClosure) = Result.ok (none, { iter := it, f := f })
      from TrieExternalsSpecs.mapNext_nil FPClosureInst it it f hnext]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- **The `from_iter_aux` fold of the seed's `collect` inserts only void states**: every element of
the resulting set is one of the accumulator's, or `(t, VOID_STATE)` for a `t` the iterator has yet
to walk.  (Only the forward direction is needed: `hos` asks what the set *contains*.) -/
theorem from_iter_aux_void :
    ∀ (n : Nat) (l : List Std.U16) (it : core.slice.iter.Iter Std.U16) (f : FPClosure)
      (v : BTreeSetMT),
      remaining it = l → l.length ≤ n →
      ∃ v', alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd FPInst
          ({ iter := it, f := f } : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16)
            FPClosure) v = Result.ok v' ∧
        ∀ z, z ∈ v'.elems → z ∈ v.elems ∨ ∃ t ∈ l, z = voidState t := by
  intro n
  induction n with
  | zero =>
    intro l it f v hrem hlen
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hge : ¬ it.i < it.slice.len := by
      intro hc
      have := remaining_length_pos it hc
      rw [hrem] at this
      rw [hl] at this
      simp at this
    refine ⟨v, from_iter_aux_void_exhausted it f v hge, ?_⟩
    rw [hl]
    intro z hz
    exact Or.inl hz
  | succ n ih =>
    intro l it f v hrem hlen
    by_cases hlt : it.i < it.slice.len
    · have hl' : l = it.slice[it.i] :: remaining { slice := it.slice, i := it.i + 1 } := by
        rw [← hrem]
        exact remaining_cons it hlt
      have hlen' : (remaining { slice := it.slice, i := it.i + 1 }).length ≤ n := by
        rw [hl'] at hlen
        simp only [List.length_cons] at hlen
        omega
      have hnext : core.slice.iter.IteratorSliceIter.next it
          = Result.ok (some it.slice[it.i], { slice := it.slice, i := it.i + 1 }) := by
        unfold core.slice.iter.IteratorSliceIter.next
        rw [dif_pos hlt]
      obtain ⟨v', hv', hmem⟩ := ih (remaining { slice := it.slice, i := it.i + 1 })
        { slice := it.slice, i := it.i + 1 } f
        ({ elems := (setInsertBy mtStateBEq (voidState it.slice[it.i]) v.elems).2 } : BTreeSetMT)
        rfl hlen'
      refine ⟨v', ?_, ?_⟩
      · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
        rw [show (TrieExternalsSpecs.MapInst MTState Std.U16 FPClosure FPClosureInst).next
            ({ iter := it, f := f } : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16)
              FPClosure) = Result.ok (some (voidState it.slice[it.i]),
              { iter := { slice := it.slice, i := it.i + 1 }, f := f })
            from TrieExternalsSpecs.mapNext_cons FPClosureInst voidState f
              (fun x => fpClosure_call_mut f x) it { slice := it.slice, i := it.i + 1 } _
              hnext]
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [btreeSet_insertGo_eq MTStateOrd
          AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
          AutomataBuilder.VecOrdSpecs.mtState_cmpEq]
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        exact hv'
      · intro z hz
        rcases hmem z hz with h' | ⟨t, ht, heq⟩
        · rcases AutomataBuilder.OverlapProductsSpecs.mem_setInsertBy_cases mtStateBEq
            (voidState it.slice[it.i]) h' with h'' | h''
          · exact Or.inl h''
          · exact Or.inr ⟨it.slice[it.i], by rw [hl']; exact List.mem_cons_self, h''⟩
        · refine Or.inr ⟨t, ?_, heq⟩
          rw [hl']
          exact List.mem_cons_of_mem _ ht
    · have hl : l = [] := by
        rw [← hrem]
        exact remaining_eq_nil_of_ge (it := it) hlt
      refine ⟨v, from_iter_aux_void_exhausted it f v hlt, ?_⟩
      rw [hl]
      intro z hz
      exact Or.inl hz

/-- **`hos` for the seed**: the set `from_parts` collects has only void states of the tapes it has
yet to walk. -/
theorem collect_void_spec (it : core.slice.iter.Iter Std.U16) (f : FPClosure) (vos : BTreeSetMT)
    (h : core.iter.traits.iterator.Iterator.collect.default FPInst
        (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
          MTStateOrd)
        ({ iter := it, f := f } : core.iter.adapters.map.Map (core.slice.iter.Iter Std.U16)
          FPClosure) = Result.ok vos) :
    ∀ z ∈ vos.elems, ∃ t ∈ remaining it, z = voidState t := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok] at h
  obtain ⟨v', hv', hmem⟩ := from_iter_aux_void (remaining it).length (remaining it) it f
    { elems := [] } rfl (le_refl _)
  rw [hv'] at h
  have hveq : v' = vos := Result.ok_injective h
  subst hveq
  intro z hz
  rcases hmem z hz with h' | h'
  · exact absurd h' (List.not_mem_nil)
  · exact h'

/-! ## §2 `hwf0`: `Wf` at the seed

`Wf`'s twin of `OverlapRawSourceSpecs` §1–§2: the same inductions, with the conclusion weakened
from "new members are old members or void states" to "`Wf` travels", which needs no side
conditions at all. -/

/-- **A fresh relation is well-formed.** -/
theorem wf_new (r : TO) (h : automata.tape_overlaps.TapeOverlaps.new = Result.ok r) : Wf r := by
  unfold automata.tape_overlaps.TapeOverlaps.new at h
  obtain ⟨bm, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hbm : bm = ({ entries := [] } :
      alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global) := by
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, Result.ok.injEq] at h1
    exact h1.symm
  have hr : r = { overlaps := bm } := (Result.ok_injective h2).symm
  subst hr
  rw [hbm]
  refine ⟨?_, by simp [KeyNodup]⟩
  intro s om hlk
  exact absurd hlk (by simp [lookupBy])

/-- **`_declare_overlaps_for_state_loop0` keeps `Wf`.** -/
theorem declareOverlapsLoop0_wf :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        Wf initial →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0
            iter initial state offset = Result.ok overlaps →
        Wf overlaps := by
  intro l
  induction l with
  | nil =>
    intro iter hiter initial overlaps state offset hwf h
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hwf
  | cons y tl ih =>
    intro iter hiter initial overlaps state offset hwf h
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter y tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, ov1⟩ := v
    exact ih it1 helems ov1 overlaps state offset (Wf_insertDirect _ _ _ _ _ _ h1 hwf) h2

/-- **`_declare_overlaps_for_state_loop1` keeps `Wf`.** -/
theorem declareOverlapsLoop1_wf :
    ∀ (l : List Std.U16), ∀ (iter : core.slice.iter.Iter Std.U16),
      remaining iter = l →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        Wf initial →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1
            iter initial state offset = Result.ok overlaps →
        Wf overlaps := by
  intro l
  induction l with
  | nil =>
    intro iter hrem initial overlaps state offset hwf h
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hwf
  | cons x tl ih =>
    intro iter hrem initial overlaps state offset hwf h
    obtain ⟨it1, hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter x tl hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    by_cases hsame : x = state.tape_no
    · rw [if_pos hsame] at h
      by_cases hoff : offset = 0#i64
      · rw [if_pos hoff] at h
        exact ih it1 hrem' initial overlaps state offset hwf h
      · rw [if_neg hoff] at h
        obtain ⟨tv, h0, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨v, h1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨b1, ov1⟩ := v
        exact ih it1 hrem' ov1 overlaps state offset (Wf_insertDirect _ _ _ _ _ _ h1 hwf) h3
    · rw [if_neg hsame] at h
      obtain ⟨tv, h0, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨v, h1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨b1, ov1⟩ := v
      exact ih it1 hrem' ov1 overlaps state offset (Wf_insertDirect _ _ _ _ _ _ h1 hwf) h3

/-- **`_declare_overlaps_for_state` keeps `Wf`.** -/
theorem declareOverlapsForState_wf
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (tape_nos : Slice Std.U16) (initial overlaps : TO) (state : MTState) (offset : Std.I64)
    (h : automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state
        initial tape_nos state overlap_states offset = Result.ok overlaps)
    (hwf : Wf initial) : Wf overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state at h
  obtain ⟨iter, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ov1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨iter1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hiter : iter = ({ elems := overlap_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
  have hrem : remaining iter1 = tape_nos.val := by
    rw [show iter1 = ({ slice := tape_nos, i := 0#usize } :
      core.slice.iter.Iter Std.U16) from (Result.ok_injective h5).symm]
    exact AutomataBuilder.CompileTapesCombos.remaining_zero tape_nos
  have hloop0 : Wf ov1 := by
    rw [hiter] at h3
    exact declareOverlapsLoop0_wf overlap_states.elems _ rfl initial ov1 state offset hwf h3
  exact declareOverlapsLoop1_wf tape_nos.val iter1 hrem ov1 overlaps state offset hloop0 h6

/-- **`declare_initial_group_overlaps_loop0_loop0`** (one offset) keeps `Wf`. -/
theorem declareInitialLoop0Loop0_wf :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (seed overlaps : TO)
        (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
        (tape_nos : alloc.vec.Vec Std.U16) (offset : Std.I64),
        Wf seed →
        automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0
            iter seed overlap_states tape_nos offset = Result.ok overlaps →
        Wf overlaps := by
  intro l
  induction l with
  | nil =>
    intro iter hiter seed overlaps overlap_states tape_nos offset hwf h
    rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hwf
  | cons y tl ih =>
    intro iter hiter seed overlaps overlap_states tape_nos offset hwf h
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter y tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨seed1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact ih it1 helems seed1 overlaps overlap_states tape_nos offset
      (declareOverlapsForState_wf overlap_states (alloc.vec.Vec.deref tape_nos) seed seed1 y offset
        h1 hwf) h2

/-- **`declare_initial_group_overlaps_loop0`** (the offset loop) keeps `Wf`. -/
theorem declareInitialLoop0_wf :
    ∀ (n : Nat) (iter : core.ops.range.RangeInclusive Std.I64) (seed overlaps : TO)
      (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
      (tape_nos : alloc.vec.Vec Std.U16),
      OffsetsLeft iter = n →
      Wf seed →
      automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0
          iter seed overlap_states tape_nos = Result.ok overlaps →
      Wf overlaps := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro iter seed overlaps os tn hk hwf h
    by_cases hcond : iter.exhausted = true ∨ iter.«end».val < iter.start.val
    · rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
        next_I64_none iter hcond, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
      simp only [] at h
      rw [← Result.ok_injective h]
      exact hwf
    · by_cases hlt : iter.start.val < iter.«end».val
      · obtain ⟨z, hzval, hnext⟩ := next_I64_some iter hcond hlt
        rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        simp only [] at h
        obtain ⟨iter2, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨to1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        have hiter2 : iter2.elems = os.elems := by
          have h' : iter2 = ({ elems := os.elems } :
              alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
          rw [h']
        have hdec : OffsetsLeft ⟨z, iter.«end», false⟩ < n := by
          rw [← hk]
          exact offsetsLeft_some iter z hzval hcond hlt
        exact ih (OffsetsLeft ⟨z, iter.«end», false⟩) hdec ⟨z, iter.«end», false⟩ to1 overlaps
          os tn rfl (declareInitialLoop0Loop0_wf os.elems iter2 hiter2 seed to1 os tn iter.start hwf
            h3) h4
      · rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
          next_I64_last iter hcond hlt, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        simp only [] at h
        obtain ⟨iter2, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨to1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        have hiter2 : iter2.elems = os.elems := by
          have h' : iter2 = ({ elems := os.elems } :
              alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
          rw [h']
        have hdec : OffsetsLeft ⟨iter.start, iter.«end», true⟩ < n := by
          rw [← hk]
          exact offsetsLeft_last iter hcond hlt
        exact ih (OffsetsLeft ⟨iter.start, iter.«end», true⟩) hdec ⟨iter.start, iter.«end», true⟩
          to1 overlaps os tn rfl (declareInitialLoop0Loop0_wf os.elems iter2 hiter2 seed to1 os tn
            iter.start hwf h3) h4

/-- **`declare_initial_group_overlaps` keeps `Wf`.** -/
theorem declareInitial_wf
    (self self1 : automata.multi_tape_builder.MultiTapeBuilder)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1)
    (hwf : Wf self.initial_overlaps) : Wf self1.initial_overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps at h
  obtain ⟨tn', h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨to', h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have htn : tn' = self.tape_nos := by
    have hc : alloc.vec.CloneVec.clone core.clone.CloneU16 self.tape_nos
        = Result.ok self.tape_nos :=
      AutomataBuilder.CloneSpecs.vec_clone_id _ (fun x => by
        simp [core.clone.CloneU16, core.clone.impls.CloneU16.clone, liftFun1]) _
    rw [hc] at h1
    exact (Result.ok_injective h1).symm
  have hiter : iter = ⟨self.leftmost_extent, self.rightmost_extent, false⟩ := by
    have hn : core.ops.range.RangeInclusive.new self.leftmost_extent self.rightmost_extent
        = Result.ok ⟨self.leftmost_extent, self.rightmost_extent, false⟩ := rfl
    rw [hn] at h3
    exact (Result.ok_injective h3).symm
  have hself1 : self1 = { self with initial_overlaps := to' } := (Result.ok_injective h6).symm
  rw [hself1]
  exact declareInitialLoop0_wf (OffsetsLeft iter) iter self.initial_overlaps to'
    overlap_states tn' rfl hwf h5

/-! ## §3 The `from_parts` peel: `hcov0` and `hwf0` -/

/-- **The seed is covered** (`hcov0`): `CovR` travels across `from_parts`, from the empty relation
(`covR_of_new`) through the `declare_initial_group_overlaps` call whose states are the void states
of the builder's own tape numbers. -/
theorem covR_of_from_parts (pw : PWMap)
    (psm : automata.product_writes_map.ProductWritesMap)
    (ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState)
    (tg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (tape_nos : alloc.vec.Vec Std.U16) (lme rme : Std.I64) (self : MTB)
    (hv : ∀ t ∈ tape_nos.val, lookupBy eqU16 t pw.entries
      = some automata.rule_generator.VOID_STATE)
    (h : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self) :
    CovR pw self.initial_overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.from_parts at h
  obtain ⟨to0, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨vos, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  have hi : i = ({ slice := alloc.vec.Vec.deref tape_nos, i := 0#usize } :
      core.slice.iter.Iter Std.U16) := (Result.ok_injective h3).symm
  have hm : m = ({ iter := i, f := () } : core.iter.adapters.map.Map
      (core.slice.iter.Iter Std.U16) FPClosure) := (Result.ok_injective h5).symm
  have hrem : remaining ({ slice := alloc.vec.Vec.deref tape_nos, i := 0#usize } :
      core.slice.iter.Iter Std.U16) = tape_nos.val := by
    rw [AutomataBuilder.CompileTapesCombos.remaining_zero,
      AutomataBuilder.CompileTapesCombos.deref_val]
  have hos : ∀ z ∈ vos.elems, VoidIn tape_nos.val z := by
    intro z hz
    rw [hm] at h7
    obtain ⟨t, ht, heq⟩ := collect_void_spec i () vos h7 z hz
    rw [hi, hrem] at ht
    exact ⟨t, ht, heq⟩
  exact covR_of_declareInitial pw hv
    { prod_to_state_map := psm, prod_priority_map := ppm, transitions_group := tg,
      tape_nos := tape_nos, leftmost_extent := lme, rightmost_extent := rme,
      initial_overlaps := to0 } self vos (fun t ht => ht) hos h8 (covR_of_new pw to0 h1)

/-- **The seed is well-formed** (`hwf0`): the same peel, with §2 in place of the coverage. -/
theorem wf_of_from_parts
    (psm : automata.product_writes_map.ProductWritesMap)
    (ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState)
    (tg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (tape_nos : alloc.vec.Vec Std.U16) (lme rme : Std.I64) (self : MTB)
    (h : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self) :
    Wf self.initial_overlaps := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.from_parts at h
  obtain ⟨to0, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨vos, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  exact declareInitial_wf
    { prod_to_state_map := psm, prod_priority_map := ppm, transitions_group := tg,
      tape_nos := tape_nos, leftmost_extent := lme, rightmost_extent := rme,
      initial_overlaps := to0 } self vos h8 (wf_new to0 h1)


/-- `declare_initial_group_overlaps` only writes `initial_overlaps`. -/
theorem prod_to_state_map_of_declareInitial
    (self self1 : automata.multi_tape_builder.MultiTapeBuilder)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1) :
    self1.prod_to_state_map = self.prod_to_state_map := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps at h
  obtain ⟨tn', h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨to', h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  rw [(Result.ok_injective h6).symm]

/-- **`from_parts` keeps the product-writes map it was handed** — so a `CoveredBindings` of the
argument is one of the builder. -/
theorem prod_to_state_map_of_from_parts
    (psm : automata.product_writes_map.ProductWritesMap)
    (ppm : indexmap.map.IndexMap automata.terms_multitape.MultiTapeProduct Std.U32
      std.hash.random.RandomState)
    (tg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (tape_nos : alloc.vec.Vec Std.U16) (lme rme : Std.I64) (self : MTB)
    (h : automata.multi_tape_builder.MultiTapeBuilder.from_parts psm ppm tg tape_nos lme rme
      = Result.ok self) :
    self.prod_to_state_map = psm := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.from_parts at h
  obtain ⟨to0, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨i, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨vos, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  exact prod_to_state_map_of_declareInitial _ self vos h8

end AutomataBuilder.OverlapSeedSpecs
