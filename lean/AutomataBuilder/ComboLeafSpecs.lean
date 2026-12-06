/-
Value specifications for the leaf operations of `_transition_for_combo`.

`ComboStepTotal`/`ComboStep` (`CompileTapesRefinement`) need each leaf of the generated
`_transition_for_combo` to produce a *value*, not merely a `dspec` (which permits divergence).
This module collects those value forms.  Each one is stated as an equation
`f args = Result.ok v` with `v` named through a pure list-level function, so the branch tree of
`_transition_for_combo` can be peeled with `ResultLaws.bind_eq_ok`.

First leaf: `MultiTapeBuilder::reassign_state_path`
(`iter().map(|s| map.get(s.tape_no) …).collect::<Vec<_>>()`).  The closure is state-preserving,
so `IteratorCollectSpecs.collect_map_slice` applies, and the map lookup is the value form of
`BTreeMap::get` from `MapSpecs`.
-/
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.MapSpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.KeyEqSpecs

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.IterCollectSpecs
open AutomataBuilder.MapSpecs
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.ComboLeafSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev ReassignClosure :=
  automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path.closure

/-! ## §1 `reassign_state_path` -/

/-- The state `reassign_state_path` produces from one state path element: the product's output
cell state when the tape is a key of the product's write map, the element itself otherwise. -/
def reassignState (pw : PWMap) (s : MTState) : MTState :=
  match lookupBy eqU16 s.tape_no pw.entries with
  | none => s
  | some v => { tape_no := s.tape_no, tape_cell_state := v }

/-- The closure is state-preserving and computes `reassignState`. -/
theorem reassign_closure_call_mut (pw : PWMap) (s : MTState) :
    core.ops.function.FnMut.call_mut
        (automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState)
        pw s
      = Result.ok (reassignState pw s, pw) := by
  rw [show
    core.ops.function.FnMut.call_mut
        (automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState)
        pw s
      = (do
        let o ← alloc.collections.btree.map.BTreeMap.get
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16 pw
          (automata.terms_multitape.MultiTapeState.tape_no s)
        match o with
        | none => Result.ok (s, pw)
        | some new_tape_cell_state => (do
            let mts ← automata.terms_multitape.MultiTapeState.new
              (automata.terms_multitape.MultiTapeState.tape_no s) new_tape_cell_state
            Result.ok (mts, pw))) from rfl]
  rw [btree_get_eq _ core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16 pw s.tape_no]
  cases h : lookupBy eqU16 s.tape_no pw.entries with
  | none => simp [reassignState, h]
  | some v => simp [reassignState, h, automata.terms_multitape.MultiTapeState.new]

/-- **`reassign_state_path`, value form.**  The result vector is the input path with every
element reassigned through the product's write map. -/
theorem reassign_state_path_eq (sp : Slice MTState) (pw : PWMap) :
    ∃ v : alloc.vec.Vec MTState,
      automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path sp pw = Result.ok v ∧
      v.val = sp.val.map (reassignState pw) := by
  rw [show
    automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path sp pw
      = core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorSliceIter MTState)
            (automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState))
          (core.iter.traits.collect.FromIteratorVec MTState)
          ({ iter := ⟨sp, 0⟩, f := pw } :
            core.iter.adapters.map.Map _ ReassignClosure)
    from by
      simp only [automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path,
        core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
        Aeneas.Std.bind_ok]]
  have hlen : (sp.val.map (reassignState pw)).length ≤ Std.Usize.max := by
    simp only [List.length_map]
    exact Slice.length_ineq sp
  rw [collect_map_slice
        (fnInst := automata.multi_tape_builder.MultiTapeBuilder.reassign_state_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState)
        (φ := reassignState pw) (f := pw) (hf := reassign_closure_call_mut pw) (s := sp) hlen]
  exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

abbrev Remap := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev CTError := automata.multi_tape_builder.CompileTapesError
abbrev MTStateVec := alloc.vec.Vec MTState

/-! ## §2 The `HashMap` lookup scan -/

/-- `u32`'s `Eq` instance computes `eqU32`. -/
theorem u32_eqInst_eqU32 (a b : Std.U32) :
    (core.cmp.EqU32).partialEqInst.eq a b = Result.ok (eqU32 a b) := by
  rw [AutomataBuilder.KeyEqSpecs.u32_eqInst]
  simp only [eqU32, UScalar.eq_equiv]

/-- **`HashMap::_getGo` computes `lookupBy`** for a key equality that agrees with the
`Eq` instance's `eq`. -/
theorem hashMap_getGo_eq {K V : Type _} (eqInst : core.cmp.Eq K) (eq : K → K → Bool)
    (he : ∀ a b, eqInst.partialEqInst.eq a b = Result.ok (eq a b)) (q : K) :
    ∀ es : List (K × V),
      std.collections.hash.map.HashMap._getGo (core.borrow.Borrow.Blanket K) eqInst q es
        = Result.ok (lookupBy eq q es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [std.collections.hash.map.HashMap._getGo, core.borrow.Borrow.Blanket,
      core.borrow.Borrow.Blanket.borrow, he, Aeneas.Std.bind_ok, lookupBy]
    cases h : eq k' q with
    | true => simp only [h, if_pos]
    | false => simp only [h, Bool.false_eq_true, if_false]; exact ih

/-! ## §3 `rev_lookup` -/

/-- The value of `BTreeSet::len` on the void state paths. -/
def voidLen (self : Remap) : Std.Usize :=
  UScalar.ofNatCore (self.void_state_paths.elems.length % 2 ^ UScalarTy.Usize.numBits)
    (Nat.mod_lt _ (pow_pos (by decide) _))

/-- The pure value of `rev_lookup`: the remapped state path of a tape cell state, or the
`MissingRemap` error the generated code reports when the state is unknown. -/
def revLookupRes (self : Remap) (tcs : Std.U32) :
    core.result.Result (Option MTStateVec) CTError :=
  if tcs = automata.rule_generator.HALT_STATE then .Ok none
  else if tcs = automata.rule_generator.VOID_STATE then
    (if voidLen self != 1#usize then .Err (.MissingRemap "")
     else .Ok (match self.void_state_paths.elems with
                | [] => none
                | sp :: _ => some sp))
  else
    match lookupBy eqU32 tcs self.rev_state_path_remap.entries with
    | none => .Err (.MissingRemap "")
    | some sp => .Ok (some sp)

/-- **`rev_lookup`, value form.** -/
theorem rev_lookup_eq (self : Remap) (tcs : Std.U32) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.rev_lookup self tcs
      = Result.ok (revLookupRes self tcs) := by
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.rev_lookup revLookupRes
  by_cases hH : tcs = automata.rule_generator.HALT_STATE
  · rw [if_pos hH, if_pos hH]
  · rw [if_neg hH, if_neg hH]
    by_cases hV : tcs = automata.rule_generator.VOID_STATE
    · rw [if_pos hV, if_pos hV]
      have hlen : alloc.collections.btree.set.BTreeSet.len
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.void_state_paths
          = Result.ok (voidLen self) := rfl
      rw [hlen]
      rw [Aeneas.Std.bind_ok]
      by_cases hl : voidLen self != 1#usize
      · rw [if_pos hl, if_pos hl]
        simp only [alloc.fmt.format, core.hint.must_use,
          core.fmt.rt.Argument.new_display, core.fmt.Arguments.new]
        refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
        refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
        refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
        exact Aeneas.Std.bind_ok _ _
      · rw [if_neg hl, if_neg hl]
        rw [show alloc.collections.btree.set.BTreeSet.iter
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.void_state_paths
            = Result.ok { elems := self.void_state_paths.elems } from rfl]
        rw [Aeneas.Std.bind_ok]
        cases he : self.void_state_paths.elems with
        | nil =>
          simp [he, alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
            core.option.Option.map, Aeneas.Std.bind_ok]
        | cons sp rest =>
          simp [he,
            alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
            core.option.Option.map, core.option.Option.map_some,
            automata.multi_tape_builder.MultiTapeStatePathRemap.rev_lookup.closure.Insts.CoreOpsFunctionFnOnceTupleShared0VecMultiTapeStateVecMultiTapeState.call_once,
            AutomataBuilder.CloneSpecs.cloneVec_mtState_id, Aeneas.Std.bind_ok]
    · rw [if_neg hV, if_neg hV]
      have hget : std.collections.hash.map.HashMap.get core.cmp.EqU32
            U32.Insts.CoreHashHash
            std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
            (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash
            core.cmp.EqU32 self.rev_state_path_remap tcs
          = Result.ok (lookupBy eqU32 tcs self.rev_state_path_remap.entries) :=
        hashMap_getGo_eq core.cmp.EqU32 eqU32 u32_eqInst_eqU32 tcs
          self.rev_state_path_remap.entries
      rw [hget]
      cases hl : lookupBy eqU32 tcs self.rev_state_path_remap.entries with
      | none =>
        refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
        split
        · simp only [alloc.fmt.format, core.hint.must_use,
            core.fmt.rt.Argument.new_display, core.fmt.Arguments.new]
          refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
          refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
          refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
          exact Aeneas.Std.bind_ok _ _
        · rename_i h; cases h
      | some sp =>
        refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
        split
        · rename_i h; cases h
        · rename_i h; cases h
          simp only [
            automata.multi_tape_builder.MultiTapeStatePathRemap.rev_lookup.closure.Insts.CoreOpsFunctionFnOnceTupleShared0VecMultiTapeStateVecMultiTapeState.call_once,
            AutomataBuilder.CloneSpecs.cloneVec_mtState_id]
          repeat rw [Aeneas.Std.bind_ok]

end AutomataBuilder.ComboLeafSpecs
