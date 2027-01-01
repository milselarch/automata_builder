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
import AutomataBuilder.RemapSpecs
import AutomataBuilder.ResultLaws

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.IterCollectSpecs
open AutomataBuilder.MapSpecs
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.IndexMapSpecs

namespace AutomataBuilder.ComboLeafSpecs

/-- `bind_ok` at the `Bind.bind` head (the monad-instance form the library `do` blocks use). -/
theorem bind_ok_bind {α β : Type _} (x : α) (f : α → Result β) :
    Bind.bind (Result.ok x) f = f x := Aeneas.Std.bind_ok x f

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

/-! ## §4 `remap` -/

/-- The state equality is `ok` of `mtStateBEq`'s negation. -/
theorem mtState_ne_val (a b : MTState) :
    (automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState).ne a b
        = Result.ok (! AutomataBuilder.KeyEqSpecs.mtStateBEq a b)
      ∧ ((! AutomataBuilder.KeyEqSpecs.mtStateBEq a b) = true ↔ ¬ (a = b)) := by
  constructor
  · simp only [automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq]
    by_cases h1 : a.tape_no = b.tape_no <;>
      by_cases h2 : a.tape_cell_state = b.tape_cell_state <;>
      simp [h1, h2, AutomataBuilder.KeyEqSpecs.mtStateBEq, Aeneas.Std.bind_ok]
  · have hiff := (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff a b)
    cases hv : AutomataBuilder.KeyEqSpecs.mtStateBEq a b <;> simpa [hv] using hiff

/-- The value of `Slice`'s `PartialEq` on state paths: the element equality decides it. -/
theorem sliceEq_val (s0 s1 : Slice MTState) :
    ∃ b, core.slice.cmp.PartialEqSlice.eq
          (automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState) s0 s1
        = Result.ok b ∧ b = AutomataBuilder.KeyEqSpecs.eqList
          AutomataBuilder.KeyEqSpecs.mtStateBEq s0.val s1.val := by
  have hne : ∀ a b, (automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState).ne a b
      ⦃ r => r ↔ ¬ (a = b) ⦄ := by
    intro a b
    obtain ⟨hr, hiff⟩ := mtState_ne_val a b
    rw [hr]
    simpa [Aeneas.Std.WP.spec_ok] using hiff
  obtain ⟨b, hb, hiff⟩ :=
    AutomataBuilder.ResultLaws.spec_ok_value
      (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s0 s1 hne)
  refine ⟨b, hb, ?_⟩
  have h1 : AutomataBuilder.KeyEqSpecs.eqList
      AutomataBuilder.KeyEqSpecs.mtStateBEq s0.val s1.val = true ↔ s0 = s1 := by
    rw [AutomataBuilder.KeyEqSpecs.eqList_mtState_iff, Slice.eq_iff]
  exact Bool.eq_iff_iff.mpr (hiff.trans h1.symm)

/-- The remap's `IndexMap` equivalence on a `Slice` query and a `Vec` key. -/
theorem remap_equivalent_slice (q : Slice MTState) (k : alloc.vec.Vec MTState) :
    (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
      (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice MTState alloc.alloc.Global)).equivalent q k
      = Result.ok (AutomataBuilder.KeyEqSpecs.eqList
          AutomataBuilder.KeyEqSpecs.mtStateBEq q.val k.val) := by
  simp only [equivalent.Equivalent.Blanket, equivalent.Equivalent.Blanket.equivalent,
    alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow, Aeneas.Std.bind_ok,
    Slice.Insts.CoreCmpEq, Slice.Insts.CoreCmpPartialEqSlice]
  obtain ⟨b, hb, hbval⟩ := sliceEq_val q (alloc.vec.Vec.deref k)
  rw [hb]
  simp [hbval, alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-! ## §4 `remap` -/

/-- The pure halt/void tests and the remap's index lookup. -/
abbrev HaltB (sp : Slice MTState) : Bool :=
  sp.val.any (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))

abbrev VoidB (sp : Slice MTState) : Bool :=
  sp.val.all (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))

/-- The remap's `IndexMap` key equality: a `Slice` query against a `Vec` key. -/
abbrev PathKeyEq (q : Slice MTState) (k : alloc.vec.Vec MTState) : Bool :=
  AutomataBuilder.KeyEqSpecs.eqList AutomataBuilder.KeyEqSpecs.mtStateBEq q.val k.val

/-- The pure value of `remap`. -/
def remapRes (self : Remap) (sp : Slice MTState) : core.result.Result Std.U32 CTError :=
  if HaltB sp then .Ok automata.rule_generator.HALT_STATE
  else if VoidB sp then .Ok automata.rule_generator.VOID_STATE
  else match lookupEq PathKeyEq sp self.tape_state_path_remap.entries with
       | some i => .Ok i
       | none => .Err (.MissingRemap "")

/-- The map closure of `remap` is state-preserving and its string is the modelled `""`. -/
theorem remapClosure_call_mut (s : MTState) :
    core.ops.function.FnMut.call_mut
        (automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString)
        () s = Result.ok ("", ()) := by
  simp only [
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString,
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString.call_mut,
    alloc.string.ToString.Blanket.to_string, Aeneas.Std.bind_ok]

/-- The slice join the remap uses for its error message (the separator is irrelevant). -/
theorem remap_join_eq (s : Slice String) (sep : Str) :
    alloc.slice.Slice.join (Slice.Insts.AllocSliceJoinShared0StrString
        alloc.string.String.Insts.CoreBorrowBorrowStr) s sep = Result.ok "" := by
  simp only [alloc.slice.Slice.join, Slice.Insts.AllocSliceJoinShared0StrString,
    Slice.Insts.AllocSliceJoinShared0StrString.join]

/-- The `ok_or_else` closure of `remap` produces the `MissingRemap ""` error. -/
theorem remapClosure2_call_once (c : String) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure_2.Insts.CoreOpsFunctionFnOnceTupleCompileTapesError.call_once c ()
      = Result.ok (automata.multi_tape_builder.CompileTapesError.MissingRemap "") := by
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure_2.Insts.CoreOpsFunctionFnOnceTupleCompileTapesError.call_once
  simp only [std.backtrace.Backtrace.capture, core.fmt.rt.Argument.new_display,
    core.fmt.Arguments.new, alloc.fmt.format, core.hint.must_use]
  repeat' refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  rfl

/-- The `option::map` closure of `remap` is the identity. -/
theorem remapClosure1_call_once (i : Std.U32) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32.call_once () i
      = Result.ok i := by
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32.call_once
  simp only [Aeneas.Std.bind_ok]

/-- **`remap`, value form.** -/
theorem remap_eq (self : Remap) (sp : Slice MTState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap self sp
      = Result.ok (remapRes self sp) := by
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap remapRes HaltB VoidB
  rw [AutomataBuilder.RemapSpecs.is_halt_path_spec]
  rw [Aeneas.Std.bind_ok]
  by_cases hH : sp.val.any (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE)) = true
  · rw [if_pos hH, if_pos hH]
  · rw [if_neg hH, if_neg hH]
    rw [AutomataBuilder.RemapSpecs.is_void_path_spec]
    rw [Aeneas.Std.bind_ok]
    by_cases hV : sp.val.all (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE)) = true
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV]
      have hlen : (sp.val.map (fun _ : MTState => "")).length ≤ Std.Usize.max := by
        simp only [List.length_map]; exact Slice.length_ineq sp
      rw [show core.slice.Slice.iter sp = Result.ok ⟨sp, 0⟩ from rfl]
      rw [Aeneas.Std.bind_ok]
      rw [show core.iter.traits.iterator.Iterator.map.default
            (core.iter.traits.iterator.IteratorSliceIter MTState)
            (automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString)
            ⟨sp, 0⟩ ()
          = Result.ok ({ iter := ⟨sp, 0⟩, f := () } : core.iter.adapters.map.Map _ _)
          from rfl]
      rw [Aeneas.Std.bind_ok]
      rw [show core.iter.traits.iterator.Iterator.collect.default
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter MTState)
              (automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString))
            (core.iter.traits.collect.FromIteratorVec String)
            ({ iter := ⟨sp, 0⟩, f := () } : core.iter.adapters.map.Map _ _)
          = Result.ok (alloc.vec.Vec.from (sp.val.map (fun _ : MTState => "")) hlen)
          from collect_map_slice
            (fnInst := automata.multi_tape_builder.MultiTapeStatePathRemap.remap.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateString)
            (φ := fun _ : MTState => "") (f := ()) (hf := remapClosure_call_mut)
            (s := sp) hlen]
      rw [Aeneas.Std.bind_ok]
      simp only [remap_join_eq, Aeneas.Std.bind_ok]
      have hget : indexmap.map.IndexMap.get
            std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
            (Slice.Insts.CoreHashHash automata.terms_multitape.MultiTapeState.Insts.CoreHashHash)
            (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
              (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice MTState alloc.alloc.Global))
            self.tape_state_path_remap sp
          = Result.ok (lookupEq PathKeyEq sp self.tape_state_path_remap.entries) :=
        AutomataBuilder.IndexMapSpecs.indexmap_getGo_eq _ PathKeyEq remap_equivalent_slice sp
          self.tape_state_path_remap.entries
      rw [hget]
      rw [Aeneas.Std.bind_ok]
      cases hl : lookupEq PathKeyEq sp self.tape_state_path_remap.entries with
      | none =>
        rw [core.option.Option.map_none]
        rw [Aeneas.Std.bind_ok]
        simp only [core.option.Option.ok_or_else, remapClosure2_call_once]
        rw [Aeneas.Std.bind_ok]
      | some i =>
        rw [core.option.Option.map_some]
        simp only [remapClosure1_call_once]
        simp only [core.option.Option.ok_or_else]
        rw [bind_ok_bind]
        rw [Aeneas.Std.bind_ok]

end AutomataBuilder.ComboLeafSpecs
