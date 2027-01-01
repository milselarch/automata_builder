/-
Totality of the combo step (residue 1b, `ComboStepTotal`).

`_transition_for_combo` is a branch tree over the leaf facts collected in `ComboLeafSpecs`,
`ProductWritesSpecs`, `RemapTermsSpecs` and `ComboTotalSpecs`.  This module peels that tree in
the order the generated code runs it, and so proves `ComboStepTotal` *from* the leaves:

| leaf | fact used |
|---|---|
| `MultiTapeProduct::get_annotation` | `rfl` (it is `ok self._annotation`) |
| `BTreeMap::clone` (write map) | `CloneSpecs.btreeMap_clone_id` |
| `String::deref` | `rfl` (`ok (Slice.new U8)`) |
| `remap_single_tape_terms` | `RemapTermsSpecs.remap_single_tape_terms_eq` (the `∨`) |
| `is_representable` | `RepresentabilitySpecs.is_representable_total` |
| `_apply_matching_product_writes` | `ProductWritesSpecs.apply_matching_product_writes_total` (trie residue), and its *value* `ProductWritesSpecs.apply_matching_product_writes_value` (§5 below, from the trie's contents) |
| `_transition_for_combo_loop0/1/2` | `ComboTotalSpecs...._total` |
| `Vec::len` + the `i != 1` guard | `Vec.len_val` gives `0 < len`, hence `Vec::index` |
| `rev_lookup` / `reassign_state_path` / `remap` | `ComboLeafSpecs.{rev_lookup,reassign_state_path,remap}_eq` |
| `add_transition` | `add_transition_total_len` (below; `MapWF` bounds `Vec::index`, capacity bounds `Vec::push`) |
| `Result::map_err`, `?` (`from_residual`) | `map_err_ok/err`, `fromResidual_eq` |
| formatting / `terms_to_string` | the `""`-valued rendering chain (see `ComboTotalSpecs`) |

The three capacity hypotheses of `ComboStepTotal` (the two `Vec::push` bounds and the merge
bound of `remap_single_tape_terms`) are *necessary*: `Vec::push` fails at `maximumSizeExceeded`
and `Vec::index` at `arrayOutOfBounds`, so an unconditional statement would be false.
-/
import AutomataBuilder.CompileTapesRefinement
import AutomataBuilder.ProductWritesSpecs
import AutomataBuilder.ComboTotalSpecs
import AutomataBuilder.ComboLeafSpecs
import AutomataBuilder.RemapTermsSpecs
import AutomataBuilder.RepresentabilitySpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.HashMapAssocSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.HashMapAssocSpecs
open AutomataBuilder.CompileTapesRefinement

/- The generated formatting branches embed *array literals*
(`Array.make 44#usize [13#u8, …] proof`), whose length proof is `decide (2 ≤ UScalar.cMax U8)`
elaborated at semireducible transparency.  `simp`/`dsimp` inspect goals at *implicit*
transparency, so a goal that still contains one of those literals is "ill-typed" for them and
they silently make no progress.  Marking the arithmetic they unfold implicit-reducible fixes
that without changing any statement. -/
set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le

namespace AutomataBuilder.ComboStepTotalSpecs

abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev V := Std.Usize
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap



/-- The `FromResidual` step of the `?` operators of `_transition_for_combo`. -/
theorem fromResidual_eq (e : CTErr) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame CTErr) (core.result.Result.Err e)
      = Result.ok (core.result.Result.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind]
  rfl

/-- The `Transition` constructor's `FnOnce` call is `ok (Transition s)`. -/
theorem transition_constructor_call_once (msg : String) :
    P.Insts.CoreOpsFunctionFnOnceTupleStringCompileTapesError.call_once
        automata.multi_tape_builder.CompileTapesError.Transition.constructor msg
      = Result.ok (automata.multi_tape_builder.CompileTapesError.Transition msg) := by
  simp only [P.Insts.CoreOpsFunctionFnOnceTupleStringCompileTapesError.call_once,
    automata.multi_tape_builder.CompileTapesError.Transition.constructor,
    Aeneas.Std.bind_ok]

/-- `map_err` on the `Err` branch of `add_transition`, specialised to the `Transition`
constructor (a closed equation, so that it can be rewritten inside the `do` block). -/
theorem mapErr_transition_eq (msg : String) :
    core.result.Result.map_err (T := Bool)
        P.Insts.CoreOpsFunctionFnOnceTupleStringCompileTapesError
        (core.result.Result.Err msg)
        automata.multi_tape_builder.CompileTapesError.Transition.constructor
      = Result.ok (core.result.Result.Err
          (automata.multi_tape_builder.CompileTapesError.Transition msg)) := by
  simp only [core.result.Result.map_err_err, transition_constructor_call_once,
    Aeneas.Std.bind_ok, AutomataBuilder.ComboLeafSpecs.bind_ok_bind]

/-- ... and on its `Ok` branch. -/
theorem mapErr_transition_ok (bb : Bool) :
    core.result.Result.map_err (T := Bool)
        P.Insts.CoreOpsFunctionFnOnceTupleStringCompileTapesError
        (core.result.Result.Ok bb)
        automata.multi_tape_builder.CompileTapesError.Transition.constructor
      = Result.ok (core.result.Result.Ok bb) :=
  core.result.Result.map_err_ok _ _ _

theorem u16_clone_id (x : Std.U16) : core.clone.CloneU16.clone x = Result.ok x := rfl
theorem u32_clone_id (x : Std.U32) : core.clone.CloneU32.clone x = Result.ok x := rfl

theorem getGo_total (q : TermVec) :
    ∀ es : List (TermVec × V),
      ∃ o, std.collections.hash.map.HashMap._getGo
        (core.borrow.Borrow.Blanket TermVec) EQI q es = Result.ok o := by
  intro es
  induction es with
  | nil => exact ⟨none, rfl⟩
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨c, hc⟩ := vecTerm_eq_tot k q
    obtain ⟨o, ho⟩ := ih
    refine ⟨if c then some v else o, ?_⟩
    simp only [std.collections.hash.map.HashMap._getGo,
      core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok, EQI_eq_eqT, hc]
    cases c with
    | true => simp
    | false => simp [ho]

theorem hashMap_get_total
    (m : std.collections.hash.map.HashMap TermVec V std.hash.random.RandomState
      alloc.alloc.Global) (q : TermVec) :
    ∃ o, std.collections.hash.map.HashMap.get EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash) EQI m q = Result.ok o := by
  obtain ⟨o, ho⟩ := getGo_total q m.entries
  exact ⟨o, ho⟩

theorem vec_index_eq_of_getElem? {α : Type _} (v : alloc.vec.Vec α) (i : Std.Usize) {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  split <;> simp_all

theorem terms_to_string_closure
    (c : automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure)
    (x : automata.terms.Term) :
    automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString.call_mut
        c x = Result.ok ("", c) := by
  rw [show automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString.call_mut
        c x
      = (do
        let a ← core.fmt.rt.Argument.new_display I64.Insts.CoreFmtDisplay x.position
        let a1 ← core.fmt.rt.Argument.new_display U32.Insts.CoreFmtDisplay x.state
        let a2 ← core.fmt.Arguments.new
          (Array.make 10#usize
            [2#u8, 65#u8, 40#u8, 192#u8, 1#u8, 44#u8, 192#u8, 1#u8, 41#u8, 0#u8])
          (Array.make 2#usize [a, a1])
        let s ← alloc.fmt.format a2
        let s1 ← core.hint.must_use s
        Result.ok (s1, c)) from rfl]
  simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
    core.hint.must_use]
  repeat rw [Aeneas.Std.bind_ok]

theorem terms_to_string_eq (terms : Slice automata.terms.Term) :
    automata.rule_generator.AutomataTransitionsGroup.terms_to_string terms = Result.ok "" := by
  unfold automata.rule_generator.AutomataTransitionsGroup.terms_to_string
  simp only [Aeneas.Std.bind_ok]
  rw [show core.slice.Slice.iter terms = Result.ok ⟨terms, 0#usize⟩ from rfl]
  simp only [core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok]
  have hlen : ((terms.val.map (fun _ => ("" : String))).length) ≤ Std.Usize.max := by
    simp only [List.length_map]
    exact terms.property
  have hcoll := AutomataBuilder.IterCollectSpecs.collect_map_slice
      (fnInst := automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString)
      (φ := fun _ => "") (f := ())
      (fun x => terms_to_string_closure () x)
      terms hlen
  rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter automata.terms.Term)
          automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0TermString)
        (core.iter.traits.collect.FromIteratorVec String)
        ({ iter := { slice := terms, i := ↑(0#usize) }, f := () } :
          core.iter.adapters.map.Map (core.slice.iter.Iter automata.terms.Term)
            automata.rule_generator.AutomataTransitionsGroup.terms_to_string.closure)
      = Result.ok (alloc.vec.Vec.from
          (terms.val.map (fun _ => ("" : String))) hlen)
      from hcoll]
  simp [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
    core.hint.must_use, alloc.slice.Slice.join, Slice.Insts.AllocSliceJoinShared0StrString,
    Slice.Insts.AllocSliceJoinShared0StrString.join,
    Aeneas.Std.bind_ok]

theorem add_transition_total_len (self : Group) (ts : TermVec) (os : Std.U32)
    (ban : Bool) (ann : String) (hwf : MapWF self)
    (hlen : self.transitions.val.length + 1 ≤ Std.Usize.max) :
    ∃ (r : core.result.Result Bool String) (g' : Group),
      automata.rule_generator.AutomataTransitionsGroup.add_transition self ts os ban ann
        = Result.ok (r, g') ∧
      g'.transitions.val.length ≤ self.transitions.val.length + 1 := by
  obtain ⟨o, ho⟩ := hashMap_get_total self.transitions_map ts
  unfold automata.rule_generator.AutomataTransitionsGroup.add_transition
  rw [ho]
  simp only [Aeneas.Std.bind_ok]
  cases o with
  | none =>
    simp only [lift, Aeneas.Std.bind_ok, uncurry_apply_pair]
    by_cases hc : UScalar.cast UScalarTy.Usize os ≥ core.option.Option.unwrap_or self.num_states core.num.Usize.MAX
    · simp only [if_pos hc]
      simp only [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
        alloc.fmt.format, core.hint.must_use, Aeneas.Std.bind_ok, uncurry_apply_pair]
      exact ⟨_, self, rfl, by simp⟩
    · obtain ⟨inv, hinv⟩ := AutomataBuilder.ComboTotalSpecs.add_transition_loop_total
        { slice := alloc.vec.Vec.deref ts, i := 0#usize } ban
        (core.option.Option.unwrap_or self.num_states core.num.Usize.MAX) none
      simp only [if_neg hc,
        SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
        Aeneas.Std.bind_ok, uncurry_apply_pair, hinv]
      cases inv with
      | some err => exact ⟨_, self, rfl, by simp⟩
      | none =>
        simp only [AutomataBuilder.AddTransitionSpecs.vecTerm_clone_id ts,
          Aeneas.Std.bind_ok, uncurry_apply_pair]
        have hins : std.collections.hash.map.HashMap.insert EQI
            (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
              automata.terms.Term.Insts.CoreHashHash)
            std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
            self.transitions_map ts (alloc.vec.Vec.len self.transitions)
            = Result.ok (none, { entries := self.transitions_map.entries ++
                [(ts, alloc.vec.Vec.len self.transitions)] }) := by
          simp only [std.collections.hash.map.HashMap.insert,
            AutomataBuilder.HashMapAssocSpecs.getGo_insertGo_none ts
              (alloc.vec.Vec.len self.transitions) self.transitions_map.entries ho,
            Aeneas.Std.bind_ok]
        simp only [hins, Aeneas.Std.bind_ok, uncurry_apply_pair]
        obtain ⟨v1, hpush, hval⟩ :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq self.transitions
            ({ input_terms := ts, output_state := os, annotation := ann } : ATr) hlen
        simp only [hpush, Aeneas.Std.bind_ok, uncurry_apply_pair]
        refine ⟨_, { self with transitions_map :=
            { entries := self.transitions_map.entries ++
                [(ts, alloc.vec.Vec.len self.transitions)] }, transitions := v1 },
          rfl, ?_⟩
        rw [hval]
        simp
  | some i =>
    obtain ⟨k', hmem, heq⟩ :=
      AutomataBuilder.HashMapAssocSpecs.getGo_mem ts i self.transitions_map.entries ho
    obtain ⟨t, hidx, -⟩ := hwf k' i hmem
    have hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ATr)
        self.transitions i = Result.ok t :=
      vec_index_eq_of_getElem? self.transitions i hidx
    simp only [hindex, Aeneas.Std.bind_ok, uncurry_apply_pair]
    by_cases hc : t.output_state = os
    · simp only [hc, ite_true, Aeneas.Std.bind_ok, uncurry_apply_pair]
      exact ⟨_, self, rfl, by simp⟩
    · simp only [hc, ite_false, terms_to_string_eq, core.fmt.rt.Argument.new_display,
        core.fmt.Arguments.new, alloc.fmt.format, core.hint.must_use,
        Aeneas.Std.bind_ok, uncurry_apply_pair]
      exact ⟨_, self, rfl, by simp⟩


/-! ## The branch tree -/

theorem comboStepTotal
    (r : RemapC) (rep : RepIdx) (pre : MTPT)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (v : alloc.vec.Vec MTT) (b : Bool) (sc : String) (pw : WriteMap) :
    ComboStepTotal r rep pre pwm v b sc pw := by
  intro htrie ts g u hwf hlen_g hlen_u hremb
  unfold automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo
  -- leaf 1: get_annotation
  have hann : automata.terms_multitape.MultiTapeProduct.get_annotation
      { _terms := v, _optimized := b, _annotation := sc } = Result.ok sc := rfl
  simp only [hann, Aeneas.Std.bind_ok]
  -- leaf 2: clone the write map
  have hcl : alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
      core.clone.CloneU16 core.clone.CloneU32
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone pw = Result.ok pw :=
    AutomataBuilder.CloneSpecs.btreeMap_clone_id core.clone.CloneU16 core.clone.CloneU32
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone u16_clone_id u32_clone_id pw
  simp only [hcl, Aeneas.Std.bind_ok]
  -- leaf 3: deref the annotation (to a `Str` *variable*, so that nothing below has to see
  -- the `Slice U8`-vs-`Str` defeq)
  obtain ⟨ann, hder⟩ : ∃ ann : Str,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sc = Result.ok ann := ⟨_, rfl⟩
  simp only [hder, Aeneas.Std.bind_ok]
  -- leaf 4: remap_single_tape_terms
  rcases AutomataBuilder.RemapTermsSpecs.remap_single_tape_terms_eq r ts ann hremb
    with ⟨ps, hps, val, hres, -, -⟩ | ⟨e, he, hres⟩
  · -- the product `val`, and we continue
    simp only [hres, Aeneas.Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    -- is_representable
    obtain ⟨bb, hrep⟩ := AutomataBuilder.RepresentabilitySpecs.is_representable_total rep val
    simp only [hrep, Aeneas.Std.bind_ok]
    by_cases hb : bb
    · -- representable
      simp only [if_pos hb]
      obtain ⟨res1, cpw1, hres1⟩ :=
        AutomataBuilder.ProductWritesSpecs.apply_matching_product_writes_total
          (hload := htrie) pwm val pw
      simp only [hres1, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      cases res1 with
      | Ok unit =>
        have hiter : core.slice.Slice.iter ts = Result.ok (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) := rfl
        simp only [hiter, Aeneas.Std.bind_ok]
        obtain ⟨it0, hit0⟩ :=
          AutomataBuilder.ComboTotalSpecs.transitionForComboLoop0_total
            (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
            (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining] using Slice.length_ineq ts)
        simp only [hit0, Aeneas.Std.bind_ok]
        by_cases hlt : (alloc.vec.Vec.len it0 != 1#usize) = true
        · -- the term count is not one: the `Invalid` error
          simp only [if_pos hlt, AutomataBuilder.ComboTotalSpecs.terms_repr_eq,
            core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
            core.hint.must_use, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
          exact ⟨_, g, u, rfl, by simp, by simp⟩
        · -- exactly one term at output position zero
          simp only [if_neg hlt]
          have hlen1 : it0.val.length = 1 := by simpa using hlt
          have hpos : 0 < it0.val.length := by omega
          obtain ⟨t, ht⟩ : ∃ t, it0.val[0]? = some t := by
            cases hv : it0.val with
            | nil => simp [hv] at hpos
            | cons x xs => exact ⟨x, by simp [hv]⟩
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Term)
              it0 0#usize = Result.ok t := by
            refine vec_index_eq_of_getElem? it0 0#usize ?_
            simpa using ht
          simp only [hidx, Aeneas.Std.bind_ok]
          simp only [AutomataBuilder.ComboLeafSpecs.rev_lookup_eq, Aeneas.Std.bind_ok]
          cases hrv : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            simp only [fromResidual_eq, Aeneas.Std.bind_ok]
            exact ⟨_, g, u, rfl, by simp, by simp⟩
          | Ok o =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
            cases o with
            | none =>
              -- the annotation of the emitted transition
              simp only [alloc.string.String.new,
                automata.terms_multitape.MultiTapeProduct.get_annotation,
                alloc.string.String.is_empty, Aeneas.Std.bind_ok]
              obtain ⟨an, han⟩ : ∃ an : String,
                  (if decide (val._annotation = "") = true then
                      automata.multi_tape_builder.product_repr val
                    else alloc.string.String.Insts.CoreCloneClone.clone val._annotation)
                  = Result.ok an := by
                by_cases hb1 : val._annotation = ""
                · refine ⟨"", ?_⟩
                  simp [hb1, AutomataBuilder.ProductWritesSpecs.product_repr_eq]
                · refine ⟨val._annotation, ?_⟩
                  simp [hb1, alloc.string.String.Insts.CoreCloneClone.clone]
              simp only [han, Aeneas.Std.bind_ok]
              obtain ⟨it1, hit1⟩ :=
                AutomataBuilder.ComboTotalSpecs.transitionForComboLoop1_total
                  (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
                  (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining]
                    using Slice.length_ineq ts)
              simp only [hit1, Aeneas.Std.bind_ok]
              obtain ⟨r3, g1, h3, hglen⟩ :=
                add_transition_total_len g it1 automata.rule_generator.HALT_STATE true an hwf hlen_g
              simp only [h3, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
              cases r3 with
              | Ok bb =>
                simp only [core.result.Result.map_err_ok,
                  core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                exact ⟨_, g1, u, rfl, by simp [hglen], by simp⟩
              | Err msg =>
                simp only [mapErr_transition_eq msg, Aeneas.Std.bind_ok]
                simp only [fromResidual_eq, Aeneas.Std.bind_ok]
                exact ⟨_, g1, u, rfl, by simp [hglen], by simp⟩

            | some sp =>
              -- reassign the state path through the product's write map, then remap it
              obtain ⟨osp, hosp, -⟩ :=
                AutomataBuilder.ComboLeafSpecs.reassign_state_path_eq
                  (alloc.vec.Vec.deref sp) cpw1
              simp only [hosp, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
              simp only [AutomataBuilder.ComboLeafSpecs.remap_eq, Aeneas.Std.bind_ok]
              cases hr : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref osp) with
              | Err e =>
                have hbr : (match (core.result.Result.Err e : core.result.Result Std.U32 CTErr) with
                    | core.result.Result.Ok v =>
                      Result.ok (core.ops.control_flow.ControlFlow.Continue v)
                    | core.result.Result.Err e =>
                      Result.ok (core.ops.control_flow.ControlFlow.Break
                        (core.result.Result.Err e : core.result.Result Never CTErr)))
                  = Result.ok (core.ops.control_flow.ControlFlow.Break
                      (core.result.Result.Err e : core.result.Result Never CTErr)) := rfl
                simp only [hbr, Aeneas.Std.bind_ok]
                simp only [fromResidual_eq, Aeneas.Std.bind_ok]
                exact ⟨_, g, u, rfl, by simp, by simp⟩
              | Ok val2 =>
                dsimp only
                -- the annotation of the emitted transition
                simp only [alloc.string.String.new,
                  automata.terms_multitape.MultiTapeProduct.get_annotation,
                  alloc.string.String.is_empty, Aeneas.Std.bind_ok]
                obtain ⟨an, han⟩ : ∃ an : String,
                    (if decide (val._annotation = "") = true then
                        automata.multi_tape_builder.product_repr val
                      else alloc.string.String.Insts.CoreCloneClone.clone val._annotation)
                    = Result.ok an := by
                  by_cases hb1 : val._annotation = ""
                  · refine ⟨"", ?_⟩
                    simp [hb1, AutomataBuilder.ProductWritesSpecs.product_repr_eq]
                  · refine ⟨val._annotation, ?_⟩
                    simp [hb1, alloc.string.String.Insts.CoreCloneClone.clone]
                simp only [han, Aeneas.Std.bind_ok]
                obtain ⟨it2, hit2⟩ :=
                  AutomataBuilder.ComboTotalSpecs.transitionForComboLoop2_total
                    (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
                    (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining]
                      using Slice.length_ineq ts)
                simp only [hit2, Aeneas.Std.bind_ok]
                obtain ⟨r4, g1, h4, hglen⟩ :=
                  add_transition_total_len g it2 val2 true an hwf hlen_g
                simp only [h4, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
                cases r4 with
                | Ok bb =>
                  simp only [mapErr_transition_ok bb,
                    core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
                  exact ⟨_, g1, u, rfl, by simp [hglen], by simp⟩
                | Err msg =>
                  simp only [mapErr_transition_eq msg, Aeneas.Std.bind_ok]
                  simp only [fromResidual_eq, Aeneas.Std.bind_ok]
                  exact ⟨_, g1, u, rfl, by simp [hglen], by simp⟩
      | Err e =>
        dsimp only
        simp only [fromResidual_eq, Aeneas.Std.bind_ok]
        exact ⟨_, _, _, rfl, by simp, by simp⟩
    · -- unrepresentable: push the product
      simp only [if_neg hb]
      obtain ⟨u1, hpush, hval⟩ :=
        AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq u val hlen_u
      simp only [hpush, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact ⟨_, _, u1, rfl, by simp, by rw [hval]; simp⟩
  · -- the remap failed: `?` turns it into the error result
    simp only [hres, Aeneas.Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    simp only [fromResidual_eq, Aeneas.Std.bind_ok]
    exact ⟨_, _, _, rfl, by simp, by simp⟩

/-! ## §2b Value forms of the three push loops (partial correctness + the totality above)

These are what the emitted transition's `input_terms` is, i.e. what the `app` of residue 1b.ii
has to name. -/

/-- `dspec` plus a value is a value satisfying the post-condition. -/
theorem dspec_ok_value {α : Type _} {m : Result α} {p : α → Prop}
    (h : Std.WP.dspec m p) (hok : ∃ v, m = Result.ok v) : ∃ v, m = Result.ok v ∧ p v := by
  obtain ⟨v, hv⟩ := hok
  refine ⟨v, hv, ?_⟩
  rw [hv] at h
  simpa using (Std.WP.dspec_ok v).mp h

/-- **Loop 0**, value form: the clones of the remaining terms at output position `0`. -/
theorem transitionForComboLoop0_eq (it : core.slice.iter.Iter automata.terms.Term)
    (acc : TermVec)
    (hb : acc.val.length + (AutomataBuilder.LoopSpecs.remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop0 it acc
        = Result.ok v ∧
      v.val = acc.val ++ AutomataBuilder.ComboStepSpecs.atOutputPos
        (AutomataBuilder.LoopSpecs.remaining it) :=
  dspec_ok_value (AutomataBuilder.ComboStepSpecs.transitionForComboLoop0_spec it acc hb)
    (AutomataBuilder.ComboTotalSpecs.transitionForComboLoop0_total it acc hb)

/-- **Loop 1**, value form: the clones of all remaining terms. -/
theorem transitionForComboLoop1_eq (it : core.slice.iter.Iter automata.terms.Term)
    (acc : TermVec)
    (hb : acc.val.length + (AutomataBuilder.LoopSpecs.remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 it acc
        = Result.ok v ∧
      v.val = acc.val ++ AutomataBuilder.LoopSpecs.remaining it :=
  dspec_ok_value (AutomataBuilder.ComboStepSpecs.transitionForComboLoop1_spec it acc hb)
    (AutomataBuilder.ComboTotalSpecs.transitionForComboLoop1_total it acc hb)

/-- **Loop 2**, value form: the clones of all remaining terms. -/
theorem transitionForComboLoop2_eq (it : core.slice.iter.Iter automata.terms.Term)
    (acc : TermVec)
    (hb : acc.val.length + (AutomataBuilder.LoopSpecs.remaining it).length ≤ Std.Usize.max) :
    ∃ v, automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop2 it acc
        = Result.ok v ∧
      v.val = acc.val ++ AutomataBuilder.LoopSpecs.remaining it :=
  dspec_ok_value (AutomataBuilder.ComboStepSpecs.transitionForComboLoop2_spec it acc hb)
    (AutomataBuilder.ComboTotalSpecs.transitionForComboLoop2_total it acc hb)

/-! ## §5 `WritesOk`, reduced to a statement about the trie's contents

`ComboStep`'s `hrw` used to be `CompileTapesRefinement.WritesOk` — a statement about the *value*
the merge step of a combo returns (`res = Ok ()` and `cpw = pw`).  §7–§10 of
`ProductWritesSpecs` prove that value from a fact about the trie and the writes map, so the
residue can be stated one level down, where the caller can actually hand it over:
`MatchingWritesCovered`. -/

abbrev IndexSetMTP := indexmap.set.IndexSet MTP std.hash.random.RandomState

/-- **The trie's contents on the matching path** — the residue that replaces `WritesOk`.

The claim is the coherence the caller's two structures must have: *a preexisting product that
matches this combination writes what this product writes*.  Concretely, every product the trie
returns for the remapped terms has a write table in the writes map (`pwm`), and each of its
bindings is already a binding of this product's own write table (`pw`) with the same value.

Nothing here is about the code's run: it is a fact about `pre`, `pwm` and the product's fields
(`load_matching_products`'s answer, `pwm`'s bindings).  It is what remains of the trie, and it is
what a caller that builds the trie and the writes map from the same product list has.

`writesOk_of_matchingWritesCovered` below turns it into `WritesOk`, using the trie's totality
(a theorem, `LoadProductsTotalSpecs.loadProductsTotal`) and the merge step's faithfulness
(`ProductWritesSpecs.apply_matching_product_writes_value`).

Session 99 characterized the load's answer (`LoadProductsContentsSpecs.LoadsTo`), so the residue
also has a form that does not mention the load at all —
`MatchingWritesContentsSpecs.ReachableWritesCovered`, over the trie's stored products, with
`matchingWritesCovered_of_reachable` as the reduction (that module imports this one and the
characterization, so the pointer cannot be an import here). -/
def MatchingWritesCovered
    (pre : MTPT) (pwm : AutomataBuilder.ProductWritesSpecs.PWM)
    (self : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (pw : WriteMap) (ts : TermSlice) : Prop :=
  ∀ (ps : List MTP) (val : MTP),
    AutomataBuilder.RemapTermsSpecs.remapTermsRes self ts.val = .Ok ps →
    val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps →
    val._optimized = AutomataBuilder.RemapTermsSpecs.mergeOpt ps →
    val._annotation = "" →
    ∀ (mps : IndexSetMTP),
      automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products pre val
          = Result.ok mps →
      ∀ mp, mp ∈ mps.elems → ∃ w,
        automata.product_writes_map.ProductWritesMap.get pwm mp = Result.ok (some w) ∧
        ∀ k v, (k, v) ∈ w.entries →
          AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries
            = some v

/-- **`WritesOk` follows from the trie's contents** (and the trie's totality).  This is the only
place the combo step's write table is turned from a statement about the run's value into one
about the two structures the caller built. -/
theorem writesOk_of_matchingWritesCovered
    (pre : MTPT) (pwm : AutomataBuilder.ProductWritesSpecs.PWM)
    (self : automata.multi_tape_builder.MultiTapeStatePathRemap) (pw : WriteMap)
    (ts : TermSlice)
    (htrie : LoadProductsTotal pre)
    (h : MatchingWritesCovered pre pwm self pw ts) :
    WritesOk pre pwm self pw ts := by
  intro ps val hps hterms hopt hann res cpw hcall
  obtain ⟨mps, hmps⟩ := htrie val
  have hv := AutomataBuilder.ProductWritesSpecs.apply_matching_product_writes_value
    pre pwm val pw mps hmps (h ps val hps hterms hopt hann mps hmps)
  rw [hv] at hcall
  simp only [Result.ok.injEq, Prod.mk.injEq] at hcall
  obtain ⟨h1, h2⟩ := hcall
  exact ⟨h1.symm, h2.symm⟩

end AutomataBuilder.ComboStepTotalSpecs
