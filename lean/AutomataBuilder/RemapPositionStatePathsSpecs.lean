/-
`_remap_position_state_paths`: for a product term position, map every whitelisted state path
through the remap and collect the resulting terms (deduplicated).

The loop is `_remap_position_state_paths_loop`: iterate the `BTreeSet` of state paths, remap
each one (`MultiTapeStatePathRemap.remap`, whose *value* is taken as a parameter `f` here —
discharging it is a separate modelling task, see the note at the end of the file), build a
`Term` from the position and the remapped state, and push it if the accumulator does not
already contain it.

This module proves the two specs and the pure fold (`addTerms`) they are stated with.
-/
import AutomataBuilder.BuildRemapStatePathsLoop
import AutomataBuilder.IteratorSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.VecOrdSpecs AutomataBuilder.LoopSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs AutomataBuilder.CloneSpecs
open AutomataBuilder.IteratorSpecs

namespace AutomataBuilder.RemapPositionStatePathsSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTStateVec := alloc.vec.Vec MTState
abbrev Term := automata.terms.Term
abbrev Remap := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev CTError := automata.multi_tape_builder.CompileTapesError
abbrev ResU32 := core.result.Result Std.U32 CTError
abbrev BTSIterVec := alloc.collections.btree.set.Iter MTStateVec

/-- The debug info `Term::new` attaches (it is `ExprDebugInfo::spawn_empty`). -/
def edi0 : automata.terms.ExprDebugInfo :=
  { expansion_index := 0#u16, position_info := none, parent_position_info := none }

/-- The term built for a remapped state. -/
def mkTerm (pos : Std.I64) (v : Std.U32) : Term :=
  { position := pos, state := v, _optimized := false, _debug_info := edi0 }

/-- Boolean equality of terms, matching `PartialEq for Term` (which ignores the debug info). -/
def termEqB (a b : Term) : Bool :=
  decide (a.position = b.position ∧ a.state = b.state)

theorem Term_new_eq (pos : Std.I64) (v : Std.U32) :
    automata.terms.Term.new pos v false = Result.ok (mkTerm pos v) := by
  simp [automata.terms.Term.new, automata.terms.ExprDebugInfo.spawn_empty, mkTerm, edi0,
    Aeneas.Std.bind_ok]

theorem Term_eq_eq (self other : Term) :
    automata.terms.Term.Insts.CoreCmpPartialEqTerm.eq self other =
      Result.ok (termEqB self other) := by
  unfold automata.terms.Term.Insts.CoreCmpPartialEqTerm.eq
  by_cases h : self.position = other.position <;> simp [termEqB, h]

/-- The pure fold: append the term of each path unless it is already there. -/
noncomputable def addTerms (pos : Std.I64) (f : MTStateVec → Std.U32) :
    List Term → List MTStateVec → List Term
  | acc, [] => acc
  | acc, sp :: sps =>
    addTerms pos f
      (if acc.any (fun y => termEqB (mkTerm pos (f sp)) y) then acc
       else acc ++ [mkTerm pos (f sp)]) sps

theorem addTerms_nil (pos : Std.I64) (f : MTStateVec → Std.U32) (acc : List Term) :
    addTerms pos f acc [] = acc := rfl

theorem addTerms_cons (pos : Std.I64) (f : MTStateVec → Std.U32) (acc : List Term)
    (sp : MTStateVec) (sps : List MTStateVec) :
    addTerms pos f acc (sp :: sps) =
      addTerms pos f
        (if acc.any (fun y => termEqB (mkTerm pos (f sp)) y) then acc
         else acc ++ [mkTerm pos (f sp)]) sps := rfl

/-- The loop body, after the iterator step (so that `change` can reach it). -/
noncomputable def loopBody (iter1 : BTSIterVec) (pos : Std.I64) (r : Remap)
    (prod : automata.terms_multitape.MultiTapeProduct) (terms : alloc.vec.Vec Term)
    (sp : MTStateVec) : Result (core.result.Result (alloc.vec.Vec Term) CTError) := do
  let r_1 ←
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp)
  let r1 ←
    core.result.Result.map_err
      automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths.closure.Insts.CoreOpsFunctionFnOnceTupleCompileTapesErrorCompileTapesError
      r_1 prod
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    (do
      let remapped_term ← automata.terms.Term.new pos val false
      let b ←
        core.slice.Slice.contains automata.terms.Term.Insts.CoreCmpPartialEqTerm
          (alloc.vec.Vec.deref terms) remapped_term
      if b = true then
        automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop
          iter1 pos r prod terms
      else
        (do
          let position_remapped_terms1 ← alloc.vec.Vec.push terms remapped_term
          automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop
            iter1 pos r prod position_remapped_terms1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec Term) (core.convert.FromSame CTError) residual

/-- The loop spec. `f` is the remapped state of each path (the `remap` lookup is taken as a
hypothesis, since its value goes through `Iterator::map`/`collect`). -/
theorem remap_position_state_paths_loop_spec_aux (f : MTStateVec → Std.U32)
    (pos : Std.I64) (r : Remap) (prod : automata.terms_multitape.MultiTapeProduct) :
    ∀ (iter : BTSIterVec),
      (∀ sp ∈ iter.elems,
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp) =
          Result.ok (core.result.Result.Ok (f sp))) →
      ∀ (terms : alloc.vec.Vec Term) (acc : List Term), terms.val = acc →
      acc.length + iter.elems.length ≤ Std.Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop
          iter pos r prod terms)
        (fun res => ∃ v : alloc.vec.Vec Term,
          res = core.result.Result.Ok v ∧ v.val = addTerms pos f acc iter.elems) := by
  intro iter
  induction iter with
  | mk elems =>
  induction elems with
  | nil =>
    intro hvalid terms acc hacc hbnd
    rw [automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop.eq_1,
      btreeSetIter_next_nil (⟨[]⟩ : BTSIterVec) rfl]
    simp only [Aeneas.Std.bind_ok]
    change Std.WP.dspec (Result.ok (core.result.Result.Ok terms)) _
    simp only [Std.WP.dspec_ok]
    exact ⟨terms, rfl, by rw [hacc, addTerms_nil]⟩
  | cons sp sps ih =>
    intro hvalid terms acc hacc hbnd
    have hbnd' : acc.length + (sp :: sps).length ≤ Std.Usize.max := by
      have he : ({ elems := sp :: sps } : BTSIterVec).elems = sp :: sps := rfl
      rw [he] at hbnd
      exact hbnd
    simp only [List.length_cons, Nat.add_assoc] at hbnd'
    have hacc_len : terms.val.length = acc.length := by rw [hacc]
    obtain ⟨iter1, hiter1, hstep⟩ :=
      btreeSetIter_next_cons (⟨sp :: sps⟩ : BTSIterVec) sp sps rfl
    have hiter1' : iter1 = (⟨sps⟩ : BTSIterVec) := by cases iter1; simpa using hiter1
    subst hiter1'
    rw [automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop.eq_1,
      hstep]
    simp only [Aeneas.Std.bind_ok]
    change Std.WP.dspec (loopBody (⟨sps⟩ : BTSIterVec) pos r prod terms sp) _
    simp only [loopBody]
    rw [hvalid sp (by simp)]
    simp only [core.result.Result.map_err_ok, Aeneas.Std.bind_ok]
    have hbr : core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (f sp) : ResU32) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue (f sp)) := rfl
    rw [hbr]
    simp only [Aeneas.Std.bind_ok]
    change Std.WP.dspec (do
      let remapped_term ← automata.terms.Term.new pos (f sp) false
      let b ← core.slice.Slice.contains automata.terms.Term.Insts.CoreCmpPartialEqTerm
        (alloc.vec.Vec.deref terms) remapped_term
      if b = true then
        automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop
          ⟨sps⟩ pos r prod terms
      else (do
        let position_remapped_terms1 ← alloc.vec.Vec.push terms remapped_term
        automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths_loop
          ⟨sps⟩ pos r prod position_remapped_terms1)) _
    have htv : (alloc.vec.Vec.deref terms).val = terms.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
    have hmem : (alloc.vec.Vec.deref terms).val.any (fun y => termEqB (mkTerm pos (f sp)) y) =
        acc.any (fun y => termEqB (mkTerm pos (f sp)) y) := by rw [htv, hacc]
    rw [Term_new_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [slice_contains_eq automata.terms.Term.Insts.CoreCmpPartialEqTerm termEqB
      (fun a b => Term_eq_eq a b)]
    simp only [Aeneas.Std.bind_ok]
    by_cases hc : acc.any (fun y => termEqB (mkTerm pos (f sp)) y) = true
    · rw [if_pos (by rw [hmem]; exact hc)]
      refine Std.WP.dspec_mono
        (ih (fun sp' hs' => hvalid sp' (by simp [hs'])) terms acc hacc (by
          have h2 : acc.length + sps.length ≤ Std.Usize.max := by omega
          simpa using h2)) ?_
      intro res hres
      obtain ⟨v, hv, hval⟩ := hres
      exact ⟨v, hv, by rw [hval, addTerms_cons, if_pos hc]⟩
    · rw [if_neg (by rw [hmem]; exact hc)]
      obtain ⟨terms1, hpush, hval1⟩ := Vec_push_eq terms (mkTerm pos (f sp)) (by omega)
      rw [hpush]
      simp only [Aeneas.Std.bind_ok]
      have hval1' : terms1.val = acc ++ [mkTerm pos (f sp)] := by rw [hval1, hacc]
      refine Std.WP.dspec_mono
        (ih (fun sp' hs' => hvalid sp' (by simp [hs'])) terms1
          (acc ++ [mkTerm pos (f sp)]) hval1' (by
            have hgoal : (acc ++ [mkTerm pos (f sp)]).length + sps.length ≤ Std.Usize.max := by
              simp only [List.length_append, List.length_singleton]
              omega
            have h2 : acc.length + 1 + sps.length ≤ Std.Usize.max := by omega
            simpa using h2)) ?_
      intro res hres
      obtain ⟨v, hv, hval⟩ := hres
      exact ⟨v, hv, by rw [hval, addTerms_cons, if_neg hc]⟩

theorem btreeSet_iter_eq' {T : Type _}
    (inst : core.alloc.AllocatorClone alloc.alloc.Global)
    (s : alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :
    ∃ it : alloc.collections.btree.set.Iter T,
      alloc.collections.btree.set.BTreeSet.iter inst s = Result.ok it ∧ it.elems = s.elems :=
  ⟨_, rfl, rfl⟩

/-- The spec of `_remap_position_state_paths`. -/
theorem remap_position_state_paths_spec (f : MTStateVec → Std.U32) (pos : Std.I64)
    (combos : alloc.collections.btree.set.BTreeSet MTStateVec alloc.alloc.Global)
    (r : Remap) (prod : automata.terms_multitape.MultiTapeProduct)
    (hvalid : ∀ sp ∈ combos.elems,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp) =
        Result.ok (core.result.Result.Ok (f sp)))
    (hbnd : combos.elems.length ≤ Std.Usize.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths
        pos combos r prod)
      (fun res => ∃ v : alloc.vec.Vec Term,
        res = core.result.Result.Ok v ∧ v.val = addTerms pos f [] combos.elems) := by
  obtain ⟨iter, hiter, hiter'⟩ :=
    btreeSet_iter_eq' alloc.alloc.Global.Insts.CoreAllocAllocatorClone combos
  simp only [automata.multi_tape_builder.MultiTapeBuilder._remap_position_state_paths]
  rw [hiter]
  simp only [Aeneas.Std.bind_ok]
  refine Std.WP.dspec_mono
    (remap_position_state_paths_loop_spec_aux f pos r prod iter (by rw [hiter']; exact hvalid)
      (alloc.vec.Vec.new Term) [] (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val])
      (by rw [hiter']; simp_all)) ?_
  intro res hres
  obtain ⟨v, hv, hval⟩ := hres
  exact ⟨v, hv, by rw [hval, hiter']⟩

end AutomataBuilder.RemapPositionStatePathsSpecs
