/-
`AutomataTransitionsGroup.add_transition`, fresh-key case.

`add_transition` (`rule_generator.rs` 81–142) looks the input terms up in
`transitions_map`:

* `none` — fresh key: check `output_state` against `num_states`, scan the terms
  (`add_transition_loop`: every state must be `< num_states`, and — with `ban_halt_state` —
  none may be `HALT_STATE`), then append `(input_terms, index)` to the map and the
  transition to `transitions`;
* `some i` — duplicate: compare the stored transition's output state (`Ok false` and no
  change if equal, `Err` otherwise).

This module specifies the fresh branch (the duplicate branch is the one `MapWF`
in `CompileTapesRefinement` reasons about, and is not needed to state the residue).
-/
import AutomataBuilder.HashMapAssocSpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.BuildRemapStatePathsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.AddTransitionSpecs

abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev EQI := AutomataBuilder.HashMapAssocSpecs.EQI

/-- `Term::clone` is the identity, in `Result.ok` form (`Term_clone_spec` is only a `dspec`,
and `dspec div p ↔ True`, so the value cannot be extracted from it). -/
theorem term_clone_id (t : Term) :
    automata.terms.Term.Insts.CoreCloneClone.clone t = Result.ok t := by
  obtain ⟨pos, st, opt, ei, pi, ppi⟩ := t
  unfold automata.terms.Term.Insts.CoreCloneClone.clone
  simp only [automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone,
    automata.terms.ExprPosition.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneI64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneBool.clone, core.clone.impls.CloneU16.clone,
    core.clone.impls.CloneU64.clone, lift]
  cases pi <;> cases ppi <;> simp

theorem vecTerm_clone_id (v : TermVec) :
    alloc.vec.CloneVec.clone automata.terms.Term.Insts.CoreCloneClone v = Result.ok v :=
  AutomataBuilder.CloneSpecs.vec_clone_id _ term_clone_id v

/-- **`add_transition`, fresh-key case.**  With the lookup returning `none`, the output state
inside bounds, the term scan reporting no invalid state, and room for one more transition,
`add_transition` reports `Ok true`, appends the binding `(input_terms, index)` to the map and
the transition to the group's list (and leaves `num_states` alone). -/
theorem add_transition_fresh (self : Group) (input_terms : TermVec) (output_state : Std.U32)
    (ban : Bool) (annotation : String)
    (hget : std.collections.hash.map.HashMap.get EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash) EQI self.transitions_map input_terms
      = Result.ok none)
    (hguard : ¬ (UScalar.cast .Usize output_state ≥
      core.option.Option.unwrap_or self.num_states core.num.Usize.MAX))
    (hloop : automata.rule_generator.AutomataTransitionsGroup.add_transition_loop
        { slice := alloc.vec.Vec.deref input_terms, i := 0#usize } ban
        (core.option.Option.unwrap_or self.num_states core.num.Usize.MAX) none
      = Result.ok none)
    (hlen : self.transitions.val.length + 1 ≤ Std.Usize.max) :
    ∃ (g' : Group) (t : ATr),
      automata.rule_generator.AutomataTransitionsGroup.add_transition
          self input_terms output_state ban annotation
        = Result.ok (core.result.Result.Ok true, g') ∧
      t.input_terms = input_terms ∧ t.output_state = output_state ∧
      g'.num_states = self.num_states ∧
      g'.transitions_map.entries =
        self.transitions_map.entries ++ [(input_terms, alloc.vec.Vec.len self.transitions)] ∧
      g'.transitions.val = self.transitions.val ++ [t] := by
  obtain ⟨v1, hpush, hval1⟩ :=
    AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq self.transitions
      ({ input_terms := input_terms, output_state := output_state,
         annotation := annotation } : ATr) hlen
  refine ⟨{ num_states := self.num_states,
             transitions_map :=
               { entries := self.transitions_map.entries ++
                   [(input_terms, alloc.vec.Vec.len self.transitions)] },
             transitions := v1 },
          ⟨input_terms, output_state, annotation⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold automata.rule_generator.AutomataTransitionsGroup.add_transition
    rw [show SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
        alloc.alloc.Global input_terms
        = Result.ok { slice := alloc.vec.Vec.deref input_terms, i := 0#usize } from rfl]
    simp only [hget, Aeneas.Std.bind_ok, lift]
    rw [if_neg hguard]
    simp only [Aeneas.Std.bind_ok, hloop, vecTerm_clone_id,
      AutomataBuilder.HashMapAssocSpecs.hashMap_get_none_insert self.transitions_map input_terms
        (alloc.vec.Vec.len self.transitions) hget, uncurry_apply_pair, hpush]
  · exact hval1

end AutomataBuilder.AddTransitionSpecs
