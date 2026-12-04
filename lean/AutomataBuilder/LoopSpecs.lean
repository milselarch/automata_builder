/-
Loop specifications for the `compile_tapes` pipeline: the remaining work for
"claim 2" (the *emitted* rule table, not the specified one).

The behavioural theorem (`run_commutes_of_whitelist`) is a *schema* over a whitelist
`W`; instantiating it at the whitelist the program computes needs three facts about
the generated code, and this module is where they are proved:

| # | statement | generated function |
|---|---|---|
| 1 | whitelist seeding + closure: `W_closed.holds C₀` and `W_closed.closed products inRange` | `build_overlaps_fsm`, `apply_whitelist` |
| 2 | the transitions loop inserts exactly `ruleFor`/`transitionOf` of `iteratedPairs` | `build_transitions_for_product` (+`_loop0/1`), `build_self_writes_map` |
| 3 | the lookup returns `pickRule`'s rule | `find_single_tape_rule` / the trie |

(2) is the `LoopsFillTable`/`CompiledRulesMatch` input; (1) is caveat 2; (3) is the
trie spec. `toSRule`/`toMProduct` (the data translation) and the reductions
(`loopsFillTable_of_iterated`, `compiledRulesMatch_of_iterated`) are already proved.

## How the proofs go

Aeneas turns every `for` loop into a `partial_fixpoint` recursive `def`
(`…_loop0`, `…_loop1`, …). The library's machinery for these is:

```lean
import Aeneas.Tactic.Step.DspecInduction
import Aeneas.Tactic.Step.Step
import Aeneas.Tactic.Solver.ScalarTac

theorem loop_spec (args) : Std.WP.dspec (f_loop args) (fun res => P args res) := by
  revert args
  dspec_induction f_loop      -- fixpoint induction, admissibility discharged
  intros
  simp only
  step                        -- discharges each call with its `@[step]` lemma
  …
```

`step` needs a `@[step]` (or `Spec`) lemma for every callee: the container layer
(`AutomataBuilder.ContainersAeneas`, and the `def`s now in `FunsExternal`) plus the
`@[step]` lemmas of the Aeneas library (`Vec.push_spec`, the iterator `next`s) cover
most of them; generated callees (`…::clone`, `insert_expr_position`,
`insert_overlap_path`) need their own `Spec`s first.

## Targets, in dependency order (smallest first)

1. `automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1`
   (`Slice Term` → push clones into a `Vec Term`): the pilot - it validates the
   whole pattern and needs only `IteratorSliceIter.next` + `Term`'s `Clone`.
2. `…cartesian_product_loop0_loop0_loop0` (push a clone of `combo` extended with an
   item) - the combos enumeration.
3. `…build_remap_states_loop` (insert each state path into the remap, iterating a
   `Vec` by value): the remap half of caveat 2/3.
4. `…build_transitions_for_product_loop0/loop1` + the outer loops: the transitions
   and self-writes loops - the `LoopsFillTable`/`CompiledRulesMatch` inputs.
5. `TapeOverlapsFSM::merge_loop` / `build_overlaps_fsm`'s loops: whitelist closure.
-/
import AutomataBuilder.Funs
import Aeneas.Tactic.Step.DspecInduction
import Aeneas.Tactic.Step.Step
import Aeneas.Tactic.Solver.ScalarTac

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.LoopSpecs

/-! ## The iterator view the loop specs are stated against -/

/-- The elements the slice iterator has not produced yet. -/
def remaining {T : Type _} (it : core.slice.iter.Iter T) : List T :=
  it.slice.val.drop it.i

/-! ## The pilot loop spec (stated) -/

/-- **Pilot**: `_transition_for_combo_loop1` clones every remaining term of the
slice onto the accumulator, so the result has the accumulator's length plus the
number of remaining elements. Stated here as the first loop-specification target;
the proof is the `dspec_induction` exercise described in the module header. -/
-- Proved (as `transitionForComboLoop1_length_spec`) in `LoopSpecsProof.lean`.
def transitionForComboLoop1Spec : Prop :=
  ∀ (iter : core.slice.iter.Iter automata.terms.Term)
    (acc : alloc.vec.Vec automata.terms.Term),
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo_loop1 iter acc)
      (fun res => res.val.length = acc.val.length + (remaining iter).length)

end AutomataBuilder.LoopSpecs
