/-
The code-level residue of claim 2, isolated (route B).

`SingleTapeCompilationModelCode` reduces the whole claim to *two* predicates over code-level
data: `CompiledRulesMatch` (the transitions the compiler emits are the table of the products)
and `LookupRefines` (the single-tape automaton's lookup is that table's lookup).  Both are
stated over an abstract `List Transition` / `Pick`, so closing them needs

1. an **abstraction function** from the compiler's own containers (`AutomataTransitionsGroup`)
   to the abstract list of transitions, and
2. for each predicate, **one** precisely-stated fact about a generated `def`:
   the *transitions loops* (`build_transitions_for_product` and its per-combo step
   `_transition_for_combo`) and the *lookup* (`seek_trie_match` over `product_writes_trie`).

This module supplies (1) and shows that (2) is *enough*: it proves that the loop fact
(`TransitionsLoopsFill`, one `∀ R ↔ ∃ pa ∈ iteratedPairs, …`) gives `CompiledRulesMatch`, hence
`EmitsTableOf`, hence — by the already-proved `compiled_automaton_correct` — the end-to-end
simulation theorem.  So after this module the residue of claim 2 is exactly:

| # | residue | generated code | module where the rest is proved |
|---|---|---|---|
| 1 | `TransitionsLoopsFill` (below) | `build_transitions_for_product`'s loops, `_transition_for_combo` | glue proved here; the loop proof is `BuildTransitionsLoop0/1/2Specs` + `_transition_for_combo` (open) |
| 2 | `LookupRefines` for the code's lookup | `SingleTapeAutomata::seek_trie_match` / `_get_priority` | `PrioritySpecs` (leaf done), trie model (open) |
| 3 | `Covers`/`SameWritesOn` for the model run | — (model-side, from the whitelist) | `SingleTapeCompilationCoverage` (`run_commutes_of_coarseWhitelist`) |

The point of the abstraction `toTransition`: the emitted `AutomataTransition` carries only the
*single-tape* input terms (`{position, state}`), i.e. no tape number — `toSRule` never reads it
(it only resolves the state-path ids) — so the abstract `Transition`'s `tape` slot is filled
with `0` and every statement below goes through `toSRule`, which is insensitive to it.
-/
import AutomataBuilder.SingleTapeCompilationModelCode
import AutomataBuilder.CompileTapesBridge

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation

-- NB: importing `AutomataBuilder.Funs` (needed here for the generated
-- `AutomataTransitionsGroup`) makes the token `as` unavailable as a binder name -- one of the
-- Aeneas namespaces declares it -- so the assignment list is called `asg` in this file (the
-- model modules, which are `Funs`-free, spell it `as`).

namespace AutomataBuilder.CompileTapesRefinement

/-! ## §1 The abstraction: the compiler's transitions as abstract transitions -/

/-- An emitted `AutomataTransition` (`input_terms : Vec Term`, `output_state : U32`) as an
abstract `Transition`.  The tape slot of a term is `0`: the code's single-tape term has none,
and `toSRule` does not read it. -/
def toTransition (t : automata.rule_generator.AutomataTransition) : Transition :=
  { terms := t.input_terms.val.map (fun tm => (tm.position.val, (0, tm.state.val))),
    output := t.output_state.val }

/-- The transitions a compiled group holds, in insertion order. -/
def groupTransitions (g : automata.rule_generator.AutomataTransitionsGroup) : List Transition :=
  g.transitions.val.map toTransition

/-- The rules of the compiled group, as the abstract table sees them. -/
def groupRules (r : Remap) (g : automata.rule_generator.AutomataTransitionsGroup) : List SRule :=
  (groupTransitions g).filterMap (toSRule r)

/-! ## §2 Residue 1, stated once

`build_transitions_for_product` iterates the products and, for each, the whitelisted
assignments; `_transition_for_combo` performs one insertion (the trie advance, the
representability check, the `add_transition` call).  The residue says: the rules that end up in
the group are exactly `ruleFor` of the (product, assignment) pairs `iteratedPairs` keeps.

This is the *only* fact about the transitions code that claim 2 needs; everything below is glue,
and everything about the *iteration* (that the loops enumerate `products × as`) is already
proved (`mem_iteratedPairs`, `loopsFillTable_of_iterated`). -/
def TransitionsLoopsFill (r : Remap) (tapes : TapeOrder) (products : List MProduct)
    (asg : Assignments) (g : automata.rule_generator.AutomataTransitionsGroup) : Prop :=
  ∀ R : SRule, R ∈ groupRules r g ↔
    ∃ pa : MProduct × (Pos → StatePath),
      pa ∈ iteratedPairs tapes products asg ∧ ruleFor tapes pa.1 pa.2 = some R

/-! ## §3 The glue: residue 1 gives `CompiledRulesMatch` -/

/-- **`TransitionsLoopsFill` gives `CompiledRulesMatch`.** -/
theorem compiledRulesMatch_of_transitionsLoopsFill {r : Remap} {tapes : TapeOrder}
    {products : List MProduct} {asg : Assignments}
    {g : automata.rule_generator.AutomataTransitionsGroup}
    (h : TransitionsLoopsFill r tapes products asg g) :
    CompiledRulesMatch r (groupTransitions g) tapes products asg := by
  intro R
  have h1 := (loopsFillTable_of_iterated tapes h).1 R
  simp only [groupRules] at h1 ⊢
  rw [h1, mem_emitProducts]
  simp

/-- **`TransitionsLoopsFill` gives `EmitsTableOf`** for the group's translated rules — i.e.
the `§5` obligation of `SingleTapeCompilation` is discharged by the one loop fact. -/
theorem emitsTableOf_of_transitionsLoopsFill {r : Remap} {tapes : TapeOrder}
    {products : List MProduct} {asg : Assignments}
    {g : automata.rule_generator.AutomataTransitionsGroup}
    (h : TransitionsLoopsFill r tapes products asg g) :
    EmitsTableOf tapes asg products (groupRules r g) :=
  emitsTableOf_of_compiledRules (compiledRulesMatch_of_transitionsLoopsFill h)

/-! ## §4 Residue 2: the lookup

The lookup of the emitted automaton is `seek_trie_match` over `product_writes_trie`, read at
the tape positions the input terms mention.  Stated against the model's `Pick`
(`SingleTapeConfig → Pos → Option SRule`), the residue is the already-named `LookupRefines`;
what is missing is only the *abstraction* `SingleTapeConfig →` the automaton's tape, which is
the same encoding both sides already use (`encode`).  Writing `lookupOf` for it:

```
lookupOf (aut : automata.single_tape_automata.SingleTapeAutomata) : Pick
```

the residue is `LookupRefines (lookupOf aut) tapes asg products`.  (Not defined here: it needs
`BidirectionalTape` ↔ `SingleTapeConfig` field by field, which is the `C2` modelling step.)

`LookupRefines (pickRule …)` holds by `rfl` (`lookupRefines_pickRule`), so nothing about the
*model* lookup is assumed. -/

/-! ## §5 The end-to-end statement, with the two code-level residues as hypotheses -/

/-- **The compiled single-tape automaton simulates the multi-tape automaton**, from
`LookupRefines` for the code's own lookup.  All the mathematics — the step commutation, the
table construction, the whitelist coverage, the remap round trip — is proved elsewhere.

Note what is *not* assumed: `TransitionsLoopsFill`.  As recorded in
`SingleTapeCompilationModelCode` §3, the equality of runs does not need the emitted rules to
*be* the table (the lookup is what drives the run); residue 1 is what makes
`EmitsTableOf`/`emittedRules` true, and that is `emitsTableOf_of_transitionsLoopsFill` /
`emittedRules_of_compiledRules` above. -/
theorem compiled_automaton_correct_of_lookup
    (tapes : TapeOrder) (hnodup : tapes.Nodup) (products : List MProduct)
    (asg : Assignments) (lookup : Pick)
    (hpick : LookupRefines lookup tapes asg products)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (inRange : Pos → Prop) [DecidablePred inRange] (C₀ : MultiTapeConfig) (n : Nat)
    (hcov : ∀ k, k < n → CoversAt tapes products asg (runMT products inRange k C₀))
    (hcov0 : ∀ k, k < n → Covers0At tapes asg (runMT products inRange k C₀))
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST lookup inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) :=
  compiled_transitions_correct tapes hnodup products asg lookup hpick htapes hzero
    inRange C₀ n hcov hcov0 hsame

/-- The same with the lookup instantiated to the model's `pickRule` (`lookupRefines_pickRule`),
so this statement has **no code-level hypothesis at all** — it is the claim-2 end-to-end
theorem for a lookup that computes `pickRule`. -/
theorem compiled_automaton_correct_of_pickRule
    (tapes : TapeOrder) (hnodup : tapes.Nodup) (products : List MProduct) (asg : Assignments)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (inRange : Pos → Prop) [DecidablePred inRange] (C₀ : MultiTapeConfig) (n : Nat)
    (hcov : ∀ k, k < n → CoversAt tapes products asg (runMT products inRange k C₀))
    (hcov0 : ∀ k, k < n → Covers0At tapes asg (runMT products inRange k C₀))
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST (pickRule tapes asg products) inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) :=
  compiled_automaton_correct tapes hnodup products asg htapes hzero inRange C₀ n hcov hcov0 hsame

end AutomataBuilder.CompileTapesRefinement
