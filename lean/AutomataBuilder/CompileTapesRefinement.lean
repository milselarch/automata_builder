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
import AutomataBuilder.GetStatesForTapeSpecs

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


/-! ## §6 Residue 1 decomposed: the per-combo step, and `loop3`'s fold

`build_transitions_for_product` spawns a *fresh* group per product, computes the product's
combos (`loop0`/`loop1`/`loop2`, all specified) and then walks them with `loop3`, calling
`_transition_for_combo` once per combo.  So residue 1 decomposes into

* **`ComboStep`** (below) — one `_transition_for_combo` appends exactly the transitions `app`
  computed from the combo.  This is *the* remaining code fact about the transitions: the trie
  advance, the representability index, `add_transition`;
* **`loop3_appends_spec`** (proved here) — `loop3` is the fold of `app` over the combos, *given*
  that no step reports an error;
* the fold over the products (in `compile_tapes`/`build_overlaps_fsm`, not in this function) —
  mechanical, over the already-iterated product list.

`ComboStep` is stated with the error branch ignored: the verified pipeline's success case is
exactly "every combo step returns `Ok ()`", and the error branch makes the compiler *reject*
the product (`unrepresentable_products` / `CompileTapesError`), so it is the caller's concern.
-/

abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev CTErr := automata.multi_tape_builder.CompileTapesError

/-- **Residue 1b: one combo step.** `_transition_for_combo` always succeeds (in the success
case of the compilation) and appends exactly `app` of the combo's input terms to the group's
transition list. -/
def ComboStep
    (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (rep : automata.multi_tape_builder.RepresentabilityIndex)
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (app : Slice automata.terms.Term → List ATr) : Prop :=
  ∀ (ts : alloc.vec.Vec automata.terms.Term) (g : Group) (u : alloc.vec.Vec MTP),
    ∃ (g' : Group) (u' : alloc.vec.Vec MTP),
      automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo r rep pre pwm g u pw
          (alloc.vec.Vec.deref ts) { _terms := v, _optimized := b, _annotation := s }
        = Result.ok (core.result.Result.Ok (), g', u') ∧
      g'.transitions.val = g.transitions.val ++ app (alloc.vec.Vec.deref ts)

/-- **`loop3` is the fold of the per-combo step**: given `ComboStep`, the loop appends
`app` of every combo (in iteration order) and reports no failure. -/
theorem loop3_appends_spec
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    {pwm : automata.product_writes_map.ProductWritesMap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {app : Slice automata.terms.Term → List ATr}
    (hstep : ComboStep r rep pre pwm v b s pw app) :
    ∀ (l : List (alloc.vec.Vec automata.terms.Term))
      (iter : alloc.vec.into_iter.IntoIter (alloc.vec.Vec automata.terms.Term)),
      iter.val = l →
      ∀ (g : Group) (u : alloc.vec.Vec MTP),
        ∃ (g' : Group) (u' : alloc.vec.Vec MTP),
          automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
              iter r pre pwm rep v b s g pw u none
            = Result.ok (g', u', none) ∧
          g'.transitions.val = g.transitions.val ++
            (l.map (fun ts => app (alloc.vec.Vec.deref ts))).flatten := by
  intro l
  induction l with
  | nil =>
    intro iter h g u
    have hnext := AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter h
    refine ⟨g, u, ?_, by simp⟩
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3.eq_1,
      hnext]
    simp
  | cons ts rest ih =>
    intro iter h g u
    obtain ⟨iter', hnext, hval⟩ := AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter ts rest h
    obtain ⟨g1, u1, hstep1, happ⟩ := hstep ts g u
    obtain ⟨g2, u2, hres, htrans⟩ := ih iter' hval g1 u1
    refine ⟨g2, u2, ?_, ?_⟩
    · rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3.eq_1,
        hnext]
      simp only [core.option.Option.is_none, Option.isNone_none, if_true,
        Aeneas.Std.bind_ok, uncurry_apply_pair, hstep1]
      simp only [hres]
    · rw [htrans, happ]
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]


/-- `toSRule` composed with the abstraction, at the level of the group's own transition list. -/
def toSRuleA (ρ : Remap) (t : ATr) : Option SRule := toSRule ρ (toTransition t)

theorem groupRules_eq_filterMap (ρ : Remap) (g : Group) :
    groupRules ρ g = g.transitions.val.filterMap (toSRuleA ρ) := by
  simp only [groupRules, groupTransitions, List.filterMap_map]
  rfl

/-- **Appending transitions appends their translations.** -/
theorem groupRules_of_append {ρ : Remap} {g g' : Group} {extra : List ATr}
    (h : g'.transitions.val = g.transitions.val ++ extra) :
    groupRules ρ g' = groupRules ρ g ++ extra.filterMap (toSRuleA ρ) := by
  simp only [groupRules_eq_filterMap, h, List.filterMap_append]

/-- **The rules after `loop3`**, in the form residue 1 consumes: the rules before the loop,
plus the translations (through the *model* remap `ρ`) of the transitions the combo steps
appended.  The abstraction `MultiTapeStatePathRemap → Remap` is the parameter `ρ`: this lemma
does not care what it is, instantiating it is the caller's job. -/
theorem loop3_rules_spec
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    {pwm : automata.product_writes_map.ProductWritesMap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {app : Slice automata.terms.Term → List ATr}
    (hstep : ComboStep (r := r) rep pre pwm v b s pw app) (ρ : Remap) :
    ∀ (l : List (alloc.vec.Vec automata.terms.Term))
      (iter : alloc.vec.into_iter.IntoIter (alloc.vec.Vec automata.terms.Term)),
      iter.val = l →
      ∀ (g : Group) (u : alloc.vec.Vec MTP),
        ∃ (g' : Group) (u' : alloc.vec.Vec MTP),
          automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
              iter r pre pwm rep v b s g pw u none
            = Result.ok (g', u', none) ∧
          (groupRules ρ g' = groupRules ρ g ++
            (l.map (fun ts => app (alloc.vec.Vec.deref ts))).flatten.filterMap (toSRuleA ρ)) := by
  intro l iter h g u
  obtain ⟨g', u', hres, htrans⟩ := loop3_appends_spec hstep l iter h g u
  exact ⟨g', u', hres, groupRules_of_append htrans⟩

end AutomataBuilder.CompileTapesRefinement
