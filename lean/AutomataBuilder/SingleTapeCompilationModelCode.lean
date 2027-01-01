/-
The implementation-level connection: from the compiled transitions to behaviour.

Everything up to here is proved over models: the emitted table
(`emittedTable`), its lookup (`pickRule`), and the two step functions (`mtStep`,
`stStep`). This module closes the last gap that can be closed without unfolding the
generated `def`s, by

* `§1` proving that the two step functions only depend on their inputs
  (`stStep_congr`, `runST_congr`) - so a step function that *agrees with* the model
  lookup at every configuration gives the same run;
* `§2` stating the two remaining code-level facts as predicates
  (`CompiledRulesMatch`: the transitions `build_transitions_for_product` emits,
  translated through the state-path remap (`toSRule`), are exactly the table of the
  products; `LookupRefines`: the trie/`_get_priority` lookup is `pickRule`);
* `§3` the end-to-end theorem: the run of the single-tape automaton driven by the
  *compiled transitions* is the encoding of the multi-tape run - from the proved
  chain plus those two predicates.

The residual predicates are `Prop`s, not `sorry`s: they say precisely what a
function-refinement / Aeneas loop proof over the generated code has to establish,
and nothing else is missing.
-/

import AutomataBuilder.SingleTapeCompilationEmit
import AutomataBuilder.SingleTapeCompilationRemap

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 The step functions only depend on their inputs -/

/-- `stStep` is a function of the lookup. -/
theorem stStep_congr {pick₁ pick₂ : Pick} (h : ∀ (S : SingleTapeConfig) (p : Pos),
    pick₁ S p = pick₂ S p) (S : SingleTapeConfig) (inRange : Pos → Prop)
    [DecidablePred inRange] :
    stStep pick₁ S inRange = stStep pick₂ S inRange := by
  funext p
  simp only [stStep]
  split
  · rw [h]
  · rfl

/-- `runST` is a function of the lookup. -/
theorem runST_congr {pick₁ pick₂ : Pick} (h : ∀ (S : SingleTapeConfig) (p : Pos),
    pick₁ S p = pick₂ S p) (inRange : Pos → Prop) [DecidablePred inRange] :
    ∀ (n : Nat) (S : SingleTapeConfig), runST pick₁ inRange n S = runST pick₂ inRange n S := by
  intro n
  induction n with
  | zero => intro S; rfl
  | succ k ih =>
    intro S
    simp only [runST]
    rw [ih, stStep_congr h]

/-! ## §2 The two code-level facts -/

/-- **(C1) The compiled transitions are the table.** The transitions that
`build_transitions_for_product` inserts (`filledTransitions`, in the order of the
map iteration), translated through the state-path remap, are exactly the rules of
`tableOfAssignments` - i.e. one rule per (product, whitelisted assignment) pair, and
nothing else. -/
def CompiledRulesMatch (r : Remap) (filledTransitions : List Transition)
    (tapes : TapeOrder) (products : List MProduct) (as : Assignments) : Prop :=
  ∀ R, R ∈ filledTransitions.filterMap (toSRule r) ↔
    R ∈ tableOfAssignments tapes as products

/-- **(C2) The lookup is the table lookup.** The transition trie (or whatever
`seek_trie_match` uses) returns, at `(S, p)`, the rule that `pickRule` returns:
a matching product rule if one matches (highest priority), else the neutral rule of
the path at offset `0`. -/
def LookupRefines (lookup : Pick) (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) : Prop :=
  ∀ (S : SingleTapeConfig) (p : Pos), lookup S p = pickRule tapes as products S p

/-- **(C1) gives `EmitsTableOf`** for the translated transitions. -/
theorem emitsTableOf_of_compiledRules {r : Remap} {filledTransitions : List Transition}
    {tapes : TapeOrder} {products : List MProduct} {as : Assignments}
    (h : CompiledRulesMatch r filledTransitions tapes products as) :
    EmitsTableOf tapes as products (filledTransitions.filterMap (toSRule r)) := h

/-- **(C1) gives the full emitted table** (product rules plus the neutral rules
that `build_self_writes_map` inserts). -/
theorem emittedRules_of_compiledRules {r : Remap} {filledTransitions : List Transition}
    {tapes : TapeOrder} {products : List MProduct} {as : Assignments}
    {filledSelfWrites : List SRule}
    (h : CompiledRulesMatch r filledTransitions tapes products as)
    (hself : ∀ R, R ∈ filledSelfWrites ↔ R ∈ emitSelfWrites as []) :
    ∀ R, R ∈ filledTransitions.filterMap (toSRule r) ++ filledSelfWrites ↔
      R ∈ emittedRules tapes as products := by
  intro R
  have h1 : R ∈ tableOfAssignments tapes as products ↔
      R ∈ emitProducts tapes products as [] := by
    rw [mem_emitProducts]
    simp
  have h2 := emittedRules_of_loops tapes products as R
  rw [List.mem_append] at h2
  rw [List.mem_append, h R, hself R, h1]
  exact h2

/-! ## §3 The end-to-end theorem -/

/-- **The compiled single-tape automaton simulates the multi-tape automaton.**

The single-tape automaton is driven by the lookup of the compiled transitions
(`lookup`, related to the model by `C2`); the conclusion is that its run is the
encoding of the multi-tape run, for any number of steps. The hypotheses are

* `C2` (`hlook`: the generated lookup is the table lookup) - the code-level fact,
  stated in Lean;
* the table/whitelist hypotheses proved by `emitted_pick_sound` and the coverage
  module: `CoversAt`/`Covers0At` (the whitelist contains the paths that occur),
  `SameWritesOn` (no conflicting writes), `htapes`/`hzero` (the products mention
  only tapes of the automaton and constrain offset `0`).

`C1` (`hfill`) is not needed for the *equality of runs* - it says that the compiled
rules are the table's rules, which is what makes the automaton above the one the
compiler emits; it is used in `emittedRules_of_compiledRules`. -/
theorem compiled_transitions_correct
    (tapes : TapeOrder) (hnodup : tapes.Nodup) (products : List MProduct)
    (as : Assignments) (lookup : Pick)
    (hlook : LookupRefines lookup tapes as products)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (inRange : Pos → Prop) [DecidablePred inRange] (C₀ : MultiTapeConfig) (n : Nat)
    (hcov : ∀ k, k < n → CoversAt tapes products as (runMT products inRange k C₀))
    (hcov0 : ∀ k, k < n → Covers0At tapes as (runMT products inRange k C₀))
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST lookup inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) := by
  rw [runST_congr hlook inRange n]
  exact run_commutes_of_table tapes hnodup products as inRange C₀ n htapes hzero hcov hcov0 hsame


/-! ## §4 The model lookup needs no hypothesis -/

/-- `pickRule` refines itself: the end-to-end theorem below therefore has **no
lookup hypothesis** (the remaining one is that the *generated* trie computes
`pickRule`, which is stated separately in `findings/container_swap_plan.md`). -/
theorem lookupRefines_pickRule (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) :
    LookupRefines (pickRule tapes as products) tapes as products := fun _ _ => rfl

/-- **The compiled automaton simulates the multi-tape automaton** - with the
lookup instantiated to the emitted table's own lookup, so the only hypotheses left
are the table/whitelist ones (coverage, no conflicting writes, offset `0`). -/
theorem compiled_automaton_correct
    (tapes : TapeOrder) (hnodup : tapes.Nodup) (products : List MProduct)
    (as : Assignments)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (inRange : Pos → Prop) [DecidablePred inRange] (C₀ : MultiTapeConfig) (n : Nat)
    (hcov : ∀ k, k < n → CoversAt tapes products as (runMT products inRange k C₀))
    (hcov0 : ∀ k, k < n → Covers0At tapes as (runMT products inRange k C₀))
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST (pickRule tapes as products) inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) :=
  compiled_transitions_correct tapes hnodup products as (pickRule tapes as products)
    (lookupRefines_pickRule tapes as products) htapes hzero inRange C₀ n hcov hcov0 hsame

/-! ## §5 `CompiledRulesMatch` from the (product, assignment) pairs -/

/-- The rule `ruleFor` builds, when the assignment is consistent with the product. -/
theorem ruleFor_of_consistent {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    (h : P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    ruleFor tapes P a =
      some { terms := ruleTermsOf P a,
             out := applyWritesToPath tapes (a 0) P.writes } := by
  simp [ruleFor, ruleTermsOf, h]

/-- **`CompiledRulesMatch` reduces to the iteration.** If the compiled transitions
are the transitions of the (product, assignment) pairs — which is what the loops of
`build_transitions_for_product` produce — and every whitelisted assignment is
consistent with its product (whitelist coverage) and reachable through the remap,
then the translated transitions are exactly the table of the products. -/
theorem compiledRulesMatch_of_transitions {tapes : TapeOrder} (r : Remap)
    {products : List MProduct} {as : Assignments}
    {pairs : List (MProduct × (Pos → StatePath))} {transitions : List Transition}
    (htrans : transitions = pairs.map (fun pa => transitionOf r tapes pa.1 pa.2))
    (hpairs : ∀ (P : MProduct) (a : Pos → StatePath), (P, a) ∈ pairs ↔ P ∈ products ∧ a ∈ as)
    (hcons : ∀ (P : MProduct) (a : Pos → StatePath), P ∈ products → a ∈ as →
      P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true)
    (hres : ∀ (P : MProduct) (a : Pos → StatePath), P ∈ products → a ∈ as →
      (∀ t ∈ P.terms, revLookup r (idOf r (a t.offset)) = some (a t.offset)) ∧
      revLookup r (idOf r (applyWritesToPath tapes (a 0) P.writes)) =
        some (applyWritesToPath tapes (a 0) P.writes)) :
    CompiledRulesMatch r transitions tapes products as := by
  intro R
  subst htrans
  constructor
  · intro hR
    simp only [List.mem_filterMap, List.mem_map] at hR
    obtain ⟨tr, htr, hsome⟩ := hR
    obtain ⟨PA, hPA, htrEq⟩ := htr
    obtain ⟨P, a⟩ := PA
    obtain ⟨hPP, haA⟩ := (hpairs P a).mp hPA
    obtain ⟨ht, ho⟩ := hres P a hPP haA
    rw [← htrEq] at hsome
    have hto := toSRule_transitionOf r tapes P a
      (resolves_offsets_of_resolves_terms ht) ho
    rw [hto] at hsome
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap]
    exact ⟨P, hPP, a, haA, ruleFor_of_consistent (hcons P a hPP haA)⟩
  · intro hR
    simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap] at hR
    obtain ⟨P, hPP, a, haA, hr⟩ := hR
    obtain ⟨ht, ho⟩ := hres P a hPP haA
    have hshape := ruleFor_of_consistent (tapes := tapes) (P := P) (a := a)
      (hcons P a hPP haA)
    rw [hshape] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    refine List.mem_filterMap.mpr
      ⟨transitionOf r tapes P a, ?_,
        toSRule_transitionOf r tapes P a (resolves_offsets_of_resolves_terms ht) ho⟩
    exact List.mem_map.mpr ⟨(P, a), (hpairs P a).mpr ⟨hPP, haA⟩, rfl⟩


/-- **`CompiledRulesMatch` from the iteration list.** The compiled transitions are
exactly the transitions of the `(product, assignment)` pairs the compiler iterates
(`iteratedPairs`), and the remap covers the paths those pairs mention; then the
translated transitions are the table of the products. Both side conditions are
*proved* elsewhere (`mem_iteratedPairs`, `resolves_of_remapCovers`), so the only
residual input is the loop equation `htrans`. -/
theorem compiledRulesMatch_of_iterated {tapes : TapeOrder} (r : Remap)
    {products : List MProduct} {as : Assignments} {transitions : List Transition}
    (htrans : transitions = (iteratedPairs tapes products as).map
      (fun pa => transitionOf r tapes pa.1 pa.2))
    (hcov : RemapCovers r tapes products as) :
    CompiledRulesMatch r transitions tapes products as := by
  intro R
  subst htrans
  constructor
  · intro hR
    simp only [List.mem_filterMap, List.mem_map] at hR
    obtain ⟨tr, htr, hsome⟩ := hR
    obtain ⟨pa, hpa, htrEq⟩ := htr
    obtain ⟨P, a⟩ := pa
    obtain ⟨hP, ha, hcons⟩ := mem_iteratedPairs.mp hpa
    obtain ⟨ht, ho⟩ := resolves_of_remapCovers hcov hP ha
    rw [← htrEq] at hsome
    have hto := toSRule_transitionOf r tapes P a
      (resolves_offsets_of_resolves_terms ht) ho
    rw [hto] at hsome
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap]
    exact ⟨P, hP, a, ha, ruleFor_of_consistent hcons⟩
  · intro hR
    simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap] at hR
    obtain ⟨P, hP, a, ha, hr⟩ := hR
    obtain ⟨ht, ho⟩ := resolves_of_remapCovers hcov hP ha
    have hshape := ruleFor_of_consistent (tapes := tapes) (P := P) (a := a)
      (consistent_of_ruleFor hr)
    rw [hshape] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    refine List.mem_filterMap.mpr
      ⟨transitionOf r tapes P a, ?_,
        toSRule_transitionOf r tapes P a (resolves_offsets_of_resolves_terms ht) ho⟩
    exact List.mem_map.mpr
      ⟨(P, a), mem_iteratedPairs.mpr ⟨hP, ha, consistent_of_ruleFor hshape⟩, rfl⟩

end AutomataBuilder.SingleTapeCompilation
