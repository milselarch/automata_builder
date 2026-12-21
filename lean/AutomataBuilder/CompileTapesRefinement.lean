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
import AutomataBuilder.RemapTermsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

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

* **`ComboStepTotal` + `ComboStep`** (below) — one `_transition_for_combo` step.  These are *the*
  remaining code facts about the transitions: the trie advance, the representability index,
  `add_transition`;
* **`loop3_rules_spec`** (proved here) — `loop3` is the fold of `app` over the combos;
* the fold over the products (in `compile_tapes`/`build_overlaps_fsm`, not in this function) —
  mechanical, over the already-iterated product list.

### Why the first statement of `ComboStep` (`85a3795`) was unsound

It quantified over *all* `g, u` and asserted that `_transition_for_combo` returns `Result.ok`
*and appends `app`*.  Three things in the generated code contradict that:

1. it has error branches — `remap_single_tape_terms`, `_apply_matching_product_writes`,
   `remap`, and `add_transition` itself can all return `Err` (the function then reports
   `Err e` and *leaves the group unchanged*);
2. it reports `Ok ()` **without appending anything** when `is_representable` is false — the
   combo is pushed onto `unrepresentable_products` instead (the caller turns that into a
   `CompileTapesError`/`all_unrepresentable_products`);
3. `add_transition` reports `Ok false` **without appending** when the terms are already a key
   of `transitions_map` with the same output state (its deduplication), and `Err` when the key
   exists with a *different* output state.

So the residue is split into *two* facts, both true of the code:

* **`ComboStepTotal`** — the step terminates with a *value* (every branch of the function ends
  in `Result.ok`, so this is the "no `fail`/`div`" statement; it is what the leaf specs of
  `remap_single_tape_terms`, `_apply_matching_product_writes`, `rev_lookup`/`remap` and
  `add_transition` provide);
* **`ComboStep`** — *given* that value `(res, g', u')`: the index map stays consistent with the
  transition list (`MapWF`, below), **on success the *rules* of the group grow exactly by the
  rules of `app` of the combo**, and **on failure the group is unchanged**.

`app` is the list of transitions the step contributes *for that combo*: the single transition
the step computes, or `[]` for the two silent cases (unrepresentable, duplicate).  Keeping `app`
a parameter of the residue is deliberate: *which* branch is taken is exactly what the proof of
`ComboStep` establishes from the leaf specs, and `app` names the answer without pretending the
branches do not exist.

The statement is at the level of `groupRules` (membership, not list order) because the code's
`transitions_map` deduplicates: a rule skipped as a duplicate is *already* in the group, which is
exactly what membership-level statements are insensitive to.  Every statement downstream
(`ProductFill`, `TransitionsLoopsFill`) is a membership statement, so this is the exact strength
needed.
-/

abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term

/-- `toSRule` composed with the abstraction, at the level of the group's own transition list. -/
def toSRuleA (ρ : Remap) (t : ATr) : Option SRule := toSRule ρ (toTransition t)

/-- **What a compiled transition's rule says about its output.**  `toSRule` resolves the output
*id* through `revLookup`, so a rule produced by `toSRuleA` from a transition with output state `u`
reads that id back as `R.out`: `revLookup ρ u = some R.out`.  This is the bridge from "the group
holds `toSRuleA ρ ⟨…, u, …⟩`" to a statement about `u` — the shape in which
`EmitsRuleOf`/`ruleFor` talk about the output path, and what lets the code's `remap` equation
(`RemapHrefSpecs.href_of_app_mem`) be read off a group rule rather than assumed. -/
theorem revLookup_of_toSRuleA {ρ : Remap} {t : ATr} {R : SRule}
    (h : toSRuleA ρ t = some R) : revLookup ρ t.output_state.val = some R.out := by
  unfold toSRuleA toSRule at h
  cases hts : toSTerms ρ (toTransition t).terms with
  | none => rw [hts] at h; exact absurd h (by simp)
  | some terms =>
    rw [hts] at h
    cases hr : revLookup ρ (toTransition t).output with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some out =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]
      exact hr

-- NB: the step *from* this to the transition's own output **id** (`hout` of
-- `CompileTapesComboMatch.emitsRuleOf_of_shape`, `u.val = idOf ρ p`) is not free: `revLookup` is
-- `getAt ρ (u - 1)` and `idOf` is `remap`'s first-occurrence scan, so they agree only when `ρ`
-- stores each path once (`ρ.Nodup`; the code guarantees it by inserting a fresh id per path, the
-- model side is `RemapCovers`).  With that, `R.out = p` gives `u.val = idOf ρ p` by
-- `getAt`/`findIdx` agreement on a duplicate-free list.

/-- The group's index map is consistent with its transition list: every entry points at the
transition it indexes, and that transition's input terms are the entry's key.  This is the
invariant that makes `add_transition`'s deduplication branch sound: an entry found by key
lookup has a transition whose terms are that key. -/
def MapWF (g : Group) : Prop :=
  ∀ (k : TermVec) (v : Std.Usize), (k, v) ∈ g.transitions_map.entries →
    ∃ t : ATr, g.transitions.val[v.val]? = some t ∧ t.input_terms.val = k.val

abbrev MTPT := automata.multi_tape_product_trie.MultiTapeProductTrie

/-- The one non-structural recursion on the combo step's path: the trie's
`load_matching_products` returns a value for every product.  (This is
`ProductWritesSpecs.LoadProductsTotal`; it lives here so that `ComboStepTotal` can state its own
hypothesis without a module cycle.)

It is a **theorem** since session 96, from the model's `Arc::deref` totality:
`LoadProductsTotalSpecs.loadProductsTotal` (a separate module, so that the two definitions of this
statement stay as they are). -/
def LoadProductsTotal (pre : MTPT) : Prop :=
  ∀ (product : MTP),
    ∃ mps, automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      pre product = Result.ok mps

/-- The intermediate vector of `remap_single_tape_terms` fits: the concatenation of the
remapped products' terms does not exceed a `Vec`'s capacity.  This is the one capacity bound
of the combo step that cannot be read off a `Slice` (the merge's length is the *sum* of the
state-path lengths), so it is carried as a hypothesis, exactly like the two `Vec::push`
bounds below. -/
def RemapTermsBounded (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (terms : TermSlice) : Prop :=
  ∀ ps, AutomataBuilder.RemapTermsSpecs.remapTermsRes r terms.val = .Ok ps →
    (AutomataBuilder.RemapTermsSpecs.mergeTerms ps).length ≤ Std.Usize.max

/-- The matching-writes step of a combo succeeds **and adds nothing** to the write map.

`_apply_matching_product_writes`'s *value* is the one leaf of the combo step that is still a
residue (the trie), and it decides both whether the step emits anything at all *and* which
output state the emitted transition gets: the code reassigns the input state path through the
write map the trie step returns (`current_product_writes1`), and `ComboAppSpecs.app` can only
name that state when the map is the one the step was handed.  So the residue has two halves:

* no conflicting write (`res = Ok ()`), and
* the matching products' writes are already the product's own writes (`cpw = pw`) — the
  *coherence* of the trie: a preexisting product that matches this combination must write what
  this product writes.  This is the same fact the model needs: the model's
  `transitionOf` applies `P.writes` only.

It is stated over any product whose fields are the ones `remap_single_tape_terms` produced, so
that no `Vec` capacity proof has to be invented at this level.

Session 98: this *value* form is no longer what the top-level statements carry.  The value was
proved from the trie's contents (`ProductWritesSpecs` §7–§10:
`apply_matching_product_writes_value`), so the endpoints state
`ComboStepTotalSpecs.MatchingWritesCovered` — which products the load returns and what `pwm` binds
for them — and derive `WritesOk` from it
(`ComboStepTotalSpecs.writesOk_of_matchingWritesCovered`).  This definition stays as the
intermediate form `ComboStep` and `CompileTapesCombos` are stated with. -/
def WritesOk (pre : MTPT) (pwm : automata.product_writes_map.ProductWritesMap)
    (self : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (ts : TermSlice) : Prop :=
  ∀ (ps : List MTP) (val : MTP),
    AutomataBuilder.RemapTermsSpecs.remapTermsRes self ts.val = .Ok ps →
    val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps →
    val._optimized = AutomataBuilder.RemapTermsSpecs.mergeOpt ps →
    val._annotation = "" →
    ∀ (res : core.result.Result Unit CTErr)
      (cpw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global),
      automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
          pre pwm val pw = Result.ok (res, cpw) →
        res = core.result.Result.Ok () ∧ cpw = pw

/-- **Residue 1b (i): the combo step terminates with a value.**

Unlike the first version of this statement, it carries the three hypotheses the code really
needs -- and *must* carry, because two of the operations on this path are partial:

* `MapWF g` -- the group's index map is consistent with its transition list, so the
  `Vec::index` on the deduplication branch of `add_transition` is in bounds
  (`Vec::index` fails with `arrayOutOfBounds`);
* `g`'s transition vector is not full, so `add_transition`'s `Vec::push` succeeds
  (`maximumSizeExceeded`);
* `u`'s vector is not full, so the `unrepresentable_products.push` succeeds.

The conclusion also records the *growth* of the two vectors (at most one element each), which
is what lets `loop3_rules_spec` carry the capacity bound through the fold. -/
def ComboStepTotal
    (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (rep : automata.multi_tape_builder.RepresentabilityIndex)
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global) : Prop :=
  LoadProductsTotal pre →
  ∀ (ts : TermSlice) (g : Group) (u : alloc.vec.Vec MTP),
    MapWF g →
    g.transitions.val.length + 1 ≤ Std.Usize.max →
    u.val.length + 1 ≤ Std.Usize.max →
    RemapTermsBounded r ts →
    ∃ (res : core.result.Result Unit CTErr) (g' : Group) (u' : alloc.vec.Vec MTP),
      automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo r rep pre pwm g u pw
          ts { _terms := v, _optimized := b, _annotation := s }
        = Result.ok (res, g', u') ∧
      g'.transitions.val.length ≤ g.transitions.val.length + 1 ∧
      u'.val.length ≤ u.val.length + 1

/-- **Residue 1b (ii): what the combo step does to the group**, sound form.

The hypotheses are exactly the ones `ComboStepTotal` carries for the same branch tree (the trie
totality `LoadProductsTotal`, the two `Vec::push` capacities, the merge capacity), except that
the *writes* leaf is replaced by `WritesOk` -- which is a statement about the same call, but with
its value pinned (`ComboStepTotal` only needs its totality). -/
def ComboStep
    (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (rep : automata.multi_tape_builder.RepresentabilityIndex)
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (app : TermSlice → List ATr) (ρ : Remap) : Prop :=
  LoadProductsTotal pre →
  ∀ (ts : TermSlice) (g : Group) (u : alloc.vec.Vec MTP)
    (res : core.result.Result Unit CTErr) (g' : Group) (u' : alloc.vec.Vec MTP),
    MapWF g →
    g.transitions.val.length + 1 ≤ Std.Usize.max →
    u.val.length + 1 ≤ Std.Usize.max →
    WritesOk pre pwm r pw ts →
    RemapTermsBounded r ts →
    automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo r rep pre pwm g u pw
        ts { _terms := v, _optimized := b, _annotation := s }
      = Result.ok (res, g', u') →
    MapWF g' ∧
    (res = core.result.Result.Ok () →
      ∀ R : SRule, R ∈ groupRules ρ g' ↔
        R ∈ groupRules ρ g ∨ R ∈ (app ts).filterMap (toSRuleA ρ)) ∧
    (res ≠ core.result.Result.Ok () → g' = g)

/-- **The combo's write table is a binding of the product writes map.**

`WritesOk` pins the *value* of the matching-writes step (`cpw = pw`) but says nothing about where
`pw` came from: it is the value `build_transitions_for_product` read out of the map
(`ProductWritesMap::get product_writes_map source_multi_tape_product`) *before* it computed the
combos.  This is that provenance, in the form the whitelist needs it: the combo's write table is
one of the map's bindings, so every entry-level statement about the map (`WhitelistContentSpecs`'
`writesWhitelisted_build_global_state_path_remap`, which quantifies over the map's bindings)
applies to it.

The `get` -> `entries` half is a theorem about the container
(`ProductWritesSpecs.mem_entries_of_get`, `writesBound_of_get`); what remains is the caller's own
equation (that `pw` is the value its `get` returned), which is what this proposition records. -/
def WritesBound (pwm : automata.product_writes_map.ProductWritesMap)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global) : Prop :=
  ∃ k : MTP, (k, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries

theorem groupRules_eq_filterMap (ρ : Remap) (g : Group) :
    groupRules ρ g = g.transitions.val.filterMap (toSRuleA ρ) := by
  simp only [groupRules, groupTransitions, List.filterMap_map]
  rfl

/-- **`loop3` is the fold of the per-combo step.**  The loop walks the combos and calls the step
once per combo (skipping every step after the first failure, which it records in `failure`).
Hence: if no failure was recorded, the group's rules are the rules it started with plus the
`app` rules of the combos it walked; and a recorded failure stays recorded. -/
theorem loop3_rules_spec
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    {pwm : automata.product_writes_map.ProductWritesMap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {app : TermSlice → List ATr} {ρ : Remap}
    (htrie : LoadProductsTotal pre)
    (htot : ComboStepTotal r rep pre pwm v b s pw)
    (hstep : ComboStep r rep pre pwm v b s pw app ρ) :
    ∀ (l : List TermVec) (iter : alloc.vec.into_iter.IntoIter TermVec),
      iter.val = l →
      (∀ ts ∈ l, RemapTermsBounded r (alloc.vec.Vec.deref ts)) →
      (∀ ts ∈ l, WritesOk pre pwm r pw (alloc.vec.Vec.deref ts)) →
      ∀ (g : Group) (u : alloc.vec.Vec MTP) (failure : Option CTErr),
        MapWF g →
        g.transitions.val.length + l.length ≤ Std.Usize.max →
        u.val.length + l.length ≤ Std.Usize.max →
        ∃ (g' : Group) (u' : alloc.vec.Vec MTP) (failure' : Option CTErr),
          automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
              iter r pre pwm rep v b s g pw u failure
            = Result.ok (g', u', failure') ∧
          MapWF g' ∧
          g'.transitions.val.length ≤ g.transitions.val.length + l.length ∧
          u'.val.length ≤ u.val.length + l.length ∧
          (failure = none → failure' = none →
            ∀ R : SRule, R ∈ groupRules ρ g' ↔
              R ∈ groupRules ρ g ∨
                ∃ ts ∈ l, R ∈ (app (alloc.vec.Vec.deref ts)).filterMap (toSRuleA ρ)) ∧
          (∀ e : CTErr, failure = some e → failure' = some e) := by
  intro l
  induction l with
  | nil =>
    intro iter h hrm hrw g u failure hwf hg hu
    have hnext := AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter h
    refine ⟨g, u, failure, ?_, hwf, ?_, ?_, ?_, ?_⟩
    · rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3.eq_1,
        hnext]
      simp
    · simp
    · simp
    · intro _ _ R
      simp
    · intro e he
      exact he
  | cons ts rest ih =>
    intro iter h hrm hrw g u failure hwf hg hu
    obtain ⟨iter', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter ts rest h
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3.eq_1,
      hnext]
    have hg' : g.transitions.val.length + (rest.length + 1) ≤ Std.Usize.max := by
      simpa using hg
    have hu' : u.val.length + (rest.length + 1) ≤ Std.Usize.max := by
      simpa using hu
    cases failure with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      obtain ⟨r1, g1, u1, hres, hg1, hu1⟩ :=
        htot htrie (alloc.vec.Vec.deref ts) g u hwf (by omega) (by omega)
          (hrm ts (List.mem_cons_self ..))
      have hwf1 := (hstep htrie (alloc.vec.Vec.deref ts) g u r1 g1 u1 hwf
        (by omega) (by omega)
        (hrw ts (List.mem_cons_self ..)) (hrm ts (List.mem_cons_self ..)) hres).1
      have hg1' : g1.transitions.val.length + rest.length ≤ Std.Usize.max := by omega
      have hu1' : u1.val.length + rest.length ≤ Std.Usize.max := by omega
      simp only [hres, Aeneas.Std.bind_ok, uncurry_apply_pair]
      cases r1 with
      | Ok u0 =>
        obtain ⟨g2, u2, f2, hloop, hwf2, hg2, hu2, himp, hsome⟩ :=
          ih iter' hval
            (fun ts' hts' => hrm ts' (List.mem_cons_of_mem _ hts'))
          (fun ts' hts' => hrw ts' (List.mem_cons_of_mem _ hts'))
            g1 u1 none hwf1 hg1' hu1'
        refine ⟨g2, u2, f2, hloop, hwf2, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · intro _ hf R
          have hstep' := (hstep htrie (alloc.vec.Vec.deref ts) g u (core.result.Result.Ok u0) g1 u1
            hwf (by omega) (by omega)
            (hrw ts (List.mem_cons_self ..)) (hrm ts (List.mem_cons_self ..)) hres).2.1 rfl R
          have hrec := himp rfl hf R
          have hD : (∃ t ∈ ts :: rest,
              R ∈ List.filterMap (toSRuleA ρ) (app (alloc.vec.Vec.deref t))) ↔
              R ∈ List.filterMap (toSRuleA ρ) (app (alloc.vec.Vec.deref ts)) ∨
                ∃ t ∈ rest, R ∈ List.filterMap (toSRuleA ρ) (app (alloc.vec.Vec.deref t)) := by
            constructor
            · rintro ⟨t, ht, hp⟩
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inl hp
              · exact Or.inr ⟨t, ht', hp⟩
            · rintro (hp | ⟨t, ht, hp⟩)
              · exact ⟨ts, List.mem_cons_self, hp⟩
              · exact ⟨t, List.mem_cons_of_mem _ ht, hp⟩
          rw [hrec, hstep', hD]
          tauto
        · intro e he
          simp at he
      | Err err =>
        obtain ⟨g2, u2, f2, hloop, hwf2, hg2, hu2, himp, hsome⟩ :=
          ih iter' hval
            (fun ts' hts' => hrm ts' (List.mem_cons_of_mem _ hts'))
          (fun ts' hts' => hrw ts' (List.mem_cons_of_mem _ hts'))
            g1 u1 (some err) hwf1 hg1' hu1'
        have hf2 : f2 = some err := hsome err rfl
        refine ⟨g2, u2, f2, hloop, hwf2, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · intro _ hf R
          rw [hf2] at hf
          exact absurd hf (by simp)
        · intro e he
          simp at he
    | some e0 =>
      have hne : core.option.Option.is_none (some e0) ≠ true := by
        simp only [core.option.Option.is_none, Option.isNone_some]
        exact Bool.false_ne_true
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [if_neg hne]
      obtain ⟨g2, u2, f2, hloop, hwf2, hg2, hu2, himp, hsome⟩ :=
        ih iter' hval
          (fun ts' hts' => hrm ts' (List.mem_cons_of_mem _ hts'))
          (fun ts' hts' => hrw ts' (List.mem_cons_of_mem _ hts'))
          g u (some e0) hwf (by omega) (by omega)
      refine ⟨g2, u2, f2, hloop, hwf2, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · intro hf R
        simp at hf
      · intro e he
        exact hsome e he

end AutomataBuilder.CompileTapesRefinement
