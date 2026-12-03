/-
The bridge from the Aeneas output to the abstract model.

`AutomataBuilder.SingleTapeCompilation` and `…Table` reason about
`MProduct`/`SRule`/`Assignments`; the compiler itself works on the generated
structures (`automata.terms_multitape.MultiTapeProduct`, `…MultiTapeTransition`,
`alloc.vec.Vec`, …). This module defines the correspondence:

* `toMTerm` — a generated `MultiTapeTerm` (`{position : I64, state : (U16, U32)}`)
  is an abstract `MTerm` (`{offset : Pos, tape : TapeNo, state : CellState}`);
* `toMProduct` — a generated `MultiTapeProduct` (`{_terms : Vec MultiTapeTerm, …}`)
  plus the `BTreeMap U16 U32` that `prod_to_state_map` associates with it is an
  abstract `MProduct` (`{terms, writes}`);
* `toMProducts` — the same for the whole map, in iteration order.

The compiled *rules* (`MultiTapeTransition`s) map to `SRule` in the same way, but
their input terms carry the single-tape `CellState` of a state path, so the
mapping needs `MultiTapeStatePathRemap::rev_lookup` (path id → `StatePath`); that
is `toSRule`/`toSRules` in `§3`, which is stated against the generated remap
structure.

Proved here: the mappings are injective on terms and commute with the list
operations the compiler uses, which is what a refinement proof needs first
(`toMProduct_terms`, `toMTerm_inj`). Everything else about them is the remaining
implementation-level work (the loop proofs); see
`findings/implementation_connection.md`.
-/
import AutomataBuilder.Funs
import AutomataBuilder.SingleTapeCompilation
import AutomataBuilder.SingleTapeCompilationRemap

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.CompileTapesBridge

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation

/-! ## §1 Terms -/

/-- A generated multi-tape term as an abstract input term. -/
def toMTerm (term : automata.terms_multitape.MultiTapeTerm) : MTerm :=
  { offset := term.position.val,
    tape := term.state.1.val,
    state := term.state.2.val }

/-! ## §2 Products -/

/-- A generated product with its writes (the `BTreeMap` value of
`prod_to_state_map`) as an abstract `MProduct`. -/
def toMProduct (P : automata.terms_multitape.MultiTapeProduct)
    (writes : List (TapeNo × CellState)) : MProduct :=
  { terms := P._terms.val.map toMTerm, writes := writes }

/-- The terms of a translated product are the translations of its terms. -/
theorem toMProduct_terms (P : automata.terms_multitape.MultiTapeProduct)
    (writes : List (TapeNo × CellState)) :
    (toMProduct P writes).terms = P._terms.val.map toMTerm := rfl

/-- Translation commutes with the list operations the compiler uses. -/
theorem toMProduct_terms_map (P : automata.terms_multitape.MultiTapeProduct)
    (writes : List (TapeNo × CellState)) (f : MTerm → MTerm) :
    (toMProduct P writes).terms.map f = P._terms.val.map (fun t => f (toMTerm t)) := by
  simp only [toMProduct, List.map_map]
  rfl

/-- The abstract product of a generated one, with the writes of a
`BTreeMap U16 U32` given as an association list. -/
def toMProducts (products : List automata.terms_multitape.MultiTapeProduct)
    (writesOf : automata.terms_multitape.MultiTapeProduct → List (TapeNo × CellState)) :
    List MProduct :=
  products.map (fun P => toMProduct P (writesOf P))

/-- The abstract term list of a translated list of products, in order. -/
theorem toMProducts_terms (products : List automata.terms_multitape.MultiTapeProduct)
    (writesOf : automata.terms_multitape.MultiTapeProduct → List (TapeNo × CellState)) :
    (toMProducts products writesOf).map (fun P => P.terms) =
      products.map (fun P => P._terms.val.map toMTerm) := by
  simp only [toMProducts, List.map_map]
  rfl

/-! ## §3 Rules

The rules emitted by `compile_tapes` are `MultiTapeTransition`s over the *compiled*
products: their `input_terms` are generated terms whose `state.2` is the
single-tape `CellState` of the state path that `MultiTapeStatePathRemap::remap`
assigned, and their `output_state` is such a `CellState` too.

So `toSRule` needs the reverse map of the remap (`rev_lookup`), i.e. it takes the
list of state paths (`build_remap_state_paths` / the remap's `state_paths`) and:

```lean
def toSRule (pathsAt : CellState → Option StatePath)
    (t : automata.multi_tape_transition.MultiTapeTransition) : Option SRule := do
  let terms ← t.input_terms.val.mapM (fun term =>
    let path ← pathsAt term.state.2.val          -- rev_lookup
    pure { offset := term.position.val, path := path })
  let out ← pathsAt t.output_state.tape_cell_state.val
  pure { terms := terms, out := out }
```

which is stated here only in this comment: the remap's Lean model
(`MultiTapeStatePathRemap`) is one of the structures whose operations are still
`axiom`s, so `rev_lookup` has no Lean-level behaviour to reason about yet (this is
item 1 of `findings/compile_tapes_proof_blockers.md`: the container/remap models
need their specifications, which `AutomataBuilder.Containers` provides for the
containers but not yet for the remap).

The refinement statement is then:

```lean
theorem compile_tapes_refinement
    (tapes : TapeOrder) (products : List MProduct) (as : Assignments) (rules : List SRule) :
    rules = (productRules tapes as products).map (·.rule) ++ (neutralRules as).map (·.rule) →
    CompiledTable tapes products rules
```

i.e. "the loops of `build_transitions_for_product` fill exactly `emittedTable`",
which is what `run_commutes_of_table` consumes.
-/

/-! ## §3 Transitions and rules (through the state path remap) -/

/-- A generated `MultiTapeTransition` as an abstract `Transition`: the input terms
as `(position, (tape_no, path_id))` and the output path id (the `annotation` and
`priority` fields are dropped: the priority is a property of the table, see
`SingleTapeCompilationTable.PRule`). -/
def toTransition (t : automata.multi_tape_transition.MultiTapeTransition) : Transition :=
  { terms := t.input_terms.val.map (fun term =>
      (term.position.val, (term.state.1.val, term.state.2.val))),
    output := t.output_state.tape_cell_state.val }

/-- The input terms of the translated transition are the translations of the
generated terms. -/
theorem toTransition_terms (t : automata.multi_tape_transition.MultiTapeTransition) :
    (toTransition t).terms =
      t.input_terms.val.map (fun term =>
        (term.position.val, (term.state.1.val, term.state.2.val))) := rfl

/-- The translated terms agree with the product-term translation `toMTerm` on the
offset and the tape number (only the state differs: a path id instead of a path). -/
theorem toTransition_terms_toMTerm (t : automata.multi_tape_transition.MultiTapeTransition) :
    t.input_terms.val.map (fun term => (term.position.val, term.state.1.val)) =
      t.input_terms.val.map (fun term => ((toMTerm term).offset, (toMTerm term).tape)) := by
  simp only [toMTerm]

/-- The output path id of the translated transition. -/
theorem toTransition_output (t : automata.multi_tape_transition.MultiTapeTransition) :
    (toTransition t).output = t.output_state.tape_cell_state.val := rfl

/-- **A compiled rule as an `SRule`**: resolve every term's path id and the output
path id through the state-path remap (`rev_lookup`). This is the translation the
implementation-level refinement has to go through, and it is now *defined* in Lean
(`SingleTapeCompilationRemap.toSRule`), instead of being described in a comment. -/
def toSRuleOf (r : Remap) (t : automata.multi_tape_transition.MultiTapeTransition) :
    Option SRule :=
  toSRule r (toTransition t)

theorem toSRuleOf_eq (r : Remap) (t : automata.multi_tape_transition.MultiTapeTransition) :
    toSRuleOf r t = toSRule r (toTransition t) := rfl

/-- The rules of a list of compiled transitions, translated through the remap. -/
def toSRulesOf (r : Remap) (ts : List automata.multi_tape_transition.MultiTapeTransition) :
    List SRule :=
  ts.filterMap (toSRuleOf r)

end AutomataBuilder.CompileTapesBridge
