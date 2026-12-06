/-
The mechanical fold over the products in `compile_tapes`.

`build_transitions_for_product` builds one `AutomataTransitionsGroup` per product.
`compile_tapes` collects those results and merges them into one global group.  This
module states the list-level fold that turns

* a per-product fact ("the group of `P` holds exactly `ruleFor P a` for the
  whitelisted, consistent assignments `a`") and
* the merge equation ("the global rules are the concatenation of the per-product
  rules, in product order")

into residue 1 (`TransitionsLoopsFill`).  It is deliberately independent of the
generated code: the per-product fact is what `loop3_rules_spec` (given `ComboStep`)
supplies, and the merge equation is the only remaining shape of the caller's fold.
-/
import AutomataBuilder.CompileTapesRefinement

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesRefinement

namespace AutomataBuilder.CompileTapesFold

/-- The per-product rules a group contributes, in product order. -/
def productRulesOf (r : Remap) (G : MProduct → Group) (products : List MProduct) :
    List SRule :=
  (products.map fun P => groupRules r (G P)).flatten

/-- **The per-product fact** for a product `P`: its group holds exactly `ruleFor P a`
for the whitelisted, consistent assignments.  This is the `TransitionsLoopsFill`
statement with the product list restricted to one product (and `iteratedPairs`
membership projected to `P`). -/
def ProductFill (r : Remap) (tapes : TapeOrder) (products : List MProduct)
    (asg : Assignments) (P : MProduct) (G : Group) : Prop :=
  ∀ R : SRule, R ∈ groupRules r G ↔
    ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧ ruleFor tapes P a = some R

/-- **The fold over the products.**  If every product's group satisfies the
per-product fact and the global group's rules are the concatenation of the
per-product rules, then residue 1 holds for the global group. -/
theorem transitionsLoopsFill_of_productFold {r : Remap} {tapes : TapeOrder}
    {products : List MProduct} {asg : Assignments} {G : MProduct → Group} {g : Group}
    (hproduct : ∀ P ∈ products, ProductFill r tapes products asg P (G P))
    (hmerge : groupRules r g = productRulesOf r G products) :
    TransitionsLoopsFill r tapes products asg g := by
  intro R
  rw [hmerge, productRulesOf, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hR⟩
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hL
    obtain ⟨a, hpa, hr⟩ := (hproduct P hP R).mp hR
    exact ⟨(P, a), hpa, hr⟩
  · rintro ⟨⟨P, a⟩, hpa, hrule⟩
    obtain ⟨hP, -, -⟩ := mem_iteratedPairs.mp hpa
    exact ⟨groupRules r (G P), List.mem_map.mpr ⟨P, hP, rfl⟩,
      (hproduct P hP R).mpr ⟨a, hpa, hrule⟩⟩

/-- The same, with the concatenation written through `iteratedPairs` directly: the
global rules are exactly the `ruleFor` translations of the iteration list.  This is
the form `CompileTapesRefinement.compiledRulesMatch_of_transitionsLoopsFill` consumes. -/
theorem transitionsLoopsFill_of_rules_eq {r : Remap} {tapes : TapeOrder}
    {products : List MProduct} {asg : Assignments} {g : Group}
    (h : ∀ R : SRule, R ∈ groupRules r g ↔
      ∃ pa : MProduct × (Pos → StatePath),
        pa ∈ iteratedPairs tapes products asg ∧ ruleFor tapes pa.1 pa.2 = some R) :
    TransitionsLoopsFill r tapes products asg g := h

end AutomataBuilder.CompileTapesFold
