/-
**`MultiTapeProduct::copy` is the identity** — the key side of stage 1's writes map.

The writes map that `compile_tapes` hands to `build_transitions_for_product` is the *merge* of three
maps: the extension pass's own (`InsertExtendedProductsWritesSpecs`), and
`build_product_same_writes_map`'s, built by `insert_neutral_product` and `_insert_writes`.  Both of
the latter insert **`MultiTapeProduct::copy product`** as the key, so the container half of
`WritesIn` for stage 1's products needs "a `copy` of a product is that product's class":

    ProductWritesMap._insert pwm (copy p) …  ⟹  the map holds a binding of `p`'s class

`copy` clones `_terms`, keeps `_optimized` and clones `_annotation` through the product factory, and
every factory step is the identity (`RemapTermsSpecs.fac_clone_id`), so `copy` is the identity —
`product_copy_eq` — and `mpBEq p (copy p) = true` follows (`product_copy_mpBEq`), as does
`prodKey (copy p) = prodKey p`.
-/
import AutomataBuilder.RemapTermsSpecs
import AutomataBuilder.MTProductOrdSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductCopySpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTFac := automata.terms_multitape.MultiTapeProductFactory

open AutomataBuilder.RemapTermsSpecs (vecMTT_clone_id string_clone_id fac_clone_id fac_new_eq
  fac_to_product_eq fac_with_optimized_eq)

/-- `MultiTapeProductFactory::with_annotation`. -/
theorem fac_with_annotation_eq (fac : MTFac) (s : String) :
    automata.terms_multitape.MultiTapeProductFactory.with_annotation fac s
      = Result.ok ({ fac with _annotation := s }, fac) := by
  unfold automata.terms_multitape.MultiTapeProductFactory.with_annotation
  rw [fac_clone_id]
  simp only [Aeneas.Std.bind_ok]

/-- **`MultiTapeProduct::copy` is the identity.** -/
theorem product_copy_eq (p : MTP) :
    automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
        p = Result.ok p := by
  obtain ⟨ts, opt, ann⟩ := p
  unfold
    automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
  rw [vecMTT_clone_id, Aeneas.Std.bind_ok, fac_new_eq, Aeneas.Std.bind_ok,
    fac_with_optimized_eq, Aeneas.Std.bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [string_clone_id, Aeneas.Std.bind_ok, fac_with_annotation_eq, Aeneas.Std.bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [fac_to_product_eq]

/-- **A product and its copy are `mpBEq`-equal** — the form the stage-1 inserts need (their key is
`MultiTapeProduct::copy product`). -/
theorem product_copy_mpBEq (p p' : MTP)
    (h : automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
        p = Result.ok p') :
    AutomataBuilder.MTProductOrdSpecs.mpBEq p p' = true := by
  have hpp : p = p' := by
    rw [product_copy_eq] at h
    exact Result.ok_injective h
  rw [← hpp]
  exact AutomataBuilder.MTProductOrdSpecs.mpBEq_self p

end

end AutomataBuilder.ProductCopySpecs
