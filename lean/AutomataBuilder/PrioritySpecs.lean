/-
`MultiTapeBuilder::_get_priority`: the product → priority lookup that the neutral (self-write)
rules need.  It is the `IndexMap<MultiTapeProduct, u32>` lookup, with two outcomes:

* `some priority` ⇒ `Ok (Ok priority)`,
* `none` ⇒ `Err (CompileTapesError::MissingPriority (product_repr product))`.

The spec is stated with the `IndexMap::get` value and the `product_repr` rendering as
hypotheses, because both go through modelled externals (`Equivalent`'s blanket impl and
`_to_string`); the lookups themselves are discharged by `IndexMapSpecs`.
-/
import AutomataBuilder.IndexMapSpecs
import AutomataBuilder.KeyEqSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.IndexMapSpecs

namespace AutomataBuilder.PrioritySpecs

abbrev MProduct := automata.terms_multitape.MultiTapeProduct
abbrev CTError := automata.multi_tape_builder.CompileTapesError
abbrev PMap := indexmap.map.IndexMap MProduct Std.U32 std.hash.random.RandomState

/-- The `IndexMap::get` the generated code performs. -/
noncomputable def getCall (m : PMap) (product : MProduct) : Result (Option Std.U32) :=
  indexmap.map.IndexMap.get
    std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
    automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
    (equivalent.Equivalent.Blanket
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct))
    m product

/-- A found priority is returned as is. -/
theorem get_priority_some (m : PMap) (product : MProduct) (v : Std.U32)
    (hget : getCall m product = Result.ok (some v)) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder._get_priority m product)
      (fun r => r = (core.result.Result.Ok v :
        core.result.Result Std.U32 automata.multi_tape_builder.CompileTapesError)) := by
  simp only [automata.multi_tape_builder.MultiTapeBuilder._get_priority, getCall] at hget ⊢
  rw [hget]
  simp only [Aeneas.Std.bind_ok, Std.WP.dspec_ok]

/-- A missing product renders itself into the error. -/
theorem get_priority_none (m : PMap) (product : MProduct) (s : String)
    (hget : getCall m product = Result.ok none)
    (hrepr : automata.multi_tape_builder.product_repr product = Result.ok s) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder._get_priority m product)
      (fun r => r = (core.result.Result.Err
        (automata.multi_tape_builder.CompileTapesError.MissingPriority s) :
        core.result.Result Std.U32 automata.multi_tape_builder.CompileTapesError)) := by
  simp only [automata.multi_tape_builder.MultiTapeBuilder._get_priority, getCall] at hget ⊢
  rw [hget]
  simp only [Aeneas.Std.bind_ok]
  rw [hrepr]
  simp only [Aeneas.Std.bind_ok, Std.WP.dspec_ok]

end AutomataBuilder.PrioritySpecs
