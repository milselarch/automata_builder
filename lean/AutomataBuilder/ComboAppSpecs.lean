/-
The `app` of residue 1b.ii (route B, option B): *what one combo step emits*, as a pure function.

`ComboStep` compares the group after a step with `(app ts).filterMap (toSRuleA ρ)`, so `app` has to
be a function of the combo `ts` that names the transition the code builds.  That is what this
module defines, from the value forms proved in the leaves:

| code | value |
|---|---|
| `remap_single_tape_terms r ts ""` | `remapTermsRes r ts.val` (`RemapTermsSpecs`) |
| `is_representable rep val` | `anyEntry …` (`RepresentabilityValueSpecs.is_representable_eq`) |
| `loop0` (the term count) | `atOutputPos ts.val` (`ComboStepTotalSpecs.transitionForComboLoop0_eq`) |
| `rev_lookup r t.state` | `revLookupRes r t.state` (`ComboLeafSpecs.rev_lookup_eq`) |
| `reassign_state_path …` | `reassignState pw` (`ComboLeafSpecs.reassign_state_path_eq`) |
| `remap r …` | `remapRes r …` (`ComboLeafSpecs.remap_eq`) |
| `loop1`/`loop2` (the emitted terms) | `ts.val` (both loops clone every term: `ComboStepTotalSpecs.transitionForComboLoop{1,2}_eq`) |
| the annotation | `val._annotation` (`product_repr` is `""` and the clone is the identity) |

One branch is **not** a pure function of `ts`: `_apply_matching_product_writes` (the product trie)
can fail with a conflicting write, and in that case the step emits nothing.  Its value is still a
residue, so `emitted` takes that branch's outcome as the `Bool` argument `w`; `ComboStep` then
carries the hypothesis "the writes of this combo succeed" (`WritesOk`), exactly like the capacity
hypotheses of `ComboStepTotal`.
-/
import AutomataBuilder.ComboStepTotalSpecs
import AutomataBuilder.RepresentabilityValueSpecs
import AutomataBuilder.RemapTermsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement

namespace AutomataBuilder.ComboAppSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex

/-- The vector the push loops hand to `add_transition`: they clone every term of the combo, so
its value is the combo's own list of terms. -/
def loopTerms (ts : TermSlice) : TermVec := alloc.vec.Vec.from ts.val ts.property

/-- The state path `reassign_state_path` produces, as a vector. -/
def reassignedPath (sp : Slice automata.terms_multitape.MultiTapeState) (pw : WriteMap) :
    alloc.vec.Vec automata.terms_multitape.MultiTapeState :=
  alloc.vec.Vec.from (sp.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw))
    (by simp only [List.length_map]; exact sp.property)

/-- `is_representable`'s value on a product, given as its (merged) list of terms — the merged
product's `_terms` is a `List`, and `anyEntry` only reads that list. -/
def isRepr (rep : RepIdx) (terms : List MTT) : Bool :=
  AutomataBuilder.RepresentabilityValueSpecs.anyEntryL rep.entries.val terms
    { elems := AutomataBuilder.RepresentabilityValueSpecs.insAll terms [] }

/-- The transition list one combo step contributes, for a combo whose terms are `ts`.  `w` is
`_apply_matching_product_writes`'s success (the trie branch).

The annotation is always `""`: `remap_single_tape_terms` produces a product with an empty
annotation, and `product_repr` renders the empty string. -/
def emitted (w : Bool) (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ts : TermSlice) : List ATr :=
  match AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val with
  | .Err _ => []
  | .Ok ps =>
    if isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) && w then
      match AutomataBuilder.ComboStepSpecs.atOutputPos ts.val with
      | [t] =>
        match AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state with
        | .Ok none =>
          [⟨loopTerms ts, automata.rule_generator.HALT_STATE, ""⟩]
        | .Ok (some sp) =>
          match AutomataBuilder.ComboLeafSpecs.remapRes r
              (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) with
          | .Ok u => [⟨loopTerms ts, u, ""⟩]
          | .Err _ => []
        | .Err _ => []
      | _ => []
    else []

/-- The hypothesis "the matching-writes step of this combo does not fail" — the one branch of the
step whose *value* is still a residue (the product trie).  It is stated over any product whose
terms/flags/annotation are the ones `remap_single_tape_terms` produced, so that no `Vec` capacity
proof has to be invented here. -/
def WritesOk (pre : MTPT) (pwm : automata.product_writes_map.ProductWritesMap) (r : RemapC)
    (rep : RepIdx) (pw : WriteMap) (ts : TermSlice) : Prop :=
  match AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val with
  | .Err _ => True
  | .Ok ps =>
    isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true →
      ∀ (val : MTP), val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps →
        val._optimized = AutomataBuilder.RemapTermsSpecs.mergeOpt ps → val._annotation = "" →
        ∀ (res : core.result.Result Unit automata.multi_tape_builder.CompileTapesError)
          (cpw : WriteMap),
          automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
              pre pwm val pw = Result.ok (res, cpw) →
            res = core.result.Result.Ok ()

/-- **`app`**: what the step emits for a combo *whose writes succeed*.  `ComboStep` carries
`WritesOk` for the combos it is applied to (and that hypothesis is where the trie's *value*
residue is spent), so `emitted` is taken at `w = true`. -/
def app (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ts : TermSlice) : List ATr :=
  emitted true r rep pw ts

end AutomataBuilder.ComboAppSpecs
