/-
**The combo step's write residue, restated over the trie's contents.**

`ComboStepTotalSpecs.MatchingWritesCovered` — the last hypothesis the two top-level theorems carry
about the matching load (sessions 98, 99) — quantifies over the *answer* of
`load_matching_products`:

    every product that load returns has a write table in `pwm`, and each of its bindings is
    already a binding of this product's own write table `pw` with the same value.

That is not a statement a caller can check: the answer is a six-function recursion over the trie
(`create_group_path`, `IndexSet::iter`, the `end_products` loop, `split_first`, the `next_groups`
loop, `satisfiable_with`).  `LoadProductsContentsSpecs` writes down which products that recursion
answers with — `LoadsTo pre (queryPath product)`, the trie's stored products at a position the
product's group path reaches — so the residue can be stated over the trie's *stored* products
instead:

| statement | quantifies over |
|---|---|
| `MatchingWritesCovered` | `mp ∈ mps.elems` for the `mps` the load answers with |
| `ReachableWritesCovered` (this module) | `LoadsTo pre (queryPath val) mp`, i.e. the trie's own `end_products`/`next_groups` structure |

`matchingWritesCovered_of_reachable` is the reduction: the load's answer is contained in the
trie's contents (`LoadProductsContentsSpecs.loadsTo_of_matching_products`), so a statement about
the contents implies the residue.  What the *converse* needs — and what a swap of the two
hypotheses in the top-level theorems would therefore still have to pay for — is that the answer
contains every reached product *and* that `pwm`'s key comparison agrees with
`MultiTapeProduct`'s `Eq` (a product reached only through an `Eq`-equal representative is not
literally in the answer; `LoadProductsContentsSpecs.MemEq` is the up-to-`Eq` form of membership).
Neither is a hypothesis here; nothing below is stronger than what it replaces.
-/
import AutomataBuilder.ComboStepTotalSpecs
import AutomataBuilder.LoadProductsContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.MatchingWritesContentsSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTPT := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev TermSlice := Slice automata.terms.Term
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap

/-- **The residue, over the trie's stored products.**  Every product stored in the trie at a
position the query's group path reaches writes only bindings this product already has.  The
matching position is what keeps this from being a claim about *unrelated* preexisting products:
a product is reached exactly when the groups along its path are `satisfiable_with` the query's. -/
def ReachableWritesCovered
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice) : Prop :=
  ∀ (ps : List MTP) (val : MTP),
    AutomataBuilder.RemapTermsSpecs.remapTermsRes self ts.val = .Ok ps →
    val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps →
    val._optimized = AutomataBuilder.RemapTermsSpecs.mergeOpt ps →
    val._annotation = "" →
    ∀ mp, AutomataBuilder.LoadProductsContentsSpecs.LoadsTo pre (AutomataBuilder.LoadProductsContentsSpecs.queryPath val) mp →
      ∃ w, automata.product_writes_map.ProductWritesMap.get pwm mp = Result.ok (some w) ∧
        ∀ k v, (k, v) ∈ w.entries →
          AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries
            = some v

/-- **`MatchingWritesCovered` follows from the trie's contents**: the load answers only products
that are stored at a reached position, so a claim about the stored ones is a claim about its
answer. -/
theorem matchingWritesCovered_of_reachable
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (h : ReachableWritesCovered pre pwm self pw ts) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm self pw ts := by
  intro ps val hps hterms hopt hann mps hmps mp hmp
  exact h ps val hps hterms hopt hann mp
    (AutomataBuilder.LoadProductsContentsSpecs.loadsTo_of_matching_products pre val mps hmps mp hmp)

/-- The residue `WritesOk`, reached from the trie's contents in one step (the two existing
reductions composed, so that the new restatement meets the old one where it is consumed). -/
theorem writesOk_of_reachable
    (pre : MTPT) (pwm : PWM) (self : RemapC) (pw : WriteMap) (ts : TermSlice)
    (htrie : AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre)
    (h : ReachableWritesCovered pre pwm self pw ts) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm self pw ts :=
  AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm self pw ts htrie
    (matchingWritesCovered_of_reachable pre pwm self pw ts h)

end AutomataBuilder.MatchingWritesContentsSpecs
