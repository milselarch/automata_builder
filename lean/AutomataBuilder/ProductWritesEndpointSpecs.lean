/-
**The endpoints' `hrw` slot, from `compile_tapes`' own steps** — the glue that lets a caller replace
the load-shaped residue by the value half of `WritesIn`.

Session 105 closed the *container* half of `WritesIn` at the position `compile_tapes` uses the
residue, leaving one premise (`hval`, the analysis' value fact):

    storedWritesCovered_of_compileTapes :
      (spawn_root = .Ok pre0) → (the extension pass) → (build_product_same_writes_map) →
      (the two merges) → (hval) ⟹ StoredWritesCovered pre pwm2 pw

This module composes that theorem with the two existing reductions of the residue, so that the
residue's *consumers* can be fed the value half instead of the load:

    StoredWritesCovered pre pwm2 pw
      → MatchingWritesCovered pre pwm2 rr pw ts      (MatchingWritesContentsSpecs, literal)
      → WritesOk pre pwm2 rr pw ts                   (+ LoadProductsTotal, a theorem since s96)

The two endpoints (`BuildTransitionsDenotationSpecs`/`…EnumerationSpecs`,
`BuildTransitionsProductSpecs.productFill_of_*`) carry `hrw` in exactly the `MatchingWritesCovered`
form (session 98) and turn it into `WritesOk` themselves
(`ComboStepTotalSpecs.writesOk_of_matchingWritesCovered`); the intermediate statements
(`CompileTapesRefinement.ComboStep`, `CompileTapesCombos`) carry `WritesOk`.  So both slots below are
what a swap of that hypothesis needs — nothing else changes: `hrw`'s product (`P`), tape order
(`rr`), table (`pw`) and combo (`ts`) are the same arguments, and the trie and map are
`compile_tapes`' `pre` and `pwm2`.

Why a third module: `MatchingWritesContentsSpecs` is imported *by* `ProductWritesMapUniqSpecs`
(and by `ComboStepTotalSpecs`), so the composition can live in neither of them — the direction of
the import is `CompileTapesRefinement` → `ComboStepTotalSpecs` → `MatchingWritesContentsSpecs` →
`ProductWritesMapUniqSpecs` → `InsertExtendedProductsShapeSpecs`.

| item | content |
|---|---|
| `storedWritesCovered_of_compileTapes` (import) | the container half, from `hval` |
| `matchingWritesCovered_of_compileTapes` | **the endpoints' `hrw`**, from `hval` + the code's steps |
| `writesOk_of_compileTapes` | **the intermediate `WritesOk`**, the same with the trie's totality discharged |

The load's totality is not a hypothesis of either statement: it is
`LoadProductsTotalSpecs.loadProductsTotal`, unconditionally.

**`hval` is not weaker than `hrw`.**  `MatchingWritesCovered` quantifies over the products the
*load answers with* at one combo; `hval` quantifies over every product the *trie stores*, so the
swap is sound (`matchingWritesCovered_of_stored`: the load's answer is contained in the trie's
contents, session 99's `storedIn_of_mem_load`) but the new premise is slightly stronger.  What it
buys is a *shape*: a statement about the tables of the map `compile_tapes` builds at the products
its trie stores, not about a six-function recursion's answer — that is the shape the analysis'
value facts can be compared with (§36 of `summaries/claim2_denotation.md`).
-/
import AutomataBuilder.ProductWritesMapUniqSpecs
import AutomataBuilder.ComboStepTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesEndpointSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev TermSlice := Slice automata.terms.Term
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState

open AutomataBuilder.MatchingWritesContentsSpecs (StoredWritesCovered)
open AutomataBuilder.ProductWritesMapUniqSpecs (storedWritesCovered_of_compileTapes)

/-- **The endpoints' `hrw` from the value half.**  `MatchingWritesCovered pre pwm2 rr pw ts` is the
hypothesis the endpoints carry (session 98); here `pre`/`pwm2` are the trie and the map
`compile_tapes` builds, and the only input that is not a theorem is `hval` — the value half of
`WritesIn` at `pwm2`. -/
theorem matchingWritesCovered_of_compileTapes
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre))
    (hbuild : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map
      overlaps pre = Result.ok (core.result.Result.Ok val3))
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hval : ∀ p : MTP, AutomataBuilder.ProductWritesGetSpecs.KeyPresent pwm2 p →
      ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  AutomataBuilder.MatchingWritesContentsSpecs.matchingWritesCovered_of_stored pre pwm2 rr pw ts
    (storedWritesCovered_of_compileTapes self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
      overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hval)

/-- **The intermediate `WritesOk` from the value half** — the same, with the trie's load discharged
(`LoadProductsTotalSpecs.loadProductsTotal`).  This is the hypothesis `ComboStep` and the
`CompileTapesCombos` lemmas carry. -/
theorem writesOk_of_compileTapes
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre))
    (hbuild : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map
      overlaps pre = Result.ok (core.result.Result.Ok val3))
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hval : ∀ p : MTP, AutomataBuilder.ProductWritesGetSpecs.KeyPresent pwm2 p →
      ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm2 rr pw ts
    (AutomataBuilder.LoadProductsTotalSpecs.loadProductsTotal pre)
    (matchingWritesCovered_of_compileTapes self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr
      ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hval)

end

end AutomataBuilder.ProductWritesEndpointSpecs
