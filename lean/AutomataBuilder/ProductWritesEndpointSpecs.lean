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
| `…_neutral` (s107) | the same two, `hval` split by `hval_of_merges_neutral` |
| `…_input` (s108) | the same two, the extension pass's half discharged (`hepw` gone) |
| `…_sem` (s109) | the same two, the analysis' map discharged: `hrev` + `WritesCovered pw sem` |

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
import AutomataBuilder.ProductWritesMergeTablesSpecs
import AutomataBuilder.ProductWritesMergeClassSpecs
import AutomataBuilder.InsertExtendedProductsTablesSpecs
import AutomataBuilder.BindingsCoveredStateEqMapSpecs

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
open AutomataBuilder.ProductWritesMergeTablesSpecs (Bindings BindingsCovered hval_of_merges_neutral)
open AutomataBuilder.NeutralWritesSpecs (NeutralTables PairsCovered)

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

open AutomataBuilder.InsertExtendedProductsTablesSpecs (bindingsCovered_of_extensionPass')

/-! ## The two headlines with the value half *split*

`hval` is one premise over the map the two merges build.  `ProductWritesMergeTablesSpecs.hval_of_merges_neutral`
splits it into the two halves of the ledger — stage 1's tables (`NeutralWritesSpecs`' neutral
products, read through the state-level `PairsCovered`) and the extension pass's tables
(`BindingsCovered pw (Bindings epw)`) — and the two theorems below are the same headlines at the
split premise.  The only input that is still not a theorem is the `epw` half (and the state-level
residue inside stage 1's). -/

/-- **The endpoints' `hrw`, with the value half split.** -/
theorem matchingWritesCovered_of_compileTapes_neutral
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
    (hepw : BindingsCovered pw (Bindings epw))
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (hval_of_merges_neutral pw pwm0 epw val3 pwm1 pwm2 hnew h1 h2 hepw hnt hpc)

/-- **The intermediate `WritesOk`, with the value half split.** -/
theorem writesOk_of_compileTapes_neutral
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
    (hepw : BindingsCovered pw (Bindings epw))
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (hval_of_merges_neutral pw pwm0 epw val3 pwm1 pwm2 hnew h1 h2 hepw hnt hpc)

/-! ## The two headlines at the *analysis' map* alone

The `epw` half of the split premise is not an assumption any more: session 108 closed it
(`InsertExtendedProductsTablesSpecs.bindingsCovered_of_extensionPass'`), directly from the map
`compile_tapes` *starts* with — `pwm`, the analysis' `prod_to_state_map` — because every pair the
extension pass inserts is a pair of `get_multi_tape_writes_for(pwm, source)` and `BindingsCovered`
never looks at the keys.  So both endpoints below carry **one** premise about compiler-built data
(`hnt`, `hpc`: stage 1's tables are the products' identity writes, read at the state level) and one
about the input map (`hpwm`). -/

/-- **The endpoints' `hrw` from the analysis' map.** -/
theorem matchingWritesCovered_of_compileTapes_input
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
    (hpwm : BindingsCovered pw (Bindings pwm))
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_neutral self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_extensionPass' self products exts pwm pwm0 pre0
      (core.result.Result.Ok ()) epw pre pw hnew hpass hpwm)
    hnt hpc

/-- **The intermediate `WritesOk` from the analysis' map.** -/
theorem writesOk_of_compileTapes_input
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
    (hpwm : BindingsCovered pw (Bindings pwm))
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_neutral self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_extensionPass' self products exts pwm pwm0 pre0
      (core.result.Result.Ok ()) epw pre pw hnew hpass hpwm)
    hnt hpc

open AutomataBuilder.BindingsCoveredStateEqMapSpecs
  (WritesCovered bindingsCovered_of_state_eq_map)

/-! ## The two headlines at the *transition relation*

`hpwm` is not a statement about a compiler-built map.  The builder's `prod_to_state_map` is
`MultiTapeAutomata::new`'s, i.e. `reverse_state_eq_map sem req` (`Funs.lean`), and the endpoints of
`BuildTransitionsDenotationSpecs`/`…EnumerationSpecs` already carry that provenance as `hrev`.  So
`BindingsCoveredStateEqMapSpecs.bindingsCovered_of_state_eq_map` discharges `hpwm` from

    hws : WritesCovered pw sem   :=  ∀ (out, expr) ∈ sem.entries, ∀ q ∈ expr.products,
                                       Covered pw (out.tape_no, out.tape_cell_state)

— every product of the automaton's transition relation writes a pair the query's table `pw` has.
That is §36c's coherence stated where the automaton is (`sem`), not at the map the compiler derives
from it; it is the one input of the value half that is left about the automaton's behaviour rather
than about `compile_tapes`' containers. -/

/-- **The endpoints' `hrw` from the transition relation.** -/
theorem matchingWritesCovered_of_compileTapes_sem
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    {sem : AutomataBuilder.BindingsCoveredStateEqMapSpecs.Sem} (req : Bool)
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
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
    (hws : WritesCovered pw sem)
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_input self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_state_eq_map hrev hws) hnt hpc

/-- **The intermediate `WritesOk` from the transition relation.** -/
theorem writesOk_of_compileTapes_sem
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    {sem : AutomataBuilder.BindingsCoveredStateEqMapSpecs.Sem} (req : Bool)
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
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
    (hws : WritesCovered pw sem)
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_input self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_state_eq_map hrev hws) hnt hpc

/-! ## The two headlines with `val3`'s tables out of the premise

`ProductWritesMergeClassSpecs` shows that the value half at `pwm2` needs `val3`'s *tables* only at
the classes `val3` binds.  The load reads `pwm2` only at the products the trie `pre` stores, and
`build_product_same_writes_map` builds its products out of the paths `pre` does *not* already hold
(`_build_product_same_writes`' `has_end_product`), so at those classes `val3` binds nothing:

    ClassDisjoint pre val3  :=  ∀ mp, StoredIn pre mp → lookupBy mpBEq mp (Bindings val3) = none

The two theorems below are the headlines at that premise, i.e. with `hnt` (`NeutralTables val3`) and
`hpc` (`PairsCovered` at `val3`'s bindings) replaced by one container fact.  They are the ones a
caller should target: the value half's remaining residues are `hpwm` (`WritesCovered pw sem`, s109)
and `hdisj`, both *inputs*/container statements, the coherence hypothesis `hcc` not among them.

`hdisj` is not proved here.  What has to be proved is the trie's own correctness ("a product whose
group path the trie holds at its end is skipped"), which is a development about
`MultiTapeProductTrie.insert_product`/`advance_exclusions`/`satisfiable_with`, not about tables —
see `summaries/claim2_hv_finding.md`. -/

open AutomataBuilder.ProductWritesMergeClassSpecs (ClassDisjoint)

/-- **The endpoints' `hrw` without `val3`'s tables.**  `hpc`/`hnt` are replaced by the container fact
`ClassDisjoint pre val3`; the analysis' side stays `hpwm`. -/
theorem matchingWritesCovered_of_compileTapes_absent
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
    (hpwm : BindingsCovered pw (Bindings pwm))
    (hdisj : ClassDisjoint pre val3) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  AutomataBuilder.MatchingWritesContentsSpecs.matchingWritesCovered_of_stored pre pwm2 rr pw ts
    (AutomataBuilder.ProductWritesMergeClassSpecs.storedWritesCovered_of_compileTapes_absent
      self products exts pwm pwm0 epw val3 pwm1 pwm2 pw overlaps pre0 pre hnew hspawn hpass hbuild
      h1 h2 hpwm hdisj)

/-- **The intermediate `WritesOk` without `val3`'s tables** — the same, with the trie's load
discharged (`LoadProductsTotalSpecs.loadProductsTotal`). -/
theorem writesOk_of_compileTapes_absent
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
    (hpwm : BindingsCovered pw (Bindings pwm))
    (hdisj : ClassDisjoint pre val3) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm2 rr pw ts
    (AutomataBuilder.LoadProductsTotalSpecs.loadProductsTotal pre)
    (matchingWritesCovered_of_compileTapes_absent self products exts pwm pwm0 epw val3 pwm1 pwm2
      pw rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hpwm hdisj)

/-- **The endpoints' `hrw` from the transition relation, without `val3`'s tables** — the value
half's semantic residue `hws` plus the container fact `hdisj`, and nothing about the overlap
relation's combos. -/
theorem matchingWritesCovered_of_compileTapes_sem_absent
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    {sem : AutomataBuilder.BindingsCoveredStateEqMapSpecs.Sem} (req : Bool)
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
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
    (hws : WritesCovered pw sem)
    (hdisj : ClassDisjoint pre val3) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_absent self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_state_eq_map hrev hws) hdisj

/-- **The intermediate `WritesOk` from the transition relation, without `val3`'s tables.** -/
theorem writesOk_of_compileTapes_sem_absent
    (self : automata.multi_tape_builder.MultiTapeBuilder) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    {sem : AutomataBuilder.BindingsCoveredStateEqMapSpecs.Sem} (req : Bool)
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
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
    (hws : WritesCovered pw sem)
    (hdisj : ClassDisjoint pre val3) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_absent self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2
    (bindingsCovered_of_state_eq_map hrev hws) hdisj

end

end AutomataBuilder.ProductWritesEndpointSpecs
