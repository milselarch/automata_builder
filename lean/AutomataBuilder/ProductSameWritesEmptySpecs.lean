/-
**The value half when the analysis installs nothing** — `ClassDisjoint`, and both inputs, at
`products = []`.

`ProductWritesEndpointSpecs`' `…_absent` headlines carry the value half's `val3` side as

    ClassDisjoint pre val3  :=  ∀ mp, StoredIn pre mp → lookupBy mpBEq mp (Bindings val3) = none

(`ProductWritesMergeClassSpecs`), the container fact that the same-writes pass does not re-install
a product the extended-preexisting-products trie already holds.  That fact is the trie's own
correctness and is not proved in the tree (`summaries/claim2_hv_finding.md` §"What is left").

This module proves the case in which it cannot fail, and in which nothing else about `pw` is
needed either: **if the analysis' product list is empty, the extension pass installs nothing**, so
`pre` is the spawned root (`StoredIn pre mp` is *false* for every `mp`), `ClassDisjoint` is
vacuous, and `BindingsCovered pw (Bindings pwm)` is vacuous as soon as `Bindings pwm = []`.  The
value half is then a theorem with no hypothesis about `pw` at all:

    hprod : products.val = []      (the analysis' product list)
    hbind : Bindings pwm = []       (its writes map)
    + the code's own steps
    ⟹ MatchingWritesCovered pre pwm2 rr pw ts   (and the `WritesOk` form)

What makes this cheap is that the pass's *contents* statement already exists and needs no value
half at all: `InsertExtendedProductsSpecs.insertExtendedProducts_contents` says the returned trie
stores only extensions of the products it was handed (`List.zip products.val exts.val`), so with
`products = []` the zip is empty and `pre` stores only what `pre0` stored.  Nothing here needs the
pass to *return* `pwm0`/`pre0` unchanged (its writes map is built the same way, but the map is not
read at an empty binding list), which is the reason the "the pass does nothing on an empty product
list" statement the ledger asked for is not needed in that form.

Sections:

§0 `pre` holds nothing when the product list is empty;
§1 `ClassDisjoint` is vacuous there, and so is the analysis' side;
§2 the four headlines with `pw` discharged.
-/
import AutomataBuilder.ProductWritesEndpointSpecs
import AutomataBuilder.InsertExtendedProductsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductSameWritesEmptySpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev TermSlice := Slice automata.terms.Term
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder

open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)
open AutomataBuilder.InsertProductContentsSpecs (not_storedIn_empty)
open AutomataBuilder.InsertProductLoopSpecs (spawn_root_val root)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Bindings BindingsCovered)
open AutomataBuilder.ProductWritesMergeClassSpecs (ClassDisjoint)

/-! ## §0 The pass' contents at an empty product list -/

/-- **`pre` holds nothing** when the pass was handed an empty product list and started from the
spawned root: what it stores is an extension of one of the products (`List.zip` with an empty left
side is empty) or was already stored, and the spawned root stores nothing. -/
theorem not_storedIn_of_empty_products (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm pwm0 epw : PWM) (pre0 pre : Trie)
    (hprod : products.val = [])
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre)) :
    ∀ mp : MTP, ¬ StoredIn pre mp := by
  have hpre0 : pre0 = (root : Trie) := by
    have h := hspawn
    rw [spawn_root_val] at h
    exact (Result.ok_injective h).symm
  intro mp hmp
  have hcont :=
    AutomataBuilder.InsertExtendedProductsSpecs.insertExtendedProducts_contents self products
      exts pwm pwm0 pre0 (core.result.Result.Ok ()) epw pre hpass mp hmp
  rw [hprod] at hcont
  rcases hcont with h | h
  · simp at h
  · rw [hpre0] at h
    exact not_storedIn_empty none mp h

/-! ## §1 `ClassDisjoint` is vacuous there -/

/-- **`ClassDisjoint pre val3`, with nothing to check**: `pre` stores no product at all, so the
quantifier's premise is false.  The map `val3` and the overlaps relation are irrelevant. -/
theorem classDisjoint_of_empty_products (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm pwm0 epw val3 : PWM) (pre0 pre : Trie)
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (hprod : products.val = [])
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre)) :
    ClassDisjoint pre val3 := by
  intro mp hmp
  exact absurd hmp (not_storedIn_of_empty_products self products exts pwm pwm0 epw pre0 pre
    hprod hspawn hpass mp)

/-- **The analysis' side is vacuous at an empty writes map.** -/
theorem bindingsCovered_of_bindings_nil {pw : WriteMap} {pwm : PWM}
    (h : Bindings pwm = []) : BindingsCovered pw (Bindings pwm) := by
  intro k w hmem
  rw [h] at hmem
  exact absurd hmem (List.not_mem_nil)

/-! ## §2 The headlines

The `…_absent` statements of `ProductWritesEndpointSpecs` with their two `pw` premises (`hpwm`,
`hdisj`) replaced by the two emptiness facts.  Nothing about `pw` remains: the load reads `pwm2`
only at products the trie stores, and there are none. -/

/-- **The endpoints' `hrw` when the analysis installs nothing** — no hypothesis about `pw`. -/
theorem matchingWritesCovered_of_compileTapes_empty
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hprod : products.val = [])
    (hbind : Bindings pwm = [])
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
      = Result.ok (core.result.Result.Ok (), pwm2)) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  AutomataBuilder.ProductWritesEndpointSpecs.matchingWritesCovered_of_compileTapes_absent
    self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts overlaps pre0 pre hnew hspawn hpass
    hbuild h1 h2 (bindingsCovered_of_bindings_nil hbind)
    (classDisjoint_of_empty_products self products exts pwm pwm0 epw val3 pre0 pre overlaps
      hprod hspawn hpass)

/-- **The intermediate `WritesOk` when the analysis installs nothing** — no hypothesis about
`pw`. -/
theorem writesOk_of_compileTapes_empty
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hprod : products.val = [])
    (hbind : Bindings pwm = [])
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
      = Result.ok (core.result.Result.Ok (), pwm2)) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  AutomataBuilder.ProductWritesEndpointSpecs.writesOk_of_compileTapes_absent
    self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts overlaps pre0 pre hnew hspawn hpass
    hbuild h1 h2 (bindingsCovered_of_bindings_nil hbind)
    (classDisjoint_of_empty_products self products exts pwm pwm0 epw val3 pre0 pre overlaps
      hprod hspawn hpass)

/-- **The endpoints' `hrw` when the analysis installs nothing**, in the semantic form: the s109
residue `hws` is not needed either (its consumer is the analysis' map, which is empty). -/
theorem matchingWritesCovered_of_compileTapes_sem_empty
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hprod : products.val = [])
    (hbind : Bindings pwm = [])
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
      = Result.ok (core.result.Result.Ok (), pwm2)) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_empty self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hprod hbind hnew hspawn hpass hbuild h1 h2

/-- **The intermediate `WritesOk` when the analysis installs nothing**, in the semantic form. -/
theorem writesOk_of_compileTapes_sem_empty
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap) (rr : RemapC) (ts : TermSlice)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hprod : products.val = [])
    (hbind : Bindings pwm = [])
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
      = Result.ok (core.result.Result.Ok (), pwm2)) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_empty self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hprod hbind hnew hspawn hpass hbuild h1 h2

end

end AutomataBuilder.ProductSameWritesEmptySpecs
