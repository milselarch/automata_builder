/-
**The endpoints' `hrw` at the overlap relation's combos** — the value half's `val3` residue read
off the *input* `compile_tapes` is handed.

`ProductWritesEndpointSpecs`' `…_input` headlines carry the value half split as

    hpwm : BindingsCovered pw (Bindings pwm)      -- the analysis' map (s108)
    hnt  : NeutralTables val3                     -- val3's tables are identity writes (s107)
    hpc  : ∀ (k, w) ∈ Bindings val3, PairsCovered pw k

and `hpc` quantifies over the products `build_product_same_writes_map` derived.  This module
replaces it by the statement about the overlap relation, which is what `build_tape_state_combos`
is: every state the overlap relation allows on a tape is a write of the query's table `pw`.

    hcombos : build_tape_state_combos overlaps = .Ok combos
    hcc     : CombosCovered pw (CombosOf (Vec.deref combos))

Nothing else changes: `SameWritesMapSpecs.build_product_same_writes_map_pairsCovered` turns
`hcombos` + `hcc` into the `hpc` the `…_input` headline expects, so the two theorems below are that
headline with one hypothesis substituted.  The residue they leave is a statement about `overlaps`
— the per-tape state sets the analysis hands `compile_tapes` — rather than about any map or list
the compiler derives from it (see `SameWritesMapSpecs`' header).
-/
import AutomataBuilder.ProductWritesEndpointSpecs
import AutomataBuilder.SameWritesMapSpecs
import AutomataBuilder.TapeStateCombosSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.SameWritesEndpointCombosSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev TermSlice := Slice automata.terms.Term
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState

abbrev OvValue := alloc.collections.btree.map.BTreeMap Std.I64
  (alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global) alloc.alloc.Global

open AutomataBuilder.ProductWritesMergeTablesSpecs (Bindings BindingsCovered Covered)
open AutomataBuilder.NeutralWritesSpecs (NeutralTables PairsCovered)
open AutomataBuilder.SameWritesRootsSpecs (CombosOf CombosCovered)
open AutomataBuilder.ProductWritesEndpointSpecs
  (matchingWritesCovered_of_compileTapes_input writesOk_of_compileTapes_input)

/-- **The endpoints' `hrw` from the overlap relation.** -/
theorem matchingWritesCovered_of_compileTapes_combos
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
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (hcc : CombosCovered pw (CombosOf (alloc.vec.Vec.deref combos))) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_input self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hpwm hnt
    (AutomataBuilder.SameWritesMapSpecs.build_product_same_writes_map_pairsCovered
      overlaps pre val3 pw combos hcombos hbuild hcc)

/-- **The intermediate `WritesOk` from the overlap relation.** -/
theorem writesOk_of_compileTapes_combos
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
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (hcc : CombosCovered pw (CombosOf (alloc.vec.Vec.deref combos))) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_input self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hpwm hnt
    (AutomataBuilder.SameWritesMapSpecs.build_product_same_writes_map_pairsCovered
      overlaps pre val3 pw combos hcombos hbuild hcc)

/-! ## The same headlines, with `hcc` read off the relation's own entries

`TapeStateCombosSpecs.combosCovered_of_entriesCovered` turns `hcc` into a statement about the
*keys* of `overlaps.overlaps`; these are the two headlines with that substitution, so the value
half's last residue is

    ∀ (k, w) ∈ overlaps.overlaps.entries, Covered pw (k.tape_no, k.tape_cell_state)

— "every state the overlap relation allows on a tape is a write of the query's table". -/

/-- **The endpoints' `hrw` from the overlap relation's entries.** -/
theorem matchingWritesCovered_of_compileTapes_overlaps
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
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (hkeys : ∀ e ∈ overlaps.overlaps.entries,
      Covered pw (e.1.tape_no, e.1.tape_cell_state)) :
    AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm2 rr pw ts :=
  matchingWritesCovered_of_compileTapes_combos self products exts pwm pwm0 epw val3 pwm1 pwm2 pw
    rr ts overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hpwm hnt combos hcombos
    (AutomataBuilder.TapeStateCombosSpecs.combosCovered_of_entriesCovered overlaps pw combos
      hcombos (fun k w hkw => hkeys (k, w) hkw))

/-- **The intermediate `WritesOk` from the overlap relation's entries.** -/
theorem writesOk_of_compileTapes_overlaps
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
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (hkeys : ∀ e ∈ overlaps.overlaps.entries,
      Covered pw (e.1.tape_no, e.1.tape_cell_state)) :
    AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm2 rr pw ts :=
  writesOk_of_compileTapes_combos self products exts pwm pwm0 epw val3 pwm1 pwm2 pw rr ts
    overlaps pre0 pre hnew hspawn hpass hbuild h1 h2 hpwm hnt combos hcombos
    (AutomataBuilder.TapeStateCombosSpecs.combosCovered_of_entriesCovered overlaps pw combos
      hcombos (fun k w hkw => hkeys (k, w) hkw))

end

end AutomataBuilder.SameWritesEndpointCombosSpecs
