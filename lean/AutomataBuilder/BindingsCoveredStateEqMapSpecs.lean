/-
**The `pwm` half of the value half, read against `state_eq_map`** — the residue of
`ProductWritesEndpointSpecs`' `…_input` headlines, with the analysis' map gone.

Session 108 left the value half with one premise about compiler-built data:

    hpwm : BindingsCovered pw (Bindings pwm)        pwm = self.prod_to_state_map

"every `(tape, state)` the analysis stores for a product is what the query's table `pw` has at that
tape".  `pwm` is not opaque: the builder's field is `MultiTapeAutomata::new`'s map, i.e.
`reverse_state_eq_map sem req` (`Funs.lean`, lines 65:4–81:5), and `hrev` — that provenance — is
already a hypothesis at the top level (`BuildTransitionsDenotationSpecs.productFill_of_denotation`).

`ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents` says every pair of such a map's
tables is the output pair `(out.tape_no, out.tape_cell_state)` of a `state_eq_map` binding whose
expression holds an `mpBEq`-equal product.  So `hpwm` is *exactly* the statement

    WritesCovered pw sem  :=  ∀ (out, expr) ∈ sem.entries, ∀ q ∈ expr.products,
                                Covered pw (out.tape_no, out.tape_cell_state)

— "every product of the automaton's transition relation writes a pair `pw` has" — provided the map
binds one table per class (`reverse_state_eq_map_uniq`, a theorem).  Neither the statement nor its
proof mentions an `indexmap` scan, a `Result` or a merge: it is a statement about `sem`, the
transition relation `MultiTapeTransitionsGroup::generate_equations` builds, at the write table of
*one* product (the query's).  It remains a hypothesis — it is the coherence §36c of
`summaries/claim2_denotation.md` describes (the products a combo can match write what the query
writes, which `build_extended_products_for` checks with `ConflictingWrites` at extension time) — but
it is no longer about a map the compiler built.

| item | content |
|---|---|
| `WritesCovered` | the residue, at `sem` |
| `covered_of_witnessed` | a witnessed pair is covered |
| `lookupBy_of_mem` | the map binds one table per class: an entry *is* what the scan answers |
| **`bindingsCovered_of_state_eq_map`** | **`hpwm`, from `hrev` + `WritesCovered`** |
| `tablesCovered_of_state_eq_map` | the same in `lookupBy mpBEq` form (the merges' invariant) |
| `covered_of_get` | the same at `ProductWritesMap::get`'s answer — `hval`'s own shape |

What the module deliberately does not do: the *converse* (`BindingsCovered` ⟹ `WritesCovered`)
needs "every product of `sem` is a key of `pwm`", which is the insert-side completeness of the two
loops — nothing in the tree states it yet.
-/
import AutomataBuilder.ProductWritesMergeTablesSpecs
import AutomataBuilder.ReverseStateEqMapContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.BindingsCoveredStateEqMapSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev MTE := automata.terms_multitape.MultiTapeExpression
abbrev Sem := indexmap.map.IndexMap MTS MTE std.hash.random.RandomState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

open AutomataBuilder.ProductWritesMergeTablesSpecs (Bindings BindingsCovered TablesCovered Covered)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (mpBEq_symm mpBEq_trans)
open AutomataBuilder.MapSpecs (lookupBy)

/-! ## §0 The residue, at `state_eq_map`

`Covered pw x` is the value half's one assertion about a table entry (`lookupBy eqU16 x.1
pw.entries = some x.2`); at `sem` it reads at the *output pair* of a state, the pair
`reverse_state_eq_map` stores for every product that state's expression holds. -/

/-- **Every product of the transition relation writes a pair the table `pw` has.**  `pw` is one
product's write table (the query's, `ProductWritesMap::get pwm2 P` at the endpoint), and this says
the automaton's writes are consistent with it — §36c's coherence, one map earlier. -/
def WritesCovered (pw : WriteMap) (sem : Sem) : Prop :=
  ∀ (out : MTS) (expr : MTE), (out, expr) ∈ sem.entries →
    ∀ q ∈ expr.products.deref.val, Covered pw (out.tape_no, out.tape_cell_state)

/-- A pair `reverse_state_eq_map` writes is covered: it is *some* state's output pair, and that
state's expression's products are what `WritesCovered` quantifies over. -/
theorem covered_of_witnessed {pw : WriteMap} {sem : Sem} {p : MTP} {x : Std.U16 × Std.U32}
    (h : WritesCovered pw sem)
    (hw : AutomataBuilder.ReverseStateEqMapContentsSpecs.Witnessed sem p x) :
    Covered pw x := by
  obtain ⟨out, expr, hmem, ⟨q, hq, -⟩, hx⟩ := hw
  rw [hx]
  exact h out expr hmem q hq

/-! ## §1 Reading the map's bindings

The map binds one table per `mpBEq`-class (`ReverseStateEqMapUniqSpecs`), so an entry of the binding
list *is* the table the code's own scan answers — this is `lookupEq_eq_some_of_mem_uniq` at the
`lookupBy` form the rest of the value half uses. -/

/-- **A binding's table is what the scan answers.** -/
theorem lookupBy_of_mem {sem : Sem} {req : Bool} {pwm : PWM}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    {k : MTP} {w : WriteMap} (hkw : (k, w) ∈ Bindings pwm) :
    lookupBy mpBEq k (Bindings pwm) = some w := by
  have huniq :=
    AutomataBuilder.ReverseStateEqMapUniqSpecs.reverse_state_eq_map_uniq sem req pwm hrev
  have h := AutomataBuilder.ProductWritesGetSpecs.lookupEq_eq_some_of_mem_uniq mpBEq mpBEq_symm
    (fun a b c h1 h2 => mpBEq_trans h1 h2) (Bindings pwm)
    k k w hkw huniq (mpBEq_self k)
  rw [AutomataBuilder.ProductWritesGetSpecs.lookupEq_eq_lookupBy mpBEq mpBEq_symm k] at h
  exact h

/-- **`BindingsCovered` at the analysis' map, from `sem`** — the residue of
`ProductWritesEndpointSpecs`' `…_input` headlines, with the map discharged. -/
theorem bindingsCovered_of_state_eq_map {sem : Sem} {req : Bool} {pwm : PWM} {pw : WriteMap}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    (hws : WritesCovered pw sem) :
    BindingsCovered pw (Bindings pwm) := by
  intro k w hkw x hx
  have hlook := lookupBy_of_mem hrev hkw
  obtain ⟨out, expr, hmem, hocc, hx'⟩ :=
    AutomataBuilder.ReverseStateEqMapContentsSpecs.reverse_state_eq_map_contents sem req pwm hrev
      k w hlook x hx
  exact covered_of_witnessed hws ⟨out, expr, hmem, hocc, hx'⟩

/-- The same in the `lookupBy mpBEq` form the two merges' invariant takes (`TablesCovered`). -/
theorem tablesCovered_of_state_eq_map {sem : Sem} {req : Bool} {pwm : PWM} {pw : WriteMap}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    (hws : WritesCovered pw sem) :
    TablesCovered pw (Bindings pwm) :=
  AutomataBuilder.ProductWritesMergeTablesSpecs.tablesCovered_of_bindingsCovered
    (bindingsCovered_of_state_eq_map hrev hws)

/-! ## §2 The `get` form

The residue is compared with the analysis' value facts in the shape `hval` had at session 106 — a
statement about `ProductWritesMap::get`'s answer at a *present* product (that is the form
`ProductWritesMergeSpecs.hval_of_merges` splits, and `ProductWritesMergeTablesSpecs.hval_of_bindingsCovered`
converts).  `get` scans by class, so this is `tablesCovered_of_state_eq_map` read at a scan
(`ProductWritesMergeTablesSpecs.get_covered`). -/

/-- **`hval`'s shape, at the analysis' map, from `sem`**: the table `get` answers at a present
product has all its entries in `pw`. -/
theorem covered_of_get {sem : Sem} {req : Bool} {pwm : PWM} {pw : WriteMap}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    (hws : WritesCovered pw sem) :
    ∀ (p : MTP) (h : AutomataBuilder.ProductWritesGetSpecs.KeyPresent pwm p)
      (w : WriteMap),
      automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some w) →
      ∀ x ∈ w.entries, Covered pw x :=
  fun p _ w hget => AutomataBuilder.ProductWritesMergeTablesSpecs.get_covered
    (tablesCovered_of_state_eq_map hrev hws) hget

end

end AutomataBuilder.BindingsCoveredStateEqMapSpecs
