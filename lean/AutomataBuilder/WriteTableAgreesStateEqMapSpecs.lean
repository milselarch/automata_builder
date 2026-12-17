/-
**`hwp` from the trie's provenance**: the write-table agreement at a binding, with the trie given as
`reverse_state_eq_map sem req` rather than as an opaque map.

`WriteTableSingletonSpecs.writeTableAgrees_of_reverse_state_eq_map` proves the agreement at a
binding of the map `reverse_state_eq_map` returns, from a `lookupBy`-form of the binding
(`lookupBy mpBEq p pwm.entries = some W`), the *uniqueness* of the output state per `mpBEq`-class
product, and the model-side instantiation `P.writes = [(out.tape_no, out.tape_cell_state)]`.  What
the two top-level theorems of `BuildTransitionsDenotationSpecs`/`BuildTransitionsEnumerationSpecs`
have in hand, however, is *the code's* own read of the product's table — `ProductWritesMap::get`,
i.e. the `indexmap` scan, whose result the prelude consumes as `pw` — and the provenance of `P` in
`sem`.  This module closes both gaps:

* §1–§2 the `indexmap` scan's equality is `mpBEq` with its arguments *swapped*
  (`equivalent q k'`), while `lookupBy` compares `eq k' q`; `termBEq`/`mpBEq` are symmetric, so
  the two scans agree (`lookupEq_eq_lookupBy`).  `MultiTapeProduct`'s `PartialEq` is `mpBEq`
  (`OverlapProductsSpecs.mtp_eq_eq`), so `IndexMap::_getGo` computes `lookupBy` (`lookupBy_of_get`);
* §3 the residue in its final form: `StateEqMapUnique` (one `mpBEq`-class product does not occur in
  two output states' expressions — a determinism hypothesis about `state_eq_map`'s construction,
  see §3's docstring) and `WritesOfState sem P writes` (`P` occurs in `sem` at the state whose pair
  *is* `writes`), and then

      WriteTableAgrees pw tapes (toMProduct P writes) all_tape_nos overlaps ast mtsm

  for the `pw` the code reads out of the map — at *every* binding (the statement does not mention
  the binding's own contents), so `hwp` of the two top-level theorems is no longer a hypothesis.

Sections:

§1  the comparison is symmetric (`termBEq_comm`, `eqList_comm`, `mpBEq_comm`);
§2  `get` computes `lookupBy` (`lookupEq_eq_lookupBy`, `lookupBy_of_get`);
§3  the residue (`StateEqMapUnique`, `WritesOfState`, `writeTableAgrees_of_state_eq_map`,
    `writeTableAgrees_all_bindings`).
-/
import AutomataBuilder.WriteTableSingletonSpecs
import AutomataBuilder.OverlapProductsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.IndexMapSpecs
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.WriteTableAgreesStateEqMapSpecs

abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MState := automata.terms_multitape.MultiTapeState
abbrev MExpr := automata.terms_multitape.MultiTapeExpression
abbrev Sem := indexmap.map.IndexMap MState MExpr std.hash.random.RandomState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev WriteTableAgrees := AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees

/-! ## §1 The comparison is symmetric

`termBEq` decides `position`- and `state`-equality, both symmetric; `mpBEq` is `eqList termBEq`
(elements are compared in order, so the list order is the only thing `eqList` needs to be
symmetric in).  §2 needs this because the `indexmap` scan compares the *query* with the stored key
while `lookupBy` compares the stored key with the query. -/

/-- `decide` transports across an equivalence of propositions.  (`rw [eq_comm]` does *not* work on
`decide (_ = _)`: the motive abstracts an occurrence under a `Decidable` instance, which is not
type-correct.) -/
theorem decide_eq_swap {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]

/-- `termBEq` is symmetric. -/
theorem termBEq_comm (a b : MTerm) :
    AutomataBuilder.MTProductOrdSpecs.termBEq a b
      = AutomataBuilder.MTProductOrdSpecs.termBEq b a := by
  unfold AutomataBuilder.MTProductOrdSpecs.termBEq
  rw [decide_eq_swap (eq_comm (a := b.position) (b := a.position)),
    decide_eq_swap (eq_comm (a := b.state) (b := a.state))]

/-- `eqList` is symmetric, for a symmetric element comparison. -/
theorem eqList_comm {T : Type _} (eq : T → T → Bool) (h : ∀ a b : T, eq a b = eq b a) :
    ∀ (l₁ l₂ : List T), AutomataBuilder.KeyEqSpecs.eqList eq l₁ l₂
      = AutomataBuilder.KeyEqSpecs.eqList eq l₂ l₁ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> rfl
  | cons a t ih =>
    intro l₂
    cases l₂ with
    | nil => rfl
    | cons b bs => simp only [AutomataBuilder.KeyEqSpecs.eqList, h a b, ih bs]

/-- `mpBEq` is symmetric. -/
theorem mpBEq_comm (p q : MTP) :
    AutomataBuilder.MTProductOrdSpecs.mpBEq p q = AutomataBuilder.MTProductOrdSpecs.mpBEq q p := by
  unfold AutomataBuilder.MTProductOrdSpecs.mpBEq
  exact eqList_comm AutomataBuilder.MTProductOrdSpecs.termBEq termBEq_comm _ _

/-! ## §2 `ProductWritesMap::get` computes `lookupBy`

`ProductToStateMap::get` is `IndexMap::get`, i.e. `_getGo` with the `indexmap`'s `Equivalent`
instance — which at the product type is `mpBEq` (`OverlapProductsSpecs.prodEquiv_eq`).  The scan
therefore computes `lookupEq` (§1 of `IndexMapSpecs`), which differs from `lookupBy` only in the
order of the comparison's arguments. -/

/-- **`lookupEq` and `lookupBy` are the same scan**, for a symmetric comparison. -/
theorem lookupEq_eq_lookupBy {K V : Type _} (eq : K → K → Bool)
    (h : ∀ a b : K, eq a b = eq b a) (q : K) :
    ∀ es : List (K × V), lookupEq eq q es = lookupBy eq q es
  | [] => rfl
  | (k', v') :: rest => by
    show (if eq q k' then some v' else lookupEq eq q rest)
        = (if eq k' q then some v' else lookupBy eq q rest)
    rw [h q k', lookupEq_eq_lookupBy eq h q rest]

/-- **The code's read of a product's table *is* the binding-level read.**  `ProductWritesMap::get`
is the `indexmap` scan (`_getGo` at the `Equivalent` instance whose comparison is `mpBEq`), so a
successful `get` returns the very value `lookupBy mpBEq` returns. -/
theorem lookupBy_of_get {pwm : PWM} {p : MTP} {pw : WriteMap}
    (h : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw)) :
    lookupBy AutomataBuilder.MTProductOrdSpecs.mpBEq p
      pwm.prod_to_state_map.prod_to_state_map.entries = some pw := by
  -- unfold `get` into the `indexmap` scan
  have h1 : indexmap.map.IndexMap._getGo AutomataBuilder.OverlapProductsSpecs.ProdEqInst p
      pwm.prod_to_state_map.prod_to_state_map.entries = Result.ok (some pw) := by
    simpa only [automata.product_writes_map.ProductWritesMap.get,
      automata.product_writes_map.ProductToStateMap.get, indexmap.map.IndexMap.get,
      AutomataBuilder.OverlapProductsSpecs.ProdEqInst] using h
  -- the scan computes `lookupEq` (query first)
  have h2 := AutomataBuilder.IndexMapSpecs.indexmap_getGo_eq
    AutomataBuilder.OverlapProductsSpecs.ProdEqInst
    (fun q k' : MTP => AutomataBuilder.MTProductOrdSpecs.mpBEq q k')
    AutomataBuilder.OverlapProductsSpecs.prodEquiv_eq p
    pwm.prod_to_state_map.prod_to_state_map.entries
  rw [h1] at h2
  have h3 : lookupEq (fun q k' : MTP => AutomataBuilder.MTProductOrdSpecs.mpBEq q k') p
      pwm.prod_to_state_map.prod_to_state_map.entries = some pw := by
    simpa using h2.symm
  rw [lookupEq_eq_lookupBy _ mpBEq_comm p _] at h3
  exact h3

/-! ## §3 The residue: the trie's provenance and the output state's uniqueness

The two facts about `state_eq_map` (`sem`) that the agreement needs, stated once each:

* `WritesOfState sem p writes` — `p` (`mpBEq`-class) occurs in an expression of `sem`, and the pair
  `(tape_no, tape_cell_state)` of that expression's output state **is** the model's `writes`.  This
  is the model-side instantiation that §14 of `summaries/claim2_denotation.md` named: `writes` is a
  parameter of `toMProduct`, while the code reads the table out of the trie, and the trie's content
  is `multi_tape_output state` (`src/automata/multi_tape_automata.rs`, `reverse_state_eq_map`);
* `StateEqMapUnique sem` — an `mpBEq`-class product does not occur in the expressions of two
  *different* output states.  Nothing in the tree states this: `sem` is built by
  `MultiTapeTransitionsGroup::generate_equations`, which groups each transition's product under its
  own output state, so the statement holds exactly for an automaton that is deterministic up to
  `mpBEq` (two transitions with `mpBEq`-equal input terms and different outputs would violate it —
  `MultiTapeTransitionsGroup::_insert_transition` checks priorities, not output equality).  It is
  therefore a *determinism residue*, not a consequence of the code. -/

/-- **A product occurs in `sem` at the state whose pair is `writes`.** -/
def WritesOfState (sem : Sem) (p : MTP) (writes : List (TapeNo × CellState)) : Prop :=
  ∃ (out : MState) (expr : MExpr), (out, expr) ∈ sem.entries ∧
    (∃ q ∈ expr.products.deref.val, AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true) ∧
    writes = [(out.tape_no.val, out.tape_cell_state.val)]

/-- **No `mpBEq`-class product occurs in two output states' expressions.** -/
def StateEqMapUnique (sem : Sem) : Prop :=
  ∀ (p : MTP) (out out' : MState) (expr expr' : MExpr),
    (out, expr) ∈ sem.entries → (out', expr') ∈ sem.entries →
    (∃ q ∈ expr.products.deref.val, AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true) →
    (∃ q' ∈ expr'.products.deref.val, AutomataBuilder.MTProductOrdSpecs.mpBEq p q' = true) →
    out = out'

/-- **`WriteTableAgrees` at the product's own table, for a trie built by `reverse_state_eq_map`.**

The two §3 facts discharge the hypotheses of
`WriteTableSingletonSpecs.writeTableAgrees_of_reverse_state_eq_map`, and `lookupBy_of_get` (§2)
turns the code's `ProductWritesMap::get` into the binding-level read that lemma asks for.  Note the
statement does not mention the *binding* (`mtsm` is arbitrary): the agreement is a fact about the
product and its table. -/
theorem writeTableAgrees_of_state_eq_map {sem : Sem} {req : Bool} {pwm : PWM}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    (huniq : StateEqMapUnique sem) {p : MTP} {writes : List (TapeNo × CellState)}
    (horig : WritesOfState sem p writes) {pw : WriteMap}
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw))
    {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {mtsm : MTSM} :
    WriteTableAgrees pw tapes (AutomataBuilder.CompileTapesBridge.toMProduct p writes) all_tape_nos
      overlaps ast mtsm := by
  obtain ⟨out, expr, hmem, hocc, hwr⟩ := horig
  have hW := lookupBy_of_get hget
  have hwrites : (AutomataBuilder.CompileTapesBridge.toMProduct p writes).writes
      = [(out.tape_no.val, out.tape_cell_state.val)] := hwr
  exact AutomataBuilder.WriteTableSingletonSpecs.writeTableAgrees_of_reverse_state_eq_map
    (sem := sem) (req := req) (p := p) (out := out) hrev
    (fun out' expr' hmem' hocc' => (huniq p out out' expr expr' hmem hmem' hocc hocc').symm)
    hwrites hW

/-- **…in the form the step's residue takes**: at every binding of the offset map (at offset `0`,
the only one the step reads), the product's table agrees with its writes.  The binding does not
matter, so this is `writeTableAgrees_of_state_eq_map` with the quantifier added. -/
theorem writeTableAgrees_all_bindings {sem : Sem} {req : Bool} {pwm : PWM}
    (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm))
    (huniq : StateEqMapUnique sem) {p : MTP} {writes : List (TapeNo × CellState)}
    (horig : WritesOfState sem p writes) {pw : WriteMap}
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw))
    {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    (l0 : List (Std.I64 × MTSM)) :
    ∀ q ∈ l0, q.1.val = 0 →
      WriteTableAgrees pw tapes (AutomataBuilder.CompileTapesBridge.toMProduct p writes) all_tape_nos
        overlaps ast q.2 :=
  fun q _ _ =>
    writeTableAgrees_of_state_eq_map (mtsm := q.2) hrev huniq horig hget

end AutomataBuilder.WriteTableAgreesStateEqMapSpecs
