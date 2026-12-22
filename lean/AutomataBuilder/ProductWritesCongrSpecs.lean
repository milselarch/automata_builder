/-
**`ProductWritesMap::get` is invariant under `MultiTapeProduct`'s `Eq`.**

The container side of the combo step's write residue answers by *comparing*:
`ProductWritesMap::get` is the `indexmap` scan `_getGo` over the binding list, with the
`Equivalent::Blanket` instance (borrow, then `MultiTapeProduct`'s `PartialEq`).  So a successful
lookup names a binding that agrees with the query only up to that comparison, and any fact about
the *lookup's value* is a fact about a binding of a product that compares equal to the query.

Session 100 characterized that comparison (`ProductEqSpecs.eqMTP_iff`: `eqMTP a b = ok true ↔
a._terms.val.map termKey = b._terms.val.map termKey`).  This module transports it through the
scan:

    eqMTP x y = ok true  ⟹  get pwm x = get pwm y            (get_congr)

which is what lets a statement about the *stored* representative (`∀ p ∈ L, WritesIn pwm pw p`,
s100's `StoredWritesCovered`) be read at a query that is only `Eq`-equal to a stored product — the
gap s99 left on the `ReachableWritesCovered` route ("a `pwm.get`-congruence lemma").

The scan's step needs only that the comparison *answers the same* on `x` and on `y`, and that is
decided equality of `termKey` (`eq_true_congr`): a comparison with `y` is `true` exactly when the
query's `termKey` equals the binding's, which `x`'s does too.
-/
import AutomataBuilder.ProductEqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesCongrSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-- The `indexmap` scan's comparison: `Equivalent::Blanket` over `MultiTapeProduct`'s `Eq`. -/
abbrev BlanketInst : equivalent.Equivalent MTP MTP :=
  equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)

open AutomataBuilder.ProductEqSpecs (termKey eqMTP_iff)
open AutomataBuilder.LoadProductsContentsSpecs (eqMTP)

theorem eqMTP_total (a b : MTP) : ∃ r, eqMTP a b = Result.ok r :=
  AutomataBuilder.ProductWritesSpecs.mtp_eq_total a b

/-- **The comparison answers the same on `Eq`-equal queries.**  `eqMTP x k` is `true` exactly when
`termKey x = termKey k`, which (given `termKey x = termKey y`) is `eqMTP y k`'s condition. -/
theorem eq_true_congr {x y k : MTP} (h : eqMTP x y = Result.ok true) :
    eqMTP x k = eqMTP y k := by
  obtain ⟨b, hb⟩ := eqMTP_total y k
  cases b with
  | true =>
    rw [hb]
    exact eqMTP_iff x k |>.2 (((eqMTP_iff x y).1 h).trans ((eqMTP_iff y k).1 hb))
  | false =>
    rw [hb]
    obtain ⟨c, hc⟩ := eqMTP_total x k
    cases c with
    | false => exact hc
    | true =>
      have hk : eqMTP y k = Result.ok true :=
        eqMTP_iff y k |>.2 (((eqMTP_iff x y).1 h).symm.trans ((eqMTP_iff x k).1 hc))
      rw [hb] at hk
      exact absurd hk (by simp)

/-- The scan's comparison on `x` and on `y` (the blanket instance is borrow-then-`eq`). -/
theorem equivalent_congr {x y k : MTP} (h : eqMTP x y = Result.ok true) :
    BlanketInst.equivalent x k = BlanketInst.equivalent y k := by
  simp only [equivalent.Equivalent.Blanket.equivalent, core.borrow.Borrow.Blanket.borrow,
    Aeneas.Std.bind_ok]
  exact eq_true_congr h

/-- **The `indexmap` scan answers the same for `Eq`-equal queries.** -/
theorem getGo_congr {V : Type _} {x y : MTP} (h : eqMTP x y = Result.ok true) :
    ∀ es : List (MTP × V),
      indexmap.map.IndexMap._getGo BlanketInst x es
        = indexmap.map.IndexMap._getGo BlanketInst y es := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    rw [show indexmap.map.IndexMap._getGo BlanketInst x ((k, v) :: rest)
        = Aeneas.Std.bind (BlanketInst.equivalent x k) (fun b =>
            if b then Result.ok (some v)
            else indexmap.map.IndexMap._getGo BlanketInst x rest) from rfl,
      show indexmap.map.IndexMap._getGo BlanketInst y ((k, v) :: rest)
        = Aeneas.Std.bind (BlanketInst.equivalent y k) (fun b =>
            if b then Result.ok (some v)
            else indexmap.map.IndexMap._getGo BlanketInst y rest) from rfl,
      equivalent_congr h, ih]

/-- **`ProductWritesMap::get` is invariant under `Eq`**: two `Eq`-equal queries answer the same
option (and, when it is `some`, the same table). -/
theorem get_congr {x y : MTP} (h : eqMTP x y = Result.ok true) (self : PWM) :
    automata.product_writes_map.ProductWritesMap.get self x
      = automata.product_writes_map.ProductWritesMap.get self y := by
  rw [show automata.product_writes_map.ProductWritesMap.get self x
      = indexmap.map.IndexMap._getGo BlanketInst x
          self.prod_to_state_map.prod_to_state_map.entries from rfl,
    show automata.product_writes_map.ProductWritesMap.get self y
      = indexmap.map.IndexMap._getGo BlanketInst y
          self.prod_to_state_map.prod_to_state_map.entries from rfl]
  exact getGo_congr h self.prod_to_state_map.prod_to_state_map.entries

/-- The same, in the shape a caller has: `termKey`-equality of the two products' terms. -/
theorem get_congr_key {x y : MTP} (h : x._terms.val.map termKey = y._terms.val.map termKey)
    (self : PWM) :
    automata.product_writes_map.ProductWritesMap.get self x
      = automata.product_writes_map.ProductWritesMap.get self y :=
  get_congr (eqMTP_iff x y |>.2 h) self

/-- **A stored binding's table is the query's answer**, up to `Eq`: if `p` is a key of the map's
binding list and `x` compares equal to `p`, then `get` on `x` answers the same as on `p`.  (The
other half — that `get` on a *literal* key answers that key's own value — is not here: the scan
returns the first comparison-true binding, which this module does not identify with `p`.) -/
theorem get_congr_of_mem {x p : MTP} (h : eqMTP x p = Result.ok true) (self : PWM) :
    automata.product_writes_map.ProductWritesMap.get self x
      = automata.product_writes_map.ProductWritesMap.get self p :=
  get_congr h self

end

end AutomataBuilder.ProductWritesCongrSpecs
