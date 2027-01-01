/-
**The analysis' write map survives its own purge**: `create_optimizations` ends with

    prod_to_state_map := to_unfrozen prev                       -- the same bindings, unfrozen
    ... ← purge_unsatisfiable_products prod_to_state_map attrs -- removes *bindings*
    new_prod_to_state_map := prod_to_state_map

so the map the round hands to the next state (`OverlapRoundCovSplitSpecs.MapAnswersCovered`'s
subject) answers *the same tables* it answered before — the purge only deletes whole bindings.
This module is that container proof, and the shape of the ladder's third component.

| item | content |
|---|---|
| `CoveredBindings` (§1) | **the invariant in the form removal preserves**: every binding's table is covered (`BindingsCovered pw (Bindings pwm)`, `ProductWritesMergeTablesSpecs`) |
| `mapAnswersCovered` (§1) | the *`get`* form the round's step consumes (`MapAnswersCovered`, from the binding form + `get_covered`) — so the ladder carries the removal-stable form |
| `removeGo_sub` / `shift_remove_sub` / `removeProducts_loop_sub` / `removeProducts_sub` / `purge_sub` (§2) | the container facts: an entry of the map `purge` returns is an entry of the map it was handed |
| `to_unfrozen_bindings` (§3) | `to_unfrozen` keeps the binding list |
| **`purge_bindingsCovered`** (§3) | **the step**: the purged map inherits the binding form |

Why the binding form and not the `get` form: `get` scans to the *first* `mpBEq`-equal binding
(`ProductWritesMap.get` is `IndexMap::_getGo` over the binding list), so "the answer at `p` is
covered" is only stable under a removal if the removed binding cannot be the one `get` would have
answered — which for a *duplicate* key would need the map's distinct-key invariant.  At the
*binding* level nothing is lost (`get_covered` turns the binding form into the `get` form with no
side condition), so the ladder carries `CoveredBindings` and converts at the point of use.
-/
import AutomataBuilder.OverlapProductsSpecs
import AutomataBuilder.OverlapWrittenReverseSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws

namespace AutomataBuilder.OverlapMapPurgeSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev SAM :=
  alloc.collections.btree.map.BTreeMap MTS
    automata.product_writes_map.MultiTapeStateAttributes alloc.alloc.Global
abbrev Iter := core.slice.iter.Iter MTP
abbrev ProdIter := indexmap.map.iter.Iter MTP WriteMap
abbrev PSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev P2SEntries := List (MTP × WriteMap)

open AutomataBuilder.ProductWritesMergeTablesSpecs
  (Bindings BindingsCovered TablesCovered Covered get_covered tablesCovered_of_bindingsCovered)
open AutomataBuilder.OverlapWrittenReverseSpecs (MapAnswersCovered)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)

/-! ## §1 The invariant, in the two forms -/

/-- **The ladder's map component**: every binding of the analysis' write map carries a covered
table.  This is `BindingsCovered` at the map's own binding list — the form the purge's deletions
preserve (a deletion drops bindings, it never rewrites one). -/
def CoveredBindings (pw : WriteMap) (pwm : PWM) : Prop :=
  BindingsCovered pw (Bindings pwm)

/-- **`CoveredBindings` gives the `get` form** the round's step consumes
(`OverlapRoundCovSplitSpecs.covR_round_map`'s `hmap`): the scan's answer is a binding of the map,
and `get_covered` reads the binding form at it.  No key invariant is needed — unlike the converse
(`bindingsCovered_of_hval`), which needs distinctness to know *which* binding the scan answers. -/
theorem mapAnswersCovered {pw : WriteMap} {pwm : PWM} (h : CoveredBindings pw pwm) :
    MapAnswersCovered pw pwm :=
  fun p w hget =>
    get_covered (tablesCovered_of_bindingsCovered h) hget

/-- `CoveredBindings` is monotone in the binding list. -/
theorem coveredBindings_of_sub {pw : WriteMap} {es es' : P2SEntries}
    (hsub : ∀ x ∈ es', x ∈ es) (h : BindingsCovered pw es) :
    BindingsCovered pw es' :=
  fun k w hk => h k w (hsub (k, w) hk)

/-! ## §2 The purge's deletions

`purge_unsatisfiable_products` walks the map's products, decides which of them (and which of their
translated variants) became unsatisfiable, and then *removes* those bindings
(`purge_unsatisfiable_products_loop0`'s exhausted branch calls `_remove_products`, a fold of
`ProductToStateMap::shift_remove`).  Nothing else touches the map: the loop threads it unchanged.
So the content is "`_removeGoEquivalent` only drops entries", and the three folds on top of it. -/

/-- **`IndexMap::_removeGoEquivalent` only drops entries.** -/
theorem removeGo_sub {K V Q : Type _} (inst : equivalent.Equivalent Q K) (eq : Q → K → Bool)
    (hf : ∀ (q : Q) (k : K), inst.equivalent q k = Result.ok (eq q k)) (q : Q) :
    ∀ (l : List (K × V)) (o : Option V) (l' : List (K × V)),
      indexmap.map.IndexMap._removeGoEquivalent inst q l = Result.ok (o, l') →
      ∀ x ∈ l', x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro o l' h x hx
    simp only [indexmap.map.IndexMap._removeGoEquivalent, Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hx
    exact absurd hx (List.not_mem_nil)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro o l' h x hx
    rw [show indexmap.map.IndexMap._removeGoEquivalent inst q ((k', v') :: rest)
        = Aeneas.Std.bind (inst.equivalent q k') (fun b =>
            if b then Result.ok (some v', rest)
            else Aeneas.Std.bind (indexmap.map.IndexMap._removeGoEquivalent inst q rest)
              fun pr => Result.ok (pr.1, (k', v') :: pr.2)) from rfl,
      hf q k', Aeneas.Std.bind_ok] at h
    split at h
    · -- the head matches the query: it is dropped
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2] at hx
      exact List.mem_cons_of_mem _ hx
    · -- the head is kept and the tail is scanned
      obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
      obtain ⟨o1, l1⟩ := pr
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2] at hx
      rcases List.mem_cons.mp hx with hx' | hx'
      · rw [hx']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih o1 l1 hpr x hx')

/-- **`ProductToStateMap::shift_remove` only drops entries** (any `indexmap` map). -/
theorem shift_remove_sub {K V S Q H : Type _} (bh : core.hash.BuildHasher S H)
    (hh : core.hash.Hash Q) (inst : equivalent.Equivalent Q K) (eq : Q → K → Bool)
    (hf : ∀ (q : Q) (k : K), inst.equivalent q k = Result.ok (eq q k))
    {m m' : indexmap.map.IndexMap K V S} {q : Q} {o : Option V}
    (h : indexmap.map.IndexMap.shift_remove bh hh inst m q = Result.ok (o, m')) :
    ∀ x ∈ m'.entries, x ∈ m.entries := by
  unfold indexmap.map.IndexMap.shift_remove at h
  obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
  obtain ⟨o1, l1⟩ := pr
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact removeGo_sub inst eq hf q m.entries o1 l1 hpr

/-- The `Equivalent` instance `ProductToStateMap` uses. -/
abbrev ProdEqInst : equivalent.Equivalent MTP MTP :=
  equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (core.borrow.Borrow.Blanket MTP)

/-- **`ProductToStateMap::shift_remove` at the product type.** -/
theorem ptsm_shift_remove_sub {m m' : P2S} {p : MTP} {o : Option WriteMap}
    (h : automata.product_writes_map.ProductToStateMap.shift_remove m p = Result.ok (o, m')) :
    ∀ x ∈ m'.prod_to_state_map.entries, x ∈ m.prod_to_state_map.entries := by
  unfold automata.product_writes_map.ProductToStateMap.shift_remove at h
  obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
  obtain ⟨o1, m1⟩ := pr
  obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [← h2]
  exact shift_remove_sub
    (std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher)
    (automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash)
    ProdEqInst mpBEq
    (fun q k => AutomataBuilder.OverlapProductsSpecs.prodEquiv_eq q k) hpr

/-- **`_remove_products_loop` only drops entries.** -/
theorem removeProducts_loop_sub (l : List MTP) :
    ∀ (iter : Iter) (ptsm : P2S) (ptsm' : P2S),
      iter.slice.val.drop iter.i = l →
      automata.product_writes_map.ProductWritesMap._remove_products_loop iter ptsm
        = Result.ok ptsm' →
      ∀ x ∈ ptsm'.prod_to_state_map.entries, x ∈ ptsm.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter ptsm ptsm' hdrop h
    rw [automata.product_writes_map.ProductWritesMap._remove_products_loop.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter hdrop,
      Aeneas.Std.bind_ok] at h
    rw [Result.ok_injective h]
    intro x hx
    exact hx
  | cons p ps ih =>
    intro iter ptsm ptsm' hdrop h
    have hdrop' : ({ slice := iter.slice, i := iter.i + 1 } : Iter).slice.val.drop (iter.i + 1)
        = ps := by
      simp only [← List.tail_drop, hdrop]
      rfl
    rw [automata.product_writes_map.ProductWritesMap._remove_products_loop.eq_1] at h
    obtain ⟨v, hnext, h⟩ := bind_eq_ok h
    obtain ⟨o, iter1⟩ := v
    rw [AutomataBuilder.ReverseStateEqMapUniqSpecs.next_some iter p ps hdrop] at hnext
    obtain ⟨ho, hi1⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [← ho, ← hi1] at h
    obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
    obtain ⟨o1, ptsm1⟩ := pr
    exact fun x hx => ptsm_shift_remove_sub hpr x (ih _ ptsm1 ptsm' hdrop' h x hx)

/-- **`_remove_products` only drops entries.** -/
theorem removeProducts_sub (ps : Slice MTP) (ptsm : P2S) (ptsm' : P2S)
    (h : automata.product_writes_map.ProductWritesMap._remove_products ptsm ps = Result.ok ptsm') :
    ∀ x ∈ ptsm'.prod_to_state_map.entries, x ∈ ptsm.prod_to_state_map.entries := by
  unfold automata.product_writes_map.ProductWritesMap._remove_products at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hiter' : iter = (⟨ps, 0#usize⟩ : Iter) := by
    rw [show core.slice.Slice.iter ps = Result.ok (⟨ps, 0#usize⟩ : Iter) from rfl] at hiter
    exact (Result.ok_injective hiter).symm
  subst hiter'
  exact removeProducts_loop_sub ps.val ⟨ps, 0#usize⟩ ptsm ptsm' (by simp) h

/-- **`purge_unsatisfiable_products_loop0` only drops entries**: the loop threads the map through
unchanged and deletes the accumulated products when it is exhausted. -/
theorem purgeLoop0_sub (l : List MTP) :
    ∀ (iter : Iter) (ptsm : P2S) (b : Bool) (sam : SAM) (ptd : PSet) (r : core.result.Result PSet PWE)
      (ptsm' : P2S),
      iter.slice.val.drop iter.i = l →
      automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products_loop0
          iter ptsm b sam ptd = Result.ok (r, ptsm') →
      ∀ x ∈ ptsm'.prod_to_state_map.entries, x ∈ ptsm.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter ptsm b sam ptd r ptsm' hdrop h
    rw [automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products_loop0.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter hdrop,
      Aeneas.Std.bind_ok] at h
    dsimp only at h
    obtain ⟨to_remove, hrem, h⟩ := bind_eq_ok h
    obtain ⟨ptsm1, hrm, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact removeProducts_sub (alloc.vec.Vec.deref to_remove) ptsm ptsm1 hrm
  | cons p ps ih =>
    intro iter ptsm b sam ptd r ptsm' hdrop h
    have hdrop' : ({ slice := iter.slice, i := iter.i + 1 } : Iter).slice.val.drop (iter.i + 1)
        = ps := by
      simp only [← List.tail_drop, hdrop]
      rfl
    rw [automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products_loop0.eq_1]
      at h
    obtain ⟨v, hnext, h⟩ := bind_eq_ok h
    obtain ⟨o, iter1⟩ := v
    rw [AutomataBuilder.ReverseStateEqMapUniqSpecs.next_some iter p ps hdrop] at hnext
    obtain ⟨ho, hi1⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [← ho, ← hi1] at h
    obtain ⟨bd, hdec, h⟩ := bind_eq_ok h
    rcases bd with bv | e
    · -- the decision: `true` means this product (and its variants) must go
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h
      by_cases hv : bv = true
      · rw [if_pos hv] at h
        obtain ⟨mtp, hcopy, h⟩ := bind_eq_ok h
        obtain ⟨pr1, hins, h⟩ := bind_eq_ok h
        obtain ⟨u, ptd1⟩ := pr1
        obtain ⟨r1, hget, h⟩ := bind_eq_ok h
        rcases r1 with v1 | e1
        · -- the variants are collected, then the loop continues
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h
          obtain ⟨it2, hit2, h⟩ := bind_eq_ok h
          obtain ⟨ps2, hloop2, h⟩ := bind_eq_ok h
          exact ih _ ptsm b sam ps2 r ptsm' hdrop' h
        · -- the variant scan failed: the map is handed back unchanged
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h
          obtain ⟨r2, hfr, h⟩ := bind_eq_ok h
          obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [← h2]
          intro x hx
          exact hx
      · rw [if_neg hv] at h
        exact ih _ ptsm b sam ptd r ptsm' hdrop' h
    · -- the decision failed: the map is handed back unchanged
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h
      obtain ⟨r1, hfr, h⟩ := bind_eq_ok h
      obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← h2]
      intro x hx
      exact hx

/-- **`purge_unsatisfiable_products` only drops entries** (and, when the map is frozen, answers the
map unchanged). -/
theorem purge_sub (pwm : PWM) (sam : SAM) (r : core.result.Result PSet PWE) (pwm' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products pwm sam
      = Result.ok (r, pwm')) :
    ∀ x ∈ Bindings pwm', x ∈ Bindings pwm := by
  unfold automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products at h
  split at h
  · obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [h2]
    intro x hx
    exact hx
  · obtain ⟨k, hk, h⟩ := bind_eq_ok h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨all_products, hall, h⟩ := bind_eq_ok h
    obtain ⟨ptd, hptd, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
    obtain ⟨r1, ptsm1⟩ := pr
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← h2]
    have hiter' : iter
        = (⟨alloc.vec.Vec.deref all_products, 0#usize⟩ : Iter) := by
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref all_products)
          = Result.ok (⟨alloc.vec.Vec.deref all_products, 0#usize⟩ : Iter) from rfl] at hiter
      exact (Result.ok_injective hiter).symm
    subst hiter'
    exact purgeLoop0_sub all_products.val ⟨alloc.vec.Vec.deref all_products, 0#usize⟩
      pwm.prod_to_state_map pwm.frozen sam ptd r1 ptsm1
      (by
        show (alloc.vec.Vec.deref all_products).val.drop 0 = all_products.val
        simp [alloc.vec.Vec.deref]) hpr

/-! ## §3 The step

`to_unfrozen` copies the record (its `IndexMap` clone is the identity,
`OverlapProductsSpecs.to_unfrozen_spec`), so the only content is `purge_sub`. -/

/-- **`to_unfrozen` keeps the binding list.** -/
theorem to_unfrozen_bindings {pwm pwm0 : PWM}
    (h : automata.product_writes_map.ProductWritesMap.to_unfrozen pwm = Result.ok pwm0) :
    Bindings pwm0 = Bindings pwm := by
  have h' : pwm0 = { prod_to_state_map := pwm.prod_to_state_map, frozen := false } := by
    rw [AutomataBuilder.OverlapProductsSpecs.to_unfrozen_eq pwm] at h
    exact (Result.ok_injective h).symm
  rw [h']

/-- **The round's step for the map component**: the map `create_optimizations` hands on — the
builder's own, unfrozen and purged of the products that became unsatisfiable — answers covered
tables whenever its input did. -/
theorem purge_bindingsCovered {pw : WriteMap} {pwm pwm0 pwm1 : PWM} {sam : SAM}
    {r : core.result.Result PSet PWE}
    (huf : automata.product_writes_map.ProductWritesMap.to_unfrozen pwm = Result.ok pwm0)
    (hpurge : automata.product_writes_map.ProductWritesMap.purge_unsatisfiable_products pwm0 sam
      = Result.ok (r, pwm1))
    (h : CoveredBindings pw pwm) :
    CoveredBindings pw pwm1 := by
  refine coveredBindings_of_sub ?_ h
  intro x hx
  rw [← to_unfrozen_bindings huf]
  exact purge_sub pwm0 sam r pwm1 hpurge x hx

end AutomataBuilder.OverlapMapPurgeSpecs
