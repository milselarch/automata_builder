/-
`KeyUnique` + `BindingsUnique` for `reverse_state_eq_map`'s write map (handover item 1 of
session 38 → 39), the loop half.

`ProductToStateMapUniqSpecs` proved the invariant `UniqBEq` (one binding per `mpBEq`-class, read at
the position) for a *single* insert.  This module carries it through the two loops that build the
map:

```
reverse_state_eq_map state_eq_map req =
  let pwm  ← ProductWritesMap::new                     -- entries := []
  let iter ← IndexMap::iter state_eq_map
  let (pwm1, failure) ← loop0 iter req pwm none         -- one insert per product of every expression
  match failure with | none => Ok pwm1 | some e => Err e
```

* the **inner** loop (`reverse_state_eq_map_loop0_loop0`) walks one expression's products and
  inserts each one;
* the **outer** loop (`reverse_state_eq_map_loop0`) walks `state_eq_map`'s bindings and calls the
  inner loop.

Both are specified in the **equation form** (`= Result.ok (pwm', failure') → UniqBEq …`), not as
`dspec` triples: `ProductToStateMap::insert`'s conflict branch calls `HashMap::index`, which is an
axiom, so the function is not provably total and a `dspec` statement about it is unprovable in that
branch.  The equation form is what the assembly needs anyway (the caller has the map from a `match`
on `reverse_state_eq_map`'s result).

The two loops were **not** done with `dspec_induction`: it builds its motive from the goal's
`∀`-telescope and breaks on loops whose recursive call keeps parameters fixed (the `req`/`out` of
`_loop0_loop0` are captured, so `fixpoint_induct` takes them as constant parameters).  Instead
`eq_1` unfolds one step and the induction is on the iterand's list (`List.drop it.i it.slice.val`
for the slice iterator — the `remaining` of `LoopSpecs` — and `it.entries` for the `indexmap`
iterator), the same recipe as `RemapTermsSpecs.mergeLoop1_eq`.

The `indexmap` iterator's `next` was an axiom (`FunsExternal.lean`); it is now modelled as "take the
head of the remaining binding list", which is what makes the outer loop's step computable.

| item | content |
|---|---|
| `voidPred` / `voidClosure_call_mut` | the void-product closure's value |
| `next_none` / `next_some` | the slice iterator's `next`, at an exhausted / non-exhausted position |
| `productCopy_eq` | `MultiTapeProduct::copy` is the identity (it is a three-clone chain) |
| `inner_insert` | one insert, then the tail call |
| `inner_aux` | **the inner loop inserts only** |
| `iter_next_none` / `iter_next_some` | the `indexmap` iterator's `next` (the model) |
| `outer_aux` | **the outer loop inserts only** |
| `new_eq` / `iter_eq` | `ProductWritesMap::new` is empty, `IndexMap::iter` keeps the binding list |
| `reverse_state_eq_map_uniq` | **the invariant for the map `reverse_state_eq_map` builds** |
| `keyUnique_of_uniq` / `bindingsUnique_of_uniq` | `UniqBEq` ⇒ the two invariants `get_of_bindings` needs |
| `reverse_state_eq_map_unique` | **`KeyUnique` + `BindingsUnique`** for that map |
-/
import AutomataBuilder.ProductToStateMapUniqSpecs
import AutomataBuilder.IteratorSpecs
import AutomataBuilder.RemapTermsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.ProductToStateMapUniqSpecs
open AutomataBuilder.MTProductOrdSpecs

namespace AutomataBuilder.ReverseStateEqMapUniqSpecs

abbrev MP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev MTE := automata.terms_multitape.MultiTapeExpression
abbrev AE := automata.rule_generator_multitape.AutomataError
abbrev MTerm := automata.terms_multitape.MultiTapeTerm

/-- The closure `reverse_state_eq_map` uses to test a term. -/
abbrev VoidClosure := automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure

/-- The predicate the closure computes. -/
def voidPred (x : MTerm) : Bool := x.state.2 = automata.rule_generator.VOID_STATE

theorem voidClosure_call_mut (c : VoidClosure) (x : MTerm) :
    ∃ c' : VoidClosure,
      automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool.call_mut c x
        = Result.ok (voidPred x, c') := by
  refine ⟨(), ?_⟩
  unfold voidPred
  simp only [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool.call_mut,
    Aeneas.Std.bind_ok]

/-- The slice iterator's `next` is `none` on an exhausted iterator. -/
theorem next_none (iter : core.slice.iter.Iter MP)
    (h : iter.slice.val.drop iter.i = []) :
    core.slice.iter.IteratorSliceIter.next iter = Result.ok (none, iter) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have hlen : iter.slice.val.length ≤ iter.i :=
    (List.drop_eq_nil_iff (l := iter.slice.val) (i := iter.i)).mp h
  simp [hlen]

/-- The slice iterator's `next` at a non-exhausted iterator. -/
theorem next_some (iter : core.slice.iter.Iter MP) (p : MP) (ps : List MP)
    (h : iter.slice.val.drop iter.i = p :: ps) :
    core.slice.iter.IteratorSliceIter.next iter
      = Result.ok (some p, { slice := iter.slice, i := iter.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have hlen : iter.i < iter.slice.val.length := by
    rcases Nat.lt_or_ge iter.i iter.slice.val.length with hh | hh
    · exact hh
    · rw [(List.drop_eq_nil_iff (l := iter.slice.val) (i := iter.i)).mpr hh] at h
      simp at h
  have hget : iter.slice[iter.i] = p := by
    have h1 := List.drop_eq_getElem_cons (i := iter.i) (h := hlen)
    rw [h] at h1
    exact ((List.cons.injEq ..).mp h1.symm).1
  split
  · simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq]
    exact ⟨hget, trivial⟩
  · rename_i hneg
    exact absurd hlen hneg



/-- The product "copy" is the identity. -/
theorem productCopy_eq (p : MP) :
    automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy p
      = Result.ok p := by
  obtain ⟨ts, opt, ann⟩ := p
  unfold
    automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
  simp only [AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id, Aeneas.Std.bind_ok,
    automata.terms_multitape.MultiTapeProductFactory.new,
    automata.terms_multitape.MultiTapeProductFactory.spawn_empty,
    alloc.string.String.new,
    automata.terms_multitape.MultiTapeProductFactory.with_terms,
    automata.terms_multitape.MultiTapeProductFactory.Insts.CoreCloneClone.clone,
    AutomataBuilder.RemapTermsSpecs.string_clone_id,
    automata.terms_multitape.MultiTapeProductFactory.with_optimized,
    automata.terms_multitape.MultiTapeProductFactory.with_annotation,
    automata.terms_multitape.MultiTapeProductFactory.to_product,
    core.clone.impls.CloneBool.clone, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rfl

/-- **The insert-then-recurse tail of the loop body**: the map only ever grows by inserts, so the
invariant survives. -/
theorem inner_insert (iter : core.slice.iter.Iter MP) (req : Bool) (ps : List MP) (p : MP)
    (IH : ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE)
        (out : MTS),
      iter.slice.val.drop iter.i = ps →
      UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
          iter req pwm failure out = Result.ok (pwm', f') →
        UniqBEq mpBEq pwm'.prod_to_state_map.prod_to_state_map.entries)
    (pwm : PWM) (failure : Option AE) (out : MTS)
    (hdrop : ({ slice := iter.slice, i := iter.i + 1 } :
      core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = ps)
    (hinv : UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries)
    (pwm' : PWM) (f' : Option AE)
    (h : (do
        let mtp ←
          automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
            p
        let (r, prod_to_state_map1) ←
          automata.product_writes_map.ProductWritesMap.insert pwm mtp out
        match r with
          | core.result.Result.Ok _ =>
            automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
              { slice := iter.slice, i := iter.i + 1 } req prod_to_state_map1 failure out
          | core.result.Result.Err err => do
            let ae ←
              automata.rule_generator_multitape.AutomataError.Insts.CoreConvertFromProductWritesError.from
                err
            automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
              { slice := iter.slice, i := iter.i + 1 } req prod_to_state_map1 (some ae) out)
      = Result.ok (pwm', f')) :
    UniqBEq mpBEq pwm'.prod_to_state_map.prod_to_state_map.entries := by
  obtain ⟨mtp, hcopy, h⟩ := bind_eq_ok h
  obtain ⟨pins, hins, h⟩ := bind_eq_ok h
  obtain ⟨rp, pwm1⟩ := pins
  rw [productCopy_eq] at hcopy
  have hmtp : mtp = p := (Result.ok_injective hcopy).symm
  subst mtp
  have hinv1 := pwmap_insert_uniq pwm p out rp pwm1 hinv hins
  cases rp with
  | Ok u => exact IH _ req pwm1 failure out hdrop hinv1 pwm' f' h
  | Err err =>
    obtain ⟨ae, -, h⟩ := bind_eq_ok h
    exact IH _ req pwm1 (some ae) out hdrop hinv1 pwm' f' h

/-- **The product loop inserts only**: every `Ok` result's map satisfies the invariant. -/
theorem inner_aux (l : List MP) :
    ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE)
      (out : MTS),
      iter.slice.val.drop iter.i = l →
      UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
          iter req pwm failure out = Result.ok (pwm', f') →
        UniqBEq mpBEq pwm'.prod_to_state_map.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter req pwm failure out hdrop hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1,
      next_none iter hdrop, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons p ps ih =>
    intro iter req pwm failure out hdrop hinv pwm' f' h
    have hdrop' : ({ slice := iter.slice, i := iter.i + 1 } :
        core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = ps := by
      simp only [← List.tail_drop, hdrop]
      rfl
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1] at h
    obtain ⟨v, hnext, h⟩ := bind_eq_ok h
    obtain ⟨o, iter1⟩ := v
    rw [next_some iter p ps hdrop] at hnext
    obtain ⟨ho, hi1⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [← ho, ← hi1] at h
    simp at h
    split at h
    · -- the product is processed
      simp only [automata.terms_multitape.MultiTapeProduct.to_flat_terms,
        AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id, core.slice.Slice.iter,
        Aeneas.Std.bind_ok] at h
      obtain ⟨b, it', hall, -⟩ := AutomataBuilder.IteratorSpecs.all_spec
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool
        voidPred voidClosure_call_mut ⟨p._terms.deref, 0⟩ ()
      rw [hall, Aeneas.Std.bind_ok] at h
      simp only [automata.terms_multitape.MultiTapeProduct.get_annotation,
        alloc.string.String.is_empty, AutomataBuilder.MTProductOrdSpecs.product_clone_id,
        Aeneas.Std.bind_ok] at h
      simp at h
      split at h
      · -- the product is void: the map is the tail call's
        exact ih _ req pwm _ out hdrop' hinv pwm' f' h
      · split at h
        · -- annotations required, and empty
          split at h
          · exact ih _ req pwm _ out hdrop' hinv pwm' f' h
          · exact inner_insert iter req ps p ih pwm failure out hdrop' hinv pwm' f' h
        · exact inner_insert iter req ps p ih pwm failure out hdrop' hinv pwm' f' h
    · -- the failure is already set: the map is the tail call's
      exact ih _ req pwm failure out hdrop' hinv pwm' f' h

/-- The `IndexMap` iterator's `next` on an exhausted iterator. -/
theorem iter_next_none (iter : indexmap.map.iter.Iter MTS MTE) (h : iter.entries = []) :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next iter
      = Result.ok (none, iter) := by
  unfold indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  rw [h]

/-- The `IndexMap` iterator's `next` on a non-empty iterator. -/
theorem iter_next_some (iter : indexmap.map.iter.Iter MTS MTE) (p : MTS × MTE)
    (rest : List (MTS × MTE)) (h : iter.entries = p :: rest) :
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next iter
      = Result.ok (some p, { entries := rest }) := by
  unfold indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  rw [h]

/-- **The outer loop inserts only.** -/
theorem outer_aux (l : List (MTS × MTE)) :
    ∀ (iter : indexmap.map.iter.Iter MTS MTE) (req : Bool) (pwm : PWM) (failure : Option AE),
      iter.entries = l →
      UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0
          iter req pwm failure = Result.ok (pwm', f') →
        UniqBEq mpBEq pwm'.prod_to_state_map.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter req pwm failure hent hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_none iter hent, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons p ps ih =>
    obtain ⟨out, expr⟩ := p
    intro iter req pwm failure hent hinv pwm' f' h
    have hent' : ({ entries := ps } :
        indexmap.map.iter.Iter MTS MTE).entries = ps := rfl
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_some iter (out, expr) ps hent, Aeneas.Std.bind_ok] at h
    simp at h
    simp only [automata.terms_multitape.MultiTapeExpression._get_products,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      Aeneas.Std.bind_ok] at h
    obtain ⟨pins, hinner, h⟩ := bind_eq_ok h
    obtain ⟨pwm1, f1⟩ := pins
    have hinv1 : UniqBEq mpBEq pwm1.prod_to_state_map.prod_to_state_map.entries :=
      inner_aux expr.products.deref.val _ req pwm failure out (by simp) hinv pwm1 f1 hinner
    exact ih _ req pwm1 f1 hent' hinv1 pwm' f' h

/-- `UniqBEq` gives `OverlapKeyAssemblySpecs.KeyUnique`. -/
theorem keyUnique_of_uniq {es : List (MP × WriteMap)}
    (hinv : UniqBEq mpBEq es) :
    ∀ (k k' : MP) (pw pw' : WriteMap), (k, pw) ∈ es → (k', pw') ∈ es →
      mpBEq k k' = true → k = k' := by
  intro k k' pw pw' h1 h2 hbeq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h2
  have hij := hinv i j (k, pw) (k', pw') hi hj hbeq
  subst hij
  rw [hi] at hj
  have hp : (k, pw) = (k', pw') := Option.some.inj hj
  exact (Prod.mk.inj hp).1

/-- `UniqBEq` gives `OverlapProductsSpecs.BindingsUnique`. -/
theorem bindingsUnique_of_uniq {es : List (MP × WriteMap)}
    (hinv : UniqBEq mpBEq es) :
    ∀ (k : MP) (v v' : WriteMap), (k, v) ∈ es → (k, v') ∈ es → v = v' := by
  intro k v v' h1 h2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h2
  have hij := hinv i j (k, v) (k, v') hi hj (mpBEq_self k)
  subst hij
  rw [hi] at hj
  have hp : (k, v) = (k, v') := Option.some.inj hj
  exact (Prod.mk.inj hp).2

theorem new_eq (pwm : PWM) (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm) :
    pwm.prod_to_state_map.prod_to_state_map.entries = [] := by
  have h' := h
  unfold automata.product_writes_map.ProductWritesMap.new
    automata.product_writes_map.ProductToStateMap.new
    indexmap.map.IndexMapKVRandomState.new
    std.collections.hash.map.HashMapKVRandomStateGlobal.new at h'
  simp only [Aeneas.Std.bind_ok] at h'
  rw [← Result.ok_injective h']

theorem iter_eq (m : indexmap.map.IndexMap MTS MTE std.hash.random.RandomState)
    (it : indexmap.map.iter.Iter MTS MTE)
    (h : indexmap.map.IndexMap.iter m = Result.ok it) : it.entries = m.entries := by
  rw [show indexmap.map.IndexMap.iter m = Result.ok { entries := m.entries } from rfl] at h
  rw [← Result.ok_injective h]

/-- **The invariant for the map `reverse_state_eq_map` builds.** -/
theorem reverse_state_eq_map_uniq
    (state_eq_map : indexmap.map.IndexMap MTS MTE std.hash.random.RandomState)
    (req : Bool) (pwm : PWM)
    (h : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map state_eq_map req
      = Result.ok (core.result.Result.Ok pwm)) :
    UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries := by
  unfold automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map at h
  obtain ⟨ptsm, hnew, h⟩ := bind_eq_ok h
  obtain ⟨it, hiter, h⟩ := bind_eq_ok h
  obtain ⟨pins, hloop, h⟩ := bind_eq_ok h
  obtain ⟨pwm1, failure⟩ := pins
  have hinit : UniqBEq mpBEq ptsm.prod_to_state_map.prod_to_state_map.entries := by
    rw [new_eq ptsm hnew]
    exact uniq_nil
  have hinv1 : UniqBEq mpBEq pwm1.prod_to_state_map.prod_to_state_map.entries :=
    outer_aux state_eq_map.entries _ req ptsm none (iter_eq state_eq_map it hiter) hinit
      pwm1 failure hloop
  simp at h
  split at h
  · rename_i hnone
    have hp := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp
    exact hinv1
  · rename_i hsome
    simp at h

/-- **`KeyUnique` and `BindingsUnique` for the map `reverse_state_eq_map` builds.** -/
theorem reverse_state_eq_map_unique
    (state_eq_map : indexmap.map.IndexMap MTS MTE std.hash.random.RandomState)
    (req : Bool) (pwm : PWM)
    (h : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map state_eq_map req
      = Result.ok (core.result.Result.Ok pwm)) :
    AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique pwm ∧
      AutomataBuilder.OverlapProductsSpecs.BindingsUnique pwm := by
  have hinv := reverse_state_eq_map_uniq state_eq_map req pwm h
  unfold AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique
    AutomataBuilder.OverlapProductsSpecs.BindingsUnique
  exact ⟨fun k k' pw pw' h1 h2 h3 => keyUnique_of_uniq hinv k k' pw pw' h1 h2 h3,
    fun k v v' h1 h2 => bindingsUnique_of_uniq hinv k v v' h1 h2⟩

end AutomataBuilder.ReverseStateEqMapUniqSpecs
