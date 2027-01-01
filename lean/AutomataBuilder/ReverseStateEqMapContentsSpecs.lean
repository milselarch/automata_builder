/-
The **contents** of the map `reverse_state_eq_map` builds — the write-table half of the trie's
coherence (handover `claim2_session87`, gap 1; `ProductToStateMapContentsSpecs` is the
single-insert half).

`ReverseStateEqMapUniqSpecs` carries `UniqBEq` through the two loops (one binding per `mpBEq`
class).  This module carries the *value* statement instead:

    every pair in a product's write table is the output pair of a binding of `state_eq_map`
    whose expression contains an `mpBEq`-equal product

which is exactly "every stored map is the writes of one state" — s87 §13's missing input, read at
`lookupBy` (so it lines up with `WriteTableAgrees`).

The loops are the same two as in `ReverseStateEqMapUniqSpecs` — the inner one over one
expression's products, the outer one over `state_eq_map`'s bindings — and for the same reason the
statement is in **equation form**: `ProductToStateMap::insert`'s conflict branch calls
`HashMap::index`, an axiom, so no totality statement about these loops is provable.

| item | content |
|---|---|
| `Witnessed` | a table pair is the output pair of a binding whose expression has an `mpBEq`-equal product |
| `InvO` / `InvI` | the two loop invariants (a table's pairs are witnessed; the inner one may also hold the current binding's own pair) |
| `pwmap_insert_class_self` / `…_other` | the step at `ProductWritesMap::insert` (`ProductToStateMapContentsSpecs` §5 through `_insert`/`frozen`) |
| `inner_step` / `inner_aux` | the product loop |
| `outer_aux` | the binding loop |
| `reverse_state_eq_map_contents` | **the statement above**, for the map `reverse_state_eq_map` returns |
| `InvNE` / `inner_ne` / `outer_ne` | the presence half: no binding's table is `[]` (a pure shape fact; the step is `ProductToStateMapContentsSpecs` §6) |
| `reverse_state_eq_map_nonempty` | **no table of the map is empty** |

The two halves together put a binding's table in the shape `WriteTableSingletonSpecs` wants: with
"every pair is `outPair out`" (i.e. `contents` plus a uniqueness hypothesis on the expressions) and
"the table is not `[]`", the table reports `cs` at `out.tape_no` and nothing elsewhere, and
`WriteTableSingletonSpecs.writeTableAgrees_of_contents` turns that into `WriteTableAgrees` given
the model-side instantiation `P.writes = [(out.tape_no.val, out.tape_cell_state.val)]`.
-/
import AutomataBuilder.ReverseStateEqMapUniqSpecs
import AutomataBuilder.ProductToStateMapContentsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.ProductToStateMapUniqSpecs
open AutomataBuilder.MTProductOrdSpecs
open AutomataBuilder.MapSpecs
open AutomataBuilder.ReverseStateEqMapUniqSpecs
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy)
open AutomataBuilder.ProductToStateMapContentsSpecs (lookupBy_congr entryIndexBy_none_of_lookupBy_none
  ptsm_insert_lookup_fresh ptsm_insert_err_occupied ptsm_insert_lookup_nonempty)

namespace AutomataBuilder.ReverseStateEqMapContentsSpecs

abbrev MP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev MTE := automata.terms_multitape.MultiTapeExpression
abbrev AE := automata.rule_generator_multitape.AutomataError
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev Sem := indexmap.map.IndexMap MTS MTE std.hash.random.RandomState
abbrev Entries := List (MP × WriteMap)

/-- The pair a binding of `state_eq_map` writes: its `multi_tape_output`. -/
abbrev outPair (out : MTS) : Std.U16 × Std.U32 := (out.tape_no, out.tape_cell_state)

/-- **A pair of a write table is `Witnessed`** when some binding of `state_eq_map` whose expression
contains an `mpBEq`-equal product writes it. -/
def Witnessed (sem : Sem) (p : MP) (x : Std.U16 × Std.U32) : Prop :=
  ∃ (out : MTS) (expr : MTE), (out, expr) ∈ sem.entries ∧
    (∃ q ∈ expr.products.deref.val, mpBEq p q = true) ∧ x = outPair out

/-- The outer loop's invariant: every pair of every table of the map is witnessed. -/
def InvO (sem : Sem) (p : MP) (es : Entries) : Prop :=
  ∀ W : WriteMap, lookupBy mpBEq p es = some W → ∀ x ∈ W.entries, Witnessed sem p x

/-- The inner loop's invariant: as `InvO`, but a pair may also be the *current* binding's own
output pair, provided the binding's expression holds an `mpBEq`-equal product (which is what the
insert being processed tells us). -/
def InvI (sem : Sem) (p : MP) (out : MTS) (expr : MTE) (es : Entries) : Prop :=
  ∀ W : WriteMap, lookupBy mpBEq p es = some W → ∀ x ∈ W.entries,
    Witnessed sem p x ∨
      (x = outPair out ∧ ∃ q ∈ expr.products.deref.val, mpBEq p q = true)

/-- The outer invariant is the inner one, at the left disjunct. -/
theorem invI_of_invO {sem : Sem} {p : MP} {out : MTS} {expr : MTE} {es : Entries}
    (h : InvO sem p es) : InvI sem p out expr es :=
  fun W hW x hx => Or.inl (h W hW x hx)

/-! ## §1 The step at `ProductWritesMap::insert`

`ProductToStateMapContentsSpecs` §5 states the step at `ProductToStateMap::insert`;
`ProductWritesMap::insert` is `_insert`, which checks `frozen` first (the frozen branch leaves the
map alone) and otherwise calls it with the output state's two fields. -/

/-- **The step, contents form, at the write map's insert.** -/
theorem pwmap_insert_class_self {self : PWM} {product : MP} {ts : MTS}
    {r : core.result.Result Unit PWE} {self' : PWM} {p : MP} (hcls : mpBEq p product = true)
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self')) :
    ∀ (W : WriteMap),
      lookupBy mpBEq p self'.prod_to_state_map.prod_to_state_map.entries = some W →
      ∀ x ∈ W.entries,
        (x ∈ (match lookupBy mpBEq p self.prod_to_state_map.prod_to_state_map.entries with
              | none => ([] : List (Std.U16 × Std.U32))
              | some B => B.entries)) ∨ x = (ts.tape_no, ts.tape_cell_state) := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    intro W hW x hx
    cases hlook : lookupBy mpBEq p self.prod_to_state_map.prod_to_state_map.entries with
    | none => rw [hlook] at hW; cases hW
    | some B =>
      have hBW : B = W := Option.some.inj (by rw [← hlook]; exact hW)
      subst hBW
      exact Or.inl (by simpa [hlook] using hx)
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    exact AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_class_self
      self.prod_to_state_map product ts.tape_no ts.tape_cell_state rp ptsm p hcls hins

/-- **The step, presence form, at the write map's insert.** -/
theorem pwmap_insert_class_other {self : PWM} {product : MP} {ts : MTS}
    {r : core.result.Result Unit PWE} {self' : PWM} {p : MP} (hcls : mpBEq p product = false)
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self')) :
    lookupBy mpBEq p self'.prod_to_state_map.prod_to_state_map.entries
      = lookupBy mpBEq p self.prod_to_state_map.prod_to_state_map.entries := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    rfl
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    exact AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_class_other
      self.prod_to_state_map product ts.tape_no ts.tape_cell_state rp ptsm p hcls hins

/-! ## §2 The product loop -/

/-- **The insert-then-recurse tail**: the insert's step preserves `InvI`. -/
theorem inner_step (sem : Sem) (p : MP) (out : MTS) (expr : MTE)
    (iter : core.slice.iter.Iter MP) (req : Bool) (ps : List MP) (q : MP)
    (hall : ∀ r ∈ q :: ps, r ∈ expr.products.deref.val)
    (IH : ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE),
      iter.slice.val.drop iter.i = ps →
      InvI sem p out expr pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
          iter req pwm failure out = Result.ok (pwm', f') →
        InvI sem p out expr pwm'.prod_to_state_map.prod_to_state_map.entries)
    (pwm : PWM) (failure : Option AE)
    (hdrop : ({ slice := iter.slice, i := iter.i + 1 } :
      core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = ps)
    (hinv : InvI sem p out expr pwm.prod_to_state_map.prod_to_state_map.entries)
    (pwm' : PWM) (f' : Option AE)
    (h : (do
        let mtp ←
          automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
            q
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
    InvI sem p out expr pwm'.prod_to_state_map.prod_to_state_map.entries := by
  obtain ⟨mtp, hcopy, h⟩ := bind_eq_ok h
  obtain ⟨pins, hins, h⟩ := bind_eq_ok h
  obtain ⟨rp, pwm1⟩ := pins
  rw [productCopy_eq] at hcopy
  have hmtp : mtp = q := (Result.ok_injective hcopy).symm
  subst mtp
  have hinv1 : InvI sem p out expr pwm1.prod_to_state_map.prod_to_state_map.entries := by
    intro W hW x hx
    by_cases hcls : mpBEq p q = true
    · have hstep := pwmap_insert_class_self (self := pwm) (product := q) (ts := out)
        (r := rp) (self' := pwm1) (p := p) hcls hins W hW x hx
      rcases hstep with hold | hnew
      · cases hlook : lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries with
        | none => rw [hlook] at hold; exact absurd hold (List.not_mem_nil)
        | some B =>
          refine hinv B ?_ x ?_
          · rw [hlook]
          · rwa [hlook] at hold
      · exact Or.inr ⟨hnew, q, hall q (List.mem_cons_self), hcls⟩
    · have hcls' : mpBEq p q = false := by
        cases hv : mpBEq p q with
        | false => rfl
        | true => exact absurd hv hcls
      have hW' : lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries = some W := by
        rw [← pwmap_insert_class_other (p := p) hcls' hins]
        exact hW
      exact hinv W hW' x hx
  cases rp with
  | Ok u => exact IH _ req pwm1 failure hdrop hinv1 pwm' f' h
  | Err err =>
    obtain ⟨ae, -, h⟩ := bind_eq_ok h
    exact IH _ req pwm1 (some ae) hdrop hinv1 pwm' f' h

/-- **The product loop preserves `InvI`.** -/
theorem inner_aux (sem : Sem) (p : MP) (out : MTS) (expr : MTE) :
    ∀ (l : List MP), (∀ r ∈ l, r ∈ expr.products.deref.val) →
      ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE),
        iter.slice.val.drop iter.i = l →
        InvI sem p out expr pwm.prod_to_state_map.prod_to_state_map.entries →
        ∀ (pwm' : PWM) (f' : Option AE),
          automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
            iter req pwm failure out = Result.ok (pwm', f') →
          InvI sem p out expr pwm'.prod_to_state_map.prod_to_state_map.entries := by
  intro l
  induction l with
  | nil =>
    intro hall iter req pwm failure hdrop hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1,
      next_none iter hdrop, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons q qs ih =>
    intro hall iter req pwm failure hdrop hinv pwm' f' h
    have hall' : ∀ r ∈ qs, r ∈ expr.products.deref.val :=
      fun r hr => hall r (List.mem_cons_of_mem _ hr)
    have hdrop' : ({ slice := iter.slice, i := iter.i + 1 } :
        core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = qs := by
      simp only [← List.tail_drop, hdrop]
      rfl
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1]
      at h
    obtain ⟨v, hnext, h⟩ := bind_eq_ok h
    obtain ⟨o, iter1⟩ := v
    rw [next_some iter q qs hdrop] at hnext
    obtain ⟨ho, hi1⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [← ho, ← hi1] at h
    simp at h
    split at h
    · -- the product is processed
      simp only [automata.terms_multitape.MultiTapeProduct.to_flat_terms,
        AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id, core.slice.Slice.iter,
        Aeneas.Std.bind_ok] at h
      obtain ⟨b, it', hallv, -⟩ := AutomataBuilder.IteratorSpecs.all_spec
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool
        voidPred voidClosure_call_mut ⟨q._terms.deref, 0⟩ ()
      rw [hallv, Aeneas.Std.bind_ok] at h
      simp only [automata.terms_multitape.MultiTapeProduct.get_annotation,
        alloc.string.String.is_empty, AutomataBuilder.MTProductOrdSpecs.product_clone_id,
        Aeneas.Std.bind_ok] at h
      simp at h
      split at h
      · -- the product is void: the map is the tail call's
        exact ih hall' _ req pwm _ hdrop' hinv pwm' f' h
      · split at h
        · -- annotations required, and empty
          split at h
          · exact ih hall' _ req pwm _ hdrop' hinv pwm' f' h
          · exact inner_step sem p out expr iter req qs q hall (ih hall') pwm failure hdrop' hinv pwm' f' h
        · exact inner_step sem p out expr iter req qs q hall (ih hall') pwm failure hdrop' hinv pwm' f' h
    · -- the failure is already set: the map is the tail call's
      exact ih hall' _ req pwm failure hdrop' hinv pwm' f' h

/-! ## §3 The binding loop -/

/-- **The binding loop preserves `InvO`.** -/
theorem outer_aux (sem : Sem) (p : MP) :
    ∀ (l : List (MTS × MTE)),
      ∀ (iter : indexmap.map.iter.Iter MTS MTE) (req : Bool) (pwm : PWM) (failure : Option AE),
        iter.entries = l →
        (∀ pd ∈ iter.entries, pd ∈ sem.entries) →
        InvO sem p pwm.prod_to_state_map.prod_to_state_map.entries →
        ∀ (pwm' : PWM) (f' : Option AE),
          automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0
            iter req pwm failure = Result.ok (pwm', f') →
          InvO sem p pwm'.prod_to_state_map.prod_to_state_map.entries := by
  intro l
  induction l with
  | nil =>
    intro iter req pwm failure hent hsub hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_none iter hent, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons pd ps ih =>
    obtain ⟨out, expr⟩ := pd
    intro iter req pwm failure hent hsub hinv pwm' f' h
    have hent' : ({ entries := ps } : indexmap.map.iter.Iter MTS MTE).entries = ps := rfl
    have hsub' : ∀ pd ∈ ({ entries := ps } : indexmap.map.iter.Iter MTS MTE).entries,
        pd ∈ sem.entries := by
      intro pd' hpd
      exact hsub pd' (by rw [hent]; exact List.mem_cons_of_mem _ hpd)
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_some iter (out, expr) ps hent, Aeneas.Std.bind_ok] at h
    simp at h
    simp only [automata.terms_multitape.MultiTapeExpression._get_products,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      Aeneas.Std.bind_ok] at h
    obtain ⟨pins, hinner, h⟩ := bind_eq_ok h
    obtain ⟨pwm1, f1⟩ := pins
    have hinv1 : InvI sem p out expr pwm1.prod_to_state_map.prod_to_state_map.entries :=
      inner_aux sem p out expr expr.products.deref.val (fun r hr => hr) _ req pwm failure
        (by simp) (invI_of_invO hinv) pwm1 f1 hinner
    refine ih _ req pwm1 f1 hent' hsub' ?_ pwm' f' h
    intro W hW x hx
    rcases hinv1 W hW x hx with h1 | ⟨h1, q, hq, hbq⟩
    · exact h1
    · exact ⟨out, expr, hsub (out, expr) (by rw [hent]; exact List.mem_cons_self),
        ⟨q, hq, hbq⟩, h1⟩

/-! ## §4 The map `reverse_state_eq_map` returns -/

/-- **Every pair of every write table the trie builds is a binding's output pair** — and the
binding's expression contains an `mpBEq`-equal product.  This is s87 §13's "every stored map is the
written tapes of a state whose expression holds the product", read at `lookupBy` (the form
`WriteTableAgrees` compares). -/
theorem reverse_state_eq_map_contents (sem : Sem) (req : Bool) (pwm : PWM)
    (h : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm)) :
    ∀ (p : MP) (W : WriteMap),
      lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries = some W →
      ∀ x ∈ W.entries, Witnessed sem p x := by
  unfold automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map at h
  obtain ⟨ptsm, hnew, h⟩ := bind_eq_ok h
  obtain ⟨it, hiter, h⟩ := bind_eq_ok h
  obtain ⟨pins, hloop, h⟩ := bind_eq_ok h
  obtain ⟨pwm1, failure⟩ := pins
  intro p W hW x hx
  have hinit : InvO sem p ptsm.prod_to_state_map.prod_to_state_map.entries := by
    intro W' hW'
    rw [new_eq ptsm hnew] at hW'
    rw [lookupBy] at hW'
    cases hW'
  have hsub : ∀ pd ∈ it.entries, pd ∈ sem.entries := by
    intro pd hpd
    simpa [← iter_eq sem it hiter] using hpd
  have hinv1 := outer_aux sem p sem.entries it req ptsm none (iter_eq sem it hiter) hsub hinit
    pwm1 failure hloop
  simp at h
  split at h
  · rename_i hnone
    have hp := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp
    exact hinv1 W hW x hx
  · rename_i hsome
    simp at h

/-! ## §5 No empty tables

The other half of "every stored map is the product's writes": a binding's table is never `[]`.
Every binding is created by an insert, and an insert always puts a pair into the table — the only
case that could produce an empty table, a *vacant* entry taking the *conflict* branch, is
impossible (`ProductToStateMapContentsSpecs.ptsm_insert_err_occupied`).

The invariant is a pure shape fact about the map (no `state_eq_map` in it), so the loop inductions
are shorter than §2–§3. -/

/-- Every table in the map is non-empty. -/
def InvNE (es : Entries) : Prop :=
  ∀ (p : MP) (W : WriteMap), lookupBy mpBEq p es = some W → W.entries ≠ []

/-- The step at `ProductWritesMap::insert`. -/
theorem pwmap_insert_nonempty {self : PWM} {product : MP} {ts : MTS}
    {r : core.result.Result Unit PWE} {self' : PWM} {p : MP}
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self'))
    (hpres : ∃ B : WriteMap,
      lookupBy mpBEq p self.prod_to_state_map.prod_to_state_map.entries = some B ∧
        B.entries ≠ []) :
    ∃ W : WriteMap,
      lookupBy mpBEq p self'.prod_to_state_map.prod_to_state_map.entries = some W ∧
        W.entries ≠ [] := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    exact hpres
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    exact AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_lookup_nonempty
      self.prod_to_state_map product ts.tape_no ts.tape_cell_state rp ptsm hins p hpres

/-- **A successful insert at a class the map does not hold gives a non-empty table.**

The frozen branch cannot be the one that applies (it would leave the class absent), and a conflict
branch is impossible for a vacant entry (`ptsm_insert_err_occupied`). -/
theorem pwmap_insert_fresh_table {self : PWM} {product : MP} {ts : MTS}
    {r : core.result.Result Unit PWE} {self' : PWM} (p : MP)
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self'))
    (hbold : lookupBy mpBEq p self.prod_to_state_map.prod_to_state_map.entries = none)
    (hcls : mpBEq p product = true) :
    ∀ (W : WriteMap),
      lookupBy mpBEq p self'.prod_to_state_map.prod_to_state_map.entries = some W →
      W.entries ≠ [] := by
  -- `p` and `product` share their class
  have hnone : lookupBy mpBEq product self.prod_to_state_map.prod_to_state_map.entries = none := by
    rw [← lookupBy_congr hcls self.prod_to_state_map.prod_to_state_map.entries]
    exact hbold
  have hfresh : entryIndexBy mpBEq product self.prod_to_state_map.prod_to_state_map.entries
      = none := entryIndexBy_none_of_lookupBy_none product hnone
  have hother : lookupBy mpBEq p self'.prod_to_state_map.prod_to_state_map.entries
      = lookupBy mpBEq product self'.prod_to_state_map.prod_to_state_map.entries :=
    lookupBy_congr hcls _
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged, so the class would still be absent
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    intro W hW
    rw [hother, hnone] at hW
    cases hW
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    intro W hW
    cases rp with
    | Ok u =>
      have hlook := ptsm_insert_lookup_fresh self.prod_to_state_map product ts.tape_no
        ts.tape_cell_state ptsm hins hfresh
      rw [hother] at hW
      rw [hlook] at hW
      obtain rfl := Option.some.inj hW
      simp
    | Err e =>
      exfalso
      obtain ⟨B, hB⟩ := ptsm_insert_err_occupied self.prod_to_state_map product ts.tape_no
        ts.tape_cell_state e ptsm hins
      rw [hB] at hnone
      cases hnone

/-- The insert-then-recurse tail of the product loop, for `InvNE`. -/
theorem inner_step_ne (iter : core.slice.iter.Iter MP) (req : Bool) (qs : List MP) (q : MP)
    (IH : ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE)
        (out : MTS),
      iter.slice.val.drop iter.i = qs →
      InvNE pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
          iter req pwm failure out = Result.ok (pwm', f') →
        InvNE pwm'.prod_to_state_map.prod_to_state_map.entries)
    (pwm : PWM) (failure : Option AE) (out : MTS)
    (hdrop : ({ slice := iter.slice, i := iter.i + 1 } :
      core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = qs)
    (hinv : InvNE pwm.prod_to_state_map.prod_to_state_map.entries)
    (pwm' : PWM) (f' : Option AE)
    (h : (do
        let mtp ←
          automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
            q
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
    InvNE pwm'.prod_to_state_map.prod_to_state_map.entries := by
  obtain ⟨mtp, hcopy, h⟩ := bind_eq_ok h
  obtain ⟨pins, hins, h⟩ := bind_eq_ok h
  obtain ⟨rp, pwm1⟩ := pins
  rw [productCopy_eq] at hcopy
  have hmtp : mtp = q := (Result.ok_injective hcopy).symm
  subst mtp
  have hinv1 : InvNE pwm1.prod_to_state_map.prod_to_state_map.entries := by
    intro p W hW
    by_cases hcls : mpBEq p q = true
    · cases hbold : lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries with
      | some B =>
        have hpres := pwmap_insert_nonempty (p := p) hins ⟨B, hbold, hinv p B hbold⟩
        obtain ⟨W', hW', hne'⟩ := hpres
        rw [hW'] at hW
        obtain rfl := Option.some.inj hW
        exact hne'
      | none =>
        -- the class is fresh, so the insert (if it happens at all) creates the table
        exact pwmap_insert_fresh_table (p := p) (product := q) (ts := out) (r := rp)
          (self' := pwm1) hins hbold hcls W hW
    · have hcls' : mpBEq p q = false := by
        cases hv : mpBEq p q with
        | false => rfl
        | true => exact absurd hv hcls
      have hW' : lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries = some W := by
        rw [← pwmap_insert_class_other (p := p) hcls' hins]
        exact hW
      exact hinv p W hW'
  cases rp with
  | Ok u => exact IH _ req pwm1 failure out hdrop hinv1 pwm' f' h
  | Err err =>
    obtain ⟨ae, -, h⟩ := bind_eq_ok h
    exact IH _ req pwm1 (some ae) out hdrop hinv1 pwm' f' h

/-- **The product loop keeps every table non-empty.** -/
theorem inner_ne (l : List MP) :
    ∀ (iter : core.slice.iter.Iter MP) (req : Bool) (pwm : PWM) (failure : Option AE) (out : MTS),
      iter.slice.val.drop iter.i = l →
      InvNE pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0
          iter req pwm failure out = Result.ok (pwm', f') →
        InvNE pwm'.prod_to_state_map.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter req pwm failure out hdrop hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1,
      next_none iter hdrop, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons q qs ih =>
    intro iter req pwm failure out hdrop hinv pwm' f' h
    have hdrop' : ({ slice := iter.slice, i := iter.i + 1 } :
        core.slice.iter.Iter MP).slice.val.drop (iter.i + 1) = qs := by
      simp only [← List.tail_drop, hdrop]
      rfl
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0_loop0.eq_1]
      at h
    obtain ⟨v, hnext, h⟩ := bind_eq_ok h
    obtain ⟨o, iter1⟩ := v
    rw [next_some iter q qs hdrop] at hnext
    obtain ⟨ho, hi1⟩ := Prod.mk.inj (Result.ok_injective hnext)
    rw [← ho, ← hi1] at h
    simp at h
    split at h
    · simp only [automata.terms_multitape.MultiTapeProduct.to_flat_terms,
        AutomataBuilder.RemapTermsSpecs.vecMTT_clone_id, core.slice.Slice.iter,
        Aeneas.Std.bind_ok] at h
      obtain ⟨b, it', hallv, -⟩ := AutomataBuilder.IteratorSpecs.all_spec
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool
        voidPred voidClosure_call_mut ⟨q._terms.deref, 0⟩ ()
      rw [hallv, Aeneas.Std.bind_ok] at h
      simp only [automata.terms_multitape.MultiTapeProduct.get_annotation,
        alloc.string.String.is_empty, AutomataBuilder.MTProductOrdSpecs.product_clone_id,
        Aeneas.Std.bind_ok] at h
      simp at h
      split at h
      · exact ih _ req pwm _ out hdrop' hinv pwm' f' h
      · split at h
        · split at h
          · exact ih _ req pwm _ out hdrop' hinv pwm' f' h
          · exact inner_step_ne iter req qs q ih pwm failure out hdrop' hinv pwm' f' h
        · exact inner_step_ne iter req qs q ih pwm failure out hdrop' hinv pwm' f' h
    · exact ih _ req pwm failure out hdrop' hinv pwm' f' h

/-- **The binding loop keeps every table non-empty.** -/
theorem outer_ne (l : List (MTS × MTE)) :
    ∀ (iter : indexmap.map.iter.Iter MTS MTE) (req : Bool) (pwm : PWM) (failure : Option AE),
      iter.entries = l →
      InvNE pwm.prod_to_state_map.prod_to_state_map.entries →
      ∀ (pwm' : PWM) (f' : Option AE),
        automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0
          iter req pwm failure = Result.ok (pwm', f') →
        InvNE pwm'.prod_to_state_map.prod_to_state_map.entries := by
  induction l with
  | nil =>
    intro iter req pwm failure hent hinv pwm' f' h
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_none iter hent, Aeneas.Std.bind_ok] at h
    have hp := Result.ok_injective h
    have h1 : pwm = pwm' := (Prod.mk.inj hp).1
    subst h1
    exact hinv
  | cons pd ps ih =>
    obtain ⟨out, expr⟩ := pd
    intro iter req pwm failure hent hinv pwm' f' h
    have hent' : ({ entries := ps } : indexmap.map.iter.Iter MTS MTE).entries = ps := rfl
    rw [automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map_loop0.eq_1,
      iter_next_some iter (out, expr) ps hent, Aeneas.Std.bind_ok] at h
    simp at h
    simp only [automata.terms_multitape.MultiTapeExpression._get_products,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      Aeneas.Std.bind_ok] at h
    obtain ⟨pins, hinner, h⟩ := bind_eq_ok h
    obtain ⟨pwm1, f1⟩ := pins
    have hinv1 := inner_ne expr.products.deref.val _ req pwm failure out (by simp) hinv pwm1 f1 hinner
    exact ih _ req pwm1 f1 hent' hinv1 pwm' f' h

/-- **No table of the map `reverse_state_eq_map` returns is empty.** -/
theorem reverse_state_eq_map_nonempty (sem : Sem) (req : Bool) (pwm : PWM)
    (h : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
      = Result.ok (core.result.Result.Ok pwm)) :
    ∀ (p : MP) (W : WriteMap),
      lookupBy mpBEq p pwm.prod_to_state_map.prod_to_state_map.entries = some W →
      W.entries ≠ [] := by
  unfold automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map at h
  obtain ⟨ptsm, hnew, h⟩ := bind_eq_ok h
  obtain ⟨it, hiter, h⟩ := bind_eq_ok h
  obtain ⟨pins, hloop, h⟩ := bind_eq_ok h
  obtain ⟨pwm1, failure⟩ := pins
  have hinit : InvNE ptsm.prod_to_state_map.prod_to_state_map.entries := by
    intro p W hW
    rw [new_eq ptsm hnew] at hW
    rw [lookupBy] at hW
    cases hW
  have hinv1 := outer_ne sem.entries it req ptsm none (iter_eq sem it hiter) hinit pwm1 failure hloop
  simp at h
  split at h
  · rename_i hnone
    have hp := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp
    exact hinv1
  · rename_i hsome
    simp at h

end AutomataBuilder.ReverseStateEqMapContentsSpecs
