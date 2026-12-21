/-
The `_apply_matching_product_writes` leaf of residue 1b (`ComboStep`).

`_transition_for_combo` calls `_apply_matching_product_writes pre pwm product writes`, which

1. asks the preexisting-products trie which products of the trie match the product's terms
   (`_load_matching_products`, still a residue: hypothesised, see `LoadProductsTotal`),
2. walks those products and merges each one's write table into the accumulator, recording the
   first *conflicting write* as a `CompileTapesError`,
3. answers `Ok ()` / `Err err` together with the merged write table.

The function never touches the transitions group, so its only obligation towards
`ComboStepTotal` is **totality**: every branch ends in a value.  This module proves exactly that,
with the trie replaced by the one hypothesis `LoadProductsTotal`.

It also proves the leaf's other obligation, the one `ComboStep` needs **with its value pinned**:
that the merge step adds nothing (`cpw = pw`, §7-§10).  That half used to be a hypothesis
(`CompileTapesRefinement.WritesOk`); it is now derived from a statement about the trie's
*contents* (`ComboStepTotalSpecs.MatchingWritesCovered`) -- see §10.

Note (session 11): the pair comparison `Pair.Insts.CoreCmpPartialEqPair.eq` had to be *modelled*
in `FunsExternal.lean` (it was an axiom) — `MultiTapeTerm`'s equality compares its `(u16, u32)`
state through it, so without the model no totality statement about the `IndexMap` lookups could
be proved.
-/
import AutomataBuilder.AddTransitionMapSpecs
import AutomataBuilder.IteratorCollectSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws

/- `core.fmt.rt.Argument` and `core.fmt.Arguments` are `def … := Unit` (Aeneas's model of
the formatting machinery).  Because they are plain `def`s, a term of that type — e.g. the
`ok ()` that `Argument.new_display` returns — is *ill-typed at `instances` transparency*, so
every `simp`/`rw` that unfolds the formatting calls stalls with a bogus type mismatch (the
same trap as `terms_satisfiable_with.closure`, session 10).  Marking them reducible fixes the
transparency; the whole formatting layer is `ok`-valued, so this is what makes
`product_repr`'s totality provable. -/
set_option allowUnsafeReducibility true in
attribute [reducible] core.fmt.Arguments core.fmt.rt.Argument

namespace AutomataBuilder.ProductWritesSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-! ## §1 Totality of the key equalities -/

/-- `List.allM` with a total step is total. -/
theorem allM_total {T : Type _} (f : T → Result Bool) (hf : ∀ x : T, ∃ b, f x = Result.ok b) :
    ∀ l : List T, ∃ b, List.allM f l = Result.ok b := by
  intro l
  induction l with
  | nil => exact ⟨true, rfl⟩
  | cons a t ih =>
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨c, hc⟩ := ih
    cases b with
    | false => exact ⟨false, by simp [List.allM, hb, bind_tc_ok, pure_tc_eq]⟩
    | true => exact ⟨c, by simp [List.allM, hb, hc, bind_tc_ok, pure_tc_eq]⟩

/-- The `(u16, u32)` state comparison is total. -/
theorem pairState_eq_total (a b : Std.U16 × Std.U32) :
    ∃ r, Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32 a b =
      Result.ok r := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [show Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
        (a1, a2) (b1, b2)
      = Aeneas.Std.bind (core.cmp.PartialEqU16.eq a1 b1) (fun b =>
          if b then core.cmp.PartialEqU32.eq a2 b2 else Result.ok false) from rfl]
  rw [AutomataBuilder.KeyEqSpecs.u16_eq, Aeneas.Std.bind_ok]
  split
  · exact ⟨_, AutomataBuilder.KeyEqSpecs.u32_eq a2 b2⟩
  · exact ⟨false, rfl⟩

/-- `MultiTapeTerm`'s equality is total (it compares `position` and `state`). -/
theorem mtt_eq_total (a b : MTT) :
    ∃ r, automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = Result.ok r := by
  rw [show automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = (if a.position = b.position then
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
            a.state b.state
        else Result.ok false) from rfl]
  by_cases h : a.position = b.position
  · rw [if_pos h]
    exact pairState_eq_total a.state b.state
  · rw [if_neg h]
    exact ⟨false, rfl⟩

/-- `MultiTapeProduct`'s equality is total (a `Vec` equality over the terms). -/
theorem mtp_eq_total (a b : MTP) :
    ∃ r, (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq a b
      = Result.ok r := by
  rw [show (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq
        a b
      = alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms from rfl]
  rw [show alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms
      = (if a._terms.length = b._terms.length then
          List.allM (fun (p : MTT × MTT) =>
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq p.1 p.2)
            (List.zip a._terms.val b._terms.val)
        else Result.ok false) from rfl]
  by_cases hl : a._terms.length = b._terms.length
  · rw [if_pos hl]
    exact allM_total _ (fun p => mtt_eq_total p.1 p.2) (List.zip a._terms.val b._terms.val)
  · rw [if_neg hl]
    exact ⟨false, rfl⟩

/-- The blanket `Equivalent` instance's comparison (borrow-then-`eq`) is total. -/
theorem equivalent_total {Q K : Type _} (ei : core.cmp.Eq Q) (bi : core.borrow.Borrow K Q)
    (heq : ∀ (a b : Q), ∃ c, ei.partialEqInst.eq a b = Result.ok c)
    (hb : ∀ k : K, ∃ q : Q, bi.borrow k = Result.ok q) :
    ∀ (q : Q) (k : K), ∃ b, (equivalent.Equivalent.Blanket ei bi).equivalent q k = Result.ok b := by
  intro q k
  obtain ⟨q', hq⟩ := hb k
  obtain ⟨b, hb'⟩ := heq q q'
  refine ⟨b, ?_⟩
  rw [show (equivalent.Equivalent.Blanket ei bi).equivalent q k
      = Aeneas.Std.bind (bi.borrow k) (fun q' => ei.partialEqInst.eq q q') from rfl, hq,
    Aeneas.Std.bind_ok, hb']

/-- `IndexMap::_getGo` is total. -/
theorem getGo_total {K V Q : Type _} (inst : equivalent.Equivalent Q K) (q : Q)
    (h : ∀ (q : Q) (k : K), ∃ b, inst.equivalent q k = Result.ok b) :
    ∀ es : List (K × V), ∃ o, indexmap.map.IndexMap._getGo inst q es = Result.ok o := by
  intro es
  induction es with
  | nil => exact ⟨none, rfl⟩
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨b, hb⟩ := h q k'
    rw [show indexmap.map.IndexMap._getGo inst q ((k', v') :: rest)
        = Aeneas.Std.bind (inst.equivalent q k') (fun b =>
            if b then Result.ok (some v')
            else indexmap.map.IndexMap._getGo inst q rest) from rfl]
    rw [hb, Aeneas.Std.bind_ok]
    cases b with
    | true => exact ⟨some v', rfl⟩
    | false => exact ih

/-! ## §2 `ProductWritesMap::get` -/

/-- **`ProductWritesMap::get` is total.** -/
theorem productWritesMap_get_total (self : PWM) (product : MTP) :
    ∃ o, automata.product_writes_map.ProductWritesMap.get self product = Result.ok o := by
  rw [show automata.product_writes_map.ProductWritesMap.get self product
      = indexmap.map.IndexMap._getGo
          (equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)) product
          self.prod_to_state_map.prod_to_state_map.entries from rfl]
  exact getGo_total _ product
    (equivalent_total automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)
      (fun a b => mtp_eq_total a b) (fun k => ⟨k, rfl⟩))
    self.prod_to_state_map.prod_to_state_map.entries

/-! ## §2b What a successful lookup is a binding of

`ProductWritesSpecs`' residue table needed one more link (session 25): the combo's write table
`pw` is a *binding* of the `ProductWritesMap` the caller read it out of.  The container half of
that link is unconditional — an `indexmap` scan that answers `some v` found `v` in the binding
list — so only the caller's own `get` stays as a hypothesis (`WritesBound`,
`CompileTapesRefinement`). -/

/-- An `indexmap` scan that returns `some v` found that value in the binding list. -/
theorem mem_of_getGo {K V Q : Type _} (inst : equivalent.Equivalent Q K) (q : Q)
    (h : ∀ (q : Q) (k : K), ∃ b, inst.equivalent q k = Result.ok b) :
    ∀ (es : List (K × V)) (v : V),
      indexmap.map.IndexMap._getGo inst q es = Result.ok (some v) → ∃ k, (k, v) ∈ es := by
  intro es
  induction es with
  | nil =>
    intro v hv
    simp [indexmap.map.IndexMap._getGo] at hv
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v hv
    obtain ⟨b, hb⟩ := h q k'
    rw [show indexmap.map.IndexMap._getGo inst q ((k', v') :: rest)
        = Aeneas.Std.bind (inst.equivalent q k') (fun b =>
            if b then Result.ok (some v')
            else indexmap.map.IndexMap._getGo inst q rest) from rfl, hb,
      Aeneas.Std.bind_ok] at hv
    cases b with
    | true =>
      have hvv : v' = v := by
        have h1 : some v' = some v := Result.ok_injective hv
        simpa using h1
      subst hvv
      exact ⟨k', List.mem_cons_self⟩
    | false =>
      obtain ⟨k'', hk''⟩ := ih v hv
      exact ⟨k'', List.mem_cons_of_mem _ hk''⟩

/-- **The container half of `WritesBound`**: a successful `ProductWritesMap::get` names one of the
map's bindings (the stored key, which is the query up to the `indexmap` equivalence). -/
theorem mem_entries_of_get (self : PWM) (product : MTP) (pw : WriteMap) :
    automata.product_writes_map.ProductWritesMap.get self product = Result.ok (some pw) →
      ∃ k : MTP, (k, pw) ∈ self.prod_to_state_map.prod_to_state_map.entries := by
  intro h
  rw [show automata.product_writes_map.ProductWritesMap.get self product
      = indexmap.map.IndexMap._getGo
          (equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)) product
          self.prod_to_state_map.prod_to_state_map.entries from rfl] at h
  exact mem_of_getGo _ product
    (equivalent_total automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)
      (fun a b => mtp_eq_total a b) (fun k => ⟨k, rfl⟩))
    self.prod_to_state_map.prod_to_state_map.entries pw h

/-- **`WritesBound` from the caller's `get`** (the form `WritesOk`'s residue table records). -/
theorem writesBound_of_get (self : PWM) (product : MTP) (pw : WriteMap) :
    automata.product_writes_map.ProductWritesMap.get self product = Result.ok (some pw) →
      AutomataBuilder.CompileTapesRefinement.WritesBound self pw :=
  mem_entries_of_get self product pw

/-! ## §2c Soundness of the key comparison

`ProductWritesMap::get` answers by *comparing* (`_getGo` scans with an `Equivalent`), so a
successful lookup names a stored key that agrees with the query only up to that comparison: the
`true` branch of the `indexmap` scan.  §2b's `mem_of_getGo` discards the comparison; the variants
here keep it, which is what transports a fact stated about the *stored* key to the *queried*
product — at the phase, the terms' whitelisting (`termsWhitelisted_of_entries_eq`).

The comparison is `MultiTapeProduct`'s `PartialEq`: `PartialEqVec` over the terms, with
`MultiTapeTerm`'s own comparison (position and `(tape, state)` pair; not the optimisation flag or
the debug info).  So `ok true` gives statewise equality of the terms — enough for anything stated
about `t.state`. -/

/-- A `true` result of the `allM` scan makes every element pass. -/
theorem allM_true_imp {T : Type _} (f : T → Result Bool) :
    ∀ (l : List T), List.allM f l = Result.ok true → ∀ x ∈ l, f x = Result.ok true := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a t ih =>
    intro h x hx
    rw [List.allM_cons] at h
    obtain ⟨b, hb, hrest⟩ := bind_eq_ok h
    cases b with
    | false => rw [pure_tc_eq] at hrest; simp at hrest
    | true =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · exact ih (by simpa using hrest) x hx'


/-- **The state comparison is sound**: `ok true` is equality. -/
theorem pairState_eq_true (a b : Std.U16 × Std.U32) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32 a b
      = Result.ok true → a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  intro h
  rw [show Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
        (a1, a2) (b1, b2)
      = Aeneas.Std.bind (core.cmp.PartialEqU16.eq a1 b1) (fun b =>
          if b then core.cmp.PartialEqU32.eq a2 b2 else Result.ok false) from rfl,
    AutomataBuilder.KeyEqSpecs.u16_eq, Aeneas.Std.bind_ok] at h
  by_cases h1 : a1 = b1
  · rw [ite_eq_left (by simp [h1]), AutomataBuilder.KeyEqSpecs.u32_eq] at h
    simp only [Result.ok.injEq, decide_eq_true_eq] at h
    rw [h1, h]
  · rw [ite_eq_right (by simp [h1])] at h
    exact absurd h (by simp)

/-- **`MultiTapeTerm`'s equality is sound on the `(tape, state)` pair.**  (The comparison does not
look at the optimisation flag or the debug info.) -/
theorem mtt_eq_true (a b : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = Result.ok true → a.state = b.state := by
  intro h
  rw [show automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = (if a.position = b.position then
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU16 core.cmp.PartialEqU32
            a.state b.state
        else Result.ok false) from rfl] at h
  by_cases hp : a.position = b.position
  · rw [ite_eq_left hp] at h
    exact pairState_eq_true a.state b.state h
  · rw [ite_eq_right hp] at h
    exact absurd h (by simp)

/-- Pointwise equality of a `zip` gives equality of the `map`s (at equal lengths). -/
theorem map_eq_of_zip {α β : Type _} (f : α → β) :
    ∀ (l1 l2 : List α), (∀ p ∈ List.zip l1 l2, f p.1 = f p.2) →
      l1.length = l2.length → l1.map f = l2.map f
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | a :: l1', b :: l2', h, hl => by
    have hz : List.zip (a :: l1') (b :: l2') = (a, b) :: List.zip l1' l2' := List.zip_cons_cons
    have hab : f a = f b := h (a, b) (hz ▸ List.mem_cons_self)
    have htail : ∀ p ∈ List.zip l1' l2', f p.1 = f p.2 := by
      intro p hp
      exact h p (hz ▸ List.mem_cons_of_mem _ hp)
    have hlen : l1'.length = l2'.length := by simpa using hl
    rw [List.map_cons, List.map_cons, hab, map_eq_of_zip f l1' l2' htail hlen]

/-- **`MultiTapeProduct`'s equality is sound on the terms' states.** -/
theorem mtp_states_eq_true (a b : MTP) :
    (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq a b
      = Result.ok true → a._terms.val.map (fun t => t.state) = b._terms.val.map (fun t => t.state) := by
  intro h
  rw [show (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq
        a b
      = alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms from rfl] at h
  rw [show alloc.vec.partial_eq.PartialEqVec.eq
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
          a._terms b._terms
      = (if a._terms.length = b._terms.length then
          List.allM (fun (p : MTT × MTT) =>
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq p.1 p.2)
            (List.zip a._terms.val b._terms.val)
        else Result.ok false) from rfl] at h
  by_cases hl : a._terms.length = b._terms.length
  · rw [ite_eq_left hl] at h
    exact map_eq_of_zip _ _ _ (fun p hp => mtt_eq_true p.1 p.2 (allM_true_imp _ _ h p hp))
      (by simpa using hl)
  · rw [ite_eq_right hl] at h
    exact absurd h (by simp)

/-- **The blanket comparison is sound**: `ok true` on the borrow's image is statewise equality of
the terms. -/
theorem blanket_equivalent_true {P k : MTP} :
    (equivalent.Equivalent.Blanket
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
        (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)).equivalent P k
      = Result.ok true →
      P._terms.val.map (fun t => t.state) = k._terms.val.map (fun t => t.state) := by
  intro h
  rw [show (equivalent.Equivalent.Blanket
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
        (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)).equivalent P k
      = Aeneas.Std.bind
          ((core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct).borrow k)
          (fun q => automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq.partialEqInst.eq P q)
      from rfl,
    show (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct).borrow k
        = Result.ok k from rfl,
    Aeneas.Std.bind_ok] at h
  exact mtp_states_eq_true P k h

/-- A `map` equality names, for every element of the left list, a state-equal element on the right. -/
theorem exists_state_eq_of_map_eq {α : Type _} (f : α → Std.U16 × Std.U32) :
    ∀ {l1 l2 : List α}, l1.map f = l2.map f → ∀ a ∈ l1, ∃ b ∈ l2, f a = f b
  | [], _, _, a, ha => by simp at ha
  | _ :: _, [], h, a, ha => by simp at h
  | x :: l1', y :: l2', h, a, ha => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨hxy, htail⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨b, hb, hfab⟩ := exists_state_eq_of_map_eq f htail a ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hfab⟩

/-- An `indexmap` scan that returns `some v` found the value *and* its key compares `true`. -/
theorem mem_of_getGo_true {K V Q : Type _} (inst : equivalent.Equivalent Q K) (q : Q)
    (h : ∀ (q : Q) (k : K), ∃ b, inst.equivalent q k = Result.ok b) :
    ∀ (es : List (K × V)) (v : V),
      indexmap.map.IndexMap._getGo inst q es = Result.ok (some v) →
      ∃ k, (k, v) ∈ es ∧ inst.equivalent q k = Result.ok true := by
  intro es
  induction es with
  | nil =>
    intro v hv
    simp [indexmap.map.IndexMap._getGo] at hv
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v hv
    obtain ⟨b, hb⟩ := h q k'
    rw [show indexmap.map.IndexMap._getGo inst q ((k', v') :: rest)
        = Aeneas.Std.bind (inst.equivalent q k') (fun b =>
            if b then Result.ok (some v')
            else indexmap.map.IndexMap._getGo inst q rest) from rfl, hb,
      Aeneas.Std.bind_ok] at hv
    cases b with
    | true =>
      have hvv : v' = v := by
        have h1 : some v' = some v := Result.ok_injective hv
        simpa using h1
      subst hvv
      exact ⟨k', List.mem_cons_self, hb⟩
    | false =>
      obtain ⟨k'', hk'', heq⟩ := ih v hv
      exact ⟨k'', List.mem_cons_of_mem _ hk'', heq⟩

/-- **The container half of `WritesBound`, with the comparison**: a successful
`ProductWritesMap::get` names a binding of the map and its key compares `true` with the query. -/
theorem mem_entries_of_get_true (self : PWM) (product : MTP) (pw : WriteMap) :
    automata.product_writes_map.ProductWritesMap.get self product = Result.ok (some pw) →
      ∃ k : MTP, (k, pw) ∈ self.prod_to_state_map.prod_to_state_map.entries ∧
        (equivalent.Equivalent.Blanket
            automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)).equivalent
          product k = Result.ok true := by
  intro h
  rw [show automata.product_writes_map.ProductWritesMap.get self product
      = indexmap.map.IndexMap._getGo
          (equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)) product
          self.prod_to_state_map.prod_to_state_map.entries from rfl] at h
  exact mem_of_getGo_true _ product
    (equivalent_total automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)
      (fun a b => mtp_eq_total a b) (fun k => ⟨k, rfl⟩))
    self.prod_to_state_map.prod_to_state_map.entries pw h

/-! ## §3 One write merge -/

/-- The `Option::map` closure of `merge_write_into` returns its argument. -/
theorem mergeWriteClosure_call_once
    (c : automata.product_writes_map.ProductWritesMap.merge_write_into.closure) (x : Std.U32) :
    automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32.call_once
        c x = Result.ok x := rfl

/-- The `Option::map` closure applied to a `some` is that `some`. -/
theorem optionMap_closure_some (x : Std.U32) :
    core.option.Option.map
        automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
        (some x) () = Result.ok (some x) := by
  unfold core.option.Option.map
  split
  · rename_i v hv
    have h : v = x := by injection hv with h; exact h.symm
    rw [h]
    simp [automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32.call_once]
  · rename_i h
    cases h

/-- The `Option::map` closure applied to a `none` is that `none`. -/
theorem optionMap_closure_none :
    core.option.Option.map
        automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
        (none : Option Std.U32) () = Result.ok none := rfl

/-- Every comparison of `u16` returns a value. -/
theorem totalOrd_u16 : AutomataBuilder.ContainersAeneas.TotalOrd Std.U16 core.cmp.OrdU16 := by
  intro a b
  exact ⟨compare a.val b.val, by simp [core.cmp.OrdU16, liftFun2, core.cmp.impls.OrdU16.cmp]⟩

/-- **`merge_write_into` is total.** -/
theorem merge_write_into_total (writes : WriteMap) (tape_no : Std.U16)
    (tape_cell_state : Std.U32) :
    ∃ r, automata.product_writes_map.ProductWritesMap.merge_write_into
      writes tape_no tape_cell_state = Result.ok r := by
  have hget := AutomataBuilder.MapSpecs.btree_get_eq
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
    totalOrd_u16 AutomataBuilder.MapSpecs.eqU16
    AutomataBuilder.MapSpecs.cmpEq_u16 writes tape_no
  have hinsert : ∀ (w : WriteMap),
      ∃ (old : Option Std.U32) (w' : WriteMap),
        alloc.collections.btree.map.BTreeMap.insert
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16 w tape_no
          tape_cell_state = Result.ok (old, w') := by
    intro w
    exact ⟨(AutomataBuilder.MapSpecs.insertBy AutomataBuilder.MapSpecs.eqU16 tape_no
        tape_cell_state w.entries).1,
      { entries := (AutomataBuilder.MapSpecs.insertBy AutomataBuilder.MapSpecs.eqU16 tape_no
          tape_cell_state w.entries).2 },
      AutomataBuilder.MapSpecs.btree_insert_eq
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
        totalOrd_u16 AutomataBuilder.MapSpecs.eqU16
        AutomataBuilder.MapSpecs.cmpEq_u16 w tape_no tape_cell_state⟩
  rw [show automata.product_writes_map.ProductWritesMap.merge_write_into
      writes tape_no tape_cell_state
      = (do
        let o ← alloc.collections.btree.map.BTreeMap.get
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16 writes tape_no
        let o1 ← core.option.Option.map
          automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
          o ()
        let existing ← lift (core.option.Option.unwrap_or o1 tape_cell_state)
        if existing = tape_cell_state
        then
          let (_, writes1) ←
            alloc.collections.btree.map.BTreeMap.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16 writes
              tape_no tape_cell_state
          Result.ok (none, writes1)
        else Result.ok (some (existing, tape_cell_state), writes)) from rfl]
  rw [hget]
  cases hlk : AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 tape_no
      writes.entries with
  | none =>
    obtain ⟨old, w', hw'⟩ := hinsert writes
    exact ⟨((none : Option (Std.U32 × Std.U32)), w'), by simp [lift, hw']⟩
  | some x =>
    simp only [Aeneas.Std.bind_ok]
    rw [optionMap_closure_some x]
    by_cases h : x = tape_cell_state
    · obtain ⟨old, w', hw'⟩ := hinsert writes
      exact ⟨((none : Option (Std.U32 × Std.U32)), w'), by simp [lift, h, hw']⟩
    · exact ⟨(some (x, tape_cell_state), writes), by simp [lift, h]⟩

/-! ## §4 The rendering chain (`product_repr`, `terms_repr`) -/

/-- `MultiTapeTerm::_to_string` renders the empty string (every formatting leaf is `ok ""`). -/
theorem mtt_to_string_eq (self : MTT) (nm : Str) :
    automata.terms_multitape.MultiTapeTerm.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
      self nm = Result.ok "" := by
  unfold automata.terms_multitape.MultiTapeTerm.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
  simp only []
  simp only [alloc.fmt.format, core.hint.must_use, core.fmt.rt.Argument.new_display,
    core.fmt.Arguments.new]
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  refine Eq.trans (Aeneas.Std.bind_ok _ _) ?_
  rfl

/-- The map closure over the terms is `""`-valued and state-preserving. -/
theorem mttClosure_call_mut
    (c : automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure)
    (x : MTT) :
    automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermString.call_mut
        c x = Result.ok ("", c) := by
  rw [show automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermString.call_mut
        c x
      = (do
        let s ← automata.terms_multitape.MultiTapeTerm.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
          x c
        Result.ok (s, c)) from rfl]
  rw [mtt_to_string_eq, Aeneas.Std.bind_ok]

/-- `MultiTapeProduct::_to_string` renders the empty string. -/
theorem mtp_to_string_eq (self : automata.terms_multitape.MultiTapeProduct) (nm : Str) :
    automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
      self nm = Result.ok "" := by
  unfold automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
  simp only []
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref self._terms)
      = Result.ok ⟨alloc.vec.Vec.deref self._terms, 0#usize⟩ from rfl]
  simp only [core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok]
  have hlen : ((alloc.vec.Vec.deref self._terms).val.map (fun _ => ("" : String))).length
      ≤ Std.Usize.max := by
    simpa using self._terms.slice.property
  have hcoll := AutomataBuilder.IterCollectSpecs.collect_map_slice
      (fnInst := automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermString)
      (φ := fun _ => "") (f := nm)
      (fun x => mttClosure_call_mut nm x)
      (alloc.vec.Vec.deref self._terms) hlen
  rw [show core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter automata.terms_multitape.MultiTapeTerm)
          automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermString)
        (core.iter.traits.collect.FromIteratorVec String)
        ({ iter := { slice := alloc.vec.Vec.deref self._terms, i := ↑0#usize }, f := nm } :
          core.iter.adapters.map.Map
            (core.slice.iter.Iter automata.terms_multitape.MultiTapeTerm)
            automata.terms_multitape.AbstractMultiTapeExpressionMultiTapeProductMultiTapeProductMultiTapeExpression._to_string.closure)
      = Result.ok (alloc.vec.Vec.from
          ((alloc.vec.Vec.deref self._terms).val.map (fun _ => ("" : String))) hlen)
      from hcoll]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- `product_repr` renders the empty string. -/
theorem product_repr_eq (p : MTP) :
    automata.multi_tape_builder.product_repr p = Result.ok "" := by
  rw [show automata.multi_tape_builder.product_repr p
      = automata.terms_multitape.MultiTapeProduct.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression._to_string
          p (toStr "D") from rfl, mtp_to_string_eq]

/-! ## §5 The two loops of `_apply_matching_product_writes` -/

/-- **The inner loop is total**: it walks one product's write table. -/
theorem applyWritesLoop0Loop0_total (multi_tape_prod matching_product : MTP) :
    ∀ (l : List (Std.U16 × Std.U32)) (current : WriteMap)
      (failure : Option automata.multi_tape_builder.CompileTapesError),
      ∃ (cpw : WriteMap) (f : Option automata.multi_tape_builder.CompileTapesError),
        automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0
          { entries := l } multi_tape_prod current failure matching_product = Result.ok (cpw, f) := by
  intro l
  induction l with
  | nil =>
    intro current failure
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := ([] : List (Std.U16 × Std.U32)) } :
            alloc.collections.btree.map.Iter Std.U16 Std.U32)
        = Result.ok (none, { entries := [] }) := rfl
    rw [hnext]
    refine ⟨current, failure, ?_⟩
    simp
  | cons kv rest ih =>
    obtain ⟨tn, tcs⟩ := kv
    intro current failure
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0.eq_1]
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := (tn, tcs) :: rest } :
            alloc.collections.btree.map.Iter Std.U16 Std.U32)
        = Result.ok (some (tn, tcs), { entries := rest }) := rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    by_cases hf : core.option.Option.is_none failure = true
    · rw [if_pos hf]
      obtain ⟨r0, hr0⟩ := merge_write_into_total current tn tcs
      rw [hr0]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      obtain ⟨o1, cpw1⟩ := r0
      cases o1 with
      | none => exact ih cpw1 failure
      | some p1 =>
        obtain ⟨existing, incoming⟩ := p1
        obtain ⟨cpw2, f2, hr⟩ := ih cpw1
          (some (automata.multi_tape_builder.CompileTapesError.ConflictingWrites ""))
        refine ⟨cpw2, f2, ?_⟩
        simp only [product_repr_eq, core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
          alloc.fmt.format, core.hint.must_use]
        simp only [Aeneas.Std.bind_ok]
        show automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0
            { entries := rest } multi_tape_prod cpw1
            (some (automata.multi_tape_builder.CompileTapesError.ConflictingWrites ""))
            matching_product = Result.ok (cpw2, f2)
        exact hr
    · rw [if_neg hf]
      exact ih current failure

/-- **The outer loop is total**: it walks the products of the preexisting trie that the
(hypothesised) trie lookup returned. -/
theorem applyWritesLoop0_total
    (product_writes_map : PWM) (multi_tape_prod : MTP) :
    ∀ (l : List MTP) (current : WriteMap)
      (failure : Option automata.multi_tape_builder.CompileTapesError),
      ∃ (cpw : WriteMap) (f : Option automata.multi_tape_builder.CompileTapesError),
        automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0
          { elems := l } product_writes_map multi_tape_prod current failure
        = Result.ok (cpw, f) := by
  intro l
  induction l with
  | nil =>
    intro current failure
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0.eq_1]
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := ([] : List MTP) } : indexmap.set.iter.Iter MTP)
        = Result.ok (none, { elems := [] }) := rfl
    rw [hnext]
    refine ⟨current, failure, ?_⟩
    simp
  | cons mp rest ih =>
    intro current failure
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0.eq_1]
    have hnext : indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := mp :: rest } : indexmap.set.iter.Iter MTP)
        = Result.ok (some mp, { elems := rest }) := rfl
    rw [hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    by_cases hf : core.option.Option.is_none failure = true
    · rw [if_pos hf]
      obtain ⟨o1, ho1⟩ := productWritesMap_get_total product_writes_map mp
      rw [ho1]
      clear ho1
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      split
      · exact ih current failure
      · rename_i mpw
        rw [show alloc.collections.btree.map.BTreeMap.iter
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone mpw
            = Result.ok { entries := mpw.entries } from rfl]
        simp only [Aeneas.Std.bind_ok]
        obtain ⟨cpw1, f1, hr1⟩ :=
          applyWritesLoop0Loop0_total multi_tape_prod mp mpw.entries current failure
        rw [hr1]
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        obtain ⟨cpw2, f2, hr2⟩ := ih cpw1 f1
        refine ⟨cpw2, f2, ?_⟩
        show automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0
            { elems := rest } product_writes_map multi_tape_prod cpw1 f1 = Result.ok (cpw2, f2)
        exact hr2
    · rw [if_neg hf]
      exact ih current failure

/-! ## §6 The residue, and the function -/

/-- **The named residue** — *proved* since session 96
(`LoadProductsTotalSpecs.loadProductsTotal`, from `Arc::deref`'s totality).
`MultiTapeProductTrie::_load_matching_products` is the one non-structural recursion
(`partial_fixpoint`, over the trie's `Arc` children) on this path; it is *not* used for its value
here, only for the fact that it returns a *value*.  Everything below is proved from this
hypothesis. -/
def LoadProductsTotal
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie) : Prop :=
  ∀ (product : MTP),
    ∃ mps, automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      pre product = Result.ok mps

/-- **`_apply_matching_product_writes` is total** (from the trie residue).  It never touches the
transitions group, so this is its whole content for `ComboStepTotal`. -/
theorem apply_matching_product_writes_total
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    (hload : LoadProductsTotal pre)
    (product_writes_map : PWM) (multi_tape_prod : MTP) (current_product_writes : WriteMap) :
    ∃ (res : core.result.Result Unit automata.multi_tape_builder.CompileTapesError)
      (cpw : WriteMap),
      automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
        pre product_writes_map multi_tape_prod current_product_writes = Result.ok (res, cpw) := by
  obtain ⟨mps, hl⟩ := hload multi_tape_prod
  rw [show automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
      pre product_writes_map multi_tape_prod current_product_writes
      = (do
        let matching_products ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
            pre multi_tape_prod
        let iter ← indexmap.set.IndexSet.iter matching_products
        let (current_product_writes1, failure) ←
          automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0
            iter product_writes_map multi_tape_prod current_product_writes none
        match failure with
        | none => Result.ok (core.result.Result.Ok (), current_product_writes1)
        | some err => Result.ok (core.result.Result.Err err, current_product_writes1)) from rfl]
  rw [hl]
  simp only [Aeneas.Std.bind_ok]
  rw [show indexmap.set.IndexSet.iter mps
      = Result.ok { elems := mps.elems } from rfl]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨cpw, f, hloop⟩ :=
    applyWritesLoop0_total product_writes_map multi_tape_prod mps.elems
      current_product_writes none
  rw [hloop]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  cases f with
  | none =>
    refine ⟨core.result.Result.Ok (), cpw, ?_⟩
    simp [hloop]
  | some err =>
    refine ⟨core.result.Result.Err err, cpw, ?_⟩
    simp [hloop]

/-! ## §7 The pure list fact: inserting a present binding is the identity -/

/-- Inserting a key that is already bound to the same value leaves the association list
alone.  (This is what makes `merge_write_into` a no-op on a coherent write table.) -/
theorem insertBy_lookupBy {K V : Type _} (eq : K → K → Bool)
    (hcomm : ∀ a b : K, eq a b = eq b a) (k : K) (v : V) :
    ∀ es : List (K × V), AutomataBuilder.MapSpecs.lookupBy eq k es = some v →
      AutomataBuilder.MapSpecs.insertBy eq k v es = (some v, es) := by
  intro es
  induction es with
  | nil => intro h; exact absurd h (by simp [AutomataBuilder.MapSpecs.lookupBy])
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    rw [show AutomataBuilder.MapSpecs.lookupBy eq k ((k', v') :: rest)
        = (if eq k' k then some v' else AutomataBuilder.MapSpecs.lookupBy eq k rest) from rfl] at h
    rw [show AutomataBuilder.MapSpecs.insertBy eq k v ((k', v') :: rest)
        = (if eq k k' then (some v', (k', v) :: rest)
            else ((AutomataBuilder.MapSpecs.insertBy eq k v rest).1,
              (k', v') :: (AutomataBuilder.MapSpecs.insertBy eq k v rest).2)) from rfl]
    by_cases he : eq k' k = true
    · have h2 : eq k k' = true := by rw [hcomm k k']; exact he
      simp only [he, h2, ite_true] at h ⊢
      simp only [Option.some.injEq] at h
      rw [h]
    · have h2 : eq k k' = false := by
        rw [hcomm k k']
        cases hh : eq k' k with
        | true => exact absurd hh he
        | false => rfl
      simp only [he, h2, ite_true, ite_false, Bool.false_eq_true] at h ⊢
      rw [ih h]

/-- The same for the concrete `u16` key order. -/
theorem insertBy_lookupBy_u16 (k : Std.U16) (v : Std.U32) :
    ∀ es : List (Std.U16 × Std.U32),
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k es = some v →
      AutomataBuilder.MapSpecs.insertBy AutomataBuilder.MapSpecs.eqU16 k v es = (some v, es) :=
  insertBy_lookupBy _ (fun a b => by simp [AutomataBuilder.MapSpecs.eqU16, eq_comm]) k v

/-! ## §8 The merge step is a no-op on a coherent table -/

/-- **`merge_write_into` of a binding that is already there returns the table unchanged** (and
no conflict).  The written value is the same, so the model's `insert`, which keeps the existing
key and only replaces the value, rebuilds the very same binding list. -/
theorem merge_write_into_present (pw : WriteMap) (tn : Std.U16) (tcs : Std.U32)
    (h : AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 tn pw.entries
      = some tcs) :
    automata.product_writes_map.ProductWritesMap.merge_write_into pw tn tcs =
      Result.ok (none, pw) := by
  rw [show automata.product_writes_map.ProductWritesMap.merge_write_into
      pw tn tcs
      = (do
        let o ← alloc.collections.btree.map.BTreeMap.get
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket Std.U16) core.cmp.OrdU16 core.cmp.OrdU16 pw tn
        let o1 ← core.option.Option.map
          automata.product_writes_map.ProductWritesMap.merge_write_into.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
          o ()
        let existing ← lift (core.option.Option.unwrap_or o1 tcs)
        if existing = tcs
        then
          let (_, writes1) ←
            alloc.collections.btree.map.BTreeMap.insert
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16 pw
              tn tcs
          Result.ok (none, writes1)
        else Result.ok (some (existing, tcs), pw)) from rfl]
  rw [AutomataBuilder.MapSpecs.btree_get_eq
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
    totalOrd_u16 AutomataBuilder.MapSpecs.eqU16
    AutomataBuilder.MapSpecs.cmpEq_u16 pw tn]
  rw [h]
  simp only [Aeneas.Std.bind_ok]
  rw [optionMap_closure_some tcs]
  simp only [Aeneas.Std.bind_ok]
  rw [AutomataBuilder.MapSpecs.btree_insert_eq
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
    totalOrd_u16 AutomataBuilder.MapSpecs.eqU16
    AutomataBuilder.MapSpecs.cmpEq_u16 pw tn tcs]
  rw [insertBy_lookupBy_u16 tn tcs pw.entries h]
  simp [lift]

/-! ## §9 The two loops preserve a coherent accumulator -/

/-- **The inner loop is a no-op on a coherent table**: if every binding of the matching product's
write table is already in `pw` with the same value, walking that table leaves `pw` alone and
records no conflict. -/
theorem applyWritesLoop0Loop0_preserve (multi_tape_prod matching_product : MTP) (pw : WriteMap) :
    ∀ (l : List (Std.U16 × Std.U32)),
      (∀ k v, (k, v) ∈ l →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v) →
      automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0
        { entries := l } multi_tape_prod pw none matching_product =
        Result.ok (pw, none) := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0.eq_1]
    rw [show alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := ([] : List (Std.U16 × Std.U32)) } :
            alloc.collections.btree.map.Iter Std.U16 Std.U32)
        = Result.ok (none, { entries := [] }) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rfl
  | cons kv rest ih =>
    obtain ⟨tn, tcs⟩ := kv
    intro h
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0_loop0.eq_1]
    rw [show alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          ({ entries := (tn, tcs) :: rest } :
            alloc.collections.btree.map.Iter Std.U16 Std.U32)
        = Result.ok (some (tn, tcs), { entries := rest }) from rfl]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [show core.option.Option.is_none (none :
        Option automata.multi_tape_builder.CompileTapesError) = true from rfl]
    simp only [ite_true]
    rw [merge_write_into_present pw tn tcs (h tn tcs (by simp))]
    simp only [Aeneas.Std.bind_ok]
    exact ih (fun k v hkv => h k v (by simp [hkv]))

/-- **The outer loop is a no-op on a coherent table**: if every product the trie hands back has
its write table already contained in `pw`, walking the matching products leaves `pw` alone. -/
theorem applyWritesLoop0_preserve (product_writes_map : PWM) (multi_tape_prod : MTP)
    (pw : WriteMap) :
    ∀ (l : List MTP),
      (∀ mp, mp ∈ l → ∃ w,
        automata.product_writes_map.ProductWritesMap.get product_writes_map mp
            = Result.ok (some w) ∧
        ∀ k v, (k, v) ∈ w.entries →
          AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries
            = some v) →
      automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0
        { elems := l } product_writes_map multi_tape_prod pw none = Result.ok (pw, none) := by
  intro l
  induction l with
  | nil =>
    intro h
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0.eq_1]
    rw [show indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := ([] : List MTP) } : indexmap.set.iter.Iter MTP)
        = Result.ok (none, { elems := [] }) from rfl]
    simp only [Aeneas.Std.bind_ok]
    rfl
  | cons mp rest ih =>
    intro h
    rw [automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0.eq_1]
    rw [show indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
          ({ elems := mp :: rest } : indexmap.set.iter.Iter MTP)
        = Result.ok (some mp, { elems := rest }) from rfl]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [show core.option.Option.is_none (none :
        Option automata.multi_tape_builder.CompileTapesError) = true from rfl]
    simp only [ite_true]
    obtain ⟨w, hget, hw⟩ := h mp (by simp)
    rw [hget]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [show alloc.collections.btree.map.BTreeMap.iter
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone w
        = Result.ok { entries := w.entries } from rfl]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [applyWritesLoop0Loop0_preserve multi_tape_prod mp pw w.entries hw]
    simp only [Aeneas.Std.bind_ok]
    exact ih (fun mp' hmp' => h mp' (by simp [hmp']))

/-! ## §10 The leaf, with its value pinned -/

/-- **`_apply_matching_product_writes` adds nothing when the trie is coherent.**

This is `CompileTapesRefinement.WritesOk`'s `cpw = pw` half, *proved*: the only input is a
content fact about the trie (stated there as `ComboStepTotalSpecs.MatchingWritesCovered`) --
every product the trie returns for the remapped terms has a write table in `pwm`, and every
binding of that table is already in `pw` with the same value.  The two sides are what the caller
builds from the same product list (the trie's keys and the writes map's keys), so this is the
faithfulness of the merge step given that coherence, not a statement about the run's value. -/
theorem apply_matching_product_writes_value
    (pre : automata.multi_tape_product_trie.MultiTapeProductTrie)
    (pwm : PWM) (val : MTP) (pw : WriteMap)
    (mps : indexmap.set.IndexSet MTP std.hash.random.RandomState)
    (hmps : automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products
      pre val = Result.ok mps)
    (h : ∀ mp, mp ∈ mps.elems → ∃ w,
      automata.product_writes_map.ProductWritesMap.get pwm mp = Result.ok (some w) ∧
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries
          = some v) :
    automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
        pre pwm val pw = Result.ok (core.result.Result.Ok (), pw) := by
  rw [show automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes
      pre pwm val pw
      = (do
        let matching_products ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.load_matching_products pre val
        let iter ← indexmap.set.IndexSet.iter matching_products
        let (current_product_writes1, failure) ←
          automata.multi_tape_builder.MultiTapeBuilder._apply_matching_product_writes_loop0
            iter pwm val pw none
        match failure with
        | none => Result.ok (core.result.Result.Ok (), current_product_writes1)
        | some err => Result.ok (core.result.Result.Err err, current_product_writes1)) from rfl]
  rw [hmps]
  simp only [Aeneas.Std.bind_ok]
  rw [show indexmap.set.IndexSet.iter mps = Result.ok { elems := mps.elems } from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [applyWritesLoop0_preserve pwm val pw mps.elems h]
  simp only [Aeneas.Std.bind_ok]
  rfl

end AutomataBuilder.ProductWritesSpecs




