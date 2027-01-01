/-
**The extended-products insert loop — the last stage of the endpoints' `pre`.**

`compile_tapes` builds the trie it hands to `build_transitions_for_product` (the endpoints'
`pre`) in two stages:

1. `compile_tapes_loop1` over the keys of `self.prod_to_state_map`, from `spawn_root`
   (`InsertProductLoopSpecs.compileTapesLoop1_inserts_from_root`);
2. `_insert_extended_products` — for every product and every *extension* of it, insert the
   extension, once per write state of the original product.

This module is stage 2.  Its insert is **guarded**: `_insert_extended_product_write` inserts the
extension into the trie only when the writes-map insert (`ProductWritesMap::insert`) succeeded; on
`Err` the trie is returned unchanged.  So the trie's contents after stage 2 are contained in
"stage 1's products ∪ the extensions", and that is exactly the shape s100's residue consumes
(`MatchingWritesContentsSpecs.storedWritesCovered_of_list` needs `∀ mp, StoredIn pre mp → mp ∈ L`).

Sections:

§0 `_insert_extended_product_write` — the trie component is either `insert_product trie e` (the
   `Ok` branch) or `trie` (all three `Err` branches);
§1 the three nested loops, each as a contents statement (`StoredIn` ⊆ the iterator's products);
§2 `_insert_extended_products` itself, and its composition with stage 1 (`compile_tapes`'s
   `preexisting_products_trie` ⟶ `extended_preexisting_products_trie`).
-/
import AutomataBuilder.InsertProductLoopSpecs
import AutomataBuilder.MultiTapeStatesSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertExtendedProductsSpecs

open AutomataBuilder.InsertProductContentsSpecs (InsertsFrom mem_or_storedIn_of_insertsFrom
  storedIn_insert_product)
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_succ
  remaining_eq_nil_of_ge remaining_length_pos)
open AutomataBuilder.LoadProductsContentsSpecs (StoredIn)

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev Err := automata.multi_tape_builder.CompileTapesError
abbrev ResErr := core.result.Result Unit Err
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev BSetMTS := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev SetIter := indexmap.set.iter.Iter MTP
abbrev BSIter := alloc.collections.btree.set.Iter MTS
abbrev VecIndexSet := alloc.vec.into_iter.IntoIter IndexSet
abbrev ZipIter := core.iter.adapters.zip.Zip (core.slice.iter.Iter MTP) VecIndexSet
abbrev SetIt := indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTP
abbrev BSIt :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTS
abbrev Call :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write
abbrev Loop3 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
abbrev Loop2 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
abbrev Loop1 :=
  automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0

/-! ## §0 The guarded write -/

/-- The zip's step, at the two iterator instances `compile_tapes` uses.  Stated with the full
name everywhere (an `abbrev` is not a `rw` pattern). -/
abbrev zipCall (z : ZipIter) : Result ((Option (MTP × IndexSet)) × ZipIter) :=
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    (core.iter.traits.iterator.IteratorSliceIter MTP)
    (core.iter.traits.iterator.IteratorVecIntoIter IndexSet) z

/-- **Rewriting a bind's argument, at the root.**  `Eq.rec` along an equality of `Result`s may
only be used where the value is the *whole* expression (a subterm of an `ITree.bind` cannot be
rewritten directly); this is the root-level form. -/
theorem bind_arg_eq {α β : Type _} {x y : Result α} {k : α → Result β} {r : β}
    (hx : x = y) (h : Aeneas.Std.bind x k = Result.ok r) :
    Aeneas.Std.bind y k = Result.ok r := by
  rw [← hx]
  exact h

/-- The custom `do` elaborator emits `bind e (uncurry fun a b => …)` for a tuple-destructuring
bind; `ResultLaws.bind_pair_eq_ok` is stated for the `match` form.  This is the `uncurry` form. -/
theorem bind_uncurry_eq_ok {α β γ : Type _} {x : Result (α × β)}
    {k : α → β → Result γ} {y : γ}
    (h : Aeneas.Std.bind x (Aeneas.Std.uncurry k) = Result.ok y) :
    ∃ a b, x = Result.ok (a, b) ∧ k a b = Result.ok y := by
  obtain ⟨p, hx, hy⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a, b⟩ := p
  exact ⟨a, b, hx, by simpa using hy⟩

/-- **The guarded write's trie component**: it is either the insert's result (the `Ok` branch of
the writes-map insert) or the input trie (every `Err` branch).  So a product stored afterwards is
the extension, or was stored before. -/
theorem insertExtWrite_contents (self : MTB) (epw : PWM) (trie : Trie) (e : MTP) (w : MTS) :
    ∀ (r : ResErr) (epw' : PWM) (trie' : Trie),
      Call self epw trie e w = Result.ok (r, epw', trie') →
      ∀ mp, StoredIn trie' mp → mp = e ∨ StoredIn trie mp := by
  intro r epw' trie' h mp hm
  rw [show Call self epw trie e w = (do
      let mtp ← automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone e
      let (insert_res, epw1) ←
        automata.product_writes_map.ProductWritesMap.insert epw mtp w
      match insert_res with
      | core.result.Result.Ok _ =>
        let trie1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product trie e
        Result.ok (core.result.Result.Ok (), epw1, trie1)
      | core.result.Result.Err err =>
        let pwe ←
          automata.product_writes_map.ProductWritesError.Insts.CoreCloneClone.clone err
        match pwe with
        | automata.product_writes_map.ProductWritesError.ConflictingOutput product _ _ _ _ =>
          let writing_transitions ←
            indexmap.map.IndexMapKVRandomState.new
              automata.multi_tape_transition.MultiTapeTransition
              (alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
          let iter ←
            automata.multi_tape_transition.MultiTapeTransitionsGroup.iter_transitions
              self.transitions_group
          let writing_transitions1 ←
            automata.multi_tape_builder.MultiTapeBuilder._insert_extended_product_write_loop
              iter self.prod_to_state_map product writing_transitions
          Result.ok (core.result.Result.Err
            (automata.multi_tape_builder.CompileTapesError.ExtendedProductOutputConflict
              writing_transitions1 err), epw1, trie)
        | automata.product_writes_map.ProductWritesError.Frozen =>
          let cte ←
            automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromProductWritesError.from
              err
          Result.ok (core.result.Result.Err cte, epw1, trie)
        | automata.product_writes_map.ProductWritesError.MissingProduct _ =>
          let cte ←
            automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromProductWritesError.from
              err
          Result.ok (core.result.Result.Err cte, epw1, trie)) from rfl] at h
  rw [AutomataBuilder.InsertProductTotalSpecs.mtp_clone_id e, Aeneas.Std.bind_ok] at h
  obtain ⟨ins, epw1, hins, h⟩ := bind_uncurry_eq_ok h
  cases ins with
  | Ok u =>
    obtain ⟨trie1, htrie1, hfin⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
    obtain ⟨-, -, rfl⟩ := hfin
    exact storedIn_insert_product trie e trie1 htrie1 mp hm
  | Err err =>
    obtain ⟨pwe, hpwe, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    split at h
    · -- ConflictingOutput: three binds that do not touch the trie
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact Or.inr hm
    · -- Frozen
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact Or.inr hm
    · -- MissingProduct
      obtain ⟨_, _, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact Or.inr hm

/-! ## §1 The iterator views -/

/-- The BTreeSet iterator yields its `elems` list.  Stated with the full instance name so that it
is a `rw` pattern (an `abbrev` for the instance does not match). -/
theorem bsNext_nil :
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (⟨[]⟩ : BSIter) = Result.ok (none, (⟨[]⟩ : BSIter)) := rfl

theorem bsNext_cons (x : MTS) (xs : List MTS) :
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (⟨x :: xs⟩ : BSIter) = Result.ok (some x, (⟨xs⟩ : BSIter)) := rfl

/-- The `IndexSet` iterator yields its `elems` list. -/
theorem setNext_nil :
    indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (⟨[]⟩ : SetIter) = Result.ok (none, (⟨[]⟩ : SetIter)) := rfl

theorem setNext_cons (x : MTP) (xs : List MTP) :
    indexmap.set.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (⟨x :: xs⟩ : SetIter) = Result.ok (some x, (⟨xs⟩ : SetIter)) := rfl

theorem btreeIter_eq (m : BSetMTS) :
    alloc.collections.btree.set.BTreeSet.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone m
      = Result.ok (⟨m.elems⟩ : BSIter) := rfl

theorem indexSetIter_eq (m : IndexSet) :
    indexmap.set.IndexSet.iter m = Result.ok (⟨m.elems⟩ : SetIter) := rfl

/-- The pairs a zip of the product slice and the extension vector has not produced yet. -/
def zipRemaining (z : ZipIter) : List (MTP × IndexSet) :=
  List.zip (remaining z.fst) z.snd.val

/-- A non-empty zip's remaining pairs split into a head and a tail on both sides. -/
theorem zipRemaining_cons {z : ZipIter} {p : MTP} {e : IndexSet}
    {rest : List (MTP × IndexSet)} (h : zipRemaining z = (p, e) :: rest) :
    ∃ xs ys, remaining z.fst = p :: xs ∧ z.snd.val = e :: ys ∧ rest = List.zip xs ys := by
  unfold zipRemaining at h
  cases hf : remaining z.fst with
  | nil => rw [hf] at h; simp at h
  | cons q qs =>
    cases hs : z.snd.val with
    | nil => rw [hf, hs] at h; simp at h
    | cons r rs =>
      rw [hf, hs, List.zip_cons_cons] at h
      simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨qs, rs, rfl, rfl, rfl⟩

/-- A slice iterator's step, with the remaining list made explicit. -/
theorem sliceNext_cons (it : core.slice.iter.Iter MTP) (p : MTP) (xs : List MTP)
    (h : remaining it = p :: xs) :
    ∃ it', core.slice.iter.IteratorSliceIter.next it = Result.ok (some p, it') ∧
      remaining it' = xs := by
  have hne : ¬ remaining it = [] := by rw [h]; simp
  have hlt : it.i < it.slice.len := by
    by_contra hge
    exact hne (remaining_eq_nil_of_ge hge)
  have hcons := remaining_cons it hlt
  rw [h] at hcons
  obtain ⟨hval, hxs⟩ := List.cons.inj hcons
  refine ⟨⟨it.slice, it.i + 1⟩, ?_, ?_⟩
  · unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left hlt]
    show Result.ok (some (it.slice[it.i]),
        (⟨it.slice, it.i + 1⟩ : core.slice.iter.Iter MTP))
      = Result.ok (some p, (⟨it.slice, it.i + 1⟩ : core.slice.iter.Iter MTP))
    rw [← hval]
  · exact hxs.symm

/-- The zip's step, from the remaining pairs. -/
theorem zipNext_cons {z : ZipIter} {p : MTP} {e : IndexSet}
    {rest : List (MTP × IndexSet)} (h : zipRemaining z = (p, e) :: rest) :
    ∃ z', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter MTP)
        (core.iter.traits.iterator.IteratorVecIntoIter IndexSet) z
      = Result.ok (some (p, e), z') ∧ zipRemaining z' = rest := by
  obtain ⟨xs, ys, hf, hs, hrest⟩ := zipRemaining_cons h
  obtain ⟨fst', hfnext, hfrem⟩ := sliceNext_cons z.fst p xs hf
  obtain ⟨snd', hsnext, hsval⟩ := AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons
    z.snd e ys hs
  have hfnext' : (core.iter.traits.iterator.IteratorSliceIter MTP).next z.fst
      = Result.ok (some p, fst') := hfnext
  have hsnext' : (core.iter.traits.iterator.IteratorVecIntoIter IndexSet).next z.snd
      = Result.ok (some e, snd') := hsnext
  refine ⟨⟨fst', snd'⟩, ?_, ?_⟩
  · unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    rw [hfnext', Aeneas.Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hsnext, Aeneas.Std.bind_ok]
    simp only [uncurry_apply_pair]
  · unfold zipRemaining
    rw [hfrem, hsval, hrest]

/-- The zip's step on an exhausted pair list. -/
theorem zipNext_nil {z : ZipIter} (h : zipRemaining z = []) :
    ∃ z', core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter MTP)
        (core.iter.traits.iterator.IteratorVecIntoIter IndexSet) z
      = Result.ok (none, z') := by
  unfold zipRemaining at h
  cases hf : remaining z.fst with
  | nil =>
    have hge : ¬ z.fst.i < z.fst.slice.len := by
      intro hlt
      have hpos := remaining_length_pos z.fst hlt
      rw [hf] at hpos
      simp at hpos
    have hfnext0 : core.slice.iter.IteratorSliceIter.next z.fst
        = Result.ok (none, z.fst) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_right hge]
    have hfnext : (core.iter.traits.iterator.IteratorSliceIter MTP).next z.fst
        = Result.ok (none, z.fst) := hfnext0
    refine ⟨⟨z.fst, z.snd⟩, ?_⟩
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    rw [hfnext, Aeneas.Std.bind_ok]
    simp only [uncurry_apply_pair]
  | cons q qs =>
    cases hs : z.snd.val with
    | nil =>
      obtain ⟨fst', hfnext, -⟩ := sliceNext_cons z.fst q qs hf
      have hfnext' : (core.iter.traits.iterator.IteratorSliceIter MTP).next z.fst
          = Result.ok (some q, fst') := hfnext
      have hsnext : alloc.vec.into_iter.IteratorIntoIter.next z.snd
          = Result.ok (none, z.snd) :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil z.snd hs
      refine ⟨⟨fst', z.snd⟩, ?_⟩
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      rw [hfnext', Aeneas.Std.bind_ok]
      simp only [uncurry_apply_pair]
      rw [hsnext, Aeneas.Std.bind_ok]
      simp only [uncurry_apply_pair]
    | cons r rs => rw [hf, hs, List.zip_cons_cons] at h; simp at h

/-! ## §2 The three loops -/

/-- **The write-state loop**: whatever it stores was the extension, or was stored before. -/
theorem loop3_contents (self : MTB) (e : MTP) :
    ∀ (n : Nat) (es : List MTS), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop3 (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) →
        ∀ mp, StoredIn trie' mp → mp = e ∨ StoredIn trie mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0
      (⟨es⟩ : BSIter) self epw trie failure e = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [bsNext_nil, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact Or.inr hm
    | cons w ws =>
      rw [bsNext_cons, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : ws.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨p, hcall, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨r, epw1, trie1⟩ := p
        have hc : ∀ mp, StoredIn trie1 mp → mp = e ∨ StoredIn trie mp :=
          insertExtWrite_contents self epw trie e w r epw1 trie1 hcall
        cases r with
        | Ok u =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 failure e
            = Result.ok (epw', trie', f) at h
          rcases ih ws.length hlen' ws le_rfl epw1 trie1 failure epw' trie' f h mp hm
            with h' | h'
          · exact Or.inl h'
          · exact hc mp h'
        | Err err =>
          change Loop3 (⟨ws⟩ : BSIter) self epw1 trie1 (some err) e
            = Result.ok (epw', trie', f) at h
          rcases ih ws.length hlen' ws le_rfl epw1 trie1 (some err) epw' trie' f h mp hm
            with h' | h'
          · exact Or.inl h'
          · exact hc mp h'
      · -- the failure flag is already set: nothing is inserted
        exact ih ws.length hlen' ws le_rfl epw trie failure epw' trie' f h mp hm


/-- **The extension-set loop**: whatever it stores is one of the set's elements, or was stored
before. -/
theorem loop2_contents (self : MTB) (writes : BSetMTS) :
    ∀ (n : Nat) (es : List MTP), es.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop2 (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) →
        ∀ mp, StoredIn trie' mp → mp ∈ es ∨ StoredIn trie mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen epw trie failure epw' trie' f h mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0
      (⟨es⟩ : SetIter) self epw trie failure writes = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0_loop0.eq_1]
      at h
    cases es with
    | nil =>
      rw [setNext_nil, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact Or.inr hm
    | cons e es' =>
      rw [setNext_cons, Aeneas.Std.bind_ok] at h
      simp only [uncurry_apply_pair] at h
      have hlen' : es'.length < n := by
        simp only [List.length_cons] at hlen; omega
      split at h
      · obtain ⟨bsit, hbiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hbs : bsit = (⟨writes.elems⟩ : BSIter) := by
          rw [btreeIter_eq] at hbiter
          exact (Result.ok_injective hbiter).symm
        subst hbs
        obtain ⟨p, hloop3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p
        have hc3 : ∀ mp, StoredIn trie1 mp → mp = e ∨ StoredIn trie mp :=
          loop3_contents self e writes.elems.length writes.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop3
        rcases ih es'.length hlen' es' le_rfl epw1 trie1 failure1 epw' trie' f h mp hm
          with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · rcases hc3 mp h' with h'' | h''
          · exact Or.inl (h'' ▸ List.mem_cons_self)
          · exact Or.inr h''
      · rcases ih es'.length hlen' es' le_rfl epw trie failure epw' trie' f h mp hm
          with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'

/-- **The zip loop**: whatever it stores is one of the extensions of one of the products the zip
still has to produce, or was stored before. -/
theorem loop1_contents (self : MTB) (pwm : PWM) :
    ∀ (n : Nat) (zs : List (MTP × IndexSet)) (z : ZipIter), zipRemaining z = zs →
      zs.length ≤ n →
      ∀ (epw : PWM) (trie : Trie) (failure : Option Err)
        (epw' : PWM) (trie' : Trie) (f : Option Err),
        Loop1 z self pwm epw trie failure = Result.ok (epw', trie', f) →
        ∀ mp, StoredIn trie' mp →
          mp ∈ (zs.map (fun q => q.2.elems)).flatten ∨ StoredIn trie mp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs z hzs hlen epw trie failure epw' trie' f h mp hm
    change automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0
      z self pwm epw trie failure = Result.ok (epw', trie', f) at h
    rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products_loop0.eq_1]
      at h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h
    cases zs with
    | nil =>
      -- both sides cannot produce a pair
      cases hf : remaining z.fst with
      | nil =>
        have hge : ¬ z.fst.i < z.fst.slice.len := by
          intro hlt
          have hpos := remaining_length_pos z.fst hlt
          rw [hf] at hpos
          simp at hpos
        have hfnext0 : core.slice.iter.IteratorSliceIter.next z.fst
            = Result.ok (none, z.fst) := by
          unfold core.slice.iter.IteratorSliceIter.next
          rw [dite_eq_right hge]
        simp only [hfnext0, Aeneas.Std.bind_ok, uncurry_apply_pair,
          Aeneas.Std.bind_ok] at h
        change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact Or.inr hm
      | cons q qs =>
        -- the second iterator must be exhausted
        have hs : z.snd.val = [] := by
          unfold zipRemaining at hzs
          rw [hf] at hzs
          cases hs' : z.snd.val with
          | nil => rfl
          | cons r rs => rw [hs'] at hzs; simp at hzs
        obtain ⟨fst', hfnext, -⟩ := sliceNext_cons z.fst q qs hf
        have hsnext : alloc.vec.into_iter.IteratorIntoIter.next z.snd
            = Result.ok (none, z.snd) :=
          AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil z.snd hs
        simp only [hfnext, Aeneas.Std.bind_ok, uncurry_apply_pair, hsnext,
          Aeneas.Std.bind_ok, uncurry_apply_pair, Aeneas.Std.bind_ok] at h
        change (Result.ok (epw, trie, failure)) = Result.ok (epw', trie', f) at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact Or.inr hm
    | cons q zs' =>
      obtain ⟨p, e⟩ := q
      obtain ⟨xs, ys, hf, hs, hrest⟩ := zipRemaining_cons (hzs)
      obtain ⟨fst', hfnext, hfrem⟩ := sliceNext_cons z.fst p xs hf
      obtain ⟨snd', hsnext, hsval⟩ :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons z.snd e ys hs
      simp only [hfnext, Aeneas.Std.bind_ok, uncurry_apply_pair, hsnext,
        Aeneas.Std.bind_ok, uncurry_apply_pair, Aeneas.Std.bind_ok] at h
      have hlen' : zs'.length < n := by
        simp only [List.length_cons] at hlen; omega
      have hmem_cons : ∀ {a : MTP}, a ∈ e.elems →
          a ∈ (((p, e) :: zs').map (fun q => q.2.elems)).flatten := by
        intro a ha
        exact List.mem_flatten.mpr
          ⟨e.elems, List.mem_map.mpr ⟨(p, e), List.mem_cons_self, rfl⟩, ha⟩
      have hmem_tail : ∀ {a : MTP}, a ∈ (zs'.map (fun q => q.2.elems)).flatten →
          a ∈ (((p, e) :: zs').map (fun q => q.2.elems)).flatten := by
        intro a ha
        obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
        exact List.mem_flatten.mpr
          ⟨q.2.elems, List.mem_map.mpr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩, hal⟩
      split at h
      · obtain ⟨writes, hwr, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨siter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hsiter : siter = (⟨e.elems⟩ : SetIter) := by
          rw [indexSetIter_eq] at hiter
          exact (Result.ok_injective hiter).symm
        subst hsiter
        obtain ⟨p2, hloop2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨epw1, trie1, failure1⟩ := p2
        have hc2 : ∀ mp, StoredIn trie1 mp → mp ∈ e.elems ∨ StoredIn trie mp :=
          loop2_contents self writes e.elems.length e.elems le_rfl epw trie failure
            epw1 trie1 failure1 hloop2
        rcases ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold zipRemaining; rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw1 trie1 failure1 epw' trie' f h mp hm with h' | h'
        · exact Or.inl (hmem_tail h')
        · rcases hc2 mp h' with h'' | h''
          · exact Or.inl (hmem_cons h'')
          · exact Or.inr h''
      · rcases ih zs'.length hlen' zs' ⟨fst', snd'⟩
          (by unfold zipRemaining; rw [hfrem, hsval]; exact hrest.symm)
          le_rfl epw trie failure epw' trie' f h mp hm with h' | h'
        · exact Or.inl (hmem_tail h')
        · exact Or.inr h'


/-! ## §3 The whole extended-products pass -/

/-- **`_insert_extended_products`' contents**: whatever the returned trie stores is one of the
extensions of one of the products, or was stored before.  (The zip pairs
`preexisting_products` with the extension vector, in order.) -/
theorem insertExtendedProducts_contents (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM) (trie0 : Trie)
    (r : ResErr) (epw' : PWM) (trie' : Trie)
    (h : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 trie0 = Result.ok (r, epw', trie')) :
    ∀ mp, StoredIn trie' mp →
      mp ∈ ((List.zip products.val exts.val).map (fun q => q.2.elems)).flatten
        ∨ StoredIn trie0 mp := by
  rw [automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products.eq_1] at h
  obtain ⟨i, hi, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hi' : i = (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) :=
    (Result.ok_injective hi).symm
  rw [hi'] at h
  obtain ⟨ii, hii, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hii' : ii = exts := by
    rw [show alloc.vec.IntoIteratorVec.into_iter exts = Result.ok exts from rfl] at hii
    exact (Result.ok_injective hii).symm
  rw [hii'] at h
  obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hztd : core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter MTP)
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.traits.iterator.IteratorVecIntoIter IndexSet))
      (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) exts
      = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter]
    change Aeneas.Std.bind (Result.ok exts) (fun b =>
        Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), b⟩ : ZipIter))
      = Result.ok (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter)
    rw [Aeneas.Std.bind_ok]
  have hiter' : iter
      = (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) := by
    rw [hztd] at hiter
    exact (Result.ok_injective hiter).symm
  rw [hiter'] at h
  obtain ⟨p, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨epw1, trie1, failure⟩ := p
  have hzr : zipRemaining (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩
      : ZipIter) = List.zip products.val exts.val := by
    unfold zipRemaining
    rw [show remaining (⟨products, 0#usize⟩ : core.slice.iter.Iter MTP) = products.val from by
      unfold AutomataBuilder.LoopSpecs.remaining
      simp]
  cases failure with
  | none =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    intro mp hmp
    rcases loop1_contents self pwm (List.zip products.val exts.val).length
        (List.zip products.val exts.val)
        (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
        epw0 trie0 none epw1 trie1 none hloop mp hmp with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  | some err =>
    simp only [uncurry_apply_pair] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    intro mp hmp
    rcases loop1_contents self pwm (List.zip products.val exts.val).length
        (List.zip products.val exts.val)
        (⟨(⟨products, 0#usize⟩ : core.slice.iter.Iter MTP), exts⟩ : ZipIter) hzr le_rfl
        epw0 trie0 none epw1 trie1 (some err) hloop mp hmp with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

/-! ## §4 The two stages together -/

/-- **The residue from the two code stages.**  `pre0` is the spawned root with stage 1's products
inserted (`compile_tapes_loop1`), `pre` is `pre0` after the extension pass, and the per-product
facts cover both lists.  This is `StoredWritesCovered` with no trie hypothesis left — only the
caller's own `WritesIn` facts. -/
theorem storedWritesCovered_of_stages {pre0 pre : Trie}
    {pwm : PWM} {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    (L0 : List MTP) (zs : List (MTP × IndexSet))
    (h1 : InsertsFrom (AutomataBuilder.InsertProductLoopSpecs.root : Trie) L0 pre0)
    (h2 : ∀ mp, StoredIn pre mp →
      mp ∈ (zs.map (fun q => q.2.elems)).flatten ∨ StoredIn pre0 mp)
    (hL : ∀ p, p ∈ L0 ++ (zs.map (fun q => q.2.elems)).flatten →
      AutomataBuilder.MatchingWritesContentsSpecs.WritesIn pwm pw p) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm pw :=
  AutomataBuilder.MatchingWritesContentsSpecs.storedWritesCovered_of_list pre pwm pw
    (L0 ++ (zs.map (fun q => q.2.elems)).flatten) hL (fun mp hmp => by
      rcases h2 mp hmp with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _
          (AutomataBuilder.InsertProductLoopSpecs.mem_of_insertsFrom_root h1 h))


/-- **The residue from the two code equations of `compile_tapes`.**  The endpoints' `pre` is
`extended_preexisting_products_trie`: the spawned root with `products` inserted
(`compile_tapes_loop1`) and then the extensions of those products
(`_insert_extended_products`).  Both stages are `ok` equations, so this is `StoredWritesCovered`
from the *code* plus the caller's per-product facts — nothing about the trie. -/
theorem storedWritesCovered_of_code (self : MTB) (products : Slice MTP)
    (exts : alloc.vec.Vec IndexSet) (pwm epw0 : PWM)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (pre0 pre : Trie) (r : ResErr) (epw' : PWM)
    (h1 : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
      ⟨products, 0#usize⟩ (AutomataBuilder.InsertProductLoopSpecs.root : Trie)
      = Result.ok pre0)
    (h2 : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm epw0 pre0 = Result.ok (r, epw', pre))
    (hL : ∀ p, p ∈ products.val
        ++ ((List.zip products.val exts.val).map (fun q => q.2.elems)).flatten →
      AutomataBuilder.MatchingWritesContentsSpecs.WritesIn pwm pw p) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm pw :=
  storedWritesCovered_of_stages products.val (List.zip products.val exts.val)
    (AutomataBuilder.InsertProductLoopSpecs.compileTapesLoop1_inserts_from_root
      products pre0 h1)
    (insertExtendedProducts_contents self products exts pwm epw0 pre0 r epw' pre h2) hL

end

end AutomataBuilder.InsertExtendedProductsSpecs
