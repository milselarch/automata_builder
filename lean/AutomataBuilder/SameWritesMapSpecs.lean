/-
**`hpc`, from the code**: `build_product_same_writes_map`'s `val3` binds only products whose
position-`0` states are the tape state combos' states.

`SameWritesRootsSpecs` proved that every product the root builder pushes has combos states at
position `0` (`rootProducts`), and `pairsCovered_of_pos0FromCombos` turns that into `hpc` — the
value half's residue at `val3`'s bindings — *given* an invariant on the map's keys.  This module
supplies the invariant: every key `build_product_same_writes_map` installs in `val3` is a product
the root builder produced from the combos, so

    build_product_same_writes_map_pairsCovered :
      build_tape_state_combos overlaps = .Ok combos →
      build_product_same_writes_map overlaps pre = .Ok (.Ok val3) →
      CombosCovered pw (CombosOf (Vec.deref combos)) →
      ∀ (k, w) ∈ Bindings val3, PairsCovered pw k

i.e. `hpc` of the endpoints, with its hypothesis moved to the overlap relation's own combos.

The three pieces of code that stand between the root products and `val3`:

| step | what it needs |
|---|---|
| §1 | `Vec::extend` appends.  It was an `FunsExternal` axiom; modelled this session (Aeneas' own `extend_from_slice` shape), so `extend_val` is a theorem |
| §2–§3 | `map_collect`'s contents: the `Map` adapter's fold answers with one closure result per combo, and each `Ok` one is a `_build_product_same_writes_root` call (`map_collect_combos`, by `rootProducts`) |
| §4 | `build_product_same_writes_map_loop1` extends `all_products` with each `Ok` payload, so `ProductsFromCombos` survives it (`loop1_products`) |
| §5 | `build_product_same_writes_map_loop2`'s inserts: a key enters only as `copy product` of a product it was handed, so "every key is a combos-product" survives it (`Pos0Keys`, `pos0KeysLoop2`) — the *key* mirror of `NeutralWritesSpecs`' `NeutralTables` |
| §6 | the map's five branches (three run over an empty product list), and the headline |

Two technical notes:

* `map_collect`'s closure is `bind (call …) (fun r => ok (r, state))`, so it is state-preserving
  only when the sub-call answers `ok`; hence `iterToList_map_mem` carries the fold's answer
  (`∃ vals, res = acc.reverse ++ vals ∧ …`) instead of `IteratorCollectSpecs.iterToList_map`'s
  `∀ x, call_mut f x = ok (φ x, f)`.
* the closure's own type (`build_product_same_writes_map.closure`) is now `@[reducible]` in
  `Types.lean`, like the other closure aliases of that file; without it the pair `(combos, pre)`
  is not recognised as the closure's value and nothing about `map_collect` elaborates.
-/
import AutomataBuilder.SameWritesRootsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.SameWritesMapSpecs

noncomputable section

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev CTE := automata.multi_tape_builder.CompileTapesError
abbrev ResSub := core.result.Result (alloc.vec.Vec MTP) CTE
abbrev RootIter := core.slice.iter.Iter MTP
abbrev SubIter := alloc.vec.into_iter.IntoIter ResSub

open AutomataBuilder.SameWritesRootsSpecs
  (CombosOf CombosCovered Pos0FromCombos ProductsFromCombos
   pairsCovered_of_pos0FromCombos)
open AutomataBuilder.LoopSpecs (remaining)
open AutomataBuilder.NeutralWritesSpecs (Bindings)

/-! ## §1 `Vec::extend` appends -/

/-- **`Vec::extend` appends the collected items.**  The model (`FunsExternal`) is Aeneas' own
`extend_from_slice` shape: `v.val ++ <the fold's list>`. -/
theorem extend_val {T : Type _} (v it : alloc.vec.Vec T) (v' : alloc.vec.Vec T)
    (h : alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend (A := alloc.alloc.Global)
      (core.iter.traits.collect.IntoIteratorVec T) v it = Result.ok v') :
    v'.val = v.val ++ it.val := by
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend at h
  obtain ⟨it1, hit1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨l, hl, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hit1' : it1 = it := (Result.ok_injective hit1).symm
  rw [hit1'] at hl
  have hl' : l = it.val := by
    have h2 := AutomataBuilder.VecCollectSpecs.iterToList_vec it.val it rfl []
    rw [h2] at hl
    simpa using (Result.ok_injective hl).symm
  rw [hl'] at h
  by_cases hlen : (v.val ++ it.val).length ≤ Std.Usize.max
  · rw [dif_pos hlen] at h
    simp only [Result.ok.injEq] at h
    rw [← h, alloc.vec.Vec.from_val]
  · rw [dif_neg hlen] at h
    exact absurd h (by simp)

/-! ## §2 `map_collect` over the combos: every `Ok` element's products come from combos -/

/-- The `Map` adapter's `next` unfolds into the inner iterator's step and the closure call. -/
theorem mapNext_eq {Item B F : Type _} (fnInst : core.ops.function.FnMut F Item B)
    (it : core.slice.iter.Iter Item) (f : F) :
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter Item) fnInst).next
        ({ iter := it, f := f } : core.iter.adapters.map.Map _ F)
      = (do
        let (o, iter1) ← core.slice.iter.IteratorSliceIter.next it
        match o with
        | none => Result.ok ((none : Option B),
            ({ iter := iter1, f := f } : core.iter.adapters.map.Map _ F))
        | some x => (do
            let (y, back) ← fnInst.call_mut f x
            Result.ok (some y, ({ iter := iter1, f := back } : core.iter.adapters.map.Map _ F)))) :=
  rfl

/-- **The `Map`-adapter fold's contents**: when the fold answers `ok res`, `res` is the
accumulator (reversed) followed by a list of the closure's answers, one per remaining element,
each of which succeeded and handed its environment back unchanged. -/
theorem iterToList_map_mem {Item B F : Type _}
    (fnInst : core.ops.function.FnMut F Item B)
    (hpres : ∀ (f : F) (x : Item) (y : B) (f' : F),
      fnInst.call_mut f x = Result.ok (y, f') → f' = f) :
    ∀ (l : List Item) (it : core.slice.iter.Iter Item),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (f : F) (acc : List B) (res : List B),
        alloc.vec.FromIteratorVec.iterToList
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter Item) fnInst)
            { iter := it, f := f } acc = Result.ok res →
        (∃ vals : List B, res = acc.reverse ++ vals ∧ vals.length = l.length ∧
          ∀ y ∈ vals, ∃ x ∈ l, fnInst.call_mut f x = Result.ok (y, f)) := by
  intro l
  induction l with
  | nil =>
    intro it hrem f acc res h
    have hnil : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := AutomataBuilder.LoopSpecs.remaining_length_pos it hlt
        rw [hrem] at hp
        simp at hp
      · rfl
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, mapNext_eq, hnil] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, by intro y hy; exact absurd hy List.not_mem_nil⟩
  | cons x rest ih =>
    intro it hrem f acc res h
    have hne : AutomataBuilder.LoopSpecs.remaining it ≠ [] := by rw [hrem]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (AutomataBuilder.LoopSpecs.remaining_eq_nil_of_ge hge)
    have hcons := AutomataBuilder.LoopSpecs.remaining_cons it hlt
    rw [hrem] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hinner : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, mapNext_eq, hinner] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    -- the adapter's step, then the closure's answer
    rw [Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨y, fb⟩, hcm, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    -- the closure's environment comes back unchanged
    have hfb : fb = f := hpres f x y fb hcm
    rw [hfb] at h
    rw [hfb] at hcm
    obtain ⟨vals, hres, hlen, hmem⟩ :=
      ih ({ slice := it.slice, i := it.i + 1 } : core.slice.iter.Iter Item) hrest.symm f
        (y :: acc) res h
    refine ⟨y :: vals, by rw [hres]; simp, by simp [hlen], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hcm⟩
    · obtain ⟨x', hx', hcx'⟩ := hmem z hz
      exact ⟨x', List.mem_cons_of_mem _ hx', hcx'⟩

/-! ## §3 The `map_collect` over the combos -/

abbrev Clo := automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure
abbrev CloFn := automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure.Insts.CoreOpsFunctionFnTupleShared2VecMultiTapeStateResultVecMultiTapeProductCompileTapesError
abbrev CloFnMut := automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure.Insts.CoreOpsFunctionFnMutTupleShared2VecMultiTapeStateResultVecMultiTapeProductCompileTapesError
abbrev CloMap := core.iter.adapters.map.Map (core.slice.iter.Iter (alloc.vec.Vec MTS)) Clo
abbrev It := core.slice.iter.Iter (alloc.vec.Vec MTS)
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-- The closure's `call_mut` is `bind (call …) (fun r => ok (r, state))`: a successful step hands
back the environment it was given. -/
theorem closure_call_mut_snd {v : alloc.vec.Vec (alloc.vec.Vec MTS)} {pre : Trie}
    (x : alloc.vec.Vec MTS) (y : ResSub) (f' : Clo)
    (h : CloFnMut.call_mut (v, pre) x = Result.ok (y, f')) : f' = (v, pre) := by
  obtain ⟨r, hr, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h2)).2.symm

/-- **The closure builds the root products of a combo** — one `_build_product_same_writes_root`
call per item, on the very `Vec` of combos the closure carries. -/
theorem closure_call_eq {v : alloc.vec.Vec (alloc.vec.Vec MTS)} {pre : Trie}
    (x : alloc.vec.Vec MTS) (r : ResSub)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure.Insts.CoreOpsFunctionFnTupleShared2VecMultiTapeStateResultVecMultiTapeProductCompileTapesError.call (v, pre) x = Result.ok r) :
    automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_root
        (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref v) pre = Result.ok r := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map.closure.Insts.CoreOpsFunctionFnTupleShared2VecMultiTapeStateResultVecMultiTapeProductCompileTapesError.call at h
  exact h

/-- **`map_collect` over the combos**: every `Ok` element's products are built out of combos, by
`rootProducts`. -/
theorem map_collect_combos (v : alloc.vec.Vec (alloc.vec.Vec MTS)) (pre : Trie)
    (sub : alloc.vec.Vec ResSub)
    (h : automata.par_iter.map_collect CloFn (alloc.vec.Vec.deref v) (v, pre)
      = Result.ok sub) :
    ∀ x ∈ sub.val, ∀ ps, x = core.result.Result.Ok ps →
      ProductsFromCombos (CombosOf (alloc.vec.Vec.deref v)) ps.val := by
  unfold automata.par_iter.map_collect at h
  obtain ⟨i, hi, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok] at h
  obtain ⟨l, hl, hif⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  -- the iterator: the whole combo slice, from position 0
  have hi' : i = (⟨alloc.vec.Vec.deref v, 0#usize⟩ : core.slice.iter.Iter (alloc.vec.Vec MTS)) := by
    rw [AutomataBuilder.CompileTapesCombos.slice_iter_eq] at hi
    exact (Result.ok_injective hi).symm
  subst hi'
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref v, 0#usize⟩ : core.slice.iter.Iter (alloc.vec.Vec MTS))
      = (alloc.vec.Vec.deref v).val :=
    AutomataBuilder.CompileTapesCombos.remaining_zero _
  -- the `Map` adapter over it, with the closure's environment
  let mval : CloMap := { iter := (⟨alloc.vec.Vec.deref v, 0#usize⟩ : It), f := (v, pre) }
  have hm' : m = mval := by
    have h' : core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec MTS))
        CloFnMut (⟨alloc.vec.Vec.deref v, 0#usize⟩ : core.slice.iter.Iter (alloc.vec.Vec MTS))
        (v, pre) = Result.ok mval := rfl
    rw [h'] at hm
    exact (Result.ok_injective hm).symm
  subst hm'
  -- the fold's contents
  obtain ⟨vals, hres, -, hmem⟩ :=
    iterToList_map_mem CloFnMut
      (fun f x y f' hh => closure_call_mut_snd x y f' hh)
      (alloc.vec.Vec.deref v).val ⟨alloc.vec.Vec.deref v, 0#usize⟩ hrem
      (v, pre) [] l hl
  -- the collected vector is the fold's answer
  have hsub : sub.val = l := by
    by_cases hlen : l.length ≤ Std.Usize.max
    · rw [dif_pos hlen] at hif
      simp only [Result.ok.injEq] at hif
      rw [← hif, alloc.vec.Vec.from_val]
    · rw [dif_neg hlen] at hif
      exact absurd hif (by simp)
  intro x hx ps hps
  rw [hsub, hres] at hx
  simp only [List.reverse_nil, List.nil_append] at hx
  obtain ⟨x0, hx0, hcx⟩ := hmem x hx
  -- the closure step, unfolded
  obtain ⟨r, hcall, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hcx
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨hr, -⟩ := h2
  have hrp : r = core.result.Result.Ok ps := by rw [hr]; exact hps
  have hroot := closure_call_eq x0 r hcall
  rw [hrp] at hroot
  refine AutomataBuilder.SameWritesRootsSpecs.rootProducts (alloc.vec.Vec.deref x0)
    (alloc.vec.Vec.deref v) pre ps ?_ hroot
  rw [AutomataBuilder.CompileTapesCombos.deref_val]
  exact List.mem_map_of_mem hx0

/-! ## §4 `build_product_same_writes_map_loop1`: the root products are combos-products -/

/-- **`build_product_same_writes_map_loop1` keeps every product a combos-product.**  The loop
appends each `Ok` payload to `all_products` (`Vec::extend` appends, §1), and never removes. -/
theorem loop1_products (combos : Slice (alloc.vec.Vec MTS)) :
    ∀ (l : List ResSub) (it : SubIter), it.val = l →
      (∀ x ∈ l, ∀ ps, x = core.result.Result.Ok ps →
        ProductsFromCombos (CombosOf combos) ps.val) →
      ∀ (failure : Option CTE) (all_products : alloc.vec.Vec MTP)
        (f : Option CTE) (all' : alloc.vec.Vec MTP),
        automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop1
            it failure all_products = Result.ok (f, all') →
        ProductsFromCombos (CombosOf combos) all_products.val →
        ProductsFromCombos (CombosOf combos) all'.val := by
  intro l
  induction l with
  | nil =>
    intro it hit hok failure all f all' h hinv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop1.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil it hit,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin]
    exact hinv
  | cons x xs ih =>
    intro it hit hok failure all f all' h hinv
    obtain ⟨v', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons it x xs hit
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop1.eq_1,
      hnext, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hok' : ∀ y ∈ xs, ∀ ps, y = core.result.Result.Ok ps →
        ProductsFromCombos (CombosOf combos) ps.val :=
      fun y hy => hok y (List.mem_cons_of_mem _ hy)
    split at h
    · -- `failure` is `none`: an `Ok` payload is appended, an `Err` skips
      cases x with
      | Ok ps =>
        obtain ⟨all1, hext, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hval1 : all1.val = all.val ++ ps.val :=
          extend_val all ps all1 hext
        have hinv1 : ProductsFromCombos (CombosOf combos) all1.val := by
          intro p hp
          rw [hval1] at hp
          rcases List.mem_append.mp hp with h1 | h1
          · exact hinv p h1
          · exact hok (core.result.Result.Ok ps) List.mem_cons_self ps rfl p h1
        exact ih v' hval hok' failure all1 f all' h hinv1
      | Err err =>
        have h' : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop1
            v' (some err) all = Result.ok (f, all') := h
        exact ih v' hval hok' (some err) all f all' h' hinv
    · exact ih v' hval hok' failure all f all' h hinv

/-- The same, from the empty vector the map's `root_products` loop starts with. -/
theorem loop1_rootProducts (combos : Slice (alloc.vec.Vec MTS)) (sub : alloc.vec.Vec ResSub)
    (it : SubIter) (hit : it.val = sub.val)
    (hok : ∀ x ∈ sub.val, ∀ ps, x = core.result.Result.Ok ps →
      ProductsFromCombos (CombosOf combos) ps.val)
    (f : Option CTE) (all' : alloc.vec.Vec MTP)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop1
      it none (alloc.vec.Vec.new MTP) = Result.ok (f, all')) :
    ProductsFromCombos (CombosOf combos) all'.val :=
  loop1_products combos sub.val it hit hok none (alloc.vec.Vec.new MTP) f all' h
    (by intro p hp; exact absurd hp (by simp [alloc.vec.Vec.new]))

/-! ## §5 The map's keys are combos-products -/

abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev ResUnit := core.result.Result Unit automata.product_writes_map.ProductWritesError
abbrev TermIter := alloc.vec.into_iter.IntoIter MTT

open AutomataBuilder.NeutralWritesSpecs (mem_entryInsert)

/-- **Every key of the map is a combos-product.**  (The *keys* only; the tables are
`NeutralWritesSpecs`' business.) -/
def Pos0Keys (combos : List (List MTS)) (self : PWM) : Prop :=
  ∀ k w, (k, w) ∈ Bindings self → Pos0FromCombos combos k

/-- **`ProductToStateMap::insert` keeps every key a combos-product.**  The class's binding is
replaced by `(product, W)`, i.e. by *this* insert's own key. -/
theorem pos0Keys_ptsm_insert (combos : List (List MTS)) (self : P2S) (product : MTP)
    (tn : Std.U16) (cs : Std.U32) (r : ResUnit) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self'))
    (hinv : ∀ k w, (k, w) ∈ self.prod_to_state_map.entries → Pos0FromCombos combos k)
    (hkey : Pos0FromCombos combos product) :
    ∀ k w, (k, w) ∈ self'.prod_to_state_map.entries → Pos0FromCombos combos k := by
  cases r with
  | Ok u =>
    cases u
    rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents self product tn cs
      self' h]
    intro k w hmem
    rcases mem_entryInsert (k := product) _ _ hmem with hnew | hold
    · rw [(Prod.mk.inj hnew).1]
      exact hkey
    · exact hinv k w hold
  | Err e =>
    obtain ⟨W, hent, -⟩ :=
      AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents_err self product tn cs
        e self' h
    rw [hent]
    intro k w hmem
    rcases mem_entryInsert (k := product) (v := W) _ _ hmem with hnew | hold
    · rw [(Prod.mk.inj hnew).1]
      exact hkey
    · exact hinv k w hold

/-- **`_insert` keeps every key a combos-product.** -/
theorem pos0Keys_insert (combos : List (List MTS)) (self : PWM) (product : MTP)
    (tn : Std.U16) (cs : Std.U32) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hinv : Pos0Keys combos self) (hkey : Pos0FromCombos combos product) :
    Pos0Keys combos self' := by
  intro k w hmem
  unfold automata.product_writes_map.ProductWritesMap._insert at h
  split at h
  · obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact hinv k w hmem
  · obtain ⟨p, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨r1, ptsm⟩ := p
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact pos0Keys_ptsm_insert combos self.prod_to_state_map product tn cs r1 ptsm hins
      hinv hkey k w hmem

/-- **`insert_neutral_product`'s loop keeps every key a combos-product** — it inserts `product`
itself (`copy product` is the product), at whatever position-0 terms it finds. -/
theorem pos0KeysLoop (combos : List (List MTS)) (product : MTP) :
    ∀ (l : List MTT) (it : TermIter), it.val = l →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop it self product
            = Result.ok (r, self') →
        Pos0Keys combos self → Pos0FromCombos combos product → Pos0Keys combos self' := by
  intro l
  induction l with
  | nil =>
    intro it hit self r self' h hinv hkey
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil it hit,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin]
    exact hinv
  | cons x xs ih =>
    intro it hit self r self' h hinv hkey
    obtain ⟨v', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons it x xs hit
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      hnext, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · exact ih v' hval self r self' h hinv hkey
    · rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : Pos0Keys combos self1 :=
        pos0Keys_insert combos self product x.state.1 x.state.2 r1 self1 hins hinv hkey
      cases r1 with
      | Ok u =>
        cases u
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        dsimp only at h
        exact ih v' hval self1 r self' h hinv1 hkey
      | Err e =>
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ProductWritesMergeSpecs.fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
        cases hfin
        exact hinv1

/-- **`insert_neutral_product` keeps every key a combos-product.** -/
theorem pos0KeysInsert (combos : List (List MTS)) (self : PWM) (product : MTP)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert_neutral_product self product
      = Result.ok (r, self'))
    (hinv : Pos0Keys combos self) (hkey : Pos0FromCombos combos product) :
    Pos0Keys combos self' := by
  unfold automata.product_writes_map.ProductWritesMap.insert_neutral_product at h
  obtain ⟨v, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨it, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  refine pos0KeysLoop combos product v.val it ?_ self r self' h hinv hkey
  have hit' : it = (⟨v.slice⟩ : TermIter) := by
    rw [show alloc.vec.IntoIteratorVec.into_iter v = Result.ok (⟨v.slice⟩ : TermIter) from rfl]
      at hit
    exact (Result.ok_injective hit).symm
  rw [hit']

/-- **`ProductWritesMap::new` has no keys.** -/
theorem pos0Keys_new (combos : List (List MTS)) (pwm : PWM)
    (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm) :
    Pos0Keys combos pwm := by
  intro k w hmem
  have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm h
  rw [Bindings, he] at hmem
  exact absurd hmem List.not_mem_nil

/-- **`build_product_same_writes_map_loop2` keeps every key a combos-product.** -/
theorem pos0KeysLoop2 (combos : List (List MTS)) :
    ∀ (l : List MTP) (iter : RootIter),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      (∀ p ∈ l, Pos0FromCombos combos p) →
      ∀ (self : PWM) (failure : Option CTE) (self' : PWM) (f : Option CTE),
        automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2
            iter self failure = Result.ok (self', f) →
        Pos0Keys combos self → Pos0Keys combos self' := by
  intro l
  induction l with
  | nil =>
    intro iter hrem hpos self failure self' f h hinv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
        unfold AutomataBuilder.LoopSpecs.remaining at hrem
        exact hrem)] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← h1]
    exact hinv
  | cons p ps ih =>
    intro iter hrem hpos self failure self' f h hinv
    have hdrop : AutomataBuilder.LoopSpecs.remaining
        ({ slice := iter.slice, i := iter.i + 1 } : RootIter) = ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem ⊢
      rw [← List.tail_drop, hrem]
      rfl
    have hsome : iter.slice.val.drop iter.i = p :: ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem
      exact hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_some iter p ps hsome,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hpos' : ∀ q ∈ ps, Pos0FromCombos combos q :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    split at h
    · obtain ⟨p1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : Pos0Keys combos self1 :=
        pos0KeysInsert combos self p r1 self1 hins hinv (hpos p List.mem_cons_self)
      cases r1 with
      | Ok u =>
        cases u
        exact ih _ hdrop hpos' self1 failure self' f h hinv1
      | Err err =>
        obtain ⟨cte, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        exact ih _ hdrop hpos' self1 (some cte) self' f h hinv1
    · exact ih _ hdrop hpos' self failure self' f h hinv

/-! ## §6 The headline at `val3`'s bindings -/

open AutomataBuilder.NeutralWritesSpecs (PairsCovered)

/-- A root loop over an exhausted product list leaves the map alone. -/
theorem loop0_eq (iter : RootIter) (self : PWM) (failure : Option CTE)
    (self' : PWM) (f : Option CTE)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0
      iter self failure = Result.ok (self', f)) : self' = self := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop0.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- The same for `loop3`. -/
theorem loop3_eq (iter : RootIter) (self : PWM) (failure : Option CTE)
    (self' : PWM) (f : Option CTE)
    (hrem : AutomataBuilder.LoopSpecs.remaining iter = [])
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3
      iter self failure = Result.ok (self', f)) : self' = self := by
  rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop3.eq_1,
    AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem; exact hrem),
    Aeneas.Std.bind_ok] at h
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- The empty product list's iterator has nothing left. -/
theorem emptyRemaining (iter : RootIter)
    (hit : core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP))
      = Result.ok iter) :
    AutomataBuilder.LoopSpecs.remaining iter = [] := by
  have hiter : iter
      = (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0⟩ : RootIter) := by
    rw [show core.slice.Slice.iter (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP))
      = Result.ok (⟨alloc.vec.Vec.deref (alloc.vec.Vec.new MTP), 0⟩ : RootIter) from rfl] at hit
    exact (Result.ok_injective hit).symm
  rw [hiter]
  unfold AutomataBuilder.LoopSpecs.remaining
  show (alloc.vec.Vec.deref (alloc.vec.Vec.new MTP)).val.drop 0 = []
  simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val, alloc.vec.Vec.deref]

/-- **`build_product_same_writes_map`'s bindings are combos-products.** -/
theorem build_product_same_writes_map_keys
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre : Trie) (val3 : PWM)
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map overlaps pre
      = Result.ok (core.result.Result.Ok val3)) :
    Pos0Keys (CombosOf (alloc.vec.Vec.deref combos)) val3 := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map at h
  obtain ⟨combos', hcombos', h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hcc : combos' = combos := by
    rw [hcombos] at hcombos'
    exact (Result.ok_injective hcombos').symm
  obtain ⟨pwm0, hnew, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨b, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have h0 : Pos0Keys (CombosOf (alloc.vec.Vec.deref combos)) pwm0 := pos0Keys_new _ pwm0 hnew
  cases b with
  | true =>
    obtain ⟨iter, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨p1, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨map1, failure⟩ := p1
    cases failure with
    | none =>
      have h2 : Result.ok (core.result.Result.Ok map1)
          = Result.ok (core.result.Result.Ok val3) := h
      have h3 : map1 = val3 := by
        have hp := Result.ok_injective h2
        injection hp
      rw [← h3]
      rw [loop0_eq iter pwm0 none map1 none (emptyRemaining iter hit) hloop]
      exact h0
    | some err =>
      have h2 : Result.ok (core.result.Result.Err err)
          = Result.ok (core.result.Result.Ok val3) := h
      exact absurd (Result.ok_injective h2) (by simp)
  | false =>
    obtain ⟨b1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b1 with
    | false =>
      obtain ⟨iter, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨p1, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨map1, failure⟩ := p1
      cases failure with
      | none =>
        have h2 : Result.ok (core.result.Result.Ok map1)
            = Result.ok (core.result.Result.Ok val3) := h
        have h3 : map1 = val3 := by
          have hp := Result.ok_injective h2
          injection hp
        rw [← h3, loop3_eq iter pwm0 none map1 none (emptyRemaining iter hit) hloop]
        exact h0
      | some err =>
        have h2 : Result.ok (core.result.Result.Err err)
            = Result.ok (core.result.Result.Ok val3) := h
        exact absurd (Result.ok_injective h2) (by simp)
    | true =>
      obtain ⟨sub, hsub, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      rw [hcc] at hsub
      obtain ⟨it, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨p1, hloop1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨failure, root_products⟩ := p1
      cases failure with
      | some err =>
        have h2 : Result.ok (core.result.Result.Err err)
            = Result.ok (core.result.Result.Ok val3) := h
        exact absurd (Result.ok_injective h2) (by simp)
      | none =>
        obtain ⟨iter1, hit1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨p2, hloop2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨map1, failure1⟩ := p2
        cases failure1 with
        | some err =>
          have h2 : Result.ok (core.result.Result.Err err)
              = Result.ok (core.result.Result.Ok val3) := h
          exact absurd (Result.ok_injective h2) (by simp)
        | none =>
          have h2 : Result.ok (core.result.Result.Ok map1)
              = Result.ok (core.result.Result.Ok val3) := h
          have h3 : map1 = val3 := by
            have hp := Result.ok_injective h2
            injection hp
          rw [← h3]
          -- the collect's `Ok` elements are combos-products
          have hok : ∀ x ∈ sub.val, ∀ ps, x = core.result.Result.Ok ps →
              ProductsFromCombos (CombosOf (alloc.vec.Vec.deref combos)) ps.val :=
            map_collect_combos combos pre sub hsub
          -- the root products
          have hroot : ProductsFromCombos (CombosOf (alloc.vec.Vec.deref combos))
              root_products.val := by
            have hitv : it.val = sub.val := by
              have hit' : it = (⟨sub.slice⟩ : SubIter) := by
                rw [show alloc.vec.IntoIteratorVec.into_iter sub
                  = Result.ok (⟨sub.slice⟩ : SubIter) from rfl] at hit
                exact (Result.ok_injective hit).symm
              rw [hit']
            exact loop1_rootProducts (alloc.vec.Vec.deref combos) sub it hitv hok none
              root_products hloop1
          -- `val3`'s keys
          have hrem1 : AutomataBuilder.LoopSpecs.remaining iter1 = root_products.val := by
            have hiter1 : iter1
                = (⟨alloc.vec.Vec.deref root_products, 0⟩ : RootIter) := by
              rw [show core.slice.Slice.iter (alloc.vec.Vec.deref root_products)
                = Result.ok (⟨alloc.vec.Vec.deref root_products, 0⟩ : RootIter) from rfl] at hit1
              exact (Result.ok_injective hit1).symm
            rw [hiter1]
            unfold AutomataBuilder.LoopSpecs.remaining
            show (alloc.vec.Vec.deref root_products).val.drop 0 = root_products.val
            simp [alloc.vec.Vec.deref]
          exact pos0KeysLoop2 _ root_products.val iter1 hrem1 hroot pwm0 none map1 none
            hloop2 h0

/-- **`hpc`, from the combos**: every binding of `val3` is a product whose position-`0` states are
combos states, and `pw` covers the combos — so `pw` covers the product. -/
theorem build_product_same_writes_map_pairsCovered
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre : Trie) (val3 : PWM) (pw : WriteMap)
    (combos : alloc.vec.Vec (alloc.vec.Vec MTS))
    (hcombos : automata.multi_tape_builder.MultiTapeBuilder.build_tape_state_combos overlaps
      = Result.ok combos)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map overlaps pre
      = Result.ok (core.result.Result.Ok val3))
    (hcc : CombosCovered pw (CombosOf (alloc.vec.Vec.deref combos))) :
    ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k := by
  intro k w hmem
  exact pairsCovered_of_pos0FromCombos
    (build_product_same_writes_map_keys overlaps pre val3 combos hcombos h k w hmem) hcc

end
end AutomataBuilder.SameWritesMapSpecs
