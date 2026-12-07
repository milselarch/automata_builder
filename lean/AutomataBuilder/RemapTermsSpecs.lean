/-
Value specifications for the `remap_term_to_multi_tape` / `merge_products` /
`remap_single_tape_terms` chain — the first leaf of `_transition_for_combo`.

`ComboStepTotal` needs every leaf of `_transition_for_combo` to produce a *value*.  The
remap leaf (`MultiTapeStatePathRemap::remap_single_tape_terms`) turns the combo's input
terms into a single `MultiTapeProduct`.  It is built out of three generated definitions:

| def | content |
|---|---|
| `remap_term_to_multi_tape` | `rev_lookup` the term's state, map the state path to `MultiTapeTerm`s at the term's position, `MultiTapeProduct::new` |
| `MultiTapeProduct::merge_products` | concatenate the `_terms` of a `Vec` of products into one product (the `_optimized` flag is the `all` of the closures) |
| `remap_single_tape_terms` | fold `remap_term_to_multi_tape` over the input terms, then `merge_products` + `set_annotation` |

Each is stated as `= Result.ok v` with `v` a pure list-level function, so the branch tree of
`_transition_for_combo` can be peeled with `ResultLaws.bind_eq_ok`.
-/
import AutomataBuilder.ComboLeafSpecs
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.VecCollectSpecs

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ComboLeafSpecs
open AutomataBuilder.IterCollectSpecs
open AutomataBuilder.CloneSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs
open AutomataBuilder.MapSpecs
open AutomataBuilder.LoopSpecs

namespace AutomataBuilder.RemapTermsSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTFac := automata.terms_multitape.MultiTapeProductFactory
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev Remap := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev CTError := automata.multi_tape_builder.CompileTapesError
abbrev Term := automata.terms.Term
abbrev MTPVec := alloc.vec.Vec automata.terms_multitape.MultiTapeProduct

/-! ## §1 Clone identities for the term/product layer -/

/-- `ExprPosition::clone` is the identity. -/
theorem exprPosition_clone_id (p : automata.terms.ExprPosition) :
    automata.terms.ExprPosition.Insts.CoreCloneClone.clone p = Result.ok p := by
  obtain ⟨a, b⟩ := p
  unfold automata.terms.ExprPosition.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneU64.clone, lift, Aeneas.Std.bind_ok]

/-- `ExprDebugInfo::clone` is the identity. -/
theorem exprDebugInfo_clone_id (d : automata.terms.ExprDebugInfo) :
    automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone d = Result.ok d := by
  obtain ⟨e, p1, p2⟩ := d
  unfold automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneU16.clone, lift, Aeneas.Std.bind_ok,
    AutomataBuilder.CloneSpecs.option_clone_id automata.terms.ExprPosition.Insts.CoreCloneClone
      exprPosition_clone_id p1,
    AutomataBuilder.CloneSpecs.option_clone_id automata.terms.ExprPosition.Insts.CoreCloneClone
      exprPosition_clone_id p2]

/-- The builtin clone of a scalar pair is the identity. -/
theorem builtinClone_pair_eq (a : Std.U16) (b : Std.U32) :
    (BuiltinClone (Std.U16 × Std.U32)).clone (a, b) = Result.ok (a, b) := by
  simp [BuiltinClone]

/-- `MultiTapeTerm::clone` is the identity. -/
theorem mtt_clone_id (t : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone.clone t = Result.ok t := by
  obtain ⟨pos, st, opt, di⟩ := t
  obtain ⟨a, b⟩ := st
  unfold automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone.clone
  rw [builtinClone_pair_eq]
  simp only [core.clone.impls.CloneI64.clone, core.clone.impls.CloneBool.clone, lift,
    Aeneas.Std.bind_ok, exprDebugInfo_clone_id]

theorem vecMTT_clone_id (v : alloc.vec.Vec MTT) :
    alloc.vec.CloneVec.clone automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone v
      = Result.ok v :=
  AutomataBuilder.CloneSpecs.vec_clone_id _ mtt_clone_id v

theorem string_clone_id (s : String) :
    alloc.string.String.Insts.CoreCloneClone.clone s = Result.ok s := rfl

/-- `Bool::clone` is the identity.  (Not a `simp` lemma: it is `rfl`, so `simp` rejects it.) -/
theorem bool_clone_id (b : Bool) : core.clone.impls.CloneBool.clone b = b := rfl

/-! ## §2 The product factory: `MultiTapeProduct::new` -/

/-- `MultiTapeProductFactory::spawn_empty` is the empty factory. -/
theorem fac_spawn_empty_eq :
    automata.terms_multitape.MultiTapeProductFactory.spawn_empty
      = Result.ok { _terms := alloc.vec.Vec.new MTT, _optimized := false, _annotation := "" } := by
  unfold automata.terms_multitape.MultiTapeProductFactory.spawn_empty
  simp only [alloc.string.String.new, Aeneas.Std.bind_ok]

/-- The factory clone is the identity. -/
theorem fac_clone_id (fac : MTFac) :
    automata.terms_multitape.MultiTapeProductFactory.Insts.CoreCloneClone.clone fac
      = Result.ok fac := by
  unfold automata.terms_multitape.MultiTapeProductFactory.Insts.CoreCloneClone.clone
  simp only [vecMTT_clone_id, string_clone_id, lift, Aeneas.Std.bind_ok]

/-- `MultiTapeProductFactory::new` is the factory carrying the terms. -/
theorem fac_new_eq (terms : alloc.vec.Vec MTT) :
    automata.terms_multitape.MultiTapeProductFactory.new terms
      = Result.ok { _terms := terms, _optimized := false, _annotation := "" } := by
  unfold automata.terms_multitape.MultiTapeProductFactory.new
  rw [fac_spawn_empty_eq]
  rw [Aeneas.Std.bind_ok]
  unfold automata.terms_multitape.MultiTapeProductFactory.with_terms
  rw [fac_clone_id]
  rw [Aeneas.Std.bind_ok]

/-- `MultiTapeProductFactory::to_product` is the product the factory describes. -/
theorem fac_to_product_eq (fac : MTFac) :
    automata.terms_multitape.MultiTapeProductFactory.to_product fac
      = Result.ok { _terms := fac._terms, _optimized := fac._optimized,
                    _annotation := fac._annotation } := by
  unfold automata.terms_multitape.MultiTapeProductFactory.to_product
  simp only [string_clone_id, Aeneas.Std.bind_ok]

/-- **`MultiTapeProduct::new`**: the product with the given terms, unoptimized and without an
annotation. -/
theorem mtp_new_eq (terms : alloc.vec.Vec MTT) :
    automata.terms_multitape.MultiTapeProduct.new terms
      = Result.ok { _terms := terms, _optimized := false, _annotation := "" } := by
  unfold automata.terms_multitape.MultiTapeProduct.new
  rw [fac_new_eq]
  simp only [Aeneas.Std.bind_ok, fac_to_product_eq]

/-! ## §3 `remap_term_to_multi_tape` -/

/-- The product `remap_term_to_multi_tape` builds from a state path: the path's states as
multi-tape terms at the term's position. -/
def pathProduct (pos : Std.I64) (sp : alloc.vec.Vec MTState) : MTP :=
  { _terms := alloc.vec.Vec.from ((alloc.vec.Vec.deref sp).val.map (comboTerm pos))
      (by rw [List.length_map]; exact Slice.length_ineq (alloc.vec.Vec.deref sp)),
    _optimized := false, _annotation := "" }

/-- The pure value of `remap_term_to_multi_tape`. -/
def remapTermRes (self : Remap) (t : Term) : core.result.Result MTP CTError :=
  match revLookupRes self t.state with
  | .Err e => .Err e
  | .Ok none => .Err (.HaltState t.state)
  | .Ok (some sp) => .Ok (pathProduct t.position sp)

/-- The map closure of `remap_term_to_multi_tape` is state-preserving: it turns a state into
a term at its captured position. -/
theorem remapTermClosure_call_mut
    (c : automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape.closure)
    (s : MTState) :
    core.ops.function.FnMut.call_mut
        (automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm)
        c s = Result.ok (comboTerm c s, c) := by
  show (do
      let p ← automata.terms_multitape.MultiTapeState.to_multi_tape_cell_state s
      let mtt ← automata.terms_multitape.MultiTapeTerm.new c p false
      Result.ok (mtt, c)) = Result.ok (comboTerm c s, c)
  rw [AutomataBuilder.IterCollectSpecs.toCellState_eq]
  simp only [Aeneas.Std.bind_ok]
  rw [AutomataBuilder.IterCollectSpecs.mttNew_eq c (s.tape_no, s.tape_cell_state) false]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- The `FromResidual` step the `?` operators of `remap_term_to_multi_tape` run. -/
theorem fromResidual_err (e : CTError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        MTP (core.convert.FromSame CTError) (.Err e) = Result.ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [bind_ok_bind]
  rfl

/-- **`remap_term_to_multi_tape`, value form.** -/
theorem remap_term_to_multi_tape_eq (self : Remap) (t : Term) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape self t
      = Result.ok (remapTermRes self t) := by
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape
  unfold remapTermRes
  rw [AutomataBuilder.ComboLeafSpecs.rev_lookup_eq]
  rw [Aeneas.Std.bind_ok]
  dsimp only
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  cases h : revLookupRes self t.state with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    exact fromResidual_err e
  | Ok o =>
    cases o with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [Aeneas.Std.bind_ok]
      dsimp only
      rw [show core.option.Option.ok_or (none : Option (alloc.vec.Vec MTState))
            (automata.multi_tape_builder.CompileTapesError.HaltState t.state)
          = Result.ok (core.result.Result.Err
              (automata.multi_tape_builder.CompileTapesError.HaltState t.state)) from rfl]
      rw [Aeneas.Std.bind_ok]
      dsimp only
      rw [Aeneas.Std.bind_ok]
      dsimp only
      exact fromResidual_err _
    | some sp =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [Aeneas.Std.bind_ok]
      dsimp only
      rw [show core.option.Option.ok_or (some sp)
            (automata.multi_tape_builder.CompileTapesError.HaltState t.state)
          = Result.ok (core.result.Result.Ok sp) from rfl]
      rw [Aeneas.Std.bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [Aeneas.Std.bind_ok]
      dsimp only
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref sp)
            = Result.ok ⟨alloc.vec.Vec.deref sp, 0⟩ from rfl]
      rw [Aeneas.Std.bind_ok]
      rw [show core.iter.traits.iterator.Iterator.map.default
            (core.iter.traits.iterator.IteratorSliceIter MTState)
            (automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm)
            ⟨alloc.vec.Vec.deref sp, 0⟩ t.position
          = Result.ok ({ iter := ⟨alloc.vec.Vec.deref sp, 0⟩, f := t.position } :
              core.iter.adapters.map.Map _ _)
          from rfl]
      rw [Aeneas.Std.bind_ok]
      have hlen : ((alloc.vec.Vec.deref sp).val.map (comboTerm t.position)).length
          ≤ Std.Usize.max := by
        rw [List.length_map]; exact Slice.length_ineq (alloc.vec.Vec.deref sp)
      rw [show core.iter.traits.iterator.Iterator.collect.default
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter MTState)
              (automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm))
            (core.iter.traits.collect.FromIteratorVec MTT)
            ({ iter := ⟨alloc.vec.Vec.deref sp, 0⟩, f := t.position } :
              core.iter.adapters.map.Map _ _)
          = Result.ok (alloc.vec.Vec.from ((alloc.vec.Vec.deref sp).val.map (comboTerm t.position)) hlen)
          from collect_map_slice
            (fnInst := automata.multi_tape_builder.MultiTapeStatePathRemap.remap_term_to_multi_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm)
            (φ := comboTerm t.position) (f := t.position)
            (hf := fun x => remapTermClosure_call_mut t.position x) (s := alloc.vec.Vec.deref sp) hlen]
      rw [Aeneas.Std.bind_ok]
      rw [mtp_new_eq]
      rw [Aeneas.Std.bind_ok]
      rfl

/-! ## §4 `MultiTapeProduct::merge_products` -/

abbrev SIter (T : Type) := core.slice.iter.Iter T

/-- The terms of a list of products, concatenated. -/
def mergeTerms (ps : List MTP) : List MTT := ps.flatMap (fun p => p._terms.val)

/-- The `_optimized` flag of the merge: `all` of the products' flags. -/
def mergeOpt (ps : List MTP) : Bool := ps.all (fun p => p._optimized)

/-- The `MultiTapeTerm` "copy" is the identity (`copy` is `clone`). -/
theorem mttCopy_eq (t : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
        t = Result.ok t := by
  unfold
    automata.terms_multitape.MultiTapeTerm.Insts.Automata_builderAutomataTerms_multitapeAbstractMultiTapeExpressionMultiTapeProductMultiTapeExpression.copy
  exact mtt_clone_id t

/-- **`merge_products_loop0_loop0`** (the inner loop, over one product's terms). -/
theorem mergeLoop1_eq (l : List MTT) :
    ∀ (it : SIter MTT), remaining it = l →
      ∀ acc : alloc.vec.Vec MTT,
        acc.val.length + l.length ≤ Std.Usize.max →
        ∃ v, automata.terms_multitape.MultiTapeProduct.merge_products_loop0_loop0 it acc
          = Result.ok v ∧ v.val = acc.val ++ l := by
  induction l with
  | nil =>
    intro it h acc hbound
    have hnil : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos it hlt
        rw [h] at hp
        simp at hp
      · rfl
    refine ⟨acc, ?_, by simp⟩
    rw [automata.terms_multitape.MultiTapeProduct.merge_products_loop0_loop0.eq_1, hnil]
    rw [Aeneas.Std.bind_ok]
    rfl
  | cons x rest ih =>
    intro it h acc hbound
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    have hlen1 : acc.val.length + 1 ≤ Std.Usize.max := by
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨acc1, hpush, hacc1⟩ := Vec_push_eq acc x hlen1
    obtain ⟨v, hrec, hv⟩ :=
      ih { slice := it.slice, i := it.i + 1 } hrest.symm acc1 (by
        rw [hacc1, List.length_append, List.length_singleton]
        simp only [List.length_cons] at hbound
        omega)
    refine ⟨v, ?_, ?_⟩
    · rw [automata.terms_multitape.MultiTapeProduct.merge_products_loop0_loop0.eq_1, hnext]
      rw [Aeneas.Std.bind_ok]
      rw [Aeneas.Std.uncurry_apply_pair]
      dsimp only
      rw [mttCopy_eq]
      rw [Aeneas.Std.bind_ok]
      rw [hpush]
      rw [Aeneas.Std.bind_ok]
      exact hrec
    · rw [hv, hacc1]; simp

/-- **`merge_products_loop0`** (the outer loop, over the products). -/
theorem mergeLoop0_eq (l : List MTP) :
    ∀ (it : SIter MTP), remaining it = l →
      ∀ acc : alloc.vec.Vec MTT,
        acc.val.length + (mergeTerms l).length ≤ Std.Usize.max →
        ∃ v, automata.terms_multitape.MultiTapeProduct.merge_products_loop0 it acc
          = Result.ok v ∧ v.val = acc.val ++ mergeTerms l := by
  induction l with
  | nil =>
    intro it h acc hbound
    have hnil : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos it hlt
        rw [h] at hp
        simp at hp
      · rfl
    refine ⟨acc, ?_, by simp [mergeTerms]⟩
    rw [automata.terms_multitape.MultiTapeProduct.merge_products_loop0.eq_1, hnil]
    rw [Aeneas.Std.bind_ok]
    rfl
  | cons x rest ih =>
    intro it h acc hbound
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    rw [mergeTerms, List.flatMap_cons] at hbound
    simp only [List.length_append] at hbound
    have hb : acc.val.length + (x._terms.val.length +
        (List.flatMap (fun p : MTP => p._terms.val) rest).length) ≤ Std.Usize.max := by
      omega
    have hbound1 : acc.val.length + x._terms.val.length ≤ Std.Usize.max := by omega
    obtain ⟨acc1, hacc1, hacc1val⟩ :=
      mergeLoop1_eq x._terms.val ⟨alloc.vec.Vec.deref x._terms, 0⟩
        (by simp [remaining, alloc.vec.Vec.deref]) acc hbound1
    obtain ⟨v, hrec, hv⟩ :=
      ih { slice := it.slice, i := it.i + 1 } hrest.symm acc1 (by
        rw [hacc1val]
        simp only [mergeTerms, List.length_append]
        omega)
    refine ⟨v, ?_, ?_⟩
    · rw [automata.terms_multitape.MultiTapeProduct.merge_products_loop0.eq_1, hnext]
      rw [Aeneas.Std.bind_ok]
      rw [Aeneas.Std.uncurry_apply_pair]
      dsimp only
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref x._terms)
            = Result.ok ⟨alloc.vec.Vec.deref x._terms, 0⟩ from rfl]
      rw [Aeneas.Std.bind_ok]
      rw [hacc1]
      rw [Aeneas.Std.bind_ok]
      exact hrec
    · rw [hv, hacc1val]
      simp only [mergeTerms, List.flatMap_cons, List.append_assoc]

/-- The merge closure of `merge_products` reads the product's `_optimized` flag and hands its
(empty) environment back unchanged. -/
theorem mergeClosure_call_mut
    (c : automata.terms_multitape.MultiTapeProduct.merge_products.closure) (p : MTP) :
    (automata.terms_multitape.MultiTapeProduct.merge_products.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductBool).call_mut
        c p = Result.ok (p._optimized, c) := by
  show (do Result.ok (p._optimized, ())) = Result.ok (p._optimized, ())
  rfl

/-- `MultiTapeProductFactory::with_optimized`. -/
theorem fac_with_optimized_eq (fac : MTFac) (b : Bool) :
    automata.terms_multitape.MultiTapeProductFactory.with_optimized fac b
      = Result.ok ({ fac with _optimized := b }, fac) := by
  unfold automata.terms_multitape.MultiTapeProductFactory.with_optimized
  rw [fac_clone_id]
  simp only [Aeneas.Std.bind_ok]

/-- **`merge_products`, value form** (field-wise, so that no `Vec.from` capacity proof has to
be carried through the record). -/
theorem merge_products_eq (products : MTPVec)
    (hlen : (mergeTerms products.val).length ≤ Std.Usize.max) :
    ∃ v, automata.terms_multitape.MultiTapeProduct.merge_products products = Result.ok v ∧
      v._terms.val = mergeTerms products.val ∧
      v._optimized = mergeOpt products.val ∧
      v._annotation = "" := by
  have hrem : remaining (⟨alloc.vec.Vec.deref products, 0⟩ : SIter MTP) = products.val := by
    simp [remaining, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  obtain ⟨terms, hterms, htermsval⟩ :=
    mergeLoop0_eq products.val ⟨alloc.vec.Vec.deref products, 0⟩ hrem
      (alloc.vec.Vec.new MTT) (by simpa using hlen)
  obtain ⟨b, it', hall, hb⟩ :=
    AutomataBuilder.IteratorSpecs.all_spec
      (automata.terms_multitape.MultiTapeProduct.merge_products.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductBool)
      (fun p => p._optimized) (fun f x => ⟨f, mergeClosure_call_mut f x⟩)
      (⟨alloc.vec.Vec.deref products, 0⟩ : SIter MTP) ()
  have htermsval' : terms.val = mergeTerms products.val := by
    simpa [alloc.vec.Vec.new] using htermsval
  have hb' : b = mergeOpt products.val := by
    rw [hb, mergeOpt]
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  refine ⟨{ _terms := terms, _optimized := b, _annotation := "" }, ?_, htermsval', hb', rfl⟩
  unfold automata.terms_multitape.MultiTapeProduct.merge_products
  simp only []
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref products)
        = Result.ok ⟨alloc.vec.Vec.deref products, 0⟩ from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [hterms]
  rw [Aeneas.Std.bind_ok]
  rw [fac_new_eq]
  rw [Aeneas.Std.bind_ok]
  rw [Aeneas.Std.bind_ok]
  rw [hall]
  rw [Aeneas.Std.bind_ok]
  rw [Aeneas.Std.uncurry_apply_pair]
  rw [fac_with_optimized_eq]
  rw [Aeneas.Std.bind_ok]
  rw [Aeneas.Std.uncurry_apply_pair]
  rw [fac_to_product_eq]

/-! ## §5 `remap_single_tape_terms` -/

/-- The fold over the input terms: the products, or the first error. -/
def remapTermsRes (self : Remap) : List Term → core.result.Result (List MTP) CTError
  | [] => .Ok []
  | t :: ts =>
    match remapTermRes self t with
    | .Ok p => match remapTermsRes self ts with
               | .Ok ps => .Ok (p :: ps)
               | .Err e => .Err e
    | .Err e => .Err e

/-- `mergeTerms` distributes over `++`. -/
theorem mergeTerms_append (a b : List MTP) :
    mergeTerms (a ++ b) = mergeTerms a ++ mergeTerms b := by
  simp [mergeTerms, List.flatMap_append]

/-- `mergeOpt` distributes over `++` (as `&&`). -/
theorem mergeOpt_append (a b : List MTP) : mergeOpt (a ++ b) = (mergeOpt a && mergeOpt b) := by
  simp [mergeOpt, List.all_append]

/-- `set_annotation` replaces the annotation. -/
theorem set_annotation_eq (self : MTP) (s : String) :
    automata.terms_multitape.MultiTapeProduct.set_annotation self s
      = Result.ok { self with _annotation := s } := by
  unfold automata.terms_multitape.MultiTapeProduct.set_annotation
  rfl

/-- `annotation.to_string()` is the modelled empty string. -/
theorem to_string_eq (annotation : Str) :
    alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay annotation
      = Result.ok "" := rfl

/-- **The remap loop, success case**: the fold over the remaining terms collects their
products, merges them, and annotates the result with the string of `annotation` (which the
`ToString` model makes empty). -/
theorem remapLoop_ok (self : Remap) (annotation : Str) :
    ∀ (l : List Term) (ps : List MTP), remapTermsRes self l = .Ok ps →
    ∀ (it : SIter Term), remaining it = l →
      ∀ acc : alloc.vec.Vec MTP,
        acc.val.length + l.length ≤ Std.Usize.max →
        (mergeTerms acc.val).length + (mergeTerms ps).length ≤ Std.Usize.max →
        ∃ v, automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop
              it self annotation acc = Result.ok (core.result.Result.Ok v) ∧
          v._terms.val = mergeTerms (acc.val ++ ps) ∧
          v._optimized = mergeOpt (acc.val ++ ps) ∧
          v._annotation = "" := by
  intro l
  induction l with
  | nil =>
    intro ps hps it h acc hbound hmerge
    have hps' : ps = [] := by cases hps; rfl
    subst hps'
    have hnil : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos it hlt
        rw [h] at hp
        simp at hp
      · rfl
    obtain ⟨mp, hmp, hmp1, hmp2, hmp3⟩ :=
      merge_products_eq acc (by simpa [mergeTerms] using hmerge)
    refine ⟨{ mp with _annotation := "" }, ?_, ?_, ?_, rfl⟩
    · rw [automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop.eq_1,
        hnil]
      simp only [Aeneas.Std.bind_ok, hmp, to_string_eq, set_annotation_eq]
      rfl
    · simp [hmp1, List.append_nil]
    · simp [hmp2, mergeOpt, List.append_nil]
  | cons t ts ih =>
    intro ps hps it h acc hbound hmerge
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨ht, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some t, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, ht]
    rw [remapTermsRes] at hps
    cases hrt : remapTermRes self t with
    | Err e => rw [hrt] at hps; cases hps
    | Ok p =>
      rw [hrt] at hps
      cases hrs : remapTermsRes self ts with
      | Err e => rw [hrs] at hps; cases hps
      | Ok ps' =>
        rw [hrs] at hps
        cases hps
        have hlen1 : acc.val.length + 1 ≤ Std.Usize.max := by
          simp only [List.length_cons] at hbound; omega
        obtain ⟨acc1, hpush, hacc1⟩ := Vec_push_eq acc p hlen1
        have hmerge1 : (mergeTerms acc1.val).length + (mergeTerms ps').length
            ≤ Std.Usize.max := by
          rw [hacc1, mergeTerms_append]
          simp only [mergeTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.length_append] at hmerge ⊢
          omega
        obtain ⟨v, hv, hv1, hv2, hv3⟩ :=
          ih ps' hrs { slice := it.slice, i := it.i + 1 } hrest.symm acc1 (by
            rw [hacc1, List.length_append, List.length_singleton]
            simp only [List.length_cons] at hbound
            omega) hmerge1
        refine ⟨v, ?_, ?_, ?_, hv3⟩
        · rw [automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop.eq_1,
            hnext]
          rw [Aeneas.Std.bind_ok]
          rw [Aeneas.Std.uncurry_apply_pair]
          simp only []
          rw [remap_term_to_multi_tape_eq]
          rw [Aeneas.Std.bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          rw [hrt]
          dsimp only [hrt]
          rw [Aeneas.Std.bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          rw [hpush]
          rw [Aeneas.Std.bind_ok]
          exact hv
        · rw [hv1, hacc1]
          simp only [mergeTerms, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc]
        · rw [hv2, hacc1, mergeOpt_append, mergeOpt_append]
          simp only [mergeOpt, List.all_append, List.all_cons, List.all_nil, Bool.true_and,
            Bool.and_true, Bool.and_assoc]

/-- **The remap loop, failure case**: the loop stops at the first error and reports it. -/
theorem remapLoop_err (self : Remap) (annotation : Str) (l : List Term) (e : CTError)
    (it : SIter Term) (acc : alloc.vec.Vec MTP) (he : remapTermsRes self l = .Err e)
    (h : remaining it = l) (hbound : acc.val.length + l.length ≤ Std.Usize.max) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop
      it self annotation acc = Result.ok (core.result.Result.Err e) := by
  induction l generalizing it acc e with
  | nil => cases he
  | cons t ts ih =>
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    obtain ⟨ht, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some t, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, ht]
    rw [remapTermsRes] at he
    cases hrt : remapTermRes self t with
    | Err e1 =>
      rw [hrt] at he
      have hEq1 : e = e1 := by injection he with h; exact h.symm
      rw [hEq1]
      rw [automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop.eq_1,
        hnext]
      rw [Aeneas.Std.bind_ok]
      rw [Aeneas.Std.uncurry_apply_pair]
      simp only []
      rw [remap_term_to_multi_tape_eq]
      rw [Aeneas.Std.bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [hrt]
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      rw [Aeneas.Std.bind_ok]
      exact fromResidual_err _
    | Ok p =>
      rw [hrt] at he
      cases hrs : remapTermsRes self ts with
      | Ok ps' => rw [hrs] at he; cases he
      | Err e2 =>
        rw [hrs] at he
        have hEq : e = e2 := by injection he with h; exact h.symm
        rw [hEq]
        have hlen1 : acc.val.length + 1 ≤ Std.Usize.max := by
          simp only [List.length_cons] at hbound; omega
        obtain ⟨acc1, hpush, hacc1⟩ := Vec_push_eq acc p hlen1
        have hbound1 : acc1.val.length + ts.length ≤ Std.Usize.max := by
          rw [hacc1, List.length_append, List.length_singleton]
          simp only [List.length_cons] at hbound
          omega
        rw [automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms_loop.eq_1,
          hnext]
        rw [Aeneas.Std.bind_ok]
        rw [Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [remap_term_to_multi_tape_eq]
        rw [Aeneas.Std.bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        rw [hrt]
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        rw [Aeneas.Std.bind_ok]
        try dsimp only
        rw [hpush]
        rw [Aeneas.Std.bind_ok]
        exact ih e2 { slice := it.slice, i := it.i + 1 } acc1 hrs hrest.symm hbound1

/-- **`remap_single_tape_terms`, value form.** -/
theorem remap_single_tape_terms_eq (self : Remap) (terms : Slice Term) (annotation : Str)
    (hbound : ∀ ps, remapTermsRes self terms.val = .Ok ps →
      (mergeTerms ps).length ≤ Std.Usize.max) :
    (∃ ps, remapTermsRes self terms.val = .Ok ps ∧
      ∃ v, automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms
            self terms annotation = Result.ok (core.result.Result.Ok v) ∧
        v._terms.val = mergeTerms ps ∧ v._optimized = mergeOpt ps ∧ v._annotation = "")
    ∨ (∃ e, remapTermsRes self terms.val = .Err e ∧
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms
          self terms annotation = Result.ok (core.result.Result.Err e)) := by
  by_cases hok : ∃ ps, remapTermsRes self terms.val = .Ok ps
  · obtain ⟨ps, hps⟩ := hok
    left
    refine ⟨ps, hps, ?_⟩
    obtain ⟨v, hv, hv1, hv2, hv3⟩ :=
      remapLoop_ok self annotation terms.val ps hps ⟨terms, 0⟩
        (by simp [remaining]) (alloc.vec.Vec.with_capacity MTP (Slice.len terms))
        (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, Slice.length_ineq])
        (by
          simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
            mergeTerms] using hbound ps hps)
    refine ⟨v, ?_, ?_, ?_, hv3⟩
    · unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms
      simp only [alloc.vec.Vec.with_capacity]
      rw [show core.slice.Slice.iter terms = Result.ok (⟨terms, 0⟩ : SIter Term) from rfl]
      simp only [Aeneas.Std.bind_ok]
      exact hv
    · rw [hv1]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    · rw [hv2]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  · right
    have herr : ∃ e, remapTermsRes self terms.val = .Err e := by
      cases h : remapTermsRes self terms.val with
      | Ok ps => exact absurd ⟨ps, h⟩ hok
      | Err e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := herr
    refine ⟨e, he, ?_⟩
    have hv := remapLoop_err self annotation terms.val e ⟨terms, 0⟩
      (alloc.vec.Vec.with_capacity MTP (Slice.len terms)) he (by simp [remaining])
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
        Slice.length_ineq])
    unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap_single_tape_terms
    simp only [alloc.vec.Vec.with_capacity]
    rw [show core.slice.Slice.iter terms = Result.ok (⟨terms, 0⟩ : SIter Term) from rfl]
    simp only [Aeneas.Std.bind_ok]
    exact hv

end AutomataBuilder.RemapTermsSpecs
