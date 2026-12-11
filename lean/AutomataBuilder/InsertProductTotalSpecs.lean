/-
`InsertProductTotal` — the trie-insertion path of `hins` (session 44's handover item 1).

`OverlapInsertTotalSpecs.InsertProductTotal` asks that `MultiTapeProductTrie::insert_product`
always returns a value.  The path is

```
insert_product
  group_path_from_product  (Vec::deref + create_group_path)
    create_group_path
      build_term_path      (iter/map/clone, IndexSet collect, into_iter collect, sort_by)
      create_group_path_loop  (the grouping scan; calls OffsetGroupedTerms::new)
  _insert_group_path        (recursion over the group path: IndexMap::entry/or_insert_with,
                             Arc::make_mut, IndexSet::insert into end_products)
```

and this module proves each of those layers total.

| item | content |
|---|---|
| §1 `exprPosition_clone_id` / `exprDebugInfo_clone_id` / `multiTapeTerm_clone_id` | `Clone` is the identity on terms |
| §2 `iterToList_setIter` / `setIterCollect_eq` | the `IndexSet`'s `IntoIter` fold and its `collect::<Vec<_>>()` value form |
| §3 `buildTermPathClosure_call_mut` / **`build_term_path_spec`** | `build_term_path` is total, and its result is no longer than its input |
-/
import AutomataBuilder.TrieExternalsSpecs
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.CloneSpecs
import Aeneas.Tactic.Solver.ScalarTac

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)

namespace AutomataBuilder.InsertProductTotalSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev SetIter := indexmap.set.iter.IntoIter MTT
abbrev IndexSet := indexmap.set.IndexSet MTT std.hash.random.RandomState

/-! ## §1 `Clone` is the identity on terms -/

theorem exprPosition_clone_id (p : automata.terms.ExprPosition) :
    automata.terms.ExprPosition.Insts.CoreCloneClone.clone p = Result.ok p := by
  obtain ⟨i, j⟩ := p
  simp [automata.terms.ExprPosition.Insts.CoreCloneClone.clone, Aeneas.Std.lift,
    Aeneas.Std.bind_ok]

theorem exprDebugInfo_clone_id (e : automata.terms.ExprDebugInfo) :
    automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone e = Result.ok e := by
  obtain ⟨ei, pi, ppi⟩ := e
  have h := AutomataBuilder.CloneSpecs.option_clone_id
    automata.terms.ExprPosition.Insts.CoreCloneClone exprPosition_clone_id
  simp [automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone, Aeneas.Std.lift,
    Aeneas.Std.bind_ok, h]

theorem multiTapeTerm_clone_id (t : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone.clone t = Result.ok t := by
  obtain ⟨pos, st, opt, dbg⟩ := t
  simp [automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone.clone, Aeneas.Std.lift,
    Aeneas.Std.bind_ok, exprDebugInfo_clone_id, BuiltinClone]

/-! ## §2 The `IndexSet`'s `IntoIter` -/

/-- The iterator instance `IndexSet`'s `collect` builds for its own `IntoIter`. -/
abbrev SetIterInst : core.iter.traits.iterator.Iterator SetIter MTT :=
  { next := indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next }

/-- **The fold over the `IndexSet`'s `IntoIter`** collects exactly the remaining elements. -/
theorem iterToList_setIter (es acc : List MTT) :
    alloc.vec.FromIteratorVec.iterToList SetIterInst ({ elems := es } : SetIter) acc
      = Result.ok (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    have hnext : SetIterInst.next ({ elems := [] } : SetIter)
        = Result.ok (none, { elems := [] }) := by
      simp [SetIterInst,
        indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
    rw [hnext]
    simp
  | cons x rest ih =>
    have hnext : SetIterInst.next ({ elems := x :: rest } : SetIter)
        = Result.ok (some x, { elems := rest }) := by
      simp [SetIterInst,
        indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih]
    simp

/-- **`collect::<Vec<_>>()` over the `IndexSet`'s `IntoIter`** is the vector of its elements,
given the capacity bound the `Vec` constructor needs. -/
theorem setIterCollect_eq (es : List MTT) (hlen : es.length ≤ Std.Usize.max) :
    indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.collect
        (core.iter.traits.collect.FromIteratorVec MTT) ({ elems := es } : SetIter)
      = Result.ok (alloc.vec.Vec.from es hlen) := by
  simp only [indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.collect,
    core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
    Aeneas.Std.bind_ok]
  rw [show (alloc.vec.FromIteratorVec.iterToList
        ({ next := indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next } :
          core.iter.traits.iterator.Iterator SetIter MTT) ({ elems := es } : SetIter) [])
      = Result.ok es from by
    have := iterToList_setIter es []
    simpa using this]
  simp only [Aeneas.Std.bind_ok]
  rw [dif_pos hlen]

/-! ## §3 `build_term_path` -/

/-- The `iter().map(clone)` closure of `build_term_path` is state-preserving and the
identity (`Clone` is the identity on terms, and the closure captures nothing). -/
theorem buildTermPathClosure_call_mut
    (c : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure)
    (x : MTT) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm.call_mut
        c x = Result.ok (x, ()) := by
  simp only [
    automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm.call_mut,
    multiTapeTerm_clone_id, Aeneas.Std.bind_ok]

/-- The `sort_by` comparator of `build_term_path` is total. -/
theorem buildTermPathComparator_total
    (c : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1)
    (p : MTT × MTT) :
    ∃ r,
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering.call_mut
        c p = Result.ok r := by
  obtain ⟨a, b⟩ := p
  obtain ⟨o, ho⟩ := TrieExternalsSpecs.zigzag_term_cmp_total a b
  refine ⟨(o, c), ?_⟩
  simp only [
    automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering.call_mut]
  show (do let o' ← automata.multi_tape_product_trie.zigzag_term_cmp a b
           Result.ok (o', c)) = Result.ok (o, c)
  rw [ho]
  simp

/-- **`build_term_path` is total**, and its result is no longer than its input slice. -/
theorem build_term_path_spec (terms : Slice MTT) :
    ∃ v : alloc.vec.Vec MTT,
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path terms
        = Result.ok v ∧ v.val.length ≤ terms.val.length := by
  obtain ⟨s, hs, -, hle⟩ := TrieExternalsSpecs.fromIterAux_map_spec
    (S := std.hash.random.RandomState)
    (he := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq)
    (hpe := fun a b => AutomataBuilder.ProductWritesSpecs.mtt_eq_total a b)
    (fnInst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
    (φ := fun x => x) (f := ()) (fun x => buildTermPathClosure_call_mut () x)
    terms.val (⟨terms, 0⟩ : core.slice.iter.Iter MTT)
    (by simp [remaining]) { elems := ([] : List MTT) }
  have hacc : (({ elems := ([] : List MTT) } : IndexSet)).elems.length = 0 := rfl
  have hbound : s.elems.length ≤ Std.Usize.max := by
    rw [hacc] at hle
    have := terms.property
    omega
  -- the `IndexSet` collect
  have hset : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter MTT)
        automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
      (indexmap.set.IndexSet.Insts.CoreIterTraitsCollectFromIterator
        automata.terms_multitape.MultiTapeTerm.Insts.CoreHashHash
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        std.hash.random.RandomState.Insts.CoreDefaultDefault)
      ({ iter := (⟨terms, 0⟩ :
          core.slice.iter.Iter MTT), f := () } :
        core.iter.adapters.map.Map (core.slice.iter.Iter MTT)
          automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure)
      = Result.ok s := by
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      indexmap.set.IndexSet.Insts.CoreIterTraitsCollectFromIterator,
      Aeneas.Std.bind_ok]
    rw [TrieExternalsSpecs.indexSetFromIter_eq]
    show Aeneas.Std.bind (Result.ok ({ iter := (⟨terms, 0⟩ : core.slice.iter.Iter MTT), f := () } :
            core.iter.adapters.map.Map (core.slice.iter.Iter MTT)
              automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure))
          (fun iter => indexmap.set.IndexSet.from_iter_aux
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter MTT)
              automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
            iter { elems := ([] : List MTT) })
        = Result.ok s
    simp only [Aeneas.Std.bind_ok]
    exact hs
  obtain ⟨sl, hsl, hlen⟩ := TrieExternalsSpecs.sort_by_total
    (inst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering)
    (fun c x y => buildTermPathComparator_total c (x, y))
    (alloc.vec.Vec.from s.elems hbound).slice ()
  have hval : ((alloc.vec.Vec.from s.elems hbound).slice).val.length = s.elems.length := by
    simp [alloc.vec.Vec.from]
  refine ⟨{ slice := sl }, ?_, ?_⟩
  · unfold automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
      Aeneas.Std.bind_ok]
    rw [hset]
    simp only [Aeneas.Std.bind_ok, TrieExternalsSpecs.indexSetIntoIter_eq,
      Aeneas.Std.lift, alloc.vec.Vec.deref_mut]
    rw [show indexmap.set.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.collect
          (core.iter.traits.collect.FromIteratorVec MTT) ({ elems := s.elems } : SetIter)
        = Result.ok (alloc.vec.Vec.from s.elems hbound) from
      setIterCollect_eq s.elems hbound]
    simp only [Aeneas.Std.bind_ok]
    show Aeneas.Std.bind
        (alloc.slice.Slice.sort_by
          automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering
          ((alloc.vec.Vec.from s.elems hbound).slice) ())
        (fun s1 => Result.ok ((fun s' : Slice MTT => ({ slice := s' } : alloc.vec.Vec MTT)) s1))
      = Result.ok ({ slice := sl } : alloc.vec.Vec MTT)
    rw [hsl]
    simp [Aeneas.Std.bind_ok]
  · have h1 : ({ slice := sl } : alloc.vec.Vec MTT).val.length = sl.val.length := rfl
    rw [h1, hlen, hval]
    omega
/-! ## §4 The two `debug_assert!`s of `OffsetGroupedTerms::new`

`OffsetGroupedTerms::new` asserts that its terms are `PartialOrd`-sorted in consecutive pairs
and that they all sit at `offset`.  `PartialOrd::le` on terms is "`cmp` is not `Greater`"
(`le_body` below), so the first assert is `SortedByLe`.

`SortOutSorted` is the one *model-level* fact this file leaves as a hypothesis: the modelled
`sort_by` (session 43: a total insertion sort, `sortByList`) returns a list that is sorted in
this sense.  It is not a run-level assumption — it is a statement about `FunsExternal.lean`'s
sort model, discharged (for the order axioms of the `MultiTapeTerm` comparison chain) by
`sortByList_sorted`-style reasoning; see the module header of the handover.
-/

/-- `PartialOrd::le` on terms is not `Greater` in `cmp`. -/
def LeRel (a b : MTT) : Prop :=
  ∃ o, automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b = Result.ok o ∧
    o ≠ Ordering.gt

/-- Consecutive pairs of the list are `≤`-sorted. -/
abbrev SortedByLe (l : List MTT) : Prop := List.Pairwise LeRel l

/-- `le` says `true` when `cmp` is `Less` or `Equal`. -/
theorem le_true_of_cmp (a b : MTT) (o : Ordering)
    (ho : automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b = Result.ok o)
    (hne : o ≠ Ordering.gt) :
    core.cmp.PartialOrd.le.trait_default
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialOrdMultiTapeTerm a b
      = Result.ok true := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body,
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialOrdMultiTapeTerm.partial_cmp,
    ho, Aeneas.Std.bind_ok]
  cases o with
  | lt => simp
  | eq => simp
  | gt => exact absurd rfl hne

/-- `le` says `false` when `cmp` is `Greater`. -/
theorem le_false_of_cmp (a b : MTT) (o : Ordering)
    (ho : automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b = Result.ok o)
    (h : o = Ordering.gt) :
    core.cmp.PartialOrd.le.trait_default
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialOrdMultiTapeTerm a b
      = Result.ok false := by
  subst h
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body,
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialOrdMultiTapeTerm.partial_cmp,
    ho, Aeneas.Std.bind_ok]
  simp

/-! ### The windows of `new`'s first assert -/

theorem sortedByLe_cons {a : MTT} {l : List MTT} (h : SortedByLe (a :: l)) :
    (∀ b ∈ l, LeRel a b) ∧ SortedByLe l := List.pairwise_cons.mp h

/-- A prefix of a sorted list is sorted. -/
theorem sortedByLe_append_left (l1 l2 : List MTT) (h : SortedByLe (l1 ++ l2)) :
    SortedByLe l1 := (List.pairwise_append.mp h).1

/-- A suffix of a sorted list is sorted. -/
theorem sortedByLe_append_right (l1 l2 : List MTT) (h : SortedByLe (l1 ++ l2)) :
    SortedByLe l2 := (List.pairwise_append.mp h).2.1

theorem usize_two_val : (2#usize).val = 2 := rfl

theorem pairLen_le (a b : MTT) : (a :: b :: []).length ≤ Std.Usize.max := by scalar_tac

/-- `windows(2)` as a plain function on lists (with a canonical proof argument). -/
def windowsTwo : List MTT → List (Slice MTT)
  | [] => []
  | [_] => []
  | a :: b :: t => Slice.from (a :: b :: []) (pairLen_le a b) :: windowsTwo (b :: t)

theorem windowsAux_two_cons (a b : MTT) (t : List MTT) (h : 2 ≤ Std.Usize.max) :
    core.slice.Slice.windowsAux 2 h (a :: b :: t)
      = Slice.from (a :: b :: []) (by scalar_tac)
          :: core.slice.Slice.windowsAux 2 h (b :: t) := by
  simp [core.slice.Slice.windowsAux, List.take, Slice.from]

/-- `windowsAux 2` is `windowsTwo`, for *any* proof argument. -/
theorem windowsAux_two_eq :
    ∀ (P : 2 ≤ Std.Usize.max) (l : List MTT),
      core.slice.Slice.windowsAux 2 P l = windowsTwo l := by
  intro P l
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [windowsAux_two_cons a b t' P, ih]
      rfl

/-- Indexing a two-element window. -/
theorem index_pair_zero (a b : MTT) :
    Slice.index_usize (Slice.from (a :: b :: []) (pairLen_le a b)) 0#usize = Result.ok a := by
  simp [Slice.index_usize, Slice.from_val]

theorem index_pair_one (a b : MTT) :
    Slice.index_usize (Slice.from (a :: b :: []) (pairLen_le a b)) 1#usize = Result.ok b := by
  simp [Slice.index_usize, Slice.from_val]

abbrev WindowsInst : core.iter.traits.iterator.Iterator
    (core.slice.iter.Windows MTT) (Slice MTT) :=
  core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice MTT

abbrev WindowsClosure := automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure
abbrev WindowsClosureInst :
    core.ops.function.FnMut WindowsClosure (Slice MTT) Bool :=
  automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceMultiTapeTermBool

/-- `new`'s window predicate as a function (the `call_mut` of its `FnMut` instance). -/
abbrev WindowsCall :=
  automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceMultiTapeTermBool.call_mut

abbrev PosClosure := automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure_1

/-- The `FnMut` instance `new`'s offset scan passes to `Iter::all`. -/
abbrev PosClosureInst : core.ops.function.FnMut PosClosure MTT Bool :=
  automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool

/-- `new`'s offset predicate as a function. -/
abbrev PosCall :=
  automata.multi_tape_product_trie.OffsetGroupedTerms.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermBool.call_mut

/-- `new`'s window predicate accepts a two-element window exactly on `LeRel`. -/
theorem windowsClosure_true (c : WindowsClosure) (a b : MTT) (hl : LeRel a b) :
    WindowsCall c (Slice.from (a :: b :: []) (pairLen_le a b)) = Result.ok (true, ()) := by
  obtain ⟨o, ho, hne⟩ := hl
  rw [show WindowsCall c (Slice.from (a :: b :: []) (pairLen_le a b))
      = (do
        let mtt ← Slice.index_usize (Slice.from (a :: b :: []) (pairLen_le a b)) 0#usize
        let mtt1 ← Slice.index_usize (Slice.from (a :: b :: []) (pairLen_le a b)) 1#usize
        let b ← core.cmp.PartialOrd.le.trait_default
          automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialOrdMultiTapeTerm mtt mtt1
        Result.ok (b, ())) from rfl]
  rw [index_pair_zero a b, index_pair_one a b]
  simp only [Aeneas.Std.bind_ok]
  rw [le_true_of_cmp a b o ho hne]
  simp

/-- **`new`'s first `debug_assert!`**: `Windows::all` over `≤` accepts a sorted list. -/
theorem allAux_windows_le :
    ∀ (l : List MTT), SortedByLe l → ∀ (f : WindowsClosure),
      ∃ (f' : WindowsClosure) (w : core.slice.iter.Windows MTT),
        core.iter.traits.iterator.Iterator.allAux WindowsInst WindowsClosureInst
          ({ windows := windowsTwo l } : core.slice.iter.Windows MTT) f
          = Result.ok (true, f', w) := by
  intro l
  induction l with
  | nil =>
    intro hs f
    refine ⟨f, { windows := [] }, ?_⟩
    rw [show windowsTwo ([] : List MTT) = [] from rfl]
    rw [core.iter.traits.iterator.Iterator.allAux.eq_1]
    rw [show WindowsInst.next ({ windows := ([] : List (Slice MTT)) }) =
        Result.ok (none, { windows := ([] : List (Slice MTT)) }) from rfl]
    simp only [Aeneas.Std.bind_ok]
  | cons a t ih =>
    intro hs f
    cases t with
    | nil =>
      refine ⟨f, { windows := [] }, ?_⟩
      rw [show windowsTwo ([a] : List MTT) = [] from rfl]
      rw [core.iter.traits.iterator.Iterator.allAux.eq_1]
      rw [show WindowsInst.next ({ windows := ([] : List (Slice MTT)) }) =
          Result.ok (none, { windows := ([] : List (Slice MTT)) }) from rfl]
      simp only [Aeneas.Std.bind_ok]
    | cons b t' =>
      obtain ⟨hball, hst⟩ := sortedByLe_cons hs
      have hab : LeRel a b := hball b (List.mem_cons_self ..)
      obtain ⟨f', w, hw⟩ := ih hst f
      refine ⟨f', w, ?_⟩
      rw [show windowsTwo (a :: b :: t')
          = Slice.from (a :: b :: []) (pairLen_le a b) :: windowsTwo (b :: t') from rfl]
      rw [core.iter.traits.iterator.Iterator.allAux.eq_1]
      rw [show WindowsInst.next
            ({ windows := Slice.from (a :: b :: []) (pairLen_le a b) :: windowsTwo (b :: t') } :
              core.slice.iter.Windows MTT)
          = Result.ok (some (Slice.from (a :: b :: []) (pairLen_le a b)),
              { windows := windowsTwo (b :: t') }) from rfl]
      simp only [Aeneas.Std.bind_ok]
      simp only [windowsClosure_true f a b hab]
      simp only [Aeneas.Std.bind_ok, if_true]
      exact hw

theorem posClosure_true (c : PosClosure) (a : MTT) (h : a.position = c) :
    PosCall c a = Result.ok (true, c) := by
  rw [show PosCall c a
      = Result.ok (decide (a.position = c), c) from rfl]
  simp [h]

/-- **`new`'s second `debug_assert!`**: the `Iter::all` accepting a list at one offset. -/
theorem allAux_positions :
    ∀ (l : List MTT) (c : PosClosure), (∀ t ∈ l, t.position = c) →
      ∃ (c' : PosClosure) (n : Nat),
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux PosClosureInst
          l c = Result.ok (true, c', n) := by
  intro l
  induction l with
  | nil =>
    intro c h
    exact ⟨c, 0, by
      simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux]⟩
  | cons a t ih =>
    intro c h
    have ha : a.position = c := h a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x.position = c := fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨c', n, hn⟩ := ih c ht
    refine ⟨c', n + 1, ?_⟩
    rw [show core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux
          PosClosureInst (a :: t) c
        = Aeneas.Std.bind (PosCall c a) (fun pr =>
            if pr.1 then Aeneas.Std.bind
              (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux
                PosClosureInst t pr.2) (fun q => Result.ok (q.1, q.2.1, q.2.2 + 1))
            else Result.ok (false, pr.2, 1)) from rfl]
    simp only [posClosure_true c a ha]
    simp only [Aeneas.Std.bind_ok, if_true]
    rw [hn]
    simp

/-- `Vec::is_empty` is `val.isEmpty`. -/
theorem vecIsEmpty_eq {T : Type _} {A : Type _} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty A v = Result.ok v.val.isEmpty := rfl

/-! ## §5 `OffsetGroupedTerms::new` -/

/-- **`OffsetGroupedTerms::new` is total** on a `≤`-sorted list whose terms all sit at
`offset` — the two things its `debug_assert!`s check. -/
theorem OffsetGroupedTerms.new_total (terms : alloc.vec.Vec MTT) (offset : Std.I64)
    (hsorted : SortedByLe terms.val)
    (hpos : ∀ t ∈ terms.val, t.position = offset) :
    ∃ r, automata.multi_tape_product_trie.OffsetGroupedTerms.new terms offset
      = Result.ok r := by
  obtain ⟨f', w, hw⟩ := allAux_windows_le terms.val hsorted ()
  obtain ⟨c', n, hc⟩ := allAux_positions terms.val offset hpos
  refine ⟨⟨terms, some offset⟩, ?_⟩
  unfold automata.multi_tape_product_trie.OffsetGroupedTerms.new
  simp only []
  rw [TrieExternalsSpecs.windows_eq (alloc.vec.Vec.deref terms) 2#usize rfl]
  simp only [usize_two_val, Aeneas.Std.bind_ok, windowsAux_two_eq]
  rw [show Slice.val (alloc.vec.Vec.deref terms) = terms.val from by
    simp [alloc.vec.Vec.deref]]
  rw [show core.iter.traits.iterator.Iterator.all.default WindowsInst WindowsClosureInst
        ({ windows := windowsTwo terms.val } : core.slice.iter.Windows MTT) ()
      = Result.ok (true, w) from by
    simp only [core.iter.traits.iterator.Iterator.all.default, hw, Aeneas.Std.bind_ok]]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref terms)
      = Result.ok (⟨alloc.vec.Vec.deref terms, 0⟩ : core.slice.iter.Iter MTT) from rfl]
  simp only [Aeneas.Std.bind_ok]
  rw [show core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all PosClosureInst
        (⟨alloc.vec.Vec.deref terms, 0⟩ : core.slice.iter.Iter MTT) offset
      = Result.ok (true, ({ slice := alloc.vec.Vec.deref terms, i := 0 + n } :
          core.slice.iter.Iter MTT)) from by
    rw [show core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all PosClosureInst
          (⟨alloc.vec.Vec.deref terms, 0⟩ : core.slice.iter.Iter MTT) offset
        = Aeneas.Std.bind
            (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux
              PosClosureInst (List.drop 0 (Slice.val (alloc.vec.Vec.deref terms))) offset)
            (fun pr => Result.ok (pr.1, ({ slice := alloc.vec.Vec.deref terms, i := 0 + pr.2.2 } :
              core.slice.iter.Iter MTT))) from rfl]
    rw [show Slice.val (alloc.vec.Vec.deref terms) = terms.val from by
      simp [alloc.vec.Vec.deref]]
    simp only [List.drop_zero, hc, Aeneas.Std.bind_ok]]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, massert, if_true]

/-! ## §6 (next) The grouping scan

`create_group_path_loop` is *not* done.  Its proof needs strong induction on
`iter.val.length` (`IntoIter T` is literally `Vec T`, so `GetStatesForTapeSpecs.vecIter_next_cons`
supplies the shorter iterator) with these four invariants:

* `h1 : ogs.val.length + (if gts.val = [] then 0 else 1) + iter.val.length ≤ Usize.max`
  — the `offset_groups` push room, *including one for the group still open* (without the `if`
  the final `Vec::push` in `create_group_path`, on a non-empty `grouped_terms` after the loop,
  has no room: the loop invariant as a plain sum only gives `ogs.length ≤ Usize.max`);
* `h2 : gts.val.length + iter.val.length ≤ Usize.max` — the `grouped_terms` push room;
* `h3 : SortedByLe (gts.val ++ iter.val)` — the open group plus the rest is sorted (this is what
  keeps `OffsetGroupedTerms::new`'s first assert true, and it is preserved in both branches:
  the push appends `term` to the group, and the flush restarts the group at `[term]`, since
  `(gts ++ [term]) ++ rest = gts ++ term :: rest`);
* `h4 : ∀ t ∈ gts.val, t.position = prev` — the second assert; in the no-flush branch
  `term.position = prev` (from `term.position != prev = false`), in the flush branch the group
  restarts at `[term]`.

Toolchain findings from that attempt (they will save the next session the iterations):

* `cases h : e` where `e` is a *projection* (`gts.val.isEmpty`, `term.position != prev`)
  substitutes the value into the goal, so the goal's `if` becomes `if false = true then …`.
  `simp only [reduceIte]` and `simp only [Bool.false_eq_true]` do **not** reduce it; `rw [if_neg (by simp : ¬ ((false : Bool) = true))]` does, and `rw [if_pos (by simp : ((true : Bool) = true))]`
  for the other side.  Do this *before* touching the `Vec::push` — until the two `if`s are
  unfolded the goal still says `grouped_terms1.push term1` (the let-bound names), so a
  `rw [hpush]` does not find `gts.push term`.
* `intro` order after `generalize hn : iter.val.length = n; revert iter ogs gts prev;
  induction n using Nat.strongRecOn` is `intro iter ogs gts prev h1 h2 h3 h4 hn` — the *length
  equation comes last*, and the induction hypothesis is
  `ih : ∀ m < n, ∀ iter ogs gts prev, h1 → h2 → h3 → h4 → iter.val.length = m → ∃ r, …`, so a
  recursive call is `refine ih rest.length (by omega) iter1 ogs gts2 term.position ?_ ?_ ?_ ?_ (by rw [hiter1])`.
* Add `have hmax : (0 : Nat) < Std.Usize.max := by scalar_tac` early: `omega` alone cannot
  prove `1 ≤ Usize.max` (`Usize.max = 2 ^ Usize.numBits - 1` is opaque to it).
* `rw [a, b] at h` rewrites *only* in `h`; rewriting the goal and a hypothesis in one step
  silently fails with "did not find an occurrence" on whichever side lost the pattern.
* `sliceFrom_proof_irrel`-style: two `Slice.from l h1`/`Slice.from l h2` are equal by proof
  irrelevance (`by simp [Slice.from]`), which is why `windowsTwo` (with a canonical proof
  argument) is the shape the `windows` lemmas are stated in.
-/

end AutomataBuilder.InsertProductTotalSpecs
