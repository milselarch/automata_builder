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
| §4 `LeRel` / `SortedByLe` / `windowsTwo` / `allAux_windows_le` / `allAux_positions` | `OffsetGroupedTerms::new`'s two `debug_assert!`s |
| §5 **`OffsetGroupedTerms.new_total`** | `new` is total on a `≤`-sorted list at one offset |
| §5b `termKey` / **`zigzag_term_cmp_eq`** / `compareLe_iff` / `ZigLe` / `insertSorted_pairwise` / `sortByList_pairwise` / **`build_term_path_sorted`** / `zigzagCmp_of_pos_eq` / `sortedByLe_of_pairwise_zigLe` | the sort's own order: `zigzag_term_cmp` is `compare` of `(|position|, position < 0, position, state)`, so the modelled sort returns a `ZigLe`-sorted list, and a `ZigLe`-sorted run of equal positions is `SortedByLe` |
| §6 `loop_nil` / `loop_gts_nil` / `loop_flush` / `loop_noflush` / **`create_group_path_loop_total`** / **`create_group_path_total`** | the grouping scan and `create_group_path` are total |
| §7 (not done) `_insert_group_path` / `insert_product` | the trie descent |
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
abbrev IntoIter := alloc.vec.into_iter.IntoIter MTT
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

The assertion is *not* the statement "`build_term_path`'s output is sorted in this order": the
sort compares `(|position|, position < 0, position, state)` (handover session 46, §5b), which
differs from `LeRel` across a change of sign — e.g. `5` then `-6`.  What is true, and what the
grouping scan uses, is that at *equal* positions the two orders coincide
(`zigzagCmp_of_pos_eq`), so a `ZigLe`-sorted run of equal positions is `SortedByLe`
(`sortedByLe_of_pairwise_zigLe`).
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

/-! ## §5b `SortOutSorted`, corrected: the modelled sort is sorted by its own key

The handover's `SortOutSorted` (`build_term_path`'s output is `SortedByLe`, i.e. sorted in the
`MultiTapeTerm` order `LeRel`) is **false**: `build_term_path` sorts with `zigzag_term_cmp`, whose
key is `(|position|, position < 0, position, state.1, state.2)`, while `LeRel` compares
`(position, state.1, state.2)`.  Two terms at `5` and `-6` come out in that (zigzag) order but are
`Greater` in the `LeRel` order.  What the grouping scan needs is only the *within-group* case
(a group is a run of equal positions, and at equal positions the two orders coincide —
`zigzagCmp_of_pos_eq`), so the usable statement is:

* `zigzag_term_cmp a b = ok (compare (termKey a) (termKey b))` (`termKey` is the key above, as a
  `List Int` and `compare` is the lexicographic order of `Init/Data/Ord/Basic.lean`);
* hence `≠ gt` of the zigzag comparator is a total preorder (`ZigLe_trans`, `ZigLe_total`);
* hence the modelled insertion sort's output is `Pairwise ZigLe` (`sortByList_pairwise`,
  `build_term_path_sorted`);
* and at equal positions `≠ gt` of the zigzag comparator *is* `LeRel`
  (`leRel_of_zigzagLe_pos_eq`), so a group is `SortedByLe` (`sortedByLe_of_pairwise_zigLe`).

Nothing here is assumed: all of it is proved, and `SortOutSorted` is not needed anywhere.
-/

open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)



/-- The sort key of a term, as a lexicographic list of `Int`s: this is exactly the order the
`zigzag_term_cmp` chain compares in, `(|position|, position < 0, position, state.1, state.2)`. -/
def termKey (a : MTT) : List Int :=
  [((a.position.val.natAbs % 2 ^ 64 : Nat) : Int),
   (if decide (a.position < 0#i64) then 1 else 0),
   a.position.val,
   (a.state.1.val : Int),
   (a.state.2.val : Int)]

/-- Lexicographic `≤` on `Int` lists. -/
abbrev KeyLe (k1 k2 : List Int) : Prop := ¬ List.Lex (· < ·) k2 k1

theorem int_cmp_lt (a b : Int) : compare a b = Ordering.lt ↔ a < b :=
  compareOfLessAndEq_eq_lt

theorem int_cmp_eq (a b : Int) : compare a b = Ordering.eq ↔ a = b :=
  compareOfLessAndEq_eq_eq (fun x => le_refl x) (fun {x y} => not_le)

theorem int_cmp_gt (a b : Int) : compare a b = Ordering.gt ↔ b < a :=
  compareOfLessAndEq_eq_gt (fun {x y} h1 h2 => le_antisymm h1 h2)
    (fun x y => le_total x y) (fun {x y} => not_le) a b

theorem compareLe_iff :
    ∀ (l1 l2 : List Int), compare l1 l2 ≠ Ordering.gt ↔ KeyLe l1 l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => simp [KeyLe]
    | cons b l2 => simp [KeyLe]
  | cons a l1 ih =>
    intro l2
    cases l2 with
    | nil => simp [KeyLe]
    | cons b l2 =>
      rw [List.compare_cons_cons]
      have hih := ih l2
      have hcons : KeyLe (a :: l1) (b :: l2) ↔
          ¬ (b < a) ∧ (b ≠ a ∨ KeyLe l1 l2) := by
        simp only [KeyLe, List.cons_lex_cons_iff, not_or, not_and_or]
      rw [hcons]
      generalize ho : compare a b = o
      cases o with
      | lt =>
        have hab : a < b := (int_cmp_lt a b).mp ho
        rw [Ordering.lt_then]
        exact ⟨fun _ => ⟨by omega, Or.inl (by omega)⟩, fun _ => by simp⟩
      | eq =>
        have hab : a = b := (int_cmp_eq a b).mp ho
        subst hab
        rw [Ordering.eq_then]
        rw [hih]
        simp
      | gt =>
        have hba : b < a := (int_cmp_gt a b).mp ho
        rw [Ordering.gt_then]
        exact ⟨fun h => absurd rfl h, fun h => absurd h.1 (by omega)⟩

/-! ### The comparison chain of `zigzag_term_cmp` -/

theorem thenWith_eq {F : Type _} (inst : core.ops.function.FnOnce F Unit Ordering)
    (f : F) (o r : Ordering) (h : inst.call_once f () = Result.ok r) :
    core.cmp.Ordering.then_with inst o f = Result.ok (o.then r) := by
  cases o <;> simp [core.cmp.Ordering.then_with, h]

theorem pairU64Bool_cmp_eq (i i1 : Std.U64) (f f1 : Bool) :
    Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 Bool.Insts.CoreCmpOrd (i, f) (i1, f1)
      = Result.ok ((compare i.val i1.val).then (compare f f1)) := by
  simp only [Pair.Insts.CoreCmpOrd.cmp, TrieExternalsSpecs.ordU64_cmp,
    TrieExternalsSpecs.bool_cmp, Aeneas.Std.bind_ok]
  cases hc : compare i.val i1.val <;> simp [hc, Ordering.then]

theorem pairU16U32_cmp_eq (s : Std.U16 × Std.U32) (s1 : Std.U16 × Std.U32) :
    Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU16 core.cmp.OrdU32 s s1
      = Result.ok ((compare s.1.val s1.1.val).then (compare s.2.val s1.2.val)) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨a1, b1⟩ := s1
  simp only [Pair.Insts.CoreCmpOrd.cmp, TrieExternalsSpecs.ordU16_cmp,
    TrieExternalsSpecs.ordU32_cmp, Aeneas.Std.bind_ok]
  cases hc : compare a.val a1.val <;> simp [hc, Ordering.then]

theorem mttCmp_eq (a b : MTT) :
    automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b
      = Result.ok ((compare a.position.val b.position.val).then
          ((compare a.state.1.val b.state.1.val).then
            (compare a.state.2.val b.state.2.val))) := by
  rw [show automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b
      = Aeneas.Std.bind (Result.ok (compare a.position.val b.position.val))
          (fun o => core.cmp.Ordering.then_with
            (automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering)
            o (a, b)) from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [thenWith_eq (F := automata.terms_multitape.OrdMultiTapeTerm.cmp.closure)
    (f := (a, b)) _ _ _ (by
    have h1 : (automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) ()
        = Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU16 core.cmp.OrdU32 a.state b.state := rfl
    rw [h1, pairU16U32_cmp_eq])]

theorem ofNatCore_val_int (m : Nat) (h : m < 2 ^ Std.UScalarTy.U64.numBits) :
    ((UScalar.ofNatCore m h : Std.U64) : Int) = (m : Int) := rfl

theorem compareNatInt (n m : Nat) :
    compare (α := Nat) n m = compare (α := Int) (n : Int) (m : Int) := by
  have h1 : compare (α := Nat) n m = compareOfLessAndEq n m := rfl
  have h2 : compare (α := Int) (n : Int) (m : Int) = compareOfLessAndEq (n : Int) (m : Int) := rfl
  rw [h1, h2, compareOfLessAndEq, compareOfLessAndEq]
  by_cases hlt : n < m
  · rw [if_pos hlt, if_pos (by exact_mod_cast hlt)]
  · rw [if_neg hlt, if_neg (by omega : ¬((n : Int) < (m : Int)))]
    by_cases heq : n = m
    · rw [if_pos heq, if_pos (by exact_mod_cast heq)]
    · rw [if_neg heq, if_neg (by omega : ¬((n : Int) = (m : Int)))]

theorem compareBoolInt (x y : Bool) :
    compare x y = compare (α := Int) (if x then 1 else 0) (if y then 1 else 0) := by
  cases x <;> cases y <;> rfl

theorem zigzag_term_cmp_eq (a b : MTT) :
    automata.multi_tape_product_trie.zigzag_term_cmp a b
      = Result.ok (compare (termKey a) (termKey b)) := by
  rw [automata.multi_tape_product_trie.zigzag_term_cmp.eq_def]
  simp only [core.num.I64.unsigned_abs, Aeneas.Std.bind_ok]
  rw [pairU64Bool_cmp_eq]
  simp only [Aeneas.Std.bind_ok]
  rw [thenWith_eq (F := automata.multi_tape_product_trie.zigzag_term_cmp.closure)
    (f := (a, b)) _ _ _ (by
    have h1 : (automata.multi_tape_product_trie.zigzag_term_cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) ()
        = automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b := rfl
    rw [h1, mttCmp_eq])]
  congr 1
  unfold termKey
  rw [List.compare_cons_cons, List.compare_cons_cons, List.compare_cons_cons,
    List.compare_cons_cons, List.compare_cons_cons]
  simp only [List.compare_nil_nil, Ordering.then_eq]
  rw [compareNatInt, compareBoolInt, compareNatInt, compareNatInt]
  rw [ofNatCore_val_int, ofNatCore_val_int]
  rw [Ordering.then_assoc]
  rfl

/-! ### The order on the key is a total preorder -/

theorem KeyLe_refl (k : List Int) : KeyLe k k := List.le_refl k

theorem KeyLe_trans {a b c : List Int} : KeyLe a b → KeyLe b c → KeyLe a c :=
  List.le_trans

theorem KeyLe_total (a b : List Int) : KeyLe a b ∨ KeyLe b a := List.le_total a b

/-! ### `≠ gt` of `zigzag_term_cmp`, and its restriction to equal positions -/

abbrev ZigLe (a b : MTT) : Prop :=
  ∃ o, automata.multi_tape_product_trie.zigzag_term_cmp a b = Result.ok o ∧
    o ≠ Ordering.gt

theorem zigzagLe_iff (a b : MTT) : ZigLe a b ↔ KeyLe (termKey a) (termKey b) := by
  constructor
  · rintro ⟨o, ho, hne⟩
    rw [zigzag_term_cmp_eq] at ho
    simp only [Result.ok.injEq] at ho
    subst ho
    exact (compareLe_iff _ _).mp (by simpa using hne)
  · intro h
    exact ⟨_, zigzag_term_cmp_eq a b, (compareLe_iff _ _).mpr h⟩

theorem ZigLe_trans {a b c : MTT} (h1 : ZigLe a b) (h2 : ZigLe b c) : ZigLe a c :=
  (zigzagLe_iff a c).mpr (KeyLe_trans ((zigzagLe_iff a b).mp h1) ((zigzagLe_iff b c).mp h2))

theorem ZigLe_total (a b : MTT) : ZigLe a b ∨ ZigLe b a := by
  rcases KeyLe_total (termKey a) (termKey b) with h | h
  · exact Or.inl ((zigzagLe_iff a b).mpr h)
  · exact Or.inr ((zigzagLe_iff b a).mpr h)

theorem nat_compare_self (n : Nat) : compare n n = Ordering.eq := by
  have h : compare n n = compareOfLessAndEq n n := rfl
  rw [h, compareOfLessAndEq]
  by_cases h1 : n < n
  · omega
  · rw [if_neg h1, if_pos rfl]

theorem bool_compare_self (b : Bool) : compare b b = Ordering.eq := by
  cases b <;> rfl

theorem pair_self_U64Bool (i : Std.U64) (f : Bool) :
    Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 Bool.Insts.CoreCmpOrd (i, f) (i, f)
      = Result.ok Ordering.eq := by
  rw [pairU64Bool_cmp_eq, nat_compare_self, bool_compare_self]
  rfl

/-- **At equal positions the zigzag comparator is the plain term comparator.** -/
theorem zigzagCmp_of_pos_eq (a b : MTT) (h : a.position = b.position) :
    automata.multi_tape_product_trie.zigzag_term_cmp a b
      = automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b := by
  rw [automata.multi_tape_product_trie.zigzag_term_cmp.eq_def]
  simp only [core.num.I64.unsigned_abs, Aeneas.Std.bind_ok]
  rw [h, pair_self_U64Bool]
  simp only [Aeneas.Std.bind_ok, core.cmp.Ordering.then_with]
  rfl

/-- A `zigzag`-sorted pair at one position is `≤` in the plain order of `new`'s assert. -/
theorem leRel_of_zigzagLe_pos_eq {a b : MTT} (h : ZigLe a b) (hp : a.position = b.position) :
    LeRel a b := by
  obtain ⟨o, ho, hne⟩ := h
  rw [zigzagCmp_of_pos_eq a b hp] at ho
  exact ⟨o, ho, hne⟩


/-! ### The modelled insertion sort returns a sorted list -/

theorem insertSorted_mem {T F : Type _} (inst : core.ops.function.FnMut F (T × T) Ordering)
    (f : F) (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (x : T) :
    ∀ (l l' : List T), core.slice.Slice.insertSorted inst f x l = Result.ok l' →
      ∀ z, z ∈ l' → z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil =>
    intro l' h z hz
    simp only [core.slice.Slice.insertSorted, Result.ok.injEq] at h
    subst h
    simp only [List.mem_singleton] at hz
    exact Or.inl hz
  | cons y ys ih =>
    intro l' h z hz
    obtain ⟨r, hr⟩ := hcm f x y
    obtain ⟨o, c⟩ := r
    rw [core.slice.Slice.insertSorted, hr, Aeneas.Std.bind_ok] at h
    dsimp only at h
    cases o with
    | lt =>
      rw [if_neg (by decide : ¬(Ordering.lt = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem y hz)
    | eq =>
      rw [if_neg (by decide : ¬(Ordering.eq = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem y hz)
    | gt =>
      rw [if_pos rfl] at h
      obtain ⟨ys', hys'⟩ := TrieExternalsSpecs.insertSorted_total inst hcm f x ys
      rw [hys', Aeneas.Std.bind_ok] at h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih ys' hys' z hz with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

theorem insertSorted_pairwise {T F : Type _} (inst : core.ops.function.FnMut F (T × T) Ordering)
    (f : F) (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (R : T → T → Prop)
    (hRtot : ∀ a b, R a b ∨ R b a)
    (hRtrans : ∀ a b c, R a b → R b c → R a c)
    (hcmp : ∀ (a b : T) (o : Ordering) (c : F),
      inst.call_mut f (a, b) = Result.ok (o, c) → (o ≠ Ordering.gt ↔ R a b))
    (x : T) :
    ∀ (l l' : List T), core.slice.Slice.insertSorted inst f x l = Result.ok l' →
      List.Pairwise R l → List.Pairwise R l' := by
  intro l
  induction l with
  | nil =>
    intro l' h _
    simp only [core.slice.Slice.insertSorted, Result.ok.injEq] at h
    subst h
    exact List.Pairwise.cons (fun z hz => by simp at hz) List.Pairwise.nil
  | cons y ys ih =>
    intro l' h hp
    obtain ⟨hyR, hpys⟩ := List.pairwise_cons.mp hp
    obtain ⟨r, hr⟩ := hcm f x y
    obtain ⟨o, c⟩ := r
    have hxy : (o ≠ Ordering.gt ↔ R x y) := hcmp x y o c hr
    rw [core.slice.Slice.insertSorted, hr, Aeneas.Std.bind_ok] at h
    dsimp only at h
    cases o with
    | lt =>
      rw [if_neg (by decide : ¬(Ordering.lt = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy.mp (by decide)
      · exact hRtrans x y z (hxy.mp (by decide)) (hyR z hz)
    | eq =>
      rw [if_neg (by decide : ¬(Ordering.eq = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy.mp (by decide)
      · exact hRtrans x y z (hxy.mp (by decide)) (hyR z hz)
    | gt =>
      rw [if_pos rfl] at h
      have hyx : R y x := (hRtot x y).resolve_left (fun h' => hxy.mpr h' rfl)
      obtain ⟨ys', hys'⟩ := TrieExternalsSpecs.insertSorted_total inst hcm f x ys
      rw [hys', Aeneas.Std.bind_ok] at h
      simp only [Result.ok.injEq] at h
      subst h
      refine List.pairwise_cons.mpr ⟨?_, ih ys' hys' hpys⟩
      intro z hz
      rcases insertSorted_mem inst f hcm x ys ys' hys' z hz with rfl | hz
      · exact hyx
      · exact hyR z hz

theorem sortByList_pairwise {T F : Type _} (inst : core.ops.function.FnMut F (T × T) Ordering)
    (f : F) (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (R : T → T → Prop)
    (hRtot : ∀ a b, R a b ∨ R b a)
    (hRtrans : ∀ a b c, R a b → R b c → R a c)
    (hcmp : ∀ (a b : T) (o : Ordering) (c : F),
      inst.call_mut f (a, b) = Result.ok (o, c) → (o ≠ Ordering.gt ↔ R a b)) :
    ∀ (l l' : List T), core.slice.Slice.sortByList inst f l = Result.ok l' →
      List.Pairwise R l' := by
  intro l
  induction l with
  | nil =>
    intro l' h
    simp only [core.slice.Slice.sortByList, Result.ok.injEq] at h
    subst h
    exact List.Pairwise.nil
  | cons x xs ih =>
    intro l' h
    obtain ⟨ys, hys⟩ := TrieExternalsSpecs.sortByList_total inst hcm f xs
    rw [core.slice.Slice.sortByList, hys, Aeneas.Std.bind_ok] at h
    exact insertSorted_pairwise inst f hcm R hRtot hRtrans hcmp x ys l' h (ih ys hys)

/-! ### The concrete comparator of `build_term_path` -/

noncomputable abbrev BTPInst :
    core.ops.function.FnMut
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1
      (MTT × MTT) Ordering :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering

noncomputable abbrev BTPCall :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1.Insts.CoreOpsFunctionFnMutPairShared0MultiTapeTermShared1MultiTapeTermOrdering.call_mut

theorem btpCmp_total (c : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1)
    (x y : MTT) : ∃ r, BTPCall c (x, y) = Result.ok r := by
  obtain ⟨o, ho⟩ := TrieExternalsSpecs.zigzag_term_cmp_total x y
  refine ⟨(o, c), ?_⟩
  show (do let o' ← automata.multi_tape_product_trie.zigzag_term_cmp x y; Result.ok (o', c)) = Result.ok (o, c)
  rw [ho, Aeneas.Std.bind_ok]

theorem btpCmp_le (c c' : automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure_1)
    (a b : MTT) (o : Ordering) (h : BTPCall c (a, b) = Result.ok (o, c')) :
    (o ≠ Ordering.gt ↔ ZigLe a b) := by
  have h' : (do let o' ← automata.multi_tape_product_trie.zigzag_term_cmp a b; Result.ok (o', c)) = Result.ok (o, c') := h
  obtain ⟨o₁, ho₁⟩ := TrieExternalsSpecs.zigzag_term_cmp_total a b
  rw [ho₁, Aeneas.Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at h'
  obtain ⟨h1, -⟩ := h'
  rw [h1] at ho₁
  refine ⟨fun hne => ⟨o, ho₁, hne⟩, ?_⟩
  rintro ⟨o₀, ho₀, hne⟩
  rw [ho₁] at ho₀
  simp only [Result.ok.injEq] at ho₀
  rw [ho₀]
  exact hne

theorem sortByList_zigzagSorted (l l' : List MTT) :
    core.slice.Slice.sortByList BTPInst () l = Result.ok l' → List.Pairwise ZigLe l' :=
  sortByList_pairwise BTPInst () btpCmp_total ZigLe ZigLe_total
    (fun _ _ _ h1 h2 => ZigLe_trans h1 h2)
    (fun a b o c h => btpCmp_le c c a b o h) l l'

theorem sort_by_zigzagSorted (s sl : Slice MTT) :
    alloc.slice.Slice.sort_by BTPInst s () = Result.ok sl → List.Pairwise ZigLe sl.val := by
  intro h
  obtain ⟨l, hl⟩ := TrieExternalsSpecs.sortByList_total BTPInst btpCmp_total () s.val
  have hlen := TrieExternalsSpecs.sortByList_length BTPInst btpCmp_total () s.val l hl
  have hbound : l.length ≤ Std.Usize.max := by
    have hp := Slice.property s
    omega
  simp only [alloc.slice.Slice.sort_by, hl, Aeneas.Std.bind_ok] at h
  rw [dif_pos hbound] at h
  simp only [Result.ok.injEq] at h
  subst h
  have := sortByList_zigzagSorted s.val l hl
  simpa [Slice.from_val] using this

/-! ### `build_term_path` returns a `zigzag`-sorted vector -/

theorem build_term_path_sorted (terms : Slice MTT) :
    ∃ v : alloc.vec.Vec MTT,
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path terms
        = Result.ok v ∧ v.val.length ≤ terms.val.length ∧ List.Pairwise ZigLe v.val := by
  obtain ⟨s, hs, -, hle⟩ := TrieExternalsSpecs.fromIterAux_map_spec
    (S := std.hash.random.RandomState)
    (he := automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpEq)
    (hpe := fun a b => AutomataBuilder.ProductWritesSpecs.mtt_eq_total a b)
    (fnInst :=
      automata.multi_tape_product_trie.MultiTapeProductTrie.build_term_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeTermMultiTapeTerm)
    (φ := fun x => x) (f := ()) (fun x => buildTermPathClosure_call_mut () x)
    terms.val (⟨terms, 0⟩ : core.slice.iter.Iter MTT)
    (by simp [remaining]) { elems := ([] : List MTT) }
  have hle' : s.elems.length ≤ terms.val.length := by simpa using hle
  have hbound : s.elems.length ≤ Std.Usize.max := by
    have := terms.property
    omega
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
    (inst := BTPInst)
    (fun c x y => buildTermPathComparator_total c (x, y))
    (alloc.vec.Vec.from s.elems hbound).slice ()
  have hval : ((alloc.vec.Vec.from s.elems hbound).slice).val.length = s.elems.length := by
    simp [alloc.vec.Vec.from]
  have hsort : List.Pairwise ZigLe sl.val := sort_by_zigzagSorted _ sl hsl
  refine ⟨{ slice := sl }, ?_, ?_, ?_⟩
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
          BTPInst
          ((alloc.vec.Vec.from s.elems hbound).slice) ())
        (fun s1 => Result.ok ((fun s' : Slice MTT => ({ slice := s' } : alloc.vec.Vec MTT)) s1))
      = Result.ok ({ slice := sl } : alloc.vec.Vec MTT)
    rw [hsl]
    simp [Aeneas.Std.bind_ok]
  · have h1 : ({ slice := sl } : alloc.vec.Vec MTT).val.length = sl.val.length := rfl
    rw [h1, hlen, hval]
    exact hle'
  · exact hsort


/-- **A `zigzag`-sorted run of equal positions is `≤`-sorted in the order `new` asserts.** -/
theorem sortedByLe_of_pairwise_zigLe :
    ∀ (l : List MTT) (c : Std.I64), List.Pairwise ZigLe l →
      (∀ t ∈ l, t.position = c) → SortedByLe l := by
  intro l
  induction l with
  | nil => intro c _ _; exact List.Pairwise.nil
  | cons a t ih =>
    intro c hs hpos
    obtain ⟨hall, hst⟩ := List.pairwise_cons.mp hs
    have ha : a.position = c := hpos a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x.position = c := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    refine List.pairwise_cons.mpr ⟨?_, ih c hst ht⟩
    intro b hb
    exact leRel_of_zigzagLe_pos_eq (hall b hb) (by rw [ha, ht b hb])

theorem pairwise_zigLe_of_append_left {l1 l2 : List MTT}
    (h : List.Pairwise ZigLe (l1 ++ l2)) : List.Pairwise ZigLe l1 :=
  (List.pairwise_append.mp h).1

theorem pairwise_zigLe_of_append_right {l1 l2 : List MTT}
    (h : List.Pairwise ZigLe (l1 ++ l2)) : List.Pairwise ZigLe l2 :=
  (List.pairwise_append.mp h).2.1

theorem pairwise_zigLe_of_append_assoc {l1 l2 l3 : List MTT}
    (h : List.Pairwise ZigLe ((l1 ++ l2) ++ l3)) : List.Pairwise ZigLe (l1 ++ (l2 ++ l3)) := by
  rwa [← List.append_assoc]


/-! ## §6 The grouping scan (`create_group_path_loop`, `create_group_path`)

Strong induction on `iter.val.length` with the invariants

* `h1 : ogs.val.length + (if gts.val = [] then 0 else 1) + iter.val.length ≤ Usize.max`
  — the `offset_groups` push room, including one for the group still open (`gts`);
* `h2 : gts.val.length + iter.val.length ≤ Usize.max` — the `grouped_terms` push room;
* `h3 : List.Pairwise ZigLe (gts.val ++ iter.val)` — the open group plus the rest is
  `zigzag`-sorted (this is what makes `new`'s first assert true, see §5b: the group is the
  prefix of a `zigzag`-sorted list, and at one position `ZigLe` is `LeRel`);
* `h4 : ∀ t ∈ gts.val, t.position = prev` — the second assert.

The four one-step unfoldings (`loop_nil`, `loop_gts_nil`, `loop_flush`, `loop_noflush`) hide the
`do`/`match` plumbing; the induction itself only assembles them.  Note the traps recorded in the
session-45 handover: the goal of the loop step still contains `let (o, iter1) := …` (a
`Prod.rec` that `dsimp`/`rw` will not enter), so the branch lemmas first `show` the reduced
form; and an `if b = true` whose `b` has been rewritten needs the *whole-`ite`* equation
(`if_pos h`/`ite_eq_right`) because the `Decidable` instance no longer reduces.
-/

theorem loop_nil (iter : IntoIter) (ogs : alloc.vec.Vec OGT) (gts : alloc.vec.Vec MTT)
    (prev : Std.I64) (hiter : iter.val = []) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop iter ogs gts prev
      = Result.ok (ogs, gts, prev) := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop.eq_1,
    GetStatesForTapeSpecs.vecIter_next_nil iter hiter]
  simp only [Aeneas.Std.bind_ok]
  rfl

theorem loop_gts_nil (iter : IntoIter) (term : MTT) (rest : List MTT) (iter1 : IntoIter)
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter
      = Result.ok (some term, iter1))
    (ogs : alloc.vec.Vec OGT) (gts : alloc.vec.Vec MTT) (prev : Std.I64)
    (hempty : gts.val = [])
    (gts1 : alloc.vec.Vec MTT) (hpush : alloc.vec.Vec.push gts term = Result.ok gts1) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop iter ogs gts prev
      = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          iter1 ogs gts1 term.position := by
  have hb : gts.val.isEmpty = true := by rw [hempty]; rfl
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop.eq_1, hnext]
  simp only [Aeneas.Std.bind_ok, vecIsEmpty_eq]
  show Aeneas.Std.bind
      (if (((gts.val).isEmpty) = true) then Result.ok (ogs, gts, iter1, term)
       else Aeneas.Std.bind
         (if ((term.position != prev) = true) then
            Aeneas.Std.bind (core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts)
              (fun p1 => Aeneas.Std.bind
                (automata.multi_tape_product_trie.OffsetGroupedTerms.new p1.1 prev)
                (fun ogt' => Aeneas.Std.bind (alloc.vec.Vec.push ogs ogt')
                  (fun ogs2 => Result.ok (ogs2, p1.2))))
          else Result.ok (ogs, gts))
         (fun p1 => Result.ok (p1.1, p1.2, iter1, term)))
      (fun p => Aeneas.Std.bind (alloc.vec.Vec.push p.2.1 p.2.2.2)
        (fun gts2 => automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          p.2.2.1 p.1 gts2 p.2.2.2.position))
    = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
        iter1 ogs gts1 term.position
  rw [if_pos hb]
  simp only [Aeneas.Std.bind_ok, hpush]

theorem loop_flush (iter : IntoIter) (term : MTT) (iter1 : IntoIter)
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter
      = Result.ok (some term, iter1))
    (ogs : alloc.vec.Vec OGT) (gts : alloc.vec.Vec MTT) (prev : Std.I64)
    (hne : gts.val ≠ [])
    (hpos : (term.position != prev) = true)
    (gts0 : alloc.vec.Vec MTT)
    (htake : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts
      = Result.ok (gts, gts0))
    (ogt : OGT)
    (hnew : automata.multi_tape_product_trie.OffsetGroupedTerms.new gts prev = Result.ok ogt)
    (ogs1 : alloc.vec.Vec OGT) (hpush : alloc.vec.Vec.push ogs ogt = Result.ok ogs1)
    (gts1 : alloc.vec.Vec MTT) (hpush2 : alloc.vec.Vec.push gts0 term = Result.ok gts1) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop iter ogs gts prev
      = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          iter1 ogs1 gts1 term.position := by
  have hb : gts.val.isEmpty = false := by
    cases hg : gts.val with
    | nil => exact absurd hg hne
    | cons a t => rfl
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop.eq_1, hnext]
  simp only [Aeneas.Std.bind_ok, vecIsEmpty_eq]
  show Aeneas.Std.bind
      (if (((gts.val).isEmpty) = true) then Result.ok (ogs, gts, iter1, term)
       else Aeneas.Std.bind
         (if ((term.position != prev) = true) then
            Aeneas.Std.bind (core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts)
              (fun p1 => Aeneas.Std.bind
                (automata.multi_tape_product_trie.OffsetGroupedTerms.new p1.1 prev)
                (fun ogt' => Aeneas.Std.bind (alloc.vec.Vec.push ogs ogt')
                  (fun ogs2 => Result.ok (ogs2, p1.2))))
          else Result.ok (ogs, gts))
         (fun p1 => Result.ok (p1.1, p1.2, iter1, term)))
      (fun p => Aeneas.Std.bind (alloc.vec.Vec.push p.2.1 p.2.2.2)
        (fun gts2 => automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          p.2.2.1 p.1 gts2 p.2.2.2.position))
    = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
        iter1 ogs1 gts1 term.position
  rw [if_neg (by rw [hb]; decide : ¬ (((gts.val).isEmpty) = true)), if_pos hpos]
  simp only [Aeneas.Std.bind_ok, htake, hnew, hpush, hpush2]

theorem loop_noflush (iter : IntoIter) (term : MTT) (iter1 : IntoIter)
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter
      = Result.ok (some term, iter1))
    (ogs : alloc.vec.Vec OGT) (gts : alloc.vec.Vec MTT) (prev : Std.I64)
    (hne : gts.val ≠ [])
    (hpos : (term.position != prev) = false)
    (gts1 : alloc.vec.Vec MTT) (hpush : alloc.vec.Vec.push gts term = Result.ok gts1) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop iter ogs gts prev
      = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          iter1 ogs gts1 term.position := by
  have hb : gts.val.isEmpty = false := by
    cases hg : gts.val with
    | nil => exact absurd hg hne
    | cons a t => rfl
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop.eq_1, hnext]
  simp only [Aeneas.Std.bind_ok, vecIsEmpty_eq]
  show Aeneas.Std.bind
      (if (((gts.val).isEmpty) = true) then Result.ok (ogs, gts, iter1, term)
       else Aeneas.Std.bind
         (if ((term.position != prev) = true) then
            Aeneas.Std.bind (core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts)
              (fun p1 => Aeneas.Std.bind
                (automata.multi_tape_product_trie.OffsetGroupedTerms.new p1.1 prev)
                (fun ogt' => Aeneas.Std.bind (alloc.vec.Vec.push ogs ogt')
                  (fun ogs2 => Result.ok (ogs2, p1.2))))
          else Result.ok (ogs, gts))
         (fun p1 => Result.ok (p1.1, p1.2, iter1, term)))
      (fun p => Aeneas.Std.bind (alloc.vec.Vec.push p.2.1 p.2.2.2)
        (fun gts2 => automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
          p.2.2.1 p.1 gts2 p.2.2.2.position))
    = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
        iter1 ogs gts1 term.position
  rw [if_neg (by rw [hb]; decide : ¬ (((gts.val).isEmpty) = true)),
    if_neg (by rw [hpos]; decide : ¬ ((term.position != prev) = true))]
  simp only [Aeneas.Std.bind_ok, hpush]

theorem i64_ne_false (a b : Std.I64) (h : (a != b) = false) : a = b := by
  by_contra hne
  have h1 : (a != b) = true := bne_iff_ne.mpr hne
  rw [h1] at h
  exact absurd h (by decide)

theorem vecNew_val (T : Type _) : (alloc.vec.Vec.new T).val = [] := by
  simp [alloc.vec.Vec.new]

theorem create_group_path_loop_total (n : Nat) :
    ∀ (iter : IntoIter) (ogs : alloc.vec.Vec OGT) (gts : alloc.vec.Vec MTT) (prev : Std.I64),
      iter.val.length = n →
      ogs.val.length + (if gts.val = [] then 0 else 1) + iter.val.length ≤ Std.Usize.max →
      gts.val.length + iter.val.length ≤ Std.Usize.max →
      List.Pairwise ZigLe (gts.val ++ iter.val) →
      (∀ t ∈ gts.val, t.position = prev) →
      ∃ (ogs' : alloc.vec.Vec OGT) (gts' : alloc.vec.Vec MTT) (prev' : Std.I64),
        automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path_loop
            iter ogs gts prev = Result.ok (ogs', gts', prev') ∧
        ogs'.val.length + (if gts'.val = [] then 0 else 1) ≤ Std.Usize.max ∧
        List.Pairwise ZigLe gts'.val ∧
        (∀ t ∈ gts'.val, t.position = prev') := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro iter ogs gts prev hlen h1 h2 h3 h4
    cases hiter : iter.val with
    | nil =>
      refine ⟨ogs, gts, prev, loop_nil iter ogs gts prev hiter, ?_, ?_, h4⟩
      · rwa [hiter] at h1   -- + 0
      · rw [hiter] at h3
        simpa using h3
    | cons term rest =>
      obtain ⟨iter1, hnext, hiter1⟩ :=
        GetStatesForTapeSpecs.vecIter_next_cons iter term rest hiter
      have hrest : rest.length < n := by rw [hiter] at hlen; simp at hlen; omega
      have htail : List.Pairwise ZigLe (term :: rest) := by
        have h := pairwise_zigLe_of_append_right h3
        rwa [hiter] at h
      have H2b : gts.val.length + (rest.length + 1) ≤ Std.Usize.max := by
        rw [hiter] at h2
        simpa using h2
      have hmax : (0 : Nat) < Std.Usize.max := by scalar_tac
      cases hg : gts.val with
      | nil =>
        have hroom : gts.val.length + 1 ≤ Std.Usize.max := by rw [hg]; simp; omega
        obtain ⟨gts1, hpush, hval1⟩ :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq gts term hroom
        have e1 : gts1.val = [term] := by rw [hval1, hg]; simp
        have h3' : List.Pairwise ZigLe (gts1.val ++ iter1.val) := by
          rw [e1, hiter1]; exact htail
        have h4' : ∀ t ∈ gts1.val, t.position = term.position := by
          rw [e1]; intro t ht; rw [List.mem_singleton.mp ht]
        obtain ⟨ogs', gts', prev', hres, HR1, HR2, HR3⟩ :=
          ih rest.length hrest iter1 ogs gts1 term.position
          (by rw [hiter1])
          (by
            rw [e1, if_neg (by simp : ¬ (([term] : List MTT) = [])), hiter1]
            have h1z : ogs.val.length + (rest.length + 1) ≤ Std.Usize.max := by
              rw [show (if gts.val = [] then 0 else 1) = 0 from by rw [hg]; simp,
                hiter] at h1
              simpa using h1
            omega)
          (by
            rw [e1, hiter1]
            simp
            rw [hg] at H2b
            simp at H2b
            omega)
          h3' h4'
        exact ⟨ogs', gts', prev', by
          rw [loop_gts_nil iter term rest iter1 hnext ogs gts prev hg gts1 hpush, hres],
          HR1, HR2, HR3⟩
      | cons g gs =>
        have hne : gts.val ≠ [] := by rw [hg]; simp
        have hlenne : (if gts.val = [] then 0 else 1) = 1 := by rw [hg]; simp
        have h1a : ogs.val.length + 1 + (rest.length + 1) ≤ Std.Usize.max := by
          rw [hlenne, hiter] at h1
          simpa using h1
        have H2 : 1 + (rest.length + 1) ≤ Std.Usize.max := by
          rw [hg] at H2b
          simp only [List.length_cons] at H2b
          omega
        cases hp : (term.position != prev) with
        | true =>
          have htake : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault MTT) gts
              = Result.ok (gts, alloc.vec.Vec.new MTT) :=
            TrieExternalsSpecs.memTake_ok _ gts _ rfl
          have hsorted : SortedByLe gts.val :=
            sortedByLe_of_pairwise_zigLe gts.val prev
              (pairwise_zigLe_of_append_left h3) h4
          obtain ⟨ogt, hnew⟩ :=
            OffsetGroupedTerms.new_total gts prev hsorted h4
          have hroom1 : ogs.val.length + 1 ≤ Std.Usize.max := by omega
          obtain ⟨ogs1, hpush, hval1⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq ogs ogt hroom1
          have hroom2 : (alloc.vec.Vec.new MTT).val.length + 1 ≤ Std.Usize.max := by
            rw [vecNew_val]; simp; omega
          obtain ⟨gts1, hpush2, hval2⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq (alloc.vec.Vec.new MTT) term
              hroom2
          have e1 : gts1.val = [term] := by rw [hval2, vecNew_val]; simp
          have hogs : ogs1.val.length = ogs.val.length + 1 := by rw [hval1]; simp
          have h3' : List.Pairwise ZigLe (gts1.val ++ iter1.val) := by
            rw [e1, hiter1]; exact htail
          have h4' : ∀ t ∈ gts1.val, t.position = term.position := by
            rw [e1]; intro t ht; rw [List.mem_singleton.mp ht]
          obtain ⟨ogs', gts', prev', hres, HR1, HR2, HR3⟩ :=
            ih rest.length hrest iter1 ogs1 gts1 term.position
            (by rw [hiter1])
            (by
              rw [e1, if_neg (by simp : ¬ (([term] : List MTT) = [])), hiter1, hogs]
              omega)
            (by
              rw [e1, hiter1]
              simp
              omega)
            h3' h4'
          exact ⟨ogs', gts', prev', by
            rw [loop_flush iter term iter1 hnext ogs gts prev hne hp
              (alloc.vec.Vec.new MTT) htake ogt hnew ogs1 hpush gts1 hpush2, hres],
            HR1, HR2, HR3⟩
        | false =>
          have hroom : gts.val.length + 1 ≤ Std.Usize.max := by omega
          obtain ⟨gts1, hpush, hval1⟩ :=
            AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq gts term hroom
          have hpreveq : term.position = prev := i64_ne_false _ _ hp
          have h3' : List.Pairwise ZigLe (gts1.val ++ iter1.val) := by
            rw [hval1, hiter1, List.append_assoc, List.singleton_append]
            rwa [hiter] at h3
          have h4' : ∀ t ∈ gts1.val, t.position = term.position := by
            rw [hval1]
            intro t ht
            rw [List.mem_append] at ht
            rcases ht with ht | ht
            · rw [h4 t ht, hpreveq]
            · rw [List.mem_singleton.mp ht]
          obtain ⟨ogs', gts', prev', hres, HR1, HR2, HR3⟩ :=
          ih rest.length hrest iter1 ogs gts1 term.position
            (by rw [hiter1])
            (by
              have e : (if gts1.val = [] then 0 else 1) = 1 := by rw [hval1]; simp
              rw [e, hiter1]
              omega)
            (by
              rw [hval1, hiter1]
              simp
              omega)
            h3' h4'
          exact ⟨ogs', gts', prev', by
            rw [loop_noflush iter term iter1 hnext ogs gts prev hne hp gts1 hpush, hres],
            HR1, HR2, HR3⟩

theorem create_group_path_total (terms : Slice MTT) :
    ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path terms
      = Result.ok r := by
  obtain ⟨v, hv, hlen, hs⟩ := build_term_path_sorted terms
  obtain ⟨ii, hii, hival⟩ : ∃ ii : IntoIter,
      alloc.vec.IntoIteratorVec.into_iter v = Result.ok ii ∧ ii.val = v.val :=
    ⟨⟨v.slice⟩, rfl, rfl⟩
  obtain ⟨ogs, gts, prev, hloop, HR1, HR2, HR3⟩ :=
    create_group_path_loop_total v.val.length ii
      (alloc.vec.Vec.new OGT) (alloc.vec.Vec.new MTT) 0#i64
      (by rw [hival])
      (by
        have hp := v.property
        rw [hival]
        simp only [vecNew_val, List.nil_append, ite_true, List.length_nil, Nat.zero_add]
        exact hp)
      (by
        have hp := v.property
        rw [hival]
        simp only [vecNew_val, List.length_nil, Nat.zero_add]
        exact hp)
      (by
        rw [hival]
        simp only [vecNew_val, List.nil_append]
        exact hs)
      (by
        simp only [vecNew_val]
        intro t ht
        simp at ht)
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path.eq_1, hv]
  simp only [Aeneas.Std.bind_ok]
  rw [hii]
  simp only [Aeneas.Std.bind_ok]
  rw [hloop]
  simp only [Aeneas.Std.bind_ok]
  change ∃ r, (do
      let b ← alloc.vec.Vec.is_empty alloc.alloc.Global gts
      if b = true then Result.ok ogs
      else do
        let ogt ← automata.multi_tape_product_trie.OffsetGroupedTerms.new gts prev
        alloc.vec.Vec.push ogs ogt) = Result.ok r
  cases hb : gts.val.isEmpty with
  | true =>
    refine ⟨ogs, ?_⟩
    rw [vecIsEmpty_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [if_pos hb]
  | false =>
    have hne : gts.val ≠ [] := by
      intro h; rw [h] at hb; simp at hb
    have hsorted : SortedByLe gts.val :=
      sortedByLe_of_pairwise_zigLe gts.val prev HR2 HR3
    obtain ⟨ogt, hnew⟩ :=
      OffsetGroupedTerms.new_total gts prev hsorted HR3
    have hroom : ogs.val.length + 1 ≤ Std.Usize.max := by
      have h1 := HR1
      rw [show (if gts.val = [] then 0 else 1) = 1 from by rw [if_neg hne]] at h1
      exact h1
    obtain ⟨ogs1, hpush, hval1⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq ogs ogt hroom
    refine ⟨ogs1, ?_⟩
    rw [vecIsEmpty_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [if_neg (by rw [hb]; decide : ¬ (gts.val.isEmpty = true))]
    simp only [Aeneas.Std.bind_ok, hnew, hpush]


/-! ## §7 The trie descent (`_insert_group_path`, `insert_product`)

`Option::eq` is *modelled* in `FunsExternal.lean` (session 46) as the structural comparison, so
`OffsetGroupedTerms`'s `PartialEq` — an `IndexMap` key here — is total (`ogtEq_total`); that is
what `IndexMap::entry` needs.  `entry` itself comes from the generic `entryOfGo_spec`
(`OverlapPropagateTotalSpecs`), `or_insert_with`/`Arc::new`/`Arc.make_mut` are already modelled
(`FunsExternal.lean`), and `_insert_group_path` is a strong induction on
`group_path.val.length` (`splitFirst_cons_val` gives the shorter path).

With this, `OverlapInsertTotalSpecs.InsertProductTotal` is **proved unconditionally**
(`insertProductTotal`).
-/

abbrev ArcTrie := alloc.sync.Arc Trie
abbrev NextGroups := indexmap.map.IndexMap OGT ArcTrie std.hash.random.RandomState

theorem optionEq_total {T : Type _} (inst : core.cmp.PartialEq T T)
    (h : ∀ a b, ∃ c, inst.eq a b = Result.ok c) :
    ∀ (a b : Option T), ∃ c,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b = Result.ok c := by
  intro a b
  cases a with
  | none => cases b with
    | none => exact ⟨true, rfl⟩
    | some y => exact ⟨false, rfl⟩
  | some x => cases b with
    | none => exact ⟨false, rfl⟩
    | some y => exact h x y

theorem vecMTTEq_total (a b : alloc.vec.Vec MTT) :
    ∃ r, alloc.vec.partial_eq.PartialEqVec.eq
      automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm a b
        = Result.ok r := by
  rw [show alloc.vec.partial_eq.PartialEqVec.eq
        automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm a b
      = (if a.length = b.length then
          List.allM (fun (p : MTT × MTT) =>
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq
              p.1 p.2)
            (List.zip a.val b.val)
        else Result.ok false) from rfl]
  by_cases hl : a.length = b.length
  · rw [if_pos hl]
    exact AutomataBuilder.ProductWritesSpecs.allM_total _
      (fun p => AutomataBuilder.ProductWritesSpecs.mtt_eq_total p.1 p.2)
      (List.zip a.val b.val)
  · rw [if_neg hl]
    exact ⟨false, rfl⟩

theorem ogtEq_total (a b : OGT) :
    ∃ r,
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpPartialEqOffsetGroupedTerms.eq
        a b = Result.ok r := by
  rw [show
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpPartialEqOffsetGroupedTerms.eq
          a b
      = (do
          let c ← alloc.vec.partial_eq.PartialEqVec.eq
            automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm
            a.terms b.terms
          if c then
            core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI64
              a.offset b.offset
          else Result.ok false) from rfl]
  obtain ⟨c, hc⟩ := vecMTTEq_total a.terms b.terms
  rw [hc, Aeneas.Std.bind_ok]
  cases c with
  | true =>
    simp only [if_pos (by simp : ((true : Bool) = true))]
    exact optionEq_total core.cmp.PartialEqI64 (fun x y => ⟨_, rfl⟩) a.offset b.offset
  | false =>
    simp only [if_neg (by simp : ¬ ((false : Bool) = true))]
    exact ⟨false, rfl⟩

theorem ogt_clone_id (t : OGT) :
    automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone t
      = Result.ok t := by
  obtain ⟨terms, offset⟩ := t
  simp only [automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone,
    AutomataBuilder.CloneSpecs.vec_clone_id
      automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone multiTapeTerm_clone_id,
    AutomataBuilder.CloneSpecs.option_clone_id core.clone.CloneI64
      AutomataBuilder.CloneSpecs.i64_clone_id,
    Aeneas.Std.bind_ok]

theorem mtp_clone_id (t : MTP) :
    automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone t = Result.ok t := by
  obtain ⟨terms, opt, ann⟩ := t
  simp only [automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone,
    AutomataBuilder.CloneSpecs.vec_clone_id
      automata.terms_multitape.MultiTapeTerm.Insts.CoreCloneClone multiTapeTerm_clone_id,
    alloc.string.String.Insts.CoreCloneClone.clone, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    BuiltinClone]

theorem insertGoMTP_total (he : core.cmp.Eq MTP)
    (hpe : ∀ (a b : MTP), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTP) :
    ∀ (l : List MTP), ∃ pr, indexmap.set.IndexSet._insertGo he t l = Result.ok pr := by
  intro l
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons t' rest ih =>
    obtain ⟨b, hb⟩ := hpe t t'
    cases b with
    | true =>
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok]
      exact ⟨_, rfl⟩
    | false =>
      obtain ⟨pr, hpr⟩ := ih
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, hpr]
      exact ⟨_, rfl⟩

theorem insertSetMTP_total (m : indexmap.set.IndexSet MTP std.hash.random.RandomState)
    (t : MTP) :
    ∃ r, indexmap.set.IndexSet.insert
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t = Result.ok r := by
  obtain ⟨pr, hpr⟩ := insertGoMTP_total
    automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (fun a b => AutomataBuilder.ProductWritesSpecs.mtp_eq_total a b) t m.elems
  refine ⟨(pr.1, { elems := pr.2 }), ?_⟩
  rw [show indexmap.set.IndexSet.insert
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m t
      = Aeneas.Std.bind (indexmap.set.IndexSet._insertGo
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq t m.elems)
        (fun pr => Result.ok (pr.1, { elems := pr.2 })) from rfl, hpr,
    Aeneas.Std.bind_ok]

theorem trieNew_total (offset : Option Std.I64) :
    ∃ t : Trie, automata.multi_tape_product_trie.MultiTapeProductTrie.new offset
      = Result.ok t := by
  refine ⟨⟨offset, ⟨[]⟩, ⟨[]⟩⟩, ?_⟩
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.new.eq_def]
  simp only [indexmap.set.IndexSetTRandomState.new, indexmap.map.IndexMapKVRandomState.new,
    Aeneas.Std.bind_ok]

theorem insClosure_total
    (c : automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure) :
    ∃ r,
      (automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie).call_once
        c () = Result.ok r := by
  obtain ⟨t, ht⟩ := trieNew_total c.offset
  refine ⟨⟨t⟩, ?_⟩
  rw [show (automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie).call_once
        c ()
      = (do
          let mtpt ← automata.multi_tape_product_trie.MultiTapeProductTrie.new c.offset
          alloc.sync.Arc.new mtpt) from rfl, ht, Aeneas.Std.bind_ok]
  rfl

theorem entry_total (m : NextGroups) (k : OGT) :
    ∃ (e : indexmap.map.core.entry.Entry OGT ArcTrie)
      (back : indexmap.map.core.entry.Entry OGT ArcTrie → NextGroups),
      indexmap.map.IndexMap.entry
        automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreHashHash
        automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k
      = Result.ok (e, back) := by
  obtain ⟨e, he⟩ : ∃ e, indexmap.map.IndexMap._entryOf
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq k m.entries
      = Result.ok e := by
    rcases AutomataBuilder.OverlapPropagateTotalSpecs.entryOfGo_spec
      automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq
      (fun a b => ogtEq_total a b) k m.entries 0 m.entries ⟨[], by simp⟩ with
      ⟨ve, h1, -⟩ | ⟨oe, h1, -⟩
    · exact ⟨_, by simpa [indexmap.map.IndexMap._entryOf] using h1⟩
    · exact ⟨_, by simpa [indexmap.map.IndexMap._entryOf] using h1⟩
  refine ⟨e, indexmap.map.IndexMap._entryBack, ?_⟩
  unfold indexmap.map.IndexMap.entry
  rw [he, Aeneas.Std.bind_ok]

theorem orInsertWith_total (e : indexmap.map.core.entry.Entry OGT ArcTrie)
    (cur : OGT) :
    ∃ r, indexmap.map.core.entry.Entry.or_insert_with
      automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie
      e cur = Result.ok r := by
  cases e with
  | Vacant ve =>
    obtain ⟨v, hv⟩ := insClosure_total cur
    refine ⟨(v, fun v' => indexmap.map.core.entry.Entry.Vacant
      (indexmap.map.core.entry.VacantEntry.mk ve.key (ve.entries ++ [(ve.key, v')]))), ?_⟩
    rw [show indexmap.map.core.entry.Entry.or_insert_with
        automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie
        (.Vacant ve) cur
      = Aeneas.Std.bind
          ((automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie).call_once
            cur ())
          (fun v => Result.ok (v, fun v' => indexmap.map.core.entry.Entry.Vacant
            (indexmap.map.core.entry.VacantEntry.mk ve.key
              (ve.entries ++ [(ve.key, v')])))) from rfl, hv, Aeneas.Std.bind_ok]
  | Occupied oe =>
    exact ⟨_, rfl⟩

theorem makeMut_total (a : ArcTrie) :
    ∃ r, alloc.sync.Arc.make_mut
      (core.clone.CloneToUninit.Blanket
        automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a = Result.ok r :=
  ⟨_, rfl⟩

theorem _insert_group_path_total (n : Nat) :
    ∀ (self : Trie) (group_path : Slice OGT) (product : MTP),
      group_path.val.length = n →
      ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path
        self group_path product = Result.ok r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro self group_path product hlen
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.eq_1]
    cases hgp : group_path.val with
    | nil =>
      rw [TrieExternalsSpecs.splitFirst_nil group_path hgp]
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨pr, hpr⟩ := insertSetMTP_total self.end_products product
      rw [hpr, Aeneas.Std.bind_ok]
      exact ⟨_, rfl⟩
    | cons head rest =>
      obtain ⟨ng, hngval, hsplit⟩ :=
        TrieExternalsSpecs.splitFirst_cons_val group_path head rest hgp
      rw [hsplit]
      simp only [Aeneas.Std.bind_ok]
      show ∃ r, (do
          let ogt ←
            automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone
              head
          let p ←
            indexmap.map.IndexMap.entry
              automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreHashHash
              automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq
              std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
              self.next_groups ogt
          let p_1 ←
            indexmap.map.core.entry.Entry.or_insert_with
              automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path.closure.Insts.CoreOpsFunctionFnOnceTupleArcMultiTapeProductTrie
              p.1 head
          let p_2 ←
            alloc.sync.Arc.make_mut
              (core.clone.CloneToUninit.Blanket
                automata.multi_tape_product_trie.MultiTapeProductTrie.Insts.CoreCloneClone)
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone p_1.1
          let mtpt1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie._insert_group_path
              p_2.1 ng product
          Result.ok (automata.multi_tape_product_trie.MultiTapeProductTrie.mk self.offset
            self.end_products (p.2 (p_1.2 (p_2.2 mtpt1))))) = Result.ok r
      rw [ogt_clone_id head, Aeneas.Std.bind_ok]
      obtain ⟨e, back, hentry⟩ := entry_total self.next_groups head
      rw [hentry, Aeneas.Std.bind_ok]
      obtain ⟨⟨oiw, oiwback⟩, hoiw⟩ := orInsertWith_total e head
      rw [hoiw, Aeneas.Std.bind_ok]
      obtain ⟨⟨mm, mmback⟩, hmm⟩ := makeMut_total oiw
      rw [hmm, Aeneas.Std.bind_ok]
      have hlt : ng.val.length < n := by
        rw [hngval]
        rw [hgp] at hlen
        simp at hlen
        omega
      obtain ⟨r, hr⟩ := ih ng.val.length hlt mm ng product rfl
      refine ⟨automata.multi_tape_product_trie.MultiTapeProductTrie.mk self.offset
        self.end_products (back (oiwback (mmback r))), ?_⟩
      rw [hr, Aeneas.Std.bind_ok]

theorem insert_product_total (self : Trie) (product : MTP) :
    ∃ r, automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product
      self product = Result.ok r := by
  obtain ⟨gp, hgp⟩ := create_group_path_total
    (alloc.vec.Vec.deref product._terms)
  obtain ⟨r, hr⟩ := _insert_group_path_total gp.val.length self
    (alloc.vec.Vec.deref gp) product (by simp [alloc.vec.Vec.deref])
  refine ⟨r, ?_⟩
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product.eq_1]
  simp only [Aeneas.Std.bind_ok]
  rw [show automata.multi_tape_product_trie.MultiTapeProductTrie.group_path_from_product
        product
      = automata.multi_tape_product_trie.MultiTapeProductTrie.create_group_path
          (alloc.vec.Vec.deref product._terms) from rfl, hgp, Aeneas.Std.bind_ok]
  rw [mtp_clone_id product, Aeneas.Std.bind_ok, hr]

/-- **`OverlapInsertTotalSpecs.InsertProductTotal`, unconditionally.** -/
theorem insertProductTotal : AutomataBuilder.OverlapInsertTotalSpecs.InsertProductTotal :=
  fun t p => insert_product_total t p

open AutomataBuilder.OverlapInsertTotalSpecs (PropagateTotal PropRoomAt RangeInv VecBound
  hins_of_rangeInv insert_rangeInv)

/-- **`propagate_to_prod_to_fsm_states` is total, unconditionally.**  This is
`OverlapPropagateTotalSpecs.propagate_total` with the trie insertion discharged by
`insertProductTotal`; the only hypotheses left are the two run-level bounds (the index is in
range, and `PropRoomAt`).  It is the unconditional instance of
`OverlapInsertTotalSpecs.PropagateTotal`, whose own statement no longer mentions
`InsertProductTotal`. -/
theorem propagateTotal : PropagateTotal :=
  AutomataBuilder.OverlapPropagateTotalSpecs.propagateTotal_of_insertProductTotal
    insertProductTotal

/-- **`hins` with `InsertProductTotal` discharged** — the hypothesis `hins` of
`OverlapInsertTotalSpecs.hins_of_rangeInv` / `fsm_insert_total` / `insert_rangeInv` is now a
theorem (`insertProductTotal`), so only the named run-level bounds remain. -/
theorem hins_of_rangeInv_unconditional
    (self : automata.tape_overlaps_fsm.TapeOverlapsFSM) (idx : Std.Usize)
    (val : automata.tape_overlaps_fsm.TapeOverlapsFSMState)
    (hrange : RangeInv self) (hlen : VecBound self) (hprop : PropagateTotal)
    (hroom : ∀ (fsm : automata.tape_overlaps_fsm.TapeOverlapsFSM) (i : Std.Usize),
      PropRoomAt fsm i) :
    ∃ (r : core.result.Result (Std.Usize × Bool)
        automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : automata.tape_overlaps_fsm.TapeOverlapsFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx val = Result.ok (r, fsm') ∧
        RangeInv fsm' :=
  insert_rangeInv self idx val hrange hlen hprop hroom

/-- **The `hins` shape of `OverlapKeptClosedSpecs.build_overlaps_fsm_loop_acc''`** (`insert` answers
`Ok` with either the `Ok`/`Err` value and the new FSM — never a panic), under the run-level bounds
only.  This is the form the fixpoint's loop consumes as its `hins` hypothesis. -/
theorem insert_no_panic
    (self : automata.tape_overlaps_fsm.TapeOverlapsFSM) (idx : Std.Usize)
    (val : automata.tape_overlaps_fsm.TapeOverlapsFSMState)
    (hrange : RangeInv self) (hlen : VecBound self) (hprop : PropagateTotal)
    (hroom : ∀ (fsm : automata.tape_overlaps_fsm.TapeOverlapsFSM) (i : Std.Usize),
      PropRoomAt fsm i) :
    (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : automata.tape_overlaps_fsm.TapeOverlapsFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx val
        = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
    (∃ (e : automata.tape_overlaps_fsm.TapeOverlapsFSMError)
      (fsm1 : automata.tape_overlaps_fsm.TapeOverlapsFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx val
        = Result.ok (core.result.Result.Err e, fsm1)) := by
  obtain ⟨r, fsm', h, -⟩ := hins_of_rangeInv_unconditional self idx val hrange hlen hprop hroom
  cases r with
  | Ok p => exact Or.inl ⟨p.1, p.2, fsm', h⟩
  | Err e => exact Or.inr ⟨e, fsm', h⟩

end AutomataBuilder.InsertProductTotalSpecs
