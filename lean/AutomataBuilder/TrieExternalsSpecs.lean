/-
Value and totality lemmas for the externals modelled on the trie-insertion path (session 43).

`InsertProductTotal` (`OverlapInsertTotalSpecs`) is "`MultiTapeProductTrie::insert_product` is
total", and after session 43 the whole path is *de-axiomatised*: `FunsExternal.lean` now models
`mem::take`, `Slice::split_first`, `Slice::windows` (+ the `Windows` iterator), `Slice::sort_by`,
`Arc::new`/`make_mut`, `IndexSet::{insert,from_iter,into_iter}`, the `IndexSet` iterator's
`collect`, the two container hashes, `I64::unsigned_abs` and the generic `Iterator::{all,any}`
trait defaults.  This module is the layer between that modelling and the loop proofs: the value
forms, the totality forms, and the structural fact the loops consume (an `IndexSet` collected from
a slice holds at most one element per input term).

| item | content |
|---|---|
| `memTake_ok` / `memTake_total` | `mem::take` |
| `splitFirst_nil` / `splitFirst_cons` / `splitFirst_total` | `Slice::split_first` |
| `arcNew_eq` / `arcNew_total` / `arcMakeMut_eq` / `arcMakeMut_total` | `Arc::new`, `Arc::make_mut` |
| `windows_eq` / `windowsNext_nil` / `windowsNext_cons` | `Slice::windows(2)` and its iterator |
| `insertSorted_length` / `sortByList_length` / `sort_by_total` | the modelled total sort |
| `indexSetInsert_eq` / `indexSetInsert_total` | `IndexSet::insert` |
| `fromIterAux_total` / `indexSetFromIter_total` / `fromIterAux_bound` / `indexSetFromIter_bound` | `IndexSet::from_iter`: totality and the length bound |
| `indexSetIntoIter_eq` | `IndexSet::into_iter` |
-/
import AutomataBuilder.OverlapPropagateTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.TrieExternalsSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev HSet := std.hash.random.RandomState
abbrev IndexSet := indexmap.set.IndexSet MTT HSet
abbrev SetIter := indexmap.set.iter.IntoIter MTT
abbrev EqInst := core.cmp.Eq MTT

/-! ## §1 `mem::take` -/

theorem memTake_eq {T : Type _} (d : core.default.Default T) (v : T) :
    core.mem.take d v = Aeneas.Std.bind d.default (fun dflt => Result.ok (v, dflt)) := rfl

theorem memTake_ok {T : Type _} (d : core.default.Default T) (v dflt : T)
    (hd : d.default = Result.ok dflt) :
    core.mem.take d v = Result.ok (v, dflt) := by
  rw [memTake_eq, hd, Aeneas.Std.bind_ok]

theorem memTake_total {T : Type _} (d : core.default.Default T) (v : T)
    (hd : ∃ dflt, d.default = Result.ok dflt) :
    ∃ r, core.mem.take d v = Result.ok r := by
  obtain ⟨dflt, hdflt⟩ := hd
  exact ⟨_, memTake_ok d v dflt hdflt⟩

/-! ## §2 `Slice::split_first` -/

theorem splitFirst_nil {T : Type _} (s : Slice T) (h : s.val = []) :
    core.slice.Slice.split_first s = Result.ok none := by
  unfold core.slice.Slice.split_first
  rw [h]

theorem splitFirst_cons {T : Type _} (s : Slice T) (x : T) (xs : List T)
    (h : s.val = x :: xs) :
    core.slice.Slice.split_first s = Result.ok (some (x, s.drop 1#usize)) := by
  unfold core.slice.Slice.split_first
  rw [h]

theorem splitFirst_cons_val {T : Type _} (s : Slice T) (x : T) (xs : List T)
    (h : s.val = x :: xs) :
    ∃ (sl : Slice T), sl.val = xs ∧
      core.slice.Slice.split_first s = Result.ok (some (x, sl)) := by
  refine ⟨s.drop 1#usize, ?_, splitFirst_cons s x xs h⟩
  simp [h]

theorem splitFirst_total {T : Type _} (s : Slice T) :
    ∃ r, core.slice.Slice.split_first s = Result.ok r := by
  cases hv : s.val with
  | nil => exact ⟨_, splitFirst_nil s hv⟩
  | cons x xs => exact ⟨_, splitFirst_cons s x xs hv⟩

/-! ## §3 `Arc::new` / `Arc::make_mut` -/

theorem arcNew_eq {T : Type _} (t : T) :
    alloc.sync.Arc.new t = Result.ok ({ val := t } : alloc.sync.Arc T) := rfl

theorem arcNew_total {T : Type _} (t : T) :
    ∃ a, alloc.sync.Arc.new t = Result.ok a := ⟨_, arcNew_eq t⟩

theorem arcMakeMut_eq {T : Type _} {A : Type _}
    (c1 : core.clone.CloneToUninit T) (c2 : core.alloc.AllocatorClone A)
    (a : alloc.sync.Arc T) :
    alloc.sync.Arc.make_mut c1 c2 a
      = Result.ok (a.val, fun t => ({ val := t } : alloc.sync.Arc T)) := rfl

theorem arcMakeMut_total {T : Type _} {A : Type _}
    (c1 : core.clone.CloneToUninit T) (c2 : core.alloc.AllocatorClone A)
    (a : alloc.sync.Arc T) :
    ∃ r, alloc.sync.Arc.make_mut c1 c2 a = Result.ok r :=
  ⟨_, arcMakeMut_eq c1 c2 a⟩

/-! ## §4 `Slice::windows(2)` and the `Windows` iterator -/

theorem windows_eq {T : Type _} (s : Slice T) (n : Std.Usize) (h : n.val = 2) :
    core.slice.Slice.windows s n
      = Result.ok { windows := core.slice.Slice.windowsAux n.val (by scalar_tac) s.val } := by
  unfold core.slice.Slice.windows
  rw [if_neg (by rw [h]; decide)]

theorem windowsNext_nil {T : Type _} (w : core.slice.iter.Windows T) (h : w.windows = []) :
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next w
      = Result.ok (none, { windows := [] }) := by
  unfold core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  rw [h]

theorem windowsNext_cons {T : Type _} (w : core.slice.iter.Windows T) (x : Slice T)
    (xs : List (Slice T)) (h : w.windows = x :: xs) :
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next w
      = Result.ok (some x, { windows := xs }) := by
  unfold core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  rw [h]

/-! ## §5 The modelled `sort_by` -/

/-- The insertion step is total when the comparator is. -/
theorem insertSorted_total {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r) :
    ∀ (f : F) (x : T) (l : List T),
      ∃ l', core.slice.Slice.insertSorted inst f x l = Result.ok l' := by
  intro f x l
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons y ys ih =>
    obtain ⟨r, hr⟩ := hcm f x y
    obtain ⟨o, c⟩ := r
    simp only [core.slice.Slice.insertSorted]
    rw [hr, Aeneas.Std.bind_ok]
    cases o with
    | lt => exact ⟨x :: y :: ys, by simp⟩
    | eq => exact ⟨x :: y :: ys, by simp⟩
    | gt => obtain ⟨l', hl'⟩ := ih; exact ⟨y :: l', by simp [hl']⟩

/-- The insertion step adds exactly one element. -/
theorem insertSorted_length {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (f : F) (x : T) :
    ∀ (l l' : List T), core.slice.Slice.insertSorted inst f x l = Result.ok l' →
      l'.length = l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro l' h
    simp only [core.slice.Slice.insertSorted, Result.ok.injEq] at h
    subst h; simp
  | cons y ys ih =>
    intro l' h
    obtain ⟨r, hr⟩ := hcm f x y
    obtain ⟨o, c⟩ := r
    rw [core.slice.Slice.insertSorted, hr, Aeneas.Std.bind_ok] at h
    cases o with
    | lt =>
      rw [if_neg (by decide : ¬(Ordering.lt = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h; simp
    | eq =>
      rw [if_neg (by decide : ¬(Ordering.eq = Ordering.gt))] at h
      simp only [Result.ok.injEq] at h
      subst h; simp
    | gt =>
      rw [if_pos rfl] at h
      obtain ⟨l'', hl''⟩ := insertSorted_total inst hcm f x ys
      rw [hl'', Aeneas.Std.bind_ok, Result.ok.injEq] at h
      subst h
      have := ih _ hl''
      simp only [List.length_cons]
      omega

/-- The whole modelled sort is total when the comparator is. -/
theorem sortByList_total {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r) :
    ∀ (f : F) (l : List T), ∃ l', core.slice.Slice.sortByList inst f l = Result.ok l' := by
  intro f l
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, hys⟩ := ih
    obtain ⟨zs, hzs⟩ := insertSorted_total inst hcm f x ys
    refine ⟨zs, ?_⟩
    simp only [core.slice.Slice.sortByList]
    rw [hys, Aeneas.Std.bind_ok, hzs]

/-- The modelled sort preserves the length. -/
theorem sortByList_length {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (f : F) :
    ∀ (l l' : List T), core.slice.Slice.sortByList inst f l = Result.ok l' →
      l'.length = l.length := by
  intro l
  induction l with
  | nil =>
    intro l' h
    simp only [core.slice.Slice.sortByList, Result.ok.injEq] at h
    subst h; simp
  | cons x xs ih =>
    intro l' h
    obtain ⟨ys, hys⟩ := sortByList_total inst hcm f xs
    rw [core.slice.Slice.sortByList, hys, Aeneas.Std.bind_ok] at h
    have hlen := ih ys hys
    have hins := insertSorted_length inst hcm f x ys l' h
    simp only [List.length_cons]
    omega

/-- **`sort_by` is total** and returns a slice of the same length as its input. -/
theorem sort_by_total {T F : Type _}
    (inst : core.ops.function.FnMut F (T × T) Ordering)
    (hcm : ∀ (f : F) (x y : T), ∃ r, inst.call_mut f (x, y) = Result.ok r)
    (s : Slice T) (f : F) :
    ∃ sl, alloc.slice.Slice.sort_by inst s f = Result.ok sl ∧ sl.val.length = s.val.length := by
  obtain ⟨l, hl⟩ := sortByList_total inst hcm f s.val
  have hlen := sortByList_length inst hcm f s.val l hl
  have hbound : l.length ≤ Std.Usize.max := by
    have hp := Slice.property s
    omega
  refine ⟨Slice.from l hbound, ?_, ?_⟩
  · simp only [alloc.slice.Slice.sort_by, hl, Aeneas.Std.bind_ok]
    rw [dif_pos hbound]
  · simp [Slice.from_val, hlen]

/-! ## §6 `IndexSet` -/

theorem indexSetInsert_eq {Hasher : Type _} (hh : core.hash.Hash MTT) (he : EqInst)
    (hb : core.hash.BuildHasher HSet Hasher) (m : IndexSet) (t : MTT) :
    indexmap.set.IndexSet.insert hh he hb m t
      = Aeneas.Std.bind (indexmap.set.IndexSet._insertGo he t m.elems)
          (fun pr => Result.ok (pr.1, { elems := pr.2 })) := rfl

theorem indexSetInsert_total {Hasher : Type _} (hh : core.hash.Hash MTT) (he : EqInst)
    (hb : core.hash.BuildHasher HSet Hasher) (m : IndexSet) (t : MTT)
    (hgo : ∃ pr, indexmap.set.IndexSet._insertGo he t m.elems = Result.ok pr) :
    ∃ r, indexmap.set.IndexSet.insert hh he hb m t = Result.ok r := by
  obtain ⟨pr, hpr⟩ := hgo
  refine ⟨(pr.1, { elems := pr.2 }), ?_⟩
  rw [indexSetInsert_eq, hpr, Aeneas.Std.bind_ok]

theorem indexSetIntoIter_eq (m : IndexSet) :
    indexmap.set.IndexSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter m
      = Result.ok { elems := m.elems } := rfl

/-- `from_iter` is `into_iter` followed by the insert loop. -/
theorem indexSetFromIter_eq {T : Type _} {S : Type _} {I : Type _} {H : Type _}
    {IntoIter : Type _} (hh : core.hash.Hash T) (he : core.cmp.Eq T)
    (hb : core.hash.BuildHasher S H) (hd : core.default.Default S)
    (ii : core.iter.traits.collect.IntoIterator I T IntoIter) (it : I) :
    indexmap.set.IndexSet.Insts.CoreIterTraitsCollectFromIterator.from_iter hh he hb hd ii it
      = Aeneas.Std.bind (ii.into_iter it) (fun iter =>
          indexmap.set.IndexSet.from_iter_aux he ii.iteratorInst iter { elems := [] }) := rfl

/-! ## §7 The `IndexSet` insert loop -/

theorem insertGo_total (he : EqInst)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTT) :
    ∀ (l : List MTT), ∃ pr, indexmap.set.IndexSet._insertGo he t l = Result.ok pr := by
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

theorem insertGo_length (he : EqInst)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTT) :
    ∀ (l : List MTT) (pr : Bool × List MTT),
      indexmap.set.IndexSet._insertGo he t l = Result.ok pr → pr.2.length ≤ l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro pr h
    simp only [indexmap.set.IndexSet._insertGo, Result.ok.injEq] at h
    subst h; simp
  | cons t' rest ih =>
    intro pr h
    obtain ⟨b, hb⟩ := hpe t t'
    cases b with
    | true =>
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, ite_true, Result.ok.injEq] at h
      subst h; simp
    | false =>
      obtain ⟨pr', hpr'⟩ := insertGo_total he hpe t rest
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, hpr',
        Bool.false_eq_true, ite_false, Result.ok.injEq] at h
      subst h
      have := ih _ hpr'
      simp only [List.length_cons]
      omega

/-- Insertion never shrinks the element list. -/
theorem insertGo_mono (he : EqInst)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r) (t : MTT) :
    ∀ (l : List MTT) (pr : Bool × List MTT),
      indexmap.set.IndexSet._insertGo he t l = Result.ok pr → l.length ≤ pr.2.length := by
  intro l
  induction l with
  | nil =>
    intro pr h
    simp only [indexmap.set.IndexSet._insertGo, Result.ok.injEq] at h
    subst h; simp
  | cons t' rest ih =>
    intro pr h
    obtain ⟨b, hb⟩ := hpe t t'
    cases b with
    | true =>
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, ite_true, Result.ok.injEq] at h
      subst h; simp
    | false =>
      obtain ⟨pr', hpr'⟩ := insertGo_total he hpe t rest
      simp only [indexmap.set.IndexSet._insertGo, hb, Aeneas.Std.bind_ok, hpr',
        Bool.false_eq_true, ite_false, Result.ok.injEq] at h
      subst h
      have := ih _ hpr'
      simp only [List.length_cons]
      omega

abbrev MapInst (B Item F : Type _) (fnInst : core.ops.function.FnMut F Item B) :
    core.iter.traits.iterator.Iterator
      (core.iter.adapters.map.Map (core.slice.iter.Iter Item) F) B :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Item) fnInst

/-- `Map`'s `next` over an exhausted slice iterator. -/
theorem mapNext_nil {B Item F : Type _}
    (fnInst : core.ops.function.FnMut F Item B) (it : core.slice.iter.Iter Item)
    (it' : core.slice.iter.Iter Item) (f : F)
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it')) :
    (MapInst B Item F fnInst).next { iter := it, f := f }
      = Result.ok (none, { iter := it', f := f }) := by
  simp only [MapInst,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    Aeneas.Std.bind_ok, h]
  show Result.ok (none, ({ iter := it', f := f } :
      core.iter.adapters.map.Map (core.slice.iter.Iter Item) F))
    = Result.ok (none, { iter := it', f := f })
  rfl

/-- `Map`'s `next` over a non-exhausted slice iterator, with a state-preserving closure. -/
theorem mapNext_cons {B Item F : Type _}
    (fnInst : core.ops.function.FnMut F Item B) (φ : Item → B) (f : F)
    (hf : ∀ (x : Item), fnInst.call_mut f x = Result.ok (φ x, f))
    (it : core.slice.iter.Iter Item) (it' : core.slice.iter.Iter Item) (x : Item)
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (some x, it')) :
    (MapInst B Item F fnInst).next { iter := it, f := f }
      = Result.ok (some (φ x), { iter := it', f := f }) := by
  simp only [MapInst,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    Aeneas.Std.bind_ok, h]
  show (match (some x : Option Item) with
        | none => Result.ok (none, ({ iter := it', f := f } :
            core.iter.adapters.map.Map (core.slice.iter.Iter Item) F))
        | some x => (do
            let (y, back) ← fnInst.call_mut f x
            Result.ok (some y, ({ iter := it', f := back } :
              core.iter.adapters.map.Map (core.slice.iter.Iter Item) F))))
      = Result.ok (some (φ x), ({ iter := it', f := f } :
          core.iter.adapters.map.Map (core.slice.iter.Iter Item) F))
  simp only [hf x, Aeneas.Std.bind_ok]
  rfl

/-- The `IndexSet`'s insert loop over the `Map` adapter: total, and the set grows by at most one
element per consumed item. -/
theorem fromIterAux_map_spec {Item F : Type _} {S : Type _}
    (he : EqInst)
    (hpe : ∀ (a b : MTT), ∃ r, he.partialEqInst.eq a b = Result.ok r)
    (fnInst : core.ops.function.FnMut F Item MTT) (φ : Item → MTT) (f : F)
    (hf : ∀ (x : Item), fnInst.call_mut f x = Result.ok (φ x, f)) :
    ∀ (l : List Item) (it : core.slice.iter.Iter Item),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (acc : indexmap.set.IndexSet MTT S), ∃ s,
        indexmap.set.IndexSet.from_iter_aux he
            (MapInst MTT Item F fnInst) { iter := it, f := f } acc
          = Result.ok s ∧
        acc.elems.length ≤ s.elems.length ∧ s.elems.length ≤ acc.elems.length + l.length := by
  intro l
  induction l with
  | nil =>
    intro it hrem acc
    have hge : ¬ it.i < it.slice.len := by
      intro hc
      have := AutomataBuilder.LoopSpecs.remaining_length_pos it hc
      rw [hrem] at this
      simp at this
    have hnext : core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt; exact absurd hlt hge
      · rfl
    refine ⟨acc, ?_, le_refl _, by simp⟩
    rw [indexmap.set.IndexSet.from_iter_aux.eq_1]
    rw [show (MapInst MTT Item F fnInst).next { iter := it, f := f }
        = Result.ok (none, { iter := it, f := f }) from mapNext_nil fnInst it it f hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x xs ih =>
    intro it hrem acc
    have hlt : it.i < it.slice.len := by
      by_contra hge
      rw [AutomataBuilder.LoopSpecs.remaining_eq_nil_of_ge (it := it) hge] at hrem
      simp at hrem
    have hcons := AutomataBuilder.LoopSpecs.remaining_cons it hlt
    have hsplit := hcons.symm.trans hrem
    obtain ⟨hx, hrest⟩ := List.cons.inj hsplit
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt'
        rw [hx]
      · rename_i hge
        exact absurd hlt hge
    obtain ⟨pr, hpr⟩ := insertGo_total he hpe (φ x) acc.elems
    obtain ⟨s, hs, hge', hle⟩ := ih { slice := it.slice, i := it.i + 1 } hrest { elems := pr.2 }
    have hlen := insertGo_length he hpe (φ x) acc.elems pr hpr
    have hmono := insertGo_mono he hpe (φ x) acc.elems pr hpr
    have h1 : ({ elems := pr.2 } : indexmap.set.IndexSet MTT S).elems = pr.2 := rfl
    rw [h1] at hge' hle
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [indexmap.set.IndexSet.from_iter_aux.eq_1]
      rw [show (MapInst MTT Item F fnInst).next { iter := it, f := f }
          = Result.ok (some (φ x), { iter := { slice := it.slice, i := it.i + 1 }, f := f })
          from mapNext_cons fnInst φ f hf it { slice := it.slice, i := it.i + 1 } x hnext]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      change Aeneas.Std.bind (indexmap.set.IndexSet._insertGo he (φ x) acc.elems)
          (fun pr' => indexmap.set.IndexSet.from_iter_aux he (MapInst MTT Item F fnInst)
            { iter := { slice := it.slice, i := it.i + 1 }, f := f } { elems := pr'.2 })
        = Result.ok s
      rw [hpr, Aeneas.Std.bind_ok]
      exact hs
    · omega
    · simp only [List.length_cons]
      omega

/-! ## §8 Totality of the comparison chain (`build_term_path` sorts with `zigzag_term_cmp`) -/

theorem ordU16_cmp (a b : Std.U16) :
    core.cmp.OrdU16.cmp a b = Result.ok (compare a.val b.val) := rfl

theorem ordU32_cmp (a b : Std.U32) :
    core.cmp.OrdU32.cmp a b = Result.ok (compare a.val b.val) := rfl

theorem ordU64_cmp (a b : Std.U64) :
    core.cmp.OrdU64.cmp a b = Result.ok (compare a.val b.val) := rfl

theorem bool_cmp (a b : Bool) :
    Bool.Insts.CoreCmpOrd.cmp a b = Result.ok (compare a b) := rfl

theorem pairCmp_total {U T : Type _} (i1 : core.cmp.Ord U) (i2 : core.cmp.Ord T)
    (h1 : ∀ (a b : U), ∃ o, i1.cmp a b = Result.ok o)
    (h2 : ∀ (a b : T), ∃ o, i2.cmp a b = Result.ok o) :
    ∀ (a b : U × T), ∃ o, Pair.Insts.CoreCmpOrd.cmp i1 i2 a b = Result.ok o := by
  intro a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨o, ho⟩ := h1 a1 b1
  simp only [Pair.Insts.CoreCmpOrd.cmp]
  rw [ho, Aeneas.Std.bind_ok]
  cases o with
  | lt => exact ⟨_, rfl⟩
  | gt => exact ⟨_, rfl⟩
  | eq => exact h2 a2 b2

theorem pairU16U32_cmp_total (a b : Std.U16 × Std.U32) :
    ∃ o, Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU16 core.cmp.OrdU32 a b = Result.ok o :=
  pairCmp_total _ _ (fun x y => ⟨_, ordU16_cmp x y⟩) (fun x y => ⟨_, ordU32_cmp x y⟩) a b

theorem pairU64Bool_cmp_total (a b : Std.U64 × Bool) :
    ∃ o, Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 Bool.Insts.CoreCmpOrd a b = Result.ok o :=
  pairCmp_total _ _ (fun x y => ⟨_, ordU64_cmp x y⟩) (fun x y => ⟨_, bool_cmp x y⟩) a b

/-- `then_with` is total when its closure is. -/
theorem thenWith_total {F : Type _} (inst : core.ops.function.FnOnce F Unit Ordering)
    (f : F) (h : ∃ o, inst.call_once f () = Result.ok o) :
    ∀ (o : Ordering), ∃ o', core.cmp.Ordering.then_with inst o f = Result.ok o' := by
  intro o
  cases o with
  | lt => exact ⟨_, rfl⟩
  | gt => exact ⟨_, rfl⟩
  | eq => exact h

/-- The closure of `MultiTapeTerm::cmp` (`Pair.cmp` on the cell state). -/
theorem ordMTT_closure_total (a b : MTT) :
    ∃ o, (automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) () = Result.ok o := by
  rw [show (automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) ()
      = Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU16 core.cmp.OrdU32 a.state b.state from rfl]
  exact pairU16U32_cmp_total a.state b.state

/-- **`MultiTapeTerm::cmp` is total.** -/
theorem mtTermCmp_total (a b : MTT) :
    ∃ o, automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b = Result.ok o := by
  rw [show automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b
      = Aeneas.Std.bind (Result.ok (compare a.position.val b.position.val))
          (fun o => core.cmp.Ordering.then_with
            (automata.terms_multitape.OrdMultiTapeTerm.cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering)
            o (a, b)) from rfl]
  rw [Aeneas.Std.bind_ok]
  exact thenWith_total _ (a, b) (ordMTT_closure_total a b) _

/-- The closure of `zigzag_term_cmp` (the term comparison itself). -/
theorem zigzag_closure_total (a b : MTT) :
    ∃ o, (automata.multi_tape_product_trie.zigzag_term_cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) () = Result.ok o := by
  rw [show (automata.multi_tape_product_trie.zigzag_term_cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering).call_once (a, b) ()
      = automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpOrd.cmp a b from rfl]
  exact mtTermCmp_total a b

/-- **`zigzag_term_cmp` is total** (the comparator `build_term_path` sorts with). -/
theorem zigzag_term_cmp_total (a b : MTT) :
    ∃ o, automata.multi_tape_product_trie.zigzag_term_cmp a b = Result.ok o := by
  obtain ⟨i, hi⟩ : ∃ i, core.num.I64.unsigned_abs a.position = Result.ok i := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i, core.num.I64.unsigned_abs b.position = Result.ok i := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := pairU64Bool_cmp_total (i, a.position < 0#i64) (i1, b.position < 0#i64)
  rw [automata.multi_tape_product_trie.zigzag_term_cmp.eq_def]
  rw [hi]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Aeneas.Std.pure_tc_eq]
  rw [hi1]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Aeneas.Std.pure_tc_eq]
  rw [ho]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, Aeneas.Std.pure_tc_eq]
  exact thenWith_total _ (a, b) (zigzag_closure_total a b) _

end AutomataBuilder.TrieExternalsSpecs
