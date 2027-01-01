/-
The Aeneas container layer: `Vec` first.

Every loop of `compile_tapes` is one of two shapes:

* a **push-loop**: `for x in xs { v.push (f x) }` - in the Aeneas output a `_loop`
  function that recurses on a `Slice`/`Vec` iterator state and calls `Vec.push`;
* an **insert-loop**: the same, inserting into a `BTreeMap`/`HashMap`/`IndexMap`.

The push shape is supported by the Aeneas Lean library: `alloc.vec.Vec` is a
structure wrapping a `Slice` (`val : List α`), `Vec.push` is a definition, and it
comes with the WP spec `Vec.push_spec`. The insert shape is *not* supported yet: in
`TypesExternal.lean` the map types are `axiom`s
(`axiom alloc.collections.btree.map.BTreeMap …`), so no law about
`insert`/`get`/`iter` can be proved. `findings/container_swap_plan.md` lists what
has to be modelled.

This module contains the parts of the push-loop invariant that are provable now:

* `pushAllList`/`pushAllList_eq` - the list-level invariant ("pushing the images
  appends them"), no assumptions;
* `pushAll`/`PushLoopSpec`/`pushAll_spec` - the same for the Aeneas `Vec`, with the
  one remaining obligation kept explicit: `Vec.push` succeeds and appends
  (`push_appends` below), which is the library's `Vec.push_spec` plus its `Usize`
  side condition.

Note that `Result` is an `ITree` (`Aeneas/Std/Primitives.lean`), so statements about
generated code are `Result.ok _` equalities (or WP triples); `pushAll_spec` is in
that form, which is what a `dspec_induction` over the generated `_loop` discharges.
-/
import AutomataBuilder.Funs

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std automata_builder alloc.vec

namespace AutomataBuilder.ContainersAeneas

/-! ## §1 The list-level invariant (no assumptions) -/

/-- Push the images of a list onto an accumulator. -/
def pushAllList {α : Type} (f : α → α) : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => pushAllList f xs (acc ++ [f x])

/-- **The push-loop invariant, list level**: the accumulator ends up as the initial
list followed by the images of the iterated elements. -/
theorem pushAllList_eq {α : Type} (f : α → α) :
    ∀ (xs : List α) (acc : List α), pushAllList f xs acc = acc ++ xs.map f := by
  intro xs
  induction xs with
  | nil => intro acc; simp [pushAllList]
  | cons x xs ih =>
    intro acc
    simp only [pushAllList, ih, List.map_cons]
    rw [List.append_assoc]
    simp

/-! ## §2 The same over the Aeneas `Vec` -/

/-- `for x in xs { v.push (f x) }`. -/
def pushAll {α : Type} (f : α → α) : List α → Vec α → Result (Vec α)
  | [], v => Result.ok v
  | x :: xs, v => v.push (f x) >>= fun v' => pushAll f xs v'

/-- The postcondition of a push-loop: it succeeds and appends the images of the
iterated elements. -/
def PushLoopSpec {α : Type} (f : α → α) (xs : List α) (v : Vec α) : Prop :=
  ∃ w : Vec α, pushAll f xs v = Result.ok w ∧ w.val = v.val ++ xs.map f

/-- **The one remaining obligation of a push-loop**, isolated: a push that does not
overflow appends. This is the Aeneas library's `Vec.push_spec` in `Result.ok` form;
its `v.val.length < Usize.max` side condition is what a container layer has to
discharge from the loop's own invariant (the input is a `Slice` of a `Vec`, so its
length is bounded). -/
def PushAppends : Prop :=
  ∀ {α : Type} (x : α) (v : Vec α), ∃ w : Vec α,
    v.push x = Result.ok w ∧ w.val = v.val ++ [x]

/-- **The push-loop is correct, given one push appends.** This is the step/induction
structure the generated `_loop` functions have to be proven against. -/
theorem pushAll_spec {α : Type} (f : α → α) (hpush : PushAppends) :
    ∀ (xs : List α) (v : Vec α), PushLoopSpec f xs v := by
  intro xs
  induction xs with
  | nil =>
    intro v
    exact ⟨v, rfl, by simp [pushAll]⟩
  | cons x xs ih =>
    intro v
    obtain ⟨w, hw, hval⟩ := hpush (f x) v
    obtain ⟨w', hw', hval'⟩ := ih w
    refine ⟨w', ?_, ?_⟩
    · show Aeneas.Std.bind (v.push (f x)) (fun v' => pushAll f xs v') = Result.ok w'
      rw [hw, Aeneas.Std.bind_ok]
      exact hw'
    · rw [hval', hval]
      simp only [List.map_cons]
      rw [List.append_assoc]
      rfl


/-! ## §3 The map half: what the laws will need

`alloc.collections.btree.map.BTreeMap` is now a `structure` with
`entries : List (K × V)` (was an `axiom` type), and `new`, `insert`, `get`,
`contains_key` are `def`s over that list (`FunsExternal.lean`). Two facts about the
model shape the proofs that come next:

* `Result` is an `ITree`, so `bind (ord.cmp k k') f` only reduces when the *value* of
  `ord.cmp k k'` is known (`bind_ok`). "`cmp k k' ≠ Ordering.eq`" is not enough to
  get past a `bind` - the scan needs `ord.cmp k k' = Result.ok o` for a concrete `o`.
* Consequence: the map laws are proved against the *concrete* `Ord`/`Borrow`
  instances (`core.cmp.OrdI64`, `Borrow.Blanket`, …), which are themselves `def`s
  and can be simplified; the abstract interface below is what the statements assume.
-/

/-- A lawful key order: reflexive equality and symmetry of "equal". -/
def LawfulOrd (K : Type) (ord : core.cmp.Ord K) : Prop :=
  (∀ k : K, ord.cmp k k = Result.ok Ordering.eq) ∧
  (∀ a b : K, ord.cmp a b = Result.ok Ordering.eq → ord.cmp b a = Result.ok Ordering.eq)

/-- A borrowed key is the key itself (the `Borrow<T> for T` blanket impl). -/
def BorrowId (K : Type) (borrow : core.borrow.Borrow K K) : Prop :=
  ∀ k : K, borrow.borrow k = Result.ok k


/-! ## §4 The first map laws

The lookup/insert/remove of `BTreeMap` scan the binding list comparing keys through
the `Ord` instance. Because `Result` is an `ITree`, a scan step reduces only when
the comparison *value* is known, so the laws are stated with that value as a
hypothesis (`ord.cmp q q = Result.ok Ordering.eq`); the general laws replace it by a
`∀ a b, ∃ o, ord.cmp a b = ok o` (totality) hypothesis, which the concrete `Ord`
instances of the key types discharge.
-/

/-- Looking up the head binding succeeds (it is the first equal key). -/
theorem BTreeMap._getEntries_cons_self {K V Q : Type _}
    (borrow : core.borrow.Borrow K Q) (ord : core.cmp.Ord Q) (q qk : Q)
    (k : K) (v : V) (rest : List (K × V))
    (hb : borrow.borrow k = Result.ok qk)
    (hc : ord.cmp qk q = Result.ok Ordering.eq) :
    alloc.collections.btree.map.BTreeMap._getEntries borrow ord q ((k, v) :: rest) =
      Result.ok (some v) := by
  simp [alloc.collections.btree.map.BTreeMap._getEntries, hb, hc, Aeneas.Std.bind_ok]

/-- Inserting a key that equals the head replaces the head's value (and keeps the
key, as the rust `BTreeMap` does). -/
theorem BTreeMap._insertEntries_cons_self {K V : Type _}
    (ord : core.cmp.Ord K) (k : K) (v v₀ : V) (rest : List (K × V))
    (hc : ord.cmp k k = Result.ok Ordering.eq) :
    alloc.collections.btree.map.BTreeMap._insertEntries ord k v ((k, v₀) :: rest) =
      Result.ok (some v₀, (k, v) :: rest) := by
  simp [alloc.collections.btree.map.BTreeMap._insertEntries, hc, Aeneas.Std.bind_ok]

/-- The same at the level of `BTreeMap.get`. -/
theorem BTreeMap.get_cons_self {K V A Q : Type _}
    (allocInst : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q) (q : Q)
    (k : K) (v : V) (rest : List (K × V))
    (hb : borrow.borrow k = Result.ok q)
    (hc : ordQ.cmp q q = Result.ok Ordering.eq) :
    alloc.collections.btree.map.BTreeMap.get allocInst borrow ordK ordQ
        { entries := (k, v) :: rest } q = Result.ok (some v) :=
  BTreeMap._getEntries_cons_self borrow ordQ q q k v rest hb hc

/-- The same at the level of `BTreeMap.insert`. -/
theorem BTreeMap.insert_cons_self {K V A : Type _}
    (allocInst : core.alloc.AllocatorClone A) (ordK : core.cmp.Ord K)
    (k : K) (v v₀ : V) (rest : List (K × V))
    (hc : ordK.cmp k k = Result.ok Ordering.eq) :
    alloc.collections.btree.map.BTreeMap.insert allocInst ordK
        { entries := (k, v₀) :: rest } k v =
      Result.ok (some v₀, { entries := (k, v) :: rest }) := by
  simp [alloc.collections.btree.map.BTreeMap.insert, BTreeMap._insertEntries_cons_self,
    hc, Aeneas.Std.bind_ok]

/-- `remove` of the head binding. -/
theorem BTreeMap.remove_cons_self {K V A Q : Type _}
    (allocInst : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q) (q : Q)
    (k : K) (v : V) (rest : List (K × V))
    (hb : borrow.borrow k = Result.ok q)
    (hc : ordQ.cmp q q = Result.ok Ordering.eq) :
    alloc.collections.btree.map.BTreeMap.remove allocInst borrow ordK ordQ
        { entries := (k, v) :: rest } q = Result.ok (some v, { entries := rest }) := by
  simp [alloc.collections.btree.map.BTreeMap.remove,
    alloc.collections.btree.map.BTreeMap._removeEntries, hb, hc, Aeneas.Std.bind_ok]

/-- `is_empty` is `entries.isEmpty`. -/
theorem BTreeMap.is_empty_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    alloc.collections.btree.map.BTreeMap.is_empty allocInst m =
      Result.ok m.entries.isEmpty := rfl

/-- `BorrowId` holds for the blanket borrow (which is now a definition). -/
theorem borrowId_blanket (T : Type _) :
    BorrowId T (core.borrow.Borrow.Blanket T) := fun _ => rfl


/-! ## §5 The key order: totality, and the lawful instances -/

/-- Every comparison returns a value (an `Ord` instance built from a total `cmp`). -/
def TotalOrd (K : Type) (ord : core.cmp.Ord K) : Prop :=
  ∀ a b : K, ∃ o, ord.cmp a b = Result.ok o

/-- The `Ord` instance of `u16` is lawful. -/
theorem lawfulOrd_u16 : LawfulOrd Std.U16 core.cmp.OrdU16 := by
  constructor
  · intro k
    simp [core.cmp.OrdU16, liftFun2, core.cmp.impls.OrdU16.cmp]
  · intro a b h
    simp only [core.cmp.OrdU16, liftFun2, core.cmp.impls.OrdU16.cmp,
      Result.ok.injEq] at h ⊢
    simp_all

/-- The `Ord` instance of `i64` is lawful. -/
theorem lawfulOrd_i64 : LawfulOrd Std.I64 core.cmp.OrdI64 := by
  constructor
  · intro k
    simp [core.cmp.OrdI64, liftFun2, core.cmp.impls.OrdI64.cmp]
  · intro a b h
    simp only [core.cmp.OrdI64, liftFun2, core.cmp.impls.OrdI64.cmp,
      Result.ok.injEq] at h ⊢
    simp_all

/-- Every comparison of `u16` returns a value. -/
theorem totalOrd_u16 : TotalOrd Std.U16 core.cmp.OrdU16 := by
  intro a b
  exact ⟨compare a.val b.val, by simp [core.cmp.OrdU16, liftFun2, core.cmp.impls.OrdU16.cmp]⟩

/-- Every comparison of `i64` returns a value. -/
theorem totalOrd_i64 : TotalOrd Std.I64 core.cmp.OrdI64 := by
  intro a b
  exact ⟨compare a.val b.val, by simp [core.cmp.OrdI64, liftFun2, core.cmp.impls.OrdI64.cmp]⟩

/-! ## §6 The map laws, for the identity borrow -/

/-- One lookup step, when the head key is *not* the key looked up. -/
theorem BTreeMap._getEntries_cons_other {K V : Type _} (ord : core.cmp.Ord K)
    (k k' : K) (v' : V) (rest : List (K × V)) (o : Ordering)
    (hc : ord.cmp k' k = Result.ok o) (hne : o ≠ Ordering.eq) :
    alloc.collections.btree.map.BTreeMap._getEntries (core.borrow.Borrow.Blanket K) ord k
        ((k', v') :: rest) =
      alloc.collections.btree.map.BTreeMap._getEntries (core.borrow.Borrow.Blanket K) ord k
        rest := by
  simp [alloc.collections.btree.map.BTreeMap._getEntries, core.borrow.Borrow.Blanket.borrow,
    hc, hne, Aeneas.Std.bind_ok]

/-- `_insertEntries` always succeeds. -/
theorem BTreeMap._insertEntries_total {K V : Type _} (ord : core.cmp.Ord K)
    (hT : TotalOrd K ord) (k : K) (v : V) :
    ∀ (es : List (K × V)), ∃ pr : Option V × List (K × V),
      alloc.collections.btree.map.BTreeMap._insertEntries ord k v es = Result.ok pr := by
  intro es
  induction es with
  | nil => exact ⟨(none, [(k, v)]), rfl⟩
  | cons head rest ih =>
    obtain ⟨k', v'⟩ := head
    obtain ⟨o, ho⟩ := hT k k'
    by_cases heq : o = Ordering.eq
    · exact ⟨(some v', (k', v) :: rest), by
        simp [alloc.collections.btree.map.BTreeMap._insertEntries, ho, heq,
          Aeneas.Std.bind_ok]⟩
    · obtain ⟨pr, hpr⟩ := ih
      exact ⟨(pr.1, (k', v') :: pr.2), by
        simp [alloc.collections.btree.map.BTreeMap._insertEntries, ho, heq,
          Aeneas.Std.bind_ok, hpr]⟩


/-- **`get` after `insert` finds the inserted value** (identity borrow, lawful and
total key order): inserting `k ↦ v` and looking `k` up returns `some v`, whatever the
rest of the map is. -/
theorem BTreeMap._getEntries_insert_self {K V : Type _} (ord : core.cmp.Ord K)
    (hL : LawfulOrd K ord) (hT : TotalOrd K ord) (k : K) (v : V) :
    ∀ (es : List (K × V)) (prev : Option V) (es' : List (K × V)),
      alloc.collections.btree.map.BTreeMap._insertEntries ord k v es =
        Result.ok (prev, es') →
      alloc.collections.btree.map.BTreeMap._getEntries (core.borrow.Borrow.Blanket K) ord k es' =
        Result.ok (some v) := by
  intro es
  induction es with
  | nil =>
    intro prev es' h
    simp only [alloc.collections.btree.map.BTreeMap._insertEntries,
      Result.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact BTreeMap._getEntries_cons_self (core.borrow.Borrow.Blanket K) ord k k k v []
      rfl (hL.1 k)
  | cons head rest ih =>
    intro prev es' h
    obtain ⟨k', v'⟩ := head
    obtain ⟨o, ho⟩ := hT k k'
    rw [alloc.collections.btree.map.BTreeMap._insertEntries, ho, Aeneas.Std.bind_ok] at h
    by_cases heq : o = Ordering.eq
    · rw [if_pos heq, Result.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho' : ord.cmp k' k = Result.ok Ordering.eq := by
        have := hL.2 k k' (by rw [ho, heq])
        exact this
      exact BTreeMap._getEntries_cons_self (core.borrow.Borrow.Blanket K) ord k k' k' v rest
        rfl ho'
    · rw [if_neg heq] at h
      obtain ⟨pe, hpe⟩ := BTreeMap._insertEntries_total ord hT k v rest
      rw [hpe, Aeneas.Std.bind_ok] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [← h2]
      obtain ⟨o', ho'⟩ := hT k' k
      have hne : o' ≠ Ordering.eq := by
        intro heq'
        have hsym : ord.cmp k k' = Result.ok Ordering.eq := hL.2 k' k (by rw [ho', heq'])
        rw [hsym] at ho
        simp only [Result.ok.injEq] at ho
        exact heq ho.symm
      rw [BTreeMap._getEntries_cons_other ord k k' v' pe.2 o' ho' hne]
      exact ih pe.1 pe.2 hpe


/-! ## §7 The iterator layer: `iter`, `keys`, `values` and their `next` -/

/-- `iter` hands out the bindings. -/
theorem BTreeMap.iter_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    alloc.collections.btree.map.BTreeMap.iter allocInst m =
      Result.ok { entries := m.entries } := rfl

/-- `keys` hands out the keys. -/
theorem BTreeMap.keys_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    alloc.collections.btree.map.BTreeMap.keys allocInst m =
      Result.ok { keys := m.entries.map (fun p => p.1) } := rfl

/-- `values` hands out the values. -/
theorem BTreeMap.values_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    alloc.collections.btree.map.BTreeMap.values allocInst m =
      Result.ok { values := m.entries.map (fun p => p.2) } := rfl

/-- One step of the binding iterator. -/
theorem Iter.next_eq {K V : Type _} (es : List (K × V)) :
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        (alloc.collections.btree.map.Iter.mk (K := K) (V := V) es) =
      Result.ok (es.head?, alloc.collections.btree.map.Iter.mk (K := K) (V := V) es.tail) := by
  cases es with
  | nil => rfl
  | cons x rest => rfl

/-- One step of the key iterator. -/
theorem Keys.next_eq {K V : Type _} (ks : List K) :
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
        (alloc.collections.btree.map.Keys.mk (K := K) (V := V) ks) =
      Result.ok (ks.head?, alloc.collections.btree.map.Keys.mk (K := K) (V := V) ks.tail) := by
  cases ks with
  | nil => rfl
  | cons x rest => rfl

/-- One step of the value iterator. -/
theorem Values.next_eq {K V : Type _} (vs : List V) :
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
        (alloc.collections.btree.map.Values.mk (K := K) (V := V) vs) =
      Result.ok (vs.head?, alloc.collections.btree.map.Values.mk (K := K) (V := V) vs.tail) := by
  cases vs with
  | nil => rfl
  | cons x rest => rfl

/-- The binding iterator never fails and its steps consume the binding list. -/
theorem Iter.next_ok {K V : Type _} (it : alloc.collections.btree.map.Iter K V) :
    ∃ o it', alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
      = Result.ok (o, it') := by
  obtain ⟨es⟩ := it
  exact ⟨es.head?, alloc.collections.btree.map.Iter.mk (K := K) (V := V) es.tail,
    Iter.next_eq es⟩

end AutomataBuilder.ContainersAeneas
