/-
The bridge from the association-list container models to the specification layer
(`AutomataBuilder.Containers`).

`FunsExternal.lean` models `BTreeMap` as `entries : List (K × V)` and implements
`get`/`insert`/`contains_key`/`entry` as scans over that list, comparing keys through the
`Ord` instance.  For the map-building loops of `compile_tapes` we need those operations to
have *value* specs, i.e. we need to know what the resulting binding list is.

The scans are stated here as pure list functions (`lookupBy`, `insertBy`) and the bridge
lemmas say: for an identity borrow, a total key order and a boolean equality that agrees
with `Ord::cmp`, the monadic scans compute exactly those pure functions.
-/
import AutomataBuilder.ContainersAeneas

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.MapSpecs

/-! ## §1 Pure list functions mirroring the scans -/

/-- Lookup in an association list: the first binding whose key satisfies `eq`.  The
comparison is written with the *binding's* key first, which is the order the scans use
(`_getEntries` compares `cmp (borrow k') q`). -/
def lookupBy {K V : Type _} (eq : K → K → Bool) (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v') :: rest => if eq k' k then some v' else lookupBy eq k rest

/-- Insert into an association list, replacing the value of an equal key and keeping the
key itself (as the rust `BTreeMap` does). -/
def insertBy {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    if eq k k' then (some v', (k', v) :: rest)
    else
      let pr := insertBy eq k v rest
      (pr.1, (k', v') :: pr.2)

/-- A boolean equality agrees with the `Ord` instance's equality. -/
def CmpEq {K : Type _} (ord : core.cmp.Ord K) (eq : K → K → Bool) : Prop :=
  ∀ a b : K, ord.cmp a b = Result.ok Ordering.eq ↔ eq a b = true

/-! ## §2 The scan bridges -/

/-- `BTreeMap::_getEntries` computes `lookupBy`. -/
theorem btree_getEntries_eq {K V : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (eq : K → K → Bool) (hc : CmpEq ord eq) (q : K) :
    ∀ es : List (K × V),
      alloc.collections.btree.map.BTreeMap._getEntries (core.borrow.Borrow.Blanket K) ord q es
        = Result.ok (lookupBy eq q es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨o, ho⟩ := hT k' q
    by_cases heq : o = Ordering.eq
    · have hq : eq k' q = true := (hc k' q).mp (by rw [ho, heq])
      simp only [alloc.collections.btree.map.BTreeMap._getEntries,
        core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, ho,
        Aeneas.Std.bind_ok, lookupBy, hq, heq, if_pos]
    · have hq : eq k' q = false := by
        cases h : eq k' q with
        | false => rfl
        | true => exact absurd ((hc k' q).mpr h) (by rw [ho]; simp [heq])
      simp only [alloc.collections.btree.map.BTreeMap._getEntries,
        core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, ho,
        Aeneas.Std.bind_ok, lookupBy, hq, heq, if_neg, if_false]
      exact ih

/-- `BTreeMap::_insertEntries` computes `insertBy`. -/
theorem btree_insertEntries_eq {K V : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (eq : K → K → Bool) (hc : CmpEq ord eq) (k : K) (v : V) :
    ∀ es : List (K × V),
      alloc.collections.btree.map.BTreeMap._insertEntries ord k v es
        = Result.ok (insertBy eq k v es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨o, ho⟩ := hT k k'
    by_cases heq : o = Ordering.eq
    · have hk : eq k k' = true := (hc k k').mp (by rw [ho, heq])
      simp only [alloc.collections.btree.map.BTreeMap._insertEntries, ho,
        Aeneas.Std.bind_ok, insertBy, hk, heq, if_pos]
    · have hk : eq k k' = false := by
        cases h : eq k k' with
        | false => rfl
        | true => exact absurd ((hc k k').mpr h) (by rw [ho]; simp [heq])
      simp only [alloc.collections.btree.map.BTreeMap._insertEntries, ho,
        Aeneas.Std.bind_ok, heq, if_neg]
      rw [ih, Aeneas.Std.bind_ok]
      simp [insertBy, hk]

/-! ## §3 The map operations -/

/-- `BTreeMap::get` computes `lookupBy`. -/
theorem btree_get_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ordK : core.cmp.Ord K) (hT : TotalOrd K ordK) (eq : K → K → Bool) (hc : CmpEq ordK eq)
    (m : alloc.collections.btree.map.BTreeMap K V A) (q : K) :
    alloc.collections.btree.map.BTreeMap.get allocInst (core.borrow.Borrow.Blanket K) ordK ordK
        m q = Result.ok (lookupBy eq q m.entries) :=
  btree_getEntries_eq ordK hT eq hc q m.entries

/-- `BTreeMap::insert` computes `insertBy`. -/
theorem btree_insert_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ordK : core.cmp.Ord K) (hT : TotalOrd K ordK) (eq : K → K → Bool) (hc : CmpEq ordK eq)
    (m : alloc.collections.btree.map.BTreeMap K V A) (k : K) (v : V) :
    alloc.collections.btree.map.BTreeMap.insert allocInst ordK m k v =
      Result.ok ((insertBy eq k v m.entries).1, { entries := (insertBy eq k v m.entries).2 }) := by
  simp [alloc.collections.btree.map.BTreeMap.insert,
    btree_insertEntries_eq ordK hT eq hc k v m.entries, Aeneas.Std.bind_ok]

/-- `BTreeMap::contains_key` computes `(lookupBy …).isSome`. -/
theorem btree_containsKey_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ordK : core.cmp.Ord K) (hT : TotalOrd K ordK) (eq : K → K → Bool) (hc : CmpEq ordK eq)
    (m : alloc.collections.btree.map.BTreeMap K V A) (q : K) :
    alloc.collections.btree.map.BTreeMap.contains_key allocInst (core.borrow.Borrow.Blanket K)
        ordK ordK m q = Result.ok (lookupBy eq q m.entries).isSome := by
  simp [alloc.collections.btree.map.BTreeMap.contains_key,
    btree_getEntries_eq ordK hT eq hc q m.entries, Aeneas.Std.bind_ok]

/-! ## §4 The concrete key orders -/

/-- Value equality on `u16` keys. -/
abbrev eqU16 : Std.U16 → Std.U16 → Bool := fun a b => decide (a.val = b.val)

/-- Value equality on `i64` keys. -/
abbrev eqI64 : Std.I64 → Std.I64 → Bool := fun a b => decide (a.val = b.val)

/-- Value equality on `u32` keys/elements. -/
abbrev eqU32 : Std.U32 → Std.U32 → Bool := fun a b => decide (a.val = b.val)

/-- `u16` value equality agrees with its `Ord` instance. -/
theorem cmpEq_u16 : CmpEq core.cmp.OrdU16 eqU16 := by
  intro a b
  simp [liftFun2, core.cmp.impls.OrdU16.cmp, compareOfLessAndEq]

/-- `i64` value equality agrees with its `Ord` instance. -/
theorem cmpEq_i64 : CmpEq core.cmp.OrdI64 eqI64 := by
  intro a b
  simp [liftFun2, core.cmp.impls.OrdI64.cmp, compareOfLessAndEq]

/-- `u32` value equality agrees with its `Ord` instance. -/
theorem cmpEq_u32 : CmpEq core.cmp.OrdU32 eqU32 := by
  intro a b
  simp [liftFun2, core.cmp.impls.OrdU32.cmp, compareOfLessAndEq]

/-- Every comparison of `u32` returns a value. -/
theorem totalOrd_u32 : TotalOrd Std.U32 core.cmp.OrdU32 := by
  intro a b
  exact ⟨compare a.val b.val, by simp [core.cmp.OrdU32, liftFun2, core.cmp.impls.OrdU32.cmp]⟩

end AutomataBuilder.MapSpecs
