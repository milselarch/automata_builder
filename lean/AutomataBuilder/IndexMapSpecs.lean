/-
The `IndexMap` / `HashMap` bridge: value specifications for the association-list
container models of `FunsExternal.lean`.

Unlike `BTreeMap` (whose scans compare through a *total order*, so the bridge needs
linearity and transitivity), the `indexmap`/`hashbrown` models scan the binding list with
a boolean `equivalent`/`eq` call. The scans are therefore *definitionally* the pure list
functions below, and the bridge lemmas only translate the instance calls into a
`Bool`-valued equality.

This is what the remap half of `compile_tapes` needs: `insert_overlap_path` calls
`IndexMap::contains_key`, `IndexMap::insert`, `IndexMap::len` and `HashMap::insert`.
-/
import AutomataBuilder.ContainersAeneas

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.IndexMapSpecs

/-! ## §1 Pure scans -/

/-- Lookup in an association list with a `Bool` equality; the *query* comes first, as the
`indexmap`/`HashMap` scans compare `equivalent q k'`. -/
def lookupEq {Q K V : Type _} (eq : Q → K → Bool) (q : Q) : List (K × V) → Option V
  | [] => none
  | (k', v') :: rest => if eq q k' then some v' else lookupEq eq q rest

/-- Membership, i.e. `lookupEq`'s `.isSome`. -/
def containsEq {Q K V : Type _} (eq : Q → K → Bool) (q : Q) (es : List (K × V)) : Bool :=
  (lookupEq eq q es).isSome

/-- Insert into an association list, replacing an equal key's value (the key is kept, as
both `indexmap` and `hashbrown` do). -/
def insertEq {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    if eq k k' then (some v', (k', v) :: rest)
    else
      let pr := insertEq eq k v rest
      (pr.1, (k', v') :: pr.2)

/-! ## §2 The scan bridges -/

/-- `IndexMap::_getGo` computes `lookupEq`. -/
theorem indexmap_getGo_eq {K V Q : Type _} (inst : equivalent.Equivalent Q K)
    (eq : Q → K → Bool) (h : ∀ (q : Q) (k' : K), inst.equivalent q k' = Result.ok (eq q k'))
    (q : Q) :
    ∀ es : List (K × V),
      indexmap.map.IndexMap._getGo inst q es = Result.ok (lookupEq eq q es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [indexmap.map.IndexMap._getGo, h, Aeneas.Std.bind_ok, lookupEq]
    split <;> simp_all

/-- `IndexMap::_insertGo` computes `insertEq`. -/
theorem indexmap_insertGo_eq {K V : Type _} (inst : core.cmp.Eq K) (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b)) (k : K) (v : V) :
    ∀ es : List (K × V),
      indexmap.map.IndexMap._insertGo inst k v es = Result.ok (insertEq eq k v es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [indexmap.map.IndexMap._insertGo, h, Aeneas.Std.bind_ok, insertEq]
    split
    · rfl
    · simp only [ih, Aeneas.Std.bind_ok]

/-- `IndexMap::len` is the length of the binding list. -/
theorem indexmap_len_eq {K V S : Type _} (m : indexmap.map.IndexMap K V S) :
    indexmap.map.IndexMap.len m =
      Result.ok (UScalar.ofNatCore (m.entries.length % 2 ^ UScalarTy.Usize.numBits)
        (Nat.mod_lt _ (pow_pos (by decide) _))) := rfl

/-- `IndexMap::contains_key` computes `containsEq`. -/
theorem indexmap_contains_key_eq {K V S Q : Type _} {C : Type _}
    (bh : core.hash.BuildHasher S C) (hh : core.hash.Hash Q)
    (inst : equivalent.Equivalent Q K) (eq : Q → K → Bool)
    (h : ∀ (q : Q) (k' : K), inst.equivalent q k' = Result.ok (eq q k'))
    (m : indexmap.map.IndexMap K V S) (q : Q) :
    indexmap.map.IndexMap.contains_key bh hh inst m q =
      Result.ok (containsEq eq q m.entries) := by
  simp only [indexmap.map.IndexMap.contains_key, indexmap_getGo_eq inst eq h,
    Aeneas.Std.bind_ok, containsEq, lookupEq]

/-- `IndexMap::insert` computes `insertEq`: the returned option is the old value and the
binding list is `insertEq`'s second component. -/
theorem indexmap_insert_eq {K V S C : Type _} (hh : core.hash.Hash K)
    (inst : core.cmp.Eq K) (bh : core.hash.BuildHasher S C) (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b))
    (m : indexmap.map.IndexMap K V S) (k : K) (v : V) :
    indexmap.map.IndexMap.insert hh inst bh m k v =
      Result.ok ((insertEq eq k v m.entries).1,
        { entries := (insertEq eq k v m.entries).2 }) := by
  simp only [indexmap.map.IndexMap.insert, indexmap_insertGo_eq inst eq h,
    Aeneas.Std.bind_ok]

/-! ## §3 The `HashMap` bridges -/

/-- Key-first equality, for the `HashMap` scans (they compare the entry's key with the
query, whereas the `indexmap` scans compare the query with the entry's key). -/
def swap {K : Type _} (eq : K → K → Bool) (q k' : K) : Bool := eq k' q

/-- `HashMap::_getGo` computes `lookupEq` (the entry's key is *borrowed* before the
comparison, so the bridge assumes an identity borrow). -/
theorem hashmap_getGo_eq {K V : Type _} (bi : core.borrow.Borrow K K)
    (hb : ∀ k : K, bi.borrow k = Result.ok k) (inst : core.cmp.Eq K)
    (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b)) (q : K) :
    ∀ es : List (K × V),
      std.collections.hash.map.HashMap._getGo bi inst q es =
        Result.ok (lookupEq (swap eq) q es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [std.collections.hash.map.HashMap._getGo, hb, Aeneas.Std.bind_ok, h,
      lookupEq, swap]
    split <;> simp_all

/-- `HashMap::_insertGo` computes `insertEq`. -/
theorem hashmap_insertGo_eq {K V : Type _} (inst : core.cmp.Eq K) (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b)) (k : K) (v : V) :
    ∀ es : List (K × V),
      std.collections.hash.map.HashMap._insertGo inst k v es =
        Result.ok (insertEq eq k v es) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [std.collections.hash.map.HashMap._insertGo, h, Aeneas.Std.bind_ok, insertEq]
    split
    · rfl
    · simp only [ih, Aeneas.Std.bind_ok]

/-- `HashMap::len` is the length of the binding list. -/
theorem hashmap_len_eq {K V S A : Type _} (m : std.collections.hash.map.HashMap K V S A) :
    std.collections.hash.map.HashMap.len m =
      Result.ok (UScalar.ofNatCore (m.entries.length % 2 ^ UScalarTy.Usize.numBits)
        (Nat.mod_lt _ (pow_pos (by decide) _))) := rfl

/-- `HashMap::insert` computes `insertEq`. -/
theorem hashmap_insert_eq {K V S A C : Type _} (inst : core.cmp.Eq K)
    (hh : core.hash.Hash K) (bh : core.hash.BuildHasher S C) (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b))
    (m : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    std.collections.hash.map.HashMap.insert inst hh bh m k v =
      Result.ok ((insertEq eq k v m.entries).1,
        { entries := (insertEq eq k v m.entries).2 }) := by
  simp only [std.collections.hash.map.HashMap.insert, hashmap_insertGo_eq inst eq h,
    Aeneas.Std.bind_ok]

/-- `HashMap::get` computes `lookupEq`. -/
theorem hashmap_get_eq {K V S A C : Type _} (inst : core.cmp.Eq K) (hh : core.hash.Hash K)
    (bh : core.hash.BuildHasher S C) (bi : core.borrow.Borrow K K)
    (hb : ∀ k : K, bi.borrow k = Result.ok k) (hhq : core.hash.Hash K)
    (eq : K → K → Bool)
    (h : ∀ (a b : K), inst.partialEqInst.eq a b = Result.ok (eq a b))
    (m : std.collections.hash.map.HashMap K V S A) (q : K) :
    std.collections.hash.map.HashMap.get inst hh bh bi hhq inst m q =
      Result.ok (lookupEq (swap eq) q m.entries) := by
  simp only [std.collections.hash.map.HashMap.get, hashmap_getGo_eq bi hb inst eq h]

end AutomataBuilder.IndexMapSpecs
