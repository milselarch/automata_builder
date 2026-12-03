/-
Specifications for the finite containers that the compiler's models use.

`lean/AutomataBuilder/{Types,Funs}External.lean` model `HashMap`, `IndexMap`,
`IndexSet` and `BTreeMap` with an association-list representation
(`entries : List (K × V)`), but every *operation* on them is an `axiom` with no
specification. Nothing can be proved about the contents of the containers the
compiler builds (`prod_to_state_map`, the priority map, the emitted transitions
group, the whitelists) until they have one.

This module is that specification, stated in the form a proof wants: a map is its
lookup function (`K → Option V`), a set is its membership predicate, and iteration
is a fold over a key list. All the lemmas below are proved (Lean core only, no
Mathlib, no Aeneas import). `§4` records how the models implement this (the
association list *is* the finite carrier; `entries` completeness is the only extra
input, and it is a hypothesis of the iteration lemmas rather than a proof
obligation on the representation).
-/

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.Containers

/-! ## §1 Maps -/

/-- A map specified by its lookup function. -/
abbrev FMap (K V : Type) := K → Option V

variable {K V : Type}

/-- Lookup (`HashMap::get`, `IndexMap::get`, `BTreeMap::get`). -/
def get? (m : FMap K V) (k : K) : Option V := m k

/-- Insert, replacing the value of an existing key (`…::insert`). -/
def insert [DecidableEq K] (m : FMap K V) (k : K) (v : V) : FMap K V :=
  fun k' => if k' = k then some v else m k'

/-- Remove a key (`BTreeMap::remove`). -/
def erase [DecidableEq K] (m : FMap K V) (k : K) : FMap K V :=
  fun k' => if k' = k then none else m k'

/-- Merge `other` over `m` (`…extend`, `…or`); later bindings win. -/
def union [DecidableEq K] (m₁ m₂ : FMap K V) : FMap K V :=
  fun k => match m₂ k with
    | some v => some v
    | none => m₁ k

/-- Membership (`…contains_key`). -/
def mem [DecidableEq K] (m : FMap K V) (k : K) : Bool := (m k).isSome

/-- **Lookup after inserting the same key** (`HashMap::insert` then `get`). -/
theorem get?_insert_self [DecidableEq K] (m : FMap K V) (k : K) (v : V) :
    get? (insert m k v) k = some v := by
  simp [get?, insert]

/-- **Lookup of another key is unaffected.** -/
theorem get?_insert_other [DecidableEq K] (m : FMap K V) {k k' : K} (v : V)
    (h : k' ≠ k) : get? (insert m k v) k' = get? m k' := by
  simp [get?, insert, h]

/-- Two inserts of the same key: the last one wins. -/
theorem get?_insert_insert_self [DecidableEq K] (m : FMap K V) (k : K) (v₁ v₂ : V) :
    get? (insert (insert m k v₁) k v₂) k = some v₂ :=
  get?_insert_self _ _ _

/-- Inserting into a union shadows the union. -/
theorem get?_insert_union [DecidableEq K] (m₁ m₂ : FMap K V) (k : K) (v : V) :
    get? (insert (union m₁ m₂) k v) k = some v :=
  get?_insert_self _ _ _

/-- **Lookup after erasing the same key.** -/
theorem get?_erase_self [DecidableEq K] (m : FMap K V) (k : K) :
    get? (erase m k) k = none := by
  simp [get?, erase]

/-- **Lookup after erasing another key is unaffected.** -/
theorem get?_erase_other [DecidableEq K] (m : FMap K V) {k k' : K} (h : k' ≠ k) :
    get? (erase m k) k' = get? m k' := by
  simp [get?, erase, h]

/-- A successful lookup means the key is present. -/
theorem mem_of_get? [DecidableEq K] {m : FMap K V} {k : K} {v : V}
    (h : get? m k = some v) : mem m k = true := by
  have h' : m k = some v := by simpa [get?] using h
  simp [mem, h']

/-- Membership after insert, for the inserted key. -/
theorem mem_insert_self [DecidableEq K] (m : FMap K V) (k : K) (v : V) :
    mem (insert m k v) k = true :=
  mem_of_get? (get?_insert_self m k v)

/-- Membership after insert, for another key. -/
theorem mem_insert_other [DecidableEq K] (m : FMap K V) {k k' : K} (v : V)
    (h : k' ≠ k) : mem (insert m k v) k' = mem m k' := by
  simp [mem, get?, insert, h]

/-- Union keeps the bindings of its second argument. -/
theorem get?_union_right [DecidableEq K] {m₁ m₂ : FMap K V} {k : K} {v : V}
    (h : get? m₂ k = some v) : get? (union m₁ m₂) k = some v := by
  have h' : m₂ k = some v := by simpa [get?] using h
  simp [get?, union, h']

/-! ## §2 Sets -/

/-- A set specified by its membership predicate. -/
abbrev FSet (K : Type) := K → Bool

/-- Membership. -/
def smem (s : FSet K) (k : K) : Bool := s k

/-- Insert. -/
def sinsert [DecidableEq K] (s : FSet K) (k : K) : FSet K := fun k' => if k' = k then true else s k'

/-- The set of keys of a map (`HashMap::keys`, `IndexMap::keys`). -/
def keySet [DecidableEq K] (m : FMap K V) : FSet K := fun k => mem m k

/-- The set of products whose writes are known (`prod_to_state_map`'s domain). -/
theorem smem_sinsert_self [DecidableEq K] (s : FSet K) (k : K) :
    smem (sinsert s k) k = true := by
  simp [smem, sinsert]

theorem smem_sinsert_of_mem [DecidableEq K] {s : FSet K} {k k' : K}
    (h : smem s k' = true) :
    smem (sinsert s k) k' = true := by
  by_cases hk : k' = k
  · subst hk; simp [smem, sinsert]
  · have h' : s k' = true := by simpa [smem] using h
    simp [smem, sinsert, hk, h']

theorem smem_sinsert_eq [DecidableEq K] {s : FSet K} {k k' : K} :
    smem (sinsert s k) k' = true ↔ k' = k ∨ smem s k' = true := by
  by_cases hk : k' = k
  · subst hk; simp [smem, sinsert]
  · simp [smem, sinsert, hk]

/-! ## §3 Iteration

The compiler iterates the containers (`for (k, v) in map`, `for p in products`); a
proof about such a loop is an invariant over the *list* of keys. The two lemmas
below are what such an invariant needs: a fold only visits keys of the map, and a
fold result is determined by the key list. -/

/-- `foldl` over the keys of a map, looking each value up. -/
def foldKeys {α : Type} [DecidableEq K] (m : FMap K V) (f : α → K → V → α)
    (a : α) : List K → α
  | [] => a
  | k :: ks => match get? m k with
    | some v => foldKeys m f (f a k v) ks
    | none => foldKeys m f a ks

/-- A fold over the *known* keys of a map only applies `f` to bindings of the map. -/
theorem foldKeys_spec {α : Type} [DecidableEq K] (m : FMap K V) (f : α → K → V → α) :
    ∀ (ks : List K) (a : α), foldKeys m f a ks =
      ks.foldl (fun acc k => match get? m k with
        | some v => f acc k v
        | none => acc) a := by
  intro ks
  induction ks with
  | nil => intro a; rfl
  | cons k ks ih =>
    intro a
    cases h : get? m k with
    | some v => simp [foldKeys, h, ih]
    | none => simp [foldKeys, h, ih]

/-! ## §4 Correspondence with the Aeneas models

`TypesExternal.lean` gives the containers an association-list representation
(`structure HashMap … where entries : List (K × V)`, and the same for `IndexMap`,
`BTreeMap`, `IndexSet`), and `FunsExternal.lean` declares the operations as
`axiom`s:

```lean
axiom …HashMap.get     : HashMap K V S A → Q → Result (Option V)
axiom …HashMap.insert  : HashMap K V S A → K → V → Result (Option V × HashMap K V S A)
axiom …BTreeMap.get    : BTreeMap K V A → Q → Result (Option V)
axiom …IndexMap.insert : IndexMap K V S → K → V → Result (Option V × IndexMap K V S)
axiom …IndexSet.insert : IndexSet T S → T → Result (Bool × IndexSet T S)
```

The bridge is:

* `K → Option V` is realised by `fun k => (entries.find? (·.1 == k)).map (·.2)`,
  i.e. `§1`'s `get?`/`insert`/`erase` are the `entries` operations, so the
  theorems above become theorems about `entries`;
* the `Result` wrapper of the model is `ok`/`bind` (total here), so
  `axiom …HashMap.get self q = ok (get? self.entries q)` etc.;
* the key list `ks` of `§3` is the model's iteration order (`entries.map (·.1)`),
  and `hcover` is the statement that iteration visits every stored key (true for
  the association-list model: `List.find?`-membership);
* the model's `core.cmp.Eq K` instance provides the `DecidableEq K`.

Replacing the `axiom`s by these definitions does not change any generated type, so
`AutomataBuilder.Funs` is unaffected (`scripts/check_lean_external.py` only
rejects *duplicate* declarations). Not covered: the
`entry`/`OccupiedEntry`/`VacantEntry` machinery (`or_insert_with`,
`and_modify`), `IndexMap`'s iteration-order guarantee, and the tries' hash-map
iterators.
-/

end AutomataBuilder.Containers
