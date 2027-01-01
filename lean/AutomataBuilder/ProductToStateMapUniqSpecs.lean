/-
`KeyUnique` + `BindingsUnique` for the write map of `reverse_state_eq_map` (handover item 1 of
session 38 → 39).

`OverlapProductsSpecs.get_of_bindings` derives `ProductWritesMap::get` from a binding given two
`indexmap` invariants (`KeyUnique`: no two bindings hold `mpBEq`-equal keys, `BindingsUnique`: the
map is functional in its key).  Both are invariants of how the map's binding list is *built*:

```
reverse_state_eq_map = ProductWritesMap::new          -- entries := []
                       then, for every (state, expr) of state_eq_map and every product of expr,
                         ProductWritesMap::insert         -- _insert -> ProductToStateMap::insert
```

`ProductToStateMap::insert` does **not** call `IndexMap::insert`: it goes through
`IndexMap::entry` + `Entry::or_default` + the entry's back function, which on a hit *replaces the
stored key by the query key* (`FunsExternal.lean`'s `Entry.or_default`, occupied branch:
`entries.set idx (oe.key, v)` with `oe.key` the query).  So a hit at position `i` rewrites the
binding at `i` and leaves every later `eq`-equal binding alone — which means the plain invariant
"`mpBEq`-equal keys are equal" is **not** inductive: `[(k', v); (k', v)]` (same key twice) plus an
insert of `k != k'` with `mpBEq k k'` yields `[(k, v); (k', v)]`.  The inductive invariant has to
say *one binding per `mpBEq`-class*, i.e. the class determines the **position** (`UniqBEq` below);
duplicate positions are then excluded, so `KeyUnique` and `BindingsUnique` follow.

| item | content |
|---|---|
| `prodKey` / `mpBEq_iff_prodKey` | `mpBEq` is equality of the `(position, state)` list |
| `mpBEq_symm` / `mpBEq_trans` | hence symmetric and transitive |
| `entryInsert` / `entryGo` / `entryBackOf` | the pure model of `IndexMap::entry` + `Entry::or_default` + `_entryBack` |
| `entryOfGo_eq` | `IndexMap::_entryOfGo` computes `entryGo` |
| `orDefault_back_eq` | `Entry::or_default`'s back function is `entryBackOf` |
| `entryBackOf_go` | **`entry` + `or_default` + back = `entryInsert`** |
| `entry_back_eq` | the same as one statement about `IndexMap::entry` (the composite, at any write value) |
| `UniqBEq` | the invariant: one binding per `mpBEq`-class, read at the position |
| `uniq_append_last` / `uniq_set` / `uniq_entryInsert` | preserved by the two shapes the insert produces |
| `ptsm_insert_uniq` / `pwmap_insert_uniq` | hence by `ProductToStateMap::insert` / `ProductWritesMap::insert` |
| `freeze_uniq` / `to_unfrozen_uniq` | the two record-update copies (`freeze`, `to_unfrozen`) keep it |

(`UniqBEq` => `KeyUnique` + `BindingsUnique` is `ReverseStateEqMapUniqSpecs.keyUnique_of_uniq` /
`bindingsUnique_of_uniq`, where the map built by `reverse_state_eq_map` gets the invariant.)
-/
import AutomataBuilder.OverlapProductsSpecs
import AutomataBuilder.IndexMapSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.MTProductOrdSpecs

namespace AutomataBuilder.ProductToStateMapUniqSpecs

abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev Entry := indexmap.map.core.entry.Entry MTP WriteMap

/-! ## §1 `mpBEq` is an equality

`mpBEq` is `eqList termBEq` over the products' term lists, and `termBEq` compares exactly
`(position, state)`; so `mpBEq` is equality of the list of those pairs.  Symmetry and transitivity
follow, and they are what the invariant's preservation needs (the `indexmap` scan compares the query
first, so the invariant has to move between the two orientations). -/

/-- The part of a term that its `PartialEq` compares. -/
def termKey (t : MTerm) : Std.I64 × (Std.U16 × Std.U32) := (t.position, t.state)

/-- The part of a product that its `PartialEq` compares: the list of its terms' keys. -/
def prodKey (p : MTP) : List (Std.I64 × (Std.U16 × Std.U32)) := p._terms.val.map termKey

/-- `termBEq` decides `termKey`'s equality. -/
theorem termBEq_iff_key (a b : MTerm) :
    AutomataBuilder.MTProductOrdSpecs.termBEq a b = true ↔ termKey a = termKey b := by
  simp only [AutomataBuilder.MTProductOrdSpecs.termBEq, termKey, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq, Prod.ext_iff, and_assoc]

/-- `eqList` decides equality of the mapped lists, for any comparison deciding its map. -/
theorem eqList_map_iff {T U : Type _} (eq : T → T → Bool) (f : T → U)
    (h : ∀ a b, eq a b = true ↔ f a = f b) (l₁ l₂ : List T) :
    AutomataBuilder.KeyEqSpecs.eqList eq l₁ l₂ = true ↔ l₁.map f = l₂.map f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [AutomataBuilder.KeyEqSpecs.eqList]
    | cons b bs => simp [AutomataBuilder.KeyEqSpecs.eqList]
  | cons a t ih =>
    cases l₂ with
    | nil => simp [AutomataBuilder.KeyEqSpecs.eqList]
    | cons b bs =>
      simp only [AutomataBuilder.KeyEqSpecs.eqList, Bool.and_eq_true, List.map_cons,
        List.cons.injEq, h, ih bs]

/-- **`mpBEq` is equality of the products' keys.** -/
theorem mpBEq_iff_prodKey (p q : MTP) :
    AutomataBuilder.MTProductOrdSpecs.mpBEq p q = true ↔ prodKey p = prodKey q :=
  eqList_map_iff _ termKey termBEq_iff_key p._terms.val q._terms.val

/-- `mpBEq` is symmetric. -/
theorem mpBEq_symm (a b : MTP) :
    AutomataBuilder.MTProductOrdSpecs.mpBEq a b = AutomataBuilder.MTProductOrdSpecs.mpBEq b a := by
  have key : (AutomataBuilder.MTProductOrdSpecs.mpBEq a b = true) ↔
      (AutomataBuilder.MTProductOrdSpecs.mpBEq b a = true) := by
    rw [mpBEq_iff_prodKey, mpBEq_iff_prodKey]
    exact ⟨Eq.symm, Eq.symm⟩
  cases h : AutomataBuilder.MTProductOrdSpecs.mpBEq a b with
  | false =>
    have h' : AutomataBuilder.MTProductOrdSpecs.mpBEq b a = false := by
      cases hb : AutomataBuilder.MTProductOrdSpecs.mpBEq b a with
      | false => rfl
      | true => exact absurd (key.mpr hb) (by rw [h]; simp)
    rw [h']
  | true =>
    rw [key.mp h]

/-- `mpBEq` is transitive. -/
theorem mpBEq_trans {a b c : MTP}
    (h1 : AutomataBuilder.MTProductOrdSpecs.mpBEq a b = true)
    (h2 : AutomataBuilder.MTProductOrdSpecs.mpBEq b c = true) :
    AutomataBuilder.MTProductOrdSpecs.mpBEq a c = true :=
  (mpBEq_iff_prodKey a c).mpr (by
    rw [(mpBEq_iff_prodKey a b).mp h1, (mpBEq_iff_prodKey b c).mp h2])

/-! ## §2 The entry insert, purely

`ProductToStateMap::insert` opens an `IndexMap::entry` (an `_entryOfGo` scan), takes the value from
`Entry::or_default` and writes the entry back with the entry's back function.  At the binding level
that composite is `entryInsert`: on a hit, the binding at the hit's position is **replaced** (key and
value), on a miss the new binding is **appended**. -/

/-- The binding-list form of the entry insert: replace on a hit, append on a miss. -/
def entryInsert (bEq : MTP → MTP → Bool) (k : MTP) (v : WriteMap) :
    List (MTP × WriteMap) → List (MTP × WriteMap)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if bEq k k' then (k, v) :: rest else (k', v') :: entryInsert bEq k v rest

/-- The value `IndexMap::_entryOfGo` computes: a vacant entry at the end, or the *position* and
value of the first `bEq`-matching binding (the key it records is the query). -/
def entryGo (bEq : MTP → MTP → Bool) (k : MTP) (all : List (MTP × WriteMap)) :
    List (MTP × WriteMap) → Nat → Entry
  | [], _ => .Vacant ⟨k, all⟩
  | (k', v') :: rest, i =>
    if bEq k k' then .Occupied ⟨k, v', all, i⟩ else entryGo bEq k all rest (i + 1)

/-- What the entry's back function does to the binding list. -/
def entryBackOf (v : WriteMap) : Entry → List (MTP × WriteMap)
  | .Vacant ve => ve.entries ++ [(ve.key, v)]
  | .Occupied oe => oe.entries.set oe.idx (oe.key, v)

/-- `IndexMap::_entryOfGo` computes `entryGo`. -/
theorem entryOfGo_eq (inst : core.cmp.Eq MTP) (bEq : MTP → MTP → Bool)
    (hEq : ∀ a b, inst.partialEqInst.eq a b = Result.ok (bEq a b)) (k : MTP) :
    ∀ (es all : List (MTP × WriteMap)) (i : Nat),
      indexmap.map.IndexMap._entryOfGo inst k all es i
        = Result.ok (entryGo bEq k all es i) := by
  intro es
  induction es with
  | nil => intro all i; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro all i
    simp only [indexmap.map.IndexMap._entryOfGo, hEq, Aeneas.Std.bind_ok, entryGo]
    by_cases h : bEq k k' = true
    · simp [h]
    · have h' : bEq k k' = false := by
        cases hv : bEq k k' with
        | false => rfl
        | true => exact absurd hv h
      simp [h', ih all (i + 1)]

/-- **`Entry::or_default`'s back function is `entryBackOf`.** -/
theorem orDefault_back_eq {S : Type _} (defInst : core.default.Default WriteMap)
    (e : indexmap.map.core.entry.Entry MTP WriteMap) (wm : WriteMap)
    (odb : WriteMap → indexmap.map.core.entry.Entry MTP WriteMap) (v : WriteMap)
    (hod : indexmap.map.core.entry.Entry.or_default defInst e = Result.ok (wm, odb)) :
    indexmap.map.IndexMap._entryBack (S := S) (odb v) = { entries := entryBackOf v e } := by
  cases e with
  | Vacant ve =>
    obtain ⟨dv, hd, h⟩ := bind_eq_ok (α := WriteMap)
      (β := WriteMap × (WriteMap → indexmap.map.core.entry.Entry MTP WriteMap)) hod
    have hf : odb
        = (fun v' => indexmap.map.core.entry.Entry.Vacant
            { key := ve.key, entries := ve.entries ++ [(ve.key, v')] }) :=
      (Prod.mk.inj (Result.ok_injective h)).2.symm
    rw [hf]
    rfl
  | Occupied oe =>
    have hf : odb
        = (fun v' => indexmap.map.core.entry.Entry.Occupied
            { key := oe.key, value := v', entries := oe.entries.set oe.idx (oe.key, v'),
              idx := oe.idx }) :=
      (Prod.mk.inj (Result.ok_injective hod)).2.symm
    rw [hf]
    rfl

/-- **The entry insert, at the binding level**: the back function applied to `entryGo`'s entry is
`entryInsert` (with the prefix `pre` that has already been scanned). -/
theorem entryBackOf_go (bEq : MTP → MTP → Bool) (k : MTP) (v : WriteMap) :
    ∀ (pre es : List (MTP × WriteMap)),
      entryBackOf v (entryGo bEq k (pre ++ es) es pre.length)
        = pre ++ entryInsert bEq k v es := by
  intro pre es
  induction es generalizing pre with
  | nil => simp [entryGo, entryBackOf, entryInsert]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [entryGo, entryInsert]
    split
    · rename_i h
      simp only [entryBackOf]
      rw [List.set_append_right _ _ (by simp), show pre.length - pre.length = 0 from by simp]
      rfl
    · rename_i h
      simp only [Bool.not_eq_true] at h
      have := ih (pre ++ [(k', v')])
      simpa [h] using this

/-! ## §3 The invariant

`UniqBEq` says that the `bEq`-class of a binding determines *which binding* it is (read at the
position, so that a list holding the same binding twice is excluded — §"why position" above).  It is
preserved by the two shapes an entry insert produces: appending at the end (a miss) and replacing a
position (a hit). -/

/-- One binding per class, read at the position: `bEq`-equal keys occur at most once. -/
def UniqBEq (bEq : MTP → MTP → Bool) (es : List (MTP × WriteMap)) : Prop :=
  ∀ (i j : Nat) (a b : MTP × WriteMap), es[i]? = some a → es[j]? = some b →
    bEq a.1 b.1 = true → i = j

/-- Two consequences of a `getElem?` at the last position of an appended list. -/
theorem getElem?_append_last {l : List (MTP × WriteMap)} {i : Nat} {a : MTP × WriteMap}
    {k : MTP} {v : WriteMap}
    (h : (l ++ [(k, v)])[i]? = some a) (hi : l.length ≤ i) : a = (k, v) := by
  rw [List.getElem?_append_right hi] at h
  have h1 : i - l.length = 0 := by
    obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.length_singleton] at h1
    omega
  rw [h1] at h
  simpa using (Option.some.inj h).symm

/-- The last position of an appended list holds the appended binding. -/
theorem getElem?_append_length {l : List (MTP × WriteMap)} {k : MTP} {v : WriteMap} :
    (l ++ [(k, v)])[l.length]? = some (k, v) := by
  rw [List.getElem?_append_right (by simp)]
  simp

/-- **The miss case**: appending a binding whose class is absent keeps the invariant. -/
theorem uniq_append_last {bEq : MTP → MTP → Bool}
    (hsymm : ∀ a b, bEq a b = bEq b a)
    (htrans : ∀ a b c, bEq a b = true → bEq b c = true → bEq a c = true)
    {es : List (MTP × WriteMap)} {k : MTP} {v : WriteMap}
    (hinv : UniqBEq bEq es) (hno : ∀ kv ∈ es, bEq k kv.1 = false) :
    UniqBEq bEq (es ++ [(k, v)]) := by
  intro i j a b hi hj hb
  by_cases hiL : i < es.length
  · rw [List.getElem?_append_left hiL] at hi
    by_cases hjL : j < es.length
    · rw [List.getElem?_append_left hjL] at hj
      exact hinv i j a b hi hj hb
    · exfalso
      have hjE : b = (k, v) := getElem?_append_last hj (by omega)
      have hmem : a ∈ es := List.mem_of_getElem? hi
      have hka : bEq a.1 k = false := by
        rw [hsymm]
        exact hno a hmem
      rw [hjE] at hb
      rw [hka] at hb
      exact absurd hb (by simp)
  · by_cases hjL : j < es.length
    · exfalso
      have hai : a = (k, v) := getElem?_append_last hi (by omega)
      rw [List.getElem?_append_left hjL] at hj
      have hmem : b ∈ es := List.mem_of_getElem? hj
      have hkb : bEq k b.1 = false := hno b hmem
      rw [hai] at hb
      rw [hkb] at hb
      exact absurd hb (by simp)
    · obtain ⟨hi1, -⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨hj1, -⟩ := List.getElem?_eq_some_iff.mp hj
      rw [List.length_append] at hi1 hj1
      simp only [List.length_singleton] at hi1 hj1
      omega

/-- **The hit case**: replacing the binding at position `i` by one of the same class keeps the
invariant. -/
theorem uniq_set {bEq : MTP → MTP → Bool}
    (hsymm : ∀ a b, bEq a b = bEq b a)
    (htrans : ∀ a b c, bEq a b = true → bEq b c = true → bEq a c = true)
    {es : List (MTP × WriteMap)} {x : MTP × WriteMap} {i : Nat}
    (hi : i < es.length) (hclass : bEq (es[i]'hi).1 x.1 = true)
    (hinv : UniqBEq bEq es) :
    UniqBEq bEq (es.set i x) := by
  intro p q a b hp hq hb
  have hpi : p = i ∧ a = x ∨ p ≠ i ∧ es[p]? = some a := by
    by_cases h : p = i
    · left
      refine ⟨h, ?_⟩
      rw [h, List.getElem?_set_self (by simpa using hi)] at hp
      exact (Option.some.inj hp).symm
    · right
      exact ⟨h, by rw [List.getElem?_set_ne (Ne.symm h)] at hp; exact hp⟩
  have hqi : q = i ∧ b = x ∨ q ≠ i ∧ es[q]? = some b := by
    by_cases h : q = i
    · left
      refine ⟨h, ?_⟩
      rw [h, List.getElem?_set_self (by simpa using hi)] at hq
      exact (Option.some.inj hq).symm
    · right
      exact ⟨h, by rw [List.getElem?_set_ne (Ne.symm h)] at hq; exact hq⟩
  have h2 : es[i]? = some (es[i]'hi) := List.getElem?_eq_getElem hi
  have hxs : bEq x.1 (es[i]'hi).1 = true := (hsymm _ _) ▸ hclass
  rcases hpi with ⟨hpi, hai⟩ | ⟨hpi, hpi'⟩
  · rcases hqi with ⟨hqi, hbi⟩ | ⟨hqi, hqi'⟩
    · omega
    · exfalso
      refine absurd (hinv i q (es[i]'hi) b h2 hqi' ?_) (fun h => hqi h.symm)
      rw [hai] at hb
      exact htrans _ _ _ hclass hb
  · rcases hqi with ⟨hqi, hbi⟩ | ⟨hqi, hqi'⟩
    · exfalso
      refine absurd (hinv i p (es[i]'hi) a h2 hpi' ?_) (fun h => hpi h.symm)
      rw [hbi] at hb
      exact htrans _ _ _ hclass ((hsymm _ _) ▸ hb)
    · exact hinv p q a b hpi' hqi' hb

/-- **The invariant is preserved by `entryInsert`**, with the prefix the entry scan has already
passed (none of whose bindings is in the inserted key's class). -/
theorem uniq_entryInsert {bEq : MTP → MTP → Bool}
    (hsymm : ∀ a b, bEq a b = bEq b a)
    (htrans : ∀ a b c, bEq a b = true → bEq b c = true → bEq a c = true) :
    ∀ (es pre : List (MTP × WriteMap)) (k : MTP) (v : WriteMap),
      UniqBEq bEq (pre ++ es) → (∀ kv ∈ pre, bEq k kv.1 = false) →
      UniqBEq bEq (pre ++ entryInsert bEq k v es) := by
  intro es
  induction es with
  | nil =>
    intro pre k v hinv hno
    refine uniq_append_last hsymm htrans ?_ hno
    simpa using hinv
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro pre k v hinv hno
    simp only [entryInsert]
    split
    · rename_i h
      have hi : pre.length < (pre ++ (k', v') :: rest).length := by simp
      have hel : (pre ++ (k', v') :: rest)[pre.length]'hi = (k', v') := by
        rw [List.getElem_append]
        simp
      have hclass : bEq ((pre ++ (k', v') :: rest)[pre.length]'hi).1 (k, v).1 = true := by
        rw [hel]
        rw [hsymm]
        exact h
      have h := uniq_set hsymm htrans hi hclass hinv
      have heq : (pre ++ (k', v') :: rest).set pre.length (k, v)
          = pre ++ (k, v) :: rest := by
        rw [List.set_append_right _ _ (by simp),
          show pre.length - pre.length = 0 from by simp]
        rfl
      rwa [heq] at h
    · rename_i h
      simp only [Bool.not_eq_true] at h
      have hinv' : UniqBEq bEq ((pre ++ [(k', v')]) ++ rest) := by
        rw [List.append_assoc]
        exact hinv
      have hno' : ∀ kv ∈ pre ++ [(k', v')], bEq k kv.1 = false := by
        intro kv hkv
        rcases List.mem_append.mp hkv with h1 | h2
        · exact hno kv h1
        · simp only [List.mem_singleton] at h2
          subst h2
          exact h
      have := ih (pre ++ [(k', v')]) k v hinv' hno'
      rwa [List.append_assoc] at this


/-! ## §4 The insert preserves the invariant -/

/-- **The entry's back function lands on `entryInsert`** (the composite `IndexMap::entry` +
`Entry::or_default` + the back function, at any write value). -/
theorem entry_back_eq {S C : Type _} (hh : core.hash.Hash MTP)
    (bh : core.hash.BuildHasher S C) (defInst : core.default.Default WriteMap)
    (m : indexmap.map.IndexMap MTP WriteMap S) (k : MTP)
    (e : indexmap.map.core.entry.Entry MTP WriteMap)
    (eb : indexmap.map.core.entry.Entry MTP WriteMap → indexmap.map.IndexMap MTP WriteMap S)
    (wm : WriteMap) (odb : WriteMap → indexmap.map.core.entry.Entry MTP WriteMap)
    (hentry : indexmap.map.IndexMap.entry hh
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq bh m k = Result.ok (e, eb))
    (hod : indexmap.map.core.entry.Entry.or_default defInst e = Result.ok (wm, odb))
    (V : WriteMap) :
    (eb (odb V)).entries = entryInsert mpBEq k V m.entries := by
  have hgo : indexmap.map.IndexMap._entryOfGo
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq k m.entries m.entries 0
      = Result.ok (entryGo mpBEq k m.entries m.entries 0) :=
    entryOfGo_eq _ mpBEq
      (fun a b => AutomataBuilder.OverlapProductsSpecs.mtp_eq_eq a b) k m.entries m.entries 0
  have hentry' : e = entryGo mpBEq k m.entries m.entries 0 ∧
      eb = indexmap.map.IndexMap._entryBack := by
    have h : Aeneas.Std.bind
        (indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq k m.entries)
        (fun e => Result.ok (e, indexmap.map.IndexMap._entryBack))
        = Result.ok (e, eb) := hentry
    rw [show indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq k m.entries
          = Result.ok (entryGo mpBEq k m.entries m.entries 0) from hgo,
      Aeneas.Std.bind_ok] at h
    simpa only [Result.ok.injEq, Prod.mk.injEq] using h.symm
  obtain ⟨rfl, rfl⟩ := hentry'
  rw [orDefault_back_eq (S := S) defInst _ wm odb V hod]
  simpa using entryBackOf_go mpBEq k V [] m.entries

/-- The `MultiTapeProduct` equality is `mpBEq` (the instance the `indexmap` scans use). -/
theorem mtpEq_eq (a b : MTP) :
    (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq).partialEqInst.eq a b
      = Result.ok (mpBEq a b) := by
  show (automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct).eq a b
    = Result.ok (mpBEq a b)
  exact AutomataBuilder.OverlapProductsSpecs.mtp_eq_eq a b

/-- **`ProductToStateMap::insert` preserves the invariant.** -/
theorem ptsm_insert_uniq (self : P2S) (product : MTP) (a : Std.U16) (c : Std.U32)
    (r : core.result.Result Unit automata.product_writes_map.ProductWritesError) (self' : P2S)
    (hinv : UniqBEq mpBEq self.prod_to_state_map.entries)
    (h : automata.product_writes_map.ProductToStateMap.insert self product a c
      = Result.ok (r, self')) :
    UniqBEq mpBEq self'.prod_to_state_map.entries := by
  have hh := h
  unfold automata.product_writes_map.ProductToStateMap.insert at hh
  obtain ⟨mtp, hcl, hh⟩ := bind_eq_ok hh
  obtain ⟨p1, hent, hh⟩ := bind_eq_ok hh
  obtain ⟨e, eb⟩ := p1
  obtain ⟨p2, hod, hh⟩ := bind_eq_ok hh
  obtain ⟨wm, odb⟩ := p2
  obtain ⟨o, hget, hh⟩ := bind_eq_ok hh
  obtain ⟨o1, hom, hh⟩ := bind_eq_ok hh
  obtain ⟨ex, hu, hh⟩ := bind_eq_ok hh
  have hmtp : mtp = product := by
    rw [AutomataBuilder.MTProductOrdSpecs.product_clone_id] at hcl
    exact (Result.ok_injective hcl).symm
  subst mtp
  have key : ∀ (V : WriteMap),
      (eb (odb V)).entries = entryInsert mpBEq product V
        self.prod_to_state_map.entries := by
    intro V
    exact entry_back_eq (hh := _) (bh := _) (defInst := _) (m := _) (k := product)
      (e := e) (eb := eb) (wm := wm) (odb := odb) hent hod V
  split at hh
  · -- the conflict branch: the entry is written back with the existing value
    obtain ⟨ep, hidx, hh⟩ := bind_eq_ok hh
    obtain ⟨s, hga, hh⟩ := bind_eq_ok hh
    obtain ⟨s1, hsc, hh⟩ := bind_eq_ok hh
    obtain ⟨s2, hga2, hh⟩ := bind_eq_ok hh
    obtain ⟨s3, hsc2, hh⟩ := bind_eq_ok hh
    obtain ⟨y, harr, hh⟩ := bind_eq_ok hh
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := eb (odb wm) }
        : P2S) = self' := (Prod.mk.inj hp).2
    subst h2
    rw [key wm]
    simpa using uniq_entryInsert (bEq := mpBEq) mpBEq_symm (fun _ _ _ => mpBEq_trans)
      (es := self.prod_to_state_map.entries) (pre := []) product wm
      (by simpa using hinv) (by simp)
  · -- the inserting branch
    obtain ⟨p3, hbi, hh⟩ := bind_eq_ok hh
    obtain ⟨o3, w1⟩ := p3
    obtain ⟨p4, hhi, hh⟩ := bind_eq_ok hh
    obtain ⟨o4, hm⟩ := p4
    have hp := Result.ok_injective hh
    have h2 : ({ prod_to_state_map := eb (odb w1), products := hm }
        : P2S) = self' := (Prod.mk.inj hp).2
    subst h2
    rw [key w1]
    simpa using uniq_entryInsert (bEq := mpBEq) mpBEq_symm (fun _ _ _ => mpBEq_trans)
      (es := self.prod_to_state_map.entries) (pre := []) product w1
      (by simpa using hinv) (by simp)


/-! ## §5 The write map's insert, and the empty map -/

/-- The empty binding list satisfies the invariant. -/
theorem uniq_nil {bEq : MTP → MTP → Bool} : UniqBEq bEq [] := by
  intro i j a b hi hj hb
  simp at hi

/-- **`ProductWritesMap::insert` preserves the invariant** (the frozen branch leaves the map
alone, the other branch is `ProductToStateMap::insert`). -/
theorem pwmap_insert_uniq (self : PWM) (product : MTP)
    (ts : automata.terms_multitape.MultiTapeState)
    (r : core.result.Result Unit automata.product_writes_map.ProductWritesError) (self' : PWM)
    (hinv : UniqBEq mpBEq self.prod_to_state_map.prod_to_state_map.entries)
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (r, self')) :
    UniqBEq mpBEq self'.prod_to_state_map.prod_to_state_map.entries := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    exact hinv
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' :=
      (Prod.mk.inj hp).2
    subst h2
    exact ptsm_insert_uniq self.prod_to_state_map product ts.tape_no ts.tape_cell_state
      rp ptsm hinv hins

/-- The invariant only sees the binding list (form used to move it between structures). -/
theorem uniq_congr {bEq : MTP → MTP → Bool} {es es' : List (MTP × WriteMap)}
    (h : es = es') (hinv : UniqBEq bEq es) : UniqBEq bEq es' := by
  rw [← h]; exact hinv


/-- **`ProductWritesMap::freeze` keeps the invariant** (it only sets the flag). -/
theorem freeze_uniq {self self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap.freeze self = Result.ok self')
    (hinv : UniqBEq mpBEq self.prod_to_state_map.prod_to_state_map.entries) :
    UniqBEq mpBEq self'.prod_to_state_map.prod_to_state_map.entries := by
  rw [AutomataBuilder.OverlapKeyAssemblySpecs.freeze_eq] at h
  rw [← Result.ok_injective h]
  exact hinv

/-- **`ProductWritesMap::to_unfrozen` keeps the invariant** (the clone of the record is the
identity on the binding list). -/
theorem to_unfrozen_uniq {self self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap.to_unfrozen self = Result.ok self')
    (hinv : UniqBEq mpBEq self.prod_to_state_map.prod_to_state_map.entries) :
    UniqBEq mpBEq self'.prod_to_state_map.prod_to_state_map.entries := by
  rw [AutomataBuilder.OverlapProductsSpecs.to_unfrozen_eq] at h
  rw [← Result.ok_injective h]
  exact hinv


/-! ## §6 `KeyUnique` and `BindingsUnique` from the invariant

`OverlapKeyAssemblySpecs.KeyUnique` (no two bindings hold `mpBEq`-equal keys) and
`OverlapProductsSpecs.BindingsUnique` (a key determines its value) are both immediate
consequences of `UniqBEq mpBEq`: a `mpBEq`-equal pair of indices is the same index, so the two
bindings are the same.  These are the two hypotheses `statesClosed_of_binding` asks for beyond the
prefix residues, so *the invariant that the pipeline's inserts preserve* (`pwmap_insert_uniq`,
`freeze_uniq`, `to_unfrozen_uniq`) is the only thing the assembly has to carry. -/

/-- **`KeyUnique` from the distinct-key invariant.** -/
theorem keyUnique_of_uniq (pwm : PWM)
    (hinv : UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries) :
    AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique pwm := by
  intro k k' pw pw' hk hk' heq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk'
  have hij : i = j := hinv i j (k, pw) (k', pw') hi hj heq
  subst hij
  rw [hi] at hj
  exact (Prod.mk.inj (Option.some.inj hj)).1

/-- **`BindingsUnique` from the distinct-key invariant.** -/
theorem bindingsUnique_of_uniq (pwm : PWM)
    (hinv : UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries) :
    AutomataBuilder.OverlapProductsSpecs.BindingsUnique pwm := by
  intro k v v' h1 h2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h2
  have hij : i = j := hinv i j (k, v) (k, v') hi hj (mpBEq_self k)
  subst hij
  rw [hi] at hj
  exact (Prod.mk.inj (Option.some.inj hj)).2

/-! ## §7 `StatesClosed` with the pipeline's invariant as the only map hypothesis -/

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev STMap := automata.tape_overlaps.MultiTapeStatesMap

/-- **`StatesClosed` from the binding, the prefix residues, and the insert invariant.**

`OverlapProductsSpecs.statesClosed_of_binding` asks for `KeyUnique` and `BindingsUnique`; §6
derives both from `UniqBEq mpBEq` (the invariant `pwmap_insert_uniq`/`freeze_uniq`/
`to_unfrozen_uniq` preserve along the pipeline), so this is that theorem with the two map facts
replaced by the one invariant the run actually maintains. -/
theorem statesClosed_of_uniq {w : TO} {ast : MTSSet} {pw : WriteMap} {tn : Std.U16}
    (fsm : TOFSM) (r : TO) (wmap : STMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM) (to0 : TO)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to0 rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val)
    (hcov : AutomataBuilder.OverlapKeyAssemblySpecs.RelevantCovers tof0 pwm)
    (huq : UniqBEq mpBEq pwm.prod_to_state_map.prod_to_state_map.entries)
    (hsat : AutomataBuilder.OverlapKeyAssemblySpecs.InitProductsSatisfiable tof0)
    (p : MTP)
    (hb : (p, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries)
    (hast : ∀ x : MTState, x ∈ ast.elems ↔
      (x.tape_no = tn ∧ ∃ v, (x, v) ∈ w.overlaps.entries)) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw :=
  AutomataBuilder.OverlapProductsSpecs.statesClosed_of_binding fsm r wmap tof0 rels pwm
    hcreate hmerge hwl hacc hcov (keyUnique_of_uniq pwm huq) (bindingsUnique_of_uniq pwm huq)
    hsat p hb hast

end AutomataBuilder.ProductToStateMapUniqSpecs
