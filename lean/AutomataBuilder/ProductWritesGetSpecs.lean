/-
**`ProductWritesMap::get` answers a key it was given** — the container half of `WritesIn`.

Session 101 closed the *trie* side of the endpoints' residue (`hrw`, i.e.
`ComboStepTotalSpecs.MatchingWritesCovered`), leaving one premise: for every product in a concrete
list, `MatchingWritesContentsSpecs.WritesIn pwm pw p`, i.e.

    ∃ w, ProductWritesMap.get pwm p = .Ok (some w) ∧ (every binding of `w` is a binding of `pw`).

The value half is the analysis' semantic fact.  The *container* half is "the map answers a key that
was inserted into it", and that is what this module supplies:

| item | content |
|---|---|
| `get_eq_lookupEq` | `get` is the pure scan `IndexMapSpecs.lookupEq mpBEq` over the binding list |
| `lookupEq_eq_some_of_mem_uniq` | **the unique class binding is answered**: `(k,v) ∈ es`, no two bindings are `mpBEq`-equal, `mpBEq q k = true` ⟹ `lookupEq mpBEq q es = some v` |
| `get_eq_some_of_mem_uniq` | the same, read through `get` |
| `lookupEq_eq_lookupBy` | `lookupEq` and `MapSpecs.lookupBy` agree (`mpBEq` is symmetric), so `get`'s answer is the `lookupBy`-table `ProductToStateMapContentsSpecs` characterizes |
| `entryInsert_mem_self` | `entryInsert` keeps the binding it inserts |
| `ptsm_insert_mem_entries` | a successful `ProductToStateMap::insert` leaves `(product, w)` in the binding list |
| `insert_ok_ptsm` | an `Ok` `ProductWritesMap::insert` is a `ProductToStateMap::insert` on its map component |
| `get_of_insert` | **a successful insert is answered** (with `UniqBEq` on the result, which the run maintains: `pwmap_insert_uniq`) |
| `get_of_insert_lookupEq` | the same, with the answer *named*: the product's table after the insert is `insertBy eqU16 tn cs` of its old table |

Why `UniqBEq` is not an extra burden: it is exactly the invariant
`ProductToStateMapUniqSpecs.pwmap_insert_uniq` preserves along the pipeline (from `ProductWritesMap.
new`/`uniq_nil`), and it is what `keyUnique_of_uniq`/`bindingsUnique_of_uniq` already consume.

The scan returns the *first* comparison-true binding, so without uniqueness the answer can be
another binding of the same class (session 101's finding 5); with it, the scan's first hit is the
only hit of the class, hence the class of the query, hence the inserted pair.
-/
import AutomataBuilder.ProductToStateMapContentsSpecs
import AutomataBuilder.ProductWritesCongrSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesGetSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PWE := automata.product_writes_map.ProductWritesError

open AutomataBuilder.ResultLaws
open AutomataBuilder.IndexMapSpecs (lookupEq)
open AutomataBuilder.MapSpecs (lookupBy insertBy eqU16)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (mpBEq_symm mpBEq_trans UniqBEq entryInsert)

/-- The `indexmap` scan's comparison: `Equivalent::Blanket` over `MultiTapeProduct`'s `Eq` (the
same instance `ProductWritesMap::get` passes to `IndexMap::get`). -/
abbrev BlanketInst : equivalent.Equivalent MTP MTP :=
  equivalent.Equivalent.Blanket automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeProduct)

/-! ## §1 `get` is the pure scan

`ProductWritesMap::get` is `ProductToStateMap::get` on the map component, which is
`IndexMap::get`, which is `_getGo` with the blanket instance.  `IndexMapSpecs.indexmap_getGo_eq`
turns `_getGo` into `lookupEq` for any `Bool`-valued comparison; the blanket instance's comparison is
`mpBEq` (`ProductToStateMapUniqSpecs.mtpEq_eq`, after the identity borrow). -/

/-- The blanket comparison answers `mpBEq`. -/
theorem blanket_equivalent_eq (q k : MTP) :
    BlanketInst.equivalent q k = Result.ok (mpBEq q k) := by
  simp only [BlanketInst, equivalent.Equivalent.Blanket.equivalent,
    core.borrow.Borrow.Blanket.borrow, Aeneas.Std.bind_ok]
  exact AutomataBuilder.ProductToStateMapUniqSpecs.mtpEq_eq q k

/-- **`ProductToStateMap::get` is the pure scan `lookupEq mpBEq`.** -/
theorem ptsm_get_eq_lookupEq (self : P2S) (p : MTP) :
    automata.product_writes_map.ProductToStateMap.get self p
      = Result.ok (lookupEq mpBEq p self.prod_to_state_map.entries) := by
  rw [show automata.product_writes_map.ProductToStateMap.get self p
      = indexmap.map.IndexMap._getGo BlanketInst p self.prod_to_state_map.entries from rfl]
  exact AutomataBuilder.IndexMapSpecs.indexmap_getGo_eq BlanketInst mpBEq
    blanket_equivalent_eq p self.prod_to_state_map.entries

/-- **`ProductWritesMap::get` is the pure scan `lookupEq mpBEq`** over its binding list. -/
theorem get_eq_lookupEq (self : PWM) (p : MTP) :
    automata.product_writes_map.ProductWritesMap.get self p
      = Result.ok (lookupEq mpBEq p self.prod_to_state_map.prod_to_state_map.entries) :=
  ptsm_get_eq_lookupEq self.prod_to_state_map p

/-! ## §2 The scan answers the unique class binding -/

/-- **The scan answers the class's binding.**  If `(k, v)` is a binding, `q`'s class is `k`'s, and
no two bindings are `bEq`-equal, then the scan's first comparison-true binding is *this* one (an
earlier `bEq q ·`-true binding `k'` would satisfy `bEq k' k = true` by symmetry and transitivity,
hence be at `k`'s position by the invariant). -/
theorem lookupEq_eq_some_of_mem_uniq {K V : Type _} (bEq : K → K → Bool)
    (hsymm : ∀ a b : K, bEq a b = bEq b a)
    (htrans : ∀ a b c : K, bEq a b = true → bEq b c = true → bEq a c = true) :
    ∀ (es : List (K × V)) (q k : K) (v : V), (k, v) ∈ es →
      (∀ (i j : Nat) (a b : K × V), es[i]? = some a → es[j]? = some b →
        bEq a.1 b.1 = true → i = j) →
      bEq q k = true → lookupEq bEq q es = some v := by
  intro es
  induction es with
  | nil =>
    intro q k v hmem _ _
    exact absurd hmem (List.not_mem_nil)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro q k v hmem huniq hqk
    have huniq' : ∀ (i j : Nat) (a b : K × V), rest[i]? = some a → rest[j]? = some b →
        bEq a.1 b.1 = true → i = j := by
      intro i j a b hi hj hb
      exact Nat.succ.inj (huniq (i + 1) (j + 1) a b (by simp [hi]) (by simp [hj]) hb)
    simp only [lookupEq]
    split
    · rename_i hb'
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨-, h2⟩ := Prod.mk.inj heq
        rw [h2]
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrest
        have hkk' : bEq k' k = true :=
          htrans k' q k (by rw [hsymm k' q]; exact hb') hqk
        have hcontra : (0 : Nat) = j + 1 :=
          huniq 0 (j + 1) (k', v') (k, v) rfl (by simpa using hj) hkk'
        exact absurd hcontra (by omega)
    · rename_i hb'
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨h1, -⟩ := Prod.mk.inj heq
        rw [h1] at hqk
        exact absurd hqk hb'
      · exact ih q k v hrest huniq' hqk

/-- **`get` answers the unique class binding** — the container half of `WritesIn`, at one map. -/
theorem get_eq_some_of_mem_uniq (self : PWM) (p k : MTP) (w : WriteMap)
    (hmem : (k, w) ∈ self.prod_to_state_map.prod_to_state_map.entries)
    (huniq : UniqBEq mpBEq self.prod_to_state_map.prod_to_state_map.entries)
    (hcls : mpBEq p k = true) :
    automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w) := by
  rw [get_eq_lookupEq]
  exact congrArg Result.ok
    (lookupEq_eq_some_of_mem_uniq mpBEq mpBEq_symm (fun a b c h1 h2 => mpBEq_trans h1 h2)
      _ p k w hmem huniq hcls)


/-! ## §2b *Present* classes — the key-side half, and its preservation

`WritesIn` asks for `get pwm p = .Ok (some w)`.  The scan answers the unique class binding (§2), so
what a caller has to supply is that one of the map's bindings *is of `p`'s class*:

    KeyPresent epw p  :=  ∃ k w, (k, w) ∈ epw's bindings ∧ mpBEq p k = true

This is preserved by every insert (`entryInsert` replaces at one class and appends, and the `Frozen`
branch returns the map unchanged), which is what a loop over inserts needs. -/

/-- **A product is present** in a binding list when one of its bindings is of its `mpBEq`-class. -/
def KeyPresentOn (es : List (MTP × WriteMap)) (p : MTP) : Prop :=
  ∃ k w, (k, w) ∈ es ∧ mpBEq p k = true

/-- **A product is present** in a map when one of its bindings is of its `mpBEq`-class. -/
def KeyPresent (epw : PWM) (p : MTP) : Prop :=
  KeyPresentOn epw.prod_to_state_map.prod_to_state_map.entries p

theorem keyPresent_of_mem {es : List (MTP × WriteMap)} {k : MTP} {w : WriteMap} {p : MTP}
    (hmem : (k, w) ∈ es) (hcls : mpBEq p k = true) : KeyPresentOn es p :=
  ⟨k, w, hmem, hcls⟩

/-- **`get` answers a present product**, given the map's distinct-key invariant. -/
theorem get_eq_some_of_keyPresent (self : PWM) (p : MTP)
    (huniq : UniqBEq mpBEq self.prod_to_state_map.prod_to_state_map.entries)
    (hk : KeyPresent self p) :
    ∃ w : WriteMap, automata.product_writes_map.ProductWritesMap.get self p
      = Result.ok (some w) := by
  obtain ⟨k, w, hmem, hcls⟩ := hk
  exact ⟨w, get_eq_some_of_mem_uniq self p k w hmem huniq hcls⟩

/-- **`entryInsert` keeps every present class**: it replaces the binding at one class (whose key is
the query, hence `mpBEq`-equal to the replaced key, hence to anything the replaced key was equal to
by symmetry and transitivity) and appends at a vacant one. -/
theorem keyPresent_entryInsert {p k : MTP} {V : WriteMap} {es : List (MTP × WriteMap)}
    (h : KeyPresentOn es p) : KeyPresentOn (entryInsert mpBEq k V es) p := by
  induction es with
  | nil =>
    obtain ⟨kw, w, hmem, -⟩ := h
    exact absurd hmem (List.not_mem_nil)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨kw, w, hmem, hcls⟩ := h
    cases hh : mpBEq k k' with
    | true =>
      -- the hit: the head is replaced by `(k, V)`, the tail is untouched
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨k, V, ?_, mpBEq_trans hcls (by rw [mpBEq_symm]; exact hh)⟩
        simp only [entryInsert, hh]
        exact List.mem_cons_self
      · exact ⟨kw, w, by simp only [entryInsert, hh]; exact List.mem_cons_of_mem _ hrest, hcls⟩
    | false =>
      -- the miss: the head survives, the tail is an `entryInsert`
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact ⟨k', v', by simp only [entryInsert, hh]; exact List.mem_cons_self,
          by rw [← h1]; exact hcls⟩
      · obtain ⟨kw', w', hmem', hcls'⟩ := ih ⟨kw, w, hrest, hcls⟩
        exact ⟨kw', w', by simp only [entryInsert, hh]; exact List.mem_cons_of_mem _ hmem',
          hcls'⟩

/-- **`ProductToStateMap::insert` keeps every present class** (both branches write `entryInsert`'s
list). -/
theorem keyPresent_ptsm_insert (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self')) :
    ∀ p : MTP, KeyPresentOn self.prod_to_state_map.entries p →
      KeyPresentOn self'.prod_to_state_map.entries p := by
  cases r with
  | Ok u =>
    rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents self product tn cs
      self' h]
    exact fun p hp => keyPresent_entryInsert hp
  | Err e =>
    obtain ⟨W, hent, -⟩ :=
      AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents_err self product tn cs
        e self' h
    rw [hent]
    exact fun p hp => keyPresent_entryInsert hp

/-- **`ProductWritesMap::insert` keeps every present class** — `Frozen` returns the map unchanged
and every other branch is the `ProductToStateMap::insert` above. -/
theorem keyPresent_pwmap_insert (self : PWM) (product : MTP) (w : MTS)
    (r : core.result.Result Unit PWE) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert self product w
      = Result.ok (r, self')) :
    ∀ p : MTP, KeyPresent self p → KeyPresent self' p := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    obtain ⟨-, hself⟩ := Prod.mk.inj (Result.ok_injective hh)
    intro p hp
    rw [← hself]
    exact hp
  · obtain ⟨p1, hptsm, hh⟩ := bind_eq_ok hh
    obtain ⟨r1, ptsm'⟩ := p1
    simp only [Aeneas.Std.uncurry] at hh
    obtain ⟨-, hself⟩ := Prod.mk.inj (Result.ok_injective hh)
    intro p hp
    rw [← hself]
    exact keyPresent_ptsm_insert self.prod_to_state_map product w.tape_no w.tape_cell_state
      r1 ptsm' hptsm p hp

/-! ## §3 `lookupEq` is the `lookupBy` table

`MapSpecs.lookupBy` compares the *stored* key first and `lookupEq` the *query* first; `mpBEq` is
symmetric, so the two agree.  That is what connects §2's answer to the table lemmas
`ProductToStateMapContentsSpecs` states about `lookupBy`. -/

theorem lookupEq_eq_lookupBy {K V : Type _} (bEq : K → K → Bool)
    (hsymm : ∀ a b : K, bEq a b = bEq b a) (q : K) :
    ∀ es : List (K × V), lookupEq bEq q es = lookupBy bEq q es := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    rw [show lookupEq bEq q ((k', v') :: rest)
        = (if bEq q k' then some v' else lookupEq bEq q rest) from rfl,
      show lookupBy bEq q ((k', v') :: rest)
        = (if bEq k' q then some v' else lookupBy bEq q rest) from rfl,
      hsymm q k', ih]

/-! ## §4 The insert side -/

/-- `entryInsert` keeps the binding it inserts (it replaces at the class's position, or appends). -/
theorem entryInsert_mem_self (bEq : MTP → MTP → Bool) (k : MTP) (v : WriteMap) :
    ∀ es, (k, v) ∈ AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert bEq k v es := by
  intro es
  induction es with
  | nil => simp [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert]
    split
    · simp
    · simp only [List.mem_cons]
      exact Or.inr ih

/-- **A successful `ProductToStateMap::insert` leaves the product in the binding list** (the value
is the product's old table with `(tn, cs)` inserted; `ptsm_insert_contents` names it, and
`entryInsert` keeps what it inserts). -/
theorem ptsm_insert_mem_entries (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self')) :
    ∃ w : WriteMap, (product, w) ∈ self'.prod_to_state_map.entries := by
  rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents self product tn cs
    self' h]
  exact ⟨_, entryInsert_mem_self mpBEq product _ _⟩

/-- `get` only reads the map component of the record. -/
theorem get_of_ptsm_eq {self₁ self₂ : PWM}
    (h : self₁.prod_to_state_map = self₂.prod_to_state_map) (p : MTP) :
    automata.product_writes_map.ProductWritesMap.get self₁ p
      = automata.product_writes_map.ProductWritesMap.get self₂ p := by
  obtain ⟨m₁, f₁⟩ := self₁
  obtain ⟨m₂, f₂⟩ := self₂
  simp only at h
  subst h
  rfl

/-- **An `Ok` `ProductWritesMap::insert` is a `ProductToStateMap::insert` on its map component**
(the frozen branch can only return `.Err`; `insert` is `_insert` at the state's two fields). -/
theorem insert_ok_ptsm (self : PWM) (product : MTP) (w : MTS) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert self product w
      = Result.ok (core.result.Result.Ok (), self')) :
    ∃ self₂ : P2S, automata.product_writes_map.ProductToStateMap.insert
        self.prod_to_state_map product w.tape_no w.tape_cell_state
        = Result.ok (core.result.Result.Ok (), self₂) ∧
      self'.prod_to_state_map = self₂ := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap.insert
    automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · simp at hh
  · obtain ⟨p1, hptsm, hh⟩ := bind_eq_ok hh
    obtain ⟨r1, p1'⟩ := p1
    obtain ⟨h1, hself⟩ := Prod.mk.inj (Result.ok_injective hh)
    rw [h1] at hptsm
    refine ⟨p1', hptsm, ?_⟩
    rw [← hself]

/-- **A successful insert is answered.**  With the map's distinct-key invariant on the *result*
(which `pwmap_insert_uniq` maintains from the empty map's `uniq_nil`), `get` answers the inserted
product with some table. -/
theorem get_of_insert (self : PWM) (product : MTP) (w : MTS) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert self product w
      = Result.ok (core.result.Result.Ok (), self'))
    (huniq : UniqBEq mpBEq self'.prod_to_state_map.prod_to_state_map.entries) :
    ∃ w' : WriteMap, automata.product_writes_map.ProductWritesMap.get self' product
      = Result.ok (some w') := by
  obtain ⟨self₂, hptsm, hmap⟩ := insert_ok_ptsm self product w self' h
  obtain ⟨wb, hmem⟩ := ptsm_insert_mem_entries self.prod_to_state_map product w.tape_no
    w.tape_cell_state self₂ hptsm
  rw [hmap] at huniq
  refine ⟨wb, ?_⟩
  rw [get_of_ptsm_eq (self₁ := self')
    (self₂ := { prod_to_state_map := self₂, frozen := self'.frozen }) (by simpa using hmap)]
  exact get_eq_some_of_mem_uniq { prod_to_state_map := self₂, frozen := self'.frozen } product
    product wb hmem huniq (mpBEq_self product)

/-- **The insert's answer, named**: after a successful insert of `w` at `product`, `get` answers
`product`'s table with that pair inserted — the form the value half of `WritesIn` consumes (it is a
`lookupBy` statement, read through `lookupEq_eq_lookupBy`). -/
theorem get_of_insert_lookupEq (self : PWM) (product : MTP) (w : MTS) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert self product w
      = Result.ok (core.result.Result.Ok (), self')) :
    automata.product_writes_map.ProductWritesMap.get self' product
      = Result.ok (some { entries := (insertBy eqU16 w.tape_no w.tape_cell_state
          (match AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
              self.prod_to_state_map.prod_to_state_map.entries with
           | none => []
           | some p => p.1.entries)).2 }) := by
  obtain ⟨self₂, hptsm, hmap⟩ := insert_ok_ptsm self product w self' h
  have hl := AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_lookup
    self.prod_to_state_map product w.tape_no w.tape_cell_state self₂ hptsm
  rw [get_of_ptsm_eq (self₁ := self')
    (self₂ := { prod_to_state_map := self₂, frozen := self'.frozen }) (by simpa using hmap),
    get_eq_lookupEq, lookupEq_eq_lookupBy mpBEq mpBEq_symm]
  exact congrArg Result.ok hl

end

end AutomataBuilder.ProductWritesGetSpecs
