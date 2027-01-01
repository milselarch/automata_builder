/-
The **contents** of `ProductToStateMap::insert` — the first half of the trie coherence
(handover `claim2_session87`, gap 1).

`ptsm_insert_uniq` (`ProductToStateMapUniqSpecs`) says an insert keeps one binding per `mpBEq`
class; that is a fact about the map's *keys*.  What the write-table residue
(`BuildTransitionsStepFactsSpecs.WriteTableAgrees`) needs is a fact about the stored *values*: an
insert of one `(tape_no, cell_state)` at a product leaves every other binding of the products map
alone and, at the product's own binding, gives the write map that was stored there (or the empty
map, when the product is new) **with that one `(u16, u32)` added** — nothing else ever enters a
write map.

The statement is the map-of-map analogue of `BTreeEntrySpecs.multiTapeStatesMap_insert_eq`: the
composite `IndexMap::entry` + `Entry::or_default` + `BTreeMap::insert`, read as `entryInsert`
(`ProductToStateMapUniqSpecs` §2, the binding-level form of the entry insert) with the value
`insertBy`-updated.

| item | content |
|---|---|
| `entryGo_eq_vacant` / `entryGo_eq_occupied` | the indexmap entry scan is `BTreeEntrySpecs.entryIndexBy` (`some (v, j)` = value `v` at position `j`) |
| `orDefault_vacant` / `orDefault_occupied` | `Entry::or_default` returns the empty map / the stored value |
| `ptsm_insert_contents` | the binding list after a *successful* insert |
| `ptsm_insert_lookup` / `…_fresh` | the product's table, read through `lookupBy` (a fresh product's is `[(tn, cs)]`) |
| `lookupBy_congr` / `lookupBy_entryInsert_other` / `ptsm_insert_class_self` / `…_class_other` / `…_class_mem` | §5: the fold's step — what one insert does to *one* product's table |
| `ptsm_insert_contents_err` / `ptsm_insert_err_occupied` | §5/§6: the conflict branch (the table is written back unchanged, and its entry must have been occupied) |
| `ptsm_insert_lookup_nonempty` | §6: a non-empty table stays non-empty (the fold's presence step) |

§4 is what a caller consumes: `ptsm_insert_lookup_fresh` is the `pw.entries = [(tn, cs)]`
hypothesis of `WriteTableSingletonSpecs.writeTableAgrees_of_singleton`, which is the
`WriteTableAgrees` residue at such a binding.  What is still missing between the two is the *fold*
over `reverse_state_eq_map`'s inserts (each product inserted once, with its own automaton output
state) and the model-side instantiation `P.writes = [(tn.val, cs.val)]`.

Only the successful branch (`.Ok ()`) is stated: a caller's fold of inserts that all succeed is
what builds the map, and the conflict branch (`ConflictingOutput`) returns the *unchanged* binding
list with an `.Err`, so it contributes nothing to contents anyway.
-/
import AutomataBuilder.ProductToStateMapUniqSpecs
import AutomataBuilder.BTreeEntrySpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ResultLaws
open AutomataBuilder.MTProductOrdSpecs
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy)

namespace AutomataBuilder.ProductToStateMapContentsSpecs

open indexmap.map.core.entry

abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PWE := automata.product_writes_map.ProductWritesError

/-! ## §1 The entry scan, indexed

`ProductToStateMapUniqSpecs.entryGo` is the scan `IndexMap::_entryOfGo` computes.  Its *value* is
`entryIndexBy`'s (`BTreeEntrySpecs` §2): the stored value at the key's first occurrence, and its
position there.  The two scans walk the same list with the same boolean equality, so this is a
direct induction. -/

/-- One step of `entryIndexBy` (definitional). -/
theorem entryIndexBy_cons {K V : Type _} (eq : K → K → Bool) (k : K) (k' : K) (v' : V)
    (rest : List (K × V)) :
    entryIndexBy eq k ((k', v') :: rest)
      = (if eq k k' then some (v', 0)
         else Option.map (fun p => (p.1, p.2 + 1)) (entryIndexBy eq k rest)) := rfl

/-- One step of the entry scan (definitional). -/
theorem entryGo_cons (bEq : MTP → MTP → Bool) (k k' : MTP) (v' : WriteMap)
    (all rest : List (MTP × WriteMap)) (i : Nat) :
    AutomataBuilder.ProductToStateMapUniqSpecs.entryGo bEq k all ((k', v') :: rest) i
      = (if bEq k k' then Entry.Occupied ⟨k, v', all, i⟩
         else AutomataBuilder.ProductToStateMapUniqSpecs.entryGo bEq k all rest (i + 1)) := rfl

/-- **A `none` entry scan means the entry is vacant.** -/
theorem entryGo_eq_vacant (k : MTP) :
    ∀ (es all : List (MTP × WriteMap)) (i : Nat),
      entryIndexBy mpBEq k es = none →
      AutomataBuilder.ProductToStateMapUniqSpecs.entryGo mpBEq k all es i
        = Entry.Vacant ⟨k, all⟩ := by
  intro es
  induction es with
  | nil => intro all i _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro all i hk
    by_cases h : mpBEq k k' = true
    · rw [entryIndexBy_cons, ite_eq_left h] at hk
      cases hk
    · rw [entryIndexBy_cons, ite_eq_right h] at hk
      rw [entryGo_cons, ite_eq_right h]
      refine ih all (i + 1) ?_
      cases hr : entryIndexBy mpBEq k rest with
      | none => rfl
      | some p => exact absurd hk (by rw [hr]; simp)

/-- **A successful entry scan means the entry is occupied, at the reported value and position.** -/
theorem entryGo_eq_occupied (k : MTP) :
    ∀ (es all : List (MTP × WriteMap)) (i : Nat) {v : WriteMap} {j : Nat},
      entryIndexBy mpBEq k es = some (v, j) →
      AutomataBuilder.ProductToStateMapUniqSpecs.entryGo mpBEq k all es i
        = Entry.Occupied ⟨k, v, all, i + j⟩ := by
  intro es
  induction es with
  | nil => intro all i v j hk; simp [entryIndexBy] at hk
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro all i v j hk
    by_cases h : mpBEq k k' = true
    · rw [entryIndexBy_cons, ite_eq_left h] at hk
      obtain ⟨rfl, rfl⟩ := Option.some.inj hk
      rw [entryGo_cons, ite_eq_left h]
      rfl
    · rw [entryIndexBy_cons, ite_eq_right h] at hk
      rw [entryGo_cons, ite_eq_right h]
      cases hr : entryIndexBy mpBEq k rest with
      | none => exact absurd hk (by rw [hr]; simp)
      | some p =>
        obtain ⟨w, j'⟩ := p
        rw [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        rw [ih all (i + 1) hr]
        rw [show (i + 1) + j' = i + (j' + 1) from by omega]

/-! ## §2 `Entry::or_default`'s value

`or_default` on a vacant entry returns the `Default` value (`BTreeMap::new`, i.e. no bindings) and
on an occupied one the stored value.  `ProductToStateMapUniqSpecs.orDefault_back_eq` records what
the *write-back* does; these are the two value facts. -/

/-- **`Entry::or_default` on a vacant entry returns the empty write map.** -/
theorem orDefault_vacant {k : MTP} {all : List (MTP × WriteMap)} {wm : WriteMap}
    {odb : WriteMap → indexmap.map.core.entry.Entry MTP WriteMap}
    (hod : indexmap.map.core.entry.Entry.or_default
        (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault Std.U16 Std.U32)
        (Entry.Vacant ⟨k, all⟩) = Result.ok (wm, odb)) :
    wm.entries = [] := by
  obtain ⟨dv, hd, hw⟩ := bind_eq_ok (α := WriteMap)
    (β := WriteMap × (WriteMap → indexmap.map.core.entry.Entry MTP WriteMap)) hod
  have hdef :
      (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault Std.U16
        Std.U32).default = Result.ok ({ entries := [] } : WriteMap) := rfl
  rw [hdef] at hd
  have hdv : dv = ({ entries := [] } : WriteMap) := (Result.ok_injective hd).symm
  have hwm : dv = wm := (Prod.mk.inj (Result.ok_injective hw)).1
  rw [← hwm, hdv]

/-- **`Entry::or_default` on an occupied entry returns the stored value.** -/
theorem orDefault_occupied {k : MTP} {v : WriteMap} {all : List (MTP × WriteMap)} {idx : Nat}
    {wm : WriteMap} {odb : WriteMap → indexmap.map.core.entry.Entry MTP WriteMap}
    (hod : indexmap.map.core.entry.Entry.or_default
        (alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault Std.U16 Std.U32)
        (Entry.Occupied ⟨k, v, all, idx⟩) = Result.ok (wm, odb)) :
    wm = v := by
  have h' : Result.ok (v, fun v' => Entry.Occupied ⟨k, v', all.set idx (k, v'), idx⟩)
      = Result.ok (wm, odb) := hod
  exact (Prod.mk.inj (Result.ok_injective h')).1.symm

/-! ## §3 The contents of one successful insert -/

/-- **What one `ProductToStateMap::insert` does to the binding list.**

A successful insert of `(tn, cs)` at `product` replaces the product's binding by the same key
carrying its old write map (the empty one if the product is new) with `(tn, cs)` added, and leaves
the order and the other bindings alone — which is exactly `entryInsert mpBEq product w` for that
`w`.  Note that the write map is only ever *extended*: the tapes a product does not write are
absent from its table, which is why `WriteTableAgrees` is an `Option`-level agreement rather than
totality. -/
theorem ptsm_insert_contents (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self')) :
    self'.prod_to_state_map.entries
      = AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert mpBEq product
          { entries := (insertBy eqU16 tn cs
              (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
               | none => []
               | some p => p.1.entries)).2 }
          self.prod_to_state_map.entries := by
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
      (eb (odb V)).entries = AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert mpBEq
        product V self.prod_to_state_map.entries := by
    intro V
    exact AutomataBuilder.ProductToStateMapUniqSpecs.entry_back_eq (hh := _) (bh := _)
      (defInst := _) (m := _) (k := product) (e := e) (eb := eb) (wm := wm) (odb := odb)
      hent hod V
  -- the entry scan is `entryIndexBy`, so the entry is one of the two shapes
  have he : e = AutomataBuilder.ProductToStateMapUniqSpecs.entryGo mpBEq product
      self.prod_to_state_map.entries self.prod_to_state_map.entries 0 := by
    have hgo : indexmap.map.IndexMap._entryOfGo
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
          self.prod_to_state_map.entries self.prod_to_state_map.entries 0
        = Result.ok (AutomataBuilder.ProductToStateMapUniqSpecs.entryGo mpBEq product
            self.prod_to_state_map.entries self.prod_to_state_map.entries 0) :=
      AutomataBuilder.ProductToStateMapUniqSpecs.entryOfGo_eq _ mpBEq
        (fun a b => AutomataBuilder.OverlapProductsSpecs.mtp_eq_eq a b) product
          self.prod_to_state_map.entries self.prod_to_state_map.entries 0
    have hh' : Aeneas.Std.bind
        (indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries)
        (fun e => Result.ok (e, indexmap.map.IndexMap._entryBack))
        = Result.ok (e, eb) := hent
    rw [show indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries
          = Result.ok (AutomataBuilder.ProductToStateMapUniqSpecs.entryGo mpBEq product
              self.prod_to_state_map.entries self.prod_to_state_map.entries 0) from hgo,
      Aeneas.Std.bind_ok] at hh'
    exact (Prod.mk.inj (Result.ok_injective hh')).1.symm
  -- the write map `or_default` returned is the stored one, or the empty map
  have hwmv : wm.entries
      = (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
         | none => []
         | some p => p.1.entries) := by
    cases hk : entryIndexBy mpBEq product self.prod_to_state_map.entries with
    | none =>
      rw [he, entryGo_eq_vacant product _ _ 0 hk] at hod
      exact orDefault_vacant hod
    | some p =>
      obtain ⟨w, j⟩ := p
      rw [he, entryGo_eq_occupied product _ _ 0 hk] at hod
      show wm.entries = w.entries
      rw [orDefault_occupied hod]
  split at hh
  · -- the conflict branch answers `.Err`, which the hypothesis excludes
    obtain ⟨ep, hidx, hh⟩ := bind_eq_ok hh
    obtain ⟨s, hga, hh⟩ := bind_eq_ok hh
    obtain ⟨s1, hsc, hh⟩ := bind_eq_ok hh
    obtain ⟨s2, hga2, hh⟩ := bind_eq_ok hh
    obtain ⟨s3, hsc2, hh⟩ := bind_eq_ok hh
    obtain ⟨y, harr, hh⟩ := bind_eq_ok hh
    have h1 := (Prod.mk.inj (Result.ok_injective hh)).1
    cases h1
  · -- the inserting branch: the write map gains `(tn, cs)`, the bindings get `entryInsert`
    obtain ⟨p3, hbi, hh⟩ := bind_eq_ok hh
    obtain ⟨o3, w1⟩ := p3
    obtain ⟨p4, hhi, hh⟩ := bind_eq_ok hh
    obtain ⟨o4, hm⟩ := p4
    have hp := Result.ok_injective hh
    have h2 : ({ prod_to_state_map := eb (odb w1), products := hm } : P2S) = self' :=
      (Prod.mk.inj hp).2
    subst h2
    have hw1 : w1 = { entries := (insertBy eqU16 tn cs wm.entries).2 } := by
      rw [btree_insert_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
        AutomataBuilder.ContainersAeneas.totalOrd_u16 eqU16 cmpEq_u16 wm tn cs] at hbi
      simpa using (Prod.mk.inj (Result.ok_injective hbi)).2.symm
    rw [key w1, hw1, hwmv]

/-! ## §4 Looking the product up: the binding's write map

`ptsm_insert_contents` is a statement about the binding *list*; a caller reads the product's table
with `lookupBy mpBEq product`.  §4 records that the two agree: the product's binding after the
insert holds exactly the write map the entry insert wrote, and for a fresh product that is the
singleton `[(tn, cs)]` — the hypothesis `WriteTableSingletonSpecs.writeTableAgrees_of_singleton`
wants. -/

/-- **A `lookupBy` at the inserted key reports the inserted value.** -/
theorem lookupBy_entryInsert_self (k : MTP) (w : WriteMap) :
    ∀ es : List (MTP × WriteMap),
      lookupBy mpBEq k
        (AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert mpBEq k w es) = some w := by
  intro es
  induction es with
  | nil =>
    rw [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert, lookupBy,
      ite_eq_left ((AutomataBuilder.ProductToStateMapUniqSpecs.mpBEq_iff_prodKey k k).mpr rfl)]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert]
    by_cases h : mpBEq k k' = true
    · rw [ite_eq_left h, lookupBy,
        ite_eq_left ((AutomataBuilder.ProductToStateMapUniqSpecs.mpBEq_iff_prodKey k k).mpr rfl)]
    · have h' : mpBEq k k' = false := by
        cases hv : mpBEq k k' with
        | false => rfl
        | true => exact absurd hv h
      have hsymm : mpBEq k' k = false := by
        rw [AutomataBuilder.ProductToStateMapUniqSpecs.mpBEq_symm, h']
      rw [ite_eq_right (by rw [h']; simp), lookupBy, ite_eq_right (by rw [hsymm]; simp), ih]

/-- **The product's write map after a successful insert**: the entry insert's value, read through
`lookupBy`. -/
theorem ptsm_insert_lookup (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self')) :
    lookupBy mpBEq product self'.prod_to_state_map.entries
      = some { entries := (insertBy eqU16 tn cs
          (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
           | none => []
           | some p => p.1.entries)).2 } := by
  rw [ptsm_insert_contents self product tn cs self' h]
  exact lookupBy_entryInsert_self product _ _

/-- **A fresh product's write map is the singleton `[(tn, cs)]`** — what one insert of a product
the map has never seen leaves behind, and the shape every `ProductWritesMap` binding has in the
trie that `reverse_state_eq_map` builds (each product is inserted once, with its own automaton
output state). -/
theorem ptsm_insert_lookup_fresh (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Ok (), self'))
    (hfresh : entryIndexBy mpBEq product self.prod_to_state_map.entries = none) :
    lookupBy mpBEq product self'.prod_to_state_map.entries = some { entries := [(tn, cs)] } := by
  rw [ptsm_insert_lookup self product tn cs self' h, hfresh]
  rfl

/-! ## §5 Reading a table by its `mpBEq`-class, and what an insert does to *one* product

The fold that builds the trie (`reverse_state_eq_map`) asks a question §3/§4 do not answer: what
does one insert do to the table of a product **other** than the inserted one, and does it ever
*drop* a pair?  Both halves are here, at the level `ptsm_insert_contents` composes with:

* `lookupBy_congr` — `lookupBy mpBEq` sees a key only through its `mpBEq`-class (so a product and
  an `mpBEq`-equal one read the same table; `entryInsert` replaces by class, too);
* `lookupBy_entryInsert_other` — an insert at another class is invisible;
* `insertBy_subset` / `insertBy_mem_self` — `insertBy` adds the pair and keeps a copy of it, so a
  pair already in the table survives every later insert of the same pair;
* `ptsm_insert_contents_err` — the conflict branch's binding list (the old table, re-keyed);
* `ptsm_insert_class_self` / `ptsm_insert_class_other` — the two class cases as one statement
  about `lookupBy`, which is what the loop induction folds.
-/

open AutomataBuilder.ProductToStateMapUniqSpecs

/-! ### §5.1 The two scans agree on the *value*, at class level

`entryIndexBy` compares `bEq k k'` and `lookupBy` compares `bEq k' k`: with a symmetric `bEq` they
report the same stored value (the *position* differs, which is why §1 states them separately). -/

/-- **The value an `entryIndexBy` scan reports is the value `lookupBy` reports.** -/
theorem lookupBy_eq_of_entryIndexBy (k : MTP) :
    ∀ {es : List (MTP × WriteMap)} {B : WriteMap} {i : Nat},
      entryIndexBy mpBEq k es = some (B, i) → lookupBy mpBEq k es = some B := by
  intro es
  induction es with
  | nil => intro B i hk; simp [entryIndexBy] at hk
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro B i hk
    rw [entryIndexBy_cons] at hk
    by_cases h : mpBEq k k' = true
    · rw [ite_eq_left h] at hk
      obtain ⟨rfl, -⟩ := Option.some.inj hk
      rw [lookupBy, ite_eq_left (by rw [mpBEq_symm]; exact h)]
    · rw [ite_eq_right h] at hk
      have h' : mpBEq k k' = false := by
        cases hv : mpBEq k k' with
        | false => rfl
        | true => exact absurd hv h
      have hk' : ¬(mpBEq k' k = true) := by rw [mpBEq_symm, h']; simp
      cases hr : entryIndexBy mpBEq k rest with
      | none => rw [hr] at hk; simp at hk
      | some q =>
        obtain ⟨B', i'⟩ := q
        rw [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, -⟩ := hk
        rw [lookupBy, ite_eq_right hk', ih hr]

/-- **A `none` `entryIndexBy` scan means the lookup finds nothing.** -/
theorem lookupBy_none_of_entryIndexBy_none (k : MTP) :
    ∀ {es : List (MTP × WriteMap)}, entryIndexBy mpBEq k es = none →
      lookupBy mpBEq k es = none := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro hk
    rw [entryIndexBy_cons] at hk
    by_cases h : mpBEq k k' = true
    · rw [ite_eq_left h] at hk
      exact absurd hk (by simp)
    · rw [ite_eq_right h] at hk
      have h' : mpBEq k k' = false := by
        cases hv : mpBEq k k' with
        | false => rfl
        | true => exact absurd hv h
      have hk' : ¬(mpBEq k' k = true) := by rw [mpBEq_symm, h']; simp
      rw [lookupBy, ite_eq_right hk']
      cases hr : entryIndexBy mpBEq k rest with
      | none => exact ih hr
      | some q => rw [hr] at hk; simp at hk

/-- **The table `insertBy` works on is the table `lookupBy` reports** — the bridge between §3's
`entryIndexBy`-shaped value and §4's `lookupBy`-shaped one. -/
theorem entryIndexBy_table_eq (k : MTP) {es : List (MTP × WriteMap)} {B : WriteMap}
    (hB : lookupBy mpBEq k es = some B) :
    (match entryIndexBy mpBEq k es with
     | none => ([] : List (Std.U16 × Std.U32))
     | some q => q.1.entries) = B.entries := by
  cases hk : entryIndexBy mpBEq k es with
  | none => rw [lookupBy_none_of_entryIndexBy_none k hk] at hB; cases hB
  | some q =>
    obtain ⟨B', i⟩ := q
    have h1 : lookupBy mpBEq k es = some B' := lookupBy_eq_of_entryIndexBy k hk
    rw [h1] at hB
    rw [(Option.some.inj hB).symm]

/-- **A `none` `lookupBy` means the entry scan finds nothing.** -/
theorem entryIndexBy_none_of_lookupBy_none (k : MTP) :
    ∀ {es : List (MTP × WriteMap)}, lookupBy mpBEq k es = none →
      entryIndexBy mpBEq k es = none := by
  intro es h
  cases hk : entryIndexBy mpBEq k es with
  | none => rfl
  | some q =>
    obtain ⟨B, i⟩ := q
    rw [lookupBy_eq_of_entryIndexBy k hk] at h
    cases h

/-- **The two scans agree on the *table* too, at `none` as well**: with any default, the
`lookupBy` value's bindings and `entryIndexBy`'s value's bindings are the same list. -/
theorem lookupBy_match_entryIndexBy (k : MTP) :
    ∀ (es : List (MTP × WriteMap)) (d : List (Std.U16 × Std.U32)),
      (match lookupBy mpBEq k es with
       | none => d
       | some B => B.entries)
        = (match entryIndexBy mpBEq k es with
           | none => d
           | some q => q.1.entries) := by
  intro es
  induction es with
  | nil => intro d; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro d
    rw [entryIndexBy_cons]
    by_cases h : mpBEq k k' = true
    · have h' : mpBEq k' k = true := by rw [mpBEq_symm]; exact h
      rw [ite_eq_left h, lookupBy, ite_eq_left h']
    · have h' : mpBEq k k' = false := by
        cases hv : mpBEq k k' with
        | false => rfl
        | true => exact absurd hv h
      have h'' : ¬(mpBEq k' k = true) := by rw [mpBEq_symm, h']; simp
      rw [ite_eq_right (by rw [h']; simp), lookupBy, ite_eq_right h'', ih]
      cases hr : entryIndexBy mpBEq k rest with
      | none => rfl
      | some q => obtain ⟨B, i⟩ := q; rfl

/-- **`lookupBy` sees a key only through its `mpBEq`-class.** -/
theorem lookupBy_congr {p q : MTP} (h : mpBEq p q = true) :
    ∀ es : List (MTP × WriteMap), lookupBy mpBEq p es = lookupBy mpBEq q es := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    have hpq : mpBEq p q = true := h
    have hqp : mpBEq q p = true := by rw [mpBEq_symm]; exact h
    have hiff : (mpBEq k' p = true) ↔ (mpBEq k' q = true) := by
      constructor
      · intro h1; exact mpBEq_trans h1 hpq
      · intro h1; exact mpBEq_trans h1 hqp
    rw [lookupBy, lookupBy]
    by_cases h1 : mpBEq k' p = true
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · have h1' : ¬(mpBEq k' q = true) := fun h2 => h1 (hiff.mpr h2)
      rw [ite_eq_right h1, ite_eq_right h1', ih]

/-! ### §5.2 An insert at another class is invisible -/

/-- **`entryInsert` at one class leaves another class's binding alone.** -/
theorem lookupBy_entryInsert_other {p q : MTP} (h : mpBEq q p = false) (w : WriteMap) :
    ∀ es : List (MTP × WriteMap),
      lookupBy mpBEq q (entryInsert mpBEq p w es) = lookupBy mpBEq q es := by
  intro es
  have hpq : ¬(mpBEq p q = true) := by rw [mpBEq_symm, h]; simp
  induction es with
  | nil =>
    rw [entryInsert]
    show (if mpBEq p q = true then some w else none) = none
    rw [ite_eq_right hpq]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    rw [entryInsert]
    by_cases hp : mpBEq p k' = true
    · -- the inserted key is replaced by one of a class `q` does not see
      have hk'q : mpBEq k' q = false := by
        cases hh : mpBEq k' q with
        | false => rfl
        | true =>
          have h1 : mpBEq p q = true := mpBEq_trans hp hh
          have h2 : mpBEq q p = true := by rw [mpBEq_symm]; exact h1
          rw [h] at h2
          exact absurd h2 (by simp)
      have hk'q' : ¬(mpBEq k' q = true) := by rw [hk'q]; simp
      rw [ite_eq_left hp, lookupBy, lookupBy, ite_eq_right hk'q', ite_eq_right hpq]
    · have hp' : mpBEq p k' = false := by
        cases hv : mpBEq p k' with
        | false => rfl
        | true => exact absurd hv hp
      have hp'' : ¬(mpBEq p k' = true) := by rw [hp']; simp
      rw [ite_eq_right hp'', lookupBy, lookupBy, ih]

/-- **`insertBy` contains the pair it inserts.** -/
theorem insertBy_mem_self {K V : Type _} (eq : K → K → Bool) (heq : ∀ a b : K, eq a b = true → a = b)
    (k : K) (v : V) :
    ∀ es : List (K × V), (k, v) ∈ (insertBy eq k v es).2 := by
  intro es
  induction es with
  | nil => rw [insertBy]; exact List.mem_cons_self
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    rw [insertBy]
    by_cases h : eq k k' = true
    · rw [ite_eq_left h, heq k k' h]
      exact List.mem_cons_self
    · rw [ite_eq_right h]
      exact List.mem_cons_of_mem _ ih

/-! ### §5.3 On the write map: `insertBy` adds the pair, and (conditionally) keeps the old ones -/

/-- **`insertBy` only adds**: every binding of the result is an old one or the inserted pair. -/
theorem insertBy_subset {K V : Type _} (eq : K → K → Bool) (heq : ∀ a b : K, eq a b = true → a = b)
    (k : K) (v : V) :
    ∀ (es : List (K × V)) (x : K × V),
      x ∈ (insertBy eq k v es).2 → x ∈ es ∨ x = (k, v) := by
  intro es
  induction es with
  | nil =>
    intro x hx
    rw [insertBy] at hx
    exact Or.inr (by simpa using hx)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro x hx
    rw [insertBy] at hx
    by_cases h : eq k k' = true
    · rw [ite_eq_left h] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · right
        rw [← heq k k' h]
      · exact Or.inl (List.mem_cons_of_mem _ hx')
    · rw [ite_eq_right h] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl (List.mem_cons_self)
      · rcases ih x hx' with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1

/-! ### §5.4 The conflict branch's binding list -/

/-- **The conflict branch**: the write map is written back *unchanged*, so the binding list is
`entryInsert` with the table that was already there. -/
theorem ptsm_insert_contents_err (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (e : PWE) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Err e, self')) :
    ∃ W : WriteMap,
      self'.prod_to_state_map.entries = entryInsert mpBEq product W self.prod_to_state_map.entries ∧
      W.entries = (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
                   | none => []
                   | some p => p.1.entries) := by
  have hh := h
  unfold automata.product_writes_map.ProductToStateMap.insert at hh
  obtain ⟨mtp, hcl, hh⟩ := bind_eq_ok hh
  obtain ⟨p1, hent, hh⟩ := bind_eq_ok hh
  obtain ⟨en, eb⟩ := p1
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
      (eb (odb V)).entries = entryInsert mpBEq product V self.prod_to_state_map.entries := by
    intro V
    exact entry_back_eq (hh := _) (bh := _) (defInst := _) (m := _) (k := product)
      (e := en) (eb := eb) (wm := wm) (odb := odb) hent hod V
  -- the entry scan's shape, exactly as in `ptsm_insert_contents`
  have he : en = entryGo mpBEq product self.prod_to_state_map.entries
      self.prod_to_state_map.entries 0 := by
    have hgo : indexmap.map.IndexMap._entryOfGo
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
          self.prod_to_state_map.entries self.prod_to_state_map.entries 0
        = Result.ok (entryGo mpBEq product self.prod_to_state_map.entries
            self.prod_to_state_map.entries 0) :=
      entryOfGo_eq _ mpBEq (fun a b => AutomataBuilder.OverlapProductsSpecs.mtp_eq_eq a b) product
        self.prod_to_state_map.entries self.prod_to_state_map.entries 0
    have hh' : Aeneas.Std.bind
        (indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries)
        (fun e => Result.ok (e, indexmap.map.IndexMap._entryBack))
        = Result.ok (en, eb) := hent
    rw [show indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries
          = Result.ok (entryGo mpBEq product self.prod_to_state_map.entries
              self.prod_to_state_map.entries 0) from hgo,
      Aeneas.Std.bind_ok] at hh'
    exact (Prod.mk.inj (Result.ok_injective hh')).1.symm
  have hwmv : wm.entries
      = (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
         | none => []
         | some p => p.1.entries) := by
    cases hk : entryIndexBy mpBEq product self.prod_to_state_map.entries with
    | none =>
      rw [he, entryGo_eq_vacant product _ _ 0 hk] at hod
      exact orDefault_vacant hod
    | some p =>
      obtain ⟨w, j⟩ := p
      rw [he, entryGo_eq_occupied product _ _ 0 hk] at hod
      show wm.entries = w.entries
      rw [orDefault_occupied hod]
  split at hh
  · -- the conflict branch: the map is `or_default`'s value, unmodified
    obtain ⟨ep, hidx, hh⟩ := bind_eq_ok hh
    obtain ⟨s, hga, hh⟩ := bind_eq_ok hh
    obtain ⟨s1, hsc, hh⟩ := bind_eq_ok hh
    obtain ⟨s2, hga2, hh⟩ := bind_eq_ok hh
    obtain ⟨s3, hsc2, hh⟩ := bind_eq_ok hh
    obtain ⟨y, harr, hh⟩ := bind_eq_ok hh
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := eb (odb wm) } : P2S) = self' :=
      (Prod.mk.inj hp).2
    subst h2
    exact ⟨wm, key wm, hwmv⟩
  · -- the inserting branch answers `.Ok ()`, which the hypothesis excludes
    obtain ⟨p3, hbi, hh⟩ := bind_eq_ok hh
    obtain ⟨p4, hhi, hh⟩ := bind_eq_ok hh
    have h1 := (Prod.mk.inj (Result.ok_injective hh)).1
    cases h1

/-! ### §5.5 One insert, seen from one product

`ptsm_insert_class_self` is the loop induction's step in the form the *contents* invariant needs
(the new table's pairs are old pairs or the inserted pair), and `ptsm_insert_class_mem` is the same
step in the form the *presence* invariant needs (an insert of this class re-inserts this very pair,
so a pair already in the table survives it). -/

/-- **An insert at another class does nothing to this product's table.** -/
theorem ptsm_insert_class_other (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S) (p : MTP) (hcls : mpBEq p product = false)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self')) :
    lookupBy mpBEq p self'.prod_to_state_map.entries
      = lookupBy mpBEq p self.prod_to_state_map.entries := by
  cases r with
  | Ok u =>
    rw [ptsm_insert_contents self product tn cs self' h,
      lookupBy_entryInsert_other (p := product) (q := p) hcls]
  | Err e =>
    obtain ⟨W, hent, -⟩ := ptsm_insert_contents_err self product tn cs e self' h
    rw [hent, lookupBy_entryInsert_other (p := product) (q := p) hcls]

/-- **An insert of this product's class extends its table by the one pair, and by nothing else**
(the loop induction's step, contents form).  Stated about the *new* table read by `lookupBy`, with
the old table as the `match` on the old `lookupBy`, so that a class the map does not hold yet (the
entry is vacant and the insert can only succeed) needs no existence hypothesis; the one impossible
combination, vacant plus conflict, is the table `[]` and so vacuous. -/
theorem ptsm_insert_class_self (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S) (p : MTP) (hcls : mpBEq p product = true)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self')) :
    ∀ (W : WriteMap), lookupBy mpBEq p self'.prod_to_state_map.entries = some W →
      ∀ x ∈ W.entries,
        (x ∈ (match lookupBy mpBEq p self.prod_to_state_map.entries with
              | none => ([] : List (Std.U16 × Std.U32))
              | some B => B.entries)) ∨ x = (tn, cs) := by
  have heqU16 : ∀ a b : Std.U16, eqU16 a b = true → a = b := fun a b hv =>
    Aeneas.Std.UScalar.val_eq_imp a b (decide_eq_true_eq.mp hv)
  have hB' : lookupBy mpBEq p self'.prod_to_state_map.entries
      = lookupBy mpBEq product self'.prod_to_state_map.entries := lookupBy_congr hcls _
  intro W hW x hx
  cases hbold : lookupBy mpBEq product self.prod_to_state_map.entries with
  | none =>
    -- the class is not in the map, so the entry is vacant
    have hnone : entryIndexBy mpBEq product self.prod_to_state_map.entries = none :=
      entryIndexBy_none_of_lookupBy_none product hbold
    have hWv : W.entries = [] ∨ W.entries = [(tn, cs)] := by
      cases r with
      | Ok u =>
        right
        have hf := ptsm_insert_lookup_fresh self product tn cs self' h hnone
        rw [hB'] at hW
        rw [hf] at hW
        exact congrArg (fun m : WriteMap => m.entries) (Option.some.inj hW).symm ▸ rfl
      | Err e =>
        left
        obtain ⟨W', hent, hWv⟩ := ptsm_insert_contents_err self product tn cs e self' h
        rw [hB', hent, lookupBy_entryInsert_self] at hW
        have hWW : W' = W := Option.some.inj hW
        rw [← hWW, hWv, hnone]
    rcases hWv with h0 | h1
    · rw [h0] at hx
      exact absurd hx (List.not_mem_nil)
    · rw [h1] at hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact Or.inr rfl
  | some B =>
    have hkey : (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
        | none => ([] : List (Std.U16 × Std.U32))
        | some q => q.1.entries) = B.entries := entryIndexBy_table_eq product hbold
    have hBp : lookupBy mpBEq p self.prod_to_state_map.entries = some B := by
      rw [lookupBy_congr hcls _, hbold]
    rw [hBp]
    cases r with
    | Ok u =>
      have hWv : W.entries = (insertBy eqU16 tn cs B.entries).2 := by
        rw [hB', ptsm_insert_lookup self product tn cs self' h, hkey] at hW
        exact congrArg (fun m : WriteMap => m.entries) (Option.some.inj hW).symm ▸ rfl
      rw [hWv] at hx
      exact insertBy_subset eqU16 heqU16 tn cs B.entries x hx
    | Err e =>
      obtain ⟨W', hent, hWv⟩ := ptsm_insert_contents_err self product tn cs e self' h
      rw [hB', hent, lookupBy_entryInsert_self] at hW
      have hWW : W' = W := Option.some.inj hW
      have hWe : W.entries = B.entries := by rw [← hWW, hWv, hkey]
      rw [hWe] at hx
      exact Or.inl hx

/-- **An insert of this product's class re-inserts this very pair**, so a pair already in the table
survives it (the loop induction's step, presence form). -/
theorem ptsm_insert_class_mem (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S) (p : MTP) (hcls : mpBEq p product = true)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self'))
    (B : WriteMap) (hB : lookupBy mpBEq p self.prod_to_state_map.entries = some B)
    (hmem : (tn, cs) ∈ B.entries) :
    ∃ W : WriteMap, lookupBy mpBEq p self'.prod_to_state_map.entries = some W ∧
      (tn, cs) ∈ W.entries := by
  have heqU16 : ∀ a b : Std.U16, eqU16 a b = true → a = b := fun a b hv =>
    Aeneas.Std.UScalar.val_eq_imp a b (decide_eq_true_eq.mp hv)
  have hB₁ : lookupBy mpBEq p self.prod_to_state_map.entries
      = lookupBy mpBEq product self.prod_to_state_map.entries := lookupBy_congr hcls _
  have hB' : lookupBy mpBEq p self'.prod_to_state_map.entries
      = lookupBy mpBEq product self'.prod_to_state_map.entries := lookupBy_congr hcls _
  rw [hB₁] at hB
  have hkey : (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
      | none => ([] : List (Std.U16 × Std.U32))
      | some q => q.1.entries) = B.entries := entryIndexBy_table_eq product hB
  cases r with
  | Ok u =>
    refine ⟨{ entries := (insertBy eqU16 tn cs B.entries).2 }, ?_, ?_⟩
    · rw [hB', ptsm_insert_lookup self product tn cs self' h, hkey]
    · exact insertBy_mem_self eqU16 heqU16 tn cs B.entries
  | Err e =>
    obtain ⟨W, hent, hWv⟩ := ptsm_insert_contents_err self product tn cs e self' h
    refine ⟨W, ?_, ?_⟩
    · rw [hB', hent]
      exact lookupBy_entryInsert_self product W _
    · rw [hWv, hkey]
      exact hmem


/-! ## §6 The map has no empty tables

The fold's *presence* half (`ReverseStateEqMapContentsSpecs` §5) needs one shape fact about the
map: **no binding's write table is empty** — every binding was created by an insert, and an insert
always puts a pair into the table.  The only case that could break it is a *vacant* entry taking
the *conflict* branch, which is impossible: a vacant entry hands out the empty `BTreeMap`, so the
value read at the tape is `cs` and `existing != cs` is false. -/

/-- The `Option::map` closure `ProductToStateMap::insert` uses is the identity. -/
theorem optionMap_insert_closure (o : Option Std.U32) :
    core.option.Option.map
      automata.product_writes_map.ProductToStateMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
      o () = Result.ok o := by
  cases o with
  | none => rfl
  | some x =>
    simp [core.option.Option.map,
      automata.product_writes_map.ProductToStateMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32.call_once]

/-- `Option::unwrap_or` is `getD`. -/
theorem unwrapOr_eq_getD {T : Type _} (o : Option T) (d : T) :
    core.option.Option.unwrap_or o d = o.getD d := by
  cases o with
  | none => rfl
  | some x => rfl

/-- The value `insert` compares against `cs`: the table's entry at the tape, or `cs`. -/
theorem existing_eq (wm : WriteMap) (tn : Std.U16) (cs : Std.U32) (o o1 : Option Std.U32)
    (ex : Std.U32)
    (hget : alloc.collections.btree.map.BTreeMap.get
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket Std.U16)
        core.cmp.OrdU16 core.cmp.OrdU16 wm tn = Result.ok o)
    (hom : core.option.Option.map
        automata.product_writes_map.ProductToStateMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32U32
        o () = Result.ok o1)
    (hu : Aeneas.Std.lift (core.option.Option.unwrap_or o1 cs) = Result.ok ex) :
    ex = (lookupBy eqU16 tn wm.entries).getD cs := by
  rw [btree_get_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
    AutomataBuilder.ContainersAeneas.totalOrd_u16 eqU16 cmpEq_u16 wm tn] at hget
  have ho : o = lookupBy eqU16 tn wm.entries := (Result.ok_injective hget).symm
  have ho1 : o1 = o := by
    rw [optionMap_insert_closure o] at hom
    exact (Result.ok_injective hom).symm
  have hex : ex = core.option.Option.unwrap_or o1 cs := (Result.ok_injective hu).symm
  rw [hex, ho1, ho, unwrapOr_eq_getD]

/-- **The conflict branch's entry was occupied** (a vacant entry cannot conflict). -/
theorem ptsm_insert_err_occupied (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (e : PWE) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (core.result.Result.Err e, self')) :
    ∃ B : WriteMap, lookupBy mpBEq product self.prod_to_state_map.entries = some B := by
  have hh := h
  unfold automata.product_writes_map.ProductToStateMap.insert at hh
  obtain ⟨mtp, hcl, hh⟩ := bind_eq_ok hh
  obtain ⟨p1, hent, hh⟩ := bind_eq_ok hh
  obtain ⟨en, eb⟩ := p1
  obtain ⟨p2, hod, hh⟩ := bind_eq_ok hh
  obtain ⟨wm, odb⟩ := p2
  obtain ⟨o, hget, hh⟩ := bind_eq_ok hh
  obtain ⟨o1, hom, hh⟩ := bind_eq_ok hh
  obtain ⟨ex, hu, hh⟩ := bind_eq_ok hh
  have hmtp : mtp = product := by
    rw [AutomataBuilder.MTProductOrdSpecs.product_clone_id] at hcl
    exact (Result.ok_injective hcl).symm
  subst mtp
  have hex := existing_eq wm tn cs o o1 ex hget hom hu
  -- the entry scan's shape
  have he : en = entryGo mpBEq product self.prod_to_state_map.entries
      self.prod_to_state_map.entries 0 := by
    have hgo : indexmap.map.IndexMap._entryOfGo
        automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
          self.prod_to_state_map.entries self.prod_to_state_map.entries 0
        = Result.ok (entryGo mpBEq product self.prod_to_state_map.entries
            self.prod_to_state_map.entries 0) :=
      entryOfGo_eq _ mpBEq (fun a b => AutomataBuilder.OverlapProductsSpecs.mtp_eq_eq a b) product
        self.prod_to_state_map.entries self.prod_to_state_map.entries 0
    have hh' : Aeneas.Std.bind
        (indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries)
        (fun e => Result.ok (e, indexmap.map.IndexMap._entryBack))
        = Result.ok (en, eb) := hent
    rw [show indexmap.map.IndexMap._entryOf
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq product
            self.prod_to_state_map.entries
          = Result.ok (entryGo mpBEq product self.prod_to_state_map.entries
              self.prod_to_state_map.entries 0) from hgo,
      Aeneas.Std.bind_ok] at hh'
    exact (Prod.mk.inj (Result.ok_injective hh')).1.symm
  -- if the entry were vacant, the table read would be `cs` and the branch would be `Ok`
  cases hk : entryIndexBy mpBEq product self.prod_to_state_map.entries with
  | none =>
    exfalso
    rw [he, entryGo_eq_vacant product _ _ 0 hk] at hod
    have hwm : wm.entries = [] := orDefault_vacant hod
    rw [hwm] at hex
    -- `existing = cs` in the vacant case
    have hcs : (lookupBy eqU16 tn ([] : List (Std.U16 × Std.U32))).getD cs = cs := rfl
    rw [hcs] at hex
    split at hh
    · -- the conflict branch: `existing != cs`, but `existing = cs`
      rename_i hne
      rw [hex] at hne
      simp at hne
    · -- the inserting branch answers `.Ok ()`, which the hypothesis excludes
      obtain ⟨p3, hbi, hh⟩ := bind_eq_ok hh
      obtain ⟨p4, hhi, hh⟩ := bind_eq_ok hh
      have h1 := (Prod.mk.inj (Result.ok_injective hh)).1
      cases h1
  | some p =>
    obtain ⟨B, i⟩ := p
    exact ⟨B, lookupBy_eq_of_entryIndexBy product hk⟩

/-- **`insertBy` of a non-empty list is non-empty.** -/
theorem insertBy_ne_nil {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    ∀ es : List (K × V), es ≠ [] → (insertBy eq k v es).2 ≠ [] := by
  intro es
  induction es with
  | nil => intro h; exact absurd rfl h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro _
    rw [insertBy]
    split <;> simp

/-- **A non-empty table stays non-empty** through any insert (this is the fold's presence step at
one insert). -/
theorem ptsm_insert_lookup_nonempty (self : P2S) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    (r : core.result.Result Unit PWE) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self'))
    (p : MTP) (hpres : ∃ B : WriteMap,
      lookupBy mpBEq p self.prod_to_state_map.entries = some B ∧ B.entries ≠ []) :
    ∃ W : WriteMap, lookupBy mpBEq p self'.prod_to_state_map.entries = some W ∧
      W.entries ≠ [] := by
  obtain ⟨B, hB, hne⟩ := hpres
  by_cases hcls : mpBEq p product = true
  · have hB₁ : lookupBy mpBEq p self.prod_to_state_map.entries
        = lookupBy mpBEq product self.prod_to_state_map.entries := lookupBy_congr hcls _
    rw [hB₁] at hB
    have hkey : (match entryIndexBy mpBEq product self.prod_to_state_map.entries with
        | none => ([] : List (Std.U16 × Std.U32))
        | some q => q.1.entries) = B.entries := entryIndexBy_table_eq product hB
    have hB' : lookupBy mpBEq p self'.prod_to_state_map.entries
        = lookupBy mpBEq product self'.prod_to_state_map.entries := lookupBy_congr hcls _
    cases r with
    | Ok u =>
      refine ⟨{ entries := (insertBy eqU16 tn cs B.entries).2 }, ?_, insertBy_ne_nil _ _ _ _ hne⟩
      rw [hB', ptsm_insert_lookup self product tn cs self' h, hkey]
    | Err e =>
      obtain ⟨W, hent, hWv⟩ := ptsm_insert_contents_err self product tn cs e self' h
      refine ⟨W, ?_, ?_⟩
      · rw [hB', hent]
        exact lookupBy_entryInsert_self product W _
      · rw [hWv, hkey]
        exact hne
  · have hcls' : mpBEq p product = false := by
      cases hv : mpBEq p product with
      | false => rfl
      | true => exact absurd hv hcls
    refine ⟨B, ?_, hne⟩
    rw [ptsm_insert_class_other self product tn cs r self' p hcls' h]
    exact hB


end AutomataBuilder.ProductToStateMapContentsSpecs
