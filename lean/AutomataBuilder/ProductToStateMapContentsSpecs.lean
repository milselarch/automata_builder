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

end AutomataBuilder.ProductToStateMapContentsSpecs
