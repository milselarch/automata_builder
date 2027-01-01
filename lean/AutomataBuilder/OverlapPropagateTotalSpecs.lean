/-
`propagate_to_prod_to_fsm_states` is total (handover item 1 of session 42: the residue of `hins`).

`OverlapInsertTotalSpecs.fsm_insert_total` (session 41) reduces `hins` to `RangeInv`, `VecBound` and
`PropagateTotal`; `PropagateTotal` was stated *unconditionally* there, and this module shows what the
honest statement is.  `propagate_to_prod_to_fsm_states` is

    fsm_states[index].products()  ->  map(clone)  ->  collect: Vec<product>
      ->  loop: for each product, `prod_to_fsm_states.entry(product).or_default()`, push `index`
          unless it is already there, and `all_products_trie.insert_product(product)`

so its totality needs *three* things, and the last is now **proved** downstream:

* `index` must be in range for `fsm_states` (`Vec::index`) — the caller has it;
* `ProdRoomAt` (`§8`): the per-product index lists of `prod_to_fsm_states` have room for as many
  pushes as the state at `index` has products, and that product list is at most `Usize.max` long.
  Like `VecBound` (session 41) this is a *run-level* bound — a push does not preserve it;
* `InsertProductTotal` (`§5`): `MultiTapeProductTrie::insert_product` is total.  It is no longer an
  assumption: `InsertProductTotalSpecs.insertProductTotal` (session 46) proves it, and that module
  instantiates `propagateTotal_of_insertProductTotal` as its unconditional `propagateTotal`.

| item | content |
|---|---|
| `vecDefault_eq` / `vecDefault_total` | the modelled `Vec::default` (`FunsExternal.lean`) is `ok (Vec::new T)` |
| `orDefault_total` / `or_default_vacant` / `or_default_occupied` | `Entry::or_default` is total, and its value/back-function at each constructor |
| `entryOfGo_spec` / `entry_spec` | `IndexMap::entry`: the `Vacant`/`Occupied` split, the key, the binding list, and "an occupied value is a stored value" |
| `usizeContains_total` / `contains_branch_bound` | `Slice::contains` on `usize`, and that either branch grows the list by at most one |
| `prodListRoom` / `prodListRoom_set` / `prodListRoom_append` | the room invariant, and its preservation by the two write-backs |
| **`propagate_loop_total`** | **the propagation loop is total**, given the room invariant and `InsertProductTotal` |
| `mapNext_nil` / `mapNext_cons` / `iterToList_total` | `Iterator::map` over the product map's `Keys`: it yields exactly the keys, so `collect` is that long |
| `fromIter_total` / `products_total` / `mapStep_eq` / `collectKeys_total` | the `products`/`map`/`collect` prefix: total, and the vector is exactly as long as the key list |
| **`propagate_total`** | **`propagate_to_prod_to_fsm_states` is total** under `PropRoomAt` + `InsertProductTotal` |
| `propagateTotal_of_insertProductTotal` | the refined `OverlapInsertTotalSpecs.PropagateTotal`, given `InsertProductTotal` (the unconditional instance is downstream) |

Findings

1. `Vec::push` into a per-product index list is the same kind of bound as `VecBound`: no inductive
   length invariant survives it, so the loop carries `prodListRoom im (remaining count)`, which *is*
   preserved (one push per iteration, one fewer remaining).
2. The `collect` step is total for the same reason it is useful: `iterToList` over the map's `Keys`
   returns exactly one element per key (`keys.length`), so the `Vec::from_iter` length check
   `list.length ≤ Usize.max` is the map's own entry-count bound.
3. `IndexMap::entry` is total and its `Occupied` value *is* one of the map's values
   (`entryOfGo_spec`), which is what lets the room invariant survive the `set`/append write-backs.
-/
import AutomataBuilder.OverlapInsertTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.OverlapPropagateTotalSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ProdMap := indexmap.map.IndexMap MTP (alloc.vec.Vec Std.Usize)
  std.hash.random.RandomState
abbrev VecU := alloc.vec.Vec Std.Usize
abbrev Entry := indexmap.map.core.entry.Entry MTP VecU

/-! ## §1 The `Vec` default -/

theorem vecDefault_eq (T : Type _) :
    alloc.vec.Vec.Insts.CoreDefaultDefault.default T = Result.ok (alloc.vec.Vec.new T) := rfl

theorem vecDefault_total (T : Type _) :
    ∃ v, alloc.vec.Vec.Insts.CoreDefaultDefault.default T = Result.ok v := ⟨_, rfl⟩

theorem usizeDefault_total :
    ∃ v, (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize).default = Result.ok v :=
  vecDefault_total Std.Usize

theorem usizeMax_pos : 0 < Std.Usize.max := by scalar_tac

theorem emptyVec_bound (T : Type _) :
    (alloc.vec.Vec.new T).val.length + 1 ≤ Std.Usize.max := by
  have h : (alloc.vec.Vec.new T).val.length = 0 := rfl
  have hp := usizeMax_pos
  omega

/-- `Entry::or_default` is total whenever the `Default` value is. -/
theorem orDefault_total {K V : Type _} (d : core.default.Default V)
    (hd : ∃ v, d.default = Result.ok v) (e : indexmap.map.core.entry.Entry K V) :
    ∃ (v : V) (back : V → indexmap.map.core.entry.Entry K V),
      indexmap.map.core.entry.Entry.or_default d e = Result.ok (v, back) := by
  obtain ⟨v0, hv0⟩ := hd
  cases e with
  | Vacant ve =>
    refine ⟨v0, (fun v' =>
      indexmap.map.core.entry.Entry.Vacant (indexmap.map.core.entry.VacantEntry.mk ve.key
        (ve.entries ++ [(ve.key, v')]))), ?_⟩
    simp only [indexmap.map.core.entry.Entry.or_default, hv0, Aeneas.Std.bind_ok]
  | Occupied oe => exact ⟨_, _, rfl⟩

/-! ## §2 `Entry::or_default` at the two constructors -/

theorem or_default_vacant {K V : Type _} (d : core.default.Default V) (v0 : V)
    (hd : d.default = Result.ok v0) (ve : indexmap.map.core.entry.VacantEntry K V) :
    indexmap.map.core.entry.Entry.or_default d (.Vacant ve) = Result.ok (v0,
      fun v' => indexmap.map.core.entry.Entry.Vacant
        (indexmap.map.core.entry.VacantEntry.mk ve.key (ve.entries ++ [(ve.key, v')]))) := by
  simp only [indexmap.map.core.entry.Entry.or_default, hd, Aeneas.Std.bind_ok]

theorem or_default_occupied {K V : Type _} (d : core.default.Default V)
    (oe : indexmap.map.core.entry.OccupiedEntry K V) :
    indexmap.map.core.entry.Entry.or_default d (.Occupied oe) = Result.ok (oe.value,
      fun v' => indexmap.map.core.entry.Entry.Occupied
        (indexmap.map.core.entry.OccupiedEntry.mk oe.key v'
          (oe.entries.set oe.idx (oe.key, v')) oe.idx)) := rfl

/-! ## §3 The entry scan -/

/-- What `_entryOfGo` answers: either a vacant entry carrying the whole binding list, or an
occupied entry whose value is a value of the binding list. -/
theorem entryOfGo_spec {K V : Type _} (eq : core.cmp.Eq K)
    (heq : ∀ a b : K, ∃ c, eq.partialEqInst.eq a b = Result.ok c) (k : K) :
    ∀ (es : List (K × V)) (i : Nat) (all : List (K × V)), (∃ pre, all = pre ++ es) →
      (∃ (ve : indexmap.map.core.entry.VacantEntry K V),
        indexmap.map.IndexMap._entryOfGo eq k all es i = Result.ok (.Vacant ve) ∧
        ve.entries = all ∧ ve.key = k) ∨
      (∃ (oe : indexmap.map.core.entry.OccupiedEntry K V),
        indexmap.map.IndexMap._entryOfGo eq k all es i = Result.ok (.Occupied oe) ∧
        oe.entries = all ∧ oe.key = k ∧ ∃ k', (k', oe.value) ∈ all) := by
  intro es
  induction es with
  | nil =>
    intro i all hpre
    exact Or.inl ⟨_, rfl, rfl, rfl⟩
  | cons kv rest ih =>
    intro i all hpre
    obtain ⟨k', v'⟩ := kv
    obtain ⟨pre, rfl⟩ := hpre
    have hstep : indexmap.map.IndexMap._entryOfGo eq k (pre ++ (k', v') :: rest)
          ((k', v') :: rest) i
        = Aeneas.Std.bind (eq.partialEqInst.eq k k') (fun b =>
            if b then Result.ok (.Occupied (indexmap.map.core.entry.OccupiedEntry.mk k v'
              (pre ++ (k', v') :: rest) i))
            else indexmap.map.IndexMap._entryOfGo eq k (pre ++ (k', v') :: rest) rest
              (i + 1)) := rfl
    obtain ⟨c, hc⟩ := heq k k'
    rw [hstep, hc, Aeneas.Std.bind_ok]
    cases c with
    | true =>
      exact Or.inr ⟨_, rfl, rfl, rfl, k', by simp⟩
    | false =>
      rcases ih (i + 1) (pre ++ [(k', v')] ++ rest) ⟨pre ++ [(k', v')], rfl⟩ with
        ⟨ve, h1, h2, h3⟩ | ⟨oe, h1, h2, h3, h4⟩
      · exact Or.inl ⟨ve, by simpa using h1, by simpa using h2, h3⟩
      · exact Or.inr ⟨oe, by simpa using h1, by simpa using h2, h3, by simpa using h4⟩

/-- `IndexMap::entry` at the two constructors: the key and the binding list are the query key
and the map's list, and an occupied entry's value is one of the map's values. -/
theorem entry_spec (m : ProdMap) (k : MTP) :
    (∃ (ve : indexmap.map.core.entry.VacantEntry MTP VecU),
      indexmap.map.IndexMap.entry
          automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k
        = Result.ok (.Vacant ve, indexmap.map.IndexMap._entryBack) ∧
      ve.entries = m.entries ∧ ve.key = k) ∨
    (∃ (oe : indexmap.map.core.entry.OccupiedEntry MTP VecU),
      indexmap.map.IndexMap.entry
          automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k
        = Result.ok (.Occupied oe, indexmap.map.IndexMap._entryBack) ∧
      oe.entries = m.entries ∧ oe.key = k ∧ ∃ k', (k', oe.value) ∈ m.entries) := by
  have hspec := entryOfGo_spec
    automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
    (fun a b => AutomataBuilder.OverlapInsertTotalSpecs.mtpEq_total a b)
    k m.entries 0 m.entries ⟨[], by simp⟩
  have hstep : ∀ e : Entry, indexmap.map.IndexMap._entryOf
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq k m.entries = Result.ok e →
      indexmap.map.IndexMap.entry
          automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
          automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k
        = Result.ok (e, indexmap.map.IndexMap._entryBack) := by
    intro e he
    unfold indexmap.map.IndexMap.entry
    rw [he, Aeneas.Std.bind_ok]
  rcases hspec with ⟨ve, h1, h2, h3⟩ | ⟨oe, h1, h2, h3, h4⟩
  · exact Or.inl ⟨ve, hstep _ (by simpa [indexmap.map.IndexMap._entryOf] using h1), h2, h3⟩
  · exact Or.inr ⟨oe, hstep _ (by simpa [indexmap.map.IndexMap._entryOf] using h1), h2, h3, h4⟩

/-! ## §4 `Slice::contains` -/

theorem usizeContains_total (s : Slice Std.Usize) (x : Std.Usize) :
    ∃ b, core.slice.Slice.contains core.cmp.PartialEqUsize s x = Result.ok b := by
  rw [AutomataBuilder.IteratorSpecs.slice_contains_eq _ _ (fun a b => rfl) s x]
  exact ⟨_, rfl⟩

/-- Either branch of the `contains` test grows the list by at most one element. -/
theorem contains_branch_bound (fs : VecU) (index : Std.Usize) (b : Bool)
    (hb : core.slice.Slice.contains core.cmp.PartialEqUsize
      (alloc.vec.Vec.deref fs) index = Result.ok b)
    (hr : fs.val.length + 1 ≤ Std.Usize.max) :
    ∃ fs', (if b = true then Result.ok fs else alloc.vec.Vec.push fs index) = Result.ok fs' ∧
      fs'.val.length ≤ fs.val.length + 1 := by
  cases b with
  | true => exact ⟨fs, by simp, by omega⟩
  | false =>
    obtain ⟨v', hv'⟩ := AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq
      (v := fs) (x := index) hr
    exact ⟨v', by simpa using hv'.1, by rw [hv'.2]; simp⟩

/-! ## §5 The per-product index lists' room -/

/-- Every per-product index list has room for `k` more pushes. -/
def prodListRoom (im : ProdMap) (k : Nat) : Prop :=
  ∀ (key : MTP) (v : VecU), (key, v) ∈ im.entries → v.val.length + k ≤ Std.Usize.max

theorem prodListRoom_mono (im : ProdMap) {k k' : Nat} (h : k' ≤ k)
    (hr : prodListRoom im k) : prodListRoom im k' :=
  fun key v hv => by have := hr key v hv; omega

theorem prodListRoom_set (l : List (MTP × VecU)) (idx : Nat) (key : MTP) (fs : VecU) {n : Nat}
    (hroom : ∀ k v, (k, v) ∈ l → v.val.length + (n + 1) ≤ Std.Usize.max)
    (hfs : fs.val.length + n ≤ Std.Usize.max) :
    ∀ k v, (k, v) ∈ l.set idx (key, fs) → v.val.length + n ≤ Std.Usize.max := by
  intro k v hv
  rcases List.mem_or_eq_of_mem_set hv with h | h
  · have := hroom k v h; omega
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hfs

theorem prodListRoom_append (l : List (MTP × VecU)) (key : MTP) (fs : VecU) {n : Nat}
    (hroom : ∀ k v, (k, v) ∈ l → v.val.length + (n + 1) ≤ Std.Usize.max)
    (hfs : fs.val.length + n ≤ Std.Usize.max) :
    ∀ k v, (k, v) ∈ l ++ [(key, fs)] → v.val.length + n ≤ Std.Usize.max := by
  intro k v hv
  rcases List.mem_append.mp hv with h | h
  · have := hroom k v h; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hfs

/-- `insert_product` is total (the trie half — the remaining residue of `hins`). -/
def InsertProductTotal : Prop :=
  ∀ (t : Trie) (p : MTP),
    ∃ t', automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p
      = Result.ok t'

/-! ## §6 The propagate loop -/

theorem propagate_loop_total (hins : InsertProductTotal) (index : Std.Usize) :
    ∀ (v : alloc.vec.into_iter.IntoIter MTP) (mtpt : Trie) (im : ProdMap),
      prodListRoom im v.val.length →
      ∃ r, automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
        v mtpt im index = Result.ok r := by
  intro v
  induction hn : v.val.length using Nat.strong_induction_on generalizing v with
  | _ n ihn =>
    intro mtpt im hroom
    cases hv : v.val with
    | nil =>
      rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop.eq_1,
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil v hv, Aeneas.Std.bind_ok]
      simp only []
      exact ⟨(mtpt, im), rfl⟩
    | cons p ps =>
      obtain ⟨v', hnext, hv'⟩ :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons v p ps hv
      rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop.eq_1,
        hnext, Aeneas.Std.bind_ok]
      show ∃ r, (do
        let mtp ← automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone p
        let (e, entry_back) ←
          indexmap.map.IndexMap.entry
            automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
            automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
            std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher im mtp
        let (fsm_states, or_default_back) ←
          indexmap.map.core.entry.Entry.or_default
            (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize) e
        let s : Slice Std.Usize := fsm_states.deref
        let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s index
        let fsm_states1 ← if b = true then Result.ok fsm_states else fsm_states.push index
        let mtpt1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product mtpt p
        let e1 : indexmap.map.core.entry.Entry MTP VecU := or_default_back fsm_states1
        let im1 : ProdMap := entry_back e1
        automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
          v' mtpt1 im1 index) = Result.ok r
      rw [AutomataBuilder.MTProductOrdSpecs.product_clone_id p, Aeneas.Std.bind_ok]
      dsimp only
      have hn' : n = ps.length + 1 := by rw [← hn, hv]; simp
      have hroom' : prodListRoom im (ps.length + 1) := by
        rw [← hn']; exact hroom
      have hprop : ps.length + 1 ≤ Std.Usize.max := by
        have := alloc.vec.Vec.property v
        rw [hv] at this
        simpa using this
      rcases entry_spec im p with ⟨ve, hentry, hve, hkey⟩ | ⟨oe, hentry, hoe, hkey, hmem⟩
      · rw [hentry, Aeneas.Std.bind_ok]
        show ∃ r, (do
          let (fsm_states, or_default_back) ←
            indexmap.map.core.entry.Entry.or_default
              (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize)
              (indexmap.map.core.entry.Entry.Vacant ve)
          let b ← core.slice.Slice.contains core.cmp.PartialEqUsize fsm_states.deref index
          let fsm_states1 ← if b = true then Result.ok fsm_states else fsm_states.push index
          let mtpt1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product mtpt p
          automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
            v' mtpt1 (indexmap.map.IndexMap._entryBack (or_default_back fsm_states1)) index)
          = Result.ok r
        rw [or_default_vacant (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize)
          (alloc.vec.Vec.new Std.Usize) rfl ve, Aeneas.Std.bind_ok]
        show ∃ r, (do
          let b ← core.slice.Slice.contains core.cmp.PartialEqUsize
            (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.Usize)) index
          let fsm_states1 ← if b = true then Result.ok (alloc.vec.Vec.new Std.Usize)
            else alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) index
          let mtpt1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product mtpt p
          automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
            v' mtpt1 { entries := ve.entries ++ [(ve.key, fsm_states1)] } index) = Result.ok r
        obtain ⟨bt, hb⟩ := usizeContains_total _ index
        rw [hb, Aeneas.Std.bind_ok]
        obtain ⟨fs1, hfs1, hfs1b⟩ := contains_branch_bound (alloc.vec.Vec.new Std.Usize) index bt hb
          (emptyVec_bound Std.Usize)
        rw [hfs1, Aeneas.Std.bind_ok]
        obtain ⟨mtpt1, hins'⟩ := hins mtpt p
        rw [hins', Aeneas.Std.bind_ok]
        refine ihn ps.length (by omega) v' (by rw [hv']) mtpt1
          { entries := ve.entries ++ [(ve.key, fs1)] } ?_
        have hempty : (alloc.vec.Vec.new Std.Usize).val.length = 0 := rfl
        refine prodListRoom_append ve.entries ve.key fs1 (n := ps.length) ?_ ?_
        · intro k v hv1
          exact hroom' k v (hve ▸ hv1)
        · omega
      · rw [hentry, Aeneas.Std.bind_ok]
        show ∃ r, (do
          let (fsm_states, or_default_back) ←
            indexmap.map.core.entry.Entry.or_default
              (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize)
              (indexmap.map.core.entry.Entry.Occupied oe)
          let b ← core.slice.Slice.contains core.cmp.PartialEqUsize fsm_states.deref index
          let fsm_states1 ← if b = true then Result.ok fsm_states else fsm_states.push index
          let mtpt1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product mtpt p
          automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
            v' mtpt1 (indexmap.map.IndexMap._entryBack (or_default_back fsm_states1)) index)
          = Result.ok r
        rw [or_default_occupied (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize) oe,
          Aeneas.Std.bind_ok]
        show ∃ r, (do
          let b ← core.slice.Slice.contains core.cmp.PartialEqUsize
            (alloc.vec.Vec.deref oe.value) index
          let fsm_states1 ← if b = true then Result.ok oe.value
            else alloc.vec.Vec.push oe.value index
          let mtpt1 ←
            automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product mtpt p
          automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
            v' mtpt1 { entries := oe.entries.set oe.idx (oe.key, fsm_states1) } index)
          = Result.ok r
        obtain ⟨bt, hb⟩ := usizeContains_total _ index
        rw [hb, Aeneas.Std.bind_ok]
        obtain ⟨k0, hmem0⟩ := hmem
        have hval : oe.value.val.length + (ps.length + 1) ≤ Std.Usize.max :=
          hroom' k0 oe.value (hoe ▸ hmem0)
        obtain ⟨fs1, hfs1, hfs1b⟩ := contains_branch_bound oe.value index bt hb (by omega)
        rw [hfs1, Aeneas.Std.bind_ok]
        obtain ⟨mtpt1, hins'⟩ := hins mtpt p
        rw [hins', Aeneas.Std.bind_ok]
        refine ihn ps.length (by omega) v' (by rw [hv']) mtpt1
          { entries := oe.entries.set oe.idx (oe.key, fs1) } ?_
        refine prodListRoom_set oe.entries oe.idx oe.key fs1 (n := ps.length) ?_ ?_
        · intro k v hv1
          exact hroom' k v (hoe ▸ hv1)
        · omega

/-! ## §7 The products chain -/

abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev KeysIter := indexmap.map.iter.Keys MTP WriteMap
abbrev Closure := automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states.closure
abbrev ClosureFnMut :=
  automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct
abbrev KeysItInst := indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTP WriteMap
abbrev MapItInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (B := MTP) KeysItInst ClosureFnMut

theorem mapNext_nil (it : KeysIter) (f : Closure) (h : it.keys = []) :
    MapItInst.next { iter := it, f := f } = Result.ok (none, { iter := it, f := f }) := by
  obtain ⟨keys⟩ := it
  have hk : keys = [] := h
  subst hk
  unfold MapItInst KeysItInst ClosureFnMut
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct.call_mut,
    AutomataBuilder.MTProductOrdSpecs.product_clone_id, Aeneas.Std.bind_ok]
  show Result.ok (none, ({ iter := { keys := [] }, f := f } :
      core.iter.adapters.map.Map KeysIter Closure)) = Result.ok (none, { iter := { keys := [] }, f := f })
  rfl

theorem mapNext_cons (it : KeysIter) (f : Closure) (x : MTP) (rest : List MTP)
    (h : it.keys = x :: rest) :
    MapItInst.next { iter := it, f := f }
      = Result.ok (some x, { iter := { keys := rest }, f := () }) := by
  unfold MapItInst KeysItInst ClosureFnMut
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeProductMultiTapeProduct.call_mut,
    AutomataBuilder.MTProductOrdSpecs.product_clone_id, Aeneas.Std.bind_ok, h]
  show Result.ok (some x, ({ iter := { keys := rest }, f := () } :
      core.iter.adapters.map.Map KeysIter Closure)) = Result.ok (some x, { iter := { keys := rest }, f := () })
  rfl

/-- `iterToList` over the product map's keys collects exactly the keys, so the list has the
keys' length. -/
theorem iterToList_total :
    ∀ (keys : List MTP) (it : KeysIter) (f : Closure) (acc : List MTP), it.keys = keys →
      ∃ l, alloc.vec.FromIteratorVec.iterToList MapItInst { iter := it, f := f } acc
        = Result.ok l ∧ l.length = acc.length + keys.length := by
  intro keys
  induction keys with
  | nil =>
    intro it f acc hk
    have hmap := mapNext_nil it f hk
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hmap, Aeneas.Std.bind_ok]
    show ∃ l, Result.ok acc.reverse = Result.ok l ∧ l.length = acc.length
    exact ⟨_, rfl, by simp⟩
  | cons x rest ih =>
    intro it f acc hk
    have hmap := mapNext_cons it f x rest hk
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hmap, Aeneas.Std.bind_ok]
    show ∃ l, alloc.vec.FromIteratorVec.iterToList MapItInst
        { iter := { keys := rest }, f := () } (x :: acc) = Result.ok l ∧
      l.length = acc.length + (x :: rest).length
    obtain ⟨l, hl, hlen⟩ := ih { keys := rest } () (x :: acc) rfl
    exact ⟨l, hl, by rw [hlen]; simp; omega⟩

/-! ## §8 `collect` and the whole of `propagate_to_prod_to_fsm_states` -/

theorem fromIter_total (m : core.iter.adapters.map.Map KeysIter Closure)
    (h : m.iter.keys.length ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec MTP,
      alloc.vec.FromIteratorVec.from_iter
        (core.iter.traits.collect.IntoIterator.Blanket MapItInst) m = Result.ok v ∧
      v.val.length = m.iter.keys.length := by
  obtain ⟨l, hl, hlen⟩ := iterToList_total m.iter.keys m.iter m.f [] rfl
  have hb : l.length ≤ Std.Usize.max := by rw [hlen]; simpa using h
  refine ⟨alloc.vec.Vec.from l hb, ?_, ?_⟩
  · simp only [alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, Aeneas.Std.bind_ok, hl,
      dif_pos hb]
  · simpa using hlen

theorem products_total (st : TOFSMState) :
    ∃ k : KeysIter,
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.products st = Result.ok k ∧
      k.keys.length = st.product_writes_map.prod_to_state_map.prod_to_state_map.entries.length := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSMState.products
  unfold automata.product_writes_map.ProductWritesMap.products
  unfold automata.product_writes_map.ProductToStateMap.keys
  unfold indexmap.map.IndexMap.keys
  exact ⟨_, rfl, by simp⟩

theorem mapStep_eq (k : KeysIter) :
    core.iter.traits.iterator.Iterator.map.default KeysItInst ClosureFnMut k ()
      = Result.ok ({ iter := k, f := () } : core.iter.adapters.map.Map KeysIter Closure) := rfl

/-- `collect` of the mapped product keys into a `Vec`: total when the key list is short enough,
and the vector is exactly as long as the key list. -/
theorem collectKeys_total (k : KeysIter) (h : k.keys.length ≤ Std.Usize.max) :
    ∃ products : alloc.vec.Vec MTP,
      core.iter.traits.iterator.Iterator.collect.default MapItInst
        (core.iter.traits.collect.FromIteratorVec MTP) { iter := k, f := () }
        = Result.ok products ∧ products.val.length = k.keys.length := by
  obtain ⟨v, hv, hlen⟩ := fromIter_total { iter := k, f := () } (by simpa using h)
  exact ⟨v, hv, hlen⟩

/-- The run-level bounds `propagate_to_prod_to_fsm_states` needs at `index`: the state there has
at most `Usize.max` products, and every per-product index list has room for as many pushes. -/
def PropRoomAt (fsm : TOFSM) (index : Std.Usize) : Prop :=
  ∀ (st : TOFSMState),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice TOFSMState) fsm.fsm_states index
      = Result.ok st →
    st.product_writes_map.prod_to_state_map.prod_to_state_map.entries.length ≤ Std.Usize.max ∧
    prodListRoom fsm.prod_to_fsm_states
      st.product_writes_map.prod_to_state_map.prod_to_state_map.entries.length

theorem propagate_total (self : TOFSM) (index : Std.Usize)
    (hindex : index.val < self.fsm_states.val.length)
    (hroom : PropRoomAt self index) (hins : InsertProductTotal) :
    ∃ self', automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states self index
      = Result.ok self' := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states
  obtain ⟨tof, htof⟩ := AutomataBuilder.OverlapInsertTotalSpecs.vecIndex_total
    self.fsm_states index hindex
  rw [htof, Aeneas.Std.bind_ok]
  obtain ⟨hkeys, hroom'⟩ := hroom tof htof
  obtain ⟨k, hk, hklen⟩ := products_total tof
  rw [hk, Aeneas.Std.bind_ok]
  rw [mapStep_eq, Aeneas.Std.bind_ok]
  obtain ⟨products, hprod, hlen⟩ := collectKeys_total k (by rw [hklen]; exact hkeys)
  let piter : alloc.vec.into_iter.IntoIter MTP := products
  have hroom'' : prodListRoom self.prod_to_fsm_states piter.val.length := by
    rw [hlen, hklen]; exact hroom'
  obtain ⟨r, hr⟩ := propagate_loop_total hins index piter self.all_products_trie
    self.prod_to_fsm_states hroom''
  rw [hprod]
  rw [Aeneas.Std.bind_ok]
  rw [show alloc.vec.IntoIteratorVec.into_iter products = Result.ok piter from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [hr]
  rw [Aeneas.Std.bind_ok]
  exact ⟨_, rfl⟩

/-- The refined `PropagateTotal` of `OverlapInsertTotalSpecs` (which `fsm_insert_total` consumes),
**given** the trie insertion's totality.  The unconditional instance lives downstream, in
`InsertProductTotalSpecs.propagateTotal` (that module imports this one and proves
`InsertProductTotal`), so the dependency stays acyclic. -/
theorem propagateTotal_of_insertProductTotal (hins : InsertProductTotal) :
    AutomataBuilder.OverlapInsertTotalSpecs.PropagateTotal :=
  fun fsm i hi hroom => propagate_total fsm i hi hroom hins

end AutomataBuilder.OverlapPropagateTotalSpecs
