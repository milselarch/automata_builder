/-
`TapeOverlapsFSM::insert` is total on the FSMs the fixpoint reaches (handover item 2 of
session 41).

`OverlapKeptClosedSpecs.build_overlaps_fsm_loop_acc''` (session 40) carries `hins` as a named
hypothesis: "`insert` answers `Ok`/`Err` as a *value*, never a panic".  Session 40's finding 4
says that cannot be a statement about arbitrary FSMs: the `existing_next_index` branch
`Vec::index`es a value read out of `next_fsm_states`'s hash map, and the `find_state`/`push`
branch pushes onto `fsm_states` (`maximumSizeExceeded` at `Usize.max`).  So the honest statement
is *conditional on two invariants of the FSM's construction*:

* `RangeInv fsm` — every value stored in `next_fsm_states` is an index of `fsm_states`;
* `VecBound fsm` — `fsm.fsm_states.val.length < Usize.max`.

| item | content |
|---|---|
| `setEqGo_total` / `mapEqGo_total` | the two `BTree*` `_eqGo` scans are total for total element comparisons |
| `indexMapEqGo_total` / `hashMapEqGo_total` | the two `_eqGo` models added this session (`FunsExternal.lean`: `IndexMap::eq` and `HashMap::eq` were **axioms**) |
| `stateEq_total` / `stateNe_total` | **`TapeOverlapsFSMState`'s `PartialEq`/`ne` are total** (the whole comparison chain: two `BTreeSet`s, `TapeOverlaps`, `ProductWritesMap`, i.e. `IndexMap` + `HashMap`) |
| `positionAux_total` / `position_total` / `findState_total` | `Slice::Iter::position`, hence `find_state` |
| `hashMapGet_total` / `hashMapInsert_total` | `next_fsm_states`'s two operations |
| `vecIndex_total` / `vecPush_total` | the two `Vec` operations `insert` performs |
| `RangeInv` / `VecBound` / `PropagateTotal` | the two invariants, and the one residue |
| `fsm_propagate_frame_all` / `fsm_propagate_next` | `propagate_to_prod_to_fsm_states` only rewrites the trie and the product map |
| `insertGo_mem` | what `HashMap::_insertGo` writes: the old bindings plus `(k, v)` |
| `findState_bound` | a `find_state` index is an index of the state list |
| **`fsm_insert_total`** | **`insert` is total *and* preserves `RangeInv`**, under `RangeInv` + `VecBound` + `PropagateTotal` |
| `hins_of_rangeInv` / `insert_rangeInv` | the two projections: `hins`'s shape, and the loop invariant |

### What is left of `hins`

`PropagateTotal`: the totality of `propagate_to_prod_to_fsm_states` — a `Vec::index`, a
`keys → map → collect` prefix, an `IndexMap::entry`/`or_default` and the trie insertion.  Nothing
there is a modelling question (`IndexMap::entry` and `Entry::or_default` are `def`s; the `HashMap`
operations are §5; `Vec::push`'s bound is the per-product state list's, not the FSM's).  It is
proved in `OverlapPropagateTotalSpecs.propagate_total`; since §7 of
`InsertProductTotalSpecs` proves `InsertProductTotal`, that module also supplies the
*unconditional* instance `InsertProductTotalSpecs.propagateTotal`, so `PropagateTotal` no longer
contains an `InsertProductTotal` premise and the `hins` layer only needs the run-level bounds.

### `VecBound` is *not* preserved by `insert` (a finding)

`insert` grows `fsm_states` by one, so `length < Usize.max` becomes `length + 1 < Usize.max` —
which is *not* implied: at `length = Usize.max - 1` the push still succeeds (`length + 1 ≤
Usize.max`, `Aeneas/Std/Alloc/Vec.lean:156`) but the strict bound is lost, and the *next* push is
the one that fails.  No inductive bound on the length is preserved by an increment, so `VecBound`
is a property of the *run* (the automaton's state space has fewer than `Usize.max` states), i.e.
the same category as `hsucc` (session 39 finding 6), not something a loop invariant can carry.
What a loop invariant *can* carry is `RangeInv` (it is preserved: `insert_rangeInv`).

### Why the chain in §2 was needed

`TapeOverlapsFSMState::eq` compares `all_states` and `relevant_input_products` (`BTreeSet`s), its
`tape_overlaps` and its `product_writes_map`; the last goes through `IndexMap::eq` **and**
`HashMap::eq`, which were both **axioms** in `FunsExternal.lean` until this session.  Both are now
`_eqGo` models in the pairwise-scan style of session 40's `BTreeMap::_eqGo` (sound and total; not
complete, which nothing consumes).  Note that `Iterator::position`'s *model* is what makes
`find_state` total as well: `positionAux` is a total function once the closure is.
-/
import AutomataBuilder.IterPositionSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.OverlapInsertTotalSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev MTSSetT := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PTSM := automata.product_writes_map.ProductToStateMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev VecU := alloc.vec.Vec Std.Usize
abbrev ProdMap := indexmap.map.IndexMap MTP VecU std.hash.random.RandomState
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev TOIdxMap := std.collections.hash.map.HashMap Std.Usize Std.Usize
  std.hash.random.RandomState alloc.alloc.Global

noncomputable abbrev StateEq : TOFSMState → TOFSMState → Result Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.eq

noncomputable abbrev StateNe : TOFSMState → TOFSMState → Result Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.ne

/-! ## §1 The list scans are total -/

/-- `List.allM` of a total predicate is total. -/
theorem allM_total {T : Type _} (f : T → Result Bool) (hf : ∀ x, ∃ b, f x = Result.ok b) :
    ∀ l : List T, ∃ b, List.allM f l = Result.ok b := by
  intro l
  induction l with
  | nil => exact ⟨true, rfl⟩
  | cons a t ih =>
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨b', hb'⟩ := ih
    cases b with
    | false => exact ⟨false, by simp [List.allM, hb, pure_tc_eq]⟩
    | true => exact ⟨b', by simp [List.allM, hb, hb', bind_tc_ok]⟩

theorem setEqGo_total {T : Type _} (inst : core.cmp.PartialEq T T)
    (h : ∀ a b, ∃ c, inst.eq a b = Result.ok c) :
    ∀ (l1 l2 : List T),
      ∃ c, alloc.collections.btree.set.BTreeSet._eqGo inst l1 l2 = Result.ok c := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => exact ⟨true, rfl⟩
    | cons b bs => exact ⟨false, rfl⟩
  | cons a tl ih =>
    intro l2
    cases l2 with
    | nil => exact ⟨false, rfl⟩
    | cons b bs =>
      obtain ⟨c, hc⟩ := h a b
      simp only [alloc.collections.btree.set.BTreeSet._eqGo, hc, Aeneas.Std.bind_ok]
      cases c with
      | false => exact ⟨false, rfl⟩
      | true => exact ih bs

theorem mapEqGo_total {K V : Type _} (instK : core.cmp.PartialEq K K)
    (instV : core.cmp.PartialEq V V)
    (hK : ∀ a b, ∃ c, instK.eq a b = Result.ok c)
    (hV : ∀ a b, ∃ c, instV.eq a b = Result.ok c) :
    ∀ (l1 l2 : List (K × V)),
      ∃ c, alloc.collections.btree.map.BTreeMap._eqGo instK instV l1 l2 = Result.ok c := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => exact ⟨true, rfl⟩
    | cons _ _ => exact ⟨false, rfl⟩
  | cons p ps ih =>
    obtain ⟨k1, v1⟩ := p
    intro l2
    cases l2 with
    | nil => exact ⟨false, rfl⟩
    | cons q qs =>
      obtain ⟨k2, v2⟩ := q
      obtain ⟨c, hc⟩ := hK k1 k2
      simp only [alloc.collections.btree.map.BTreeMap._eqGo, hc, Aeneas.Std.bind_ok]
      cases c with
      | false => exact ⟨false, rfl⟩
      | true =>
        obtain ⟨c', hc'⟩ := hV v1 v2
        simp only [hc', Aeneas.Std.bind_ok]
        cases c' with
        | false => exact ⟨false, rfl⟩
        | true => exact ih qs

theorem indexMapEqGo_total {K : Type _} {V1 : Type _} {V2 : Type _} (instK : core.cmp.Eq K)
    (instV : core.cmp.PartialEq V1 V2)
    (hK : ∀ a b, ∃ c, instK.partialEqInst.eq a b = Result.ok c)
    (hV : ∀ a b, ∃ c, instV.eq a b = Result.ok c) :
    ∀ (l1 : List (K × V1)) (l2 : List (K × V2)),
      ∃ c, indexmap.map.IndexMap._eqGo instK instV l1 l2 = Result.ok c := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => exact ⟨true, rfl⟩
    | cons _ _ => exact ⟨false, rfl⟩
  | cons p ps ih =>
    obtain ⟨k1, v1⟩ := p
    intro l2
    cases l2 with
    | nil => exact ⟨false, rfl⟩
    | cons q qs =>
      obtain ⟨k2, v2⟩ := q
      obtain ⟨c, hc⟩ := hK k1 k2
      simp only [indexmap.map.IndexMap._eqGo, hc, Aeneas.Std.bind_ok]
      cases c with
      | false => exact ⟨false, rfl⟩
      | true =>
        obtain ⟨c', hc'⟩ := hV v1 v2
        simp only [hc', Aeneas.Std.bind_ok]
        cases c' with
        | false => exact ⟨false, rfl⟩
        | true => exact ih qs

theorem hashMapEqGo_total {K : Type _} {V : Type _} (instK : core.cmp.Eq K)
    (instV : core.cmp.PartialEq V V)
    (hK : ∀ a b, ∃ c, instK.partialEqInst.eq a b = Result.ok c)
    (hV : ∀ a b, ∃ c, instV.eq a b = Result.ok c) :
    ∀ (l1 l2 : List (K × V)),
      ∃ c, std.collections.hash.map.HashMap._eqGo instK instV l1 l2 = Result.ok c := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => exact ⟨true, rfl⟩
    | cons _ _ => exact ⟨false, rfl⟩
  | cons p ps ih =>
    obtain ⟨k1, v1⟩ := p
    intro l2
    cases l2 with
    | nil => exact ⟨false, rfl⟩
    | cons q qs =>
      obtain ⟨k2, v2⟩ := q
      obtain ⟨c, hc⟩ := hK k1 k2
      simp only [std.collections.hash.map.HashMap._eqGo, hc, Aeneas.Std.bind_ok]
      cases c with
      | false => exact ⟨false, rfl⟩
      | true =>
        obtain ⟨c', hc'⟩ := hV v1 v2
        simp only [hc', Aeneas.Std.bind_ok]
        cases c' with
        | false => exact ⟨false, rfl⟩
        | true => exact ih qs

/-! ## §2 The element comparisons are total -/

theorem u16Eq_total (a b : Std.U16) : ∃ c, core.cmp.PartialEqU16.eq a b = Result.ok c :=
  ⟨_, rfl⟩

theorem u32Eq_total (a b : Std.U32) : ∃ c, core.cmp.PartialEqU32.eq a b = Result.ok c :=
  ⟨_, rfl⟩

theorem i64Eq_total (a b : Std.I64) : ∃ c, core.cmp.PartialEqI64.eq a b = Result.ok c :=
  ⟨_, rfl⟩

theorem usizeEq_total (a b : Std.Usize) : ∃ c, core.cmp.PartialEqUsize.eq a b = Result.ok c :=
  ⟨_, rfl⟩

theorem eqUsize_total (a b : Std.Usize) :
    ∃ c, core.cmp.EqUsize.partialEqInst.eq a b = Result.ok c :=
  usizeEq_total a b

theorem pairEq_total {U T : Type _} (i1 : core.cmp.PartialEq U U) (i2 : core.cmp.PartialEq T T)
    (h1 : ∀ a b, ∃ c, i1.eq a b = Result.ok c) (h2 : ∀ a b, ∃ c, i2.eq a b = Result.ok c)
    (p q : U × T) : ∃ c, Pair.Insts.CoreCmpPartialEqPair.eq i1 i2 p q = Result.ok c := by
  obtain ⟨a1, a2⟩ := p
  obtain ⟨b1, b2⟩ := q
  obtain ⟨c, hc⟩ := h1 a1 b1
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, hc, Aeneas.Std.bind_ok]
  cases c with
  | false => exact ⟨false, rfl⟩
  | true => exact h2 a2 b2

theorem mtsEq_total (a b : MTState) :
    ∃ c, automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq a b
      = Result.ok c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq
  split <;> exact ⟨_, rfl⟩

theorem termEq_total (a b : MTT) :
    ∃ c, automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq a b
      = Result.ok c := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  unfold automata.terms_multitape.MultiTapeTerm.Insts.CoreCmpPartialEqMultiTapeTerm.eq
  split
  · exact pairEq_total core.cmp.PartialEqU16 core.cmp.PartialEqU32
      u16Eq_total u32Eq_total _ _ |>.imp (fun c hc => by simpa using hc)
  · exact ⟨false, rfl⟩

theorem mtpEq_total (p q : MTP) :
    ∃ c, automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct.eq p q
      = Result.ok c := by
  unfold automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct.eq
  simp only [alloc.vec.partial_eq.PartialEqVec.eq]
  by_cases hl : p._terms.length = q._terms.length
  · rw [if_pos hl]
    exact allM_total _ (fun x => termEq_total x.1 x.2)
      (List.zip p._terms.val q._terms.val)
  · rw [if_neg hl]
    exact ⟨false, rfl⟩


/-! ## §3 The instance-level comparisons -/

theorem setEq_total {T : Type _} {A : Type _} (inst : core.cmp.PartialEq T T)
    (h : ∀ a b, ∃ c, inst.eq a b = Result.ok c) (ac : core.alloc.AllocatorClone A)
    (a b : alloc.collections.btree.set.BTreeSet T A) :
    ∃ c, alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq inst ac a b
      = Result.ok c := by
  unfold alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
  exact setEqGo_total inst h a.elems b.elems

theorem mapEq_total {K V : Type _} {A : Type _} (instK : core.cmp.PartialEq K K)
    (instV : core.cmp.PartialEq V V) (hK : ∀ a b, ∃ c, instK.eq a b = Result.ok c)
    (hV : ∀ a b, ∃ c, instV.eq a b = Result.ok c) (ac : core.alloc.AllocatorClone A)
    (a b : alloc.collections.btree.map.BTreeMap K V A) :
    ∃ c, alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq instK instV ac a b
      = Result.ok c := by
  unfold alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
  exact mapEqGo_total instK instV hK hV a.entries b.entries

theorem stateSetEq_total (a b : MTSSetT) :
    ∃ c, alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok c :=
  setEq_total _ mtsEq_total _ a b

theorem productSetEq_total (a b : BSSet) :
    ∃ c, alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok c :=
  setEq_total _ mtpEq_total _ a b

theorem writeMapEq_total (a b : WriteMap) :
    ∃ c, alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq core.cmp.PartialEqU16
      core.cmp.PartialEqU32 alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok c :=
  mapEq_total _ _ u16Eq_total u32Eq_total _ a b

theorem offMapEq_total (a b : OffMap) :
    ∃ c, alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq core.cmp.PartialEqI64
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok c :=
  mapEq_total _ _ i64Eq_total stateSetEq_total _ a b

theorem overlapsMapEq_total (a b : alloc.collections.btree.map.BTreeMap MTState OffMap
    alloc.alloc.Global) :
    ∃ c, alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      (alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap core.cmp.PartialEqI64
        (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok c :=
  mapEq_total _ _ mtsEq_total offMapEq_total _ a b

theorem overlapsEq_total (a b : TO) :
    ∃ c, automata.tape_overlaps.TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq a b
      = Result.ok c := by
  unfold automata.tape_overlaps.TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq
  simpa only [Aeneas.Std.bind_ok] using overlapsMapEq_total a.overlaps b.overlaps

theorem indexMapEq_total (a b : indexmap.map.IndexMap MTP WriteMap
    std.hash.random.RandomState) :
    ∃ c, indexmap.map.IndexMap.Insts.CoreCmpPartialEqIndexMap.eq
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      (alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap core.cmp.PartialEqU16
        core.cmp.PartialEqU32 alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher a b = Result.ok c := by
  unfold indexmap.map.IndexMap.Insts.CoreCmpPartialEqIndexMap.eq
  refine indexMapEqGo_total _ _ ?_ (fun x y => writeMapEq_total x y) a.entries b.entries
  intro x y
  simpa only [automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq] using mtpEq_total x y

theorem productHashMapEq_total (a b : std.collections.hash.map.HashMap MTP MTP
    std.hash.random.RandomState alloc.alloc.Global) :
    ∃ c, std.collections.hash.map.HashMap.Insts.CoreCmpPartialEqHashMap.eq
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq
      automata.terms_multitape.MultiTapeProduct.Insts.CoreHashHash
      automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpPartialEqMultiTapeProduct
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher a b = Result.ok c := by
  unfold std.collections.hash.map.HashMap.Insts.CoreCmpPartialEqHashMap.eq
  refine hashMapEqGo_total _ _ ?_ (fun x y => mtpEq_total x y) a.entries b.entries
  intro x y
  simpa only [automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpEq] using mtpEq_total x y

theorem ptsmEq_total (a b : PTSM) :
    ∃ c, automata.product_writes_map.ProductToStateMap.Insts.CoreCmpPartialEqProductToStateMap.eq
      a b = Result.ok c := by
  unfold automata.product_writes_map.ProductToStateMap.Insts.CoreCmpPartialEqProductToStateMap.eq
  obtain ⟨c, hc⟩ := indexMapEq_total a.prod_to_state_map b.prod_to_state_map
  simp only [hc, Aeneas.Std.bind_ok]
  cases c with
  | false => exact ⟨false, rfl⟩
  | true => exact productHashMapEq_total a.products b.products

theorem pwmEq_total (a b : PWM) :
    ∃ c, automata.product_writes_map.ProductWritesMap.Insts.CoreCmpPartialEqProductWritesMap.eq a b
      = Result.ok c := by
  unfold automata.product_writes_map.ProductWritesMap.Insts.CoreCmpPartialEqProductWritesMap.eq
  exact ptsmEq_total a.prod_to_state_map b.prod_to_state_map

theorem stateEq_total (a b : TOFSMState) : ∃ c, StateEq a b = Result.ok c := by
  unfold StateEq
    automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState.eq
  obtain ⟨c, hc⟩ := stateSetEq_total a.all_states b.all_states
  simp only [hc, Aeneas.Std.bind_ok]
  cases c with
  | false => exact ⟨false, rfl⟩
  | true =>
    obtain ⟨c1, hc1⟩ := productSetEq_total a.relevant_input_products b.relevant_input_products
    simp only [hc1, Aeneas.Std.bind_ok]
    cases c1 with
    | false => exact ⟨false, rfl⟩
    | true =>
      obtain ⟨c2, hc2⟩ := overlapsEq_total a.tape_overlaps b.tape_overlaps
      simp only [hc2, Aeneas.Std.bind_ok]
      cases c2 with
      | false => exact ⟨false, rfl⟩
      | true => exact pwmEq_total a.product_writes_map b.product_writes_map

theorem stateNe_total (a b : TOFSMState) : ∃ c, StateNe a b = Result.ok c := by
  have h : StateNe a b = core.cmp.PartialEq.ne.default StateEq a b := rfl
  rw [h]
  unfold core.cmp.PartialEq.ne.default
  obtain ⟨c, hc⟩ := stateEq_total a b
  simp only [StateEq] at hc
  simp only [hc, Aeneas.Std.bind_ok, pure_tc_eq, Result.ok.injEq]
  cases c with
  | false => exact ⟨true, by simp⟩
  | true => exact ⟨false, by simp⟩


/-! ## §4 `Slice::Iter::position` and `find_state` are total -/

abbrev AuxName :=
  @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.positionAux

abbrev PosName :=
  @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position

noncomputable abbrev FindClosure := automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state.closure

noncomputable abbrev FindFnMut : core.ops.function.FnMut FindClosure TOFSMState Bool :=
  automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state.closure.Insts.CoreOpsFunctionFnMutTupleShared0TapeOverlapsFSMStateBool

theorem positionAux_total {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (h : ∀ (f : F) (x : T), ∃ (b : Bool) (f' : F), inst.call_mut f x = Result.ok (b, f')) :
    ∀ (l : List T) (f : F) (n : Nat),
      ∃ (o : Option Nat) (f' : F) (c : Nat), AuxName inst l f n = Result.ok (o, f', c) := by
  intro l
  induction l with
  | nil => intro f n; exact ⟨none, f, 0, rfl⟩
  | cons x xs ih =>
    intro f n
    obtain ⟨b, f₁, hb⟩ := h f x
    simp only [AuxName,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.positionAux, hb,
      Aeneas.Std.bind_ok]
    cases b with
    | true => exact ⟨some n, f₁, 1, rfl⟩
    | false =>
      obtain ⟨o, f', c, hc⟩ := ih f₁ (n + 1)
      simp only [hc, Aeneas.Std.bind_ok]
      exact ⟨o, f', c + 1, rfl⟩

theorem position_total {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (h : ∀ (f : F) (x : T), ∃ (b : Bool) (f' : F), inst.call_mut f x = Result.ok (b, f'))
    (it : core.slice.iter.Iter T) (f : F) :
    ∃ (o : Option Std.Usize) (it' : core.slice.iter.Iter T),
      PosName inst it f = Result.ok (o, it') := by
  obtain ⟨o, f', c, hc⟩ := positionAux_total inst h (it.slice.val.drop it.i) f 0
  refine ⟨Option.map
    (fun n => UScalar.ofNatCore (n % 2 ^ UScalarTy.Usize.numBits)
      (Nat.mod_lt _ (pow_pos (by decide) _))) o, { it with i := it.i + c }, ?_⟩
  simp only [PosName,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position, hc,
    Aeneas.Std.bind_ok]

/-- The closure `find_state` hands to `position` is total: it is `StateEq` against the query. -/
theorem findClosure_total (f : FindClosure) (x : TOFSMState) :
    ∃ (b : Bool) (f' : FindClosure), FindFnMut.call_mut f x = Result.ok (b, f') := by
  rw [AutomataBuilder.IterPositionSpecs.findStateClosure_call_mut]
  obtain ⟨c, hc⟩ := stateEq_total x f
  simp only [hc, Aeneas.Std.bind_ok]
  exact ⟨c, f, rfl⟩

theorem findState_total (fsm : TOFSM) (val : TOFSMState) :
    ∃ o, automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok o := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state
  simp only [core.slice.Slice.iter, Result.ok.injEq]
  obtain ⟨o, it', ho⟩ :=
    position_total FindFnMut findClosure_total
      { slice := alloc.vec.Vec.deref fsm.fsm_states, i := 0 } val
  simp only [ho, Aeneas.Std.bind_ok]
  exact ⟨o, rfl⟩

/-! ## §5 The `HashMap` and `Vec` operations `insert` performs -/

/-- `HashMap::_getGo` is total, for a total key equality. -/
theorem hashMapGetGo_total {K V Q : Type _} (borrow : core.borrow.Borrow K Q)
    (hb : ∀ k : K, ∃ q : Q, borrow.borrow k = Result.ok q)
    (eq : core.cmp.Eq Q) (heq : ∀ a b : Q, ∃ c, eq.partialEqInst.eq a b = Result.ok c)
    (q : Q) :
    ∀ (es : List (K × V)),
      ∃ o, std.collections.hash.map.HashMap._getGo borrow eq q es = Result.ok o := by
  intro es
  induction es with
  | nil => exact ⟨none, rfl⟩
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨q', hq'⟩ := hb k'
    obtain ⟨c, hc⟩ := heq q' q
    have hstep : std.collections.hash.map.HashMap._getGo borrow eq q ((k', v') :: rest)
        = Aeneas.Std.bind (borrow.borrow k') (fun q'' =>
            Aeneas.Std.bind (eq.partialEqInst.eq q'' q) (fun b =>
              if b then Result.ok (some v')
              else std.collections.hash.map.HashMap._getGo borrow eq q rest)) := rfl
    rw [hstep, hq', Aeneas.Std.bind_ok, hc, Aeneas.Std.bind_ok]
    cases c with
    | true => exact ⟨some v', by simp⟩
    | false =>
      obtain ⟨o, ho⟩ := ih
      exact ⟨o, by simp [ho]⟩

/-- `HashMap::_insertGo` is total, for a total key equality. -/
theorem hashMapInsertGo_total {K V : Type _} (eq : core.cmp.Eq K)
    (heq : ∀ a b : K, ∃ c, eq.partialEqInst.eq a b = Result.ok c) (k : K) (v : V) :
    ∀ (es : List (K × V)),
      ∃ p, std.collections.hash.map.HashMap._insertGo eq k v es = Result.ok p := by
  intro es
  induction es with
  | nil => exact ⟨(none, [(k, v)]), rfl⟩
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    obtain ⟨p, hp⟩ := ih
    obtain ⟨a, b⟩ := p
    obtain ⟨c, hc⟩ := heq k k'
    have hstep : std.collections.hash.map.HashMap._insertGo eq k v ((k', v') :: rest)
        = Aeneas.Std.bind (eq.partialEqInst.eq k k') (fun b =>
            if b then Result.ok (some v', (k', v) :: rest)
            else Aeneas.Std.bind
              (std.collections.hash.map.HashMap._insertGo eq k v rest)
              fun pr => Result.ok (pr.1, (k', v') :: pr.2)) := rfl
    rw [hstep, hc, Aeneas.Std.bind_ok]
    cases c with
    | true => exact ⟨(some v', (k', v) :: rest), by simp⟩
    | false => exact ⟨(a, (k', v') :: b), by simp [hp]⟩

/-- `HashMap::get` on `next_fsm_states` is total. -/
theorem hashMapGet_total (m : TOIdxMap) (q : Std.Usize) :
    ∃ o, std.collections.hash.map.HashMap.get core.cmp.EqUsize Usize.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket Std.Usize) Usize.Insts.CoreHashHash core.cmp.EqUsize m q
      = Result.ok o := by
  simp only [std.collections.hash.map.HashMap.get]
  exact hashMapGetGo_total (core.borrow.Borrow.Blanket Std.Usize)
    (fun k => ⟨k, rfl⟩) core.cmp.EqUsize eqUsize_total q m.entries

/-- `HashMap::insert` on `next_fsm_states` is total. -/
theorem hashMapInsert_total (m : TOIdxMap) (k v : Std.Usize) :
    ∃ r, std.collections.hash.map.HashMap.insert core.cmp.EqUsize Usize.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v = Result.ok r := by
  obtain ⟨p, hp⟩ := hashMapInsertGo_total core.cmp.EqUsize eqUsize_total k v m.entries
  exact ⟨(p.1, { entries := p.2 }),
    by simp only [std.collections.hash.map.HashMap.insert, hp, Aeneas.Std.bind_ok]⟩

theorem vecIndex_total {α : Type _} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    ∃ x : α, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  refine ⟨v.val[i.val], ?_⟩
  exact AutomataBuilder.ComboStepTotalSpecs.vec_index_eq_of_getElem?
    (v := v) (i := i) (x := v.val[i.val]) (List.getElem?_eq_getElem h)

theorem vecPush_total {α : Type _} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ Std.Usize.max) :
    ∃ v' : alloc.vec.Vec α, alloc.vec.Vec.push v x = Result.ok v' :=
  AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq v x h |>.imp (fun _ hh => hh.1)


/-! ## §6 `insert`'s totality -/

/-- A successful `HashMap::_getGo` returns a *stored* value (the key it matched need not be
recovered). -/
theorem hashMapGetGo_some_mem {K V Q : Type _} (borrow : core.borrow.Borrow K Q)
    (eq : core.cmp.Eq Q) (q : Q) :
    ∀ (es : List (K × V)) (v : V),
      std.collections.hash.map.HashMap._getGo borrow eq q es = Result.ok (some v) →
      ∃ k, (k, v) ∈ es := by
  intro es
  induction es with
  | nil => intro v h; simp only [std.collections.hash.map.HashMap._getGo] at h; simp at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h
    have hstep : std.collections.hash.map.HashMap._getGo borrow eq q ((k', v') :: rest)
        = Aeneas.Std.bind (borrow.borrow k') (fun q'' =>
            Aeneas.Std.bind (eq.partialEqInst.eq q'' q) (fun b =>
              if b then Result.ok (some v')
              else std.collections.hash.map.HashMap._getGo borrow eq q rest)) := rfl
    rw [hstep] at h
    obtain ⟨q', hq', h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b, hb, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true =>
      rw [if_pos rfl] at h
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨k', List.mem_cons_self ..⟩
    | false =>
      rw [if_neg (by simp)] at h
      obtain ⟨k, hk⟩ := ih v h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

theorem usizeSub_total {a b : Std.Usize} (h : b.val ≤ a.val) :
    ∃ c, a - b = Result.ok c := by
  have hs : (a - b : Result Std.Usize) = UScalar.sub a b := rfl
  rw [hs]
  unfold UScalar.sub
  rw [if_neg (by omega)]
  exact ⟨_, rfl⟩

/-- `RangeInv`: every successor index stored in `next_fsm_states` is an index of `fsm_states`. -/
def RangeInv (fsm : TOFSM) : Prop :=
  ∀ (k v : Std.Usize), (k, v) ∈ fsm.next_fsm_states.entries → v.val < fsm.fsm_states.val.length

/-- `VecBound`: the state list can still be pushed onto. -/
def VecBound (fsm : TOFSM) : Prop :=
  fsm.fsm_states.val.length < Std.Usize.max

/-- `propagate_to_prod_to_fsm_states` returns a record that differs only in the trie and the
product map, so both the state list and the successor map are the ones it was handed. -/
theorem fsm_propagate_frame_all (self : TOFSM) (index : Std.Usize) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states self index
      = Result.ok self') :
    ∃ (mtpt : automata.multi_tape_product_trie.MultiTapeProductTrie)
      (im : indexmap.map.IndexMap MTP (alloc.vec.Vec Std.Usize)
        std.hash.random.RandomState),
      self' = { self with all_products_trie := mtpt, prod_to_fsm_states := im } := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states at h
  obtain ⟨a1, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a4, h4, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a5, h5, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a6, h6, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨mtpt, im⟩ := a6
  exact ⟨mtpt, im, (Result.ok_injective h).symm⟩

theorem fsm_propagate_next (self : TOFSM) (index : Std.Usize) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states self index
      = Result.ok self') :
    self'.next_fsm_states = self.next_fsm_states := by
  obtain ⟨mtpt, im, he⟩ := fsm_propagate_frame_all self index self' h
  rw [he]

/-- The keys `_insertGo` writes: the old bindings, plus the new one. -/
theorem insertGo_mem {K V : Type _} (eq : core.cmp.Eq K)
    (hk : ∀ x y : K, eq.partialEqInst.eq x y = Result.ok true → x = y) (k : K) (v : V) :
    ∀ (es : List (K × V)) (o : Option V) (es' : List (K × V)),
      std.collections.hash.map.HashMap._insertGo eq k v es = Result.ok (o, es') →
      ∀ p ∈ es', p ∈ es ∨ p = (k, v) := by
  intro es
  induction es with
  | nil =>
    intro o es' h p hp
    simp only [std.collections.hash.map.HashMap._insertGo, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inr (by simpa using hp)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro o es' h p hp
    have hstep : std.collections.hash.map.HashMap._insertGo eq k v ((k', v') :: rest)
        = Aeneas.Std.bind (eq.partialEqInst.eq k k') (fun b =>
            if b then Result.ok (some v', (k', v) :: rest)
            else Aeneas.Std.bind
              (std.collections.hash.map.HashMap._insertGo eq k v rest)
              fun pr => Result.ok (pr.1, (k', v') :: pr.2)) := rfl
    rw [hstep] at h
    obtain ⟨b, hb, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases b with
    | true =>
      rw [if_pos rfl] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hkk : k' = k := (hk k k' hb).symm
      rcases List.mem_cons.mp hp with heq | h1
      · exact Or.inr (by rw [heq, hkk])
      · exact Or.inl (List.mem_cons_of_mem _ h1)
    | false =>
      rw [if_neg (by simp)] at h
      obtain ⟨p', hp', h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨a, b⟩ := p'
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      rcases List.mem_cons.mp hp with heq | h1
      · exact Or.inl (by rw [heq]; exact List.mem_cons_self ..)
      · rcases ih a b hp' (p := p) h1 with h3 | h3
        · exact Or.inl (List.mem_cons_of_mem _ h3)
        · exact Or.inr h3

/-- A `find_state` index is an index of the state list. -/
theorem findState_bound (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx)) :
    idx.val < fsm.fsm_states.val.length := by
  obtain ⟨st, hst, -⟩ := AutomataBuilder.IterPositionSpecs.findStateIndex_spec fsm val idx h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hst
  exact hlt


/-- The per-product index lists of `prod_to_fsm_states` have room for `k` more pushes. -/
def prodListRoom (im : ProdMap) (k : Nat) : Prop :=
  ∀ (key : MTP) (v : VecU), (key, v) ∈ im.entries → v.val.length + k ≤ Std.Usize.max

/-- `MultiTapeProductTrie::insert_product` is total — **the residue of `PropagateTotal`**
(`OverlapPropagateTotalSpecs`): `group_path_from_product` + `_insert_group_path`, five nested
loops with their own `Vec::push`es. -/
def InsertProductTotal : Prop :=
  ∀ (t : Trie) (p : MTP),
    ∃ t', automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p
      = Result.ok t'

/-- The run-level bounds `propagate_to_prod_to_fsm_states` needs at `index`: the state there has at
most `Usize.max` products, and every per-product index list has room for as many pushes. -/
def PropRoomAt (fsm : TOFSM) (index : Std.Usize) : Prop :=
  ∀ (st : TOFSMState),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice TOFSMState) fsm.fsm_states index
      = Result.ok st →
    st.product_writes_map.prod_to_state_map.prod_to_state_map.entries.length ≤ Std.Usize.max ∧
    prodListRoom fsm.prod_to_fsm_states
      st.product_writes_map.prod_to_state_map.prod_to_state_map.entries.length

/-- `propagate_to_prod_to_fsm_states` is total, under **only** the two run-level bounds
(`OverlapPropagateTotalSpecs.propagate_total` proves it from the body):

* the index must be in range for `fsm_states` (`Vec::index`) — the caller has it;
* `PropRoomAt fsm index`: the per-product index lists have room for as many pushes as the state at
  `index` has products (a *run-level* bound, like `VecBound`: `Vec::push` into those lists is not
  length-preserving, so no inductive invariant survives).

The trie insertion (`InsertProductTotal`, session 43–46) is no longer a hypothesis: it is proved
by `InsertProductTotalSpecs.insertProductTotal`, and the unconditional instance of this definition
is `InsertProductTotalSpecs.propagateTotal`. -/
def PropagateTotal : Prop :=
  ∀ (fsm : TOFSM) (i : Std.Usize), i.val < fsm.fsm_states.val.length → PropRoomAt fsm i →
    ∃ fsm',
      automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states fsm i
        = Result.ok fsm'

/-- **`TapeOverlapsFSM::insert` is total** on an FSM with `RangeInv` (every stored successor is
an index of the state list) and `VecBound` (the state list can still be pushed onto), provided
`propagate_to_prod_to_fsm_states` is total (which is the one residue left, `PropagateTotal`).

This is the honest form of `hins`: session 40's finding 4 says the unconditional statement is
false (`existing_next_index` is `Vec::index`ed out of a hash map, and `Vec::push` overflows at
`Usize.max`). -/
theorem fsm_insert_total (self : TOFSM) (state_index : Std.Usize) (next_state : TOFSMState)
    (hrange : RangeInv self) (hlen : VecBound self) (hprop : PropagateTotal)
    (hroom : ∀ (fsm : TOFSM) (i : Std.Usize), PropRoomAt fsm i) :
    ∃ (r : core.result.Result (Std.Usize × Bool)
        automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self state_index next_state
        = Result.ok (r, fsm') ∧ RangeInv fsm' := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.insert
  dsimp only
  split
  · exact ⟨_, _, rfl, hrange⟩
  · obtain ⟨o, ho⟩ := hashMapGet_total self.next_fsm_states state_index
    rw [ho, Aeneas.Std.bind_ok]
    cases o with
    | none =>
      simp only []
      obtain ⟨o1, ho1⟩ := findState_total self next_state
      rw [ho1, Aeneas.Std.bind_ok]
      cases o1 with
      | none =>
        simp only []
        have hbound : self.fsm_states.val.length + 1 ≤ Std.Usize.max := by
          have := hlen
          unfold VecBound at this
          omega
        obtain ⟨v1, hv1⟩ := vecPush_total self.fsm_states next_state hbound
        have hlenv : 1 ≤ (alloc.vec.Vec.len v1).val := by
          rw [alloc.vec.Vec.len_val]
          show 1 ≤ v1.val.length
          rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hv1]
          simp
        obtain ⟨ni, hni⟩ := usizeSub_total (a := alloc.vec.Vec.len v1) (b := 1#usize) hlenv
        obtain ⟨r, hr⟩ := hashMapInsert_total self.next_fsm_states state_index ni
        obtain ⟨o2, hm⟩ := r
        have hpv : v1.val.length = self.fsm_states.val.length + 1 := by
          rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hv1]
          simp
        have hnival : ni.val = v1.val.length - 1 := by
          have h1' := AutomataBuilder.OverlapAccFixpointSpecs.Usize_sub_val_of_ok hni
          rw [alloc.vec.Vec.len_val] at h1'
          exact h1'
        have hv1pos : 1 ≤ v1.val.length := by
          rw [alloc.vec.Vec.len_val] at hlenv
          exact hlenv
        obtain ⟨fsm1, hfsm1⟩ := hprop { self with fsm_states := v1, next_fsm_states := hm } ni
          (by show ni.val < v1.val.length; omega) (hroom _ _)
        rw [hv1]
        simp only [Aeneas.Std.bind_ok]
        rw [hni]
        simp only [Aeneas.Std.bind_ok]
        show ∃ (r : core.result.Result (Std.Usize × Bool)
              automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
            (do
              let (_, hm') ← std.collections.hash.map.HashMap.insert core.cmp.EqUsize
                Usize.Insts.CoreHashHash
                std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
                self.next_fsm_states state_index ni
              let self1 ← automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states
                { self with fsm_states := v1, next_fsm_states := hm' } ni
              Result.ok (core.result.Result.Ok (ni, true), self1)) = Result.ok (r, fsm') ∧
            RangeInv fsm'
        rw [hr, Aeneas.Std.bind_ok]
        show ∃ (r : core.result.Result (Std.Usize × Bool)
              automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
            (do
              let self1 ← automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states
                { self with fsm_states := v1, next_fsm_states := hm } ni
              Result.ok (core.result.Result.Ok (ni, true), self1)) = Result.ok (r, fsm') ∧
            RangeInv fsm'
        rw [hfsm1, Aeneas.Std.bind_ok]
        refine ⟨_, _, rfl, ?_⟩
        have hnext : fsm1.next_fsm_states = hm :=
          fsm_propagate_next _ ni fsm1 hfsm1
        have hframe : fsm1.fsm_states = v1 :=
          AutomataBuilder.OverlapKeyFSMSpecs.fsm_propagate_frame _ ni fsm1 hfsm1
        obtain ⟨pr, hpr, h2⟩ :=
          AutomataBuilder.ResultLaws.bind_eq_ok (by
            simpa only [std.collections.hash.map.HashMap.insert] using hr)
        obtain ⟨o3, es3⟩ := pr
        simp only [Result.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨-, rfl⟩ := h2
        intro k val hkv
        rw [hnext] at hkv
        rw [hframe]
        have hk := insertGo_mem core.cmp.EqUsize (fun x y hxy => by simpa using hxy)
          state_index ni self.next_fsm_states.entries o3 es3 hpr (k, val) hkv
        rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hv1]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rcases hk with hk | hk
        · have h2 := hrange k val hk
          omega
        · obtain ⟨-, rfl⟩ := hk
          show ni.val < self.fsm_states.val.length + 1
          omega
      | some index =>
        obtain ⟨r, hr⟩ := hashMapInsert_total self.next_fsm_states state_index index
        obtain ⟨o2, hm⟩ := r
        have hbound : index.val < self.fsm_states.val.length :=
          findState_bound self next_state index ho1
        obtain ⟨fsm1, hfsm1⟩ := hprop { self with next_fsm_states := hm } index
          (by simpa using hbound) (hroom _ _)
        rw [Aeneas.Std.bind_ok]
        show ∃ (r : core.result.Result (Std.Usize × Bool)
              automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
            (do
              let (_, hm') ← std.collections.hash.map.HashMap.insert core.cmp.EqUsize
                Usize.Insts.CoreHashHash
                std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
                self.next_fsm_states state_index index
              let self1 ← automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states
                { self with next_fsm_states := hm' } index
              Result.ok (core.result.Result.Ok (index, true), self1)) = Result.ok (r, fsm') ∧
            RangeInv fsm'
        rw [hr, Aeneas.Std.bind_ok]
        show ∃ (r : core.result.Result (Std.Usize × Bool)
              automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
            (do
              let self1 ← automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states
                { self with next_fsm_states := hm } index
              Result.ok (core.result.Result.Ok (index, true), self1)) = Result.ok (r, fsm') ∧
            RangeInv fsm'
        rw [hfsm1, Aeneas.Std.bind_ok]
        refine ⟨_, _, rfl, ?_⟩
        have hnext : fsm1.next_fsm_states = hm :=
          fsm_propagate_next
            { fsm_states := self.fsm_states, next_fsm_states := hm,
              all_products_trie := self.all_products_trie,
              prod_to_fsm_states := self.prod_to_fsm_states } index fsm1 hfsm1
        have hframe : fsm1.fsm_states = self.fsm_states :=
          AutomataBuilder.OverlapKeyFSMSpecs.fsm_propagate_frame
            { fsm_states := self.fsm_states, next_fsm_states := hm,
              all_products_trie := self.all_products_trie,
              prod_to_fsm_states := self.prod_to_fsm_states } index fsm1 hfsm1
        obtain ⟨pr, hpr, h2⟩ :=
          AutomataBuilder.ResultLaws.bind_eq_ok (by
            simpa only [std.collections.hash.map.HashMap.insert] using hr)
        obtain ⟨o3, es3⟩ := pr
        simp only [Result.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨-, rfl⟩ := h2
        intro k val hkv
        rw [hnext] at hkv
        rw [hframe]
        have hk := insertGo_mem core.cmp.EqUsize (fun x y hxy => by simpa using hxy)
          state_index index self.next_fsm_states.entries o3 es3 hpr (k, val) hkv
        rcases hk with hk | hk
        · exact hrange k val hk
        · obtain ⟨-, rfl⟩ := hk
          exact hbound
    | some existing =>
      simp only []
      have hgetsome : std.collections.hash.map.HashMap.get core.cmp.EqUsize
          Usize.Insts.CoreHashHash
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
          (core.borrow.Borrow.Blanket Std.Usize) Usize.Insts.CoreHashHash core.cmp.EqUsize
          self.next_fsm_states state_index = Result.ok (some existing) := ho
      obtain ⟨k, hk⟩ := hashMapGetGo_some_mem (core.borrow.Borrow.Blanket Std.Usize)
        core.cmp.EqUsize state_index self.next_fsm_states.entries existing (by
          simpa only [std.collections.hash.map.HashMap.get] using hgetsome)
      obtain ⟨tof, htof⟩ := vecIndex_total self.fsm_states existing (hrange k existing hk)
      rw [htof, Aeneas.Std.bind_ok]
      obtain ⟨b, hb⟩ := stateNe_total tof next_state
      have hb' : core.cmp.PartialEq.ne.trait_default
          automata.tape_overlaps_fsm.TapeOverlapsFSMState.Insts.CoreCmpPartialEqTapeOverlapsFSMState
          tof next_state = Result.ok b := hb
      rw [hb', Aeneas.Std.bind_ok]
      cases b with
      | true =>
        exact ⟨core.result.Result.Err
          (automata.tape_overlaps_fsm.TapeOverlapsFSMError.ConflictingNextState state_index), self,
          by simp, hrange⟩
      | false =>
        exact ⟨core.result.Result.Ok (existing, false), self, by simp, hrange⟩


/-- **`hins`, conditional on the two invariants and on `PropagateTotal`** (handover item 2c). -/
theorem hins_of_rangeInv (self : TOFSM) (idx : Std.Usize) (val : TOFSMState)
    (hrange : RangeInv self) (hlen : VecBound self) (hprop : PropagateTotal)
    (hroom : ∀ (fsm : TOFSM) (i : Std.Usize), PropRoomAt fsm i) :
    ∃ (r : core.result.Result (Std.Usize × Bool)
        automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx val = Result.ok (r, fsm') := by
  obtain ⟨r, fsm', h1, -⟩ := fsm_insert_total self idx val hrange hlen hprop hroom
  exact ⟨r, fsm', h1⟩

/-- **`insert` preserves `RangeInv`** (the invariant the fixpoint's loop has to carry, handover
item 2d). -/
theorem insert_rangeInv (self : TOFSM) (idx : Std.Usize) (val : TOFSMState)
    (hrange : RangeInv self) (hlen : VecBound self) (hprop : PropagateTotal)
    (hroom : ∀ (fsm : TOFSM) (i : Std.Usize), PropRoomAt fsm i) :
    ∃ (r : core.result.Result (Std.Usize × Bool)
        automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm' : TOFSM),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx val = Result.ok (r, fsm') ∧
        RangeInv fsm' :=
  fsm_insert_total self idx val hrange hlen hprop hroom

end AutomataBuilder.OverlapInsertTotalSpecs
