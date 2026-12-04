/-
The container operations of the remap, instantiated at the remap's key types.

`insert_overlap_path_loop` writes four containers:

* `BTreeSet<Vec MultiTapeState>` (the void / halt path sets) - via `btreeSet_insert_eq`,
  with `vec_totalOrd` and `vec_cmpEq`;
* `IndexMap<Vec MultiTapeState, u32>` (path → counter);
* `HashMap<u32, Vec MultiTapeState>` (counter → path).

`IndexMap::contains_key` (the guard of `insert_overlap_path`) uses the `Equivalent`
instance, which is the blanket impl `remap_equivalent_eq` proved earlier.
-/
import AutomataBuilder.VecOrdSpecs
import AutomataBuilder.BTreeEntrySpecs
import AutomataBuilder.IndexMapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.IndexMapSpecs AutomataBuilder.VecOrdSpecs
open AutomataBuilder.BTreeEntrySpecs AutomataBuilder.MapSpecs

noncomputable section

namespace AutomataBuilder.RemapContainerSpecs

/-- The key equality of the remap's path maps. -/
def pathEq (a b : alloc.vec.Vec automata.terms_multitape.MultiTapeState) : Bool :=
  eqList mtStateBEq a.val b.val

/-- The `Ord` instance the remap's `BTreeSet`s use. -/
abbrev pathOrd : core.cmp.Ord (alloc.vec.Vec automata.terms_multitape.MultiTapeState) :=
  alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
    automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd

/-- `pathEq` agrees with the `Vec` comparison. -/
theorem pathOrd_cmpEq : CmpEq pathOrd pathEq := vec_cmpEq

/-- `BTreeSet::insert` for the remap's path sets. -/
theorem btreeSet_insert_path
    (s : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (t : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    alloc.collections.btree.set.BTreeSet.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone pathOrd s t =
      Result.ok ((setInsertBy pathEq t s.elems).1,
        { elems := (setInsertBy pathEq t s.elems).2 }) :=
  btreeSet_insert_eq _ pathOrd vec_totalOrd pathEq pathOrd_cmpEq s t

/-- `IndexMap::insert` for the path → counter map. -/
theorem indexmap_insert_path
    (m : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      Std.U32 std.hash.random.RandomState)
    (k : alloc.vec.Vec automata.terms_multitape.MultiTapeState) (v : Std.U32) :
    indexmap.map.IndexMap.insert
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreHashHash)
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v =
      Result.ok ((insertEq pathEq k v m.entries).1,
        { entries := (insertEq pathEq k v m.entries).2 }) :=
  indexmap_insert_eq _ _ _ pathEq (fun a b => vecMTState_eq a b) m k v

/-- `IndexMap::contains_key` for the path → counter map. -/
theorem indexmap_contains_key_path
    (m : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      Std.U32 std.hash.random.RandomState)
    (q : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    indexmap.map.IndexMap.contains_key
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreHashHash)
        (equivalent.Equivalent.Blanket
          (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
          (core.borrow.Borrow.Blanket (alloc.vec.Vec
            automata.terms_multitape.MultiTapeState))) m q =
      Result.ok (containsEq pathEq q m.entries) :=
  indexmap_contains_key_eq _ _ _ pathEq (fun a b => remap_equivalent_eq a b) m q

/-- `HashMap::insert` for the counter → path map. -/
theorem hashmap_insert_path
    (m : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (k : Std.U32) (v : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher m k v =
      Result.ok ((insertEq (fun a b : Std.U32 => decide (a = b)) k v m.entries).1,
        { entries := (insertEq (fun a b : Std.U32 => decide (a = b)) k v m.entries).2 }) :=
  hashmap_insert_eq _ _ _ _ (fun a b => u32_eqInst a b) m k v

end AutomataBuilder.RemapContainerSpecs
