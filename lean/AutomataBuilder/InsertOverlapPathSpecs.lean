/-
The spec of `insert_overlap_path_loop` (the cycle-detecting classification loop of the
remap).

The loop walks the state path and checks that every element's tape number occurs in
`tape_nos`; if all do, the path is classified at the end:

* a halt path (some element's cell state is `HALT_STATE`) is inserted into `halt_state_paths`;
* a void path (all cell states are `VOID_STATE`) is inserted into `void_state_paths`;
* otherwise the path is a "normal" path: it gets the fresh counter `remap_counter_end`
  and is stored in both remap maps.

The classification is written as a pure function (`classify`) on the remap's four
containers, so the postcondition of the loop is a *content* statement. The error branch
(a path element whose tape number is not a tape number of the product) leaves the
containers untouched and returns `Err`; the message itself comes from `alloc.fmt.format`,
which is opaque, so that branch is stated as "any `ok` result has that shape".
-/
import AutomataBuilder.RemapContainerSpecs
import AutomataBuilder.RemapSpecs
import AutomataBuilder.LoopSpecsProof
import AutomataBuilder.CloneSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.IndexMapSpecs AutomataBuilder.RemapContainerSpecs
open AutomataBuilder.LoopSpecs AutomataBuilder.RemapSpecs AutomataBuilder.CloneSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

/-- Does the path element's tape number occur among the product's tape numbers? -/
def validTapeNo (v : alloc.vec.Vec Std.U16)
    (s : automata.terms_multitape.MultiTapeState) : Bool :=
  v.val.any (fun y => decide (s.tape_no = y))

/-- The remap record the loop's arguments describe. -/
def remapOf (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      Std.U32 std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global) :
    automata.multi_tape_builder.MultiTapeStatePathRemap :=
  { tape_nos := v, remap_counter_start := i, void_state_paths := bs,
    halt_state_paths := bs1, tape_state_path_remap := im, rev_state_path_remap := hm }

/-- `HaltPath`/`VoidPath` are the predicates `is_halt_path`/`is_void_path` decide. -/
def haltPath (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) : Bool :=
  path.val.any (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))

/-- The `Bool` predicate `is_void_path` decides. -/
def voidPath (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) : Bool :=
  path.val.all (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))

/-- The containers and the classification value the loop produces. -/
structure Classified where
  res : Option Std.U32
  bs : alloc.collections.btree.set.BTreeSet
    (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global
  bs1 : alloc.collections.btree.set.BTreeSet
    (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global
  im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    Std.U32 std.hash.random.RandomState
  hm : std.collections.hash.map.HashMap Std.U32
    (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    std.hash.random.RandomState alloc.alloc.Global

/-- The classification of a path (at a given fresh counter). -/
noncomputable def classify
    (remap : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) (c : Std.U32) : Classified :=
  if haltPath path = true
  then
    { res := some automata.rule_generator.HALT_STATE
      bs := remap.void_state_paths
      bs1 := { elems := (setInsertBy pathEq path remap.halt_state_paths.elems).2 }
      im := remap.tape_state_path_remap
      hm := remap.rev_state_path_remap }
  else if voidPath path = true
  then
    { res := some automata.rule_generator.VOID_STATE
      bs := { elems := (setInsertBy pathEq path remap.void_state_paths.elems).2 }
      bs1 := remap.halt_state_paths
      im := remap.tape_state_path_remap
      hm := remap.rev_state_path_remap }
  else
    { res := some c
      bs := remap.void_state_paths
      bs1 := remap.halt_state_paths
      im := { entries := (insertEq pathEq path c remap.tape_state_path_remap.entries).2 }
      hm := { entries :=
        (insertEq (fun a b : Std.U32 => decide (a = b)) c path
          remap.rev_state_path_remap.entries).2 } }


/-- `is_halt_path` of a path, at `haltPath`. -/
theorem is_halt_path_deref (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path
        (alloc.vec.Vec.deref path) = Result.ok (haltPath path) := by
  rw [RemapSpecs.is_halt_path_spec]
  simp [haltPath, alloc.vec.Vec.deref]

/-- `is_void_path` of a path, at `voidPath`. -/
theorem is_void_path_deref (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path
        (alloc.vec.Vec.deref path) = Result.ok (voidPath path) := by
  rw [RemapSpecs.is_void_path_spec]
  simp [voidPath, alloc.vec.Vec.deref]

/-! ## The result tuples of the three classification cases -/

/-- A halt path's result. -/
def haltRes
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global :=
  (core.result.Result.Ok (some automata.rule_generator.HALT_STATE), bs,
    { elems := (setInsertBy pathEq path bs1.elems).2 }, im, hm)

/-- A void path's result. -/
def voidRes
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global :=
  (core.result.Result.Ok (some automata.rule_generator.VOID_STATE),
    { elems := (setInsertBy pathEq path bs.elems).2 }, bs1, im, hm)

/-- A normal path's result, at a given counter. -/
def normalRes
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) (c : Std.U32) :
    core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global :=
  (core.result.Result.Ok (some c), bs, bs1,
    { entries := (insertEq pathEq path c im.entries).2 },
    { entries := (insertEq (fun a b : Std.U32 => decide (a = b)) c path hm.entries).2 })

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs


/-! ## The three branch computations -/

/-- The halt-path branch computes `haltRes`. -/
theorem halt_branch_eq
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    (do let (_, bs2) ← alloc.collections.btree.set.BTreeSet.insert
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone pathOrd bs1 path
        Result.ok (core.result.Result.Ok (some automata.rule_generator.HALT_STATE),
          bs, bs2, im, hm)) = Result.ok (haltRes bs bs1 im hm path) := by
  rw [btreeSet_insert_path]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- The void-path branch computes `voidRes`. -/
theorem void_branch_eq
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    (do let (_, bs2) ← alloc.collections.btree.set.BTreeSet.insert
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone pathOrd bs path
        Result.ok (core.result.Result.Ok (some automata.rule_generator.VOID_STATE),
          bs2, bs1, im, hm)) = Result.ok (voidRes bs bs1 im hm path) := by
  rw [btreeSet_insert_path]
  simp only [Aeneas.Std.bind_ok]
  rfl

/-- The normal-path branch computes `normalRes` at the counter it fetched. -/
theorem normal_branch_eq
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) (c : Std.U32)
    (hc : automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
      (remapOf v i bs bs1 im hm) = Result.ok c) :
    (do let new_tape_state ←
          automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
            (remapOf v i bs bs1 im hm)
        let v1 ← alloc.vec.CloneVec.clone
          automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone path
        let (_, im1) ← indexmap.map.IndexMap.insert
          (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
            automata.terms_multitape.MultiTapeState.Insts.CoreHashHash)
          (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
          im v1 new_tape_state
        let (_, hm1) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32
          U32.Insts.CoreHashHash
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
          hm new_tape_state path
        Result.ok (core.result.Result.Ok (some new_tape_state), bs, bs1, im1, hm1)) =
      Result.ok (normalRes bs bs1 im hm path c) := by
  rw [hc]
  simp only [Aeneas.Std.bind_ok]
  rw [cloneVec_mtState_id]
  simp only [Aeneas.Std.bind_ok]
  rw [indexmap_insert_path]
  simp only [Aeneas.Std.bind_ok]
  rw [hashmap_insert_path]
  simp only [Aeneas.Std.bind_ok]
  rfl



/-- One step of the slice iterator, as an existential (so that the successor iterator and
the yielded element are *variables*: this keeps `iter.slice[iter.i]`, and its `GetElem` proof,
out of the goals downstream — see the notes in `summaries/claim2_loop_specs_state.md`). -/
theorem next_exists (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeState) :
    ∃ (o : Option automata.terms_multitape.MultiTapeState)
      (it' : core.slice.iter.Iter automata.terms_multitape.MultiTapeState),
      core.slice.iter.IteratorSliceIter.next iter = Result.ok (o, it') := by
  by_cases hlt : iter.i < iter.slice.len
  · exact ⟨some iter.slice[iter.i], { slice := iter.slice, i := iter.i + 1 }, by
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_left hlt]⟩
  · exact ⟨none, iter, by rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right hlt]⟩

/-- The error chain of the classification loop's invalid-tape-number branch. -/
noncomputable def errChain
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) (tn : Std.U16)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global) :
    Result (core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global) := do
  let a ← core.fmt.rt.Argument.new_debug
    (core.fmt.DebugVec automata.terms_multitape.MultiTapeState.Insts.CoreFmtDebug) path
  let a1 ← core.fmt.rt.Argument.new_display U16.Insts.CoreFmtDisplay tn
  let a2 ← core.fmt.Arguments.new
    (Array.make 31#usize [
      5#u8, 80#u8, 97#u8, 116#u8, 104#u8, 32#u8, 192#u8, 21#u8, 32#u8,
      104#u8, 97#u8, 115#u8, 32#u8, 105#u8, 110#u8, 118#u8, 97#u8,
      108#u8, 105#u8, 100#u8, 32#u8, 116#u8, 97#u8, 112#u8, 101#u8,
      95#u8, 110#u8, 111#u8, 32#u8, 192#u8, 0#u8
      ]) (Array.make 2#usize [a, a1])
  let s ← alloc.fmt.format a2
  let s1 ← core.hint.must_use s
  Result.ok (core.result.Result.Err s1, bs, bs1, im, hm)

/-- The `none` branch of the classification loop. -/
noncomputable def bodyNone
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    Result (core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global) := do
  let b ← automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path
    (alloc.vec.Vec.deref path)
  if b = true then do
    let (_, bs2) ← alloc.collections.btree.set.BTreeSet.insert
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone pathOrd bs1 path
    Result.ok (core.result.Result.Ok (some automata.rule_generator.HALT_STATE), bs,
      bs2, im, hm)
  else do
    let b1 ← automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path
      (alloc.vec.Vec.deref path)
    if b1 = true then do
      let (_, bs2) ← alloc.collections.btree.set.BTreeSet.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone pathOrd bs path
      Result.ok (core.result.Result.Ok (some automata.rule_generator.VOID_STATE),
        bs2, bs1, im, hm)
    else do
      let new_tape_state ←
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
          (remapOf v i bs bs1 im hm)
      let v1 ← alloc.vec.CloneVec.clone
        automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone path
      let (_, im1) ← indexmap.map.IndexMap.insert
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreHashHash)
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpEq)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher im v1 new_tape_state
      let (_, hm1) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32
        U32.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher hm new_tape_state path
      Result.ok (core.result.Result.Ok (some new_tape_state), bs, bs1, im1, hm1)

/-- The `some` branch of the classification loop. -/
noncomputable def bodySome
    (f : core.slice.iter.Iter automata.terms_multitape.MultiTapeState →
      Result (core.result.Result (Option Std.U32) String ×
        alloc.collections.btree.set.BTreeSet
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
        alloc.collections.btree.set.BTreeSet
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
        indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
          std.hash.random.RandomState ×
        std.collections.hash.map.HashMap Std.U32
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
          std.hash.random.RandomState alloc.alloc.Global))
    (it1 : core.slice.iter.Iter automata.terms_multitape.MultiTapeState)
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    (mts : automata.terms_multitape.MultiTapeState) :
    Result (core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global) := do
  let b ← automata.multi_tape_builder.MultiTapeStatePathRemap.has_tape_no
    (remapOf v i bs bs1 im hm) mts.tape_no
  if b = true then f it1
  else errChain path mts.tape_no bs bs1 im hm

/-- The postcondition of the classification loop, at a given counter. -/
noncomputable def post
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    (c : Std.U32) :
    (core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global ×
      indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
        std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32
        (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
        std.hash.random.RandomState alloc.alloc.Global) → Prop :=
  fun res =>
      (haltPath path = true → res = haltRes bs bs1 im hm path) ∧
      (haltPath path = false → voidPath path = true → res = voidRes bs bs1 im hm path) ∧
      (haltPath path = false → voidPath path = false →
        res = normalRes bs bs1 im hm path c)

theorem has_tape_no_remapOf
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (s : automata.terms_multitape.MultiTapeState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.has_tape_no
        (remapOf v i bs bs1 im hm) s.tape_no = Result.ok (validTapeNo v s) := by
  rw [RemapSpecs.has_tape_no_spec]
  simp [validTapeNo, remapOf, alloc.vec.Vec.deref]

theorem loop_spec_aux
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    (c : Std.U32)
    (hcounter : automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
      (remapOf v i bs bs1 im hm) = Result.ok c) :
    ∀ (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeState),
      (∀ s ∈ remaining iter, validTapeNo v s = true) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path_loop
          iter v i bs bs1 im hm path)
        (post v i bs bs1 im hm path c) := by
  dspec_induction automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path_loop
  intros f hf iter hvalid0
  beta_reduce
  obtain ⟨o, it', hnext⟩ := next_exists iter
  rw [hnext, Aeneas.Std.bind_ok]
  cases o with
  | none =>
    change Std.WP.dspec (bodyNone v i bs bs1 im hm path) (post v i bs bs1 im hm path c)
    simp only [bodyNone, Aeneas.Std.bind_ok]
    rw [is_halt_path_deref]
    simp only [Aeneas.Std.bind_ok]
    split
    · rename_i hhalt
      rw [halt_branch_eq]
      simp only [Std.WP.dspec_ok]
      simp [post, hhalt]
    · rename_i hhalt
      rw [is_void_path_deref]
      simp only [Aeneas.Std.bind_ok]
      split
      · rename_i hvoid
        rw [void_branch_eq]
        simp only [Std.WP.dspec_ok]
        unfold post
        simp [hhalt, hvoid]
      · rename_i hvoid
        rw [normal_branch_eq v i bs bs1 im hm path c hcounter]
        simp only [Std.WP.dspec_ok]
        unfold post
        simp [hhalt, hvoid]
  | some mts =>
    change Std.WP.dspec (bodySome f it' v i bs bs1 im hm path mts)
      (post v i bs bs1 im hm path c)
    have hlt : iter.i < iter.slice.len := by
      by_contra hge
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right hge] at hnext
      simp at hnext
    have hstep : core.slice.iter.IteratorSliceIter.next iter
        = Result.ok (some iter.slice[iter.i],
            { slice := iter.slice, i := iter.i + 1 }) := by
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_left hlt]
    rw [hstep] at hnext
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hnext
    have hhead : iter.slice[iter.i] = mts := hnext.1
    have hit : ({ slice := iter.slice, i := iter.i + 1 } :
        core.slice.iter.Iter automata.terms_multitape.MultiTapeState) = it' := hnext.2
    have hcons : remaining iter = mts :: remaining it' := by
      rw [remaining_cons iter hlt, hhead, hit]
    simp only [bodySome]
    rw [has_tape_no_remapOf]
    simp only [Aeneas.Std.bind_ok]
    by_cases hc : validTapeNo v mts = true
    · rw [ite_eq_left hc]
      exact hf it' (fun s hs => hvalid0 s (by rw [hcons]; exact List.mem_cons_of_mem _ hs))
    · rw [ite_eq_right hc]
      exact absurd (hvalid0 mts (by rw [hcons]; exact List.mem_cons_self)) hc

theorem insert_overlap_path_loop_spec_ok
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState) Std.U32
      std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    (hcounter : ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
        (remapOf v i bs bs1 im hm) = Result.ok c) :
    ∀ (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeState),
      (∀ s ∈ remaining iter, validTapeNo v s = true) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path_loop
          iter v i bs bs1 im hm path)
        (fun res =>
          (haltPath path = true → res = haltRes bs bs1 im hm path) ∧
          (haltPath path = false → voidPath path = true → res = voidRes bs bs1 im hm path) ∧
          (haltPath path = false → voidPath path = false →
            ∃ c : Std.U32,
              automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
                  (remapOf v i bs bs1 im hm) = Result.ok c ∧
                res = normalRes bs bs1 im hm path c)) := by
  intro iter hvalid0
  obtain ⟨c, hc⟩ := hcounter
  refine Std.WP.dspec_mono (loop_spec_aux v i bs bs1 im hm path c hc iter hvalid0) ?_
  intro res hres
  exact ⟨hres.1, hres.2.1, fun hh hv => ⟨c, hc, hres.2.2 hh hv⟩⟩

abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPV := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MPR := (core.result.Result (Option Std.U32) String ×
      alloc.collections.btree.set.BTreeSet MPV alloc.alloc.Global ×
      alloc.collections.btree.set.BTreeSet MPV alloc.alloc.Global ×
      indexmap.map.IndexMap MPV Std.U32 std.hash.random.RandomState ×
      std.collections.hash.map.HashMap Std.U32 MPV
        std.hash.random.RandomState alloc.alloc.Global)
abbrev MPR2 := (core.result.Result (Option Std.U32) String × MP)

/-- Re-pack the classification loop's tuple into the remap record. -/
def pack (self : MP) (p : MPR) : MPR2 :=
  (p.1, { self with void_state_paths := p.2.1, halt_state_paths := p.2.2.1, tape_state_path_remap := p.2.2.2.1, rev_state_path_remap := p.2.2.2.2 })

/-- The remap after recording that a path is a halt path. -/
def haltRemap (self : MP) (path : MPV) : MP :=
  { self with halt_state_paths := { elems := (setInsertBy pathEq path self.halt_state_paths.elems).2 } }

/-- The remap after recording that a path is a void path. -/
def voidRemap (self : MP) (path : MPV) : MP :=
  { self with void_state_paths := { elems := (setInsertBy pathEq path self.void_state_paths.elems).2 } }

/-- The remap after allocating a fresh counter for a normal path. -/
def normalRemap (self : MP) (path : MPV) (c : Std.U32) : MP :=
  { self with tape_state_path_remap := { entries := (insertEq pathEq path c self.tape_state_path_remap.entries).2 }, rev_state_path_remap := { entries := (insertEq (fun a b : Std.U32 => decide (a = b)) c path self.rev_state_path_remap.entries).2 } }

/-- The remap given by the classification of a path at a fresh counter. -/
noncomputable def applyClassify (self : MP) (path : MPV) (c : Std.U32) : MP :=
  let cl := classify self path c
  { self with void_state_paths := cl.bs, halt_state_paths := cl.bs1, tape_state_path_remap := cl.im, rev_state_path_remap := cl.hm }

theorem classify_apply_halt (self : MP) (path : MPV) (c : Std.U32)
    (h : haltPath path = true) :
    ((core.result.Result.Ok (classify self path c).res, applyClassify self path c) : MPR2) =
      (core.result.Result.Ok (some automata.rule_generator.HALT_STATE), haltRemap self path) := by
  simp [classify, applyClassify, haltRemap, h]

theorem classify_apply_void (self : MP) (path : MPV) (c : Std.U32)
    (h : haltPath path = false) (h2 : voidPath path = true) :
    ((core.result.Result.Ok (classify self path c).res, applyClassify self path c) : MPR2) =
      (core.result.Result.Ok (some automata.rule_generator.VOID_STATE), voidRemap self path) := by
  simp [classify, applyClassify, voidRemap, h, h2]

theorem classify_apply_normal (self : MP) (path : MPV) (c : Std.U32)
    (h : haltPath path = false) (h2 : voidPath path = false) :
    ((core.result.Result.Ok (classify self path c).res, applyClassify self path c) : MPR2) =
      (core.result.Result.Ok (some c), normalRemap self path c) := by
  simp [classify, applyClassify, normalRemap, h, h2]

theorem insert_overlap_path_spec
    (self : MP) (path : MPV)
    (hvalid : ∀ s ∈ path.val, validTapeNo self.tape_nos s = true)
    (hcounter : ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end self = Result.ok c) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path self path)
      (fun res =>
        (containsEq pathEq path self.tape_state_path_remap.entries = true →
          res = (core.result.Result.Ok none, self)) ∧
        (containsEq pathEq path self.tape_state_path_remap.entries = false →
          ∃ c : Std.U32,
            automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end self = Result.ok c ∧
            res = (core.result.Result.Ok (classify self path c).res, applyClassify self path c))) := by
  rw [automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path]
  rw [indexmap_contains_key_path]
  simp only [Aeneas.Std.bind_ok]
  by_cases hb : containsEq pathEq path self.tape_state_path_remap.entries = true
  · rw [ite_eq_left hb]
    simp only [Std.WP.dspec_ok]
    refine ⟨fun _ => trivial, fun hf => ?_⟩
    rw [hf] at hb
    exact absurd hb (by simp)
  · rw [ite_eq_right hb]
    simp only [core.slice.Slice.iter, Aeneas.Std.bind_ok]
    refine Std.WP.dspec_bind (insert_overlap_path_loop_spec_ok
      self.tape_nos self.remap_counter_start self.void_state_paths self.halt_state_paths
      self.tape_state_path_remap self.rev_state_path_remap path hcounter
      ⟨alloc.vec.Vec.deref path, 0⟩ ?_) ?_
    · intro s hs
      exact hvalid s (by simpa [remaining, alloc.vec.Vec.deref] using hs)
    · intro p hp
      change Std.WP.dspec (Result.ok (pack self p)) _
      simp only [Std.WP.dspec_ok]
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨fun hc => absurd hc hb, fun hc => ?_⟩
      by_cases hhalt : haltPath path = true
      · refine ⟨Classical.choose hcounter, Classical.choose_spec hcounter, ?_⟩
        rw [classify_apply_halt self path (Classical.choose hcounter) hhalt, h1 hhalt,
          pack, haltRes]
        rfl
      · have hhalt' : haltPath path = false := by simpa using hhalt
        by_cases hvoid : voidPath path = true
        · refine ⟨Classical.choose hcounter, Classical.choose_spec hcounter, ?_⟩
          rw [classify_apply_void self path (Classical.choose hcounter) hhalt' hvoid,
            h2 hhalt' hvoid, pack, voidRes]
          rfl
        · have hvoid' : voidPath path = false := by simpa using hvoid
          obtain ⟨c, hc, hpc⟩ := h3 hhalt' hvoid'
          exact ⟨c, hc, by rw [classify_apply_normal self path c hhalt' hvoid', hpc, pack, normalRes]; rfl⟩

/-- The remap after processing one path, at a fresh counter. -/
noncomputable def stepRemap (self : MP) (path : MPV) (c : Std.U32) : MP :=
  if containsEq pathEq path self.tape_state_path_remap.entries = true then self
  else applyClassify self path c

/-- The relational fold the remap-states loop computes. -/
inductive RemapFold : MP → List MPV → MP → Prop where
  | nil (m : MP) : RemapFold m [] m
  | cons (m : MP) (p : MPV) (ps : List MPV) (c : Std.U32) (m' : MP) :
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c →
      RemapFold (stepRemap m p c) ps m' → RemapFold m (p :: ps) m'

theorem unwrap_dspec {T E : Type _} (inst : core.fmt.Debug E)
    (r : core.result.Result T E) (h : ∃ v, r = core.result.Result.Ok v) :
    Std.WP.dspec (core.result.Result.unwrap inst r) (fun x => r = core.result.Result.Ok x) := by
  obtain ⟨v, rfl⟩ := h
  simp [core.result.Result.unwrap, Std.WP.dspec_ok]

theorem insert_overlap_path_step (self : MP) (path : MPV)
    (hvalid : ∀ s ∈ path.val, validTapeNo self.tape_nos s = true)
    (hcounter : ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end self = Result.ok c) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path self path)
      (fun res => ∃ c : Std.U32,
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end self = Result.ok c ∧
        ∃ v : Option Std.U32, res.1 = core.result.Result.Ok v ∧ res.2 = stepRemap self path c) := by
  refine Std.WP.dspec_mono (insert_overlap_path_spec self path hvalid hcounter) ?_
  intro res hres
  by_cases hb : containsEq pathEq path self.tape_state_path_remap.entries = true
  · obtain ⟨h1, -⟩ := hres
    rw [h1 hb]
    refine ⟨Classical.choose hcounter, Classical.choose_spec hcounter, none, rfl, ?_⟩
    rw [stepRemap, ite_eq_left hb]
  · obtain ⟨-, h2⟩ := hres
    have hb' : containsEq pathEq path self.tape_state_path_remap.entries = false := by
      simpa using hb
    obtain ⟨c, hc, hres'⟩ := h2 hb'
    refine ⟨c, hc, (classify self path c).res, ?_, ?_⟩
    · rw [hres']
    · rw [hres', stepRemap, ite_eq_right hb]

theorem stepRemap_tape_nos (self : MP) (path : MPV) (c : Std.U32) :
    (stepRemap self path c).tape_nos = self.tape_nos := by
  rw [stepRemap]
  split
  · rfl
  · rw [applyClassify]

/-! ## A two-argument admissible theorem and the pair-`let` bridge -/

@[dspec_admissible]
theorem dspec_func2_admissible {α β : Type _} {γ : Type _} (a : α) (b : β)
    (p : WP.Post γ) :
    Lean.Order.admissible (fun f : α → β → Result γ => Std.WP.dspec (f a b) p) := by
  refine Aeneas.DspecInduction.curry_admissible α β (Result γ) _ ?_
  simpa using Aeneas.Std.WP.dspec_func_admissible (α := α × β) (β := γ) (a, b) p

/-- `dspec` sees through an irrefutable pair-`let`. -/
theorem dspec_pair {α β γ : Type _} (x : α × β) (k : α → β → Result γ) (p : γ → Prop) :
    Std.WP.dspec (let (a, b) := x; k a b) p ↔ Std.WP.dspec (k x.1 x.2) p := Iff.rfl

/-! ## `build_remap_states_loop` (the outer loop of `build_remap_states`) -/

theorem next_nil (iter : alloc.vec.into_iter.IntoIter MPV) (h : iter.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next iter = Result.ok (none, iter) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl heq
    rw [h] at heq
    simp at heq

theorem next_cons (iter : alloc.vec.into_iter.IntoIter MPV) (p : MPV) (ps : List MPV)
    (h : iter.val = p :: ps) :
    ∃ iter1 : alloc.vec.into_iter.IntoIter MPV, iter1.val = ps ∧
      alloc.vec.into_iter.IteratorIntoIter.next iter = Result.ok (some p, iter1) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq
    rw [h] at heq
    simp at heq
  · rename_i hd tl heq
    rw [h] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨_, by simp, rfl⟩

theorem build_remap_states_loop_spec_aux (l : List MPV) :
    ∀ (iter : alloc.vec.into_iter.IntoIter MPV), iter.val = l →
    ∀ (remap : MP),
      (∀ path ∈ l, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true) →
      (∀ (m : MP), ∃ c : Std.U32,
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
        (fun m' => RemapFold remap l m') := by
  induction l with
  | nil =>
    intro iter hiter remap hall hcounter
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop.eq_1,
      next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok]
    change Std.WP.dspec (Result.ok remap) _
    simp only [Std.WP.dspec_ok]
    exact RemapFold.nil remap
  | cons p ps ih =>
    intro iter hiter remap hall hcounter
    obtain ⟨iter1, hval, hnext⟩ := next_cons iter p ps hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok]
    refine Std.WP.dspec_bind (insert_overlap_path_step remap p ?_ (hcounter remap)) ?_
    · intro s hs
      exact hall p (by simp) s hs
    · intro x hx
      change Std.WP.dspec (do let _ ← core.result.Result.unwrap alloc.string.String.Insts.CoreFmtDebug x.1; automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter1 x.2) _
      obtain ⟨c, hc, v, hv, hremap⟩ := hx
      refine Std.WP.dspec_bind (unwrap_dspec alloc.string.String.Insts.CoreFmtDebug x.1 ⟨v, hv⟩) ?_
      intro u hu
      refine Std.WP.dspec_mono (ih iter1 hval x.2 ?_ hcounter) ?_
      · intro path hpath s hs
        rw [hremap, stepRemap_tape_nos]
        exact hall path (by simp [hpath]) s hs
      · intro m' hm'
        exact RemapFold.cons remap p ps c m' hc (hremap ▸ hm')

theorem build_remap_states_loop_spec (iter : alloc.vec.into_iter.IntoIter MPV) (remap : MP)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hcounter : ∀ (m : MP), ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => RemapFold remap iter.val m') :=
  build_remap_states_loop_spec_aux iter.val iter rfl remap hall hcounter

end AutomataBuilder.InsertOverlapPathSpecs
