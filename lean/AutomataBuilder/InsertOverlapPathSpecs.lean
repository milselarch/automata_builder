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
  if path.val.any (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))
  then
    { res := some automata.rule_generator.HALT_STATE
      bs := remap.void_state_paths
      bs1 := { elems := (setInsertBy pathEq path remap.halt_state_paths.elems).2 }
      im := remap.tape_state_path_remap
      hm := remap.rev_state_path_remap }
  else if path.val.all (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))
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

end AutomataBuilder.InsertOverlapPathSpecs
namespace AutomataBuilder.InsertOverlapPathSpecs

/-- `HaltPath`/`VoidPath` are the predicates `is_halt_path`/`is_void_path` decide. -/
def haltPath (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) : Bool :=
  path.val.any (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))

/-- The `Bool` predicate `is_void_path` decides. -/
def voidPath (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) : Bool :=
  path.val.all (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))

/-- The postcondition of the classification loop: on the all-valid branch the loop's result
is the classification of the path (three cases, matching `is_halt_path` / `is_void_path`),
and on the invalid branch it leaves the containers untouched and returns an `Err`. -/
def loopPost
    (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeState)
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      Std.U32 std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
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
    ((∀ s ∈ remaining iter, validTapeNo v s = true) →
      (haltPath path = true →
        res = (core.result.Result.Ok (some automata.rule_generator.HALT_STATE), bs,
          { elems := (setInsertBy pathEq path bs1.elems).2 }, im, hm)) ∧
      (haltPath path = false → voidPath path = true →
        res = (core.result.Result.Ok (some automata.rule_generator.VOID_STATE),
          { elems := (setInsertBy pathEq path bs.elems).2 }, bs1, im, hm)) ∧
      (haltPath path = false → voidPath path = false →
        ∃ c : Std.U32,
          automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
              (remapOf v i bs bs1 im hm) = Result.ok c ∧
          res = (core.result.Result.Ok (some c), bs, bs1,
            { entries := (insertEq pathEq path c im.entries).2 },
            { entries :=
              (insertEq (fun a b : Std.U32 => decide (a = b)) c path hm.entries).2 }))) ∧
    ((∃ s ∈ remaining iter, validTapeNo v s = false) →
      ∀ (r : core.result.Result (Option Std.U32) String)
        (bs' : alloc.collections.btree.set.BTreeSet
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
        (bs1' : alloc.collections.btree.set.BTreeSet
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
        (im' : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
          Std.U32 std.hash.random.RandomState)
        (hm' : std.collections.hash.map.HashMap Std.U32
          (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
          std.hash.random.RandomState alloc.alloc.Global),
        res = (r, bs', bs1', im', hm') →
          (∃ e, r = core.result.Result.Err e) ∧ bs' = bs ∧ bs1' = bs1 ∧ im' = im ∧ hm' = hm)

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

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


/-- **The classification loop** — *stated*, in the form the induction must take.

Three facts about the loop, each provable by its own `dspec_induction` (see the notes in
`summaries/claim2_loop_specs_state.md`):

* `insert_overlap_path_loop_spec_ok`: if every remaining path element's tape number is a
  tape number of the product, the loop's result is the classification of the path;
* `insert_overlap_path_loop_spec_err`: if some element's tape number is not, the containers
  are left untouched and the result carries an `Err`.

They are stated separately because the error branch mixes a `∀`-hypothesis with a
`∀`-conclusion over the result's components, which makes a single `dspec` post awkward to
transport through the recursive call. -/
def insertOverlapPathLoopSpecOk
    (v : alloc.vec.Vec Std.U16) (i : Std.U32)
    (bs bs1 : alloc.collections.btree.set.BTreeSet
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState) alloc.alloc.Global)
    (im : indexmap.map.IndexMap (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      Std.U32 std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32
      (alloc.vec.Vec automata.terms_multitape.MultiTapeState)
      std.hash.random.RandomState alloc.alloc.Global)
    (path : alloc.vec.Vec automata.terms_multitape.MultiTapeState)
    (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeState) : Prop :=
  Std.WP.dspec
    (automata.multi_tape_builder.MultiTapeStatePathRemap.insert_overlap_path_loop
      iter v i bs bs1 im hm path)
    (fun res =>
      (∀ s ∈ remaining iter, validTapeNo v s = true) →
        (haltPath path = true →
          res = (core.result.Result.Ok (some automata.rule_generator.HALT_STATE), bs,
            { elems := (setInsertBy pathEq path bs1.elems).2 }, im, hm)) ∧
        (haltPath path = false → voidPath path = true →
          res = (core.result.Result.Ok (some automata.rule_generator.VOID_STATE),
            { elems := (setInsertBy pathEq path bs.elems).2 }, bs1, im, hm)) ∧
        (haltPath path = false → voidPath path = false →
          ∃ c : Std.U32,
            automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
                (remapOf v i bs bs1 im hm) = Result.ok c ∧
            res = (core.result.Result.Ok (some c), bs, bs1,
              { entries := (insertEq pathEq path c im.entries).2 },
              { entries :=
                (insertEq (fun a b : Std.U32 => decide (a = b)) c path hm.entries).2 })))

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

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

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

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

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

end AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.InsertOverlapPathSpecs

end AutomataBuilder.InsertOverlapPathSpecs
