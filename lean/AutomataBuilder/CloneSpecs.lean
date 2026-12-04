/-
Identity specs for the derived `Clone` implementations of the crate.

Every leaf clone in `automata_builder` is a scalar copy, and `Option::clone` is modelled in
`FunsExternal.lean`, so each derived clone is the identity.  These lemmas let `step` erase
(or substitute) the clone calls that appear in every loop body of `compile_tapes`.
-/
import AutomataBuilder.LoopSpecsProof

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.CloneSpecs

/-- `Option::clone` is the identity for an identity element clone. -/
theorem option_clone_id {T : Type _} (inst : core.clone.Clone T)
    (h : ∀ x, inst.clone x = Result.ok x) :
    ∀ o : Option T, core.option.Option.Insts.CoreCloneClone.clone inst o = Result.ok o
  | none => by simp [core.option.Option.Insts.CoreCloneClone.clone]
  | some x => by simp [core.option.Option.Insts.CoreCloneClone.clone, h x]

/-- `Vec::clone` is the identity for an identity element clone: it clones the backing
slice element by element. -/
@[step]
theorem vec_clone_spec {T : Type _} (inst : core.clone.Clone T)
    (h : ∀ x, inst.clone x = Result.ok x) (v : alloc.vec.Vec T) :
    Std.WP.dspec (alloc.vec.CloneVec.clone inst v) (fun r => r = v) := by
  unfold alloc.vec.CloneVec.clone
  step
  rw [← s_post]
  simp [Std.WP.dspec_ok]


/-! ## Container clones (`_cloneElems` / `_cloneEntries`) -/

/-- `BTreeSet::_cloneElems` is the identity for an identity element clone. -/
theorem btreeSet_cloneElems_id {T : Type _} (c : core.clone.Clone T)
    (h : ∀ x, c.clone x = Result.ok x) :
    ∀ l : List T, alloc.collections.btree.set.BTreeSet._cloneElems c l = Result.ok l
  | [] => by simp [alloc.collections.btree.set.BTreeSet._cloneElems]
  | x :: rest => by
    simp only [alloc.collections.btree.set.BTreeSet._cloneElems, h x,
      btreeSet_cloneElems_id c h rest]
    simp

/-- `BTreeSet::clone` is the identity for an identity element clone. -/
theorem btreeSet_clone_id {T : Type _} {A : Type _} (c : core.clone.Clone T)
    (ca : core.alloc.AllocatorClone A) (h : ∀ x, c.clone x = Result.ok x)
    (s : alloc.collections.btree.set.BTreeSet T A) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone c ca s = Result.ok s := by
  simp only [alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
    btreeSet_cloneElems_id c h s.elems]
  simp

/-- `BTreeMap::_cloneEntries` is the identity for identity clones. -/
theorem btreeMap_cloneEntries_id {K : Type _} {V : Type _} (ck : core.clone.Clone K)
    (cv : core.clone.Clone V) (hk : ∀ x, ck.clone x = Result.ok x)
    (hv : ∀ x, cv.clone x = Result.ok x) :
    ∀ l : List (K × V), alloc.collections.btree.map.BTreeMap._cloneEntries ck cv l = Result.ok l
  | [] => by simp [alloc.collections.btree.map.BTreeMap._cloneEntries]
  | (k, v) :: rest => by
    simp only [alloc.collections.btree.map.BTreeMap._cloneEntries, hk k, hv v,
      btreeMap_cloneEntries_id ck cv hk hv rest]
    simp

/-- `BTreeMap::clone` is the identity for identity clones. -/
theorem btreeMap_clone_id {K : Type _} {V : Type _} {A : Type _} (ck : core.clone.Clone K)
    (cv : core.clone.Clone V) (ca : core.alloc.AllocatorClone A)
    (hk : ∀ x, ck.clone x = Result.ok x) (hv : ∀ x, cv.clone x = Result.ok x)
    (m : alloc.collections.btree.map.BTreeMap K V A) :
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone ck cv ca m = Result.ok m := by
  simp only [alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone,
    btreeMap_cloneEntries_id ck cv hk hv m.entries]
  simp

/-- `MultiTapeState::clone` is the identity (it is `MultiTapeState::new` of its fields). -/
theorem multiTapeState_clone_id (s : automata.terms_multitape.MultiTapeState) :
    automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone.clone s = Result.ok s := by
  obtain ⟨tno, tcs⟩ := s
  simp [automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone.clone,
    automata.terms_multitape.MultiTapeState.new]

/-- `i64::clone` is the identity. -/
theorem i64_clone_id (x : Std.I64) : core.clone.CloneI64.clone x = Result.ok x := by
  simp [core.clone.CloneI64]

/-- `TapeOverlaps::clone` is the identity: nested `BTreeMap`/`BTreeSet` clones of
`MultiTapeState`s, each of which clones by rebuilding itself from its scalar fields. -/
theorem tapeOverlaps_clone_id (t : automata.tape_overlaps.TapeOverlaps) :
    automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone t = Result.ok t := by
  obtain ⟨ov⟩ := t
  have hset : ∀ x, (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
      automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone).clone x = Result.ok x :=
    fun x => btreeSet_clone_id automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone multiTapeState_clone_id x
  have hinner : ∀ x, (alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone
      core.clone.CloneI64
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
        automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone).clone x = Result.ok x :=
    fun x => btreeMap_clone_id core.clone.CloneI64
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
        automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone i64_clone_id hset x
  unfold automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone
  rw [btreeMap_clone_id automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
    (alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone core.clone.CloneI64
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
        automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone multiTapeState_clone_id hinner]
  simp

/-! ## Value forms (for rewriting, not for `step`)

`vec_clone_spec` above is a `dspec`; the remap loop needs the *value* form so that the
cloned path can be identified with the original one (`IndexMap::insert` stores the clone).
-/

/-- `List::clone` is the identity for an identity element clone. -/
theorem list_clone_id {T : Type _} (clone : T → Result T) (h : ∀ x, clone x = Result.ok x) :
    ∀ l : List T, List.clone clone l = Result.ok ⟨l, rfl⟩ := by
  intro l
  induction l with
  | nil => simp [List.clone, List.mapM_with_length, pure_tc_eq]
  | cons a t ih =>
    rw [List.clone] at ih
    simp only [List.clone, List.mapM_with_length, ih, Aeneas.Std.bind_ok, bind_tc_ok,
      h a, pure_tc_eq]

/-- `Slice::clone` is the identity for an identity element clone. -/
theorem slice_clone_id {T : Type _} (clone : T → Result T) (h : ∀ x, clone x = Result.ok x)
    (s : Slice T) : Slice.clone clone s = Result.ok s := by
  simp only [Slice.clone, list_clone_id clone h, Aeneas.Std.bind_ok, bind_tc_ok]
  simp

/-- `Vec::clone` is the identity for an identity element clone. -/
theorem vec_clone_id {T : Type _} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = Result.ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone inst v = Result.ok v := by
  simp only [alloc.vec.CloneVec.clone, slice_clone_id inst.clone h, Aeneas.Std.bind_ok,
    bind_tc_ok]

/-- `Vec::clone` of a state path is the identity. -/
theorem cloneVec_mtState_id (v : alloc.vec.Vec automata.terms_multitape.MultiTapeState) :
    alloc.vec.CloneVec.clone automata.terms_multitape.MultiTapeState.Insts.CoreCloneClone v =
      Result.ok v :=
  vec_clone_id _ multiTapeState_clone_id v

end AutomataBuilder.CloneSpecs
