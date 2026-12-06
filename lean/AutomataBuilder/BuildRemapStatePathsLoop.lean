import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.CloneSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.VecOrdSpecs AutomataBuilder.LoopSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs AutomataBuilder.CloneSpecs

namespace AutomataBuilder.BuildRemapStatePathsSpecs

abbrev MTStateVec' := MTStateVec
abbrev BTSIter32 := alloc.collections.btree.set.Iter Std.U32

/-! ## §6b The modelled `BTreeSet` iterator steps -/

theorem btreeSetIter_next_cons {T : Type _} (iter : alloc.collections.btree.set.Iter T)
    (x : T) (xs : List T) (h : iter.elems = x :: xs) :
    ∃ iter1 : alloc.collections.btree.set.Iter T, iter1.elems = xs ∧
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter =
        Result.ok (some x, iter1) := by
  refine ⟨⟨xs⟩, rfl, ?_⟩
  simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, h]

theorem btreeSetIter_next_nil {T : Type _} (iter : alloc.collections.btree.set.Iter T)
    (h : iter.elems = []) :
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter =
      Result.ok (none, iter) := by
  simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, h]

/-! ## §7 Boolean plumbing -/

theorem bool_eq_of_iff {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem flatMap_congr {α β : Type _} :
    ∀ (l : List α) (f g : α → List β), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], f, g, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_congr xs f g (fun y hy => h y (by simp [hy]))]

theorem length_flatMap_le {α β : Type _} :
    ∀ (l : List α) (f : α → List β) (x : α), x ∈ l → (f x).length ≤ (l.flatMap f).length
  | [], f, x, hx => by simp at hx
  | y :: ys, f, x, hx => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := length_flatMap_le ys f x hx
      omega

/-! ## §8 `allowed` only depends on the last element of the prefix -/

theorem allowed_ast_irrel (overlaps : automata.tape_overlaps.TapeOverlaps)
    (a b : MTSSet) (pfx : List MTState) (s : MTState) (h : pfx ≠ []) :
    allowed overlaps a pfx s = allowed overlaps b pfx s := by
  rcases List.eq_nil_or_concat pfx with h0 | ⟨l, x, h0⟩
  · exact absurd h0 h
  · rw [h0, List.concat_eq_append, allowed_cons, allowed_cons]

theorem genList_ast_irrel (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (a b : MTSSet) :
    ∀ (tns : List Std.U16) (pfx : List MTState), pfx ≠ [] →
      genList mtsm overlaps a tns pfx = genList mtsm overlaps b tns pfx
  | [], pfx, _ => rfl
  | tn :: tns, pfx, hp => by
    simp only [genList]
    apply flatMap_congr
    intro cs hcs
    have h1 : allowed overlaps a pfx ⟨tn, cs⟩ = allowed overlaps b pfx ⟨tn, cs⟩ :=
      allowed_ast_irrel overlaps a b pfx ⟨tn, cs⟩ hp
    have h2 : genList mtsm overlaps a tns (pfx ++ [⟨tn, cs⟩]) =
        genList mtsm overlaps b tns (pfx ++ [⟨tn, cs⟩]) :=
      genList_ast_irrel mtsm overlaps a b tns (pfx ++ [⟨tn, cs⟩]) (by simp)
    simp only [h1, h2]

/-- The values of a `Vec` of state paths (the accumulator's "list of lists" view). -/
def vals (v : alloc.vec.Vec MTStateVec) : List (List MTState) := v.val.map (fun x => x.val)

/-- The empty state set (what `BTreeSet::new` yields). -/
def emptySet : MTSSet := { elems := [] }

theorem emptySet_elems : emptySet.elems = [] := rfl

/-! ## §9 Leaf value lemmas -/

theorem Slice_index_usize_eq {α : Type _} (v : Slice α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    ∃ x : α, Slice.index_usize v i = Result.ok x ∧ x = v.val[i.val] := by
  have hs := Slice.index_usize_spec v i h
  cases hres : Slice.index_usize v i with
  | ret x =>
    rw [hres] at hs
    simp only [Std.WP.spec_ok] at hs
    exact ⟨x, rfl, hs⟩
  | vis e k => simp [hres, Std.WP.spec_vis] at hs
  | div => simp [hres, Std.WP.spec_div] at hs

theorem Vec_is_empty_eq (v : MTStateVec) :
    alloc.vec.Vec.is_empty alloc.alloc.Global v = Result.ok v.val.isEmpty := rfl

theorem btreeSet_iter_eq (s : alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global) :
    ∃ it : BTSIter32,
      alloc.collections.btree.set.BTreeSet.iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone s = Result.ok it ∧
      it.elems = s.elems :=
  ⟨_, rfl, rfl⟩

theorem btreeSet_new_eq :
    ∃ s : MTSSet,
      alloc.collections.btree.set.BTreeSetTGlobal.new MTState = Result.ok s ∧ s.elems = [] :=
  ⟨_, rfl, rfl⟩

theorem Vec_new_val : (alloc.vec.Vec.new MTStateVec).val = [] := by
  simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]

theorem Vec_with_capacity_val (n : Std.Usize) :
    (alloc.vec.Vec.with_capacity MTState n).val = [] := by
  simp [alloc.vec.Vec.with_capacity]

theorem vals_push_eq (v : alloc.vec.Vec MTStateVec) (v' : alloc.vec.Vec MTStateVec)
    (x : MTStateVec) (h : v'.val = v.val ++ [x]) : vals v' = vals v ++ [x.val] := by
  simp [vals, h]

theorem vals_length (v : alloc.vec.Vec MTStateVec) (acc : List (List MTState))
    (h : vals v = acc) : v.val.length = acc.length := by
  rw [← h]; simp [vals]

theorem list_map_val_length (v : alloc.vec.Vec MTStateVec) :
    (vals v).length = v.val.length := by simp [vals]

/-! ## §10 The two branches of the loop body, as defs (so `change` can reach them) -/

noncomputable def loopStep (iter1 : BTSIter32) (path : MTStateVec) (overlaps : automata.tape_overlaps.TapeOverlaps)
    (all_states : MTSSet) (path_is_empty : Bool) (tape_no : Std.U16) (cs : Std.U32) :
    Result (BTSIter32 × Bool) :=
  if path_is_empty = true then
    (do
      let overlap_allowed1 ←
        alloc.collections.btree.set.BTreeSet.contains
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd all_states
          { tape_no := tape_no, tape_cell_state := cs }
      Result.ok (iter1, overlap_allowed1))
  else
    (do
      let s := alloc.vec.Vec.deref path
      let o1 ← core.slice.Slice.last s
      match o1 with
      | none => Result.ok (iter1, false)
      | some prev_tape_state => do
        let o2 ←
          automata.tape_overlaps.TapeOverlaps.get_overlaps_for_offset
            overlaps prev_tape_state 0#i64
        let overlap_allowed1 ←
          match o2 with
          | none => Result.ok false
          | some next_state_overlaps =>
            alloc.collections.btree.set.BTreeSet.contains
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
              automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd next_state_overlaps
              { tape_no := tape_no, tape_cell_state := cs }
        Result.ok (iter1, overlap_allowed1))

noncomputable def loopTail (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
    (paths : alloc.vec.Vec MTStateVec) (tape_no : Std.U16) (all_states : MTSSet)
    (path_is_empty : Bool) (next_tape_state : MTState) (iter2 : BTSIter32)
    (overlap_allowed : Bool) :
    Result (MTStateVec × alloc.vec.Vec MTStateVec) :=
  if overlap_allowed = true then
    (do
      let overlap_state_path1 ← alloc.vec.Vec.push path next_tape_state
      let i ← tape_no_index + 1#usize
      let (overlap_state_path2, state_paths1) ←
        automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths
          tape_nos i mtsm overlaps overlap_state_path1 paths
      let (_, overlap_state_path3) ← alloc.vec.Vec.pop alloc.alloc.Global overlap_state_path2
      automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
        iter2 tape_nos tape_no_index mtsm overlaps overlap_state_path3 state_paths1
        tape_no all_states path_is_empty)
  else
    automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
      iter2 tape_nos tape_no_index mtsm overlaps path paths tape_no all_states path_is_empty

theorem loop_step_some (iter : BTSIter32) (cs : Std.U32) (iter1 : BTSIter32)
    (hstep : alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter
      = Result.ok (some cs, iter1))
    (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
    (paths : alloc.vec.Vec MTStateVec) (tape_no : Std.U16) (all_states : MTSSet)
    (path_is_empty : Bool) :
    automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
        iter tape_nos tape_no_index mtsm overlaps path paths tape_no all_states path_is_empty
      = (do
          let (iter2, overlap_allowed) ←
            loopStep iter1 path overlaps all_states path_is_empty tape_no cs
          loopTail tape_nos tape_no_index mtsm overlaps path paths tape_no all_states
            path_is_empty ⟨tape_no, cs⟩ iter2 overlap_allowed) := by
  rw [automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop.eq_1, hstep]
  simp only [Aeneas.Std.bind_ok, automata.terms_multitape.MultiTapeState.new]
  rfl

/-! ## §11 Scalar addition as an equation -/

theorem Usize_add_eq (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val := by
  have hs := Usize.add_spec (x := x) (y := y) h
  cases hres : x + y with
  | ret z =>
    rw [hres] at hs
    simp only [Std.WP.spec_ok] at hs
    exact ⟨z, rfl, hs⟩
  | vis e k => simp [hres, Std.WP.spec_vis] at hs
  | div => simp [hres, Std.WP.spec_div] at hs

theorem Usize_one_val : (1#usize).val = 1 := by simp

/-! ## §12 `BTreeSet::contains` as an existential -/

theorem btreeSet_contains_exists (s : MTSSet) (q : MTState) :
    ∃ b : Bool,
      alloc.collections.btree.set.BTreeSet.contains
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket MTState)
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd s q = Result.ok b ∧
        (b = true ↔ q ∈ s.elems) :=
  ⟨memB q s.elems, (btreeSet_contains_mtState s q _).mpr (memB_iff q s.elems),
    memB_iff q s.elems⟩

/-! ## §13 The `loopStep` branches -/

theorem loopStep_empty (iter1 : BTSIter32) (path : MTStateVec)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (all_states : MTSSet)
    (path_is_empty : Bool) (tape_no : Std.U16) (cs : Std.U32) (b : Bool)
    (hpie : path_is_empty = true)
    (hb : alloc.collections.btree.set.BTreeSet.contains
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd all_states
      { tape_no := tape_no, tape_cell_state := cs } = Result.ok b) :
    loopStep iter1 path overlaps all_states path_is_empty tape_no cs
      = Result.ok (iter1, b) := by
  simp only [loopStep, hpie, reduceIte, hb, bind_ok, bind_tc_ok]

theorem loop_step_empty (iter : BTSIter32) (cs : Std.U32) (iter1 : BTSIter32)
    (hstep : alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter
      = Result.ok (some cs, iter1))
    (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
    (paths : alloc.vec.Vec MTStateVec) (tape_no : Std.U16) (all_states : MTSSet)
    (path_is_empty : Bool) (b : Bool)
    (hpie : path_is_empty = true)
    (hb : alloc.collections.btree.set.BTreeSet.contains
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd all_states
      { tape_no := tape_no, tape_cell_state := cs } = Result.ok b) :
    automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
        iter tape_nos tape_no_index mtsm overlaps path paths tape_no all_states path_is_empty
      = loopTail tape_nos tape_no_index mtsm overlaps path paths tape_no all_states
          path_is_empty ⟨tape_no, cs⟩ iter1 b := by
  rw [loop_step_some iter cs iter1 hstep,
    loopStep_empty iter1 path overlaps all_states path_is_empty tape_no cs b hpie hb]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem dspec_pair {α β γ : Type _} (x : α × β) (k : α → β → Result γ) (p : γ → Prop) :
    Std.WP.dspec (let (a, b) := x; k a b) p ↔ Std.WP.dspec (k x.1 x.2) p := Iff.rfl

theorem loop_step_nonempty (iter : BTSIter32) (cs : Std.U32) (iter1 : BTSIter32)
    (hstep : alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter
      = Result.ok (some cs, iter1))
    (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
    (paths : alloc.vec.Vec MTStateVec) (tape_no : Std.U16) (all_states : MTSSet)
    (path_is_empty : Bool) (hne : ¬ (path_is_empty = true)) :
    automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
        iter tape_nos tape_no_index mtsm overlaps path paths tape_no all_states path_is_empty
      = (do
          let (iter2, overlap_allowed) ←
            loopStep iter1 path overlaps all_states path_is_empty tape_no cs
          loopTail tape_nos tape_no_index mtsm overlaps path paths tape_no all_states
            path_is_empty ⟨tape_no, cs⟩ iter2 overlap_allowed) := by
  rw [loop_step_some iter cs iter1 hstep]

/-- The non-empty-prefix branch of the loop body computes `allowed`. -/
theorem loopStep_eq_allowed (iter1 : BTSIter32) (path : MTStateVec)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (all_states : MTSSet)
    (path_is_empty : Bool) (tape_no : Std.U16) (cs : Std.U32) (pfx : List MTState)
    (hpath : path.val = pfx) (hne : ¬ (path_is_empty = true)) (hpfx : pfx ≠ []) :
    loopStep iter1 path overlaps all_states path_is_empty tape_no cs
      = Result.ok (iter1, allowed overlaps all_states pfx ⟨tape_no, cs⟩) := by
  have hlast : core.slice.Slice.last (alloc.vec.Vec.deref path) = Result.ok pfx.getLast? := by
    rw [Slice_last_eq, hpath]
  obtain ⟨pfx', prev, hpfx'⟩ : ∃ p q, pfx = p ++ [q] := by
    rcases List.eq_nil_or_concat pfx with h | ⟨l, x, h⟩
    · exact absurd h hpfx
    · exact ⟨l, x, by rw [h, List.concat_eq_append]⟩
  have hlast' : pfx.getLast? = some prev := by
    rw [hpfx']; exact getLast?_append_singleton pfx' prev
  rw [hlast'] at hlast
  simp only [loopStep, hne, Bool.false_eq_true, ite_false]
  simp only [hlast, Aeneas.Std.bind_ok]
  rw [get_overlaps_for_offset_eq]
  cases h1 : lookupBy mtStateBEq prev overlaps.overlaps.entries with
  | none =>
    rw [show allowed overlaps all_states pfx ⟨tape_no, cs⟩ = false from by
      simp only [allowed, hlast', h1]]
    simp
  | some m =>
    cases h2 : lookupBy eqI64 (0#i64) m.entries with
    | none =>
      rw [show allowed overlaps all_states pfx ⟨tape_no, cs⟩ = false from by
        simp only [allowed, hlast', h1, h2]]
      simp only [h2, Aeneas.Std.bind_ok]
    | some os =>
      obtain ⟨b, hb, hbiff⟩ := btreeSet_contains_exists os ⟨tape_no, cs⟩
      have hb' : memB ⟨tape_no, cs⟩ os.elems = b := bool_eq_of_iff (by rw [memB_iff, hbiff])
      rw [show allowed overlaps all_states pfx ⟨tape_no, cs⟩ = memB ⟨tape_no, cs⟩ os.elems from by
        simp only [allowed, hlast', h1, h2]]
      simp only [h2, Aeneas.Std.bind_ok, hb, hb']

/-! ## §14 The paths the loop still has to generate -/

noncomputable def loopPaths (l : List Std.U32) (tape_nos : Slice Std.U16)
    (tape_no_index : Std.Usize) (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (tape_no : Std.U16)
    (all_states : MTSSet) (pfx : List MTState) : List (List MTState) :=
  l.flatMap (fun cs =>
    if allowed overlaps all_states pfx ⟨tape_no, cs⟩ = true then
      genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
        (pfx ++ [⟨tape_no, cs⟩])
    else [])

theorem loopPaths_cons (cs : Std.U32) (rest : List Std.U32) (tape_nos : Slice Std.U16)
    (tape_no_index : Std.Usize) (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (tape_no : Std.U16)
    (all_states : MTSSet) (pfx : List MTState) :
    loopPaths (cs :: rest) tape_nos tape_no_index mtsm overlaps tape_no all_states pfx =
      (if allowed overlaps all_states pfx ⟨tape_no, cs⟩ = true then
        genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
          (pfx ++ [⟨tape_no, cs⟩])
       else []) ++ loopPaths rest tape_nos tape_no_index mtsm overlaps tape_no all_states pfx := by
  simp [loopPaths, List.flatMap_cons]

/-! ## §15 The loop spec -/

theorem loop_spec_aux (l : List Std.U32) :
    ∀ (iter : BTSIter32), iter.elems = l →
    ∀ (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
      (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
      (overlaps : automata.tape_overlaps.TapeOverlaps)
      (tape_no : Std.U16) (all_states : MTSSet) (path_is_empty : Bool)
      (path : MTStateVec) (paths : alloc.vec.Vec MTStateVec)
      (pfx : List MTState) (acc : List (List MTState)),
      path.val = pfx → vals paths = acc → path_is_empty = pfx.isEmpty →
      tape_no_index.val < tape_nos.val.length →
      pfx.length ≤ tape_no_index.val →
      paths.val.length + (loopPaths l tape_nos tape_no_index mtsm overlaps tape_no all_states
        pfx).length ≤ Std.Usize.max →
      (∀ (i' : Std.Usize), tape_no_index + 1#usize = Result.ok i' →
        i'.val = tape_no_index.val + 1 →
        ∀ (path' : MTStateVec) (paths' : alloc.vec.Vec MTStateVec)
          (pfx' : List MTState) (acc' : List (List MTState)),
          path'.val = pfx' → vals paths' = acc' → pfx' ≠ [] →
          pfx'.length ≤ i'.val →
          paths'.val.length + (genList mtsm overlaps emptySet
            (tape_nos.val.drop i'.val) pfx').length ≤ Std.Usize.max →
          Std.WP.dspec
            (automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths
              tape_nos i' mtsm overlaps path' paths')
            (fun pr => pr.1.val = pfx' ∧
              vals pr.2 = acc' ++ genList mtsm overlaps emptySet
                (tape_nos.val.drop i'.val) pfx')) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
          iter tape_nos tape_no_index mtsm overlaps path paths tape_no all_states path_is_empty)
        (fun pr => pr.1.val = pfx ∧
          vals pr.2 = acc ++ loopPaths l tape_nos tape_no_index mtsm overlaps tape_no
            all_states pfx) := by
  induction l with
  | nil =>
    intro iter helems tape_nos tape_no_index mtsm overlaps tape_no all_states path_is_empty
      path paths pfx acc hpath hacc hpe hlt hplen hlen hnext
    rw [automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop.eq_1,
      btreeSetIter_next_nil iter helems]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
    change Std.WP.dspec (Result.ok (path, paths)) _
    simp only [Std.WP.dspec_ok]
    exact ⟨hpath, by rw [hacc]; simp [loopPaths]⟩
  | cons cs rest ih =>
    intro iter helems tape_nos tape_no_index mtsm overlaps tape_no all_states path_is_empty
      path paths pfx acc hpath hacc hpe hlt hplen hlen hnext
    obtain ⟨iter1, hiter1, hstep⟩ := btreeSetIter_next_cons iter cs rest helems
    have hlenmax : tape_nos.val.length ≤ Std.Usize.max := Slice.length_ineq tape_nos
    have hmax : tape_no_index.val + 1 ≤ Std.Usize.max := by omega
    obtain ⟨i', hi', hi'val⟩ := Usize_add_eq tape_no_index 1#usize
      (by rw [Usize_one_val]; exact hmax)
    simp only [Usize_one_val] at hi'val
    rw [loopPaths_cons] at hlen ⊢
    rcases List.eq_nil_or_concat pfx with h0 | ⟨pfx', prev, h0⟩
    · rw [h0] at hpath hplen hlen hpe ⊢
      have hpie : path_is_empty = true := by rw [hpe]; rfl
      obtain ⟨b, hb, hbiff⟩ := btreeSet_contains_exists all_states ⟨tape_no, cs⟩
      rw [loop_step_empty iter cs iter1 hstep tape_nos tape_no_index mtsm overlaps path paths
        tape_no all_states path_is_empty b hpie hb]
      simp only [loopTail]
      have hallow : allowed overlaps all_states ([] : List MTState) ⟨tape_no, cs⟩ = b :=
        bool_eq_of_iff (by rw [allowed_empty, memB_iff, hbiff])
      simp only [hallow]
      by_cases hbtrue : b = true
      · -- allowed: push, recurse on the next tape, pop, continue
        simp only [hbtrue, reduceIte]
        have hb' : allowed overlaps all_states ([] : List MTState) ⟨tape_no, cs⟩ = true := by
          rw [hallow, hbtrue]
        simp only [hb', reduceIte, List.length_append, List.length_nil,
          Nat.add_zero] at hlen
        obtain ⟨path1, hpush, hval1⟩ := Vec_push_eq path ⟨tape_no, cs⟩ (by rw [hpath]; scalar_tac)
        rw [hpush, Aeneas.Std.bind_ok]
        rw [hi', Aeneas.Std.bind_ok]
        have hpne : ([] : List MTState) ++ [⟨tape_no, cs⟩] ≠ [] := by simp
        have hpval1 : path1.val = [] ++ [⟨tape_no, cs⟩] := by rw [hval1, hpath]
        have hplen1 : ([] ++ [⟨tape_no, cs⟩] : List MTState).length ≤ i'.val := by
          simp only [List.nil_append, List.length_singleton]
          rw [hi'val]; omega
        have hgen1 : genList mtsm overlaps emptySet (tape_nos.val.drop i'.val)
            ([] ++ [⟨tape_no, cs⟩]) =
            genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
              ([] ++ [⟨tape_no, cs⟩]) := by rw [hi'val]
        have hlen1 : paths.val.length + (genList mtsm overlaps emptySet
            (tape_nos.val.drop i'.val) ([] ++ [⟨tape_no, cs⟩])).length ≤ Std.Usize.max := by
          trace_state
          rw [hgen1]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hlen
        refine Std.WP.dspec_bind
          (hnext i' hi' hi'val path1 paths ([] ++ [⟨tape_no, cs⟩]) acc hpval1 hacc
            hpne hplen1 hlen1) ?_
        intro pr hpr
        obtain ⟨hpr1, hpr2⟩ := hpr
        rw [hi'val] at hpr2
        change Std.WP.dspec (do
          let (_, overlap_state_path3) ← alloc.vec.Vec.pop alloc.alloc.Global pr.1
          automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
            iter1 tape_nos tape_no_index mtsm overlaps overlap_state_path3 pr.2
            tape_no all_states path_is_empty) _
        obtain ⟨x, p3, hpop, hp3⟩ := Vec_pop_eq pr.1
        rw [hpop, Aeneas.Std.bind_ok, uncurry_apply_pair]
        have hpath3 : p3.val = [] := by rw [hp3, hpr1]; simp
        have hlen3 : pr.2.val.length + (loopPaths rest tape_nos tape_no_index mtsm overlaps
            tape_no all_states []).length ≤ Std.Usize.max := by
          have h2 : pr.2.val.length = acc.length +
              (genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
                ([] ++ [⟨tape_no, cs⟩])).length := by
            have h4 := congrArg List.length hpr2
            simp only [vals, List.length_map, List.length_append] at h4
            exact h4
          have h3 : paths.val.length = acc.length := vals_length paths acc hacc
          omega
        refine Std.WP.dspec_mono
          (ih iter1 hiter1 tape_nos tape_no_index mtsm overlaps tape_no all_states
            path_is_empty p3 pr.2 [] (acc ++ genList mtsm overlaps emptySet
              (tape_nos.val.drop (tape_no_index.val + 1)) ([] ++ [⟨tape_no, cs⟩]))
            hpath3 hpr2 hpe hlt (by simp) hlen3 hnext) ?_
        intro pr' hpr'
        obtain ⟨h1, h2⟩ := hpr'
        exact ⟨h1, by rw [h2]; simp [List.append_assoc]⟩
      · -- not allowed: continue with the same state
        have hb' : allowed overlaps all_states ([] : List MTState) ⟨tape_no, cs⟩ = false := by
          rw [hallow]; simpa using hbtrue
        have hbfalse : b = false := by simpa using hbtrue
        simp only [hbfalse, hb', ite_false, List.append_nil, List.length_nil,
          Nat.zero_add] at hlen ⊢
        refine Std.WP.dspec_mono
          (ih iter1 hiter1 tape_nos tape_no_index mtsm overlaps tape_no all_states
            path_is_empty path paths [] acc hpath hacc hpe hlt hplen hlen hnext) ?_
        intro pr hpr
        exact hpr
    · rw [h0, List.concat_eq_append] at hpath hplen hlen hpe ⊢
      have hpne : pfx' ++ [prev] ≠ ([] : List MTState) := by simp
      have hpie : path_is_empty = false := by rw [hpe]; simp
      have hne : ¬ (path_is_empty = true) := by rw [hpie]; simp
      rw [loop_step_nonempty iter cs iter1 hstep tape_nos tape_no_index mtsm overlaps path paths
        tape_no all_states path_is_empty hne]
      rw [loopStep_eq_allowed iter1 path overlaps all_states path_is_empty tape_no cs
        (pfx' ++ [prev]) hpath hne hpne]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      simp only [loopTail]
      by_cases hbtrue : allowed overlaps all_states (pfx' ++ [prev]) ⟨tape_no, cs⟩ = true
      · simp only [hbtrue, reduceIte]
        have hb' : allowed overlaps all_states (pfx' ++ [prev]) ⟨tape_no, cs⟩ = true := hbtrue
        simp only [hb', reduceIte, List.length_append, List.length_nil,
          Nat.add_zero] at hlen
        obtain ⟨path1, hpush, hval1⟩ := Vec_push_eq path ⟨tape_no, cs⟩ (by rw [hpath]; omega)
        rw [hpush, Aeneas.Std.bind_ok]
        rw [hi', Aeneas.Std.bind_ok]
        have hpne1 : (pfx' ++ [prev]) ++ [⟨tape_no, cs⟩] ≠ [] := by simp
        have hpval1 : path1.val = (pfx' ++ [prev]) ++ [⟨tape_no, cs⟩] := by rw [hval1, hpath]
        have hplen1 : ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩] : List MTState).length ≤ i'.val := by
          rw [hi'val]; simp only [List.length_append, List.length_singleton]
          simp_all
        have hgen1 : genList mtsm overlaps emptySet (tape_nos.val.drop i'.val)
            ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩]) =
            genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
              ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩]) := by rw [hi'val]
        have hlen1 : paths.val.length + (genList mtsm overlaps emptySet
            (tape_nos.val.drop i'.val) ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩])).length ≤
            Std.Usize.max := by
          rw [hgen1]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hlen
        refine Std.WP.dspec_bind
          (hnext i' hi' hi'val path1 paths ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩]) acc
            hpval1 hacc hpne1 hplen1 hlen1) ?_
        intro pr hpr
        obtain ⟨hpr1, hpr2⟩ := hpr
        rw [hi'val] at hpr2
        change Std.WP.dspec (do
          let (_, overlap_state_path3) ← alloc.vec.Vec.pop alloc.alloc.Global pr.1
          automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths_loop
            iter1 tape_nos tape_no_index mtsm overlaps overlap_state_path3 pr.2
            tape_no all_states path_is_empty) _
        obtain ⟨x, p3, hpop, hp3⟩ := Vec_pop_eq pr.1
        rw [hpop, Aeneas.Std.bind_ok, uncurry_apply_pair]
        have hpath3 : p3.val = pfx' ++ [prev] := by rw [hp3, hpr1]; simp
        have hlen3 : pr.2.val.length + (loopPaths rest tape_nos tape_no_index mtsm overlaps
            tape_no all_states (pfx' ++ [prev])).length ≤ Std.Usize.max := by
          have h2 : pr.2.val.length = acc.length +
              (genList mtsm overlaps emptySet (tape_nos.val.drop (tape_no_index.val + 1))
                ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩])).length := by
            have h4 := congrArg List.length hpr2
            simp only [vals, List.length_map, List.length_append] at h4
            exact h4
          have h3 : paths.val.length = acc.length := vals_length paths acc hacc
          omega
        refine Std.WP.dspec_mono
          (ih iter1 hiter1 tape_nos tape_no_index mtsm overlaps tape_no all_states
            path_is_empty p3 pr.2 (pfx' ++ [prev]) (acc ++ genList mtsm overlaps emptySet
              (tape_nos.val.drop (tape_no_index.val + 1))
              ((pfx' ++ [prev]) ++ [⟨tape_no, cs⟩]))
            hpath3 hpr2 hpe hlt hplen hlen3 hnext) ?_
        intro pr' hpr'
        obtain ⟨h1, h2⟩ := hpr'
        exact ⟨h1, by rw [h2]; simp [List.append_assoc]⟩
      · have hb' : allowed overlaps all_states (pfx' ++ [prev]) ⟨tape_no, cs⟩ = false := by
          simpa using hbtrue
        have hbfalse : (allowed overlaps all_states (pfx' ++ [prev]) ⟨tape_no, cs⟩) = false := hb'
        simp only [hb', ite_false, List.append_nil, List.length_nil,
          Nat.zero_add] at hlen ⊢
        refine Std.WP.dspec_mono
          (ih iter1 hiter1 tape_nos tape_no_index mtsm overlaps tape_no all_states
            path_is_empty path paths (pfx' ++ [prev]) acc hpath hacc hpe hlt hplen hlen hnext) ?_
        intro pr hpr
        exact hpr

/-! ## §16 `genList` at the head of the tape list -/

theorem cellStates_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap) (tn : Std.U16)
    (s : alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global)
    (h : lookupBy eqU16 tn mtsm.whitelist.entries = some s) :
    cellStates mtsm tn = s.elems := by
  simp [cellStates, h]

theorem cellStates_none (mtsm : automata.tape_overlaps.MultiTapeStatesMap) (tn : Std.U16)
    (h : lookupBy eqU16 tn mtsm.whitelist.entries = none) :
    cellStates mtsm tn = [] := by
  simp [cellStates, h]

theorem genList_nil_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (pfx : List MTState) :
    genList mtsm overlaps ast [] pfx = [pfx] := rfl

theorem genList_cons_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tn : Std.U16)
    (tns : List Std.U16) (pfx : List MTState) :
    genList mtsm overlaps ast (tn :: tns) pfx =
      (cellStates mtsm tn).flatMap (fun cs =>
        if allowed overlaps ast pfx ⟨tn, cs⟩ then genList mtsm overlaps ast tns (pfx ++ [⟨tn, cs⟩])
        else []) := rfl

theorem genList_drop_cons (tape_nos : Slice Std.U16) (i : Std.Usize) (tn : Std.U16)
    (hlt : i.val < tape_nos.val.length) (h : tape_nos.val[i.val] = tn) :
    tape_nos.val.drop i.val = tn :: tape_nos.val.drop (i.val + 1) := by
  rw [List.drop_eq_getElem_cons hlt, h]

theorem flatMap_genList_congr (l : List Std.U32) (tape_nos : Slice Std.U16) (i : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (tn : Std.U16)
    (all_states1 ast : MTSSet) (pfx : List MTState)
    (hall : ∀ cs : Std.U32, allowed overlaps all_states1 pfx ⟨tn, cs⟩ =
      allowed overlaps ast pfx ⟨tn, cs⟩) :
    loopPaths l tape_nos i mtsm overlaps tn all_states1 pfx =
      l.flatMap (fun cs => if allowed overlaps ast pfx ⟨tn, cs⟩ = true then
        genList mtsm overlaps ast (tape_nos.val.drop (i.val + 1)) (pfx ++ [⟨tn, cs⟩]) else []) := by
  rw [loopPaths]
  apply flatMap_congr
  intro cs _
  rw [hall cs]
  by_cases hc : allowed overlaps ast pfx ⟨tn, cs⟩ = true
  · simp only [hc, if_true, reduceIte]
    exact genList_ast_irrel mtsm overlaps emptySet ast _ (pfx ++ [⟨tn, cs⟩]) (by simp)
  · simp only [hc, if_false, Bool.false_eq_true, reduceIte]

/-! ## §17 The `_build_remap_state_paths` spec -/

theorem build_remap_state_paths_aux (tape_nos : Slice Std.U16) (n : Nat) :
    ∀ (tape_no_index : Std.Usize) (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
      (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
      (paths : alloc.vec.Vec MTStateVec) (pfx : List MTState) (acc : List (List MTState))
      (ast : MTSSet),
      tape_nos.val.length - tape_no_index.val ≤ n →
      path.val = pfx → vals paths = acc →
      pfx.length ≤ tape_no_index.val →
      (pfx = [] → ∀ tn : Std.U16, tape_nos.val[tape_no_index.val]? = some tn →
        automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast) →
      paths.val.length + (genList mtsm overlaps ast
        (tape_nos.val.drop tape_no_index.val) pfx).length ≤ Std.Usize.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths
          tape_nos tape_no_index mtsm overlaps path paths)
        (fun pr => pr.1.val = pfx ∧
          vals pr.2 = acc ++ genList mtsm overlaps ast
            (tape_nos.val.drop tape_no_index.val) pfx) := by
  induction n with
  | zero =>
    intro tape_no_index mtsm overlaps path paths pfx acc ast hle hpath hacc hplen hast hlen
    have hge : tape_nos.val.length ≤ tape_no_index.val := by omega
    rw [automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths.eq_1]
    rw [if_pos (show tape_no_index ≥ Slice.len tape_nos from by
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val]; exact hge)]
    have hdrop : tape_nos.val.drop tape_no_index.val = [] := List.drop_eq_nil_of_le hge
    have hlen1 : paths.val.length + 1 ≤ Std.Usize.max := by
      have h2 : (genList mtsm overlaps ast (tape_nos.val.drop tape_no_index.val) pfx).length = 1 := by
        rw [hdrop, genList_nil_eq]; rfl
      rw [h2] at hlen; exact hlen
    rw [cloneVec_mtState_id, Aeneas.Std.bind_ok]
    rw [hdrop, genList_nil_eq]
    obtain ⟨sp1, hpush, hval1⟩ := Vec_push_eq paths path hlen1
    rw [hpush, Aeneas.Std.bind_ok]
    simp only [Std.WP.dspec_ok]
    exact ⟨hpath, by rw [vals_push_eq paths sp1 path hval1, hacc, hpath]⟩
  | succ n ih =>
    intro tape_no_index mtsm overlaps path paths pfx acc ast hle hpath hacc hplen hast hlen
    rw [automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths.eq_1]
    by_cases hge : tape_no_index ≥ Slice.len tape_nos
    · rw [if_pos hge]
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val] at hge
      have hdrop : tape_nos.val.drop tape_no_index.val = [] := List.drop_eq_nil_of_le hge
      have hlen1 : paths.val.length + 1 ≤ Std.Usize.max := by
        have h2 : (genList mtsm overlaps ast (tape_nos.val.drop tape_no_index.val) pfx).length = 1 := by
          rw [hdrop, genList_nil_eq]; rfl
        rw [h2] at hlen; exact hlen
      rw [cloneVec_mtState_id, Aeneas.Std.bind_ok]
      rw [hdrop, genList_nil_eq]
      obtain ⟨sp1, hpush, hval1⟩ := Vec_push_eq paths path hlen1
      rw [hpush, Aeneas.Std.bind_ok]
      simp only [Std.WP.dspec_ok]
      exact ⟨hpath, by rw [vals_push_eq paths sp1 path hval1, hacc, hpath]⟩
    · rw [if_neg hge]
      rw [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] at hge
      obtain ⟨tn, htn, htnval⟩ := Slice_index_usize_eq tape_nos tape_no_index hge
      rw [htn, Aeneas.Std.bind_ok]
      rw [get_ref_eq]
      cases hlook : lookupBy eqU16 tn mtsm.whitelist.entries with
      | none =>
        simp only [Aeneas.Std.bind_ok]
        rw [show tape_nos.val.drop tape_no_index.val = tn :: tape_nos.val.drop (tape_no_index.val + 1)
          from genList_drop_cons tape_nos tape_no_index tn hge htnval.symm]
        rw [genList_cons_eq, show cellStates mtsm tn = [] from cellStates_none mtsm tn hlook]
        simp only [List.flatMap_nil]
        simp only [Std.WP.dspec_ok]
        exact ⟨hpath, by rw [hacc, List.append_nil]⟩
      | some s =>
        simp only [Aeneas.Std.bind_ok]
        have hdrop : tape_nos.val.drop tape_no_index.val =
            tn :: tape_nos.val.drop (tape_no_index.val + 1) :=
          genList_drop_cons tape_nos tape_no_index tn hge htnval.symm
        have hcells : cellStates mtsm tn = s.elems := cellStates_eq mtsm tn s hlook
        rw [hdrop] at hlen ⊢
        rw [genList_cons_eq, hcells] at hlen ⊢
        obtain ⟨s0, hnew, hs0⟩ := btreeSet_new_eq
        rw [hnew]; simp only [Aeneas.Std.bind_ok]
        have hise : alloc.vec.Vec.is_empty alloc.alloc.Global path = Result.ok pfx.isEmpty := by
          rw [Vec_is_empty_eq, hpath]
        rw [hise]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨iter0, hiter, hiterelems⟩ := btreeSet_iter_eq s
        rw [hiter]; simp only [Aeneas.Std.bind_ok]
        -- the recursive spec for the deeper tapes, from the strong induction hypothesis
        have hnext' : ∀ (i' : Std.Usize), tape_no_index + 1#usize = Result.ok i' →
            i'.val = tape_no_index.val + 1 →
            ∀ (path' : MTStateVec) (paths' : alloc.vec.Vec MTStateVec) (pfx' : List MTState)
              (acc' : List (List MTState)),
              path'.val = pfx' → vals paths' = acc' → pfx' ≠ [] →
              pfx'.length ≤ i'.val →
              paths'.val.length + (genList mtsm overlaps emptySet
                (tape_nos.val.drop i'.val) pfx').length ≤ Std.Usize.max →
              Std.WP.dspec
                (automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths
                  tape_nos i' mtsm overlaps path' paths')
                (fun pr => pr.1.val = pfx' ∧
                  vals pr.2 = acc' ++ genList mtsm overlaps emptySet
                    (tape_nos.val.drop i'.val) pfx') := by
          intro i' hi' hi'v path' paths' pfx' acc' hp' hacc' hpne' hplen' hlen'
          have hle' : tape_nos.val.length - i'.val ≤ n := by rw [hi'v]; omega
          exact ih i' mtsm overlaps path' paths' pfx' acc' emptySet hle' hp' hacc' hplen'
            (fun heq _ _ => absurd heq hpne') hlen'
        rcases List.eq_nil_or_concat pfx with h0 | ⟨pfx', prev, h0⟩
        · -- empty prefix: the state set is `get_states_for_tape`, i.e. `ast`
          rw [h0] at hpath hplen hlen hast ⊢
          have hgst : automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn =
              Result.ok ast := by
            refine hast rfl tn ?_
            rw [List.getElem?_eq_getElem hge, ← htnval]
          rw [if_pos (show ([] : List MTState).isEmpty = true from rfl)]
          rw [hgst]; simp only [Aeneas.Std.bind_ok]
          have hall : ∀ cs : Std.U32, allowed overlaps ast ([] : List MTState) ⟨tn, cs⟩ =
              allowed overlaps ast [] ⟨tn, cs⟩ := fun _ => rfl
          have hlenL : paths.val.length + (loopPaths s.elems tape_nos tape_no_index mtsm overlaps
              tn ast []).length ≤ Std.Usize.max := by
            rw [flatMap_genList_congr s.elems tape_nos tape_no_index mtsm overlaps tn ast ast []
              (fun _ => rfl)]
            exact hlen
          refine Std.WP.dspec_mono
            (loop_spec_aux s.elems iter0 hiterelems tape_nos tape_no_index mtsm overlaps tn ast
              ([] : List MTState).isEmpty path paths [] acc hpath hacc rfl hge (by simp) hlenL
              hnext') ?_
          intro pr hpr
          obtain ⟨h1, h2⟩ := hpr
          exact ⟨h1, by rw [h2, flatMap_genList_congr s.elems tape_nos tape_no_index mtsm
            overlaps tn ast ast [] hall]⟩
        · -- non-empty prefix: the state set is unused
          rw [h0, List.concat_eq_append] at hpath hplen hlen ⊢
          have hpi : (pfx' ++ [prev]).isEmpty = false := by simp
          rw [if_neg (show ¬ ((pfx' ++ [prev]).isEmpty = true) from by rw [hpi]; simp)]
          simp only [Aeneas.Std.bind_ok]
          have hne : (pfx' ++ [prev]) ≠ ([] : List MTState) := by simp
          have hall : ∀ cs : Std.U32,
              allowed overlaps s0 (pfx' ++ [prev]) ⟨tn, cs⟩ =
              allowed overlaps ast (pfx' ++ [prev]) ⟨tn, cs⟩ :=
            fun cs => allowed_ast_irrel overlaps s0 ast (pfx' ++ [prev]) ⟨tn, cs⟩ hne
          have hlenL : paths.val.length + (loopPaths s.elems tape_nos tape_no_index mtsm overlaps
              tn s0 (pfx' ++ [prev])).length ≤ Std.Usize.max := by
            rw [flatMap_genList_congr s.elems tape_nos tape_no_index mtsm overlaps tn s0 ast
              (pfx' ++ [prev]) hall]
            exact hlen
          refine Std.WP.dspec_mono
            (loop_spec_aux s.elems iter0 hiterelems tape_nos tape_no_index mtsm overlaps tn s0
              (pfx' ++ [prev]).isEmpty path paths (pfx' ++ [prev]) acc hpath hacc rfl hge hplen
              hlenL hnext') ?_
          intro pr hpr
          obtain ⟨h1, h2⟩ := hpr
          exact ⟨h1, by rw [h2, flatMap_genList_congr s.elems tape_nos tape_no_index mtsm
            overlaps tn s0 ast (pfx' ++ [prev]) hall]⟩

/-- The spec of `_build_remap_state_paths`, at an arbitrary index. -/
theorem build_remap_state_paths_spec (tape_nos : Slice Std.U16) (tape_no_index : Std.Usize)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (path : MTStateVec)
    (paths : alloc.vec.Vec MTStateVec) (pfx : List MTState) (acc : List (List MTState))
    (ast : MTSSet)
    (hpath : path.val = pfx) (hacc : vals paths = acc)
    (hplen : pfx.length ≤ tape_no_index.val)
    (hast : pfx = [] → ∀ tn : Std.U16, tape_nos.val[tape_no_index.val]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hlen : paths.val.length + (genList mtsm overlaps ast
      (tape_nos.val.drop tape_no_index.val) pfx).length ≤ Std.Usize.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder._build_remap_state_paths
        tape_nos tape_no_index mtsm overlaps path paths)
      (fun pr => pr.1.val = pfx ∧
        vals pr.2 = acc ++ genList mtsm overlaps ast
          (tape_nos.val.drop tape_no_index.val) pfx) :=
  build_remap_state_paths_aux tape_nos _ tape_no_index mtsm overlaps path paths pfx acc ast
    (Nat.le_refl _) hpath hacc hplen hast hlen

/-- The spec of the public `build_remap_state_paths`. -/
theorem build_remap_state_paths_dspec (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (hast : ∀ tn : Std.U16, tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hlen : (genList mtsm overlaps ast tape_nos.val []).length ≤ Std.Usize.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_state_paths
        tape_nos mtsm overlaps)
      (fun sp => vals sp = genList mtsm overlaps ast tape_nos.val []) := by
  have hcap : (alloc.vec.Vec.new MTStateVec).val = [] := Vec_new_val
  have hnew : vals (alloc.vec.Vec.new MTStateVec) = ([] : List (List MTState)) := by
    rw [vals, hcap]; rfl
  have hcapv : (alloc.vec.Vec.with_capacity MTState (Slice.len tape_nos)).val = [] :=
    Vec_with_capacity_val _
  have hzero : (0#usize).val = 0 := by simp
  simp only [automata.multi_tape_builder.MultiTapeBuilder.build_remap_state_paths]
  refine Std.WP.dspec_bind (build_remap_state_paths_spec tape_nos 0#usize mtsm overlaps
    (alloc.vec.Vec.with_capacity MTState (Slice.len tape_nos))
    (alloc.vec.Vec.new MTStateVec) [] [] ast hcapv hnew (by simp)
    (fun _ tn h => hast tn (by simpa using h)) (by simpa using hlen)) ?_
  intro pr hpr
  obtain ⟨h1, h2⟩ := hpr
  change Std.WP.dspec (Result.ok pr.2) _
  simp only [Std.WP.dspec_ok]
  rw [h2]
  simp [hzero]

end AutomataBuilder.BuildRemapStatePathsSpecs
