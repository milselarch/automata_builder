/-
The offset/state map that `build_transitions_for_product` builds, and its first loop.

`build_transitions_for_product_loop0` walks the product's terms and, for each term, inserts
`state.1 ↦ state.2` into the `MultiTapeStatesMap` stored at `term.position`, creating an empty
states map when the position is new.  Stated against the association-list bridge.
-/
import AutomataBuilder.BTreeEntrySpecs
import AutomataBuilder.MultiTapeStatesSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs AutomataBuilder.LoopSpecs

namespace AutomataBuilder.TransitionProductSpecs

/-- The empty states map (the `Default` instance of `MultiTapeStatesMap`). -/
def emptyStates : automata.tape_overlaps.MultiTapeStatesMap :=
  { whitelist := { entries := [] } }

/-- `MultiTapeStatesMap::default` is the empty states map. -/
theorem default_eq :
    automata.tape_overlaps.MultiTapeStatesMap.Insts.CoreDefaultDefault.default =
      Result.ok emptyStates := by
  simp [automata.tape_overlaps.MultiTapeStatesMap.Insts.CoreDefaultDefault.default,
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
    emptyStates, Aeneas.Std.bind_ok]

/-- The state insert, as a pure function on the states map. -/
def insertStates (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16)
    (cell : Std.U32) : automata.tape_overlaps.MultiTapeStatesMap :=
  { whitelist := { entries :=
    (match entryIndexBy eqU16 tape_no m.whitelist.entries with
    | none => m.whitelist.entries ++ [(tape_no, { elems := (setInsertBy eqU32 cell []).2 })]
    | some p => m.whitelist.entries.set p.2
        (tape_no, { elems := (setInsertBy eqU32 cell p.1.elems).2 }) :
      List (Std.U16 × alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global)) } }

/-- `MultiTapeStatesMap::insert` computes `insertStates`. -/
theorem insertStates_eq (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16)
    (cell : Std.U32) :
    automata.tape_overlaps.MultiTapeStatesMap.insert m tape_no cell =
      Result.ok (insertStates m tape_no cell) :=
  multiTapeStatesMap_insert_eq m tape_no cell

/-- One step of the offset map: store `term.state` at `term.position`. -/
def insertAt (es : List (Std.I64 × automata.tape_overlaps.MultiTapeStatesMap))
    (t : automata.terms_multitape.MultiTapeTerm) :
    List (Std.I64 × automata.tape_overlaps.MultiTapeStatesMap) :=
  match entryIndexBy eqI64 t.position es with
  | none => es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)]
  | some p => es.set p.2 (t.position, insertStates p.1 t.state.1 t.state.2)

/-- The offset-map loop, proved: the resulting map's bindings are the input bindings with
`insertAt` folded over the remaining terms. -/
theorem build_transitions_for_product_loop0_spec :
    ∀ (iter : core.slice.iter.Iter automata.terms_multitape.MultiTapeTerm)
      (m : alloc.collections.btree.map.BTreeMap Std.I64
        automata.tape_overlaps.MultiTapeStatesMap alloc.alloc.Global),
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
          iter m)
        (fun res => res.entries = (remaining iter).foldl insertAt m.entries) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
  intros f hf iter m
  simp only
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i hlt
    have hpos := remaining_length_pos iter hlt
    simp
    simp only [remaining_cons iter hlt, List.foldl_cons]
    set t : automata.terms_multitape.MultiTapeTerm := iter.slice[iter.i] with ht
    cases t with
    | mk tpos tstate topt tdbg =>
      obtain ⟨tape_no, cell_state⟩ := tstate
      cases hE : entryIndexBy eqI64 tpos m.entries with
      | none =>
        simp [hE, insertAt,
          btree_entry_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdI64
            totalOrd_i64 eqI64 cmpEq_i64,
          automata.tape_overlaps.MultiTapeStatesMap.Insts.CoreDefaultDefault,
          automata.tape_overlaps.MultiTapeStatesMap.Insts.CoreDefaultDefault.default,
          alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default,
          alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault,
          alloc.collections.btree.map.entry.Entry.or_default,
          entryBack_vacant, insertStates_eq, Aeneas.Std.bind_ok]
        exact hf _ _
      | some p =>
        obtain ⟨mtsm, idx⟩ := p
        simp [hE, insertAt,
          btree_entry_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdI64
            totalOrd_i64 eqI64 cmpEq_i64,
          alloc.collections.btree.map.entry.Entry.or_default,
          entryBack_occupied, insertStates_eq, Aeneas.Std.bind_ok]
        exact hf _ _
  · rename_i hge
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hge
    simp [hnil]

end AutomataBuilder.TransitionProductSpecs
