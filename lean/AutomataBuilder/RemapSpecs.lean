/-
Value specifications for the `MultiTapeStatePathRemap` helper functions.

`insert_overlap_path` (and its loop) classifies a state path: a halt path, a void path, or
a "normal" path that gets a fresh counter and is stored in the two remap maps. The
classification is computed by `is_halt_path` (an `Iterator::any`), `is_void_path` (an
`Iterator::all`) and `has_tape_no` (a `Slice::contains`), all of which this module reduces
to `List.any` / `List.all`.
-/
import AutomataBuilder.IteratorSpecs
import AutomataBuilder.KeyEqSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.RemapSpecs

/-- `has_tape_no` is `List.any` of the tape-number equality. -/
theorem has_tape_no_spec (self : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (tn : Std.U16) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.has_tape_no self tn =
      Result.ok (self.tape_nos.val.any (fun y => decide (tn = y))) := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.has_tape_no,
    Aeneas.Std.bind_ok]
  rw [IteratorSpecs.slice_contains_eq core.cmp.PartialEqU16 (fun a b => decide (a = b))
    (fun a b => KeyEqSpecs.u16_eq a b) (alloc.vec.Vec.deref self.tape_nos) tn]
  simp [alloc.vec.Vec.deref]

/-- `is_halt_path` is `List.any` of "the cell state is `HALT_STATE`". -/
theorem is_halt_path_spec (path : Slice automata.terms_multitape.MultiTapeState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path path =
      Result.ok (path.val.any (fun s =>
        decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))) := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path,
    core.slice.Slice.iter, Aeneas.Std.bind_ok]
  obtain ⟨b, it', h1, h2⟩ := IteratorSpecs.any_spec
    (automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool)
    (fun s => decide (s.tape_cell_state = automata.rule_generator.HALT_STATE))
    (fun f x => ⟨f, by
      simp [automata.multi_tape_builder.MultiTapeStatePathRemap.is_halt_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool.call_mut]⟩)
    ⟨path, 0⟩ ()
  rw [h1]
  simp only [Aeneas.Std.bind_ok]
  rw [h2]
  simp

/-- `is_void_path` is `List.all` of "the cell state is `VOID_STATE`". -/
theorem is_void_path_spec (path : Slice automata.terms_multitape.MultiTapeState) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path path =
      Result.ok (path.val.all (fun s =>
        decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))) := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path,
    core.slice.Slice.iter, Aeneas.Std.bind_ok]
  obtain ⟨b, it', h1, h2⟩ := IteratorSpecs.all_spec
    (automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool)
    (fun s => decide (s.tape_cell_state = automata.rule_generator.VOID_STATE))
    (fun f x => ⟨f, by
      simp [automata.multi_tape_builder.MultiTapeStatePathRemap.is_void_path.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool.call_mut]⟩)
    ⟨path, 0⟩ ()
  rw [h1]
  simp only [Aeneas.Std.bind_ok]
  rw [h2]
  simp

/-- `num_normal_remaps` is the length of the remap's binding list. -/
theorem num_normal_remaps_spec (self : automata.multi_tape_builder.MultiTapeStatePathRemap) :
    automata.multi_tape_builder.MultiTapeStatePathRemap.num_normal_remaps self =
      Result.ok (UScalar.ofNatCore
        (self.tape_state_path_remap.entries.length % 2 ^ UScalarTy.Usize.numBits)
        (Nat.mod_lt _ (pow_pos (by decide) _))) := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.num_normal_remaps]
  exact IndexMapSpecs.indexmap_len_eq _

end AutomataBuilder.RemapSpecs
namespace AutomataBuilder.RemapSpecs

/-! ## `remap_counter_end`

`remap_counter_end` is `remap_counter_start + IndexMap::len`, i.e. a `UScalar.cast` and a
checked `u32` addition (`num_normal_remaps_spec` above is its first half). Its *value* is
not needed for the emitted-table theorem — the remap loop only has to store the counter it
returns — so the loop spec below takes the counter existentially and `step` discharges the
addition under an overflow hypothesis.

-/

end AutomataBuilder.RemapSpecs
