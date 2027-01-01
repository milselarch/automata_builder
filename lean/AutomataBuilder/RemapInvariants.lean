/-
Residue 2's **invariants**: what the remap's insertion path has to maintain.

The remap lemmas of `RemapCodeGlue`/`OutputPathGlue` are stated modulo three properties of
`MultiTapeStatePathRemap`, and nothing in `RemapSpecs`/`RemapContainerSpecs` said anything about
them until now:

* `Indexed` (`RemapAbstraction` §3) — the forward entries carry the ids `2, 3, …` in order, the
  stored paths are distinct and none is the empty path (the model's `HALT` sentinel);
* `RemapLinked` (`RemapCodeGlue` §2) — the reverse container holds exactly the forward entries with
  the pair swapped;
* `Taped` (`OutputPathGlue` §5b) — every stored path has the remap's tape numbers, in order.

`WF` bundles them, and this module proves that the classification step of
`insert_overlap_path_loop` (`InsertOverlapPathSpecs.stepRemap`) preserves the bundle:

* §1 `pathEq` decides equality of paths (so "fresh" means "not stored");
* §2 the `IndexMap`/`HashMap` insert (`insertEq`) appends when the key is absent;
* §3 the three containers after a normal insertion, entry by entry;
* §4–§6 the preservation of `Indexed`, `RemapLinked` and `Taped` — the halt/void branches only
  touch `halt_state_paths`/`void_state_paths`, so they preserve the bundle definitionally;
* §7 `WF (stepRemap r path c)`, the loop's step;
* §8 the step's counter hypothesis `hc` is not free: `remap_counter_end`'s value is
  `entries.length + 2` (`remap_counter_start + num_normal_remaps`, which `InsertOverlapPathSpecs`
  deliberately leaves existential), under the `u32` size bound;
* §9 the assembled output-path fact (`OutputPathGlue.hout_of_shape`) at the bundle;
* §10 the **fold**: `RemapFold` (the remap-states loop) preserves the bundle, so `WF` is a property
  of the loop's output rather than a per-step hypothesis;
* §11 the reverse scan's answer is *determined* under `WF` — `revLookupRes r i` finds the very path
  whose `remapRes` is `i`, not merely some path (`RemapCodeGlue` §4 only knew the latter);
* §12 a *stored* path's `remapRes` is its id, plus the finding that the **reassigned** (output) path
  is not among the paths `build_remap_states` inserts — `href` is an extra obligation;
* §13 the initial remap (`new`) is `WF`: the empty-bundle check, modulo the caller's knowledge that
  `Vec::from`'s conversion succeeds (it is an axiom of `FunsExternal`);
* §15 `Covers`: the remap *stores* every path the loop was handed (halt/void paths go to their own
  buckets), which is `href`'s storage half — `href_of_covers` reduces it to "the reassigned path
  is one of the generated paths";
* §14 the **assembly**: `WF` of `build_remap_states_loop`'s output, and of the whole
  `build_remap_state_paths`-then-loop part of `build_remap_states`, with the generated paths'
  non-emptiness (`genList_length_eq`), tape order (`genList_tape_no_eq`) and validity
  (`validTapeNo`) read straight off the enumeration.
* §17 the same assembly with the **size bound in place of §14–§15's container-level counter
  hypothesis**: `wf_covers_build_remap_states_loop_bounded` (and its paths-level form) is what a
  caller holding a *call equation* can use, plus `wf_new`/`build_remap_states_eq_parts`, which read
  `MultiTapeStatePathRemap::new`'s bundle and a `build_remap_states` call's parts off the equations.
  §17 is what pins the top-level theorems' `rr` as the code's own `build_remap_states`.

The non-emptiness/tape-order hypotheses of §7 are the *generated* paths' own properties:
`GenListPaths.genList_length_eq` (a path of a non-empty tape list is non-empty) and
`GenListPaths.genList_tape_no_val_eq`.
-/
import AutomataBuilder.OutputPathGlue
import AutomataBuilder.InsertOverlapPathSpecs
import AutomataBuilder.GenListPaths
import AutomataBuilder.BuildRemapStatePathsLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.IndexMapSpecs
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.RemapAbstraction
open AutomataBuilder.RemapContainerSpecs
open AutomataBuilder.RemapCodeGlue (RemapLinked)
open AutomataBuilder.OutputPathGlue (Taped)
open AutomataBuilder.InsertOverlapPathSpecs

namespace AutomataBuilder.RemapInvariants

abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPV := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MTState := automata.terms_multitape.MultiTapeState

/-! ## §1 `pathEq` is path equality -/

theorem pathEq_iff (a b : MPV) : pathEq a b = true ↔ a = b := by
  rw [RemapContainerSpecs.pathEq, AutomataBuilder.KeyEqSpecs.eqList_mtState_iff]
  exact ⟨fun h => alloc.vec.Vec.ext a b h, fun h => by rw [h]⟩

/-! ## §2 `containsEq` and `insertEq` at the binding-list level -/

theorem containsEq_eq_false {Q K V : Type _} (eq : Q → K → Bool) (q : Q)
    (es : List (K × V)) : containsEq eq q es = false ↔ lookupEq eq q es = none := by
  unfold containsEq
  cases lookupEq eq q es <;> simp

/-- An insert of an absent key appends. -/
theorem insertEq_snd_of_lookupEq_none {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    ∀ {es : List (K × V)}, lookupEq eq k es = none →
      (insertEq eq k v es).2 = es ++ [(k, v)] := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    intro h
    obtain ⟨k', v'⟩ := kv
    by_cases hq : eq k k' = true
    · rw [lookupEq, if_pos hq] at h
      exact absurd h (by simp)
    · rw [lookupEq, if_neg hq] at h
      have hqf : eq k k' = false := by
        cases h' : eq k k' with
        | false => rfl
        | true => exact absurd h' hq
      have hrec : (insertEq eq k v rest).2 = rest ++ [(k, v)] := ih h
      rw [insertEq, hqf]
      simpa using hrec

/-- The `containsEq` form of the append lemma (`OutputPathGlue`'s and
`InsertOverlapPathSpecs`'s freshness hypotheses are stated with `containsEq`). -/
theorem insertEq_snd_of_not_contains {K V : Type _} (eq : K → K → Bool) (k : K) (v : V)
    {es : List (K × V)} (h : containsEq eq k es = false) :
    (insertEq eq k v es).2 = es ++ [(k, v)] :=
  insertEq_snd_of_lookupEq_none eq k v ((containsEq_eq_false eq k es).mp h)

/-! ## §3 The containers after a normal insertion -/

theorem entries_normalRemap {r : MP} {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false) :
    (normalRemap r path c).tape_state_path_remap.entries
      = r.tape_state_path_remap.entries ++ [(path, c)] := by
  simp only [normalRemap]
  exact insertEq_snd_of_not_contains pathEq path c hfresh

theorem entryIds_normalRemap {r : MP} {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false) :
    entryIds (normalRemap r path c) = entryIds r ++ [c.val] := by
  simp only [entryIds, entries_normalRemap hfresh, List.map_append, List.map_cons,
    List.map_nil]

theorem storedPaths_normalRemap {r : MP} {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false) :
    storedPaths (normalRemap r path c) = storedPaths r ++ [pathOfVec path] := by
  simp only [storedPaths, entries_normalRemap hfresh, List.map_append, List.map_cons,
    List.map_nil]

/-! ## §4 `Indexed` after a normal insertion

The ids of the stored entries stay `2, 3, …` because the new entry's counter is the next id
(`hc`), the stored paths stay distinct because the inserted path is fresh as a *code* path and
`Taped` turns a duplicate *model* path into a duplicate code path, and the `HALT` sentinel stays
out because a generated path is non-empty. -/

/-- The inserted path is not already stored, as a model path. -/
theorem not_mem_storedPaths {r : MP} {path : MPV}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false)
    (htns : path.val.map (fun s => s.tape_no) = r.tape_nos.val)
    (htaped : Taped r r.tape_nos.val) :
    pathOfVec path ∉ storedPaths r := by
  intro hmem
  simp only [storedPaths, List.mem_map] at hmem
  obtain ⟨kv, hkv, hx'⟩ := hmem
  have hcell : kv.1.val.map (fun s => s.tape_cell_state.val) =
      path.val.map (fun s => s.tape_cell_state.val) := hx'
  have htn : kv.1.val.map (fun s => s.tape_no) = path.val.map (fun s => s.tape_no) :=
    (AutomataBuilder.OutputPathGlue.taped_of_mem htaped hkv).trans htns.symm
  have hveq : kv.1.val = path.val :=
    AutomataBuilder.GenListPaths.states_eq_of_componentwise htn hcell
  have hveq' : kv.1 = path := alloc.vec.Vec.ext kv.1 path hveq
  have hpeq : pathEq path kv.1 = true := by
    rw [pathEq_iff, hveq']
  have hne_none : lookupEq pathEq path r.tape_state_path_remap.entries ≠ none := by
    intro hnone
    have hfalse := (AutomataBuilder.RemapCodeGlue.lookupEq_none_iff pathEq path _).mp hnone kv hkv
    rw [hpeq] at hfalse
    exact absurd hfalse (by simp)
  have hcne : containsEq pathEq path r.tape_state_path_remap.entries ≠ false :=
    fun hf => hne_none ((containsEq_eq_false pathEq path _).mp hf)
  exact hcne hfresh

theorem indexed_normalRemap {r : MP} (h : Indexed r) {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false)
    (hne : path.val ≠ [])
    (htns : path.val.map (fun s => s.tape_no) = r.tape_nos.val)
    (htaped : Taped r r.tape_nos.val)
    (hc : c.val = r.tape_state_path_remap.entries.length + 2) :
    Indexed (normalRemap r path c) := by
  have hins := entries_normalRemap (r := r) (path := path) (c := c) hfresh
  refine ⟨h.start_eq, ?_, ?_, ?_⟩
  · rw [entryIds_normalRemap hfresh, h.ids_eq, hins, List.length_append, List.length_cons,
      List.length_nil, List.range_succ, List.map_append, hc]
    simp
  · rw [storedPaths_normalRemap hfresh]
    rw [List.nodup_append]
    refine ⟨h.paths_nodup, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun he => not_mem_storedPaths hfresh htns htaped (he ▸ ha)
  · rw [storedPaths_normalRemap hfresh]
    intro hmem
    rcases List.mem_append.mp hmem with h' | h'
    · exact h.sentinel_not_mem h'
    · simp only [List.mem_singleton] at h'
      refine hne ?_
      have hmap : path.val.map (fun s => s.tape_cell_state.val) = [] := by
        simpa only [AutomataBuilder.RemapAbstraction.pathOfVec] using h'.symm
      exact List.map_eq_nil_iff.mp hmap

/-! ## §5 The reverse container after a normal insertion

`insert_overlap_path_loop`'s normal branch inserts `(path, c)` into the forward container *and*
`(c, path)` into the reverse one (`RemapContainerSpecs.hashmap_insert_path`), which is exactly what
`RemapLinked` asks for.  The reverse key `c` is absent because it is the largest id (`hc`) while the
reverse keys are the forward ids (`2 … n+1`). -/

/-- No reverse key reaches the fresh counter. -/
theorem rev_key_lt {r : MP} (hidx : Indexed r) (hlink : RemapLinked r)
    {kv : Std.U32 × MPV} (hkv : kv ∈ r.rev_state_path_remap.entries) :
    kv.1.val < r.tape_state_path_remap.entries.length + 2 := by
  rw [hlink.rev_entries] at hkv
  simp only [List.mem_map] at hkv
  obtain ⟨kv', hkv', he⟩ := hkv
  have h1 : kv.1 = kv'.2 := by rw [← he]
  have hmem : kv'.2.val ∈ entryIds r := List.mem_map.mpr ⟨kv', hkv', rfl⟩
  rw [hidx.ids_eq] at hmem
  obtain ⟨i, hi, hie⟩ := List.mem_map.mp hmem
  have hi' : i < r.tape_state_path_remap.entries.length := List.mem_range.mp hi
  rw [h1, ← hie]
  omega

theorem rev_entries_normalRemap {r : MP} (hidx : Indexed r) (hlink : RemapLinked r)
    {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false)
    (hc : c.val = r.tape_state_path_remap.entries.length + 2) :
    (normalRemap r path c).rev_state_path_remap.entries
      = (normalRemap r path c).tape_state_path_remap.entries.map
        (fun kv => (kv.2, kv.1)) := by
  have hfwd := entries_normalRemap (r := r) (path := path) (c := c) hfresh
  have hrevfresh : containsEq (fun a b : Std.U32 => decide (a = b)) c
      r.rev_state_path_remap.entries = false := by
    rw [containsEq_eq_false, AutomataBuilder.RemapCodeGlue.lookupEq_none_iff]
    intro kv hkv
    have hlt := rev_key_lt hidx hlink hkv
    have hne : ¬ (c = kv.1) := by
      intro he
      rw [← hc] at hlt
      rw [he] at hlt
      omega
    simp [hne]
  have hrev := insertEq_snd_of_not_contains (fun a b : Std.U32 => decide (a = b)) c path
    hrevfresh
  rw [show (normalRemap r path c).rev_state_path_remap.entries
      = r.rev_state_path_remap.entries ++ [(c, path)] from hrev]
  rw [show (normalRemap r path c).tape_state_path_remap.entries
      = r.tape_state_path_remap.entries ++ [(path, c)] from hfwd]
  rw [List.map_append, ← hlink.rev_entries]
  rfl

/-! ## §6 The tape-order invariant, and the bundle

The remap's three invariants, as one predicate: this is what every lemma of `RemapCodeGlue` and
`OutputPathGlue` takes. -/

structure WF (r : MP) : Prop extends RemapLinked r where
  taped : Taped r r.tape_nos.val

theorem taped_normalRemap {r : MP} {path : MPV} {c : Std.U32}
    (h : Taped r r.tape_nos.val)
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false)
    (htns : path.val.map (fun s => s.tape_no) = r.tape_nos.val) :
    Taped (normalRemap r path c) (normalRemap r path c).tape_nos.val := by
  intro kv hkv
  have hins := entries_normalRemap (r := r) (path := path) (c := c) hfresh
  rw [show (normalRemap r path c).tape_state_path_remap.entries
      = r.tape_state_path_remap.entries ++ [(path, c)] from hins] at hkv
  rcases List.mem_append.mp hkv with hkv | hkv
  · exact h kv hkv
  · rcases List.mem_singleton.mp hkv with rfl
    exact htns

theorem wf_normalRemap {r : MP} (h : WF r) {path : MPV} {c : Std.U32}
    (hfresh : containsEq pathEq path r.tape_state_path_remap.entries = false)
    (hne : path.val ≠ [])
    (htns : path.val.map (fun s => s.tape_no) = r.tape_nos.val)
    (hc : c.val = r.tape_state_path_remap.entries.length + 2) :
    WF (normalRemap r path c) :=
  ⟨⟨indexed_normalRemap h.toRemapLinked.toIndexed hfresh hne htns h.taped hc,
    rev_entries_normalRemap h.toRemapLinked.toIndexed h.toRemapLinked hfresh hc⟩,
    taped_normalRemap h.taped hfresh htns⟩

/-! ## §7 The classification step preserves the bundle -/

theorem wf_haltRemap {r : MP} (h : WF r) (path : MPV) : WF (haltRemap r path) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact h.toRemapLinked.toIndexed.start_eq
  · exact h.toRemapLinked.toIndexed.ids_eq
  · exact h.toRemapLinked.toIndexed.paths_nodup
  · exact h.toRemapLinked.toIndexed.sentinel_not_mem
  · exact h.toRemapLinked.rev_entries
  · exact h.taped

theorem wf_voidRemap {r : MP} (h : WF r) (path : MPV) : WF (voidRemap r path) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact h.toRemapLinked.toIndexed.start_eq
  · exact h.toRemapLinked.toIndexed.ids_eq
  · exact h.toRemapLinked.toIndexed.paths_nodup
  · exact h.toRemapLinked.toIndexed.sentinel_not_mem
  · exact h.toRemapLinked.rev_entries
  · exact h.taped

/-- **The loop's step preserves the invariants** — `InsertOverlapPathSpecs.stepRemap`. -/
theorem wf_stepRemap {r : MP} (h : WF r) {path : MPV} {c : Std.U32}
    (hne : path.val ≠ [])
    (htns : path.val.map (fun s => s.tape_no) = r.tape_nos.val)
    (hc : c.val = r.tape_state_path_remap.entries.length + 2) :
    WF (stepRemap r path c) := by
  by_cases hb : containsEq pathEq path r.tape_state_path_remap.entries = true
  · rw [stepRemap, ite_eq_left hb]
    exact h
  · have hf : containsEq pathEq path r.tape_state_path_remap.entries = false := by
      cases h' : containsEq pathEq path r.tape_state_path_remap.entries with
      | false => rfl
      | true => exact absurd h' hb
    rw [stepRemap, ite_eq_right hb]
    by_cases hhalt : haltPath path = true
    · rw [show applyClassify r path c = haltRemap r path from
        congrArg Prod.snd (classify_apply_halt r path c hhalt)]
      exact wf_haltRemap h path
    · have hhalt' : haltPath path = false := by
        cases h' : haltPath path with
        | false => rfl
        | true => exact absurd h' hhalt
      by_cases hvoid : voidPath path = true
      · rw [show applyClassify r path c = voidRemap r path from
          congrArg Prod.snd (classify_apply_void r path c hhalt' hvoid)]
        exact wf_voidRemap h path
      · have hvoid' : voidPath path = false := by
          cases h' : voidPath path with
          | false => rfl
          | true => exact absurd h' hvoid
        rw [show applyClassify r path c = normalRemap r path c from
          congrArg Prod.snd (classify_apply_normal r path c hhalt' hvoid')]
        exact wf_normalRemap h hf hne htns hc

/-! ## §8 The fresh counter is `entries.length + 2`

§7's `hc` is not free: `remap_counter_end r` is `remap_counter_start + num_normal_remaps r`
(`RemapSpecs`), i.e. `2 + entries.length` — the cast to `U32` and the checked addition are the only
content, and both need the size bound `entries.length + 2 ≤ U32.max` (a `u32` id must fit; the
remap's ids are the code's `CellState`s).  This is the "remap loop only has to store the counter it
returns" note of `RemapSpecs` turned into the value the invariant needs. -/

/-- The `Usize → U32` cast of the normal-remaps count, at the value level. -/
theorem cast_val (n : Nat) (hbound : n + 2 ≤ Std.U32.max) :
    (UScalar.cast .U32 (UScalar.ofNatCore (n % 2 ^ UScalarTy.Usize.numBits)
        (Nat.mod_lt _ (pow_pos (by decide) _)))).val = n := by
  have hn32 : n < 2 ^ 32 := by
    rw [U32.max_eq] at hbound
    omega
  have hn32' : n < 4294967296 := by omega
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, UScalarTy.Usize_numBits_eq,
    UScalarTy.U32_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> simp [hn32']

theorem remap_counter_end_eq {r : MP} (hidx : Indexed r)
    (hbound : r.tape_state_path_remap.entries.length + 2 ≤ Std.U32.max) :
    ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end r = Result.ok c ∧
      c.val = r.tape_state_path_remap.entries.length + 2 := by
  have hi := AutomataBuilder.RemapSpecs.num_normal_remaps_spec r
  have hcast := cast_val r.tape_state_path_remap.entries.length hbound
  unfold automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end
  rw [hi]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
  obtain ⟨c, hc, hcval⟩ := AutomataBuilder.ResultLaws.spec_ok_value
    (Aeneas.Std.UScalar.add_spec (ty := .U32) (x := r.remap_counter_start)
      (y := UScalar.cast .U32 (UScalar.ofNatCore
        (r.tape_state_path_remap.entries.length % 2 ^ UScalarTy.Usize.numBits)
        (Nat.mod_lt _ (pow_pos (by decide) _)))) (by
        rw [hcast, hidx.start_eq, UScalar.max_UScalarTy_U32_eq]
        omega))
  exact ⟨c, hc, by rw [hcval, hcast, hidx.start_eq]; omega⟩

/-! ## §9 The output-path capstone, at the bundle

`OutputPathGlue.hout_of_shape` (§7 there) at `WF`: the two invariants it wants plus `htaped` are the
bundle, so a caller that maintains `WF` only has to hand over the tape order. -/

theorem hout_of_shape {r : MP} (h : WF r)
    {q0 : Std.U32} {sp : MPV} {u : Std.U32}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {tapes : TapeOrder} {a0 : StatePath}
    {writes : List (TapeNo × CellState)}
    (hV : q0 ≠ automata.rule_generator.VOID_STATE)
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r q0 = .Ok (some sp))
    (hid : q0.val = idOf (absRemap r) a0)
    (htape_nos : r.tape_nos.val.map (fun u => u.val) = tapes)
    (hpw : ∀ s ∈ sp.val, ∃ w : Std.U32,
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 s.tape_no pw.entries
        = some w ∧
      w.val = (writeOf writes s.tape_no.val).getD
        (lookupPath tapes a0 s.tape_no.val))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hHg : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = false)
    (hVg : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = false) :
    u.val = idOf (absRemap r) (applyWritesToPath tapes a0 writes) :=
  AutomataBuilder.OutputPathGlue.hout_of_shape h.toRemapLinked.toIndexed h.toRemapLinked hV hsp
    hid h.taped htape_nos hpw href hHg hVg


/-! ## §10 The fold

`wf_stepRemap` is one insertion; `build_remap_states_loop_spec` walks a list through
`InsertOverlapPathSpecs.RemapFold`.  The induction below carries the three hypotheses the step
needs: the bundle at the current remap, every remaining path non-empty and of the remap's tape
order, and the `u32` size bound `entries.length + ps.length + 2 ≤ U32.max` (the bound shrinks by
one per step, which is what `remap_counter_end_eq`'s `hc` needs; `stepRemap` grows the entry list by
at most one, so the bound is threaded). -/

/-- An insert grows the binding list by at most one. -/
theorem insertEq_snd_length {K V : Type _} (eq : K → K → Bool) (k : K) (v : V) :
    ∀ {es : List (K × V)}, (insertEq eq k v es).2.length ≤ es.length + 1 := by
  intro es
  induction es with
  | nil => simp [insertEq]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    rw [insertEq]
    split
    · simp
    · simp only [List.length_cons]
      omega

/-- A step grows the entry list by at most one (the halt/void branches leave it alone, the normal
branch inserts one binding). -/
theorem stepRemap_entries_length_le (m : MP) (path : MPV) (c : Std.U32) :
    (stepRemap m path c).tape_state_path_remap.entries.length
      ≤ m.tape_state_path_remap.entries.length + 1 := by
  rw [stepRemap]
  split
  · simp
  · by_cases hhalt : haltPath path = true
    · rw [show applyClassify m path c = haltRemap m path from
        congrArg Prod.snd (classify_apply_halt m path c hhalt)]
      simp [haltRemap]
    · have hhalt' : haltPath path = false := by
        cases h' : haltPath path with
        | false => rfl
        | true => exact absurd h' hhalt
      by_cases hvoid : voidPath path = true
      · rw [show applyClassify m path c = voidRemap m path from
          congrArg Prod.snd (classify_apply_void m path c hhalt' hvoid)]
        simp [voidRemap]
      · have hvoid' : voidPath path = false := by
          cases h' : voidPath path with
          | false => rfl
          | true => exact absurd h' hvoid
        rw [show applyClassify m path c = normalRemap m path c from
          congrArg Prod.snd (classify_apply_normal m path c hhalt' hvoid')]
        simp only [normalRemap]
        have := insertEq_snd_length pathEq path c (es := m.tape_state_path_remap.entries)
        omega

/-- **The fold preserves the invariants**: the whole remap loop, not just one step. -/
theorem wf_remapFold :
    ∀ (m : MP) (ps : List MPV) (m' : MP), RemapFold m ps m' →
      WF m →
      (∀ p ∈ ps, p.val ≠ [] ∧ p.val.map (fun s => s.tape_no) = m.tape_nos.val) →
      m.tape_state_path_remap.entries.length + ps.length + 2 ≤ Std.U32.max → WF m' := by
  intro m ps m' h
  induction h with
  | nil m => intro hwf _ _; exact hwf
  | cons m p ps c m' hcounter htail ih =>
    intro hwf hall hbound
    have hb : m.tape_state_path_remap.entries.length + 2 ≤ Std.U32.max := by
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨c', hc', hcv⟩ := remap_counter_end_eq hwf.toRemapLinked.toIndexed hb
    rw [hcounter] at hc'
    have hcc : c = c' := Result.ok_injective hc'
    have hcv' : c.val = m.tape_state_path_remap.entries.length + 2 := by
      rw [hcc]; exact hcv
    have hp := hall p (by simp)
    have hstep : WF (stepRemap m p c) := wf_stepRemap hwf hp.1 hp.2 hcv'
    refine ih hstep ?_ ?_
    · intro p' hp'
      have h' := hall p' (by simp [hp'])
      exact ⟨h'.1, by rw [stepRemap_tape_nos]; exact h'.2⟩
    · have hle := stepRemap_entries_length_le m p c
      simp only [List.length_cons] at hbound ⊢
      omega


/-! ## §11 The reverse lookup finds *this* path

`RemapCodeGlue.revLookupRes_exists` (§4 there) gives a hit at *some* path; `hout_of_shape` (and the
enumeration's `hsp`) needs the hit at the path the caller looked up.  That is free: `Indexed.ids_eq`
makes the entries' ids consecutive, so two entries with the same id are the same entry, and the
reverse container holds exactly one entry per id (`RemapLinked`) — the scan's answer is therefore
determined, not merely defined. -/

/-- The `lookupBy` witness (the `eq kv.1 k` orientation of `RemapCodeGlue.lookupEq_some_witness`). -/
theorem lookupBy_some_witness {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ {es : List (K × V)} {v : V}, lookupBy eq k es = some v →
      ∃ kv ∈ es, eq kv.1 k = true ∧ kv.2 = v := by
  intro es
  induction es with
  | nil => intro v h; simp [lookupBy] at h
  | cons kv rest ih =>
    intro v h
    simp only [lookupBy] at h
    by_cases hc : eq kv.1 k = true
    · rw [ite_eq_left hc] at h
      exact ⟨kv, List.mem_cons_self, hc, Option.some.inj h⟩
    · rw [ite_eq_right hc] at h
      obtain ⟨kv', hkv', he, hv⟩ := ih h
      exact ⟨kv', List.mem_cons_of_mem kv hkv', he, hv⟩

/-- Under `Indexed`, two entries with the same id are equal. -/
theorem entries_eq_of_id_eq {r : MP} (hidx : Indexed r) {kv kv' : MPV × Std.U32}
    (hk : kv ∈ r.tape_state_path_remap.entries)
    (hk' : kv' ∈ r.tape_state_path_remap.entries) (h : kv.2.val = kv'.2.val) : kv = kv' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk'
  have hi' : i < r.tape_state_path_remap.entries.length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hj' : j < r.tape_state_path_remap.entries.length :=
    (List.getElem?_eq_some_iff.mp hj).1
  have e1 : (entryIds r)[i]? = some kv.2.val := by
    simp only [entryIds, List.getElem?_map, hi, Option.map_some]
  have e2 : (entryIds r)[j]? = some kv'.2.val := by
    simp only [entryIds, List.getElem?_map, hj, Option.map_some]
  rw [hidx.ids_eq] at e1 e2
  have h1 : i + 2 = kv.2.val := by
    simpa [List.getElem?_map, List.getElem?_range, hi'] using e1
  have h2 : j + 2 = kv'.2.val := by
    simpa [List.getElem?_map, List.getElem?_range, hj'] using e2
  have hij : i = j := by omega
  subst hij
  rw [hi] at hj
  exact Option.some.inj hj

/-- **The code's `rev_lookup` of a path's own id finds that path** — the `hsp` of
`emitsRuleOf_of_shape`, at the path the enumeration looked up. -/
theorem revLookupRes_of_remapRes {r : MP} (h : WF r) {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    AutomataBuilder.ComboLeafSpecs.revLookupRes r i = .Ok (some sp) := by
  obtain ⟨kv, hkv, hpaths, hid⟩ := AutomataBuilder.RemapCodeGlue.remapRes_witness hH hV hremap
  have hidx := h.toRemapLinked.toIndexed
  have hneH : ¬ i = automata.rule_generator.HALT_STATE := by
    rw [← hid]; exact AutomataBuilder.RemapCodeGlue.ne_halt_of_mem hidx hkv
  have hneV : ¬ i = automata.rule_generator.VOID_STATE := by
    rw [← hid]; exact AutomataBuilder.RemapCodeGlue.ne_void_of_mem hidx hkv
  have hmem : (i, kv.1) ∈ r.rev_state_path_remap.entries := by
    rw [h.toRemapLinked.rev_entries]
    exact List.mem_map.mpr ⟨kv, hkv, by rw [hid]⟩
  obtain ⟨w, hw⟩ :=
    AutomataBuilder.RemapCodeGlue.lookupBy_some_of_mem AutomataBuilder.MapSpecs.eqU32
      AutomataBuilder.RemapCodeGlue.eqU32_true_iff hmem
  obtain ⟨kv', hkv', he', hv'⟩ :=
    lookupBy_some_witness AutomataBuilder.MapSpecs.eqU32 i hw
  obtain ⟨kv'', hkv'', hswap⟩ := List.mem_map.mp (h.toRemapLinked.rev_entries ▸ hkv')
  subst hswap
  have hkey : kv''.2.val = kv.2.val := by
    have h1 : kv''.2 = i :=
      (AutomataBuilder.RemapCodeGlue.eqU32_true_iff kv''.2 i).mp he'
    rw [h1, ← hid]
  have hsame : kv'' = kv := entries_eq_of_id_eq hidx hkv'' hkv hkey
  have hwp : w = kv.1 := by
    rw [← hv', hsame]
  have hsp : sp = kv.1 := alloc.vec.Vec.ext sp kv.1 hpaths
  simp only [AutomataBuilder.ComboLeafSpecs.revLookupRes, hneH, hneV, if_false, hw, hwp, hsp]



/-! ## §12 `remap` on a *stored* path, and what `href` costs

`emitsRuleOf_of_shape`'s `href` (`ComboLeafSpecs.remapRes r (reassignedPath sp pw) = .Ok u`) is
the output path's id.  The direction needed here is "stored ⟹ `remap` succeeds with the stored id",
which is the converse of `RemapCodeGlue.remapRes_witness`; the only content is that the scan's
answer is the entry it finds, i.e. that no *earlier* entry has the same code path — which is
`Indexed.paths_nodup` read through `pathOfVec`.

**Where the hypothesis comes from — and why it is not free.**  `build_remap_states` inserts exactly
the paths `build_remap_state_paths` returned (`Funs.build_remap_states`: the loop over
`build_remap_state_paths(tape_nos, multi_tape_states_map, tape_overlaps)`), i.e. the offset-`0`
overlap paths `genList mtsm overlaps ast tape_nos.val []`.  The *reassigned* (output) path is never
inserted: nothing in `multi_tape_builder.rs` feeds `reassign_state_path`'s result back into the
remap.  So "the output path is stored" is **not** a consequence of the remap's invariants — it is an
extra obligation on `compile_tapes`' construction, and the natural place to prove it is the
whitelist: `build_global_state_path_remap` fills `multi_tape_states_map` with *both* the products'
output writes (`build_global_state_path_remap_loop0_loop0`) and their input terms
(`…_loop1`), so every state of the output path is in the map; what is missing is the overlap
condition `genList`'s `allowed` asks for.  That is the same "whitelist ↔ product terms" bridge that
residue 3 (`htest`) and `hwf` need, so `href` should be stated there, per combo, as
`(reassignedPath sp pw, u) ∈ r.tape_state_path_remap.entries`. -/

/-- Under `Indexed`, two entries with the same *model* path are the same entry. -/
theorem entries_eq_of_pathOfVec_eq {r : MP} (hidx : Indexed r) {kv kv' : MPV × Std.U32}
    (hk : kv ∈ r.tape_state_path_remap.entries)
    (hk' : kv' ∈ r.tape_state_path_remap.entries)
    (h : pathOfVec kv.1 = pathOfVec kv'.1) : kv = kv' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk'
  have hi' : i < r.tape_state_path_remap.entries.length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hj' : j < r.tape_state_path_remap.entries.length :=
    (List.getElem?_eq_some_iff.mp hj).1
  have e1 : (storedPaths r)[i]? = some (pathOfVec kv.1) := by
    simp only [storedPaths, List.getElem?_map, hi, Option.map_some]
  have e2 : (storedPaths r)[j]? = some (pathOfVec kv'.1) := by
    simp only [storedPaths, List.getElem?_map, hj, Option.map_some]
  have heq : (storedPaths r)[i]? = (storedPaths r)[j]? := by rw [e1, e2, h]
  have hij : i = j :=
    (List.Nodup.getElem?_inj (xs := storedPaths r) (by simpa [storedPaths] using hi')
      hidx.paths_nodup).mp heq
  subst hij
  rw [hi] at hj
  exact Option.some.inj hj

/-- **A stored path's `remap` is its id.** -/
theorem remapRes_of_mem {r : MP} (hidx : Indexed r) {kv : MPV × Std.U32}
    (hkv : kv ∈ r.tape_state_path_remap.entries)
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref kv.1) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref kv.1) = false) :
    AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref kv.1) = .Ok kv.2 := by
  have hspv : (alloc.vec.Vec.deref kv.1).val = kv.1.val :=
    AutomataBuilder.RemapCodeGlue.deref_val kv.1
  have hrefl : AutomataBuilder.ComboLeafSpecs.PathKeyEq (alloc.vec.Vec.deref kv.1) kv.1 = true := by
    simp only [AutomataBuilder.ComboLeafSpecs.PathKeyEq, hspv,
      AutomataBuilder.KeyEqSpecs.eqList_mtState_iff]
  have hne : lookupEq AutomataBuilder.ComboLeafSpecs.PathKeyEq (alloc.vec.Vec.deref kv.1)
      r.tape_state_path_remap.entries ≠ none := by
    intro hnone
    have hfalse := (AutomataBuilder.RemapCodeGlue.lookupEq_none_iff _ _ _).mp hnone kv hkv
    rw [hrefl] at hfalse
    exact absurd hfalse (by simp)
  obtain ⟨w, hw⟩ : ∃ w, lookupEq AutomataBuilder.ComboLeafSpecs.PathKeyEq
      (alloc.vec.Vec.deref kv.1) r.tape_state_path_remap.entries = some w := by
    cases h : lookupEq AutomataBuilder.ComboLeafSpecs.PathKeyEq (alloc.vec.Vec.deref kv.1)
      r.tape_state_path_remap.entries with
    | none => exact absurd h hne
    | some w => exact ⟨w, rfl⟩
  obtain ⟨kv', hkv', he, hv⟩ :=
    AutomataBuilder.RemapCodeGlue.lookupEq_some_witness _ _ hw
  have hpaths : kv'.1 = kv.1 := by
    have h1 : (alloc.vec.Vec.deref kv.1).val = kv'.1.val :=
      (AutomataBuilder.KeyEqSpecs.eqList_mtState_iff).mp he
    exact alloc.vec.Vec.ext kv'.1 kv.1 (by rw [← h1, hspv])
  have hsame : kv' = kv :=
    entries_eq_of_pathOfVec_eq hidx hkv' hkv (by simp only [pathOfVec, hpaths])
  have hwv : w = kv.2 := by rw [← hv, hsame]
  simp only [AutomataBuilder.ComboLeafSpecs.remapRes]
  rw [if_neg (by rw [hH]; simp), if_neg (by rw [hV]; simp), hw, hwv]



/-! ## §13 The initial remap is `WF`

`WF` says nothing about `new`'s four containers beyond "the two maps are empty", and that part is
`rfl`-level: `IndexMap::new`/`HashMap::new` are literally `Result.ok { entries := [] }`
(`FunsExternal`) and `MultiTapeStatePathRemap::new` packs them into `remapOf`.  So §13 is the shape
lemma to apply at `new`'s call site (`remapOf v start bs bs im hm`, i.e. the same set for
`void_state_paths`/`halt_state_paths`, which `WF` ignores).

What it deliberately does *not* cover is that `new` **succeeds**: its first step is
`Vec.Insts.CoreConvertFromShared0Slice.from`, an axiom of `FunsExternal`, so "the conversion does not
fail" is a caller-level fact about the generated code, not something `WF` can supply.  Together with
§10 and `GenListPaths.genList_length_eq`/`genList_tape_no_val_eq` this is everything needed for
`build_remap_states_loop`'s output to be `WF` (the size bound is the caller's, from `genList`'s
length). -/

theorem wf_remapOf (v : alloc.vec.Vec Std.U16) (start : Std.U32) (hstart : start.val = 2)
    (bs : alloc.collections.btree.set.BTreeSet MPV alloc.alloc.Global)
    (im : indexmap.map.IndexMap MPV Std.U32 std.hash.random.RandomState)
    (hm : std.collections.hash.map.HashMap Std.U32 MPV std.hash.random.RandomState
      alloc.alloc.Global)
    (him : im.entries = []) (hhm : hm.entries = []) :
    WF (remapOf v start bs bs im hm) := by
  refine ⟨⟨⟨hstart, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [entryIds, remapOf, him, List.map_nil, List.length_nil, List.range_zero]
  · simp only [storedPaths, remapOf, him, List.map_nil, List.nodup_nil]
  · simp only [storedPaths, remapOf, him, List.map_nil, List.not_mem_nil, not_false_eq_true]
  · simp only [remapOf, him, hhm, List.map_nil]
  · intro kv hkv
    simp only [remapOf, him, List.not_mem_nil] at hkv


/-! ## §14 The assembly: `WF` of the remap loop's output

§10 turns a `RemapFold` into `WF` of its endpoint; `InsertOverlapPathSpecs` gives the fold
`build_remap_states_loop` computes.  What is left is bookkeeping: the loop's side conditions are
the *generated* paths' own properties (`genList_tape_no_eq`, `genList_length_eq`) and
`validTapeNo`, which a generated path satisfies because its tape numbers are the tape list.
The two theorems below are the middle of `build_remap_states` (everything after `new`); the one
thing they cannot supply is that `new` succeeds (`Vec::from` is an axiom of `FunsExternal`). -/

abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global

theorem validTapeNo_eq_true {v : alloc.vec.Vec Std.U16} {s : MTState}
    (h : s.tape_no ∈ v.val) : validTapeNo v s = true := by
  simp only [validTapeNo, List.any_eq_true]
  exact ⟨s.tape_no, h, by simp⟩

/-- Every state of a generated path carries one of the path generator's tape numbers. -/
theorem genList_validTapeNo (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (v : alloc.vec.Vec Std.U16) {l : List MTState}
    (hl : l ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast v.val []) :
    ∀ s ∈ l, validTapeNo v s = true := by
  intro s hs
  have h := AutomataBuilder.GenListPaths.genList_tape_no_eq mtsm overlaps ast v.val [] hl
  simp only [List.map_nil, List.nil_append] at h
  exact validTapeNo_eq_true (h ▸ List.mem_map_of_mem (f := fun s : MTState => s.tape_no) hs)

abbrev MPaths := alloc.vec.Vec MPV

theorem intoIter_spec (v : MPaths) :
    Std.WP.dspec (alloc.vec.IntoIteratorVec.into_iter v)
      (fun ii : alloc.vec.into_iter.IntoIter MPV => ii.val = v.val) := by
  rw [show alloc.vec.IntoIteratorVec.into_iter v =
    Result.ok (⟨v.slice⟩ : alloc.vec.into_iter.IntoIter MPV) from rfl]
  exact Iff.mpr (Std.WP.dspec_ok (⟨v.slice⟩ : alloc.vec.into_iter.IntoIter MPV)) rfl

theorem wf_build_remap_states_loop (iter : alloc.vec.into_iter.IntoIter MPV) (remap : MP)
    (hwf : WF remap)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hne : ∀ p ∈ iter.val, p.val ≠ [])
    (htape : ∀ p ∈ iter.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val)
    (hbound : remap.tape_state_path_remap.entries.length + iter.val.length + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m') :=
  Std.WP.dspec_mono
    (AutomataBuilder.InsertOverlapPathSpecs.build_remap_states_loop_spec iter remap hall hcounter)
    (fun m' h => wf_remapFold remap iter.val m' h hwf (fun p hp => ⟨hne p hp, htape p hp⟩) hbound)

theorem wf_build_remap_states_from_paths (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (remap : MP) (sp : MPaths) (hwf : WF remap) (hv : remap.tape_nos.val = tape_nos.val)
    (htape_nos : tape_nos.val ≠ [])
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val [])
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hbound : remap.tape_state_path_remap.entries.length
      + (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length
      + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (do let iter ← alloc.vec.IntoIteratorVec.into_iter sp
          automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m') := by
  have hlen : sp.val.length =
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length := by
    have h2 : (sp.val.map (fun x => x.val)).length = sp.val.length := by
      rw [List.length_map]
    rw [hsp] at h2
    omega
  refine Std.WP.dspec_bind (intoIter_spec sp) ?_
  intro iter hiter
  refine Std.WP.dspec_mono
    (wf_build_remap_states_loop iter remap hwf ?_ hcounter ?_ ?_ ?_) ?_
  · intro path hpath s hs
    rw [hiter] at hpath
    have hpv : path.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]
      exact ⟨path, hpath, rfl⟩
    rw [hsp] at hpv
    have := genList_validTapeNo mtsm overlaps ast remap.tape_nos (hv ▸ hpv) s hs
    exact this
  · intro p hp
    rw [hiter] at hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]
      exact ⟨p, hp, rfl⟩
    rw [hsp] at hpv
    have hlen' := AutomataBuilder.GenListPaths.genList_length_eq mtsm overlaps ast tape_nos.val [] hpv
    simp only [List.length_nil, Nat.zero_add] at hlen'
    intro h
    exact htape_nos (List.eq_nil_of_length_eq_zero (by rw [← hlen', h]; rfl))
  · intro p hp
    rw [hiter] at hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]
      exact ⟨p, hp, rfl⟩
    rw [hsp] at hpv
    rw [AutomataBuilder.GenListPaths.genList_tape_no_eq mtsm overlaps ast tape_nos.val [] hpv]
    simp only [List.map_nil, List.nil_append, hv]
  · rw [hiter]
    omega
  · intro m' hm'
    exact hm'

/-- `build_remap_state_paths` followed by the loop: everything `build_remap_states` does after
`new`.  The caller supplies the state set the path enumeration starts from (`hast`, the empty-prefix
branch of `_build_remap_state_paths`). -/
theorem wf_build_remap_states_paths (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (remap : MP) (hwf : WF remap) (hv : remap.tape_nos.val = tape_nos.val)
    (htape_nos : tape_nos.val ≠ [])
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hast : ∀ tn : Std.U16, tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hlen : (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast
      tape_nos.val []).length ≤ Std.Usize.max)
    (hbound : remap.tape_state_path_remap.entries.length
      + (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length
      + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (do let v ← automata.multi_tape_builder.MultiTapeBuilder.build_remap_state_paths
            tape_nos mtsm overlaps
          let iter ← alloc.vec.IntoIteratorVec.into_iter v
          automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m') :=
  Std.WP.dspec_bind
    (AutomataBuilder.BuildRemapStatePathsSpecs.build_remap_state_paths_dspec tape_nos mtsm overlaps
      ast hast hlen)
    (fun sp hsp => wf_build_remap_states_from_paths tape_nos mtsm overlaps ast remap sp hwf hv
      htape_nos hsp hcounter hbound)

/-! ## §15 The remap *stores* the paths it is built from (`Covers`)

`WF` (§7/§10) says the forward container is *internally* consistent (ids in order, paths distinct,
tape order); it says nothing about *which* paths are in it.  `href` (`CompileTapesComboMatch` §4d′,
the output path's id) needs exactly that: the path `P`'s writes produce has to be *bound*, so that
`remapRes` of it is its stored id (§12) and the pair is in the entries.

That is `Covers`: every path the loop was handed ends up stored, unless it was classified as a halt
or void path (those are recorded in `halt_state_paths`/`void_state_paths`, never bound).  The proof
is the fold again (§10's shape), with one new observation: `stepRemap`'s normal branch is only taken
when the path is *absent* (`containsEq … = false`), so its insert appends
(`insertEq_snd_of_not_contains`) — the old bindings are never dropped, and the new path is in.

The last theorem is the per-combo `href` reduction: `href` ⟺ the reassigned path is one of the
paths the remap was built from.  What is left for residue 3 is therefore the *whitelist* half
(the reassigned path is a `genList` path of its binding, i.e. `allowed` accepts it), not storage.
-/

theorem haltPath_eq_HaltB (p : MPV) :
    haltPath p = AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref p) := by
  simp only [haltPath, AutomataBuilder.ComboLeafSpecs.HaltB,
    AutomataBuilder.RemapCodeGlue.deref_val]

theorem voidPath_eq_VoidB (p : MPV) :
    voidPath p = AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref p) := by
  simp only [voidPath, AutomataBuilder.ComboLeafSpecs.VoidB,
    AutomataBuilder.RemapCodeGlue.deref_val]

/-- The normal branch stores the path it allocates the counter for (the branch is only taken when
the path is not yet stored, so the insert appends). -/
theorem mem_normalRemap_entries (r : MP) (path : MPV) (c : Std.U32)
    (habs : containsEq pathEq path r.tape_state_path_remap.entries = false) :
    (path, c) ∈ (normalRemap r path c).tape_state_path_remap.entries := by
  simp only [normalRemap]
  rw [insertEq_snd_of_not_contains pathEq path c habs]
  exact List.mem_append_right _ List.mem_cons_self

/-- A `containsEq` hit has a witness binding. -/
theorem mem_of_containsEq {r : MP} {path : MPV}
    (h : containsEq pathEq path r.tape_state_path_remap.entries = true) :
    ∃ i : Std.U32, (path, i) ∈ r.tape_state_path_remap.entries := by
  have hsome : (lookupEq pathEq path r.tape_state_path_remap.entries).isSome = true := h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨kv, hkv, he, hv⟩ :=
    AutomataBuilder.RemapCodeGlue.lookupEq_some_witness _ _ hi
  have h1 : kv.1 = path := ((pathEq_iff path kv.1).mp he).symm
  exact ⟨kv.2, by rw [← h1]; exact hkv⟩

/-- One step: the path the step is given is stored afterwards, unless it is a halt/void path. -/
theorem covered_stepRemap (m : MP) (p : MPV) (c : Std.U32) :
    haltPath p = true ∨ voidPath p = true ∨
      ∃ i : Std.U32, (p, i) ∈ (stepRemap m p c).tape_state_path_remap.entries := by
  by_cases hb : containsEq pathEq p m.tape_state_path_remap.entries = true
  · obtain ⟨i, hi⟩ := mem_of_containsEq (r := m) hb
    rw [stepRemap, ite_eq_left hb]
    exact Or.inr (Or.inr ⟨i, hi⟩)
  · have habs : containsEq pathEq p m.tape_state_path_remap.entries = false := by simpa using hb
    rw [stepRemap, ite_eq_right hb]
    by_cases hH : haltPath p = true
    · exact Or.inl hH
    · have hH' : haltPath p = false := by simpa using hH
      by_cases hV : voidPath p = true
      · exact Or.inr (Or.inl hV)
      · have hV' : voidPath p = false := by simpa using hV
        rw [show applyClassify m p c = normalRemap m p c from
          congrArg Prod.snd (classify_apply_normal m p c hH' hV')]
        exact Or.inr (Or.inr ⟨c, mem_normalRemap_entries m p c habs⟩)

/-- One step keeps every *stored path* stored (its id may change). -/
theorem exists_mem_entries_stepRemap (m : MP) (p : MPV) (c : Std.U32) {path : MPV}
    (h : ∃ i : Std.U32, (path, i) ∈ m.tape_state_path_remap.entries) :
    ∃ i : Std.U32, (path, i) ∈ (stepRemap m p c).tape_state_path_remap.entries := by
  by_cases hb : containsEq pathEq p m.tape_state_path_remap.entries = true
  · rw [stepRemap, ite_eq_left hb]; exact h
  · have habs : containsEq pathEq p m.tape_state_path_remap.entries = false := by simpa using hb
    rw [stepRemap, ite_eq_right hb]
    by_cases hH : haltPath p = true
    · rw [show applyClassify m p c = haltRemap m p from
        congrArg Prod.snd (classify_apply_halt m p c hH)]
      exact h
    · have hH' : haltPath p = false := by simpa using hH
      by_cases hV : voidPath p = true
      · rw [show applyClassify m p c = voidRemap m p from
          congrArg Prod.snd (classify_apply_void m p c hH' hV)]
        exact h
      · have hV' : voidPath p = false := by simpa using hV
        rw [show applyClassify m p c = normalRemap m p c from
          congrArg Prod.snd (classify_apply_normal m p c hH' hV')]
        simp only [normalRemap]
        rw [insertEq_snd_of_not_contains pathEq p c habs]
        obtain ⟨i, hi⟩ := h
        exact ⟨i, List.mem_append_left _ hi⟩

/-- **The remap holds every path the loop stored**: the fold's output contains all of `ps`, except
for the paths it classified as halt/void paths (which it records elsewhere and never binds). -/
def Covers (r : MP) (ps : List MPV) : Prop :=
  ∀ p ∈ ps, haltPath p = true ∨ voidPath p = true ∨
    ∃ i : Std.U32, (p, i) ∈ r.tape_state_path_remap.entries

/-- The fold keeps every stored path stored. -/
theorem remapFold_entries_mono :
    ∀ (m : MP) (ps : List MPV) (m' : MP), RemapFold m ps m' →
      ∀ path : MPV, (∃ i : Std.U32, (path, i) ∈ m.tape_state_path_remap.entries) →
        ∃ i : Std.U32, (path, i) ∈ m'.tape_state_path_remap.entries := by
  intro m ps m' h
  induction h with
  | nil m => intro path hpath; exact hpath
  | cons m p ps c m' hcounter htail ih =>
    intro path hpath
    exact ih path (exists_mem_entries_stepRemap m p c hpath)

theorem covers_remapFold :
    ∀ (m : MP) (ps : List MPV) (m' : MP), RemapFold m ps m' → Covers m' ps := by
  intro m ps m' h
  induction h with
  | nil m => intro p hp; exact absurd hp (by simp)
  | cons m p ps c m' hcounter htail ih =>
    intro p' hp'
    rcases List.mem_cons.mp hp' with h0 | hp''
    · rw [h0]
      rcases covered_stepRemap m p c with hH | hV | ⟨i, hi⟩
      · exact Or.inl hH
      · exact Or.inr (Or.inl hV)
      · obtain ⟨i', hi'⟩ := remapFold_entries_mono _ ps m' htail p ⟨i, hi⟩
        exact Or.inr (Or.inr ⟨i', hi'⟩)
    · exact ih p' hp''

/-- **The output path is stored** — `href`'s storage half, from `Covers` (§12 + the enumeration:
the reassigned path must be one of the paths the remap was built from). -/
theorem href_of_covers {r : MP} (hidx : Indexed r) {ps : List MPV} (hcov : Covers r ps)
    {path : MPV} (hmem : path ∈ ps)
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref path) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref path) = false) :
    ∃ u : Std.U32, AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref path) = .Ok u ∧
      (path, u) ∈ r.tape_state_path_remap.entries := by
  rcases hcov path hmem with hH' | hV' | ⟨i, hi⟩
  · rw [haltPath_eq_HaltB] at hH'; rw [hH'] at hH; exact absurd hH (by simp)
  · rw [voidPath_eq_VoidB] at hV'; rw [hV'] at hV; exact absurd hV (by simp)
  · exact ⟨i, remapRes_of_mem hidx hi hH hV, hi⟩


/-- **The loop's output covers its input**: `dspec` form of `covers_remapFold`. -/
theorem covers_build_remap_states_loop (iter : alloc.vec.into_iter.IntoIter MPV) (remap : MP)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => Covers m' iter.val) :=
  Std.WP.dspec_mono
    (AutomataBuilder.InsertOverlapPathSpecs.build_remap_states_loop_spec iter remap hall hcounter)
    (fun m' h => covers_remapFold remap iter.val m' h)

/-- **Both invariants of the loop's output at once**: `WF` (§10/§14) and `Covers`.  A caller that
needs the output path to be stored (`href`) *and* the bundle (`hout`, §9) takes this one. -/
theorem wf_covers_build_remap_states_loop (iter : alloc.vec.into_iter.IntoIter MPV) (remap : MP)
    (hwf : WF remap)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hne : ∀ p ∈ iter.val, p.val ≠ [])
    (htape : ∀ p ∈ iter.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val)
    (hbound : remap.tape_state_path_remap.entries.length + iter.val.length + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m' ∧ Covers m' iter.val) :=
  Std.WP.dspec_and
    (wf_build_remap_states_loop iter remap hwf hall hcounter hne htape hbound)
    (covers_build_remap_states_loop iter remap hall hcounter)

/-- **The remap covers the generated paths**: the paths-level form of `Covers`, with the path
vector `sp` a parameter (so the caller can name the reassigned path's membership). -/
theorem covers_build_remap_states_from_paths (remap : MP) (sp : MPaths)
    (hall : ∀ path ∈ sp.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hvalid : ∀ p ∈ sp.val, p.val ≠ [])
    (htape : ∀ p ∈ sp.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val)
    (hbound : remap.tape_state_path_remap.entries.length + sp.val.length + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (do let iter ← alloc.vec.IntoIteratorVec.into_iter sp
          automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => Covers m' sp.val) := by
  refine Std.WP.dspec_bind (intoIter_spec sp) ?_
  intro iter hiter
  exact Std.WP.dspec_mono
    (covers_build_remap_states_loop iter remap (by rw [hiter]; exact hall) hcounter)
    (fun m' h => by rw [hiter] at h; exact h)

/-- The conjunction form of the paths-level statement: `WF` **and** `Covers`. -/
theorem wf_covers_build_remap_states_from_paths (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (remap : MP) (sp : MPaths) (hwf : WF remap) (hv : remap.tape_nos.val = tape_nos.val)
    (htape_nos : tape_nos.val ≠ [])
    (hcounter : ∀ m : MP, ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end m = Result.ok c)
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val [])
    (hbound : remap.tape_state_path_remap.entries.length
      + (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length
      + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (do let iter ← alloc.vec.IntoIteratorVec.into_iter sp
          automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m' ∧ Covers m' sp.val) := by
  refine Std.WP.dspec_and (wf_build_remap_states_from_paths tape_nos mtsm overlaps ast remap sp hwf
    hv htape_nos hsp hcounter hbound) ?_
  refine Std.WP.dspec_mono (covers_build_remap_states_from_paths remap sp ?_ hcounter ?_ ?_ ?_) ?_
  · intro path hpath s hs
    have hpv : path.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]; exact ⟨path, hpath, rfl⟩
    rw [hsp] at hpv
    exact genList_validTapeNo mtsm overlaps ast remap.tape_nos (hv ▸ hpv) s hs
  · intro p hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]; exact ⟨p, hp, rfl⟩
    rw [hsp] at hpv
    have hlen := AutomataBuilder.GenListPaths.genList_length_eq mtsm overlaps ast tape_nos.val []
      hpv
    simp only [List.length_nil, Nat.zero_add] at hlen
    intro h
    exact htape_nos (List.eq_nil_of_length_eq_zero (by rw [← hlen, h]; rfl))
  · intro p hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := by
      rw [List.mem_map]; exact ⟨p, hp, rfl⟩
    rw [hsp] at hpv
    rw [AutomataBuilder.GenListPaths.genList_tape_no_eq mtsm overlaps ast tape_nos.val [] hpv]
    simp only [List.map_nil, List.nil_append, hv]
  · have hlen : sp.val.length =
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length := by
      have h2 : (sp.val.map (fun x => x.val)).length = sp.val.length := by rw [List.length_map]
      rw [hsp] at h2
      omega
    omega
  · intro m' h; exact h

/-! ## §16 `href`: the output path is stored once the whitelist is closed under the writes

§15 reduced `href` to "the reassigned path is one of the paths the remap was built from".  This
section closes the reduction on the *enumeration* side: `OutputPathGlue` §8 proves that the
reassignment of a generated path is generated, provided the write map's states are whitelisted
(`WritesWhitelisted`) and the overlap test is closed under the reassignment (`AllowedClosed`), so
the paths the remap stores are closed under `reassign_state_path`.

The two remaining hypotheses are the code-side whitelist statements (not about the remap):

* `WritesWhitelisted` — the content half, `build_global_state_path_remap`'s `_loop0_loop0` inserts
  every product's output writes into `multi_tape_states_map`;
* `AllowedClosed` — the overlap half, `insert_direct_overlap`'s closure under the products' writes
  (this is `SingleTapeCompilationCoverage.Whitelist.closed`'s offset-`0` counterpart).
-/

/-- A content path of the enumeration's image is the content of one of its vectors. -/
theorem exists_mem_of_mem_map {sp : MPaths} {genl : List (List MTState)}
    (hsp : sp.val.map (fun x => x.val) = genl) {p : List MTState} (hp : p ∈ genl) :
    ∃ x ∈ sp.val, x.val = p := by
  have h : p ∈ sp.val.map (fun x => x.val) := by rw [hsp]; exact hp
  obtain ⟨x, hx, hxv⟩ := List.mem_map.mp h
  exact ⟨x, hx, hxv⟩

/-- The reassigned path of a stored path is one of the enumeration's paths. -/
theorem mem_reassigned_of_mem (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : List Std.U16)
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap}
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw)
    (ha : AutomataBuilder.OutputPathGlue.AllowedClosed overlaps ast pw)
    {sp : MPaths} (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [])
    {sp0 : MPV} (hsp0 : sp0 ∈ sp.val) :
    (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val ∈
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [] := by
  have hmem : sp0.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hsp0
  rw [hsp] at hmem
  have hgen :=
    AutomataBuilder.OutputPathGlue.mem_genList_map_reassignState hw ha tns hmem
  have hval : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val
      = sp0.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw) := by
    simp only [AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val,
      AutomataBuilder.RemapCodeGlue.deref_val, List.map_map, Function.comp_def]
  rw [hval]
  exact hgen

/-- **`href`, from the whitelist's closure**: the reassigned path of a *stored* path is stored, so
`remap` succeeds on it and answers its stored id (§12).  This is §4d′'s `href` (and, with §9's
`hout_of_shape`, its `hout`). -/
theorem href_of_genList {r : MP} (hidx : Indexed r) {sp : MPaths} (hcov : Covers r sp.val)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : List Std.U16)
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap}
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [])
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw)
    (ha : AutomataBuilder.OutputPathGlue.AllowedClosed overlaps ast pw)
    {sp0 : MPV} (hsp0 : sp0 ∈ sp.val)
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false) :
    ∃ u : Std.U32,
      AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
          (alloc.vec.Vec.deref sp0) pw)) = .Ok u ∧
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
        r.tape_state_path_remap.entries := by
  have hp := mem_reassigned_of_mem mtsm overlaps ast tns hw ha hsp hsp0
  obtain ⟨x, hx, hxv⟩ := exists_mem_of_mem_map hsp hp
  have hxe : x = AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw :=
    alloc.vec.Vec.ext x _ hxv
  obtain ⟨u, hu, hmem⟩ := href_of_covers hidx hcov hx (by rw [hxe]; exact hH)
    (by rw [hxe]; exact hV)
  exact ⟨u, by rw [← hxe]; exact hu, by rw [← hxe]; exact hmem⟩


/-- **`href` with the whitelist closures at the container level**: the same statement as
`href_of_genList`, but with `AllowedClosed` replaced by the two entry-level halves of `allowed`
(`OutputPathGlue` §9), which is the form the `TapeOverlaps` container's own lemmas
(`build_overlaps_fsm`, `insert_direct_overlap`) produce. -/
theorem href_of_genList_closed {r : MP} (hidx : Indexed r) {sp : MPaths}
    (hcov : Covers r sp.val) (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : List Std.U16)
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap}
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [])
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw)
    (hst : AutomataBuilder.OutputPathGlue.StatesClosed ast pw)
    (hov : AutomataBuilder.OutputPathGlue.OverlapClosed overlaps pw)
    {sp0 : MPV} (hsp0 : sp0 ∈ sp.val)
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false) :
    ∃ u : Std.U32,
      AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
          (alloc.vec.Vec.deref sp0) pw)) = .Ok u ∧
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
        r.tape_state_path_remap.entries :=
  href_of_genList hidx hcov mtsm overlaps ast tns hsp hw
    (AutomataBuilder.OutputPathGlue.allowedClosed_of_states_overlap hst hov) hsp0 hH hV

/-- **`href` with the enumeration's membership supplied for the *one* path**: the form
`href_of_genList` takes the closure statement (`AllowedClosed`, i.e. `OutputPathGlue` §9's
`StatesClosed` + `OverlapClosed`) because that is what the walk of `genList` reproduces; but a
caller that already knows the *specific* reassigned path is one of the enumeration's paths has no
use for the universal statement.  The closure hypotheses (`hw`, `ha`) and their suppliers are then
replaced by the single membership `hp` — the residue that `RemapInvariants.mem_reassigned_of_mem`
turns into, and the honest code-level fact: the analysis hands the product's writes back as a path
it enumerated (`insert_direct_overlap` at the product's own offsets). -/
theorem href_of_genList_mem {r : MP} (hidx : Indexed r) {sp : MPaths} (hcov : Covers r sp.val)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : List Std.U16)
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap}
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [])
    {sp0 : MPV} (hsp0 : sp0 ∈ sp.val)
    (hp : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val
      ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [])
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp0) pw)) = false) :
    ∃ u : Std.U32,
      AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
          (alloc.vec.Vec.deref sp0) pw)) = .Ok u ∧
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
        r.tape_state_path_remap.entries := by
  obtain ⟨x, hx, hxv⟩ := exists_mem_of_mem_map hsp hp
  have hxe : x = AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw :=
    alloc.vec.Vec.ext x _ hxv
  obtain ⟨u, hu, hmem⟩ := href_of_covers hidx hcov hx (by rw [hxe]; exact hH)
    (by rw [hxe]; exact hV)
  exact ⟨u, by rw [← hxe]; exact hu, by rw [← hxe]; exact hmem⟩


/-! ## §17 The loop's counter from `WF` and one size bound, not from a container axiom

§14–§15's assembled statements take

    (hcounter : ∀ m : MP, ∃ c : Std.U32, remap_counter_end m = Result.ok c),

a *global* statement about the container (`MultiTapeStatePathRemap`): every remap, however many
entries it happens to hold, can allocate its next id.  Nothing in the code establishes that — a
remap with `2 ^ 32` stored paths would overflow — and a caller holding only a *call equation*
(`build_remap_states … = ok rr`) cannot supply it either, since an equation about one run says
nothing about the other `m` the hypothesis quantifies over.

What the code's own run supplies is the size bound: the paths handed to the loop are `genList`'s,
so the entries never exceed their number, and §10 threads exactly `entries.length + |ps| + 2 ≤
u32::MAX`.  §8's `remap_counter_end_eq` turns `Indexed` + that bound into the counter at each remap
the loop actually builds, so the loop spec can be restated with the *bound* in place of
`hcounter`.  That is the form the pinning of `rr` as `build_remap_states` needs: from `WF` of the
remap `new` returned and `entries.length + #paths + 2 ≤ u32::MAX`, the loop's output is `WF` and
`Covers` — no container-level counter hypothesis anywhere. -/

/-- The counter exists, from `Indexed`'s consecutive ids (§8), as soon as the entries fit. -/
theorem counter_exists_of_wf {r : MP} (hwf : WF r)
    (hbound : r.tape_state_path_remap.entries.length + 2 ≤ Std.U32.max) :
    ∃ c : Std.U32,
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap_counter_end r = Result.ok c := by
  obtain ⟨c, hc, -⟩ := remap_counter_end_eq hwf.toRemapLinked.toIndexed hbound
  exact ⟨c, hc⟩

/-- The fold spec with the counter derived from the bundle and the size bound. -/
theorem build_remap_states_loop_spec_bounded_aux (l : List MPV) :
    ∀ (iter : alloc.vec.into_iter.IntoIter MPV), iter.val = l →
    ∀ (remap : MP), WF remap →
      (∀ path ∈ l, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true) →
      (∀ p ∈ l, p.val ≠ []) →
      (∀ p ∈ l, p.val.map (fun s => s.tape_no) = remap.tape_nos.val) →
      remap.tape_state_path_remap.entries.length + l.length + 2 ≤ Std.U32.max →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
        (fun m' => RemapFold remap l m') := by
  induction l with
  | nil =>
    intro iter hiter remap hwf hall hne htape hbound
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop.eq_1,
      next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok]
    change Std.WP.dspec (Result.ok remap) _
    simp only [Std.WP.dspec_ok]
    exact RemapFold.nil remap
  | cons p ps ih =>
    intro iter hiter remap hwf hall hne htape hbound
    obtain ⟨iter1, hval, hnext⟩ := next_cons iter p ps hiter
    have hb : remap.tape_state_path_remap.entries.length + 2 ≤ Std.U32.max := by
      simp only [List.length_cons] at hbound
      omega
    obtain ⟨c, hc, hcv⟩ := remap_counter_end_eq hwf.toRemapLinked.toIndexed hb
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop.eq_1, hnext]
    simp only [Aeneas.Std.bind_ok]
    refine Std.WP.dspec_bind
      (insert_overlap_path_step remap p ?_ ⟨c, hc⟩) ?_
    · intro s hs
      exact hall p (by simp) s hs
    · intro x hx
      change Std.WP.dspec (do let _ ← core.result.Result.unwrap alloc.string.String.Insts.CoreFmtDebug x.1; automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter1 x.2) _
      obtain ⟨c', hc', v, hv, hremap⟩ := hx
      have hc'c : c' = c := Result.ok_injective (hc'.symm.trans hc)
      have hremap' : x.2 = stepRemap remap p c := by rw [hremap, hc'c]
      have hcv' : c.val = remap.tape_state_path_remap.entries.length + 2 := hc'c ▸ hcv
      refine Std.WP.dspec_bind
        (unwrap_dspec alloc.string.String.Insts.CoreFmtDebug x.1 ⟨v, hv⟩) ?_
      intro u hu
      have hrec := ih iter1 hval x.2
        (by
          rw [hremap']
          exact wf_stepRemap hwf (hne p (by simp)) (htape p (by simp)) hcv')
        (by
          intro path hpath s hs
          rw [hremap', stepRemap_tape_nos]
          exact hall path (by simp [hpath]) s hs)
        (by
          intro p' hp'
          exact hne p' (by simp [hp']))
        (by
          intro p' hp'
          rw [hremap', stepRemap_tape_nos]
          exact htape p' (by simp [hp']))
        (by
          rw [hremap']
          have hle := stepRemap_entries_length_le remap p c
          simp only [List.length_cons] at hbound
          omega)
      exact Std.WP.dspec_mono hrec
        (fun m' hm' => RemapFold.cons remap p ps c m' hc (hremap' ▸ hm'))

/-- The loop spec: `RemapFold` from `WF` and the size bound. -/
theorem build_remap_states_loop_spec_bounded (iter : alloc.vec.into_iter.IntoIter MPV)
    (remap : MP)
    (hwf : WF remap)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hne : ∀ p ∈ iter.val, p.val ≠ [])
    (htape : ∀ p ∈ iter.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val)
    (hbound : remap.tape_state_path_remap.entries.length + iter.val.length + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => RemapFold remap iter.val m') :=
  build_remap_states_loop_spec_bounded_aux iter.val iter rfl remap hwf hall hne htape hbound

/-- **The loop's output is `WF` and `Covers`** at the size bound — §14's and §15's assembled
statements in one, with the container-level counter hypothesis replaced by the numeric bound. -/
theorem wf_covers_build_remap_states_loop_bounded (iter : alloc.vec.into_iter.IntoIter MPV)
    (remap : MP)
    (hwf : WF remap)
    (hall : ∀ path ∈ iter.val, ∀ s ∈ path.val, validTapeNo remap.tape_nos s = true)
    (hne : ∀ p ∈ iter.val, p.val ≠ [])
    (htape : ∀ p ∈ iter.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val)
    (hbound : remap.tape_state_path_remap.entries.length + iter.val.length + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m' ∧ Covers m' iter.val) :=
  Std.WP.dspec_and
    (Std.WP.dspec_mono
      (build_remap_states_loop_spec_bounded iter remap hwf hall hne htape hbound)
      (fun m' h => wf_remapFold remap iter.val m' h hwf
        (fun p hp => ⟨hne p hp, htape p hp⟩) hbound))
    (Std.WP.dspec_mono
      (build_remap_states_loop_spec_bounded iter remap hwf hall hne htape hbound)
      (fun m' h => covers_remapFold remap iter.val m' h))

/-- The paths-level form of `wf_covers_build_remap_states_loop_bounded`: the loop over the
enumeration's own path vector `sp`. -/
theorem wf_covers_build_remap_states_from_paths_bounded (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (remap : MP) (sp : MPaths) (hwf : WF remap) (hv : remap.tape_nos.val = tape_nos.val)
    (htape_nos : tape_nos.val ≠ [])
    (hsp : sp.val.map (fun x => x.val) =
      AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val [])
    (hbound : remap.tape_state_path_remap.entries.length
      + (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length
      + 2 ≤ Std.U32.max) :
    Std.WP.dspec
      (do let iter ← alloc.vec.IntoIteratorVec.into_iter sp
          automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop iter remap)
      (fun m' => WF m' ∧ Covers m' sp.val) := by
  refine Std.WP.dspec_bind (intoIter_spec sp) ?_
  intro iter hiter
  refine Std.WP.dspec_mono
    (wf_covers_build_remap_states_loop_bounded iter remap hwf ?_ ?_ ?_ ?_)
    (fun m' h => by rw [← hiter]; exact h)
  · rw [hiter]
    intro path hpath s hs
    have hpv : path.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hpath
    rw [hsp] at hpv
    exact genList_validTapeNo mtsm overlaps ast remap.tape_nos (hv ▸ hpv) s hs
  · rw [hiter]
    intro p hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hp
    rw [hsp] at hpv
    have hlen := AutomataBuilder.GenListPaths.genList_length_eq mtsm overlaps ast tape_nos.val []
      hpv
    simp only [List.length_nil, Nat.zero_add] at hlen
    intro h
    exact htape_nos (List.eq_nil_of_length_eq_zero (by rw [← hlen, h]; rfl))
  · rw [hiter]
    intro p hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hp
    rw [hsp] at hpv
    rw [AutomataBuilder.GenListPaths.genList_tape_no_eq mtsm overlaps ast tape_nos.val [] hpv]
    simp only [List.map_nil, List.nil_append, hv]
  · rw [hiter]
    have hlen : sp.val.length =
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tape_nos.val []).length := by
      have h2 : (sp.val.map (fun x => x.val)).length = sp.val.length := by rw [List.length_map]
      rw [hsp] at h2
      omega
    omega

/-- **`Vec::from` copies the slice**: `FunsExternal`'s model of `From<&[T]> for Vec<T>` is the
slice itself (`Vec` is a `Slice` wrapper, so there is no separate allocation to fill). -/
theorem vec_from_val {T : Type _} (c : core.clone.Clone T) (s : Slice T)
    {v : alloc.vec.Vec T}
    (h : alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from c s = Result.ok v) :
    v.val = s.val := by
  obtain ⟨sl⟩ := v
  simp only [alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from, Result.ok.injEq] at h
  cases h
  rfl

/-- **`new` keeps the tape numbers.**  `MultiTapeStatePathRemap::new` fills `tape_nos` from
`Vec::from`, so a successful call returns a remap whose tape order *is* the input slice's (the
remaining fields are irrelevant here).  This used to be the hypothesis `hinit` of the assembly: it
became a theorem when `Vec::from` was modelled (session 97). -/
theorem new_tape_nos (tape_nos : Slice Std.U16) (start : Std.U32)
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    (h : automata.multi_tape_builder.MultiTapeStatePathRemap.new tape_nos start = Result.ok r) :
    r.tape_nos.val = tape_nos.val := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.new] at h
  by_cases hge : start ≥ automata.multi_tape_builder.REMAP_COUNTER_START
  · rw [show massert (start ≥ automata.multi_tape_builder.REMAP_COUNTER_START) = Result.ok ()
      from by simp only [massert, hge, ite_true], Aeneas.Std.bind_ok] at h
    simp only [indexmap.map.IndexMapKVRandomState.new,
      std.collections.hash.map.HashMapKVRandomStateGlobal.new,
      alloc.collections.btree.set.BTreeSetTGlobal.new, Aeneas.Std.bind_ok] at h
    obtain ⟨v, hv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rw [Result.ok.injEq] at h
    subst h
    exact vec_from_val _ _ hv
  · simp only [massert, hge, ite_false] at h
    exact absurd h (by simp)

/-- **`MultiTapeStatePathRemap::new`'s output is `WF` and empty**, read off its own call equation.
The `tape_nos` field's value is `new_tape_nos` above. -/
theorem wf_new (tape_nos : Slice Std.U16) (start : Std.U32) {r : MP}
    (hstart : start.val = 2)
    (h : automata.multi_tape_builder.MultiTapeStatePathRemap.new tape_nos start = Result.ok r) :
    WF r ∧ r.tape_state_path_remap.entries = [] := by
  simp only [automata.multi_tape_builder.MultiTapeStatePathRemap.new] at h
  have hge : start ≥ automata.multi_tape_builder.REMAP_COUNTER_START := by
    show (automata.multi_tape_builder.REMAP_COUNTER_START : Std.U32) ≤ start
    simp [hstart, automata.multi_tape_builder.REMAP_COUNTER_START]
  rw [show massert (start ≥ automata.multi_tape_builder.REMAP_COUNTER_START) = Result.ok ()
    from by simp only [massert, hge, ite_true], Aeneas.Std.bind_ok] at h
  simp only [indexmap.map.IndexMapKVRandomState.new,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new,
    alloc.collections.btree.set.BTreeSetTGlobal.new, Aeneas.Std.bind_ok] at h
  obtain ⟨v, hv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  rw [Result.ok.injEq] at h
  subst h
  exact ⟨wf_remapOf v start hstart _ _ _ rfl rfl, rfl⟩

/-- **The pieces of a successful `build_remap_states` call**: the remap `new` built, the paths the
enumeration produced, the iterator over them, and the loop's run.  (`build_remap_states` is `new`
followed by the enumeration and the loop, so this is `ResultLaws.bind_eq_ok` three times, plus
`into_iter`'s definitional equation `iter.val = sp.val`.) -/
theorem build_remap_states_eq_parts (tape_nos : Slice Std.U16)
    (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (start : Std.U32) {r : MP}
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_remap_states
      tape_nos mtsm overlaps start = Result.ok r) :
    ∃ (remap : MP) (sp : MPaths) (iter : alloc.vec.into_iter.IntoIter MPV),
      automata.multi_tape_builder.MultiTapeStatePathRemap.new tape_nos start = Result.ok remap ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_remap_state_paths
        tape_nos mtsm overlaps = Result.ok sp ∧
      iter.val = sp.val ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_remap_states_loop
        iter remap = Result.ok r := by
  simp only [automata.multi_tape_builder.MultiTapeBuilder.build_remap_states] at h
  obtain ⟨remap, hremap, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨sp, hsp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, hiter, hloop⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hii : alloc.vec.IntoIteratorVec.into_iter sp
      = Result.ok (⟨sp.slice⟩ : alloc.vec.into_iter.IntoIter MPV) := rfl
  have heq : iter = (⟨sp.slice⟩ : alloc.vec.into_iter.IntoIter MPV) :=
    Result.ok_injective (hiter.symm.trans hii)
  exact ⟨remap, sp, iter, hremap, hsp, by rw [heq], hloop⟩
end AutomataBuilder.RemapInvariants
