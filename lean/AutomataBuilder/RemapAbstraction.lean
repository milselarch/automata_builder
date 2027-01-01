/-
The missing abstraction from the code's state-path remap to the model `Remap`.

`MultiTapeStatePathRemap` stores the state paths it has seen in two containers:

* `tape_state_path_remap : IndexMap (Vec MultiTapeState) U32` (path → id), and
* `rev_state_path_remap : HashMap U32 (Vec MultiTapeState)` (id → path).

The model of `SingleTapeCompilationRemap` works with a plain `List StatePath`
(`Remap`), indexed by `id - 1`.  The compiler starts allocating normal ids at
`REMAP_COUNTER_START = 2` (`0` is `VOID_STATE`, `1` is `HALT_STATE`), and inserts
the normal paths in increasing id order.  Consequently the faithful model list is

`absRemap r = [] :: r.tape_state_path_remap.entries.map (pathOfVec ·.1)`

i.e. *one* leading sentinel (standing for the reserved `HALT` id `1`) followed by
the stored paths in insertion/id order.  With this definition the model's
`revLookup` and `remap` agree with the code's ids:

* `revLookup (absRemap r) c = (absRemap r)[c-1]?` (by definition of the model), and
* if the entries carry the ids `2, 3, …` in order, then
  `remap (absRemap r) (pathOfVec p) = some c` iff the entry `(p, c)` is stored.

The second bullet is `remap_absRemap_of_entries` below.  The statements here are
about the *model* side; they are the interface `CompileTapesRefinement.loop3_rules_spec`
needs once the remaining code-level facts (`remap`/`rev_lookup`) are connected to
`absRemap` inside a `ComboStep` proof.
-/
import AutomataBuilder.CompileTapesBridge

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.RemapAbstraction

abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPV := alloc.vec.Vec automata.terms_multitape.MultiTapeState

/-! ## §1 The abstraction -/

/-- A code state path (`Vec MultiTapeState`, in tape order) as the model's
`StatePath` (`List CellState`, in the same order). -/
def pathOfVec (v : MPV) : StatePath :=
  v.val.map (fun s => s.tape_cell_state.val)

/-- The stored normal paths, in insertion order. -/
def storedPaths (r : MP) : List StatePath :=
  r.tape_state_path_remap.entries.map (fun kv => pathOfVec kv.1)

/-- The model `Remap` of a code remap: one leading sentinel for the reserved
`HALT` id `1`, then the stored normal paths in id order. -/
def absRemap (r : MP) : Remap :=
  [] :: storedPaths r

/-! ## §2 List-index forms of the model operations -/

/-- `getAt` is `List.get?`. -/
theorem getAt_eq_get? {α : Type _} (l : List α) (i : Nat) : getAt l i = l[i]? := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih => cases i <;> simp [getAt, ih]

/-- **`revLookup` is list indexing** (the summary's `revLookup ρ c = ρ[c-1]?`). -/
theorem revLookup_eq_get? (r : Remap) (c : CellState) : revLookup r c = r[c - 1]? := by
  simp only [revLookup, getAt_eq_get?]

/-- The scan finds the path it scans for. -/
theorem findIdx_get? {p : StatePath} :
    ∀ {ps : List StatePath} {i : Nat}, findIdx p ps = some i → ps[i]? = some p := by
  intro ps
  induction ps with
  | nil => intro i h; simp [findIdx] at h
  | cons q qs ih =>
    intro i h
    simp only [findIdx] at h
    by_cases hq : q = p
    · simp only [ite_eq_left hq] at h
      obtain rfl := Option.some.inj h
      subst hq
      rfl
    · simp only [ite_eq_right hq] at h
      cases hf : findIdx p qs with
      | none => rw [hf] at h; simp at h
      | some j =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simpa using ih hf

/-- For a duplicate-free list, finding the index of a stored path returns that
exact index. -/
theorem findIdx_eq_of_get? {p : StatePath} {ps : List StatePath} (hnd : ps.Nodup) :
    ∀ {i : Nat}, ps[i]? = some p → findIdx p ps = some i := by
  induction ps with
  | nil => intro i h; simp at h
  | cons q qs ih =>
    intro i h
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      have hqp : q = p := by simpa using h
      subst hqp
      simp [findIdx]
    | succ j =>
      have hrest : qs[j]? = some p := by simpa using h
      have hq : q ≠ p := by
        intro heq
        have hqmem : q ∈ qs := by
          have : qs[j]? = some q := by simpa [← heq] using hrest
          obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.mp this
          exact hje ▸ List.getElem_mem hj
        exact (List.nodup_cons.mp hnd).1 hqmem
      rw [findIdx, ite_eq_right hq, ih hnd' hrest]
      rfl

/-- **`remap` is the inverse of indexing** on a duplicate-free list, with the
model's id convention `id = index + 1`. -/
theorem remap_eq_get?_iff {r : Remap} (hnd : r.Nodup) {p : StatePath} {i : CellState} :
    remap r p = some i ↔ i ≠ 0 ∧ r[i - 1]? = some p := by
  constructor
  · intro h
    simp only [remap] at h
    cases hf : findIdx p r with
    | none => rw [hf] at h; simp at h
    | some j =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      constructor
      · simp
      · simpa using findIdx_get? hf
  · rintro ⟨hi, hget⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hfind : findIdx p r = some j := findIdx_eq_of_get? hnd (by simpa using hget)
    simp only [remap, hfind, Option.map_some]

/-! ## §3 The entries carry consecutive ids -/

/-- The remap's stored entries, seen as `(path, id)` pairs with natural ids. -/
def entryIds (r : MP) : List Nat :=
  r.tape_state_path_remap.entries.map (fun kv => kv.2.val)

/-- The stored paths are exactly the id-ordered normal paths.  `start` is the
code's first normal id (`REMAP_COUNTER_START`, i.e. `2`). -/
structure Indexed (r : MP) : Prop where
  start_eq : r.remap_counter_start.val = 2
  ids_eq : entryIds r = (List.range r.tape_state_path_remap.entries.length).map (· + 2)
  paths_nodup : (storedPaths r).Nodup
  sentinel_not_mem : ([] : StatePath) ∉ storedPaths r

/-- Under `Indexed`, the `i`-th stored path has model id `i + 2`. -/
theorem remap_absRemap_of_entries {r : MP} (h : Indexed r) {i : Nat} {kv : MPV × Std.U32}
    (hkv : r.tape_state_path_remap.entries[i]? = some kv) :
    remap (absRemap r) (pathOfVec kv.1) = some kv.2.val := by
  obtain ⟨hlen, -⟩ := List.getElem?_eq_some_iff.mp hkv
  have hstore : (storedPaths r)[i]? = some (pathOfVec kv.1) := by
    simp only [storedPaths, List.getElem?_map, hkv, Option.map_some]
  have hmem : pathOfVec kv.1 ∈ storedPaths r := by
    obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.mp hstore
    exact hje ▸ List.getElem_mem hj
  have hne : ([] : StatePath) ≠ pathOfVec kv.1 := by
    intro he
    exact h.sentinel_not_mem (he ▸ hmem)
  have hfind : findIdx (pathOfVec kv.1) (storedPaths r) = some i :=
    findIdx_eq_of_get? h.paths_nodup hstore
  have hfindAbs : findIdx (pathOfVec kv.1) (absRemap r) = some (i + 1) := by
    simp only [absRemap, findIdx, ite_eq_right hne, hfind, Option.map_some]
  have hid : kv.2.val = i + 2 := by
    have h1 : (entryIds r)[i]? = some kv.2.val := by
      simp only [entryIds, List.getElem?_map, hkv, Option.map_some]
    have h2 : (entryIds r)[i]? = some (i + 2) := by
      rw [h.ids_eq, List.getElem?_map, List.getElem?_range hlen, Option.map_some]
    rw [h1] at h2
    exact Option.some.inj h2
  simp only [remap, hfindAbs, Option.map_some, hid]

/-- Under `Indexed`, the stored path resolves back from its id (the model form of
`rev_lookup (remap path) = path`). -/
theorem revLookup_absRemap_of_entries {r : MP} (h : Indexed r) {i : Nat} {kv : MPV × Std.U32}
    (hkv : r.tape_state_path_remap.entries[i]? = some kv) :
    revLookup (absRemap r) kv.2.val = some (pathOfVec kv.1) := by
  obtain ⟨hlen, -⟩ := List.getElem?_eq_some_iff.mp hkv
  have hstore : (storedPaths r)[i]? = some (pathOfVec kv.1) := by
    simp only [storedPaths, List.getElem?_map, hkv, Option.map_some]
  have hid : kv.2.val = i + 2 := by
    have h1 : (entryIds r)[i]? = some kv.2.val := by
      simp only [entryIds, List.getElem?_map, hkv, Option.map_some]
    have h2 : (entryIds r)[i]? = some (i + 2) := by
      rw [h.ids_eq, List.getElem?_map, List.getElem?_range hlen, Option.map_some]
    rw [h1] at h2
    exact Option.some.inj h2
  rw [revLookup_eq_get?, hid]
  have hsub : i + 2 - 1 = i + 1 := by omega
  rw [hsub]
  simp only [absRemap, List.getElem?_cons_succ, hstore]

end AutomataBuilder.RemapAbstraction
