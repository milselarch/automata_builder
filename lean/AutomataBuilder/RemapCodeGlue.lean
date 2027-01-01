/-
Residue 2, the value-level half: the code's state-path remap (`MultiTapeStatePathRemap`)
against the model's `Remap` (`RemapAbstraction.absRemap`).

`ComboEnumeration`'s per-combo instance (`CompileTapesComboMatch.emitsRuleOf_of_shape`) needs three
remap-side facts about the combo's per-offset ids, which `loop2` computes as
`remap r (Vec.deref sp)` for the whitelisted state paths `sp` of each offset binding:

* `hps`'s id side — the code's id of a path **is** the model's `idOf ρ` of that path;
* `hqwf`/`hsp` — the code's `rev_lookup` succeeds on any id `remap` produced;
* `hres` — the model's `revLookup ρ` resolves that id back to the path:

      idOf_absRemap_of_remapRes :      remapRes r (deref sp) = .Ok i
        → idOf (absRemap r) (pathOfVec sp) = i.val
      revLookup_absRemap_of_remapRes : … → revLookup (absRemap r) i.val = some (pathOfVec sp)
      revLookupRes_exists :            … → ∃ sp', revLookupRes r i = .Ok (some sp')

all under `Indexed r` (`RemapAbstraction` §3: the forward map's entries carry the ids `2, 3, …` in
order) and, for the `rev_lookup` one, `RemapLinked` — the **two-map invariant** that the reverse
container holds exactly the forward container's entries with the pair swapped.  The last of these
is the new residue-2 obligation: `RemapLinked` is what the insertion path of
`MultiTapeStatePathRemap` must maintain, and nothing in `RemapSpecs`/`RemapContainerSpecs` states it
yet.

`remapRes`'s value also special-cases the halt and void paths (`remapRes` returns `HALT_STATE`/
`VOID_STATE` *before* looking anything up), so both lemmas take `HaltB`/`VoidB = false` for the
path, which is the same hypothesis as "this path is a genuine state path of the product" — not a
consequence of `Indexed`.

Finally §5: `pathOfVec` (§1 of `RemapAbstraction`) forgets `tape_no`, so the id map's injectivity
(the `hinj` of `EntryTermsValueSpecs.entryTerms_eq`) is *not* free — `remapRes_inj_of_pathOfVec`
takes `pathOfVec`'s injectivity on the paths at hand, which the enumeration supplies because its
paths all sit in one tape order.
-/
import AutomataBuilder.ComboLeafSpecs
import AutomataBuilder.RemapAbstraction

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.IndexMapSpecs
open AutomataBuilder.RemapAbstraction
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.RemapCodeGlue

abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPV := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MTState := automata.terms_multitape.MultiTapeState


/-! ## §1 The two scans of the remap's containers

`remapRes` looks a path up in the forward container with `IndexMapSpecs.lookupEq` (a `Slice` query
against `Vec` keys); `revLookupRes` looks an id up in the reverse one with
`MapSpecs.lookupBy`.  These are the scan facts both need: what a `none` result means, what a `some`
result witnesses, and (for `lookupBy` over the swapped entry list) that a present key makes the
scan succeed at *some* value — note: *some*, not the entry you had in mind; that is §3's job. -/

theorem eqU32_true_iff (a b : Std.U32) : AutomataBuilder.MapSpecs.eqU32 a b = true ↔ a = b := by
  by_cases h : a.val = b.val
  · have hab : a = b := Aeneas.Std.UScalar.val_eq_imp a b h
    simp [AutomataBuilder.MapSpecs.eqU32, h, hab]
  · have hne : a ≠ b := fun hab => h (by rw [hab])
    simp [AutomataBuilder.MapSpecs.eqU32, h, hne]

theorem lookupEq_none_iff {Q K V : Type _} (eq : Q → K → Bool) (q : Q) :
    ∀ es : List (K × V), lookupEq eq q es = none ↔ ∀ kv ∈ es, eq q kv.1 = false := by
  intro es
  induction es with
  | nil => simp [lookupEq]
  | cons kv rest ih =>
    simp only [lookupEq]
    by_cases hc : eq q kv.1 = true
    · simp [hc]
    · have hcf : eq q kv.1 = false := by
        cases h : eq q kv.1 with
        | false => rfl
        | true => exact absurd h hc
      simp [hc, hcf, ih]

theorem lookupEq_some_witness {Q K V : Type _} (eq : Q → K → Bool) (q : Q) :
    ∀ {es : List (K × V)} {v : V}, lookupEq eq q es = some v →
      ∃ kv ∈ es, eq q kv.1 = true ∧ kv.2 = v := by
  intro es
  induction es with
  | nil => intro v h; simp [lookupEq] at h
  | cons kv rest ih =>
    intro v h
    simp only [lookupEq] at h
    by_cases hc : eq q kv.1 = true
    · rw [if_pos hc] at h
      exact ⟨kv, List.mem_cons_self, hc, Option.some.inj h⟩
    · rw [if_neg hc] at h
      obtain ⟨kv', hkv', he, hv⟩ := ih h
      exact ⟨kv', List.mem_cons_of_mem kv hkv', he, hv⟩

theorem lookupBy_none_iff {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ es : List (K × V), lookupBy eq k es = none ↔ ∀ kv ∈ es, eq kv.1 k = false := by
  intro es
  induction es with
  | nil => simp [lookupBy]
  | cons kv rest ih =>
    simp only [lookupBy]
    by_cases hc : eq kv.1 k = true
    · simp [hc]
    · have hcf : eq kv.1 k = false := by
        cases h : eq kv.1 k with
        | false => rfl
        | true => exact absurd h hc
      simp [hc, hcf, ih]

theorem lookupBy_some_of_mem {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) :
    ∀ {es : List (K × V)} {k : K} {v : V}, (k, v) ∈ es → ∃ w, lookupBy eq k es = some w := by
  intro es
  induction es with
  | nil => intro k v h; exact absurd h (by simp)
  | cons kv rest ih =>
    intro k v h
    rcases List.mem_cons.mp h with hhead | htail
    · obtain rfl := hhead
      exact ⟨v, by simp only [lookupBy]; rw [if_pos (heq k k |>.mpr rfl)]⟩
    · simp only [lookupBy]
      by_cases hc : eq kv.1 k = true
      · exact ⟨kv.2, by rw [if_pos hc]⟩
      · obtain ⟨w, hw⟩ := ih htail
        exact ⟨w, by rw [if_neg hc]; exact hw⟩

/-! ## §2 The invariant: one reverse entry per indexed entry -/

/-- The two containers of `MultiTapeStatePathRemap` agree: the reverse map holds exactly the
forward map's entries with the pair swapped (one reverse entry per id). -/
structure RemapLinked (r : MP) : Prop extends Indexed r where
  rev_entries : r.rev_state_path_remap.entries =
    r.tape_state_path_remap.entries.map (fun kv => (kv.2, kv.1))

theorem deref_val (v : MPV) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.from_val]

theorem pathOfVec_val (v : MPV) :
    pathOfVec v = v.val.map (fun s => s.tape_cell_state.val) := rfl

/-- The entries version of `remap_absRemap_of_entries` (§3 of `RemapAbstraction`): a stored
entry's path has the entry's id. -/
theorem remap_absRemap_of_mem {r : MP} (h : Indexed r) {kv : MPV × Std.U32}
    (hkv : kv ∈ r.tape_state_path_remap.entries) :
    remap (absRemap r) (pathOfVec kv.1) = some kv.2.val := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hkv
  exact remap_absRemap_of_entries h hn

/-- Under `Indexed`, a stored id is at least `2` (`0`/`1` are `VOID`/`HALT`). -/
theorem exists_id_of_mem {r : MP} (h : Indexed r) {kv : MPV × Std.U32}
    (hkv : kv ∈ r.tape_state_path_remap.entries) : ∃ j : Nat, kv.2.val = j + 2 := by
  have hmem : kv.2.val ∈ entryIds r := List.mem_map.mpr ⟨kv, hkv, rfl⟩
  rw [h.ids_eq] at hmem
  obtain ⟨j, -, hje⟩ := List.mem_map.mp hmem
  exact ⟨j, hje.symm⟩

theorem ne_halt_of_mem {r : MP} (h : Indexed r) {kv : MPV × Std.U32}
    (hkv : kv ∈ r.tape_state_path_remap.entries) :
    kv.2 ≠ automata.rule_generator.HALT_STATE := by
  obtain ⟨j, hj⟩ := exists_id_of_mem h hkv
  have h1 : (automata.rule_generator.HALT_STATE : Std.U32).val = 1 := by
    simp [automata.rule_generator.HALT_STATE]
  refine Aeneas.Std.UScalar.ne_of_val_ne ?_
  rw [hj, h1]
  omega

theorem ne_void_of_mem {r : MP} (h : Indexed r) {kv : MPV × Std.U32}
    (hkv : kv ∈ r.tape_state_path_remap.entries) :
    kv.2 ≠ automata.rule_generator.VOID_STATE := by
  obtain ⟨j, hj⟩ := exists_id_of_mem h hkv
  have h0 : (automata.rule_generator.VOID_STATE : Std.U32).val = 0 := by
    simp [automata.rule_generator.VOID_STATE]
  refine Aeneas.Std.UScalar.ne_of_val_ne ?_
  rw [hj, h0]
  omega

/-! ## §3 `remap` and `remap`-in-the-code agree on stored paths -/

/-- The entry the code's `remap` found, from its pure value. -/
theorem remapRes_witness {r : MP} {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    ∃ kv ∈ r.tape_state_path_remap.entries,
      sp.val = kv.1.val ∧ kv.2 = i := by
  simp only [AutomataBuilder.ComboLeafSpecs.remapRes] at hremap
  rw [if_neg (by rw [hH]; simp), if_neg (by rw [hV]; simp)] at hremap
  cases hl : lookupEq AutomataBuilder.ComboLeafSpecs.PathKeyEq (alloc.vec.Vec.deref sp)
      r.tape_state_path_remap.entries with
  | none => rw [hl] at hremap; simp at hremap
  | some j =>
    rw [hl] at hremap
    obtain ⟨kv, hkv, he, hv⟩ := lookupEq_some_witness _ _ hl
    have hji : j = i := by cases hremap; rfl
    subst hji
    have hpaths : sp.val = kv.1.val := by
      have h1 := (AutomataBuilder.KeyEqSpecs.eqList_mtState_iff).mp he
      simpa only [deref_val] using h1
    exact ⟨kv, hkv, hpaths, hv⟩

/-- **A `remapRes` value is a stored entry.**  The converse of `remapRes_witness`, and the reason
`href`'s storage half is free once the code's `remap` equation on the path is known: the entry the
scan found has the same content list, hence is the same `Vec` (`alloc.vec.Vec.ext`). -/
theorem mem_entries_of_remapRes {r : MP} {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    (sp, i) ∈ r.tape_state_path_remap.entries := by
  obtain ⟨kv, hkv, hpaths, hid⟩ := remapRes_witness hH hV hremap
  have hvec : sp = kv.1 := alloc.vec.Vec.ext sp kv.1 hpaths
  rw [hvec, ← hid]
  exact hkv

/-- **The code's id of a stored path is the model's id** (`remapRes` ↔ `remap (absRemap r)`). -/
theorem remap_absRemap_of_remapRes {r : MP} (h : Indexed r) {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    remap (absRemap r) (pathOfVec sp) = some i.val := by
  obtain ⟨kv, hkv, hpaths, hid⟩ := remapRes_witness hH hV hremap
  have hpeq : pathOfVec sp = pathOfVec kv.1 := by
    simp only [pathOfVec_val, hpaths]
  rw [hpeq, remap_absRemap_of_mem h hkv, hid]

/-- **The model's `idOf` of the path is the code's id**: the `hps` id side of
`emitsRuleOf_of_shape`. -/
theorem idOf_absRemap_of_remapRes {r : MP} (h : Indexed r) {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    idOf (absRemap r) (pathOfVec sp) = i.val := by
  simp only [idOf, remap_absRemap_of_remapRes h hH hV hremap, Option.getD_some]

/-- **The model's `revLookup` resolves the code's id back to the path** — the `hres` of
`emitsRuleOf_of_shape`, and (with `pathOfVec`'s injectivity) `g`'s injectivity. -/
theorem revLookup_absRemap_of_remapRes {r : MP} (h : Indexed r) {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    revLookup (absRemap r) i.val = some (pathOfVec sp) :=
  revLookup_remap (remap_absRemap_of_remapRes h hH hV hremap)

/-! ## §4 `rev_lookup` finds a stored id -/

/-- **The code's `rev_lookup` succeeds on any id `remap` produced.**  This is the `hqwf` (and
`hsp`) of `emitsRuleOf_of_shape`; unlike §3 it needs the two-map invariant (`RemapLinked`), and
only *some* path is claimed — which path is §3's business. -/
theorem revLookupRes_exists {r : MP} (h : RemapLinked r) {sp : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    ∃ sp' : MPV,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r i = .Ok (some sp') := by
  obtain ⟨kv, hkv, -, hid⟩ := remapRes_witness hH hV hremap
  -- the reverse map holds the entry
  have hmem : (i, kv.1) ∈ r.rev_state_path_remap.entries := by
    rw [h.rev_entries]
    refine List.mem_map.mpr ⟨kv, hkv, ?_⟩
    show (kv.2, kv.1) = (i, kv.1)
    rw [hid]
  obtain ⟨w, hw⟩ := lookupBy_some_of_mem AutomataBuilder.MapSpecs.eqU32 eqU32_true_iff hmem
  refine ⟨w, ?_⟩
  have hneH : ¬ i = automata.rule_generator.HALT_STATE := by
    rw [← hid]; exact ne_halt_of_mem h.toIndexed hkv
  have hneV : ¬ i = automata.rule_generator.VOID_STATE := by
    rw [← hid]; exact ne_void_of_mem h.toIndexed hkv
  simp only [AutomataBuilder.ComboLeafSpecs.revLookupRes, hneH, hneV, if_false, hw]


/-! ## §5 What the id map's injectivity costs

`EntryTermsValueSpecs.entryTerms_eq` (and the enumeration's soundness direction) need loop2's id
map `g sp = (remapRes r sp).val` to be injective on the entry's state paths.  §3 gives the model
statement `remap ρ (pathOfVec sp) = some (g sp).val` for each path, so two paths with the same id
have equal *model* paths; the step from there to equal *code* paths is
`pathOfVec`'s injectivity, which `RemapAbstraction.pathOfVec` does **not** provide on its own: it
maps a path to its cell states and forgets `tape_no`, while the code's remap keys on whole
`MultiTapeState`s.  Two code paths with the same cell states and different tape numbers therefore
get different ids in the code and one model path — the model cannot see the difference, so it
cannot prove it away either.  The enumeration's paths all come from one tape order, which is what
discharges `hf` below; keep it explicit. -/

theorem remapRes_inj_of_pathOfVec {r : MP} (h : Indexed r) {sp sp' : MPV} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hH' : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp') = false)
    (hV' : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp') = false)
    (h1 : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i)
    (h2 : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp') = .Ok i)
    (hf : pathOfVec sp = pathOfVec sp' → sp = sp') : sp = sp' := by
  have e1 := revLookup_absRemap_of_remapRes h hH hV h1
  have e2 := revLookup_absRemap_of_remapRes h hH' hV' h2
  rw [e2] at e1
  exact hf (Option.some.inj e1).symm

end AutomataBuilder.RemapCodeGlue
