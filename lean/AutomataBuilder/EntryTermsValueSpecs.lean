/-
`entryTerms`, in closed form: when the enumerated state paths are distinct and the remap id is
injective on them, `addTerms` does **not** deduplicate, so the entry's term list is exactly
`ComboTerms` of the per-offset `(position, id)` pairs.

`build_transitions_for_product_loop2` (`BuildTransitionsLoop2Specs`) pushes
`addTermsV p.1 g [] (insertAll eqL [] (genList …))` for each offset binding `p` of the offset →
states map.  `addTermsV` is `addTerms` on path *contents*: a `foldl` of a `pushKey`-shaped step
("append the term unless it is already there"), which is why its closed form needs two side
conditions:

* the enumerated path list is `Nodup` (`insertAll`/`setInsertBy` deduplicate — §2 proves that
  `insertAll` preserves `Nodup`, so this is inherited from `genList`'s), and
* `g` (the remap id, `RemapPositionStatePathsSpecs.addTerms`'s `f` on contents) is injective on
  those paths — which is the remap's resolvability (`revLookup (idOf sp) = some sp`, residue 2).

With both, `addTermsV pos g [] ps = ps.map (fun sp => mkTerm pos (g sp))` (§3), i.e. the dedup
branch of the loop body is never taken, and `entryTerms` is `ComboTerms` of the pairs (§4).

Everything here is a statement about the *value* of the `pushKey`-shaped fold, mirroring
`TransitionProductKeys.foldl_pushKey_acc` (`loop0`'s key list); no code is re-derived.
-/
import AutomataBuilder.BuildTransitionsLoop2Specs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.RemapPositionStatePathsSpecs
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL eqV addTermsV entryTerms MTSSet MTSM)
open AutomataBuilder.BTreeEntrySpecs (setInsertBy)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)

namespace AutomataBuilder.EntryTermsValueSpecs

/-! ## §1 `termEqB` against a `mkTerm`: the guard of the fold, decided -/

/-- Two `mkTerm`s are `termEqB`-equal iff their positions and states agree. -/
theorem termEqB_mkTerm_mkTerm_true {p p' : Std.I64} {v v' : Std.U32} :
    termEqB (mkTerm p v) (mkTerm p' v') = true ↔ (p = p' ∧ v = v') := by
  by_cases h1 : p = p' <;> by_cases h2 : v = v' <;> simp [termEqB, mkTerm, h1, h2]

/-- The negative form, which is the one the fold's guard is read with. -/
theorem termEqB_mkTerm_mkTerm_false {p p' : Std.I64} {v v' : Std.U32} :
    termEqB (mkTerm p v) (mkTerm p' v') = false ↔ ¬(p = p' ∧ v = v') := by
  by_cases h1 : p = p' <;> by_cases h2 : v = v' <;> simp [termEqB, mkTerm, h1, h2]

/-- `termEqB` against an arbitrary term, read by that term's fields. -/
theorem termEqB_mkTerm_true {p : Std.I64} {v : Std.U32} {y : Term} :
    termEqB (mkTerm p v) y = true ↔ (y.position = p ∧ y.state = v) := by
  by_cases h1 : p = y.position <;> by_cases h2 : v = y.state <;>
    simp [termEqB, mkTerm, h1, h2, ne_comm]

/-- The negative form of the previous lemma. -/
theorem termEqB_mkTerm_false {p : Std.I64} {v : Std.U32} {y : Term} :
    termEqB (mkTerm p v) y = false ↔ ¬(y.position = p ∧ y.state = v) := by
  by_cases h1 : p = y.position <;> by_cases h2 : v = y.state <;>
    simp [termEqB, mkTerm, h1, h2, ne_comm]

/-- **The fold's guard, read as a statement about `acc`'s fields**: `acc` holds no term whose
position and state are `(p, v)`. -/
theorem any_termEqB_eq_false {p : Std.I64} {v : Std.U32} (acc : List Term) :
    acc.any (fun y => termEqB (mkTerm p v) y) = false ↔
      ∀ y ∈ acc, ¬(y.position = p ∧ y.state = v) := by
  rw [List.any_eq_false]
  constructor
  · intro h y hy
    have h1 : termEqB (mkTerm p v) y = false := by
      cases hb : termEqB (mkTerm p v) y
      · rfl
      · exact absurd hb (h y hy)
    exact termEqB_mkTerm_false.mp h1
  · intro h y hy
    have h1 : termEqB (mkTerm p v) y = false := termEqB_mkTerm_false.mpr (h y hy)
    rw [h1]
    simp

/-! ## §2 `setInsertBy`/`insertAll` preserve `Nodup`

`setInsertBy` appends the element iff it is absent, so it keeps the list's `Nodup`.  This is what
makes `insertAll eqL [] (genList …)` (the *contents* of the per-entry `BTreeSet`) a `Nodup` list
as soon as `genList`'s own enumeration is. -/

/-- `setInsertBy` is "append iff absent", in the `eq`-membership form. -/
theorem setInsertBy_append_eq {T : Type _} (eq : T → T → Bool) (t : T) :
    ∀ l : List T,
      (setInsertBy eq t l).2 = if l.any (fun y => eq t y) then l else l ++ [t] := by
  intro l
  induction l with
  | nil => simp [setInsertBy]
  | cons t' rest ih =>
    by_cases hc : eq t t' = true
    · simp [setInsertBy, hc]
    · have hcf : eq t t' = false := by
        cases h : eq t t' with
        | false => rfl
        | true => exact absurd h hc
      simp only [setInsertBy, hcf, Bool.false_eq_true, if_false, List.any_cons, Bool.false_or]
      rw [ih]
      by_cases hr : rest.any (fun y => eq t y) = true
      · simp [hr]
      · have hrf : rest.any (fun y => eq t y) = false := by
          cases h : rest.any (fun y => eq t y) with
          | false => rfl
          | true => exact absurd h hr
        simp [hrf]

/-- If no element of `l` is `eq`-equal to `t`, then none is *equal* to it. -/
theorem ne_of_any_eq_false {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) (t : T) :
    ∀ l : List T, l.any (fun y => eq t y) = false → ∀ a ∈ l, a ≠ t := by
  intro l h a ha
  have h1 : eq t a = false := by
    cases h' : eq t a
    · rfl
    · exact absurd h' ((List.any_eq_false.mp h) a ha)
  intro hat
  have h2 : eq t a = true := heq t a |>.mpr hat.symm
  rw [h2] at h1
  exact absurd h1 (by simp)

/-- `setInsertBy`'s result contains exactly the old elements and the new one. -/
theorem setInsertBy_mem_iff {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) (t : T) :
    ∀ (l : List T) (y : T), y ∈ (setInsertBy eq t l).2 ↔ y = t ∨ y ∈ l := by
  intro l
  induction l with
  | nil => intro y; simp [setInsertBy]
  | cons t' rest ih =>
    intro y
    by_cases hc : eq t t' = true
    · have htt : t = t' := heq t t' |>.mp hc
      rw [show t' = t from htt.symm]
      have hct : eq t t = true := heq t t |>.mpr rfl
      simp only [setInsertBy, hct, if_true, List.mem_cons]
      tauto
    · have hcf : eq t t' = false := by
        cases h : eq t t' with
        | false => rfl
        | true => exact absurd h hc
      have hnt : t ≠ t' := fun he => hc (heq t t' |>.mpr he)
      simp only [setInsertBy, hcf, Bool.false_eq_true, if_false, List.mem_cons, ih y]
      tauto

/-- `insertAll`'s result contains exactly the accumulator's elements and the list's. -/
theorem insertAll_mem_iff {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) :
    ∀ (acc l : List T) (y : T), y ∈ insertAll eq acc l ↔ y ∈ acc ∨ y ∈ l := by
  intro acc l
  induction l generalizing acc with
  | nil => intro y; simp [insertAll]
  | cons x rest ih =>
    intro y
    simp only [insertAll, ih (setInsertBy eq x acc).2, setInsertBy_mem_iff eq heq x acc y,
      List.mem_cons]
    tauto


/-- `setInsertBy` preserves `Nodup`. -/
theorem setInsertBy_nodup {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) (t : T) :
    ∀ l : List T, l.Nodup → (setInsertBy eq t l).2.Nodup := by
  intro l hnd
  rw [setInsertBy_append_eq]
  by_cases h : l.any (fun y => eq t y) = true
  · rw [if_pos h]; exact hnd
  · have hf : l.any (fun y => eq t y) = false := by
      cases h' : l.any (fun y => eq t y) with
      | false => rfl
      | true => exact absurd h' h
    rw [if_neg h]
    exact List.nodup_append.mpr
      ⟨hnd, by simp, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        rw [hb]
        exact fun hab => ne_of_any_eq_false eq heq t l hf a ha hab⟩

/-- **`insertAll` preserves `Nodup`** (the `BTreeSet::from_iter` content never has duplicates). -/
theorem insertAll_nodup {T : Type _} (eq : T → T → Bool)
    (heq : ∀ a b : T, eq a b = true ↔ a = b) :
    ∀ (acc l : List T), acc.Nodup → (insertAll eq acc l).Nodup := by
  intro acc l
  induction l generalizing acc with
  | nil => intro h; simpa [insertAll] using h
  | cons x rest ih =>
    intro h
    simp only [insertAll]
    exact ih _ (setInsertBy_nodup eq heq x acc h)

/-- The `Nodup` side condition of §3, for the loop's own equality: `eqL` is list equality. -/
theorem eqL_iff (a b : List MTState) : eqL a b = true ↔ a = b :=
  AutomataBuilder.KeyEqSpecs.eqList_mtState_iff

theorem insertAll_eqL_nodup (acc l : List (List MTState)) (h : acc.Nodup) :
    (insertAll eqL acc l).Nodup :=
  insertAll_nodup eqL eqL_iff acc l h

/-! ## §3 `addTermsV` appends everything, when nothing repeats

The fold's step is "append `mkTerm pos (g sp)` unless `acc` already holds a term with those
position/state"; with `acc` free of them (`hacc`) and the terms of `ps` pairwise distinct
(`hinj`, through the `Nodup`), no step is skipped and the result is the plain concatenation. -/

theorem addTermsV_eq_append (pos : Std.I64) (g : List MTState → Std.U32) :
    ∀ (acc : List Term) (ps : List (List MTState)),
      (∀ sp ∈ ps, ∀ y ∈ acc, termEqB (mkTerm pos (g sp)) y = false) →
      ps.Nodup →
      (∀ sp ∈ ps, ∀ sp' ∈ ps, g sp = g sp' → sp = sp') →
      addTermsV pos g acc ps = acc ++ ps.map (fun sp => mkTerm pos (g sp)) := by
  intro acc ps
  induction ps generalizing acc with
  | nil => intro _ _ _; simp [addTermsV]
  | cons sp0 rest ih =>
    intro hacc hnd hinj
    have hsp0 : sp0 ∈ sp0 :: rest := List.mem_cons_self
    have hguard : acc.any (fun y => termEqB (mkTerm pos (g sp0)) y) = false := by
      rw [any_termEqB_eq_false]
      intro y hy hc
      exact termEqB_mkTerm_false.mp (hacc sp0 hsp0 y hy) hc
    have hacc' : ∀ sp ∈ rest, ∀ y ∈ acc ++ [mkTerm pos (g sp0)],
        termEqB (mkTerm pos (g sp)) y = false := by
      intro sp hsp y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hacc sp (List.mem_cons_of_mem sp0 hsp) y hy
      · simp only [List.mem_singleton] at hy
        subst hy
        have hne : g sp ≠ g sp0 := by
          intro he
          have hsp' : sp = sp0 := hinj sp (List.mem_cons_of_mem sp0 hsp) sp0 hsp0 he
          subst hsp'
          exact (List.nodup_cons.mp hnd).1 hsp
        exact termEqB_mkTerm_mkTerm_false.mpr (fun hc => hne hc.2)
    rw [addTermsV, if_neg (by rw [hguard]; simp)]
    rw [ih (acc ++ [mkTerm pos (g sp0)]) hacc' (List.nodup_cons.mp hnd).2
      (fun sp hsp sp' hsp' he => hinj sp (List.mem_cons_of_mem sp0 hsp)
        sp' (List.mem_cons_of_mem sp0 hsp') he)]
    simp

/-- **`addTermsV` from the empty accumulator**: the entry's terms, in path order, one per path. -/
theorem addTermsV_nil_eq (pos : Std.I64) (g : List MTState → Std.U32)
    (ps : List (List MTState)) (hnd : ps.Nodup)
    (hinj : ∀ sp ∈ ps, ∀ sp' ∈ ps, g sp = g sp' → sp = sp') :
    addTermsV pos g [] ps = ps.map (fun sp => mkTerm pos (g sp)) := by
  rw [addTermsV_eq_append pos g [] ps (by simp) hnd hinj]
  simp

/-! ## §4 `entryTerms` in closed form

The loop's per-binding value is `addTermsV p.1 g [] ps` where `ps` is the entry's `BTreeSet`
content; under §2/§3's side conditions it is the `ComboTerms` list of the pairs
`(p.1, g sp)`. -/

/-- **`entryTerms` is one term per state path** — no dedup. -/
theorem entryTerms_eq (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MTState → Std.U32) (p : Std.I64 × MTSM)
    (hnd : (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp') :
    entryTerms all_tape_nos overlaps ast g p =
      (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).map
        (fun sp => mkTerm p.1 (g sp)) := by
  unfold entryTerms
  exact addTermsV_nil_eq p.1 g _ hnd hinj

/-- The same, written as the combo's term list `ComboTerms` of the per-offset pairs
(`CompileTapesComboMatch.ComboTerms`; restated here to avoid the import cycle). -/
theorem entryTerms_eq_pairs (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MTState → Std.U32) (p : Std.I64 × MTSM)
    (hnd : (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp') :
    entryTerms all_tape_nos overlaps ast g p =
      ((insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).map
        (fun sp => (p.1, g sp))).map (fun q => mkTerm q.1 q.2) := by
  rw [entryTerms_eq all_tape_nos overlaps ast g p hnd hinj, List.map_map]
  rfl

end AutomataBuilder.EntryTermsValueSpecs
