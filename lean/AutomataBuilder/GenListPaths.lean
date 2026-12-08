/-
The state paths `build_remap_state_paths` enumerates (`BuildRemapStatePathsSpecs.genList`) have a
**fixed tape order**: a path generated from the tape-number list `tns` is a list of states whose
`tape_no`s are exactly `tns`, head to tail.  Consequently the *model* path
(`RemapAbstraction.pathOfVec`, which keeps only the cell states) determines the code path — on the
paths of one entry.  That is the `hpv` of `CompileTapesEnumeration.hinj_of_remapRes`, i.e. the last
free-looking side condition of `entryTerms`/`ComboPairs`: it is not free in general (`pathOfVec`
forgets `tape_no`, see `RemapCodeGlue`), but it is free here because every path of a binding comes
from one `genList` call with one tape-order list.

`genList` recurses on `tns`, appending `⟨tn, cs⟩` at each step
(`genList mtsm overlaps ast (tn :: tns) pfx = (cellStates mtsm tn).flatMap fun cs => if allowed …
then genList mtsm overlaps ast tns (pfx ++ [⟨tn, cs⟩]) else []`), so the induction is immediate.
-/
import AutomataBuilder.BuildRemapStatePathsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs

namespace AutomataBuilder.GenListPaths

abbrev MTState := automata.terms_multitape.MultiTapeState

/-- **The tape numbers of a generated path are the list it was generated from.** -/
theorem genList_tape_no_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) :
    ∀ (tns : List Std.U16) (pfx : List MTState) {l : List MTState},
      l ∈ genList mtsm overlaps ast tns pfx →
      l.map (fun s => s.tape_no) = pfx.map (fun s => s.tape_no) ++ tns := by
  intro tns
  induction tns with
  | nil =>
    intro pfx l hl
    simp only [genList, List.mem_singleton] at hl
    subst hl
    simp
  | cons tn tns ih =>
    intro pfx l hl
    simp only [genList, List.mem_flatMap] at hl
    obtain ⟨cs, -, hcs⟩ := hl
    by_cases ha : allowed overlaps ast pfx ⟨tn, cs⟩ = true
    · rw [if_pos ha] at hcs
      rw [ih (pfx ++ [⟨tn, cs⟩]) hcs]
      simp [List.map_append]
    · rw [if_neg ha] at hcs
      exact absurd hcs (by simp)

/-- The tape numbers of a generated path, read at `U16.val` level — the form
`OutputPathGlue`'s tape-order side condition (`htapes`) takes. -/
theorem genList_tape_no_val_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) :
    ∀ (tns : List Std.U16) (pfx : List MTState) {l : List MTState},
      l ∈ genList mtsm overlaps ast tns pfx →
      l.map (fun s => s.tape_no.val) =
        pfx.map (fun s => s.tape_no.val) ++ tns.map (fun u => u.val) := by
  intro tns pfx l hl
  have h := genList_tape_no_eq mtsm overlaps ast tns pfx hl
  have := congrArg (fun l => l.map (fun u : Std.U16 => u.val)) h
  simpa only [List.map_map, Function.comp_def, List.map_append] using this

/-- A generated path has one state per tape of the list. -/
theorem genList_length_eq (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) :
    ∀ (tns : List Std.U16) (pfx : List MTState) {l : List MTState},
      l ∈ genList mtsm overlaps ast tns pfx → l.length = pfx.length + tns.length := by
  intro tns pfx l hl
  have h := genList_tape_no_eq mtsm overlaps ast tns pfx hl
  have := congrArg List.length h
  simpa using this

/-- Lists of states with the same tape numbers and the same cell states are equal (a
`MultiTapeState` is its two fields, and the cell state is its value). -/
theorem states_eq_of_componentwise {l₁ l₂ : List MTState}
    (h1 : l₁.map (fun s => s.tape_no) = l₂.map (fun s => s.tape_no))
    (h2 : l₁.map (fun s => s.tape_cell_state.val) = l₂.map (fun s => s.tape_cell_state.val)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => simp at h1
  | cons a tail ih =>
    cases l₂ with
    | nil => simp at h1
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2
      obtain ⟨h1a, h1r⟩ := h1
      obtain ⟨h2a, h2r⟩ := h2
      have hcell : a.tape_cell_state = b.tape_cell_state :=
        Aeneas.Std.UScalar.val_eq_imp _ _ h2a
      have hstate : a = b := by
        obtain ⟨tn, cs⟩ := a
        obtain ⟨tn', cs'⟩ := b
        simp only [] at h1a hcell ⊢
        rw [h1a, hcell]
      rw [hstate, ih h1r h2r]

/-- **The model path determines the generated path**: on the paths of one entry (one `genList`
call), equal cell-state sequences give equal paths. -/
theorem genList_cellStates_inj (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : List Std.U16)
    {l₁ l₂ : List MTState}
    (h₁ : l₁ ∈ genList mtsm overlaps ast tns [])
    (h₂ : l₂ ∈ genList mtsm overlaps ast tns [])
    (hcell : l₁.map (fun s => s.tape_cell_state.val) =
      l₂.map (fun s => s.tape_cell_state.val)) :
    l₁ = l₂ := by
  have e₁ := genList_tape_no_eq mtsm overlaps ast tns [] h₁
  have e₂ := genList_tape_no_eq mtsm overlaps ast tns [] h₂
  simp only [List.map_nil, List.nil_append] at e₁ e₂
  exact states_eq_of_componentwise (l₂ := l₂) (by rw [e₁, e₂]) hcell

/-! ## §2 Membership, read from the front

`genList` recurses on the tape list, appending one state per tape to the prefix `pfx`
(`genList mtsm overlaps ast (tn :: tns) pfx = (cellStates mtsm tn).flatMap fun cs =>
if allowed overlaps ast pfx ⟨tn, cs⟩ then genList mtsm overlaps ast tns (pfx ++ [⟨tn, cs⟩]) else []`).
Since `allowed` reads only the *last* state of the prefix, the walk is preserved by any per-state
rewrite of the path — in particular by the reassignment `reassignState` the output path applies
(`OutputPathGlue` §8).  That is what `GenPathFrom` states: the same walk, with the path consumed
from the front (`rest` is what is left after the prefix), so the induction step rewrites the head
and keeps the two `allowed` sides in step.

`mem_genList_iff` pins `genList`'s membership to that walk. -/

/-- The state-path walk of `genList`, read from the front: from the prefix `pfx`, the tapes `tns`
consume the states `rest`, each carrying its tape's number and a whitelisted cell state
(`cellStates`) and each accepted by `allowed`. -/
noncomputable def GenPathFrom (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) :
    List Std.U16 → List MTState → List MTState → Prop
  | [], _, rest => rest = []
  | _ :: _, _, [] => False
  | tn :: tns, pfx, s :: rest =>
    s.tape_no = tn ∧ s.tape_cell_state ∈ cellStates mtsm tn ∧
      allowed overlaps ast pfx s = true ∧
      GenPathFrom mtsm overlaps ast tns (pfx ++ [s]) rest

theorem GenPathFrom.nil_iff (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (pfx rest : List MTState) :
    GenPathFrom mtsm overlaps ast [] pfx rest ↔ rest = [] :=
  Iff.rfl

theorem GenPathFrom.cons_iff (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tn : Std.U16) (tns : List Std.U16) (pfx : List MTState) (s : MTState) (rest : List MTState) :
    GenPathFrom mtsm overlaps ast (tn :: tns) pfx (s :: rest) ↔
      s.tape_no = tn ∧ s.tape_cell_state ∈ cellStates mtsm tn ∧
        allowed overlaps ast pfx s = true ∧
        GenPathFrom mtsm overlaps ast tns (pfx ++ [s]) rest :=
  Iff.rfl

theorem GenPathFrom.nil_left (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tn : Std.U16) (tns : List Std.U16) (pfx : List MTState) :
    ¬ GenPathFrom mtsm overlaps ast (tn :: tns) pfx [] :=
  id

/-- **`genList`'s membership, read from the front**: a generated path is the prefix followed by a
state list whose walk `GenPathFrom` accepts. -/
theorem mem_genList_iff (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) :
    ∀ (tns : List Std.U16) (pfx : List MTState) {l : List MTState},
      l ∈ genList mtsm overlaps ast tns pfx ↔
        ∃ rest, GenPathFrom mtsm overlaps ast tns pfx rest ∧ l = pfx ++ rest := by
  intro tns
  induction tns with
  | nil =>
    intro pfx l
    simp only [genList, List.mem_singleton, GenPathFrom, List.nil_append]
    constructor
    · intro h; exact ⟨[], rfl, by simp [h]⟩
    · rintro ⟨rest, hrest, hl⟩
      subst hrest
      simpa using hl
  | cons tn tns ih =>
    intro pfx l
    rw [genList, List.mem_flatMap]
    constructor
    · rintro ⟨cs, hcs, hl⟩
      by_cases ha : allowed overlaps ast pfx ⟨tn, cs⟩ = true
      · rw [if_pos ha] at hl
        obtain ⟨rest, hrest, hval⟩ := (ih (pfx ++ [⟨tn, cs⟩]) (l := l)).mp hl
        exact ⟨⟨tn, cs⟩ :: rest, ⟨rfl, hcs, ha, hrest⟩, by rw [hval]; simp⟩
      · rw [if_neg ha] at hl
        exact absurd hl (by simp)
    · rintro ⟨rest', hrest', hl⟩
      match rest' with
      | [] => exact absurd hrest' (GenPathFrom.nil_left _ _ _ tn tns pfx)
      | s :: rest =>
        obtain ⟨h1, h2, h3, h4⟩ := hrest'
        have hs : (⟨tn, s.tape_cell_state⟩ : MTState) = s := by
          obtain ⟨tn', cs'⟩ := s
          simp only at h1 ⊢
          rw [h1]
        refine ⟨s.tape_cell_state, ?_, ?_⟩
        · exact h2
        · rw [if_pos (by rw [hs]; exact h3), hs]
          exact (ih (pfx ++ [s]) (l := l)).mpr ⟨rest, h4, by rw [hl]; simp⟩


end AutomataBuilder.GenListPaths
