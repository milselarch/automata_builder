/-
`genList` is **monotone in the states map**: widening a binding's per-tape cell sets only adds
paths.  This is the one piece of the whitelist hierarchy that is pure list bookkeeping, and it is
what lets a statement about the *global* states map (`all_tape_states_per_tape`, i.e. the phase's
map, whose per-tape sets contain every product's own cells) be read at a *binding's* map
(`build_transitions_for_product`'s offset map, `loop1`'s merged map).

The hierarchy, in the code's own terms (`build_transitions_for_product`):

* the loop0 entry at offset `o` holds the product's own term cells at `o`;
* `loop1`'s merge fills in only the tapes the entry does *not* have, from `asts`: so the merged map
  has, at a tape the product reads, the product's own cell set — **not** `asts`'s;
* hence `genList (binding map) ⊆ genList asts` holds only under the sub-whitelist hypothesis
  `hsub` (`cellStates wl tn ⊆ cellStates asts tn`), which is the contents statement `loop0`'s
  entries have: the product's own cells are states of the global map.

This is the direction a `WritesWhitelisted asts pw` fact travels: the written cells are states of
the phase's map (`WhitelistContentSpecs` §7), so the write-reassigned path is a path of `asts`,
hence one of the remap's stored paths (`build_remap_state_paths_dspec`) — while the *binding's*
map, whose per-tape set at an offset is the product's own input terms there, does not contain the
written (output) cell at all.  See `summaries/claim2_denotation.md` §17: this is why
`WritesWhitelisted p.2 pw` (the form `hww` took up to session 89) cannot hold at a rewriting
transition, and why the residue moved to the code's own output-path step
(`BuildTransitionsStepFactsSpecs.ComboOutputRemap`).

| item | content |
|---|---|
| `mem_genList_mono` | membership form: `l ∈ genList m1 … → cellStates m1 tn ⊆ cellStates m2 tn → l ∈ genList m2 …` |
| `genList_mono` | the list form |
| `mem_insertAll_genList_mono` | the same through `insertAll eqL []` (the form the step's hypotheses use) |
| (open) `cellStates_foldWL_sub` | the `loop1` half: the merge preserves the sub-whitelist relation (see the section at the end; needs the `foldEntries` analysis) |
-/
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.EntryTermsValueSpecs
import AutomataBuilder.BuildTransitionsLoop1Specs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (genList cellStates allowed)
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)

namespace AutomataBuilder.GenListSubSpecs

abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev TO := automata.tape_overlaps.TapeOverlaps

/-- **`genList` is monotone in the states map.**  Only the per-tape cell sets are read
(`cellStates`), and `allowed` — the filter the recursion applies at each step — does not mention
the map at all. -/
theorem mem_genList_mono {m1 m2 : MTSM} {overlaps : TO} {ast : MTSSet}
    (hsub : ∀ tn : Std.U16, cellStates m1 tn ⊆ cellStates m2 tn)
    (tns : List Std.U16) (pfx : List MTState) {l : List MTState} :
    l ∈ genList m1 overlaps ast tns pfx → l ∈ genList m2 overlaps ast tns pfx := by
  induction tns generalizing pfx with
  | nil => intro h; simpa [genList] using h
  | cons tn rest ih =>
    intro h
    simp only [genList, List.mem_flatMap] at h ⊢
    obtain ⟨cs, hcs, hrest⟩ := h
    refine ⟨cs, hsub tn hcs, ?_⟩
    by_cases hall : allowed overlaps ast pfx ⟨tn, cs⟩ = true
    · have h' : l ∈ genList m1 overlaps ast rest (pfx ++ [⟨tn, cs⟩]) := by
        simpa [genList, hall] using hrest
      simpa [genList, hall] using ih (pfx ++ [⟨tn, cs⟩]) h'
    · simp [genList, hall] at hrest

/-- The list form of `mem_genList_mono`. -/
theorem genList_mono {m1 m2 : MTSM} {overlaps : TO} {ast : MTSSet}
    (hsub : ∀ tn : Std.U16, cellStates m1 tn ⊆ cellStates m2 tn)
    (tns : List Std.U16) (pfx : List MTState) :
    genList m1 overlaps ast tns pfx ⊆ genList m2 overlaps ast tns pfx :=
  fun _ h => mem_genList_mono hsub tns pfx h

/-- The same, through `insertAll eqL []` — the form every hypothesis of the step is stated in
(`v.val ∈ insertAll eqL [] (genList …)`). -/
theorem mem_insertAll_genList_mono {m1 m2 : MTSM} {overlaps : TO} {ast : MTSSet}
    (hsub : ∀ tn : Std.U16, cellStates m1 tn ⊆ cellStates m2 tn)
    (tns : List Std.U16) {v : List MTState} :
    v ∈ insertAll eqL [] (genList m1 overlaps ast tns []) →
      v ∈ insertAll eqL [] (genList m2 overlaps ast tns []) := by
  intro h
  have key : ∀ m : MTSM, v ∈ insertAll eqL [] (genList m overlaps ast tns []) ↔
      v ∈ genList m overlaps ast tns [] := fun m =>
    (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff eqL
      AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v).trans
      (by simp)
  rw [key m1] at h
  rw [key m2]
  exact mem_genList_mono hsub tns [] h

/-! ## The `loop1` half, still open

`hsub` (`cellStates wl tn ⊆ cellStates asts tn`, the sub-whitelist hypothesis of the top-level
theorems) is a statement about `loop0`'s entries, and it is what `loop1`'s merge preserves:
`foldWL asts wl` inserts a tape only when `wl` does not already have it, so each per-tape set of
the merged map is either `wl`'s set at that tape or `asts`'s.  Stating that needs the fold
invariant

    lookupBy eqU16 tn (foldEntries astm es) = some s →
      lookupBy eqU16 tn es = some s ∨ lookupBy eqU16 tn astm.whitelist.entries = some s

over `BuildTransitionsLoop1Specs.foldEntries`, i.e. the `lookupBy`/`insertBy` scans of
`WhitelistContentSpecs` §1–2 (`heq : eq a b = true ↔ a = b`, discharged here at `eqU16`, whose
equality is plain — the `mpBEq` caveat of s88 finding 1 does not apply).  Not in the tree yet. -/

end AutomataBuilder.GenListSubSpecs
