/-
**The whitelist's consistency with the product's terms** — `hcons`, the residue
`BuildTransitionsEnumerationSpecs` used to carry.

This module sits *below* `BuildTransitionsEnumerationSpecs` in the import graph (it imports only
`CompileTapesEnumeration`, `WhitelistContentSpecs`, `ComboPreludeSpecs`,
`TapeOverlapsSetNodupSpecs` and the leaf `GenListSubSpecs`), so that module can discharge `hcons`
with `hcons_of_prelude` inside the `∃`-body where the prelude's own call equations are in scope —
the statement of `productFill_of_enumeration` no longer mentions `hcons` at all.

`hcons` says: for every choice of one whitelisted code path per binding of the offset map, and
every term `t` of the product, the path chosen at `t`'s offset reads `t`'s state at `t`'s tape.
Unwound through `mkPath_at_mem` and `pathOfList` it is a statement about the *contents* of the
`MultiTapeStatesMap` at one offset:

    ∀ p ∈ l0, ∀ sp ∈ wlOf p, ∀ t ∈ P.terms, t.offset = p.1.val →
      ∀ s ∈ sp, s.tape_no.val = t.tape → s.tape_cell_state.val = t.state

which is what this module proves, in the two parts the enumeration's own loops supply:

* **§1–§2 the map holds the product's own states.**  `loop0` folds `insertAt` over the product's
  terms, and one `insertAt` only ever *adds* `t.state` to the entry at `t.position`
  (`mem_cellStatesAt_insertAt`); `loop1`'s merge (`foldWL`) then changes nothing at a tape the
  entry already carries (`cellStates_foldWL_of_mem`, from the merge's own
  `build_transitions_for_product_loop1_spec`: it inserts a tape only when it is *absent*).
  `cellStatesAt_foldl_insertAt_sub` reads that content statement in the direction the step
  residue `hsub` (`GenListSubSpecs`) needs: if every term's state is whitelisted in the phase's
  map `asts` at its own tape, the binding's per-tape sets are inside `asts`'s — the `loop0` half
  of `comboOutputRemap_of_global`'s `hsub` (the `loop1` half is
  `GenListSubSpecs.cellStates_foldWL_sub`).
* **§3 the merged entry list, in closed form** — the prelude's three call equations
  (`values_mut` + `loop1`) give `l0 = m1.entries.map (fun p => (p.1, foldWL astm p.2))`.
* **§3b the same content in the direction of `hsub`** — `hsub_of_prelude` composes the two halves
  above at every binding of `l0`, so `BuildTransitionsStepFactsSpecs.comboOutputRemap_of_global`'s
  sub-whitelist hypothesis is *derived* from one statement about the product's terms vs the
  phase's map (`hterms`), whose producer is
  `WhitelistContentSpecs.termsWhitelisted_build_global_state_path_remap`.
* **§4 the keys of the fold** — every term's position is a key of `loop0`'s map, so every term
  has a binding of `l0` at its offset (no `hkeys` needed).
* **§5 reading the path** — `lookupPath` walks the path in tape order, so the state at tape `tn`
  is the `tn`'s component of the walk (`lookupPath_pathOfList`).
* **§6 `hcons`**, with the two inputs that are about the *product* rather than about the map:
  its terms are conflict-free at a given `(offset, tape)` (`TermsConsistent` — otherwise the
  whitelist holds two states at one tape and some combination would not be a matching
  assignment), and every term's tape is one of `all_tape_nos` (`TapesCovered` — the overlap
  analysis is built from the products, so every tape the product reads is enumerated).
-/
import AutomataBuilder.CompileTapesEnumeration
import AutomataBuilder.WhitelistContentSpecs
import AutomataBuilder.ComboPreludeSpecs
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.GenListSubSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs
open AutomataBuilder.WhitelistContentSpecs
open AutomataBuilder.GenListPaths
open AutomataBuilder.TransitionProductSpecs AutomataBuilder.TransitionProductKeys
open AutomataBuilder.SingleTapeCompilation

namespace AutomataBuilder.BuildTransitionsConsistencySpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MState := automata.terms_multitape.MultiTapeState
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev CellSet := alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global
abbrev Entries := List (Std.I64 × MTSM)
abbrev U16Entries := List (Std.U16 × CellSet)
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
abbrev VMMut := alloc.collections.btree.map.ValuesMut Std.I64 MTSM
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct

/-! ## §0 The empty states map, and `foldl insertAt`'s key list

`insertStates` only ever appends a cell to one tape's set, so the states map of a binding has no
states except the ones the product's own terms put there.  The two scans are read at the level
of `lookupBy` (`cellStatesAt` is the states of a binding named by its key), which is the level
the offset map is specified at. -/

/-- The cell states the map stores for tape `tn` at the binding whose key is `k`. -/
noncomputable def cellStatesAt (es : Entries) (k : Std.I64) (tn : Std.U16) : List Std.U32 :=
  match lookupBy eqI64 k es with
  | none => []
  | some m => cellStates m tn

theorem cellStatesAt_none {es : Entries} {k : Std.I64} {tn : Std.U16}
    (h : lookupBy eqI64 k es = none) : cellStatesAt es k tn = [] := by
  simp [cellStatesAt, h]

theorem cellStatesAt_some {es : Entries} {k : Std.I64} {m : MTSM} {tn : Std.U16}
    (h : lookupBy eqI64 k es = some m) : cellStatesAt es k tn = cellStates m tn := by
  simp [cellStatesAt, h]

theorem cellStatesAt_congr {es es' : Entries} {k : Std.I64} {tn : Std.U16}
    (h : lookupBy eqI64 k es' = lookupBy eqI64 k es) : cellStatesAt es' k tn = cellStatesAt es k tn := by
  simp only [cellStatesAt, h]

/-- The empty states map stores no state. -/
theorem cellStates_emptyStates (tn : Std.U16) :
    cellStates AutomataBuilder.TransitionProductSpecs.emptyStates tn = [] := by
  simp [AutomataBuilder.WhitelistContentSpecs.cellStates_eq, AutomataBuilder.TransitionProductSpecs.emptyStates, lookupBy]

/-- **What one `insertAt` puts in the map**: the states of the binding at a key are the old ones
or the inserted term's own state at the inserted term's own tape. -/
theorem mem_cellStatesAt_insertAt {es : Entries} {t : MTT} {k : Std.I64} {tn : Std.U16}
    {c : Std.U32} (h : c ∈ cellStatesAt (insertAt es t) k tn) :
    c ∈ cellStatesAt es k tn ∨ (t.position = k ∧ tn = t.state.1 ∧ c = t.state.2) := by
  cases hE : entryIndexBy eqI64 t.position es with
  | none =>
    have hnone : lookupBy eqI64 t.position es = none :=
      lookupBy_none_of_entryIndexBy_none eqI64 eqI64_true_iff t.position hE
    have hins : insertAt es t
        = es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)] := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    have happ : lookupBy eqI64 t.position
        (es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)])
        = some (insertStates emptyStates t.state.1 t.state.2) := by
      rw [lookupBy_append_none eqI64 t.position hnone]
      simp only [lookupBy, eqI64_true_iff t.position t.position, reduceIte]
    by_cases hk : t.position = k
    · subst hk
      rw [hins, cellStatesAt_some happ] at h
      rcases mem_cellStates_insertStates_cases emptyStates t.state.1 tn t.state.2 c h with h1 | ⟨h1, h2⟩
      · rw [cellStates_emptyStates] at h1
        exact absurd h1 (by simp)
      · exact Or.inr ⟨rfl, h1, h2⟩
    · have hne : eqI64 t.position k = false := by
        cases he : eqI64 t.position k with
        | false => rfl
        | true => exact absurd ((eqI64_true_iff t.position k).mp he) hk
      have hcongr : lookupBy eqI64 k (es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)])
          = lookupBy eqI64 k es :=
        lookupBy_append_snoc eqI64 k t.position _ hne
      rw [hins, cellStatesAt_congr hcongr] at h
      exact Or.inl h
  | some p =>
    obtain ⟨bs, i⟩ := p
    have hins : insertAt es t
        = es.set i (t.position, insertStates bs t.state.1 t.state.2) := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    by_cases hk : t.position = k
    · have hbs : lookupBy eqI64 k es = some bs := by
        rw [← hk]; exact lookupBy_of_entryIndexBy_some eqI64 eqI64_true_iff t.position hE
      have hstep : lookupBy eqI64 k (es.set i (t.position, insertStates bs t.state.1 t.state.2))
          = some (insertStates bs t.state.1 t.state.2) := by
        rw [← hk]; exact lookupBy_set_first_match eqI64 eqI64_true_iff t.position hE _
      have hprev : cellStatesAt es k tn = cellStates bs tn := cellStatesAt_some hbs
      rw [hins, cellStatesAt_some hstep] at h
      rcases mem_cellStates_insertStates_cases bs t.state.1 tn t.state.2 c h with h1 | ⟨h1, h2⟩
      · exact Or.inl (by rw [hprev]; exact h1)
      · exact Or.inr ⟨hk, h1, h2⟩
    · have hne : k ≠ t.position := fun h' => hk h'.symm
      have hcongr : lookupBy eqI64 k (es.set i (t.position, insertStates bs t.state.1 t.state.2))
          = lookupBy eqI64 k es :=
        lookupBy_set_other eqI64 eqI64_true_iff t.position hE k _ hne
      rw [hins, cellStatesAt_congr hcongr] at h
      exact Or.inl h

/-- **The states of a binding are the product's own states**: after folding `insertAt` over the
terms, whatever the map holds at a key and a tape is a state one of the terms put there. -/
theorem mem_cellStatesAt_foldl_insertAt :
    ∀ (ts : List MTT) (es : Entries) (k : Std.I64) (tn : Std.U16) (c : Std.U32),
      c ∈ cellStatesAt (ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt es) k tn →
        c ∈ cellStatesAt es k tn ∨
          ∃ t ∈ ts, t.position = k ∧ tn = t.state.1 ∧ c = t.state.2
  | [], es, k, tn, c, h => Or.inl h
  | t0 :: rest, es, k, tn, c, h => by
    rw [List.foldl_cons] at h
    rcases mem_cellStatesAt_foldl_insertAt rest (insertAt es t0) k tn c h with
      h1 | ⟨t, ht, hk, htn, hc⟩
    · rcases mem_cellStatesAt_insertAt h1 with h2 | ⟨hk, htn, hc⟩
      · exact Or.inl h2
      · exact Or.inr ⟨t0, List.mem_cons_self .., hk, htn, hc⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hk, htn, hc⟩

/-- **The `loop0` half of the sub-whitelist hypothesis.**  If every term whose position is an
offset of the map has its state whitelisted in `asts` at its own tape, then every cell state the
fold leaves at any offset and tape is a state of `asts` at that tape.

This is the first half of `BuildTransitionsStepFactsSpecs.comboOutputRemap_of_global`'s `hsub`
(`cellStates (binding) tn ⊆ cellStates asts tn`): `build_transitions_for_product`'s `loop0` builds
the binding from the product's **input** terms (`multi_tape_builder.rs:1712`), so the binding's
per-tape sets are the term states the fold put there, and those are whitelisted in the phase's
map (`WhitelistContentSpecs.content_build_global_state_path_remap_loop0`'s term half).  The second
half — the merge — is `GenListSubSpecs.cellStates_foldWL_sub`. -/
theorem cellStatesAt_foldl_insertAt_sub {asts : MTSM} {ts : List MTT}
    (h : ∀ t ∈ ts, t.state.2 ∈ cellStates asts t.state.1)
    (es : Entries) (hsub : ∀ (k : Std.I64) (tn : Std.U16),
      cellStatesAt es k tn ⊆ cellStates asts tn) :
    ∀ (k : Std.I64) (tn : Std.U16),
      cellStatesAt (ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt es) k tn ⊆
        cellStates asts tn := by
  intro k tn c hc
  rcases mem_cellStatesAt_foldl_insertAt ts es k tn c hc with h1 | ⟨t, ht, hk, htn, hc'⟩
  · exact hsub k tn h1
  · subst hk
    subst htn
    rw [hc']
    exact h t ht

/-- An empty offset map holds no state, so `loop0`'s fold starts from the vacuous case. -/
theorem cellStatesAt_nil (k : Std.I64) (tn : Std.U16) : cellStatesAt [] k tn = [] := by
  simp [cellStatesAt, lookupBy]

/-- **The `loop0` half, from the empty map** — the form the prelude's map is built in. -/
theorem cellStatesAt_foldl_insertAt_sub_nil {asts : MTSM} {ts : List MTT}
    (h : ∀ t ∈ ts, t.state.2 ∈ cellStates asts t.state.1) (k : Std.I64) :
    ∀ tn : Std.U16,
      cellStatesAt (ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt []) k tn ⊆
        cellStates asts tn :=
  (cellStatesAt_foldl_insertAt_sub h []
    (fun k' tn' c hc => by rw [cellStatesAt_nil] at hc; exact absurd hc (by simp))) k

/-- **A term's state is whitelisted at its own offset and tape.** -/
theorem mem_cellStatesAt_insertAt_self (es : Entries) (t : MTT) :
    t.state.2 ∈ cellStatesAt (insertAt es t) t.position t.state.1 := by
  cases hE : entryIndexBy eqI64 t.position es with
  | none =>
    have hnone : lookupBy eqI64 t.position es = none :=
      lookupBy_none_of_entryIndexBy_none eqI64 eqI64_true_iff t.position hE
    have hins : insertAt es t
        = es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)] := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    have happ : lookupBy eqI64 t.position
        (es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)])
        = some (insertStates emptyStates t.state.1 t.state.2) := by
      rw [lookupBy_append_none eqI64 t.position hnone]
      simp only [lookupBy, eqI64_true_iff t.position t.position, reduceIte]
    rw [hins, cellStatesAt_some happ]
    exact mem_cellStates_insertStates_self emptyStates t.state.1 t.state.2
  | some p =>
    obtain ⟨bs, i⟩ := p
    have hins : insertAt es t
        = es.set i (t.position, insertStates bs t.state.1 t.state.2) := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    have happ : lookupBy eqI64 t.position (es.set i (t.position, insertStates bs t.state.1 t.state.2))
        = some (insertStates bs t.state.1 t.state.2) :=
      lookupBy_set_first_match eqI64 eqI64_true_iff t.position hE _
    rw [hins, cellStatesAt_some happ]
    exact mem_cellStates_insertStates_self bs t.state.1 t.state.2

/-- Inserting never drops a state from a binding. -/
theorem mem_cellStatesAt_insertAt_mono {es : Entries} {t : MTT} {k : Std.I64} {tn : Std.U16}
    {c : Std.U32} (h : c ∈ cellStatesAt es k tn) :
    c ∈ cellStatesAt (insertAt es t) k tn := by
  cases hE : entryIndexBy eqI64 t.position es with
  | none =>
    have hnone : lookupBy eqI64 t.position es = none :=
      lookupBy_none_of_entryIndexBy_none eqI64 eqI64_true_iff t.position hE
    have hins : insertAt es t
        = es ++ [(t.position, insertStates emptyStates t.state.1 t.state.2)] := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    by_cases hk : t.position = k
    · rw [← hk, cellStatesAt_none hnone] at h
      exact absurd h (by simp)
    · have hne : eqI64 t.position k = false := by
        cases he : eqI64 t.position k with
        | false => rfl
        | true => exact absurd ((eqI64_true_iff t.position k).mp he) hk
      rw [hins, cellStatesAt_congr (lookupBy_append_snoc eqI64 k t.position _ hne)]
      exact h
  | some p =>
    obtain ⟨bs, i⟩ := p
    have hins : insertAt es t
        = es.set i (t.position, insertStates bs t.state.1 t.state.2) := by
      simp only [AutomataBuilder.TransitionProductSpecs.insertAt, hE]
    by_cases hk : t.position = k
    · have hbs : lookupBy eqI64 k es = some bs := by
        rw [← hk]; exact lookupBy_of_entryIndexBy_some eqI64 eqI64_true_iff t.position hE
      have hstep : lookupBy eqI64 k (es.set i (t.position, insertStates bs t.state.1 t.state.2))
          = some (insertStates bs t.state.1 t.state.2) := by
        rw [← hk]; exact lookupBy_set_first_match eqI64 eqI64_true_iff t.position hE _
      have hprev : cellStatesAt es k tn = cellStates bs tn := cellStatesAt_some hbs
      rw [hprev] at h
      rw [hins, cellStatesAt_some hstep]
      exact mem_cellStates_insertStates bs tn t.state.1 t.state.2 c h
    · have hne : k ≠ t.position := fun h' => hk h'.symm
      rw [hins, cellStatesAt_congr
        (lookupBy_set_other eqI64 eqI64_true_iff t.position hE k _ hne)]
      exact h

/-- The states of a binding survive any further insertions. -/
theorem mem_cellStatesAt_foldl_insertAt_mono :
    ∀ (ts : List MTT) (es : Entries) (k : Std.I64) (tn : Std.U16) (c : Std.U32),
      c ∈ cellStatesAt es k tn →
        c ∈ cellStatesAt (ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt es) k tn
  | [], es, k, tn, c, h => h
  | t0 :: rest, es, k, tn, c, h => by
    rw [List.foldl_cons]
    exact mem_cellStatesAt_foldl_insertAt_mono rest (insertAt es t0) k tn c
      (mem_cellStatesAt_insertAt_mono h)

/-- **A term's state is whitelisted after the whole fold.** -/
theorem mem_cellStatesAt_foldl_insertAt_self :
    ∀ (ts : List MTT) (es : Entries) (t : MTT), t ∈ ts →
      t.state.2 ∈ cellStatesAt (ts.foldl insertAt es) t.position t.state.1
  | [], es, t, ht => absurd ht (by simp)
  | t0 :: rest, es, t, ht => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht with h | ht'
    · rw [h]
      exact mem_cellStatesAt_foldl_insertAt_mono rest _ _ _ _
        (mem_cellStatesAt_insertAt_self es t0)
    · exact mem_cellStatesAt_foldl_insertAt_self rest (insertAt es t0) t ht'

/-- A binding that carries a state for a tape is a binding the scan finds. -/
theorem lookupBy_isSome_of_mem_cellStates {m : MTSM} {tn : Std.U16} {c : Std.U32}
    (h : c ∈ cellStates m tn) : lookupBy eqU16 tn m.whitelist.entries ≠ none := by
  intro hnone
  rw [AutomataBuilder.WhitelistContentSpecs.cellStates_eq, hnone] at h
  exact absurd h (by simp)

/-! ## §1 The keys of the fold: every term's position names a binding

`insertAt` appends its key when the key is absent and rewrites it in place otherwise
(`TransitionProductKeys.insertAt_keys`), so it never loses a key and always keeps the one it was
called with. -/

/-- One insert keeps the key it inserted at. -/
theorem mem_keys_val_insertAt (es : Entries) (t : MTT) :
    t.position.val ∈ (insertAt es t).map (fun b => b.1.val) := by
  rw [AutomataBuilder.TransitionProductKeys.insertAt_keys]
  by_cases h : t.position.val ∈ es.map (fun b => b.1.val)
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Inserting keeps the keys of the accumulator. -/
theorem mem_keys_val_foldl_insertAt_mono :
    ∀ (ts : List MTT) (es : Entries) {k : Pos},
      k ∈ es.map (fun b => b.1.val) → k ∈ (ts.foldl insertAt es).map (fun b => b.1.val)
  | [], es, k, h => h
  | t0 :: rest, es, k, h => by
    rw [List.foldl_cons]
    refine mem_keys_val_foldl_insertAt_mono rest (insertAt es t0) ?_
    rw [AutomataBuilder.TransitionProductKeys.insertAt_keys]
    by_cases hmem : t0.position.val ∈ es.map (fun b => b.1.val)
    · rw [if_pos hmem]; exact h
    · rw [if_neg hmem]; exact List.mem_append_left _ h

/-- **Every term of the fold contributes its position as a key.** -/
theorem mem_keys_val_foldl_insertAt :
    ∀ (ts : List MTT) (es : Entries) (t : MTT), t ∈ ts →
      t.position.val ∈ (ts.foldl insertAt es).map (fun b => b.1.val)
  | [], es, t, ht => absurd ht (by simp)
  | t0 :: rest, es, t, ht => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht with h | ht'
    · rw [h]
      exact mem_keys_val_foldl_insertAt_mono rest _ (mem_keys_val_insertAt es t0)
    · exact mem_keys_val_foldl_insertAt rest (insertAt es t0) t ht'

/-! ## §2 `loop1`'s merge changes nothing at a tape that is already there

`foldEntries` walks the global whitelist and inserts a tape only when the running entry list does
*not* have it (the code's `contains_tape` guard), so a tape the entry already carries keeps its
state set — and hence `cellStates` is untouched at that tape. -/

/-- `insertBy` on an absent key appends the binding. -/
theorem insertBy_eq_append_of_lookup_none {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) (v : V) :
    ∀ (es : List (K × V)), lookupBy eq k es = none → insertBy eq k v es = (none, es ++ [(k, v)]) := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    have hc : eq k' k = false := by
      cases he : eq k' k with
      | false => rfl
      | true => exact absurd (by rw [lookupBy, if_pos he] at h; exact h) (by simp)
    have hrest : lookupBy eq k rest = none := by
      have h1 : (if eq k' k = true then some v' else lookupBy eq k rest) = none := h
      rw [if_neg (by rw [hc]; simp)] at h1
      exact h1
    have hc' : eq k k' = false := by
      cases he : eq k k' with
      | false => rfl
      | true =>
        have hk' : k = k' := (heq k k').mp he
        rw [hk'] at hc
        exact absurd ((heq k' k').mpr rfl) (by rw [hc]; simp)
    have hcond : ¬ (eq k k' = true) := by rw [hc']; simp
    simp only [insertBy]
    rw [if_neg hcond, ih hrest]
    rfl

/-- One step of `foldEntries`: a tape the list already has keeps its scan. -/
theorem foldEntries_step {es : U16Entries} {p : Std.U16 × CellSet} {tn : Std.U16} {v : CellSet}
    (h : lookupBy eqU16 tn es = some v) :
    ∃ es', (if (lookupBy eqU16 p.1 es).isSome then es
        else (insertBy eqU16 p.1 p.2 es).2) = es' ∧
      lookupBy eqU16 tn es' = some v := by
  by_cases hp : (lookupBy eqU16 p.1 es).isSome
  · exact ⟨es, by rw [if_pos hp], h⟩
  · have hnone : lookupBy eqU16 p.1 es = none := by
      cases hh : lookupBy eqU16 p.1 es with
      | none => rfl
      | some w => exact absurd (by rw [hh]; rfl) hp
    have hval : (insertBy eqU16 p.1 p.2 es).2 = es ++ [(p.1, p.2)] := by
      rw [insertBy_eq_append_of_lookup_none eqU16 eqU16_true_iff p.1 p.2 es hnone]
    refine ⟨(insertBy eqU16 p.1 p.2 es).2, by rw [if_neg hp], ?_⟩
    rw [hval]
    exact lookupBy_append_of_some eqU16 tn h _

/-- **`foldEntries` keeps the scan of every key the list already has.** -/
theorem foldEntries_lookup_of_some (astm : MTSM) (tn : Std.U16) {v : CellSet} :
    ∀ (ps es : U16Entries), lookupBy eqU16 tn es = some v →
      lookupBy eqU16 tn
          (ps.foldl (fun es p =>
            if (lookupBy eqU16 p.1 es).isSome then es
            else (insertBy eqU16 p.1 p.2 es).2) es) = some v := by
  intro ps
  induction ps with
  | nil => intro es h; exact h
  | cons p ps ih =>
    intro es h
    rw [List.foldl_cons]
    obtain ⟨es', heq, hsome⟩ := foldEntries_step (p := p) (tn := tn) h
    rw [heq, ih es' hsome]

/-- **The merge does not change a binding's states at a tape it already carries.** -/
theorem cellStates_foldWL_of_mem {astm wl : MTSM} {tn : Std.U16} {c : Std.U32}
    (h : c ∈ cellStates wl tn) :
    cellStates (AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm wl) tn = cellStates wl tn := by
  have hsome : ∃ v, lookupBy eqU16 tn wl.whitelist.entries = some v := by
    cases hh : lookupBy eqU16 tn wl.whitelist.entries with
    | none => rw [AutomataBuilder.WhitelistContentSpecs.cellStates_eq, hh] at h; exact absurd h (by simp)
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hsome
  have h1 := foldEntries_lookup_of_some astm tn astm.whitelist.entries wl.whitelist.entries hv
  simp only [AutomataBuilder.BuildTransitionsLoop1Specs.foldWL,
    AutomataBuilder.BuildTransitionsLoop1Specs.foldEntries]
  rw [AutomataBuilder.WhitelistContentSpecs.cellStates_eq,
    AutomataBuilder.WhitelistContentSpecs.cellStates_eq, h1, hv]

/-! ## §3 The merged entry list, in closed form

The prelude's pattern is `values_mut m1` then `loop1 vmut id astm` then the write-back; the
`values_mut` model zips the original keys with the produced values, and `loop1`'s continuation
produces exactly the merged values, so the map the enumeration sees is a *map* of `m1`'s entries
through `foldWL`. -/

/-- `zipWith`-ing a list with its own image is a `map` of pairs. -/
theorem zipWith_map_self {K V W : Type _} :
    ∀ (l : List (K × V)) (f : V → W),
      List.zipWith (fun p v => (p.1, v)) l (l.map (fun p => f p.2)) =
        l.map (fun p => (p.1, f p.2))
  | [], f => rfl
  | (k, v) :: rest, f => by
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [zipWith_map_self rest f]

/-- **The offset map after `loop1`, in closed form.** -/
theorem entries_after_loop1 {m1 : OffsetMap} {astm : MTSM} {vmut : VMMut}
    {wmb : VMMut → OffsetMap} {vm : VMMut} {back : VMMut → VMMut}
    (hvm : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m1 = Result.ok (vmut, wmb))
    (hloop1 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
      vmut (fun vm => vm) astm = Result.ok (vm, back)) :
    (wmb (back vm)).entries = m1.entries.map
      (fun p => (p.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm p.2)) := by
  obtain ⟨hvals, hentries⟩ :=
    AutomataBuilder.ComboPreludeSpecs.values_mut_witness hvm
  have hspec := AutomataBuilder.BuildTransitionsLoop1Specs.build_transitions_for_product_loop1_spec
    astm vmut.values vmut rfl (fun vm => vm)
  rw [hloop1] at hspec
  obtain ⟨hnil, hbk⟩ := (Std.WP.dspec_ok (vm, back)).mp hspec
  have hbk' : ∀ w : VMMut, back w =
      { values := List.map (AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm) vmut.values
          ++ w.values } := hbk
  have he := hentries (back vm)
  have hbvals : (back vm).values =
      List.map (AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm) vmut.values ++ vm.values := by
    rw [hbk' vm]
  rw [hbvals, hnil, List.append_nil, hvals, List.map_map] at he
  rw [he]
  exact zipWith_map_self m1.entries _

/-! ## §3b The sub-whitelist `hsub`, from the prelude's own loops

`BuildTransitionsStepFactsSpecs.comboOutputRemap_of_global` takes the sub-whitelist relation
`cellStates p.2 tn ⊆ cellStates asts tn` at every binding `p` of the offset map — the one
statement that lets a fact about the phase's map `asts` be read at a *binding*'s map.  The prelude
builds those bindings in the two steps §2 and §3 describe: `loop0` folds `insertAt` over the
product's terms (the `loop0` half, `cellStatesAt_foldl_insertAt_sub_nil`, §2) and `loop1` merges
the global whitelist `asts` in (the `loop1` half, `GenListSubSpecs.cellStates_foldWL_sub`).  Both
are stated at one binding, so the composition is `List.mem_map` plus the closed form of §3: what
is left over is only `hterms` — the product's own terms are whitelisted in `asts` at their own
tapes (the `pwm` iteration inserts them, `WhitelistContentSpecs` §5). -/

/-- **The sub-whitelist `hsub`, from the prelude's own call equations.**  If every term of the
product has its state whitelisted in the phase's map `asts` at its own tape (`hterms`), then every
binding of the prelude's offset map `l0` carries only states of `asts`: at a tape `loop0` gave a
state, that state came from one of the terms (`cellStatesAt_foldl_insertAt_sub_nil`), and `loop1`'s
merge adds only `asts`'s own states (`GenListSubSpecs.cellStates_foldWL_sub`).

The `hnodup0` hypothesis is what lets a *member* `b` of `m1.entries` be addressed by its key
(`TapeOverlapsSetNodupSpecs.lookupBy_of_mem_key_nodup`, no first-match subtlety); it is the same
hypothesis `hcons_of_prelude` carries, so it is not a new residue. -/
theorem hsub_of_prelude {asts : MTSM} {ts : List MTT} {m1 : OffsetMap}
    {vmut : VMMut} {wmb : VMMut → OffsetMap} {vm : VMMut} {back : VMMut → VMMut}
    {l0 : List (Std.I64 × MTSM)}
    (hterms : ∀ t ∈ ts, t.state.2 ∈ cellStates asts t.state.1)
    (h0 : m1.entries = ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt [])
    (hvm : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m1 = Result.ok (vmut, wmb))
    (hloop1 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
      vmut (fun vm => vm) asts = Result.ok (vm, back))
    (hl0 : l0 = (wmb (back vm)).entries)
    (hnodup0 : (List.map (fun b => b.1.val)
      (ts.foldl AutomataBuilder.TransitionProductSpecs.insertAt [])).Nodup) :
    ∀ p ∈ l0, ∀ tn : Std.U16,
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates p.2 tn ⊆
        AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn := by
  intro p hp tn c hc
  rw [hl0] at hp
  rw [entries_after_loop1 hvm hloop1] at hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  have hnd : (m1.entries.map (fun p => p.1)).Nodup :=
    List.Nodup.of_map (fun k : Std.I64 => k.val) (by rw [h0, List.map_map]; exact hnodup0)
  have hlook : lookupBy eqI64 b.1 m1.entries = some b.2 :=
    AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_of_mem_key_nodup eqI64 eqI64_true_iff
      m1.entries hnd b hb
  have hsub : cellStates b.2 tn ⊆ cellStates asts tn := by
    have h := cellStatesAt_foldl_insertAt_sub_nil hterms b.1 tn
    rw [← h0, cellStatesAt_some hlook] at h
    exact h
  exact AutomataBuilder.GenListSubSpecs.cellStates_foldWL_sub hsub hc

/-! ## §4 Reading a generated path

`genList` walks the tape-number list head to tail, appending one state per tape; `pathOfList`
keeps only the cell states, in that order; and `lookupPath` scans both in step.  So the entry of
the path at a tape is the state the walk put there. -/

/-- **`lookupPath` at the tape of a walk**: when every state of the walk that carries tape `tn`
has cell state `c`, the scan reports `c`.  (The walk's tape numbers *are* the tape order — that
is `genList_tape_no_val_eq`, so the two lists `lookupPath` reads in parallel are the walk's own
tape numbers and its cell states.) -/
theorem lookupPath_pathOfList :
    ∀ (l : List MTState) (tn : TapeNo) (c : CellState),
      (∃ s ∈ l, s.tape_no.val = tn) →
      (∀ s ∈ l, s.tape_no.val = tn → s.tape_cell_state.val = c) →
      AutomataBuilder.SingleTapeCompilation.lookupPath
        (l.map (fun s => s.tape_no.val))
        (AutomataBuilder.CompileTapesEnumeration.pathOfList l) tn = c
  | [], tn, c, hex, _ => by
    obtain ⟨s, hs, -⟩ := hex
    exact absurd hs (by simp)
  | a :: rest, tn, c, hex, hall => by
    simp only [AutomataBuilder.CompileTapesEnumeration.pathOfList, List.map_cons,
      lookupPath]
    by_cases h : a.tape_no.val = tn
    · rw [if_pos h]
      exact hall a (List.mem_cons_self ..) h
    · rw [if_neg h]
      refine lookupPath_pathOfList rest tn c ?_ ?_
      · obtain ⟨s, hs, hst⟩ := hex
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd hst h
        · exact ⟨s, hs', hst⟩
      · intro s hs hst
        exact hall s (List.mem_cons_of_mem _ hs) hst

/-! ## §5 The two inputs about the product

`hcons`'s consistency is *not* a fact about the code alone: if two terms of the product demanded
different states at the same `(offset, tape)`, the whitelist would hold both and the combination
picking the wrong one would not be a matching assignment.  Likewise, `lookupPath` reads a tape
only if the path carries it, which is `t.tape ∈ all_tape_nos` — the overlap analysis is built
from the products, so every tape a product reads is enumerated.  Both are stated as hypotheses
(`TermsConsistent`, `TapesCovered`) rather than derived from the `TapeOverlaps` construction. -/

/-- A product's terms are **conflict-free**: at one offset and tape they all demand the same
state. -/
def TermsConsistent (ts : List MTT) : Prop :=
  ∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁.position = t₂.position → t₁.state.1 = t₂.state.1 →
    t₁.state.2 = t₂.state.2

/-- The overlap analysis **covers every tape** the product reads. -/
def TapesCovered (tapes : TapeOrder) (ts : List MTT) : Prop :=
  ∀ t ∈ ts, t.state.1.val ∈ tapes

/-! ## §6 `hcons`

The statement the enumeration was reduced to (`BuildTransitionsEnumerationSpecs` §3): every
choice of one whitelisted code path per binding is *consistent with the product's terms*. -/

theorem hcons_of_contents {P : MProduct} {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {astm : MTSM}
    {ts : List MTT} {m1 : OffsetMap} {l0 : List (Std.I64 × MTSM)}
    (hterms : P.terms = ts.map AutomataBuilder.CompileTapesBridge.toMTerm)
    (h0 : m1.entries = ts.foldl insertAt [])
    (hl0 : l0 = m1.entries.map
      (fun p => (p.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm p.2)))
    (htapes : tapes = all_tape_nos.val.map (fun u => u.val))
    (hcovered : TapesCovered tapes ts)
    (hconf : TermsConsistent ts)
    (hnodup : (m1.entries.map (fun b => b.1.val)).Nodup) :
    ∀ ch : Std.I64 × MTSM → List MState,
      (∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val [])) →
      P.terms.all
        (fun t => decide
          (AutomataBuilder.SingleTapeCompilation.lookupPath tapes
            (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch t.offset) t.tape
            = t.state)) = true := by
  intro ch hch
  rw [List.all_eq_true]
  intro t ht
  rw [decide_eq_true_eq]
  rw [hterms] at ht
  obtain ⟨tc, htc, htceq⟩ := List.mem_map.mp ht
  rw [← htceq]
  simp only [AutomataBuilder.CompileTapesBridge.toMTerm]
  -- the binding of `l0` at the term's offset
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [hl0, List.map_map]; exact hnodup
  have hkeymem : tc.position.val ∈ m1.entries.map (fun b => b.1.val) := by
    rw [h0]
    exact mem_keys_val_foldl_insertAt ts [] tc htc
  obtain ⟨b, hb, hbval⟩ := List.mem_map.mp hkeymem
  have hnodupi64 : (m1.entries.map (fun b => b.1)).Nodup :=
    List.Nodup.of_map (fun k : Std.I64 => k.val) (by rw [List.map_map]; exact hnodup)
  have hbi64 : b.1 = tc.position := Aeneas.Std.IScalar.val_eq_imp b.1 tc.position hbval
  have hp : ((b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2) : Std.I64 × MTSM)
      ∈ l0 := by
    rw [hl0]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hmp : AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch tc.position.val
      = AutomataBuilder.CompileTapesEnumeration.pathOfList
          (ch (b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2)) := by
    have h1 := AutomataBuilder.CompileTapesEnumeration.mkPath_at_mem l0 ch hkey _ hp
    simpa [hbi64] using h1
  rw [hmp]
  -- the chosen path is one of `genList`'s (from the binding's merged states map)
  have hsp : ch (b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2)
      ∈ genList (AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2) overlaps ast
          all_tape_nos.val [] := by
    have hwl := hch _ hp
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL
      AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ _).mp hwl with h | h
    · exact absurd h (by simp)
    · simpa using h
  -- the walk's tape numbers are the tape order
  have hpaths : (ch (b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2)).map
      (fun s => s.tape_no.val) = all_tape_nos.val.map (fun u => u.val) := by
    have h := genList_tape_no_val_eq
      (AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2) overlaps ast
      all_tape_nos.val [] hsp
    simpa only [List.map_nil, List.nil_append] using h
  -- the fold put the term's state in the map at that binding
  have hlook : lookupBy eqI64 tc.position m1.entries = some b.2 := by
    rw [← hbi64]
    exact AutomataBuilder.TapeOverlapsSetNodupSpecs.lookupBy_of_mem_key_nodup eqI64 eqI64_true_iff
      m1.entries hnodupi64 b hb
  have hbcell : tc.state.2 ∈ cellStates b.2 tc.state.1 := by
    have hself := mem_cellStatesAt_foldl_insertAt_self ts [] tc htc
    rw [← h0, cellStatesAt_some hlook] at hself
    exact hself
  -- every state of the chosen path is whitelisted, hence is the term's state
  have hcontent : ∀ s ∈ ch (b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2),
      s.tape_no.val = tc.state.1.val → s.tape_cell_state.val = tc.state.2.val := by
    intro s hs hstn
    have hsu : s.tape_no = tc.state.1 := Aeneas.Std.UScalar.val_eq_imp s.tape_no tc.state.1 hstn
    have hcs := cellStates_of_genList hsp s hs
    rw [hsu, cellStates_foldWL_of_mem hbcell, ← cellStatesAt_some hlook, h0] at hcs
    rcases mem_cellStatesAt_foldl_insertAt ts [] tc.position tc.state.1 s.tape_cell_state hcs with
      h | ⟨t', ht', hpos, htn', hc⟩
    · rw [cellStatesAt_none (es := []) (by simp [lookupBy])] at h
      exact absurd h (by simp)
    · have hpos' : t'.position = tc.position := hpos
      have heq := hconf tc htc t' ht' hpos'.symm htn'
      rw [hc, heq]
  -- and `lookupPath` reads exactly that
  have hex : ∃ s ∈ ch (b.1, AutomataBuilder.BuildTransitionsLoop1Specs.foldWL astm b.2),
      s.tape_no.val = tc.state.1.val := by
    have hcov : tc.state.1.val ∈ tapes := hcovered tc htc
    rw [htapes, ← hpaths] at hcov
    exact List.mem_map.mp hcov
  rw [htapes, ← hpaths]
  exact lookupPath_pathOfList _ tc.state.1.val tc.state.2.val hex hcontent

/-- **`hcons` from the prelude's own call equations**: `loop0`'s fold from the empty map, then
`loop1`'s merge (`hvm`/`hloop1`).  These are the equations
`BuildTransitionsProductSpecs.build_transitions_for_product_prelude` hands out, so nothing here is
about combos, `Result`s or the enumeration. -/
theorem hcons_of_prelude {P : MProduct} {tapes : TapeOrder} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {asts : MTSM}
    {ts : List MTT} {m1 : OffsetMap} {vmut : VMMut} {wmb : VMMut → OffsetMap}
    {vm : VMMut} {back : VMMut → VMMut} {l0 : List (Std.I64 × MTSM)}
    (hterms : P.terms = ts.map AutomataBuilder.CompileTapesBridge.toMTerm)
    (h0 : m1.entries = ts.foldl insertAt [])
    (hvm : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m1 = Result.ok (vmut, wmb))
    (hloop1 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
      vmut (fun vm => vm) asts = Result.ok (vm, back))
    (hl0 : l0 = (wmb (back vm)).entries)
    (htapes : tapes = all_tape_nos.val.map (fun u => u.val))
    (hcovered : TapesCovered tapes ts)
    (hconf : TermsConsistent ts)
    (hnodup0 : (List.map (fun b => b.1.val) (ts.foldl insertAt [])).Nodup) :
    ∀ ch : Std.I64 × MTSM → List MState,
      (∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val [])) →
      P.terms.all
        (fun t => decide
          (AutomataBuilder.SingleTapeCompilation.lookupPath tapes
            (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch t.offset) t.tape
            = t.state)) = true := by
  have hentries := entries_after_loop1 (astm := asts) hvm hloop1
  have hnodup : (m1.entries.map (fun b => b.1.val)).Nodup := by
    rw [h0]
    exact hnodup0
  exact hcons_of_contents hterms h0 (by rw [hl0, hentries]) htapes hcovered hconf hnodup

end AutomataBuilder.BuildTransitionsConsistencySpecs
