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
| `mem_genList_of_mem_insertAll` | from a whitelist at one map to the *plain* `genList` of the other (the form a fact stated at `genList` consumes) |
| `cellStates_foldWL_sub` | the `loop1` half: the merge preserves the sub-whitelist relation |
| `mem_insertAll_genList_foldWL_mono` | the same through `genList`/`insertAll`, i.e. the form `comboOutputRemap_of_global`'s `hsub` is consumed in |
-/
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.EntryTermsValueSpecs
import AutomataBuilder.BuildTransitionsLoop1Specs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.BuildRemapStatePathsSpecs (genList cellStates allowed)
open AutomataBuilder.BuildTransitionsLoop1Specs (foldEntries foldWL)
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.MapSpecs (lookupBy insertBy eqU16)

namespace AutomataBuilder.GenListSubSpecs

abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev TO := automata.tape_overlaps.TapeOverlaps
/-- A whitelist: `(tape number, cell states)` bindings. -/
abbrev CellSet := alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global
abbrev U16Entries := List (Std.U16 × CellSet)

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

/-- The same, into the **plain** list of the larger map: the form a hypothesis stated at `genList`
(not at an `insertAll`'d set) consumes — e.g. `remapFacts_of_remap_states`' `HaltB`/`VoidB` facts,
which the step then needs at the binding's whitelist. -/
theorem mem_genList_of_mem_insertAll {m1 m2 : MTSM} {overlaps : TO} {ast : MTSSet}
    (hsub : ∀ tn : Std.U16, cellStates m1 tn ⊆ cellStates m2 tn)
    (tns : List Std.U16) {v : List MTState} :
    v ∈ insertAll eqL [] (genList m1 overlaps ast tns []) → v ∈ genList m2 overlaps ast tns [] := by
  intro h
  have key : v ∈ insertAll eqL [] (genList m1 overlaps ast tns []) ↔
      v ∈ genList m1 overlaps ast tns [] :=
    (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff eqL
      AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v).trans (by simp)
  exact mem_genList_mono hsub tns [] (key.mp h)

/-! ## The `loop1` half: the merge preserves the sub-whitelist relation

`loop1`'s merge (`BuildTransitionsLoop1Specs.foldWL`) walks the *global* whitelist `asts` and
inserts a binding only when the entry being merged (`wl`) does not already carry that tape
(`if (lookupBy eqU16 p.1 es).isSome then es else …`).  Hence at every tape the merged entry keeps
`wl`'s states if `wl` has that tape, and takes `asts`'s otherwise — so the sub-whitelist relation
`cellStates wl tn ⊆ cellStates asts tn` is preserved by the merge.

The analysis is one closed form for the fold's scan: because a step is *either* the identity (the
tape is present, and appending a binding whose key is already there changes no scan) *or* an
append (`insertBy` on an absent key appends), the merged entry list has exactly the lookups of
`es ++ asts.whitelist.entries`.  This is why no uniqueness of the global whitelist's keys is
needed: first occurrences win on both sides, and a duplicate later binding is skipped because the
earlier one is already in the running list.

`eqU16`'s equality is plain value equality, so the `mpBEq` caveat of s88 finding 1 does not apply
here; the scan lemmas are the `WhitelistContentSpecs` §1–2 shapes at an abstract `eq` with
`heq : eq a b = true ↔ a = b`. -/

/-- `eqU16` is equality of the key values. -/
theorem eqU16_true_iff (a b : Std.U16) : eqU16 a b = true ↔ a = b := by
  rw [AutomataBuilder.MapSpecs.eqU16, decide_eq_true_eq]
  exact ⟨fun h => Aeneas.Std.UScalar.val_eq_imp a b h, fun h => by rw [h]⟩

/-- A scan that has found its key is not affected by what follows. -/
theorem lookupBy_append_of_some {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ {es : List (K × V)} {v : V}, lookupBy eq k es = some v →
      ∀ rest : List (K × V), lookupBy eq k (es ++ rest) = some v := by
  intro es
  induction es with
  | nil => intro v h; cases h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h s
    have h' : (if eq k' k then some v' else lookupBy eq k rest) = some v := h
    show (if eq k' k then some v' else lookupBy eq k (rest ++ s)) = some v
    split_ifs at h' ⊢ with hc
    · exact h'
    · exact ih h' s

/-- A `none` scan ignores what follows. -/
theorem lookupBy_append_none {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ {es : List (K × V)}, lookupBy eq k es = none →
      ∀ rest : List (K × V), lookupBy eq k (es ++ rest) = lookupBy eq k rest := by
  intro es
  induction es with
  | nil => intro _ rest; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h s
    have h' : (if eq k' k then some v' else lookupBy eq k rest) = none := h
    show (if eq k' k then some v' else lookupBy eq k (rest ++ s)) = lookupBy eq k s
    split_ifs at h' ⊢ with hc
    exact ih h' s

/-- Appending a binding at another key leaves this key's scan alone. -/
theorem lookupBy_append_singleton_of_ne {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ (es : List (K × V)) (q : K × V), eq q.1 k = false →
      lookupBy eq k (es ++ [q]) = lookupBy eq k es := by
  intro es
  induction es with
  | nil => intro q hq; simp [lookupBy, hq]
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro q hq
    show (if eq k' k then some v' else lookupBy eq k (rest ++ [q])) =
      (if eq k' k then some v' else lookupBy eq k rest)
    split_ifs with hc
    · rfl
    · exact ih q hq

/-- Inserting at an absent key appends the binding. -/
theorem insertBy_eq_append_of_lookup_none {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) (v : V) :
    ∀ es : List (K × V), lookupBy eq k es = none →
      insertBy eq k v es = (none, es ++ [(k, v)]) := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    have hc : eq k' k = false := by
      cases he : eq k' k with
      | false => rfl
      | true =>
        have hsome : (if eq k' k then some v' else lookupBy eq k rest) = some v' := by
          simp only [he, ite_true]
        have h1 : (if eq k' k then some v' else lookupBy eq k rest) = none := h
        rw [hsome] at h1
        exact absurd h1 (by simp)
    have hrest : lookupBy eq k rest = none := by
      have h1 : (if eq k' k then some v' else lookupBy eq k rest) = none := h
      simp only [hc, Bool.false_eq_true, ite_false] at h1
      exact h1
    have hc' : eq k k' = false := by
      cases he : eq k k' with
      | false => rfl
      | true =>
        have hkk : k = k' := (heq k k').mp he
        rw [hkk] at hc
        exact absurd ((heq k' k').mpr rfl) (by rw [hc]; simp)
    simp only [insertBy, hc', Bool.false_eq_true, ite_false]
    rw [ih hrest]
    rfl

/-- Two scans agreeing at every key agree after appending the same rest. -/
theorem lookupBy_append_congr {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ {a b : List (K × V)}, (∀ k' : K, lookupBy eq k' a = lookupBy eq k' b) →
      ∀ rest : List (K × V),
        lookupBy eq k (a ++ rest) = lookupBy eq k (b ++ rest) := by
  intro a b h rest
  cases ha : lookupBy eq k a with
  | none =>
    have hb : lookupBy eq k b = none := by
      rw [← h k]
      exact ha
    rw [lookupBy_append_none eq k ha, lookupBy_append_none eq k hb]
  | some v =>
    have hb : lookupBy eq k b = some v := by
      rw [← h k]
      exact ha
    rw [lookupBy_append_of_some eq k ha rest, lookupBy_append_of_some eq k hb rest]

/-- **One step of the merge, from the left, is an append.**  If the entry list already carries the
global binding's tape, the step is the identity — and appending a binding at a key the list
already has changes no scan; otherwise `insertBy` on an absent key appends the binding. -/
theorem foldEntries_step_lookup (es : U16Entries) (p : Std.U16 × CellSet)
    (tn : Std.U16) :
    lookupBy eqU16 tn
        (if (lookupBy eqU16 p.1 es).isSome then es
         else (insertBy eqU16 p.1 p.2 es).2) =
      lookupBy eqU16 tn (es ++ [p]) := by
  cases hk : lookupBy eqU16 p.1 es with
  | none =>
    have hstep : (insertBy eqU16 p.1 p.2 es).2 = es ++ [p] := by
      rw [insertBy_eq_append_of_lookup_none eqU16 eqU16_true_iff p.1 p.2 es hk]
    have hif : (if (none : Option CellSet).isSome = true then es
        else (insertBy eqU16 p.1 p.2 es).2) = es ++ [p] := by simp [hstep]
    rw [hif]
  | some w =>
    have hif : (if (some w).isSome = true then es
        else (insertBy eqU16 p.1 p.2 es).2) = es := by simp
    rw [hif]
    by_cases hpe : eqU16 p.1 tn = true
    · have hkp : p.1 = tn := (eqU16_true_iff p.1 tn).mp hpe
      have h1 : lookupBy eqU16 tn es = some w := by rw [hkp] at hk; exact hk
      rw [lookupBy_append_of_some eqU16 tn h1 [p]]
      exact h1
    · have hf : eqU16 p.1 tn = false := by
        cases h : eqU16 p.1 tn with
        | false => rfl
        | true => exact absurd h hpe
      rw [lookupBy_append_singleton_of_ne eqU16 tn es p hf]

/-- **The merge's scan is the scan of the concatenation.**  Each step is an append of the global
binding it is given, so `lookupBy` on the merged entry list is `lookupBy` on
`es ++ astm.whitelist.entries`: the first match wins on both sides, and a repeated tape is skipped
because the earlier binding is already in the running list. -/
theorem foldEntries_lookup (es : U16Entries) :
    ∀ (ps : U16Entries) (tn : Std.U16),
      lookupBy eqU16 tn
          (ps.foldl (fun es p =>
            if (lookupBy eqU16 p.1 es).isSome then es
            else (insertBy eqU16 p.1 p.2 es).2) es) =
        lookupBy eqU16 tn (es ++ ps) := by
  intro ps
  induction ps generalizing es with
  | nil => intro tn; simp
  | cons p rest ih =>
    intro tn
    rw [List.foldl_cons, ih]
    rw [show es ++ (p :: rest) = (es ++ [p]) ++ rest from
      (List.append_assoc es [p] rest).symm]
    exact lookupBy_append_congr eqU16 tn (fun k => foldEntries_step_lookup es p k) rest

/-- `cellStates` as an equation (the definition with the scan made explicit). -/
theorem cellStates_eq (m : MTSM) (tn : Std.U16) :
    cellStates m tn =
      (match lookupBy eqU16 tn m.whitelist.entries with
       | none => []
       | some s => s.elems) := rfl

/-- **The merge preserves the sub-whitelist relation.**  At a tape `wl` already carries, `loop1`
changes nothing (the step is the identity); at a tape it does not, the merged states *are* the
global whitelist's, which `cellStates wl tn ⊆ cellStates asts tn` places inside `asts`'s. -/
theorem cellStates_foldWL_sub {asts wl : MTSM} {tn : Std.U16}
    (hsub : cellStates wl tn ⊆ cellStates asts tn) :
    cellStates (foldWL asts wl) tn ⊆ cellStates asts tn := by
  intro c hc
  have hfold : lookupBy eqU16 tn (foldEntries asts wl.whitelist.entries) =
      lookupBy eqU16 tn (wl.whitelist.entries ++ asts.whitelist.entries) :=
    foldEntries_lookup wl.whitelist.entries asts.whitelist.entries tn
  rcases hlk : lookupBy eqU16 tn (foldEntries asts wl.whitelist.entries) with _ | s
  · rw [foldWL, cellStates_eq, hlk] at hc
    exact absurd hc (by simp)
  · have hm : lookupBy eqU16 tn (wl.whitelist.entries ++ asts.whitelist.entries) = some s := by
      rw [← hfold]; exact hlk
    have hc' : c ∈ s.elems := by
      rw [foldWL, cellStates_eq, hlk] at hc
      exact hc
    rcases hw : lookupBy eqU16 tn wl.whitelist.entries with _ | sw
    · have ha : lookupBy eqU16 tn asts.whitelist.entries = some s := by
        rw [lookupBy_append_none eqU16 tn hw] at hm
        exact hm
      simpa only [cellStates_eq, ha] using hc'
    · have hsw : sw = s := by
        have h1 : lookupBy eqU16 tn (wl.whitelist.entries ++ asts.whitelist.entries) =
            some sw := lookupBy_append_of_some eqU16 tn hw _
        rw [h1] at hm
        exact Option.some.inj hm
      have hcwl : c ∈ cellStates wl tn := by
        rw [cellStates_eq, hw]
        rw [hsw]
        exact hc'
      have hast := hsub hcwl
      rcases ha : lookupBy eqU16 tn asts.whitelist.entries with _ | sa
      · simp only [cellStates_eq, ha] at hast
        exact absurd hast (by simp)
      · simpa only [cellStates_eq, ha] using hast

/-- **The `loop1` half, in the form the step consumes.**  From the pre-merge sub-whitelist
hypothesis, a `WritesWhitelisted asts pw` fact at the phase's map is read at the merged binding:
this is `comboOutputRemap_of_global`'s route from `asts` to `foldWL asts wl`, composed with
`mem_insertAll_genList_mono`. -/
theorem mem_insertAll_genList_foldWL_mono {asts wl : MTSM} {overlaps : TO} {ast : MTSSet}
    (hsub : ∀ tn : Std.U16, cellStates wl tn ⊆ cellStates asts tn)
    (all_tape_nos : List Std.U16) {v : List MTState} :
    v ∈ insertAll eqL [] (genList (foldWL asts wl) overlaps ast all_tape_nos []) →
      v ∈ insertAll eqL [] (genList asts overlaps ast all_tape_nos []) :=
  mem_insertAll_genList_mono
    (fun tn => cellStates_foldWL_sub (hsub tn)) all_tape_nos

end AutomataBuilder.GenListSubSpecs
