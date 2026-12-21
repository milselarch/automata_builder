/-
The whitelist's **content**: what `build_global_state_path_remap` inserts into its
`MultiTapeStatesMap`, and why every product's write table therefore writes whitelisted cell
states (`OutputPathGlue.WritesWhitelisted`).

`build_global_state_path_remap` (`Funs.lean`) is three loops:

* `_loop0` walks the products of the `ProductWritesMap`;
* `_loop0_loop0` inserts each product's *output writes* (its `BTreeMap U16 U32`) into the states
  map, and
* `_loop0_loop1` inserts each product's *input terms* (`product._terms`).

§1 collects the scan facts (`lookupBy` ignores what follows a hit, skips a match-free prefix, and
reports the freshly written value at a first match), §2–§3 are the *content* statement of a
single insert (`MultiTapeStatesMap::insert` only ever *adds* cell states, per tape), and §4–§6
lift it to the three loops and to the phase of `build_global_state_path_remap` up to
`get_tape_nos`, in the form the remap's `href` wants (`OutputPathGlue.WritesWhitelisted`).

Each layer is proved **in both directions** — `…_self` (the inserted cell is whitelisted for its
tape), `…_cases` (a whitelisted state is an old one or an inserted one) and the derived `…_iff`.
The two halves say different things downstream:

* the forward half (`writesWhitelisted_…`, §6) is `href`'s `WritesWhitelisted` hypothesis: every
  write table of the map only writes whitelisted states;
* the reverse half (`productStates_…`, §6) says the whitelist contains *nothing else*: every
  whitelisted state comes from one of the products (`ProductStates`: its write table's bindings
  and its input terms), so it is a genuine product state — which is what the *output* path's
  `hHg`/`hVg` (the path is neither `HALT` nor `VOID`) will be read off.

The same content is also recorded *at a product* rather than at a write table, because that is
the direction the step residue `hsub` (`GenListSubSpecs`, `BuildTransitionsConsistencySpecs` §3b)
reads: `content_build_global_state_path_remap_loop0_terms` (§5) says every product of the
iteration has its input terms whitelisted in the resulting map, and
`termsWhitelisted_build_global_state_path_remap` (§6) is its phase-level form —
`hsub_of_prelude`'s `hterms`.

What is a hypothesis, and why:

* `IndexMapIterNextSpec` — `indexmap.map.iter.Iter::next` hands out the head of the iterator's
  remaining binding list and keeps the tail.  This was a residue (sessions 79–95) on the belief
  that the adaptor is an `axiom` in `FunsExternal.lean`; session 39 *modelled* it, so since
  session 96 the statement is a **theorem** (`indexMapIterNextSpec`).  It stays a `def`, and the
  lemmas of this module keep taking it, so that nothing below has to be restated.
* §11 the `asts`-level remap facts at the code's own `build_remap_states`:
  `remapFacts_of_remap_states` proves, from the two calls the code makes
  (`build_global_state_path_remap_loop0` for the map, `build_remap_states` for the remap), that
  `WritesWhitelisted asts pw` holds and that every generated path is neither `HALT` nor `VOID` and
  has a stored id — the three inputs `BuildTransitionsStepFactsSpecs.comboOutputRemap_of_global`
  wants at `asts`.  The remap's `tape_nos` is the input slice's, because `Vec::from` is modelled
  (`RemapInvariants.new_tape_nos`), so that is a theorem too (it was the hypothesis `hinit` up to
  session 96).  §6's
  `termsWhitelisted_of_entries_eq` is the same statement read through a *compared* binding: a
  caller that only has the code's own `ProductWritesMap::get` knows its `pw` sits at the stored key
  `k`, which agrees with `P` up to the map's comparison, so `hterms` (`hsub_of_prelude`'s last
  input) is a theorem too (session 94) — the top-level statements no longer take it.
-/
import AutomataBuilder.OutputPathGlue
import AutomataBuilder.TransitionProductSpecs
import AutomataBuilder.TransitionProductKeys
import AutomataBuilder.CompileTapesRefinement
import AutomataBuilder.RemapInvariants
import AutomataBuilder.TapeOverlapsSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.LoopSpecs

namespace AutomataBuilder.WhitelistContentSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev CellSet := alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global
abbrev WL := List (Std.U16 × CellSet)
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev ProdIter := indexmap.map.iter.Iter MTP WriteMap
abbrev WriteIter := alloc.collections.btree.map.Iter Std.U16 Std.U32

/-- `eqU16` is equality of the key values. -/
theorem eqU16_true_iff (a b : Std.U16) : eqU16 a b = true ↔ a = b := by
  rw [AutomataBuilder.MapSpecs.eqU16, decide_eq_true_eq]
  exact ⟨fun h => Aeneas.Std.UScalar.val_eq_imp a b h, fun h => by rw [h]⟩

/-! ## §1 The scans: appends, irrelevance, and a `set` at a first match -/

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
    by_cases hc : eq k' k = true
    · rw [if_pos hc] at h' ⊢
      exact h'
    · rw [if_neg hc] at h' ⊢
      exact ih h' s

/-- A scan over a key-free list is `none`. -/
theorem lookupBy_none_of_absent {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ es : List (K × V), (∀ p ∈ es, eq p.1 k = false) → lookupBy eq k es = none := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    have hc : eq k' k = false := h (k', v') (by simp)
    show (if eq k' k then some v' else lookupBy eq k rest) = none
    rw [if_neg (by rw [hc]; simp)]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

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
    by_cases hc : eq k' k = true
    · rw [if_pos hc] at h' ⊢
      cases h'
    · rw [if_neg hc] at h' ⊢
      exact ih h' s

/-- A prefix without matches is skipped. -/
theorem lookupBy_append_no_match {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ (pre : List (K × V)), (∀ p ∈ pre, eq p.1 k = false) →
      ∀ rest : List (K × V), lookupBy eq k (pre ++ rest) = lookupBy eq k rest := by
  intro pre
  induction pre with
  | nil => intro _ rest; rfl
  | cons kv pre ih =>
    obtain ⟨k', v'⟩ := kv
    intro h rest
    have hc : eq k' k = false := h (k', v') (by simp)
    show (if eq k' k then some v' else lookupBy eq k (pre ++ rest)) = lookupBy eq k rest
    rw [if_neg (by rw [hc]; simp)]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) rest

/-- Replacing a binding by one whose key does not match leaves the scan alone. -/
theorem lookupBy_append_cons_congr {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ (pre : List (K × V)) (k₁ k₂ : K) (s₁ s₂ : V) (post : List (K × V)),
      eq k₁ k = false → eq k₂ k = false →
      lookupBy eq k (pre ++ (k₁, s₁) :: post) = lookupBy eq k (pre ++ (k₂, s₂) :: post) := by
  intro pre
  induction pre with
  | nil =>
    intro k₁ k₂ s₁ s₂ post h1 h2
    show (if eq k₁ k then some s₁ else lookupBy eq k post) =
      (if eq k₂ k then some s₂ else lookupBy eq k post)
    rw [if_neg (by rw [h1]; simp), if_neg (by rw [h2]; simp)]
  | cons kv pre ih =>
    obtain ⟨k', v'⟩ := kv
    intro k₁ k₂ s₁ s₂ post h1 h2
    show (if eq k' k then some v' else lookupBy eq k (pre ++ (k₁, s₁) :: post)) =
      (if eq k' k then some v' else lookupBy eq k (pre ++ (k₂, s₂) :: post))
    by_cases hc : eq k' k = true
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      exact ih k₁ k₂ s₁ s₂ post h1 h2

/-- What a scan finds is one of the bindings. -/
theorem mem_of_lookupBy {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {v : V}, lookupBy eq k es = some v → (k, v) ∈ es := by
  intro es
  induction es with
  | nil => intro v h; cases h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h
    have h' : (if eq k' k then some v' else lookupBy eq k rest) = some v := h
    by_cases hc : eq k' k = true
    · rw [if_pos hc] at h'
      have hkv : k' = k := (heq k' k).mp hc
      have hvv : v' = v := by simpa using h'
      subst hkv
      rw [hvv]
      exact List.mem_cons_self
    · rw [if_neg hc] at h'
      exact List.mem_cons_of_mem _ (ih h')

/-- Writing over the slot at index `pre.length`. -/
theorem set_append_cons {α : Type _} :
    ∀ (pre : List α) (x y : α) (post : List α),
      (pre ++ x :: post).set pre.length y = pre ++ y :: post := by
  intro pre
  induction pre with
  | nil => intro x y post; rfl
  | cons a pre ih =>
    intro x y post
    simp only [List.cons_append, List.length_cons, List.set_cons_succ]
    rw [ih]

/-- A successful `entryIndexBy` scan decomposes its list at the reported index, which is the
key's first occurrence. -/
theorem entryIndexBy_some_decomp {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {v : V} {i : Nat}, entryIndexBy eq k es = some (v, i) →
      ∃ pre post : List (K × V),
        es = pre ++ (k, v) :: post ∧ pre.length = i ∧ ∀ p ∈ pre, p.1 ≠ k := by
  intro es
  induction es with
  | nil => intro v i h; simp [entryIndexBy] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v i h
    simp only [entryIndexBy] at h
    by_cases hc : eq k k' = true
    · rw [if_pos hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hv, hi⟩ := h
      have hkk : k = k' := (heq k k').mp hc
      subst hv
      subst hi
      subst hkk
      exact ⟨[], rest, rfl, rfl, by simp⟩
    · rw [if_neg hc] at h
      cases hrec : entryIndexBy eq k rest with
      | none => rw [hrec] at h; simp at h
      | some q =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hv, hi⟩ := h
        have hrec' : entryIndexBy eq k rest = some (v, q.2) := by rw [hrec, ← hv]
        obtain ⟨pre, post, hsplit, hlen, hpre⟩ := ih hrec'
        refine ⟨(k', v') :: pre, post, ?_, ?_, ?_⟩
        · rw [hsplit]; simp
        · simp only [List.length_cons]
          rw [hlen]
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · intro hkk
            exact hc ((heq k k').mpr hkk.symm)
          · exact hpre p hp'

/-- The value an `entryIndexBy` scan reports is the value `lookupBy` reports. -/
theorem lookupBy_of_entryIndexBy_some {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {v : V} {i : Nat}, entryIndexBy eq k es = some (v, i) →
      lookupBy eq k es = some v := by
  intro es v i h
  obtain ⟨pre, post, hsplit, hlen, hpre⟩ := entryIndexBy_some_decomp eq heq k h
  rw [hsplit, lookupBy_append_no_match eq k pre
    (fun p hp => by
      have h1 : p.1 ≠ k := hpre p hp
      cases he : eq p.1 k with
      | false => rfl
      | true => exact absurd ((heq p.1 k).mp he) h1)
    ((k, v) :: post)]
  simp only [lookupBy, heq k k, reduceIte]

/-- `entryIndexBy`'s `none` is `lookupBy`'s `none`. -/
theorem lookupBy_none_of_entryIndexBy_none {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)}, entryIndexBy eq k es = none → lookupBy eq k es = none := by
  intro es h
  refine lookupBy_none_of_absent eq k es ?_
  intro p hp
  have h1 : p.1 ≠ k := AutomataBuilder.TransitionProductKeys.entryIndexBy_absent_of_none
    eq heq k h p hp
  cases he : eq p.1 k with
  | false => rfl
  | true => exact absurd ((heq p.1 k).mp he) h1

/-- Writing a fresh value over the first occurrence: the scan reports the new value. -/
theorem lookupBy_set_first_match {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {v : V} {i : Nat}, entryIndexBy eq k es = some (v, i) →
      ∀ w : V, lookupBy eq k (es.set i (k, w)) = some w := by
  intro es v i h w
  obtain ⟨pre, post, hsplit, hlen, hpre⟩ := entryIndexBy_some_decomp eq heq k h
  rw [hsplit, ← hlen, set_append_cons, lookupBy_append_no_match eq k pre
    (fun p hp => by
      have h1 : p.1 ≠ k := hpre p hp
      cases he : eq p.1 k with
      | false => rfl
      | true => exact absurd ((heq p.1 k).mp he) h1)
    ((k, w) :: post)]
  simp only [lookupBy, heq k k, reduceIte]

/-- Writing at a first match of *another* key leaves this key's scan alone. -/
theorem lookupBy_set_other {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {v : V} {i : Nat}, entryIndexBy eq k es = some (v, i) →
      ∀ (k₂ : K) (w : V), k₂ ≠ k →
        lookupBy eq k₂ (es.set i (k, w)) = lookupBy eq k₂ es := by
  intro es v i h k₂ w hne
  obtain ⟨pre, post, hsplit, hlen, hpre⟩ := entryIndexBy_some_decomp eq heq k h
  have h₁ : eq k k₂ = false := by
    cases he : eq k k₂ with
    | false => rfl
    | true => exact absurd ((heq k k₂).mp he).symm hne
  rw [hsplit, ← hlen, set_append_cons]
  exact lookupBy_append_cons_congr eq k₂ pre k k w v post h₁ h₁

/-! ## §2 Membership in the set inserted into -/

/-- Membership after the set insert: the element is added, nothing is dropped. -/
theorem mem_setInsertBy_of_mem {α : Type _} (eq : α → α → Bool) (x c : α) :
    ∀ {l : List α}, c ∈ l → c ∈ (setInsertBy eq x l).2 := by
  intro l h
  induction l with
  | nil => exact absurd h (by simp)
  | cons a rest ih =>
    simp only [setInsertBy]
    by_cases hc : eq x a = true
    · rw [if_pos hc]
      exact h
    · rw [if_neg hc]
      show c ∈ a :: (setInsertBy eq x rest).2
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

/-- The inserted element is a member. -/
theorem mem_setInsertBy_self {α : Type _} (eq : α → α → Bool)
    (heq : ∀ a b : α, eq a b = true ↔ a = b) (x : α) :
    ∀ l : List α, x ∈ (setInsertBy eq x l).2 := by
  intro l
  induction l with
  | nil => simp [setInsertBy]
  | cons a rest ih =>
    simp only [setInsertBy]
    by_cases hc : eq x a = true
    · rw [if_pos hc]
      have hxa : x = a := (heq x a).mp hc
      rw [hxa]
      exact List.mem_cons_self
    · rw [if_neg hc]
      exact List.mem_cons_of_mem _ ih

/-- Membership after the set insert, both directions. -/
theorem mem_setInsertBy_iff {α : Type _} (eq : α → α → Bool)
    (heq : ∀ a b : α, eq a b = true ↔ a = b) (x c : α) (l : List α) :
    c ∈ (setInsertBy eq x l).2 ↔ c = x ∨ c ∈ l := by
  constructor
  · intro h
    induction l with
    | nil =>
      simp only [setInsertBy, List.mem_singleton] at h
      exact Or.inl h
    | cons a rest ih =>
      simp only [setInsertBy] at h
      by_cases hc : eq x a = true
      · rw [if_pos hc] at h
        have hxa : x = a := (heq x a).mp hc
        rcases List.mem_cons.mp h with hca | h'
        · exact Or.inl (hca.trans hxa.symm)
        · exact Or.inr (List.mem_cons_of_mem _ h')
      · rw [if_neg hc] at h
        show c = x ∨ c ∈ a :: rest
        have h' : c ∈ a :: (setInsertBy eq x rest).2 := h
        rcases List.mem_cons.mp h' with hca | h''
        · exact Or.inr (by rw [hca]; exact List.mem_cons_self)
        · rcases ih h'' with hcx | h'''
          · exact Or.inl hcx
          · exact Or.inr (List.mem_cons_of_mem _ h''')
  · intro h
    rcases h with hcx | h
    · rw [hcx]
      exact mem_setInsertBy_self eq heq x l
    · exact mem_setInsertBy_of_mem eq x c h

/-! ## §3 The content of one `insertStates` -/

/-- The states whitelisted for a tape, as an equation. -/
theorem cellStates_eq (m : MTSM) (tn : Std.U16) :
    AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn =
      (match lookupBy eqU16 tn m.whitelist.entries with
       | none => []
       | some s => s.elems) := rfl

/-- **The inserted cell is whitelisted for its tape.** -/
theorem mem_cellStates_insertStates_self (m : MTSM) (tn : Std.U16) (c : Std.U32) :
    c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates
      (AutomataBuilder.TransitionProductSpecs.insertStates m tn c) tn := by
  cases hk : entryIndexBy eqU16 tn m.whitelist.entries with
  | none =>
    have hnone : lookupBy eqU16 tn m.whitelist.entries = none :=
      lookupBy_none_of_entryIndexBy_none eqU16 eqU16_true_iff tn hk
    have hstep : lookupBy eqU16 tn
        (m.whitelist.entries ++
          [(tn, { elems := (setInsertBy eqU32 c []).2 })]) =
        some { elems := (setInsertBy eqU32 c []).2 } := by
      rw [lookupBy_append_none eqU16 tn hnone]
      simp only [lookupBy, eqU16_true_iff tn tn, reduceIte]
    simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk, hstep]
    exact mem_setInsertBy_self eqU32 AutomataBuilder.RemapCodeGlue.eqU32_true_iff c []
  | some p =>
    obtain ⟨bs, i⟩ := p
    have hstep : lookupBy eqU16 tn
        (m.whitelist.entries.set i
          (tn, { elems := (setInsertBy eqU32 c bs.elems).2 })) =
        some { elems := (setInsertBy eqU32 c bs.elems).2 } :=
      lookupBy_set_first_match eqU16 eqU16_true_iff tn hk _
    simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk, hstep]
    exact mem_setInsertBy_self eqU32 AutomataBuilder.RemapCodeGlue.eqU32_true_iff c bs.elems

/-- **An insert into another tape does not disturb this tape's states.** -/
theorem mem_cellStates_insertStates_of_ne (m : MTSM) (tn tn' : Std.U16) (c v : Std.U32)
    (hne : tn ≠ tn')
    (h : v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn) :
    v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates
      (AutomataBuilder.TransitionProductSpecs.insertStates m tn' c) tn := by
  cases hs : lookupBy eqU16 tn m.whitelist.entries with
  | none => simp only [cellStates_eq, hs, List.not_mem_nil] at h
  | some s =>
    have hv : v ∈ s.elems := by simpa only [cellStates_eq, hs] using h
    cases hk : entryIndexBy eqU16 tn' m.whitelist.entries with
    | none =>
      have hstep : lookupBy eqU16 tn
          (m.whitelist.entries ++
            [(tn', { elems := (setInsertBy eqU32 c []).2 })]) = some s :=
        lookupBy_append_of_some eqU16 tn hs _
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk, hstep]
      exact hv
    | some p =>
      obtain ⟨bs, i⟩ := p
      have hstep : lookupBy eqU16 tn
          (m.whitelist.entries.set i
            (tn', { elems := (setInsertBy eqU32 c bs.elems).2 })) = some s := by
        rw [lookupBy_set_other eqU16 eqU16_true_iff tn' hk tn _ hne]
        exact hs
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk, hstep]
      exact hv

/-- **Inserting a cell never drops a whitelisted state.** -/
theorem mem_cellStates_insertStates (m : MTSM) (tn tn' : Std.U16) (c v : Std.U32)
    (h : v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn) :
    v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates
      (AutomataBuilder.TransitionProductSpecs.insertStates m tn' c) tn := by
  by_cases hne : tn = tn'
  · subst hne
    cases hs : lookupBy eqU16 tn m.whitelist.entries with
    | none => simp only [cellStates_eq, hs, List.not_mem_nil] at h
    | some s =>
      have hv : v ∈ s.elems := by simpa only [cellStates_eq, hs] using h
      cases hk : entryIndexBy eqU16 tn m.whitelist.entries with
      | none =>
        have hcontra : lookupBy eqU16 tn m.whitelist.entries = none :=
          lookupBy_none_of_entryIndexBy_none eqU16 eqU16_true_iff tn hk
        rw [hs] at hcontra; simp at hcontra
      | some p =>
        obtain ⟨bs, i⟩ := p
        have hbs : bs = s := by
          have h1 : lookupBy eqU16 tn m.whitelist.entries = some bs :=
            lookupBy_of_entryIndexBy_some eqU16 eqU16_true_iff tn hk
          rw [hs] at h1
          exact (Option.some.inj h1).symm
        subst hbs
        have hstep : lookupBy eqU16 tn
            (m.whitelist.entries.set i
              (tn, { elems := (setInsertBy eqU32 c bs.elems).2 })) =
            some { elems := (setInsertBy eqU32 c bs.elems).2 } :=
          lookupBy_set_first_match eqU16 eqU16_true_iff tn hk _
        simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk, hstep]
        exact mem_setInsertBy_of_mem eqU32 c v hv
  · exact mem_cellStates_insertStates_of_ne m tn tn' c v hne h

/-- A scan ignores a binding appended whose key does not match. -/
theorem lookupBy_append_snoc {K V : Type _} (eq : K → K → Bool) (k k' : K) (s : V) :
    ∀ {es : List (K × V)}, eq k' k = false →
      lookupBy eq k (es ++ [(k', s)]) = lookupBy eq k es := by
  intro es
  induction es with
  | nil =>
    intro h
    show (if eq k' k then some s else none) = none
    rw [if_neg (by rw [h]; simp)]
  | cons kv rest ih =>
    obtain ⟨k'', v'⟩ := kv
    intro h
    show (if eq k'' k then some v' else lookupBy eq k (rest ++ [(k', s)])) =
      (if eq k'' k then some v' else lookupBy eq k rest)
    by_cases hc : eq k'' k = true
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      exact ih h

/-- **The two cases of the inserted state set**: an insert adds the cell to its own tape and
leaves the other tapes alone.  This is the *reverse* of `mem_cellStates_insertStates` — the
whitelist of `insertStates` contains nothing else. -/
theorem mem_cellStates_insertStates_cases (m : MTSM) (tn tn' : Std.U16) (c v : Std.U32)
    (h : v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates
      (AutomataBuilder.TransitionProductSpecs.insertStates m tn c) tn') :
    v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn' ∨ (tn' = tn ∧ v = c) := by
  cases hk : entryIndexBy eqU16 tn m.whitelist.entries with
  | none =>
    have hnone : lookupBy eqU16 tn m.whitelist.entries = none :=
      lookupBy_none_of_entryIndexBy_none eqU16 eqU16_true_iff tn hk
    have hstep : lookupBy eqU16 tn
        (m.whitelist.entries ++ [(tn, { elems := (setInsertBy eqU32 c []).2 })]) =
        some { elems := (setInsertBy eqU32 c []).2 } := by
      rw [lookupBy_append_none eqU16 tn hnone]
      simp only [lookupBy, eqU16_true_iff tn tn, reduceIte]
    by_cases heq : tn' = tn
    · rw [heq] at h
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk,
        hstep] at h
      have hvc : v = c := by
        rcases (mem_setInsertBy_iff eqU32 AutomataBuilder.RemapCodeGlue.eqU32_true_iff c v
          []).mp h with h1 | h1
        · exact h1
        · exact absurd h1 (by simp)
      exact Or.inr ⟨heq, hvc⟩
    · have hne : eqU16 tn tn' = false := by
        cases he : eqU16 tn tn' with
        | false => rfl
        | true => exact absurd ((eqU16_true_iff tn tn').mp he) (fun h1 => heq h1.symm)
      have hstep' : lookupBy eqU16 tn'
          (m.whitelist.entries ++ [(tn, { elems := (setInsertBy eqU32 c []).2 })]) =
          lookupBy eqU16 tn' m.whitelist.entries :=
        lookupBy_append_snoc eqU16 tn' tn _ hne
      left
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk,
        hstep'] at h
      exact h
  | some p =>
    obtain ⟨bs, i⟩ := p
    have hbs : lookupBy eqU16 tn m.whitelist.entries = some bs :=
      lookupBy_of_entryIndexBy_some eqU16 eqU16_true_iff tn hk
    by_cases heq : tn' = tn
    · rw [heq] at h
      have hstep : lookupBy eqU16 tn
          (m.whitelist.entries.set i
            (tn, { elems := (setInsertBy eqU32 c bs.elems).2 })) =
          some { elems := (setInsertBy eqU32 c bs.elems).2 } :=
        lookupBy_set_first_match eqU16 eqU16_true_iff tn hk _
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk,
        hstep] at h
      rcases (mem_setInsertBy_iff eqU32 AutomataBuilder.RemapCodeGlue.eqU32_true_iff c v
        bs.elems).mp h with hcv | hv
      · exact Or.inr ⟨heq, hcv⟩
      · refine Or.inl ?_
        rw [heq, cellStates_eq, hbs]
        exact hv
    · have hstep' : lookupBy eqU16 tn'
          (m.whitelist.entries.set i
            (tn, { elems := (setInsertBy eqU32 c bs.elems).2 })) =
          lookupBy eqU16 tn' m.whitelist.entries :=
        lookupBy_set_other eqU16 eqU16_true_iff tn hk tn' _ heq
      left
      simp only [cellStates_eq, AutomataBuilder.TransitionProductSpecs.insertStates, hk,
        hstep'] at h
      exact h

/-- **The content of one insert, both directions.** -/
theorem mem_cellStates_insertStates_iff (m : MTSM) (tn tn' : Std.U16) (c v : Std.U32) :
    v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates
        (AutomataBuilder.TransitionProductSpecs.insertStates m tn c) tn' ↔
      v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn' ∨ (tn' = tn ∧ v = c) := by
  constructor
  · exact mem_cellStates_insertStates_cases m tn tn' c v
  · rintro (hv | ⟨htn, hvc⟩)
    · exact mem_cellStates_insertStates m tn' tn c v hv
    · rw [htn, hvc]
      exact mem_cellStates_insertStates_self m tn c

/-! ## §4 The loops: the write-table loop, the terms loop, and their product fold -/

/-- A write table whose entries are whitelisted satisfies `WritesWhitelisted`. -/
theorem writesWhitelisted_of_entries {m : MTSM} {pw : WriteMap}
    (h : ∀ p ∈ pw.entries,
      p.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m p.1) :
    AutomataBuilder.OutputPathGlue.WritesWhitelisted m pw := by
  intro tn v hv
  have hmem : (tn, v) ∈ pw.entries := mem_of_lookupBy eqU16 eqU16_true_iff tn hv
  exact h (tn, v) hmem

/-- **`loop0_loop0`**: every write of the remaining write table is whitelisted, and the states
already whitelisted stay so. -/
theorem content_build_global_state_path_remap_loop0_loop0 :
    ∀ (iter : WriteIter) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop0
        iter m)
      (fun m' =>
        (∀ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ iter.entries →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn) ∧
        (∀ (tn : Std.U16) (c : Std.U32),
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn)) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop0
  intros f hf iter m
  simp only
    [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  split
  · rename_i hnil
    simp [hnil]
  · rename_i es hd tl hsome
    simp only [hsome]
    obtain ⟨tn, cell⟩ := hd
    simp [AutomataBuilder.TransitionProductSpecs.insertStates_eq]
    refine Std.WP.dspec_mono
      (hf { entries := tl } (AutomataBuilder.TransitionProductSpecs.insertStates m tn cell)) ?_
    intro m' hm'
    obtain ⟨h1, h2⟩ := hm'
    constructor
    · intro tn' c hc
      rcases hc with ⟨htn, hc⟩ | hc'
      · rw [htn, hc]
        exact h2 tn cell (mem_cellStates_insertStates_self m tn cell)
      · exact h1 tn' c hc'
    · intro tn' c hc
      exact h2 tn' c (mem_cellStates_insertStates m tn' tn cell c hc)


/-- **`loop0_loop0`, nothing else**: a whitelisted state is either one the map already had or one
of the write table's entries.  (With `content_..._loop0_loop0` this pins the whitelist exactly.) -/
theorem content_build_global_state_path_remap_loop0_loop0_cases :
    ∀ (iter : WriteIter) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop0
        iter m)
      (fun m' => ∀ (tn : Std.U16) (c : Std.U32),
        c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn ∨
            (tn, c) ∈ iter.entries) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop0
  intros f hf iter m
  simp only
    [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  split
  · rename_i hnil
    simp [hnil]
  · rename_i es hd tl hsome
    simp only [hsome]
    obtain ⟨tn0, cell0⟩ := hd
    simp [AutomataBuilder.TransitionProductSpecs.insertStates_eq]
    refine Std.WP.dspec_mono (hf { entries := tl } _) ?_
    intro m' hm'
    intro tn c hc
    rcases hm' tn c hc with h1 | h1
    · rcases mem_cellStates_insertStates_cases m tn0 tn cell0 c h1 with h2 | ⟨heqt, heqc⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl ⟨heqt, heqc⟩)
    · exact Or.inr (Or.inr h1)

/-- The slice iterator's `next` on a non-exhausted iterator. -/
theorem sliceNext_eq_some {T : Type _} (it : core.slice.iter.Iter T)
    (h : it.i < it.slice.len) :
    core.slice.iter.IteratorSliceIter.next it =
      Result.ok (some it.slice[it.i], { slice := it.slice, i := it.i + 1 }) := by
  simp only [core.slice.iter.IteratorSliceIter.next]
  rw [dif_pos h]

/-- The slice iterator's `next` on an exhausted iterator. -/
theorem sliceNext_eq_none {T : Type _} (it : core.slice.iter.Iter T)
    (h : ¬ it.i < it.slice.len) :
    core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
  simp only [core.slice.iter.IteratorSliceIter.next]
  rw [dif_neg h]

/-- **`loop0_loop1`**: every state of the remaining terms of the product is whitelisted, and the
states already whitelisted stay so. -/
theorem content_build_global_state_path_remap_loop0_loop1 :
    ∀ (iter : core.slice.iter.Iter MTerm) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop1
        iter m)
      (fun m' =>
        (∀ p ∈ (remaining iter).map (fun t => t.state),
          p.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' p.1) ∧
        (∀ (tn : Std.U16) (c : Std.U32),
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn)) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop1
  intros f hf iter m
  by_cases hlt : iter.i < iter.slice.len
  · simp only [sliceNext_eq_some iter hlt]
    have hpos := remaining_length_pos iter hlt
    simp only [remaining_cons iter hlt]
    obtain ⟨pos, ⟨tape_no, cell⟩, opt, dbg⟩ : MTerm := iter.slice[iter.i]
    simp [AutomataBuilder.TransitionProductSpecs.insertStates_eq]
    refine Std.WP.dspec_mono
      (hf { slice := iter.slice, i := iter.i + 1 }
        (AutomataBuilder.TransitionProductSpecs.insertStates m tape_no cell)) ?_
    intro m' hm'
    obtain ⟨h1, h2⟩ := hm'
    have h1' : ∀ a ∈ remaining { slice := iter.slice, i := iter.i + 1 },
        a.state.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' a.state.1 := by
      intro a ha
      exact h1 a.state (List.mem_map.mpr ⟨a, ha, rfl⟩)
    exact ⟨h2 tape_no cell (mem_cellStates_insertStates_self m tape_no cell), h1',
      fun tn' c hc => h2 tn' c (mem_cellStates_insertStates m tn' tape_no cell c hc)⟩
  · simp only [sliceNext_eq_none iter hlt]
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hlt
    simp [hnil]

/-! ## §5 The product fold: every write table of the map is whitelisted -/


/-- `remaining` at the front of a slice is the slice's content. -/
theorem remaining_zero {T : Type _} (s : Slice T) :
    remaining ({ slice := s, i := 0#usize } : core.slice.iter.Iter T) = s.val := by
  simp [remaining]

/-- **`loop0_loop1`, nothing else**: a whitelisted state is one the map already had or one of the
terms' states. -/
theorem content_build_global_state_path_remap_loop0_loop1_cases :
    ∀ (iter : core.slice.iter.Iter MTerm) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop1
        iter m)
      (fun m' => ∀ (tn : Std.U16) (c : Std.U32),
        c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn ∨
            (tn, c) ∈ (remaining iter).map (fun t => t.state)) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0_loop1
  intros f hf iter m
  by_cases hlt : iter.i < iter.slice.len
  · simp only [sliceNext_eq_some iter hlt]
    have hpos := remaining_length_pos iter hlt
    simp [remaining_cons iter hlt, AutomataBuilder.TransitionProductSpecs.insertStates_eq, List.map_cons]
    refine Std.WP.dspec_mono (hf { slice := iter.slice, i := iter.i + 1 } _) ?_
    intro m' hm'
    intro tn c hc
    rcases hm' tn c hc with h1 | h1
    · rcases mem_cellStates_insertStates_cases m (iter.slice[iter.i]).state.1 tn
        (iter.slice[iter.i]).state.2 c h1 with h2 | ⟨heqt, heqc⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl (by rw [heqt, heqc]))
    · exact Or.inr (Or.inr (List.mem_map.mp h1))
  · simp only [sliceNext_eq_none iter hlt]
    have hnil : remaining iter = [] := remaining_eq_nil_of_ge hlt
    simp [hnil]

/-- `indexmap`'s `Iter::next` hands out the bindings of the map in order.

This was stated as a *residue* until session 96, on the belief that `FunsExternal.lean` keeps
`next` as an axiom.  It does not: session 39 *modelled* the adaptors (`Iter` is its remaining
binding list), so `next` is a plain `match` on `it.entries` and the statement below is `rfl` —
see `indexMapIterNextSpec`.  The `def` is kept so that the lemmas of this module can keep taking
the statement as an argument. -/
def IndexMapIterNextSpec : Prop :=
  ∀ (it : ProdIter) (es : List (MTP × WriteMap)),
    it.entries = es →
      ∃ it' : ProdIter,
        indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it =
          Result.ok ((match es with
            | [] => none
            | x :: _ => some x), it') ∧
        it'.entries = es.tail

/-- **`IndexMapIterNextSpec` is a theorem**, not a residue: `next` is `FunsExternal`'s model of
the adaptor (`match it.entries with | [] => none | p :: rest => some p`), so the iterator hands
out the head of the remaining binding list and keeps the tail. -/
theorem indexMapIterNextSpec : IndexMapIterNextSpec := by
  intro it es hentries
  cases es with
  | nil =>
    refine ⟨it, ?_, ?_⟩
    · unfold indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      rw [hentries]
    · rw [hentries]; rfl
  | cons x rest =>
    refine ⟨{ entries := rest }, ?_, ?_⟩
    · unfold indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      rw [hentries]
    · rfl

/-- `ProductWritesMap::iter` hands out the map's bindings. -/
theorem productWritesMap_iter_eq (pwm : PWM) :
    automata.product_writes_map.ProductWritesMap.iter pwm =
      Result.ok { entries := pwm.prod_to_state_map.prod_to_state_map.entries } := by
  simp [automata.product_writes_map.ProductWritesMap.iter,
    automata.product_writes_map.ProductToStateMap.iter, indexmap.map.IndexMap.iter]

/-- `Slice::iter` starts at the front. -/
theorem slice_iter_eq {T : Type _} (s : Slice T) :
    core.slice.Slice.iter s = Result.ok { slice := s, i := 0#usize } := rfl

/-- **`loop0`**: every write table of the remaining products is whitelisted, and the states
already whitelisted stay so. -/
theorem content_build_global_state_path_remap_loop0 (hnext : IndexMapIterNextSpec) :
    ∀ (iter : ProdIter) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0 iter m)
      (fun m' =>
        (∀ p ∈ iter.entries,
          ∀ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ p.2.entries →
            c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn) ∧
        (∀ (tn : Std.U16) (c : Std.U32),
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn)) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
  intros f hf iter m
  cases hentries : iter.entries with
  | nil =>
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter [] hentries
    simp [hnext_eq, hentries]
  | cons p ps =>
    obtain ⟨product, writes⟩ := p
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter ((product, writes) :: ps) hentries
    simp only [hnext_eq, Aeneas.Std.bind_ok]
    simp [productWritesMap_iter_eq, slice_iter_eq,
      AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq]
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop0 { entries := writes.entries } m) ?_
    intro m1 hm1
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop1
        { slice := product._terms.deref, i := 0 } m1) ?_
    intro m2 hm2
    refine Std.WP.dspec_mono (hf it' m2) ?_
    intro m' hm'
    obtain ⟨hm'1, hm'2⟩ := hm'
    refine ⟨?_, ?_, ?_⟩
    · intro tn c hc
      exact hm'2 tn c (hm2.2 tn c (hm1.1 tn c hc))
    · intro a b hab tn c hc
      exact hm'1 (a, b) (hit' ▸ hab) tn c hc
    · intro tn c hc
      exact hm'2 tn c (hm2.2 tn c (hm1.2 tn c hc))

/-- The states a product contributed to the whitelist: its write table's bindings and its input
terms. -/
def ProductStates (p : MTP × WriteMap) : List (Std.U16 × Std.U32) :=
  p.2.entries ++ p.1._terms.deref.val.map (fun t => t.state)

/-- **`loop0`, nothing else**: a whitelisted state comes from one of the products of the map. -/
theorem content_build_global_state_path_remap_loop0_cases (hnext : IndexMapIterNextSpec) :
    ∀ (iter : ProdIter) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0 iter m)
      (fun m' => ∀ (tn : Std.U16) (c : Std.U32),
        c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn ∨
            ∃ p ∈ iter.entries, (tn, c) ∈ ProductStates p) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
  intros f hf iter m
  cases hentries : iter.entries with
  | nil =>
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter [] hentries
    simp [hnext_eq, hentries]
  | cons p ps =>
    obtain ⟨product, writes⟩ := p
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter ((product, writes) :: ps) hentries
    simp only [hnext_eq, Aeneas.Std.bind_ok]
    simp [productWritesMap_iter_eq, slice_iter_eq,
      AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq]
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop0_cases { entries := writes.entries } m) ?_
    intro m1 hm1
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop1_cases
        { slice := product._terms.deref, i := 0 } m1) ?_
    intro m2 hm2
    refine Std.WP.dspec_mono (hf it' m2) ?_
    intro m' hm'
    intro tn c hc
    rcases hm' tn c hc with h1 | h1
    · rcases hm2 tn c h1 with h2 | h2
      · rcases hm1 tn c h2 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl (List.mem_append.mpr (Or.inl h3)))
      · obtain ⟨a, ha, hstate⟩ := List.mem_map.mp h2
        refine Or.inr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ?_, hstate⟩))))
        simpa [remaining] using ha
    · obtain ⟨q, hq, hqc⟩ := h1
      have hps : it'.entries = ps := by simpa using hit'
      exact Or.inr (Or.inr ⟨q.1, q.2, hps ▸ hq, hqc⟩)

/-- **`loop0`, at every product of the iteration: its input terms are whitelisted.**

This is the *forward* content statement at the product rather than at the map: `loop0` gives a
product's terms to `loop0_loop1` (`{ slice := product._terms.deref, i := 0 }`, whose `remaining`
is the term list itself, `remaining_zero`), which inserts them (`…_loop0_loop1`'s first conjunct);
and everything the iteration does afterwards only *adds* states (`…_loop0_loop0` and
`…_loop0_loop1`'s second conjunct), so a term inserted at one product's step stays whitelisted to
the end.  The second conjunct is the invariant `loop0` already carries (`loop0`'s own preservation
half), stated at the same time so that the induction goes through.

This is what `hsub_of_prelude` (`BuildTransitionsConsistencySpecs` §3b) reads as `hterms`: the
binding's `loop0` map holds the product's own states, and those are states of the phase's map. -/
theorem content_build_global_state_path_remap_loop0_terms (hnext : IndexMapIterNextSpec) :
    ∀ (iter : ProdIter) (m : MTSM), Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0 iter m)
      (fun m' =>
        (∀ p ∈ iter.entries, ∀ t ∈ p.1._terms.deref.val,
          t.state.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' t.state.1) ∧
        (∀ (tn : Std.U16) (c : Std.U32),
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m tn →
          c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates m' tn)) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
  intros f hf iter m
  cases hentries : iter.entries with
  | nil =>
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter [] hentries
    simp [hnext_eq, hentries]
  | cons p ps =>
    obtain ⟨product, writes⟩ := p
    obtain ⟨it', hnext_eq, hit'⟩ := hnext iter ((product, writes) :: ps) hentries
    simp only [hnext_eq, Aeneas.Std.bind_ok]
    simp [productWritesMap_iter_eq, slice_iter_eq,
      AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq]
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop0 { entries := writes.entries } m) ?_
    intro m1 hm1
    refine Std.WP.dspec_bind
      (content_build_global_state_path_remap_loop0_loop1
        { slice := product._terms.deref, i := 0 } m1) ?_
    intro m2 hm2
    refine Std.WP.dspec_mono (hf it' m2) ?_
    intro m' hm'
    obtain ⟨hm'1, hm'2⟩ := hm'
    have hps : it'.entries = ps := by simpa using hit'
    have hrem : remaining (T := MTerm) { slice := product._terms.deref, i := 0 } =
        product._terms.deref.val := remaining_zero _
    -- `simp` has already split the head product off `(product, writes) :: ps`
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hmem : t.state ∈ (List.map (fun t : MTerm => t.state)
          (remaining (T := MTerm) { slice := product._terms.deref, i := 0 })) := by
        rw [hrem]
        exact List.mem_map.mpr ⟨t, ht, rfl⟩
      exact hm'2 t.state.1 t.state.2 (hm2.1 t.state hmem)
    · intro q w hq t ht
      exact hm'1 (q, w) (hps ▸ hq) t ht
    · intro tn c hc
      exact hm'2 tn c (hm2.2 tn c (hm1.2 tn c hc))

/-! ## §6 The phase of `build_global_state_path_remap` up to `get_tape_nos` -/

/-- `MultiTapeStatesMap::new` is the empty states map. -/
theorem new_eq :
    automata.tape_overlaps.MultiTapeStatesMap.new =
      Result.ok AutomataBuilder.TransitionProductSpecs.emptyStates := by
  simp [automata.tape_overlaps.MultiTapeStatesMap.new,
    alloc.collections.btree.map.BTreeMapKVGlobal.new,
    AutomataBuilder.TransitionProductSpecs.emptyStates, Aeneas.Std.bind_ok]

/-- **The whitelist's content.**  `build_global_state_path_remap` fills the states map with the
products' input and output terms before it generates the paths, so *every* write table it holds
is whitelisted — which is `href`'s `WritesWhitelisted` hypothesis (`OutputPathGlue` §8). -/
theorem writesWhitelisted_build_global_state_path_remap (hnext : IndexMapIterNextSpec)
    (pwm : PWM) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm => ∀ p ∈ pwm.prod_to_state_map.prod_to_state_map.entries,
        AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm p.2) := by
  simp only [new_eq, productWritesMap_iter_eq, Aeneas.Std.bind_ok]
  refine Std.WP.dspec_mono
    (content_build_global_state_path_remap_loop0 hnext
      { entries := pwm.prod_to_state_map.prod_to_state_map.entries }
      AutomataBuilder.TransitionProductSpecs.emptyStates) ?_
  intro m' hm'
  obtain ⟨h1, h2⟩ := hm'
  intro p hp
  exact writesWhitelisted_of_entries (fun q hq => h1 p hp q.1 q.2 hq)

/-- **A product's own terms are whitelisted in the phase's map.**  The *forward* half of §5 at the
phase: `loop0` gives every product of the write map to `loop0_loop1`, which inserts its terms
(`content_build_global_state_path_remap_loop0_terms`), so at a product's own tapes the phase's
state map holds the product's own cell states.  This is `hterms` of
`BuildTransitionsConsistencySpecs.hsub_of_prelude` — the only input left there besides the prelude's
call equations.

The membership `hmem` is the provenance half of the caller's own
`ProductWritesMap::get pwm P = ok (some pw)`: `ProductWritesSpecs.mem_entries_of_get` turns that
into `∃ k, (k, pw) ∈ entries` — the *stored* key, which agrees with `P` up to the map's own key
comparison (`mtp_eq_total`) rather than syntactically.  The statement therefore takes the head
of the iteration at `P` itself, which is the form in which the iterated product is named
(`WritesBound`, `CompileTapesRefinement`). -/
theorem termsWhitelisted_build_global_state_path_remap (hnext : IndexMapIterNextSpec)
    (pwm : PWM) {P : MTP} {pw : WriteMap}
    (hmem : (P, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm => ∀ t ∈ P._terms.val,
        t.state.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm t.state.1) := by
  simp only [new_eq, productWritesMap_iter_eq, Aeneas.Std.bind_ok]
  refine Std.WP.dspec_mono
    (content_build_global_state_path_remap_loop0_terms hnext
      { entries := pwm.prod_to_state_map.prod_to_state_map.entries }
      AutomataBuilder.TransitionProductSpecs.emptyStates) ?_
  intro m' hm' t ht
  have ht' : t ∈ P._terms.deref.val := by
    simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using ht
  exact hm'.1 (P, pw) hmem t ht'

/-- **The product's terms are whitelisted from a *compared* binding.**  `termsWhitelisted_…`
above asks for `(P, pw)` to be a binding of the write map's `indexmap`; a caller holding only the
code's own lookup (`ProductWritesMap::get pwm P = ok (some pw)`) has the *stored* key `k` instead
(`ProductWritesSpecs.mem_entries_of_get_true`), which agrees with `P` up to the map's key
comparison (`mtp_eq_total` unfolds to statewise equality of the terms,
`ProductWritesSpecs.blanket_equivalent_true`).  Since the whitelist only looks at `t.state`, the
fact transports from `k`'s terms to `P`'s. -/
theorem termsWhitelisted_of_entries_eq (hnext : IndexMapIterNextSpec) (pwm : PWM)
    {P k : MTP} {pw : WriteMap}
    (hmem : (k, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries)
    (heqv : P._terms.val.map (fun t => t.state) = k._terms.val.map (fun t => t.state)) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm => ∀ t ∈ P._terms.val,
        t.state.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm t.state.1) := by
  refine Std.WP.dspec_mono
    (termsWhitelisted_build_global_state_path_remap hnext pwm hmem) ?_
  intro m' hm' t ht
  obtain ⟨b, hb, hstate⟩ :=
    AutomataBuilder.ProductWritesSpecs.exists_state_eq_of_map_eq (fun t : MTerm => t.state)
      heqv t ht
  rw [hstate]
  exact hm' b hb

/-- **The whitelist's content, both directions.**  Every state the remap is built from comes from
the products of the write map — so a whitelisted state is a *genuine product state* (not
`HALT_STATE`/`VOID_STATE`), which is what the output path's `hHg`/`hVg` need. -/
theorem productStates_build_global_state_path_remap (hnext : IndexMapIterNextSpec)
    (pwm : PWM) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm => ∀ (tn : Std.U16) (c : Std.U32),
        c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm tn →
          ∃ p ∈ pwm.prod_to_state_map.prod_to_state_map.entries, (tn, c) ∈ ProductStates p) := by
  simp only [new_eq, productWritesMap_iter_eq, Aeneas.Std.bind_ok]
  refine Std.WP.dspec_mono
    (content_build_global_state_path_remap_loop0_cases hnext
      { entries := pwm.prod_to_state_map.prod_to_state_map.entries }
      AutomataBuilder.TransitionProductSpecs.emptyStates) ?_
  intro m' hm'
  intro tn c hc
  rcases hm' tn c hc with h1 | h1
  · simp [cellStates_eq, AutomataBuilder.TransitionProductSpecs.emptyStates, lookupBy] at h1
  · exact h1


/-! ## §7 The output path is neither `HALT` nor `VOID`

`href_of_genList_closed` (`RemapInvariants` §16) takes the output path's two exclusions as
hypotheses `hH`/`hV` (`HaltB`/`VoidB` of the *reassigned* path are `false`).  §6's two phase
theorems reduce them to one statement about the *input*:

* every state of a `genList` path is whitelisted — `GenPathFrom` carries the conjunct
  `s.tape_cell_state ∈ cellStates mtsm s.tape_no` at every step (`cellStates_of_genList`);
* the reassignment keeps a state whitelisted (`OutputPathGlue.mem_cellStates_reassignState`):
  either the tape is a key of the write map (`WritesWhitelisted`) or the state is unchanged;
* a whitelisted state is one of the products' states
  (`productStates_build_global_state_path_remap`, session 24), so the remaining statement is
  about the automata, not about the code (`ProductStatesNe`).

`WritesBound` (`CompileTapesRefinement`, next to `WritesOk`) is what lets a *specific* write map
— the combo's `pw`, and not just a binding of the map — use the phase's content statement:
`ProductWritesSpecs.mem_entries_of_get` turns the caller's `ProductWritesMap::get` into it. -/

abbrev MPV := alloc.vec.Vec MTState
abbrev MPaths := alloc.vec.Vec MPV

open AutomataBuilder.BuildRemapStatePathsSpecs (cellStates genList)

/-- **The one semantic hypothesis of the output path.**  A product's written states (its
`ProductStates`: the write table's bindings and the input terms' states) are no `HALT_STATE` and
no `VOID_STATE`.  Both sentinels are produced by the rule generator for whole transitions
(`HALT_STATE.val = 1`, `VOID_STATE.val = 0`), never by a tape's write table — but this is a
property of the automata the compiler is handed, so it is stated, not proved. -/
def ProductStatesNe (pwm : PWM) : Prop :=
  ∀ p ∈ pwm.prod_to_state_map.prod_to_state_map.entries,
    ∀ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ ProductStates p →
      c ≠ automata.rule_generator.HALT_STATE ∧
        c ≠ automata.rule_generator.VOID_STATE

/-! ### The states of a generated path are whitelisted -/

/-- `GenPathFrom`'s walk keeps the cell state of every state it consumes inside `cellStates`. -/
theorem cellStates_of_genPathFrom {mtsm : MTSM}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} :
    ∀ (tns : List Std.U16) (pfx rest : List MTState),
      AutomataBuilder.GenListPaths.GenPathFrom mtsm overlaps ast tns pfx rest →
      (∀ s ∈ pfx, s.tape_cell_state ∈ cellStates mtsm s.tape_no) →
      ∀ s ∈ rest, s.tape_cell_state ∈ cellStates mtsm s.tape_no := by
  intro tns
  induction tns with
  | nil =>
    intro pfx rest h _ s hs
    have hrest : rest = [] := h
    subst hrest
    exact absurd hs List.not_mem_nil
  | cons tn tns ih =>
    intro pfx rest h hpfx
    cases rest with
    | nil =>
      exact absurd h (AutomataBuilder.GenListPaths.GenPathFrom.nil_left _ _ _ tn tns pfx)
    | cons s' rest' =>
      obtain ⟨h1, h2, -, h4⟩ := h
      have hnext : ∀ x ∈ pfx ++ [s'], x.tape_cell_state ∈ cellStates mtsm x.tape_no := by
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hpfx x hx'
        · simp only [List.mem_singleton] at hx'
          subst hx'
          rw [h1]
          exact h2
      have htail := ih (pfx ++ [s']) rest' h4 hnext
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · rw [h1]
        exact h2
      · exact htail s hs'

/-- **Every state of a generated path is whitelisted for its own tape.** -/
theorem cellStates_of_genList {mtsm : MTSM}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {tns : List Std.U16}
    {l : List MTState} (hl : l ∈ genList mtsm overlaps ast tns []) :
    ∀ s ∈ l, s.tape_cell_state ∈ cellStates mtsm s.tape_no := by
  obtain ⟨rest, hrest, hl'⟩ :=
    (AutomataBuilder.GenListPaths.mem_genList_iff mtsm overlaps ast tns []).mp hl
  have hlr : l = rest := by simpa using hl'
  rw [hlr]
  refine cellStates_of_genPathFrom tns [] rest hrest ?_
  intro s hs
  exact absurd hs List.not_mem_nil

/-! ### The two exclusions -/

/-- **The reassigned path is not a halt path**, once its states are whitelisted. -/
theorem haltB_reassignedPath {mtsm : MTSM} {pw : WriteMap}
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) {sp : Slice MTState}
    (hsp : ∀ s ∈ sp.val, s.tape_cell_state ∈ cellStates mtsm s.tape_no)
    (hne : ∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
      c ≠ automata.rule_generator.HALT_STATE) :
    AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false := by
  have hval : (alloc.vec.Vec.deref
      (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)).val =
      sp.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw) := by
    simp only [AutomataBuilder.RemapCodeGlue.deref_val,
      AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val]
  simp only [AutomataBuilder.ComboLeafSpecs.HaltB]
  rw [hval, List.any_eq_false]
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have hmem :=
    AutomataBuilder.OutputPathGlue.mem_cellStates_reassignState hw s rfl (hsp s hs)
  simp only [decide_eq_true_eq]
  exact hne s.tape_no _ hmem

/-- **The reassigned path is not a void path**, once its states are whitelisted.  Unlike the halt
case this needs the path to be non-empty: `VoidB` is *all* states void, so the empty path is
vacuously void (`genList` paths have one state per tape, so `tns ≠ []` gives this). -/
theorem voidB_reassignedPath {mtsm : MTSM} {pw : WriteMap}
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) {sp : Slice MTState}
    (hsp : ∀ s ∈ sp.val, s.tape_cell_state ∈ cellStates mtsm s.tape_no)
    (hne : ∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
      c ≠ automata.rule_generator.VOID_STATE) (hnil : sp.val ≠ []) :
    AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false := by
  have hval : (alloc.vec.Vec.deref
      (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)).val =
      sp.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw) := by
    simp only [AutomataBuilder.RemapCodeGlue.deref_val,
      AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val]
  simp only [AutomataBuilder.ComboLeafSpecs.VoidB]
  rw [hval, List.all_eq_false]
  cases hspv : sp.val with
  | nil => exact absurd hspv hnil
  | cons a t =>
    refine ⟨AutomataBuilder.ComboLeafSpecs.reassignState pw a, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩
    · have hmem :=
        AutomataBuilder.OutputPathGlue.mem_cellStates_reassignState hw a rfl
          (hsp a (by rw [hspv]; exact List.mem_cons_self))
      simp only [decide_eq_true_eq]
      exact hne a.tape_no _ hmem

/-! ### The whitelisted states are no `HALT`/`VOID` states -/

/-- The phase's states are not `HALT_STATE`/`VOID_STATE`, from the products' own states. -/
theorem cellStates_ne_halt_void_build_global_state_path_remap
    (hnext : IndexMapIterNextSpec) (pwm : PWM) (hne : ProductStatesNe pwm) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        (∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
          c ≠ automata.rule_generator.HALT_STATE) ∧
        (∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
          c ≠ automata.rule_generator.VOID_STATE)) := by
  refine Std.WP.dspec_mono (productStates_build_global_state_path_remap hnext pwm) ?_
  intro mtsm hm
  constructor
  · intro tn c hc
    obtain ⟨p, hp, hpc⟩ := hm tn c hc
    exact (hne p hp tn c hpc).1
  · intro tn c hc
    obtain ⟨p, hp, hpc⟩ := hm tn c hc
    exact (hne p hp tn c hpc).2

/-- A `WritesBound` write table is whitelisted by the phase's states map. -/
theorem writesWhitelisted_of_bound (hnext : IndexMapIterNextSpec) (pwm : PWM)
    (pw : WriteMap) (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm => AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) := by
  obtain ⟨k, hk⟩ := hb
  refine Std.WP.dspec_mono (writesWhitelisted_build_global_state_path_remap hnext pwm) ?_
  intro mtsm hm
  exact hm (k, pw) hk

/-- **`href`'s three output-path inputs, from the phase.**  After
`build_global_state_path_remap`: the combo's write table `pw` is whitelisted, and the reassigned
output path — any `genList` path of the binding, reassigned through `pw` — is neither a halt nor a
void path.  What `href_of_genList_closed` still asks for is the overlap side
(`StatesClosed`/`OverlapClosed`). -/
theorem outputPath_build_global_state_path_remap (hnext : IndexMapIterNextSpec) (pwm : PWM)
    (pw : WriteMap) (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : ProductStatesNe pwm) (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ []) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw ∧
        (∀ (sp : MPaths), sp.val.map (fun x => x.val) =
            genList mtsm overlaps ast tns [] →
          ∀ sp0 ∈ sp.val,
            AutomataBuilder.ComboLeafSpecs.HaltB
              (alloc.vec.Vec.deref
                (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) =
                false ∧
            AutomataBuilder.ComboLeafSpecs.VoidB
              (alloc.vec.Vec.deref
                (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) =
                false)) := by
  refine Std.WP.dspec_mono
    (Std.WP.dspec_and (writesWhitelisted_of_bound hnext pwm pw hb)
      (cellStates_ne_halt_void_build_global_state_path_remap hnext pwm hne)) ?_
  intro mtsm ⟨hw, hnh, hnv⟩
  refine ⟨hw, fun sp hsp sp0 hsp0 => ?_⟩
  have hsp0' : sp0.val ∈ genList mtsm overlaps ast tns [] := by
    rw [← hsp]
    exact List.mem_map.mpr ⟨sp0, hsp0, rfl⟩
  have hstates := cellStates_of_genList hsp0'
  have hd : (alloc.vec.Vec.deref sp0).val = sp0.val :=
    AutomataBuilder.RemapCodeGlue.deref_val sp0
  have hstates' : ∀ s ∈ (alloc.vec.Vec.deref sp0).val, s.tape_cell_state ∈
      cellStates mtsm s.tape_no := by
    intro s hs
    rw [hd] at hs
    exact hstates s hs
  -- `VoidB` needs the path to be non-empty, and a generated path has one state per tape.
  have hlen := AutomataBuilder.GenListPaths.genList_length_eq mtsm overlaps ast tns []
    (l := sp0.val) hsp0'
  have hnil : sp0.val ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp only [List.length_nil] at hlen
    exact htns (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  exact ⟨haltB_reassignedPath hw hstates' hnh,
    voidB_reassignedPath hw hstates' hnv (by rw [hd]; exact hnil)⟩


/-! ## §8 `href`, end to end: only the overlap side is left open

`href_of_genList_closed` (`RemapInvariants` §16) needs five things of the output path: the
whitelist (`WritesWhitelisted`), the two closures of `allowed` (`StatesClosed`, `OverlapClosed`),
and the two sentinel exclusions (`HaltB`/`VoidB` false).  §6–§7 supply all of them but the
overlap side, from `WritesBound` (`WritesBound`) and the phase's own value.  This section
composes the two so that the per-combo instance (`CompileTapesComboMatch` §4d′) has a single
statement to consume — `href` for every generated path, after `build_global_state_path_remap`. -/

/-- **`href` after the phase.**  For every path list the phase's states enumeration can produce,
the reassigned output path has an id in the remap — given the container-level overlap closure and
the input-side hypotheses of §7. -/
theorem href_of_build_global_state_path_remap (hnext : IndexMapIterNextSpec) (pwm : PWM)
    (pw : WriteMap) (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : ProductStatesNe pwm) (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ [])
    (hst : AutomataBuilder.OutputPathGlue.StatesClosed ast pw)
    (hov : AutomataBuilder.OutputPathGlue.OverlapClosed overlaps pw)
    (r : AutomataBuilder.RemapAbstraction.MP)
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        ∀ (sp : MPaths), sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [] →
          AutomataBuilder.RemapInvariants.Covers r sp.val →
          ∀ sp0 ∈ sp.val, ∃ u : Std.U32,
            AutomataBuilder.ComboLeafSpecs.remapRes r
              (alloc.vec.Vec.deref
                (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) =
                core.result.Result.Ok u ∧
            (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
              r.tape_state_path_remap.entries) := by
  refine Std.WP.dspec_mono
    (outputPath_build_global_state_path_remap hnext pwm pw hb hne overlaps ast tns htns) ?_
  intro mtsm ⟨hw, hsent⟩
  intro sp hsp hcov sp0 hsp0
  obtain ⟨hH, hV⟩ := hsent sp hsp sp0 hsp0
  exact AutomataBuilder.RemapInvariants.href_of_genList_closed hidx hcov mtsm overlaps ast tns
    hsp hw hst hov hsp0 hH hV


/-! ## §9 `StatesClosed`, reduced to the overlap container

`OutputPathGlue.StatesClosed ast pw` is stated about the *state set* `ast` that
`TapeOverlaps::get_states_for_tape` returns.  `GetStatesForTapeSpecs.get_states_for_tape_spec`
pins that set exactly (`x ∈ ast ↔ x.tape_no = tn ∧ x is a key of the overlap relation`), so the
statement has a container-level equivalent: **the overlap relation's keys are closed under the
products' writes**.  That is the form the overlap analysis (`build_overlaps_fsm`,
`insert_direct_overlap`, `apply_whitelist_loop*`) has to establish; those loops are not specified
yet. -/

abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global

/-- **`StatesClosed` from the overlap list.**  If every state that is a key of the overlap relation
stays a key after the reassignment, then `get_states_for_tape`'s set is closed. -/
theorem statesClosed_of_get_states_for_tape {overlaps : automata.tape_overlaps.TapeOverlaps}
    (tn : Std.U16) {ast : MTSSet} {pw : WriteMap}
    (hast : automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hkey : ∀ s : MTState, (∃ v : OffMap, (s, v) ∈ overlaps.overlaps.entries) →
      ∃ v' : OffMap,
        (AutomataBuilder.ComboLeafSpecs.reassignState pw s, v') ∈ overlaps.overlaps.entries) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw := by
  obtain ⟨s', hs', hmem⟩ :=
    AutomataBuilder.GetStatesForTapeSpecs.get_states_for_tape_spec overlaps tn
  have hasteq : ast = s' := by
    rw [hast] at hs'
    exact Result.ok_injective hs'
  intro s hs
  rw [hasteq] at hs ⊢
  rw [AutomataBuilder.BuildRemapStatePathsSpecs.memB_iff] at hs ⊢
  obtain ⟨htn, v, hv⟩ := (hmem s).mp hs
  obtain ⟨v', hv'⟩ := hkey s ⟨v, hv⟩
  exact (hmem _).mpr ⟨by rw [AutomataBuilder.OutputPathGlue.reassignState_tape_no, htn], v', hv'⟩

/-- **`href` with the overlap side in container form**: `StatesClosed` replaced by "the overlap
relation's keys are closed under the writes" (§9), so the only open inputs of `href` are that key
closure and `OutputPathGlue.OverlapClosed` (the offset-`0` slot closure). -/
theorem href_of_build_global_state_path_remap_keys (hnext : IndexMapIterNextSpec) (pwm : PWM)
    (pw : WriteMap) (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : ProductStatesNe pwm) (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ []) (tn : Std.U16)
    (hast : automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hkey : ∀ s : MTState, (∃ v : OffMap, (s, v) ∈ overlaps.overlaps.entries) →
      ∃ v' : OffMap,
        (AutomataBuilder.ComboLeafSpecs.reassignState pw s, v') ∈ overlaps.overlaps.entries)
    (hov : AutomataBuilder.OutputPathGlue.OverlapClosed overlaps pw)
    (r : AutomataBuilder.RemapAbstraction.MP)
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        ∀ (sp : MPaths), sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [] →
          AutomataBuilder.RemapInvariants.Covers r sp.val →
          ∀ sp0 ∈ sp.val, ∃ u : Std.U32,
            AutomataBuilder.ComboLeafSpecs.remapRes r
              (alloc.vec.Vec.deref
                (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) =
                core.result.Result.Ok u ∧
            (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
              r.tape_state_path_remap.entries) :=
  href_of_build_global_state_path_remap hnext pwm pw hb hne overlaps ast tns htns
    (statesClosed_of_get_states_for_tape tn hast hkey) hov r hidx


/-! ## §10 The keys of the overlap relation

The two container-level facts §9 left open are about `overlaps.overlaps.entries`, and both are
built out of **rows**: a state is a *key* of the overlap relation when it has one.  Every
`insert_direct_overlap` step grows the key set by at most its two arguments
(`TapeOverlapsSpecs.tapeOverlaps_touch_{absent,new_offset,present}` give the write-backs
exactly, as a `++ [(state, …)]` or a `set` at the state's own index).  This section is that
container layer, so the closure proof (`StatesClosed`'s key form, `OverlapClosed`) never has to
talk about `lookupBy` scans directly. -/

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global

/-- A state is a key of an overlap binding list when the scan finds a row for it. -/
noncomputable def KeysMem (es : List (MTState × OffMap)) (s : MTState) : Prop :=
  ∃ m : OffMap, lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s es = some m

/-- The same, on the container. -/
noncomputable def KeyMem (self : TO) (s : MTState) : Prop := KeysMem self.overlaps.entries s

/-- The key list of an overlap binding list. -/
def keysOf (es : List (MTState × OffMap)) : List MTState := es.map (fun p => p.1)

/-- `KeysMem` is membership in the key list (the scan finds *some* row whenever the key occurs). -/
theorem keysMem_iff_mem (es : List (MTState × OffMap)) (s : MTState) :
    KeysMem es s ↔ s ∈ keysOf es := by
  constructor
  · rintro ⟨m, hm⟩
    exact List.mem_map.mpr
      ⟨(s, m), mem_of_lookupBy _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s hm, rfl⟩
  · intro h
    unfold keysOf at h
    induction es with
    | nil => exact absurd h List.not_mem_nil
    | cons kv rest ih =>
      obtain ⟨k', v'⟩ := kv
      have h' : s = k' ∨ s ∈ rest.map (fun p => p.1) := by
        simpa only [List.map_cons, List.mem_cons] using h
      rcases h' with heq | h'
      · rw [heq]
        refine ⟨v', ?_⟩
        show (if AutomataBuilder.KeyEqSpecs.mtStateBEq k' k' then some v'
          else lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq k' rest) = some v'
        rw [if_pos ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k' k').mpr rfl)]
      · obtain ⟨m, hm⟩ := ih h'
        by_cases hc : AutomataBuilder.KeyEqSpecs.mtStateBEq k' s = true
        · refine ⟨v', ?_⟩
          show (if AutomataBuilder.KeyEqSpecs.mtStateBEq k' s then some v'
            else lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s rest) = some v'
          rw [if_pos hc]
        · refine ⟨m, ?_⟩
          show (if AutomataBuilder.KeyEqSpecs.mtStateBEq k' s then some v'
            else lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s rest) = some m
          rw [if_neg hc]
          exact hm

/-- Appending one row adds its key. -/
theorem keysMem_append_singleton (es : List (MTState × OffMap)) (k : MTState) (m : OffMap)
    (s : MTState) :
    KeysMem (es ++ [(k, m)]) s ↔ KeysMem es s ∨ s = k := by
  cases hl : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s es with
  | some m' =>
    have h1 : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s (es ++ [(k, m)]) = some m' :=
      lookupBy_append_of_some _ _ hl [(k, m)]
    exact ⟨fun _ => Or.inl ⟨m', hl⟩, fun _ => ⟨m', h1⟩⟩
  | none =>
    have h1 : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s (es ++ [(k, m)])
        = lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s [(k, m)] :=
      lookupBy_append_none _ _ hl [(k, m)]
    have h2 : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s [(k, m)]
        = (if AutomataBuilder.KeyEqSpecs.mtStateBEq k s = true then some m
            else (none : Option OffMap)) := rfl
    constructor
    · rintro ⟨m', hm'⟩
      rw [h1, h2] at hm'
      by_cases hc : AutomataBuilder.KeyEqSpecs.mtStateBEq k s = true
      · exact Or.inr ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k s).mp hc).symm
      · rw [if_neg hc] at hm'
        exact absurd hm' (by simp)
    · rintro (⟨m', hm'⟩ | heq)
      · rw [hl] at hm'
        exact absurd hm' (by simp)
      · refine ⟨m, ?_⟩
        rw [h1, h2, if_pos ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k s).mpr heq.symm)]

/-- Writing a new row over a key's own slot keeps the key set: the slot already had that key. -/
theorem keysMem_set (es : List (MTState × OffMap)) (k : MTState) (bm : OffMap) (i : Nat)
    (w : OffMap) (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq k es = some (bm, i))
    (s : MTState) :
    KeysMem (es.set i (k, w)) s ↔ KeysMem es s := by
  by_cases hs : s = k
  · rw [hs]
    exact ⟨fun _ =>
        ⟨bm, lookupBy_of_entryIndexBy_some _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k h⟩,
      fun _ => ⟨w, lookupBy_set_first_match _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k h w⟩⟩
  · have hother := lookupBy_set_other _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff k h s w hs
    exact ⟨fun hh => hh.elim fun m hm => ⟨m, hother ▸ hm⟩,
      fun hh => hh.elim fun m hm => ⟨m, hother.symm ▸ hm⟩⟩

/-! ### The three `touch` write-backs at the key level -/

/-- `touch` on an absent state: the write-back appends the state's row. -/
theorem keyMem_touchBack_absent (self : TO) (state : MTState) (offset : Std.I64) (bs : MTSSet)
    (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries = none)
    (s : MTState) :
    KeyMem (⟨{ entries := self.overlaps.entries ++
        [(state, ({ entries := [(offset, bs)] } : OffMap))] }⟩ : TO) s ↔
      KeyMem self s ∨ s = state :=
  keysMem_append_singleton self.overlaps.entries state _ s

/-- `touch` on a present state with an absent offset: the write-back replaces that state's row. -/
theorem keyMem_touchBack_new_offset (self : TO) (state : MTState) (offset : Std.I64) (bm : OffMap)
    (i : Nat) (bs : MTSSet)
    (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries
      = some (bm, i)) (s : MTState) :
    KeyMem (⟨(⟨self.overlaps.entries.set i (state,
        (⟨bm.entries ++ [(offset, bs)]⟩ : OffMap))⟩ : TOMap)⟩ : TO) s ↔ KeyMem self s :=
  keysMem_set self.overlaps.entries state bm i _ h s

/-- `touch` on a present slot: the write-back replaces that slot's set in place. -/
theorem keyMem_touchBack_present (self : TO) (state : MTState) (bm : OffMap) (i : Nat)
    (bs : MTSSet) (j : Nat)
    (h : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq state self.overlaps.entries
      = some (bm, i)) (bs' : MTSSet) (s : MTState) :
    KeyMem (⟨(⟨self.overlaps.entries.set i (state,
        (⟨bm.entries.set j (0#i64, bs')⟩ : OffMap))⟩ : TOMap)⟩ : TO) s ↔ KeyMem self s :=
  keysMem_set self.overlaps.entries state bm i _ h s

/-! ## §11 The `asts`-level remap facts, at the code's own `build_remap_states`

`BuildTransitionsStepFactsSpecs.comboOutputRemap_of_global` reduces the per-binding residue
`hout` to `WritesWhitelisted asts pw` plus three facts at the phase's map `asts`: the code's
`remap` accepts the write-reassigned output path, and neither `HaltB` nor `VoidB` fires there.
§7–§8 produce the two exclusions and the whitelist; what was missing is the *storage* half — that
the remap actually holds the output path, i.e. `RemapInvariants.Covers` of the paths the code
handed to `build_remap_states`.

This section composes the two code calls, so the remap is no longer a parameter with a bundle
hypothesis but the *output* of

    build_remap_states tns asts overlaps REMAP_COUNTER_START

— the call `build_global_state_path_remap` makes at `multi_tape_builder.rs:1582`.  `WF` and
`Covers` of it are read off the run: `RemapInvariants` §17 states the loop spec at `WF` plus the
size bound (no container-level counter hypothesis), §14 threads the generated paths'
non-emptiness/tape order, and §15 turns the resulting fold into `Covers`.  The inputs are

* the phase's call equation — for `WritesWhitelisted asts pw` and the two exclusions (§7–§8);
* `WritesBound pwm pw` and `ProductStatesNe pwm`, the same provenance §7 asks for;
* `RemapInvariants.new_tape_nos`: `new` fills the remap's `tape_nos` from `Vec::from`, which is
  modelled (session 97), so "the remap carries the tape numbers it was built with" is a *theorem*.
  It is also what makes the loop's `validTapeNo` side condition provable
  (`RemapInvariants.genList_validTapeNo`);
* the two size bounds on `genList`'s length — the caller's own `usize`/`u32` checks.

With this, `comboOutputRemap_of_global` is fed entirely by code facts and `hallowed` (session 97
replaced that last input at the top level: `hallowed` is false on compiling automata, and the
endpoints carry the code's `remap` equation instead — see
`BuildTransitionsStepFactsSpecs.comboOutputRemap_of_remap`).  The fifth
conjunct, `WF r` (session 94), is the same loop run's first half — it is what the two top-level
theorems used to take as `hwr`, so `WF` of the code's own remap is a theorem as well.
-/
/-- A `genList` path is no halt path, if the map's states are no `HALT_STATE`. -/
theorem haltB_genList_of_ne {mtsm : MTSM} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {tns : List Std.U16}
    (hne : ∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
      c ≠ automata.rule_generator.HALT_STATE)
    {v : MPV} (hv : v.val ∈ genList mtsm overlaps ast tns []) :
    AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false := by
  simp only [AutomataBuilder.ComboLeafSpecs.HaltB, AutomataBuilder.RemapCodeGlue.deref_val,
    List.any_eq_false]
  intro s hs
  simp only [decide_eq_true_eq]
  exact hne s.tape_no s.tape_cell_state (cellStates_of_genList hv s hs)

/-- A `genList` path of a non-empty tape list is no void path, if the map's states are no
`VOID_STATE` (the non-emptiness is what `VoidB`'s `all` needs). -/
theorem voidB_genList_of_ne {mtsm : MTSM} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {tns : List Std.U16} (htns : tns ≠ [])
    (hne : ∀ (tn : Std.U16) (c : Std.U32), c ∈ cellStates mtsm tn →
      c ≠ automata.rule_generator.VOID_STATE)
    {v : MPV} (hv : v.val ∈ genList mtsm overlaps ast tns []) :
    AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false := by
  have hlen := AutomataBuilder.GenListPaths.genList_length_eq mtsm overlaps ast tns [] hv
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hnil : v.val ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp only [List.length_nil] at hlen
    exact htns (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil v.val hnil
  simp only [AutomataBuilder.ComboLeafSpecs.VoidB, AutomataBuilder.RemapCodeGlue.deref_val,
    List.all_eq_false]
  refine ⟨s, hs, ?_⟩
  simp only [decide_eq_true_eq]
  intro hc
  exact hne s.tape_no s.tape_cell_state (cellStates_of_genList hv s hs) hc

theorem remapFacts_of_remap_states (hnext : IndexMapIterNextSpec) (pwm : PWM)
    (pw : WriteMap)
    (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw) (hne : ProductStatesNe pwm)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet) (tns : Slice Std.U16)
    (htns : tns.val ≠ [])
    (hast : ∀ tn : Std.U16, tns.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    {asts : MTSM}
    (hphase : (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
                  let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
                  automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
                    iter mtsm) = Result.ok asts)
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    (hrr : automata.multi_tape_builder.MultiTapeBuilder.build_remap_states tns asts overlaps
      automata.multi_tape_builder.REMAP_COUNTER_START = Result.ok r)
    (hlen : (genList asts overlaps ast tns.val []).length ≤ Std.Usize.max)
    (hbound : (genList asts overlaps ast tns.val []).length + 2 ≤ Std.U32.max) :
    AutomataBuilder.OutputPathGlue.WritesWhitelisted asts pw ∧
    (∀ v : MPV, v.val ∈ genList asts overlaps ast tns.val [] →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false) ∧
    (∀ v : MPV, v.val ∈ genList asts overlaps ast tns.val [] →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false) ∧
    (∀ v : MPV, v.val ∈ genList asts overlaps ast tns.val [] →
      ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok u) ∧
    AutomataBuilder.RemapInvariants.WF r := by
  -- the phase's postcondition, at the call equation
  have hpost := (Std.WP.dspec_ok asts).mp
    (hphase ▸ outputPath_build_global_state_path_remap hnext pwm pw hb hne overlaps ast tns.val
      htns)
  obtain ⟨hw, -⟩ := hpost
  -- the phase's sentinels: no state of the map is `HALT`/`VOID`
  obtain ⟨hneH, hneV⟩ := (Std.WP.dspec_ok asts).mp
    (hphase ▸ cellStates_ne_halt_void_build_global_state_path_remap hnext pwm hne)
  -- the build call's own parts
  obtain ⟨remap, sp, iter, hnew, hpaths, hval, hloop⟩ :=
    AutomataBuilder.RemapInvariants.build_remap_states_eq_parts tns asts overlaps
      automata.multi_tape_builder.REMAP_COUNTER_START hrr
  obtain ⟨hwfnew, hempty⟩ :=
    AutomataBuilder.RemapInvariants.wf_new tns automata.multi_tape_builder.REMAP_COUNTER_START
      (by simp [automata.multi_tape_builder.REMAP_COUNTER_START]) hnew
  -- the enumerated paths
  have hsp : sp.val.map (fun x => x.val) = genList asts overlaps ast tns.val [] :=
    (Std.WP.dspec_ok sp).mp (hpaths ▸
      AutomataBuilder.BuildRemapStatePathsSpecs.build_remap_state_paths_dspec tns asts overlaps ast
        hast hlen)
  -- the loop's run: `WF` and `Covers`, at the size bound
  have hsp_len : sp.val.length = (genList asts overlaps ast tns.val []).length := by
    have h2 : (sp.val.map (fun x => x.val)).length = sp.val.length := by rw [List.length_map]
    rw [hsp] at h2
    omega
  have hbound₀ : remap.tape_state_path_remap.entries.length + iter.val.length + 2 ≤ Std.U32.max := by
    rw [hval, hempty, List.length_nil, Nat.zero_add, hsp_len]
    exact hbound
  have hvalid : ∀ path ∈ iter.val, ∀ s ∈ path.val,
      AutomataBuilder.InsertOverlapPathSpecs.validTapeNo remap.tape_nos s = true := by
    intro path hpath s hs
    rw [hval] at hpath
    have hpv : path.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hpath
    rw [hsp] at hpv
    have hrv : remap.tape_nos.val = tns.val :=
      AutomataBuilder.RemapInvariants.new_tape_nos tns
        automata.multi_tape_builder.REMAP_COUNTER_START hnew
    exact AutomataBuilder.RemapInvariants.genList_validTapeNo asts overlaps ast remap.tape_nos
      (hrv ▸ hpv) s hs
  have hnonempty : ∀ p ∈ iter.val, p.val ≠ [] := by
    intro p hp
    rw [hval] at hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hp
    rw [hsp] at hpv
    have hlen' := AutomataBuilder.GenListPaths.genList_length_eq asts overlaps ast tns.val [] hpv
    simp only [List.length_nil, Nat.zero_add] at hlen'
    intro h
    exact htns (List.eq_nil_of_length_eq_zero (by rw [← hlen', h]; rfl))
  have htape : ∀ p ∈ iter.val, p.val.map (fun s => s.tape_no) = remap.tape_nos.val := by
    intro p hp
    rw [hval] at hp
    have hpv : p.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hp
    rw [hsp] at hpv
    have hrv : remap.tape_nos.val = tns.val :=
      AutomataBuilder.RemapInvariants.new_tape_nos tns
        automata.multi_tape_builder.REMAP_COUNTER_START hnew
    rw [AutomataBuilder.GenListPaths.genList_tape_no_eq asts overlaps ast tns.val [] hpv]
    simp only [List.map_nil, List.nil_append, hrv]
  have hdspec := AutomataBuilder.RemapInvariants.wf_covers_build_remap_states_loop_bounded
    iter remap hwfnew hvalid hnonempty htape hbound₀
  obtain ⟨hwfr, hcov⟩ := (Std.WP.dspec_ok r).mp (hloop ▸ hdspec)
  have hidx : AutomataBuilder.RemapAbstraction.Indexed r := hwfr.toRemapLinked.toIndexed
  have hcov' : AutomataBuilder.RemapInvariants.Covers r sp.val := by
    rw [← hval]; exact hcov
  -- the plain paths: no halt/void (`ProductStatesNe` + the map's own content), and `remap` answers
  -- their stored id (`Covers` + `Indexed`)
  have hhalt : ∀ v : MPV, v.val ∈ genList asts overlaps ast tns.val [] →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false :=
    fun v hv => haltB_genList_of_ne (fun tn c hc => hneH tn c hc) hv
  have hvoid : ∀ v : MPV, v.val ∈ genList asts overlaps ast tns.val [] →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false :=
    fun v hv => voidB_genList_of_ne htns (fun tn c hc => hneV tn c hc) hv
  refine ⟨hw, hhalt, hvoid, (fun v hv => ?_), hwfr⟩
  obtain ⟨sp0, hsp0, hsp0v⟩ := AutomataBuilder.RemapInvariants.exists_mem_of_mem_map hsp hv
  have hgen : sp0.val ∈ genList asts overlaps ast tns.val [] := by
    have hmem : sp0.val ∈ sp.val.map (fun x => x.val) := List.mem_map_of_mem hsp0
    rw [hsp] at hmem
    exact hmem
  obtain ⟨u, hu, -⟩ := AutomataBuilder.RemapInvariants.href_of_covers hidx hcov' hsp0
    (hhalt sp0 hgen) (hvoid sp0 hgen)
  refine ⟨u, ?_⟩
  rw [show alloc.vec.Vec.deref v = alloc.vec.Vec.deref sp0
    from Slice.ext _ _ (by rw [AutomataBuilder.RemapCodeGlue.deref_val,
      AutomataBuilder.RemapCodeGlue.deref_val, hsp0v])]
  exact hu

end AutomataBuilder.WhitelistContentSpecs

