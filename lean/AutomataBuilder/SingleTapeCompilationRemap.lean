/-
The state-path remap, and the translation of a compiled `MultiTapeTransition` into
the abstract single-tape rule `SRule`.

`compile_tapes` does not emit the state paths themselves: it stores them in
`MultiTapeStatePathRemap::state_paths` and refers to them by their `CellState` id
(`remap` / `rev_lookup`, a `HashMap<StatePath, CellState>` plus a
`Vec<StatePath>`). The proof development works with the paths, so it needs the
translation `MultiTapeTransition -> SRule` and the round trip
`rev_lookup (remap path) = path`.

Everything here is proved, `sorry`-free, and Lean-core only:

* `§1` the remap as a `List StatePath` (id = index + 1, `0` = `VOID`), with
  `revLookup`, `remap` and the round trip;
* `§2` the field layout of a compiled transition (`MultiTapeTerm`/`MultiTapeState`),
  the translation `toSRule`, and the theorem that it is exactly `ruleFor` — i.e. the
  rule that §4 of `SingleTapeCompilation` reasons about.

`AutomataBuilder.CompileTapesBridge` connects the *generated* rust structures
(`automata.multi_tape_transition.MultiTapeTransition`) to `Transition` below.
-/

import AutomataBuilder.SingleTapeCompilation

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 The state path remap -/

/-- `Vec::get` / slice indexing, as a recursive function (so that the index
arithmetic is by `refl`/`simp` rather than core-API dependent). -/
def getAt : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => getAt as i

@[simp] theorem getAt_nil (i : Nat) : getAt ([] : List α) i = none := by
  cases i <;> rfl

@[simp] theorem getAt_zero (a : α) (as : List α) : getAt (a :: as) 0 = some a := rfl

@[simp] theorem getAt_succ (a : α) (as : List α) (i : Nat) :
    getAt (a :: as) (i + 1) = getAt as i := rfl

/-- The rust `MultiTapeStatePathRemap`: the `state_paths` vector, indexed by the
`CellState` id that `remap` assigned minus one (`0` is `VOID`). -/
abbrev Remap := List StatePath

/-- `rev_lookup`: the state path with the given id. -/
def revLookup (r : Remap) (c : CellState) : Option StatePath := getAt r (c - 1)

/-- The index of a state path in the `state_paths` vector, if present (the body of
`remap`: the linear scan of the rust code, here over a list). -/
def findIdx (p : StatePath) : List StatePath → Option Nat
  | [] => none
  | q :: qs => if q = p then some 0 else (findIdx p qs).map (· + 1)

/-- `remap`: the id of a state path, if it was stored (`0`/`VOID` otherwise). -/
def remap (r : Remap) (p : StatePath) : Option CellState := (findIdx p r).map (· + 1)

/-- The id `remap` assigns, defaulting to `VOID` (`0`) like the rust code. -/
def idOf (r : Remap) (p : StatePath) : CellState := (remap r p).getD 0

/-- A successful scan finds the path it scans for. -/
theorem getAt_findIdx {p : StatePath} :
    ∀ {ps : List StatePath} {i : Nat}, findIdx p ps = some i → getAt ps i = some p := by
  intro ps
  induction ps with
  | nil => intro i h; simp [findIdx] at h
  | cons q qs ih =>
    intro i h
    simp only [findIdx] at h
    by_cases hq : q = p
    · simp only [if_pos hq] at h
      obtain rfl := Option.some.inj h
      subst hq
      rfl
    · simp only [if_neg hq] at h
      cases hf : findIdx p qs with
      | none => rw [hf] at h; simp at h
      | some j =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hf

/-- **The remap round trip**: the id that `remap` assigns to a path resolves back
to that path (`rev_lookup (remap path) = path`). -/
theorem revLookup_remap {r : Remap} {p : StatePath} {c : CellState}
    (h : remap r p = some c) : revLookup r c = some p := by
  simp only [remap] at h
  cases hf : findIdx p r with
  | none => rw [hf] at h; simp at h
  | some i =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only [revLookup, Nat.add_sub_cancel]
    exact getAt_findIdx hf

/-- **`remap` is injective on the paths it stores**: two paths with the same id are
equal (this is what makes the rule map keyed by state paths sound). -/
theorem remap_inj {r : Remap} {p q : StatePath} {c : CellState}
    (hp : remap r p = some c) (hq : remap r q = some c) : p = q := by
  have h1 := revLookup_remap hp
  have h2 := revLookup_remap hq
  rw [h1] at h2
  exact Option.some.inj h2

/-- The scan succeeds on every stored path. -/
theorem findIdx_isSome {p : StatePath} :
    ∀ {ps : List StatePath}, p ∈ ps → ∃ i, findIdx p ps = some i := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd h (by simp)
  | cons q qs ih =>
    intro h
    by_cases hq : q = p
    · exact ⟨0, by simp [findIdx, hq]⟩
    · obtain ⟨i, hi⟩ := ih (by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hq
        · exact h')
      exact ⟨i + 1, by simp [findIdx, hq, hi]⟩

/-- The id of a stored path resolves back to it (`rev_lookup ∘ remap = id` on the
paths that were remapped). -/
theorem revLookup_idOf {r : Remap} {p : StatePath} (h : p ∈ r) :
    revLookup r (idOf r p) = some p := by
  obtain ⟨i, hi⟩ := findIdx_isSome h
  have hc : remap r p = some (i + 1) := by simp [remap, hi]
  simp only [idOf, hc, Option.getD_some]
  exact revLookup_remap hc

/-! ## §2 Compiled transitions, and their translation to `SRule` -/

/-- The fields `build_transitions_for_product` writes into a compiled transition:
the input terms `(position, (tape_no, path_id))` (`MultiTapeTerm` holds a
`(U16, U32)` state) and the output path id (`MultiTapeState.tape_cell_state`). -/
structure Transition where
  terms : List (Pos × (TapeNo × CellState))
  output : CellState
deriving Repr

/-- Translate the input terms, resolving the path ids through the remap. -/
def toSTerms (r : Remap) : List (Pos × (TapeNo × CellState)) → Option (List STerm)
  | [] => some []
  | t :: ts =>
    match revLookup r t.2.2 with
    | some path => (toSTerms r ts).map (fun rest => { offset := t.1, path := path } :: rest)
    | none => none

/-- **`MultiTapeTransition -> SRule`** (`rev_lookup` of every term's state and of
the output state). This is the translation the implementation-level refinement has
to go through; it used to be missing (`rev_lookup` was an uninterpreted axiom). -/
def toSRule (r : Remap) (t : Transition) : Option SRule :=
  match toSTerms r t.terms with
  | some terms => (revLookup r t.output).map (fun out => { terms := terms, out := out })
  | none => none

/-- The transition the compiler builds for the product `P` and the assignment `a`
(one entry of the transitions map `build_transitions_for_product` fills). -/
def transitionOf (r : Remap) (tapes : TapeOrder) (P : MProduct) (a : Pos → StatePath) :
    Transition :=
  { terms := (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf r (a o)))),
    output := idOf r (applyWritesToPath tapes (a 0) P.writes) }

/-- Translating the terms of `transitionOf` gives the terms of the rule.  (`transitionOf`
lists **one term per offset**, which is what `_remap_position_state_paths` emits: one remapped
`Term` per enumerated state path of each offset.  The tape slot of such a term is `0`, since the
code's single-tape term carries no tape number — the path it names already holds every tape's
state.) -/
theorem toSTerms_transitionOf (r : Remap) (a : Pos → StatePath) :
    ∀ (terms : List Pos),
      (∀ o ∈ terms, revLookup r (idOf r (a o)) = some (a o)) →
      toSTerms r (terms.map (fun o => (o, ((0 : TapeNo), idOf r (a o))))) =
        some (terms.map (fun o => { offset := o, path := a o })) := by
  intro terms
  induction terms with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro h
    have ht : revLookup r (idOf r (a t)) = some (a t) := h t (by simp)
    have hts : ∀ u ∈ ts, revLookup r (idOf r (a u)) = some (a u) :=
      fun u hu => h u (by simp [hu])
    simp only [List.map_cons, toSTerms, ht, ih hts]
    rfl

/-- **The translation of the emitted transition is the rule of the product**: for
an assignment `a` whose paths are all stored in the remap, `toSRule` of the
transition built for `(P, a)` is exactly the rule `ruleFor` builds (and, when `a`
reads the encoded paths of `C`, the rule `compiledRule` of §4). -/
theorem toSRule_transitionOf (r : Remap) (tapes : TapeOrder) (P : MProduct)
    (a : Pos → StatePath)
    (hterms : ∀ o ∈ offsetsOf P, revLookup r (idOf r (a o)) = some (a o))
    (hout : revLookup r (idOf r (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes)) :
    toSRule r (transitionOf r tapes P a) =
      some { terms := ruleTermsOf P a,
             out := applyWritesToPath tapes (a 0) P.writes } := by
  simp only [toSRule, transitionOf, toSTerms_transitionOf r a (offsetsOf P) hterms, hout,
    Option.map_some, ruleTermsOf]

/-- Resolvability stated per product term implies it at every offset of the product. -/
theorem resolves_offsets_of_resolves_terms {r : Remap} {P : MProduct} {a : Pos → StatePath}
    (h : ∀ t ∈ P.terms, revLookup r (idOf r (a t.offset)) = some (a t.offset)) :
    ∀ o ∈ offsetsOf P, revLookup r (idOf r (a o)) = some (a o) := by
  intro o ho
  obtain ⟨t, ht, rfl⟩ := mem_offsetsOf.mp ho
  exact h t ht

/-- The translation is `compiledRule` whenever the assignment reads the encoded
paths of `C` at the product's offsets (and at offset `0`). -/
theorem toSRule_transitionOf_eq_compiledRule {tapes : TapeOrder} (hnodup : tapes.Nodup)
    (r : Remap) {P : MProduct} {a : Pos → StatePath} {C : MultiTapeConfig} {p : Pos}
    (htapes : ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hmatch : mtMatch C P p)
    (h0 : a 0 = encodePath tapes C p)
    (ha : ∀ o, o ∈ offsetsOf P → a o = encodePath tapes C (p + o))
    (hterms : ∀ t ∈ P.terms, revLookup r (idOf r (a t.offset)) = some (a t.offset))
    (hout : revLookup r (idOf r (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes)) :
    toSRule r (transitionOf r tapes P a) = some (compiledRule tapes C P p) := by
  rw [toSRule_transitionOf r tapes P a (resolves_offsets_of_resolves_terms hterms) hout]
  have h := ruleFor_eq_compiledRule hnodup htapes hmatch h0 ha
  -- `ruleFor` returns the same rule, provided the test succeeds (it does, by `h`)
  simp only [ruleFor] at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [h]
  · simp at h


/-! ## §3 The remap covers the paths the compiler mentions -/

/-- The remap contains every path of the whitelisted assignments and every path they
write (`applyWritesToPath`). This is the closure property the whitelist fixpoint
(`AutomataBuilder.SingleTapeCompilationCoverage`) establishes; it is exactly what
makes the compiled transitions resolvable back to state paths. -/
def RemapCovers (r : Remap) (tapes : TapeOrder) (products : List MProduct)
    (as : Assignments) : Prop :=
  (∀ a ∈ as, ∀ o : Pos, a o ∈ r) ∧
  (∀ P ∈ products, ∀ a ∈ as, applyWritesToPath tapes (a 0) P.writes ∈ r)

/-- **The transitions of `(P, a)` are resolvable**: every path id in them is a path
stored in the remap. -/
theorem resolves_of_remapCovers {r : Remap} {tapes : TapeOrder}
    {products : List MProduct} {as : Assignments} (h : RemapCovers r tapes products as)
    {P : MProduct} (hP : P ∈ products) {a : Pos → StatePath} (ha : a ∈ as) :
    (∀ t ∈ P.terms, revLookup r (idOf r (a t.offset)) = some (a t.offset)) ∧
      revLookup r (idOf r (applyWritesToPath tapes (a 0) P.writes)) =
        some (applyWritesToPath tapes (a 0) P.writes) :=
  ⟨fun t _ => revLookup_idOf (h.1 a ha t.offset), revLookup_idOf (h.2 P hP a ha)⟩

end AutomataBuilder.SingleTapeCompilation
