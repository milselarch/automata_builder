/-
Whitelist coverage: the invariant and the enumeration behind `Covers`.

`AutomataBuilder.SingleTapeCompilationTable.run_commutes_of_table` takes
`Covers tapes products as` as a hypothesis: the whitelisted path combinations
contain the ones that occur (`build_overlaps_fsm` / `build_whitelist_overlaps` /
`apply_whitelist`). This module proves everything about that hypothesis except one
statement about the analysis itself:

* `§1` a whitelist is, per tape, the finite list of cell states the overlap analysis
  allows (`MultiTapeStatesMap`); its *closure* property is "a step from a
  whitelisted configuration writes only whitelisted states", and
  **`Whitelist.holds_run`** proves by induction on the simulation that every
  reachable configuration is whitelisted;
* `§2` the cartesian product `allPaths` of the per-tape whitelists, with
  **`mem_allPaths_lookup`** and **`encodePath_mem_allPaths`** (a path is enumerated
  iff all its whitelisted tapes' states are);
* `§3` the enumeration of assignments (`enumerateAssignments`) and
  **`enumeratesEncoded`**: for every configuration it contains an assignment
  agreeing with `encode C` on the listed offsets — the `product_pos_combos`
  cartesian product of `build_transitions_for_product`;
* `§4` **`coversAt_of_whitelist`** and **`coversAlongRun`**: the invariant plus the
  enumeration give `CoversAt` (and its offset-`0` variant) at every reachable
  configuration.

The single statement left is `Whitelist.closed` for the whitelist computed by
`build_overlaps_fsm` / `insert_direct_overlap` (see `§5`).
-/
import AutomataBuilder.SingleTapeCompilationTable

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 The whitelist invariant -/

/-- A whitelist: for every tape, the cell states the overlap analysis allows there
(`MultiTapeStatesMap` / `create_whitelist_for_offset`). -/
abbrev Whitelist := TapeNo → List CellState

/-- Every cell of `C` is whitelisted. -/
def Whitelist.holds (W : Whitelist) (C : MultiTapeConfig) : Prop := ∀ t p, C t p ∈ W t

/-- **Closure of the whitelist under one step**: a step from a whitelisted
configuration writes only whitelisted states. -/
def Whitelist.closed (W : Whitelist) (products : List MProduct) (inRange : Pos → Prop)
    [DecidablePred inRange] : Prop :=
  ∀ C, W.holds C → ∀ p, inRange p → ∀ t, stepState C products p t ∈ W t

/-- **The invariant**: every configuration reachable from a whitelisted one stays
whitelisted, provided the whitelist is closed under the step. -/
theorem Whitelist.holds_run {W : Whitelist} {products : List MProduct}
    {inRange : Pos → Prop} [DecidablePred inRange] {C₀ : MultiTapeConfig}
    (hinit : W.holds C₀) (hclosed : W.closed products inRange) :
    ∀ k, W.holds (runMT products inRange k C₀) := by
  intro k
  induction k with
  | zero => exact hinit
  | succ j ih =>
    intro t p
    simp only [runMT]
    by_cases hp : inRange p
    · rw [mtStep, if_pos hp]
      exact hclosed _ ih p hp t
    · rw [mtStep, if_neg hp]
      exact ih t p

/-! ## §2 The cartesian product of the per-tape whitelists -/

/-- All state paths over the tapes of the automaton, one whitelisted state per tape
(`create_whitelist_for_offset` + `to_flat_states`). -/
def allPaths (W : Whitelist) : TapeOrder → List StatePath
  | [] => [[]]
  | t :: ts => (W t).flatMap (fun s => (allPaths W ts).map (fun path => s :: path))

/-- A path of `allPaths` only contains whitelisted states (read back with
`lookupPath`). -/
theorem mem_allPaths_lookup {W : Whitelist} :
    ∀ {tapes : TapeOrder}, tapes.Nodup → ∀ {path : StatePath},
      path ∈ allPaths W tapes → ∀ t, t ∈ tapes → lookupPath tapes path t ∈ W t := by
  intro tapes
  induction tapes with
  | nil => intro _ path _ t hmem; exact absurd hmem (by simp)
  | cons t ts ih =>
    intro hnodup path hpath t' hmem
    have hnodup' : ts.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [allPaths, List.mem_flatMap] at hpath
    obtain ⟨s, hs, hmem'⟩ := hpath
    rw [List.mem_map] at hmem'
    obtain ⟨path', hpath', rfl⟩ := hmem'
    rcases List.mem_cons.mp hmem with rfl | ht''
    · rw [show lookupPath (t' :: ts) (s :: path') t' = s from by simp [lookupPath]]
      exact hs
    · have hne : ¬ (t = t') := by
        intro h; subst h; exact (List.nodup_cons.mp hnodup).1 ht''
      simp only [lookupPath, hne, ite_false]
      exact ih hnodup' hpath' t' ht''

/-- An encoded path is in `allPaths` as soon as every tape's state is whitelisted. -/
theorem encodePath_mem_allPaths {W : Whitelist} :
    ∀ {tapes : TapeOrder} {C : MultiTapeConfig} {p : Pos},
      (∀ t, t ∈ tapes → C t p ∈ W t) → encodePath tapes C p ∈ allPaths W tapes := by
  intro tapes
  induction tapes with
  | nil => intro C p _; simp [encodePath, allPaths]
  | cons t ts ih =>
    intro C p h
    simp only [encodePath, allPaths, List.mem_flatMap]
    refine ⟨C t p, h t List.mem_cons_self, ?_⟩
    rw [List.mem_map]
    exact ⟨encodePath ts C p, ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')), rfl⟩

/-! ## §3 Enumerating the assignments -/

/-- All assignments that agree with a choice of path per offset (the
`product_pos_combos` cartesian product of `build_transitions_for_product`). -/
def enumerateAssignments (W : Whitelist) (tapes : TapeOrder) :
    List Pos → List (Pos → StatePath)
  | [] => [fun _ => []]
  | o :: os =>
    (allPaths W tapes).flatMap (fun path =>
      (enumerateAssignments W tapes os).map (fun a => fun o' => if o' = o then path else a o'))

/-- **Specification of `enumerateAssignments`**: for every configuration and scan
position it contains an assignment that agrees with the encoding on the listed
offsets, provided the configuration is whitelisted there. -/
theorem enumeratesEncoded (W : Whitelist) (tapes : TapeOrder) (C : MultiTapeConfig) (p : Pos) :
    ∀ {offsets : List Pos},
      (∀ o, o ∈ offsets → ∀ t, t ∈ tapes → C t (p + o) ∈ W t) →
      ∃ a', a' ∈ enumerateAssignments W tapes offsets ∧
        ∀ o, o ∈ offsets → a' o = encodePath tapes C (p + o) := by
  intro offsets
  induction offsets with
  | nil => intro _; exact ⟨fun _ => [], List.mem_singleton_self _, by simp⟩
  | cons o os ih =>
    intro h
    have hpath : encodePath tapes C (p + o) ∈ allPaths W tapes :=
      encodePath_mem_allPaths (fun t ht => h o List.mem_cons_self t ht)
    obtain ⟨a', ha', hagree⟩ := ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine ⟨(fun o' => if o' = o then encodePath tapes C (p + o) else a' o'), ?_, ?_⟩
    · simp only [enumerateAssignments, List.mem_flatMap]
      refine ⟨encodePath tapes C (p + o), hpath, ?_⟩
      rw [List.mem_map]
      exact ⟨a', ha', rfl⟩
    · intro o' ho'
      by_cases hlt : o' = o
      · subst hlt; simp
      · have ho'' : o' ∈ os := by
          rcases List.mem_cons.mp ho' with h' | h'
          · exact absurd h' hlt
          · exact h'
        simp only [hlt, ite_false]
        exact hagree o' ho''

/-! ## §4 Whitelist coverage -/

/-- **Whitelist coverage for one configuration**: a whitelisted configuration is
covered by the enumerated assignments at every position, for every product. -/
theorem coversAt_of_whitelist {W : Whitelist} {tapes : TapeOrder}
    {products : List MProduct} {offsets : List Pos} {C : MultiTapeConfig}
    (hC : W.holds C)
    (hsub : ∀ P, P ∈ products → ∀ o, o ∈ offsetsOf P → o ∈ offsets)
    (hzero : (0 : Pos) ∈ offsets) :
    CoversAt tapes products (enumerateAssignments W tapes offsets) C ∧
      Covers0At tapes (enumerateAssignments W tapes offsets) C := by
  have hallowed : ∀ (p : Pos) (o : Pos), o ∈ offsets → ∀ t, t ∈ tapes → C t (p + o) ∈ W t :=
    fun p o _ t _ => hC t (p + o)
  constructor
  · intro p P hP
    obtain ⟨a', ha', hagree⟩ := enumeratesEncoded W tapes C p (hallowed p)
    exact ⟨a', ha', fun o ho => hagree o (hsub P hP o ho)⟩
  · intro p
    obtain ⟨a', ha', hagree⟩ := enumeratesEncoded W tapes C p (hallowed p)
    refine ⟨a', ha', ?_⟩
    have h0 : a' 0 = encodePath tapes C (p + 0) := hagree 0 hzero
    rw [h0]
    simp

/-- **Whitelist coverage along a run**: every configuration reachable from a
whitelisted initial configuration is covered by the enumerated assignments. -/
theorem coversAlongRun {W : Whitelist} {tapes : TapeOrder}
    {products : List MProduct} {offsets : List Pos}
    {inRange : Pos → Prop} [DecidablePred inRange] {C₀ : MultiTapeConfig}
    (hinit : W.holds C₀) (hclosed : W.closed products inRange)
    (hsub : ∀ P, P ∈ products → ∀ o, o ∈ offsetsOf P → o ∈ offsets)
    (hzero : (0 : Pos) ∈ offsets) :
    ∀ k, CoversAt tapes products (enumerateAssignments W tapes offsets)
        (runMT products inRange k C₀) ∧
      Covers0At tapes (enumerateAssignments W tapes offsets)
        (runMT products inRange k C₀) := by
  intro k
  exact coversAt_of_whitelist (Whitelist.holds_run hinit hclosed k) hsub hzero

/-! ## §5 A closed whitelist: the fixpoint argument

`Whitelist.closed` is what the analysis' loop produces. Here it is proved for an
*explicitly constructed* whitelist, which is the least fixpoint of the unconditional
version of the analysis' operator:

* `analysisStep W` = "the states that some product writes, plus `W`" — the abstract
  counterpart of one round of `transition_overlaps` (`determine_state_written`
  plus `insert_direct_overlap`);
* `analysisStep` is extensive and monotone, so iterating it from `∅` reaches
  `coarseWhitelist` in one round (it is already a fixpoint);
* **`coarseWhitelist_closed`**: `coarseWhitelist` is closed — every state a step
  writes is in it (a write of `process_step` is either a matching product's write or
  the old cell, and both are in the whitelist);
* **`run_commutes_of_coarseWhitelist`**: consequently the emitted table simulates the
  multi-tape automaton with *no closure hypothesis at all*.

The real analysis computes the same kind of object with an offset-aware operator
(so its fixpoint is smaller): `Whitelist.closed` for that smaller whitelist is the
one code-level statement left (§7). -/

/-- One round of the analysis, abstracted: the states some product writes, plus the
states already allowed (`transition_overlaps` / `determine_state_written`). -/
def analysisStep (products : List MProduct) (W : Whitelist) : Whitelist :=
  fun t => W t ++ products.filterMap (fun P => writeOf P.writes t)

/-- The fixpoint reached after one round: the states of the initial configuration
plus every state some product writes. -/
def coarseWhitelist (products : List MProduct) (init : Whitelist) : Whitelist :=
  analysisStep products init

/-- The operator is extensive: one round never removes a state. -/
theorem analysisStep_extensive (products : List MProduct) (W : Whitelist) :
    ∀ t s, s ∈ W t → s ∈ analysisStep products W t := by
  intro t s h
  exact List.mem_append_left _ h

/-- The operator is monotone: allowing more states can only add more. -/
theorem analysisStep_monotone {products : List MProduct} {W₁ W₂ : Whitelist}
    (h : ∀ t s, s ∈ W₁ t → s ∈ W₂ t) :
    ∀ t s, s ∈ analysisStep products W₁ t → s ∈ analysisStep products W₂ t := by
  intro t s hstep
  simp only [analysisStep, List.mem_append, List.mem_filterMap] at hstep ⊢
  rcases hstep with h1 | h2
  · exact Or.inl (h t s h1)
  · exact Or.inr h2

/-- The states written by the products, as a list. -/
theorem mem_written (products : List MProduct) {t : TapeNo} {s : CellState}
    (h : ∃ P, P ∈ products ∧ writeOf P.writes t = some s) :
    s ∈ products.filterMap (fun P => writeOf P.writes t) := by
  obtain ⟨P, hP, hw⟩ := h
  rw [List.mem_filterMap]
  exact ⟨P, hP, hw⟩

/-- **`coarseWhitelist` is closed**: every state that one step writes is already in
it (a write of `process_step` is either a matching product's write or the old cell,
and both are in the whitelist). -/
theorem coarseWhitelist_closed (products : List MProduct) (init : Whitelist)
    (inRange : Pos → Prop) [DecidablePred inRange] :
    Whitelist.closed (coarseWhitelist products init) products inRange := by
  intro C hC p _ t
  show stepState C products p t ∈ coarseWhitelist products init t
  simp only [stepState, coarseWhitelist, analysisStep]
  cases hw : writeAt C products p t with
  | some s =>
    obtain ⟨P, hP, _, hwrite⟩ := writeAt_some hw
    exact List.mem_append_right _ (mem_written products ⟨P, hP, hwrite⟩)
  | none =>
    have hcell : C t p ∈ coarseWhitelist products init t := hC t p
    simp only [coarseWhitelist, analysisStep] at hcell
    exact hcell

/-- `coarseWhitelist` is a fixpoint of the analysis operator: a second round adds
nothing. -/
theorem coarseWhitelist_fixpoint (products : List MProduct) (init : Whitelist) :
    ∀ t s, s ∈ analysisStep products (coarseWhitelist products init) t ↔
      s ∈ coarseWhitelist products init t := by
  intro t s
  constructor
  · intro h
    simp only [analysisStep, List.mem_append, List.mem_filterMap, coarseWhitelist] at h ⊢
    rcases h with (h1 | h2) | h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h2
  · intro h
    exact analysisStep_extensive products _ t s h

/-! ## §5 End to end: whitelist closure ⟹ the emitted table simulates the automaton -/

/-- **The complete abstract pipeline theorem.** If

* the initial configuration is whitelisted (`W.holds C₀`) and the whitelist is
  closed under the step (`W.closed`, the static statement about the overlap
  analysis, see §6),
* every offset a product reads (and offset `0`) is enumerated
  (`hsub`, `hzero0`),
* the matching products never conflict (`SameWritesOn`),

then the single-tape automaton driven by the table emitted for the enumerated
assignments performs exactly the multi-tape rewrites, for any number of steps. -/
theorem run_commutes_of_whitelist {W : Whitelist} {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {offsets : List Pos}
    {inRange : Pos → Prop} [DecidablePred inRange] {C₀ : MultiTapeConfig} (n : Nat)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzeroP : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (hinit : W.holds C₀) (hclosed : W.closed products inRange)
    (hsub : ∀ P, P ∈ products → ∀ o, o ∈ offsetsOf P → o ∈ offsets)
    (hzero0 : (0 : Pos) ∈ offsets)
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST (pickRule tapes (enumerateAssignments W tapes offsets) products) inRange n
        (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) := by
  have hcov := coversAlongRun (tapes := tapes) hinit hclosed hsub hzero0
  exact run_commutes_of_table tapes hnodup products (enumerateAssignments W tapes offsets)
    inRange C₀ n htapes hzeroP (fun k _ => (hcov k).1) (fun k _ => (hcov k).2) hsame

/-- **End to end with no closure hypothesis.** For the coarse whitelist (initial
states plus everything the products write) the closure is *proved*
(`coarseWhitelist_closed`), so the emitted table simulates the multi-tape automaton
for any number of steps. The remaining hypotheses are: the initial configuration is
whitelisted, the offsets are enumerated, and there are no conflicting writes. -/
theorem run_commutes_of_coarseWhitelist {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {init : Whitelist} {offsets : List Pos}
    {inRange : Pos → Prop} [DecidablePred inRange] {C₀ : MultiTapeConfig} (n : Nat)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzeroP : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (hinit : (coarseWhitelist products init).holds C₀)
    (hsub : ∀ P, P ∈ products → ∀ o, o ∈ offsetsOf P → o ∈ offsets)
    (hzero0 : (0 : Pos) ∈ offsets)
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST (pickRule tapes (enumerateAssignments (coarseWhitelist products init) tapes offsets)
        products) inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) :=
  run_commutes_of_whitelist hnodup n htapes hzeroP hinit
    (coarseWhitelist_closed products init inRange) hsub hzero0 hsame

/-! ## §7 What is left

`Whitelist.closed` is *proved* for `coarseWhitelist` (initial states plus every
state the products write), which gives the end-to-end theorem with no closure
hypothesis (`run_commutes_of_coarseWhitelist`).

The rust analysis computes a *smaller* whitelist: its operator is offset-aware
(`transition_overlaps` inserts overlaps between a writing product's input states and
the written state, at their relative offsets) and it runs inside
`loop { … if !overlaps_fsm_updated { break } }`
(`src/automata/multi_tape_builder.rs:1007-1025`), i.e. it iterates that operator to
a fixpoint. Proving `Whitelist.closed` for *that* whitelist is the remaining
code-level statement, in two parts:

1. **the loop reaches a closed set** — the exit condition
   (`!overlaps_fsm_updated`) says "one more round added nothing", which is exactly
   `analysisStep W ⊆ W`; turning the loop's exit condition into that property needs
   a loop invariant over the generated `build_overlaps_fsm`;
2. **the operator is the abstract one** — `determine_state_written` +
   `insert_direct_overlap` add only states that a product writes while its input
   terms are already allowed, i.e. `analysisStep` (modulo the offset bookkeeping).

Both need the container specifications inside the models and the Aeneas loop proofs.
No new mathematics: the fixpoint argument (extensivity, monotonicity, closedness)
and the induction over runs (`Whitelist.holds_run`) are proved here.
-/

end AutomataBuilder.SingleTapeCompilation
