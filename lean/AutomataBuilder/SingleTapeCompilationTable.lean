/-
The emitted rule table with its priority lookup, and its soundness.

`AutomataBuilder.SingleTapeCompilation` reduces the correctness of the compiled
single-tape automaton to a property of its rule table (`CompiledTable`) and proves
everything around it. This module builds that table explicitly and proves that the
trie lookup returns a rule that writes the multi-tape step:

* `§1` the table: one rule per (product, assignment) pair (`tableOfAssignments`)
  **plus the neutral rules** — for every allowed state path, the rule that reads it
  at offset `0` and writes it back (`build_self_writes_map`), with a lower
  priority (`TransitionPriority`);
* `§2` the lookup `pickTable`: matching product rules first, neutral rules as the
  fallback — exactly what `ProductWritesTrie::seek_trie_match` does once the
  priorities have been applied;
* `§3` its specification (`pickFirst_mem/match/complete`, `pickTable_*`) and the
  **soundness theorem** `emitted_pick_sound`: if the whitelist covers the state
  paths that occur (`Covers`, `Covers0`) and the matching products agree
  (`SameWritesOn`), the rule the lookup returns writes the encoded step path;
* `§4` `step_commutes_table` / `run_commutes_table`: the single-tape automaton
  driven by that lookup performs exactly the multi-tape rewrites, for any number of
  steps.

Nothing here mentions the compiler's implementation: the two remaining inputs are
the *refinement* (the rust loops fill exactly this table) and the *whitelist
soundness* (`Covers`/`Covers0`), i.e. the overlap analysis.
-/
import AutomataBuilder.SingleTapeCompilation

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 The emitted table -/

/-- A rule with its priority (`TransitionPriority`): product rules outrank the
neutral ones. -/
structure PRule where
  rule : SRule
  prio : Nat
deriving Repr, Inhabited

/-- The neutral rule for a state path: read the path at offset `0`, write it back. -/
def neutralRule (path : StatePath) : SRule :=
  { terms := [{ offset := 0, path := path }], out := path }

/-- The neutral rules: one per allowed state path at offset `0`, lowest priority. -/
def neutralRules (as : Assignments) : List PRule :=
  as.map (fun a => { rule := neutralRule (a 0), prio := 0 })

/-- The rules of the products, higher priority. -/
def productRules (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) : List PRule :=
  (tableOfAssignments tapes as products).map (fun R => { rule := R, prio := 1 })

/-- The table that `compile_tapes` emits. -/
def emittedTable (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) : List PRule :=
  productRules tapes as products ++ neutralRules as

/-! ## §2 The lookup -/

/-- The first matching rule of a list. -/
def pickFirst (S : SingleTapeConfig) (p : Pos) : List PRule → Option PRule
  | [] => none
  | R :: rest => if stMatch S R.rule p then some R else pickFirst S p rest

/-- The trie lookup: a matching product rule, else a neutral one. -/
def pickTable (productRules neutralRules : List PRule) (S : SingleTapeConfig) (p : Pos) :
    Option PRule :=
  match pickFirst S p productRules with
  | some R => some R
  | none => pickFirst S p neutralRules

/-! ## §3 Specification of the lookup -/

theorem pickFirst_mem {S : SingleTapeConfig} {p : Pos} :
    ∀ {l : List PRule} {R : PRule}, pickFirst S p l = some R → R ∈ l := by
  intro l
  induction l with
  | nil => intro R h; simp [pickFirst] at h
  | cons R₁ rest ih =>
    intro R h
    by_cases hm : stMatch S R₁.rule p
    · rw [pickFirst, if_pos hm] at h
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [pickFirst, if_neg hm] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem pickFirst_match {S : SingleTapeConfig} {p : Pos} :
    ∀ {l : List PRule} {R : PRule}, pickFirst S p l = some R → stMatch S R.rule p := by
  intro l
  induction l with
  | nil => intro R h; simp [pickFirst] at h
  | cons R₁ rest ih =>
    intro R h
    by_cases hm : stMatch S R₁.rule p
    · rw [pickFirst, if_pos hm] at h
      simp only [Option.some.injEq] at h
      subst h
      exact hm
    · rw [pickFirst, if_neg hm] at h
      exact ih h

theorem pickFirst_complete {S : SingleTapeConfig} {p : Pos} :
    ∀ {l : List PRule}, (∃ R, R ∈ l ∧ stMatch S R.rule p) → ∃ R, pickFirst S p l = some R := by
  intro l
  induction l with
  | nil => intro ⟨R, hmem, _⟩; exact absurd hmem (by simp)
  | cons R₁ rest ih =>
    intro h
    by_cases hm : stMatch S R₁.rule p
    · exact ⟨R₁, by rw [pickFirst, if_pos hm]⟩
    · obtain ⟨R, hmem, hmm⟩ := h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd hmm hm
      · obtain ⟨R₂, hR₂⟩ := ih ⟨R, hmem', hmm⟩
        exact ⟨R₂, by rw [pickFirst, if_neg hm]; exact hR₂⟩

theorem pickFirst_none {S : SingleTapeConfig} {p : Pos} {l : List PRule}
    (h : pickFirst S p l = none) : ∀ R, R ∈ l → ¬ stMatch S R.rule p := by
  intro R hmem hm
  obtain ⟨R', hR'⟩ := pickFirst_complete (l := l) ⟨R, hmem, hm⟩
  rw [h] at hR'
  simp at hR'

theorem pickTable_mem {tapes : TapeOrder} {as : Assignments} {products : List MProduct}
    {S : SingleTapeConfig} {p : Pos} {R : PRule}
    (h : pickTable (productRules tapes as products) (neutralRules as) S p = some R) :
    R ∈ productRules tapes as products ∨ R ∈ neutralRules as := by
  unfold pickTable at h
  cases h' : pickFirst S p (productRules tapes as products) with
  | some R' =>
    rw [h'] at h
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inl (pickFirst_mem h')
  | none =>
    rw [h'] at h
    exact Or.inr (pickFirst_mem h)

theorem pickTable_match {tapes : TapeOrder} {as : Assignments} {products : List MProduct}
    {S : SingleTapeConfig} {p : Pos} {R : PRule}
    (h : pickTable (productRules tapes as products) (neutralRules as) S p = some R) :
    stMatch S R.rule p := by
  unfold pickTable at h
  cases h' : pickFirst S p (productRules tapes as products) with
  | some R' =>
    rw [h'] at h
    simp only [Option.some.injEq] at h
    subst h
    exact pickFirst_match h'
  | none =>
    rw [h'] at h
    exact pickFirst_match h

/-- A neutral rule matches exactly where the configuration has the path it writes. -/
theorem neutralRule_matches {S : SingleTapeConfig} {p : Pos} {path : StatePath} :
    stMatch S (neutralRule path) p ↔ S p = path := by
  constructor
  · intro h
    have := h { offset := 0, path := path } (by simp [neutralRule])
    simpa using this
  · intro h t ht
    simp only [neutralRule, List.mem_singleton] at ht
    subst ht
    simpa using h

/-- Every matching rule of the product table writes the encoded step path (given
that the matching products agree). -/
theorem productRules_writes {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {as : Assignments}
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    {C : MultiTapeConfig} {p : Pos} (hw : SameWritesOn products C) {R : PRule}
    (hR : R ∈ productRules tapes as products) (hm : stMatch (encode tapes C) R.rule p) :
    R.rule.out = encodePath tapes (fun t _ => stepState C products p t) p := by
  simp only [productRules, List.mem_map] at hR
  obtain ⟨R₀, hR₀, rfl⟩ := hR
  obtain ⟨P, hP, hmatch, rfl⟩ :=
    shape_of_tableOfAssignments hnodup htapes hzero R₀ hR₀ hm
  simp only [compiledRule, outPath, encodePath]
  have hf : (fun t => (writeOf P.writes t).getD (C t p)) = fun t => stepState C products p t :=
    funext (fun t => (stepState_eq_outPath hw hP hmatch t).symm)
  rw [hf]

/-! ## §4 Soundness of the emitted table, and the simulation theorems -/

/-- **The lookup returns a rule that writes the step path.** Case split on whether a
product matches at `p`: then a product rule matches, and all matching product rules
write the step path (`productRules_writes`); otherwise no product rule matches, so
the neutral rule is returned, and since nothing matches the step keeps the path. -/
theorem emitted_pick_sound {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {as : Assignments}
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    {C : MultiTapeConfig} (hcov : CoversAt tapes products as C)
    (hcov0 : Covers0At tapes as C)
    (hw : SameWritesOn products C) (p : Pos) :
    ∃ R, pickTable (productRules tapes as products) (neutralRules as) (encode tapes C) p = some R
      ∧ R.rule.out = encodePath tapes (fun t _ => stepState C products p t) p := by
  by_cases hsome : ∃ P, P ∈ products ∧ mtMatch C P p
  · obtain ⟨P, hP, hmatch⟩ := hsome
    -- a product rule matches, so the lookup succeeds on the product rules
    obtain ⟨a, has, ha⟩ := hcov p P hP
    have hcompiled : ruleFor tapes P a = some (compiledRule tapes C P p) :=
      ruleFor_eq_compiledRule hnodup (htapes P hP) hmatch
        (by simpa using ha 0 (hzero P hP)) ha
    have hmem : compiledRule tapes C P p ∈ tableOfAssignments tapes as products := by
      simp only [tableOfAssignments, List.mem_flatMap]
      refine ⟨P, hP, ?_⟩
      simp only [List.mem_filterMap]
      exact ⟨a, has, hcompiled⟩
    have hPR : ({ rule := compiledRule tapes C P p, prio := 1 } : PRule)
        ∈ productRules tapes as products := by
      simp only [productRules, List.mem_map]
      exact ⟨_, hmem, rfl⟩
    obtain ⟨R, hR⟩ := pickFirst_complete (l := productRules tapes as products)
      ⟨_, hPR, compiledRule_matches hmatch⟩
    refine ⟨R, ?_, ?_⟩
    · unfold pickTable
      rw [hR]
    · exact productRules_writes hnodup htapes hzero hw (pickFirst_mem hR) (pickFirst_match hR)
  · -- nothing matches: the neutral rule is used, which writes the path back
    have hnone : pickFirst (encode tapes C) p (productRules tapes as products) = none := by
      cases h' : pickFirst (encode tapes C) p (productRules tapes as products) with
      | none => rfl
      | some R =>
        exfalso
        have hRmem : R ∈ productRules tapes as products := pickFirst_mem h'
        obtain ⟨R₀, hR₀, rfl⟩ := by
          simpa only [productRules, List.mem_map] using hRmem
        obtain ⟨P, hP, hmatch, -⟩ :=
          shape_of_tableOfAssignments hnodup htapes hzero R₀ hR₀ (pickFirst_match h')
        exact hsome ⟨P, hP, hmatch⟩
    obtain ⟨a, has, ha0⟩ := hcov0 p
    have hNR : ({ rule := neutralRule (a 0), prio := 0 } : PRule) ∈ neutralRules as := by
      simp only [neutralRules, List.mem_map]
      exact ⟨a, has, rfl⟩
    have hmatchN : stMatch (encode tapes C) (neutralRule (a 0)) p := by
      rw [neutralRule_matches] at *
      rw [ha0]
      simp [encode, encodePath]
    obtain ⟨R, hR⟩ := pickFirst_complete (l := neutralRules as) ⟨_, hNR, hmatchN⟩
    refine ⟨R, ?_, ?_⟩
    · unfold pickTable
      rw [hnone]
      exact hR
    · -- the step is the identity here, and the neutral rule writes the path back
      have hRmem : R ∈ neutralRules as := pickFirst_mem hR
      simp only [neutralRules, List.mem_map] at hRmem
      obtain ⟨a', has', rfl⟩ := hRmem
      have hm' : stMatch (encode tapes C) (neutralRule (a' 0)) p := pickFirst_match hR
      have hpath : encode tapes C p = a' 0 := by
        rw [neutralRule_matches] at hm'
        exact hm'
      have hstep : ∀ t : TapeNo, stepState C products p t = C t p := by
        intro t
        simp only [stepState]
        rw [writeAt_of_no_match (products := products) (fun P hmem hm => hsome ⟨P, hmem, hm⟩)]
        · simp
      have hpath2 : encodePath tapes (fun t _ => stepState C products p t) p = encode tapes C p := by
        simp only [encodePath, encode]
        rw [show (fun t => stepState C products p t) = (fun t => C t p) from funext hstep]
      simp only [neutralRule]
      rw [hpath2, hpath]

/-! ## §5 Driving the single-tape automaton with the emitted table -/

/-- The lookup as a `Pick` (dropping the priority). -/
def pickRule (tapes : TapeOrder) (as : Assignments) (products : List MProduct) : Pick :=
  fun S p => (pickTable (productRules tapes as products) (neutralRules as) S p).map (fun R => R.rule)

/-- The rules of the emitted table (forgetting the priorities). -/
def emittedRules (tapes : TapeOrder) (as : Assignments) (products : List MProduct) :
    List SRule :=
  (emittedTable tapes as products).map (fun R => R.rule)

/-- `PickGood`: the lookup returns a rule, and that rule writes the encoded step
path. This is the only property `stStep` needs (it is strictly weaker than
`Encodes`, which asks it of *every* matching rule). -/
def PickGood (pick : Pick) (tapes : TapeOrder) (C : MultiTapeConfig)
    (products : List MProduct) (inRange : Pos → Prop) : Prop :=
  ∀ p, inRange p → ∃ R, pick (encode tapes C) p = some R ∧
    R.out = encodePath tapes (fun t _ => stepState C products p t) p

/-- **One step commutes**, given only that the lookup returns a rule that writes the
step path. -/
theorem step_commutes_of_pickGood {tapes : TapeOrder} {C : MultiTapeConfig}
    {products : List MProduct} {inRange : Pos → Prop} [DecidablePred inRange]
    {pick : Pick} (h : PickGood pick tapes C products inRange) :
    stStep pick (encode tapes C) inRange = encode tapes (mtStep C products inRange) := by
  funext p
  by_cases hp : inRange p
  · obtain ⟨R, hpick, hout⟩ := h p hp
    have hstep : encode tapes (mtStep C products inRange) p =
        encodePath tapes (fun t _ => stepState C products p t) p :=
      encode_mtStep C products inRange p hp
    simp only [stStep, if_pos hp, hpick]
    rw [hout, hstep]
  · have hstep : encode tapes (mtStep C products inRange) p = encode tapes C p := by
      simp only [encode, encodePath, mtStep, if_neg hp]
    rw [stStep, ite_eq_right hp, hstep]

/-- The emitted table's lookup is good. -/
theorem emitted_pickGood {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {as : Assignments}
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    {C : MultiTapeConfig} (hcov : CoversAt tapes products as C)
    (hcov0 : Covers0At tapes as C)
    (hw : SameWritesOn products C) (inRange : Pos → Prop) :
    PickGood (pickRule tapes as products) tapes C products inRange := by
  intro p _
  obtain ⟨R, hR, hout⟩ := emitted_pick_sound hnodup htapes hzero hcov hcov0 hw p
  exact ⟨R.rule, by simp only [pickRule, hR]; rfl, hout⟩

/-- **The n-step simulation theorem.** The single-tape automaton driven by the table
that `compile_tapes` emits performs exactly the rewrites of the multi-tape automaton,
for any number of steps, provided

* `Covers`/`hcov0`: the whitelist contains the state paths that occur,
* `SameWritesOn` at every reachable configuration: no conflicting writes,
* `htapes`/`hzero`: the products only mention tapes of the automaton and constrain
  offset `0`.

None of the hypotheses mentions the compiler implementation. -/
theorem run_commutes_of_table (tapes : TapeOrder) (hnodup : tapes.Nodup)
    (products : List MProduct) (as : Assignments) (inRange : Pos → Prop)
    [DecidablePred inRange] (C₀ : MultiTapeConfig) (n : Nat)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P)
    (hcov : ∀ k, k < n → CoversAt tapes products as (runMT products inRange k C₀))
    (hcov0 : ∀ k, k < n → Covers0At tapes as (runMT products inRange k C₀))
    (hsame : ∀ k, k < n → SameWritesOn products (runMT products inRange k C₀)) :
    runST (pickRule tapes as products) inRange n (encode tapes C₀) =
      encode tapes (runMT products inRange n C₀) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsame' : ∀ j, j < k → SameWritesOn products (runMT products inRange j C₀) :=
      fun j hj => hsame j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have hcov' : ∀ j, j < k → CoversAt tapes products as (runMT products inRange j C₀) :=
      fun j hj => hcov j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have hcov0' : ∀ j, j < k → Covers0At tapes as (runMT products inRange j C₀) :=
      fun j hj => hcov0 j (Nat.lt_trans hj (Nat.lt_succ_self k))
    simp only [runMT, runST]
    rw [ih hcov' hcov0' hsame']
    exact step_commutes_of_pickGood
      (emitted_pickGood hnodup htapes hzero (hcov k (Nat.lt_succ_self k))
        (hcov0 k (Nat.lt_succ_self k)) (hsame k (Nat.lt_succ_self k)) inRange)

end AutomataBuilder.SingleTapeCompilation
