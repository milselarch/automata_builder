/-
The loops of `compile_tapes` as folds, and the proof that they fill exactly the
emitted table.

`build_transitions_for_product` iterates the products, and for each product the
whitelisted state-path assignments, inserting `ruleFor tapes P a` when the
assignment is consistent with the product; `build_self_writes_map` inserts the
neutral rule of every allowed path at offset `0`. This module

* `§1` writes those loops as folds over the assignment list;
* `§2` proves (by induction over the iteration, from three generic lemmas about
  `List.foldl`) that the folds insert exactly the rules of `tableOfAssignments` /
  `neutralRules`, hence exactly the rules of `emittedTable` - this is
  `EmitsTableOf` (the obligation of `SingleTapeCompilation` §5) *for the loop's
  functional model*;
* `§3` states the only remaining code-level fact (`LoopsFillTable`: the generated
  loops perform these folds) and shows that it is enough.

Nothing here is assumed: the iteration argument is proved, and the residual fact
about the generated code is an explicit `Prop`, not a `sorry`.
-/

import AutomataBuilder.SingleTapeCompilationTable

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 Generic facts about `List.foldl` (one iteration = one insert) -/

/-- Elements of the start accumulator are in the result. -/
theorem mem_foldl_mono {α : Type} (step : List SRule → α → List SRule)
    (hmono : ∀ (acc : List SRule) (a : α) (R : SRule), R ∈ acc → R ∈ step acc a) :
    ∀ (as : List α) (acc : List SRule) (R : SRule), R ∈ acc → R ∈ as.foldl step acc := by
  intro as
  induction as with
  | nil => intro acc R h; exact h
  | cons a as ih => intro acc R h; exact ih (step acc a) R (hmono acc a R h)

/-- Every element of the result comes from the start accumulator, or is inserted
by one of the iterations. -/
theorem mem_foldl_back {α : Type} (step : List SRule → α → List SRule)
    (hnew : ∀ (acc : List SRule) (a : α) (R : SRule), R ∈ step acc a →
      R ∈ acc ∨ R ∈ step [] a) :
    ∀ (as : List α) (acc : List SRule) (R : SRule), R ∈ as.foldl step acc →
      R ∈ acc ∨ ∃ a, a ∈ as ∧ R ∈ step [] a := by
  intro as
  induction as with
  | nil => intro acc R h; exact Or.inl h
  | cons a as ih =>
    intro acc R h
    rcases ih (step acc a) R h with hacc | ⟨a', ha', hR⟩
    · rcases hnew acc a R hacc with hacc' | hnew'
      · exact Or.inl hacc'
      · exact Or.inr ⟨a, by simp, hnew'⟩
    · exact Or.inr ⟨a', by simp [ha'], hR⟩

/-- What an iteration inserts is in the result, whatever the accumulator is. -/
theorem mem_foldl_insert {α : Type} (step : List SRule → α → List SRule)
    (hmono : ∀ (acc : List SRule) (a : α) (R : SRule), R ∈ acc → R ∈ step acc a)
    (hsub : ∀ (acc : List SRule) (a : α) (R : SRule), R ∈ step [] a → R ∈ step acc a) :
    ∀ (as : List α) (acc : List SRule) (a : α), a ∈ as →
      ∀ (R : SRule), R ∈ step [] a → R ∈ as.foldl step acc := by
  intro as
  induction as with
  | nil => intro acc a hmem; exact absurd hmem (by simp)
  | cons a₀ as ih =>
    intro acc a hmem R hR
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact mem_foldl_mono step hmono as (step acc a) R (hsub acc a R hR)
    · exact ih (step acc a₀) a hmem' R hR

/-! ## §2 The loops -/

/-- The inner loop of `build_transitions_for_product`: for one product, insert the
rule of every assignment that is consistent with it. -/
abbrev emitForProduct (tapes : TapeOrder) (as : Assignments) (P : MProduct) :
    List SRule → List SRule :=
  fun acc => as.foldl (fun acc a =>
    match ruleFor tapes P a with
    | some R => R :: acc
    | none => acc) acc

/-- The outer loop over the products (`build_transitions_for_product`). -/
abbrev emitProducts (tapes : TapeOrder) (products : List MProduct) (as : Assignments) :
    List SRule → List SRule :=
  fun acc => products.foldl (fun acc P => emitForProduct tapes as P acc) acc

/-- `build_self_writes_map`: the neutral rule of every allowed state path. -/
abbrev emitSelfWrites (as : Assignments) : List SRule → List SRule :=
  fun acc => as.foldl (fun acc a => neutralRule (a 0) :: acc) acc

/-- The step of the assignment loop of one product. -/
def assignStep (tapes : TapeOrder) (P : MProduct) (acc : List SRule)
    (a : Pos → StatePath) : List SRule :=
  match ruleFor tapes P a with
  | some R => R :: acc
  | none => acc

theorem emitForProduct_eq (tapes : TapeOrder) (P : MProduct) (as : Assignments)
    (acc : List SRule) : emitForProduct tapes as P acc = as.foldl (assignStep tapes P) acc := rfl

/-- One product's loop inserts the rules of that product's assignments. -/
theorem mem_emitForProduct (tapes : TapeOrder) (as : Assignments) (P : MProduct) :
    ∀ (acc : List SRule) (R : SRule),
      R ∈ emitForProduct tapes as P acc ↔
        R ∈ acc ∨ ∃ a, a ∈ as ∧ ruleFor tapes P a = some R := by
  intro acc R
  have hmono : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ acc → R ∈ assignStep tapes P acc a := by
    intro acc a R hR
    simp only [assignStep]
    split
    · exact List.Mem.tail _ hR
    · exact hR
  have hnew : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ assignStep tapes P acc a → R ∈ acc ∨ R ∈ assignStep tapes P [] a := by
    intro acc a R hR
    simp only [assignStep] at hR ⊢
    split at hR
    · rename_i r hr
      rcases List.mem_cons.mp hR with heq | hmem
      · exact Or.inr (by simp [hr, heq])
      · exact Or.inl hmem
    · exact Or.inl hR
  have hsub : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ assignStep tapes P [] a → R ∈ assignStep tapes P acc a := by
    intro acc a R hR
    simp only [assignStep] at hR ⊢
    split at hR
    · rename_i r hr
      rcases List.mem_cons.mp hR with heq | hmem
      · exact by simp [hr, heq]
      · exact absurd hmem (by simp)
    · exact absurd hR (by simp)
  have hstep : ∀ (a : Pos → StatePath) (R : SRule),
      R ∈ assignStep tapes P [] a ↔ ruleFor tapes P a = some R := by
    intro a R
    constructor
    · intro h
      unfold assignStep at h
      split at h
      · rename_i r hr
        rcases List.mem_cons.mp h with heq | hnil
        · rw [hr, heq]
        · exact absurd hnil (by simp)
      · exact absurd h (by simp)
    · intro h
      unfold assignStep
      rw [h]
      exact List.Mem.head _
  rw [emitForProduct_eq]
  constructor
  · intro hR
    rcases mem_foldl_back (assignStep tapes P) hnew as acc R hR with hacc | ⟨a, ha, hR⟩
    · exact Or.inl hacc
    · exact Or.inr ⟨a, ha, (hstep a R).mp hR⟩
  · rintro (hacc | ⟨a, ha, hR⟩)
    · exact mem_foldl_mono (assignStep tapes P) hmono as acc R hacc
    · exact mem_foldl_insert (assignStep tapes P) hmono hsub as acc a ha R ((hstep a R).mpr hR)

/-- The product loop inserts exactly the table of the products. -/
theorem mem_emitProducts (tapes : TapeOrder) (as : Assignments) (products : List MProduct) :
    ∀ (acc : List SRule) (R : SRule),
      R ∈ emitProducts tapes products as acc ↔
        R ∈ acc ∨ R ∈ tableOfAssignments tapes as products := by
  let step : List SRule → MProduct → List SRule := fun acc P => emitForProduct tapes as P acc
  have hmono : ∀ (acc : List SRule) (P : MProduct) (R : SRule),
      R ∈ acc → R ∈ step acc P := by
    intro acc P R hR
    exact (mem_emitForProduct tapes as P acc R).mpr (Or.inl hR)
  have hnew : ∀ (acc : List SRule) (P : MProduct) (R : SRule),
      R ∈ step acc P → R ∈ acc ∨ R ∈ step [] P := by
    intro acc P R hR
    rcases (mem_emitForProduct tapes as P acc R).mp hR with hacc | hnew
    · exact Or.inl hacc
    · exact Or.inr ((mem_emitForProduct tapes as P [] R).mpr (Or.inr hnew))
  have hsub : ∀ (acc : List SRule) (P : MProduct) (R : SRule),
      R ∈ step [] P → R ∈ step acc P := by
    intro acc P R hR
    exact (mem_emitForProduct tapes as P acc R).mpr
      (Or.inr ((mem_emitForProduct tapes as P [] R).mp hR |>.resolve_left (by simp)))
  have hstep : ∀ (P : MProduct) (R : SRule),
      R ∈ step [] P ↔ ∃ a, a ∈ as ∧ ruleFor tapes P a = some R := by
    intro P R
    exact (mem_emitForProduct tapes as P [] R).trans (by simp)
  intro acc R
  show R ∈ products.foldl step acc ↔ _
  constructor
  · intro hR
    rcases mem_foldl_back step hnew products acc R hR with hacc | ⟨P, hP, hR⟩
    · exact Or.inl hacc
    · have hflat : R ∈ tableOfAssignments tapes as products := by
        simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap]
        exact ⟨P, hP, (hstep P R).mp hR⟩
      exact Or.inr hflat
  · rintro (hacc | hflat)
    · exact mem_foldl_mono step hmono products acc R hacc
    · simp only [tableOfAssignments, List.mem_flatMap, List.mem_filterMap] at hflat
      obtain ⟨P, hP, a, ha, hr⟩ := hflat
      exact mem_foldl_insert step hmono hsub products acc P hP R ((hstep P R).mpr ⟨a, ha, hr⟩)

/-- The neutral loop inserts exactly the neutral rules. -/
theorem mem_emitSelfWrites (as : Assignments) :
    ∀ (acc : List SRule) (R : SRule),
      R ∈ emitSelfWrites as acc ↔ R ∈ acc ∨ ∃ a, a ∈ as ∧ neutralRule (a 0) = R := by
  let step : List SRule → (Pos → StatePath) → List SRule :=
    fun acc a => neutralRule (a 0) :: acc
  have hmono : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ acc → R ∈ step acc a := by
    intro acc a R hR; exact List.Mem.tail _ hR
  have hnew : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ step acc a → R ∈ acc ∨ R ∈ step [] a := by
    intro acc a R hR
    rcases List.mem_cons.mp hR with heq | hmem
    · exact Or.inr (by simp [step, heq])
    · exact Or.inl hmem
  have hsub : ∀ (acc : List SRule) (a : Pos → StatePath) (R : SRule),
      R ∈ step [] a → R ∈ step acc a := by
    intro acc a R hR
    have heq : R = neutralRule (a 0) := by
      have : R ∈ [neutralRule (a 0)] := hR
      simpa using this
    rw [heq]
    exact List.Mem.head _
  have hstep : ∀ (a : Pos → StatePath) (R : SRule),
      R ∈ step [] a ↔ neutralRule (a 0) = R := by
    intro a R
    show R ∈ [neutralRule (a 0)] ↔ neutralRule (a 0) = R
    simp [eq_comm]
  intro acc R
  show R ∈ as.foldl step acc ↔ _
  constructor
  · intro hR
    rcases mem_foldl_back step hnew as acc R hR with hacc | ⟨a, ha, hR⟩
    · exact Or.inl hacc
    · exact Or.inr ⟨a, ha, (hstep a R).mp hR⟩
  · rintro (hacc | ⟨a, ha, hR⟩)
    · exact mem_foldl_mono step hmono as acc R hacc
    · exact mem_foldl_insert step hmono hsub as acc a ha R ((hstep a R).mpr hR)

/-! ## §3 The emitted table -/

/-- The rules of the product part of the emitted table. -/
theorem mem_productRules_map (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) (R : SRule) :
    R ∈ (productRules tapes as products).map (fun R => R.rule) ↔
      R ∈ tableOfAssignments tapes as products := by
  simp only [productRules, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨R₀, hR₀, rfl⟩; exact hR₀
  · intro hR; exact ⟨R, hR, rfl⟩

/-- The rules of the neutral part of the emitted table. -/
theorem mem_neutralRules_map (as : Assignments) (R : SRule) :
    R ∈ (neutralRules as).map (fun R => R.rule) ↔
      ∃ a, a ∈ as ∧ neutralRule (a 0) = R := by
  simp only [neutralRules, List.map_map, List.mem_map, Function.comp_def]

/-- The rules of the emitted table, unfolded. -/
theorem mem_emittedRules (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) (R : SRule) :
    R ∈ emittedRules tapes as products ↔
      R ∈ tableOfAssignments tapes as products ∨ ∃ a, a ∈ as ∧ neutralRule (a 0) = R := by
  simp only [emittedRules, emittedTable, List.map_append, List.mem_append]
  rw [mem_productRules_map, mem_neutralRules_map]

/-- **`EmitsTableOf` for the loop's functional model.** -/
theorem emitsTableOf_emitProducts (tapes : TapeOrder) (as : Assignments)
    (products : List MProduct) :
    EmitsTableOf tapes as products (emitProducts tapes products as []) := by
  intro R
  exact (mem_emitProducts tapes as products [] R).trans (by simp)

/-- The rules the loops insert are exactly the rules of `emittedTable`. -/
theorem emittedRules_of_loops (tapes : TapeOrder) (products : List MProduct)
    (as : Assignments) (R : SRule) :
    R ∈ emitProducts tapes products as [] ++ emitSelfWrites as [] ↔
      R ∈ emittedRules tapes as products := by
  rw [List.mem_append, mem_emitProducts, mem_emitSelfWrites, mem_emittedRules]
  constructor
  · rintro (h | h)
    · rcases h with hnil | htab
      · exact absurd hnil (by simp)
      · exact Or.inl htab
    · rcases h with hnil | hneu
      · exact absurd hnil (by simp)
      · exact Or.inr hneu
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-! ## §4 The residual code-level fact

The folds above are what the rust loops compute: the outer loop over the products
(`build_transitions_for_product`), the inner loop over the whitelisted assignments,
inserting into the transitions map; plus `build_self_writes_map` for the neutral
rules. `LoopsFillTable` is the statement that the generated code performs exactly
these folds - the one thing that needs Aeneas loop invariants over the generated
`def`s (and the container specifications of `AutomataBuilder.Containers`). It is
stated as a hypothesis rather than hidden behind a `sorry`. -/

/-- The generated loops insert exactly the rules of the folds of §2. -/
def LoopsFillTable (tapes : TapeOrder) (products : List MProduct) (as : Assignments)
    (filledTransitions filledSelfWrites : List SRule) : Prop :=
  (∀ R, R ∈ filledTransitions ↔ R ∈ emitProducts tapes products as []) ∧
  (∀ R, R ∈ filledSelfWrites ↔ R ∈ emitSelfWrites as [])

/-- `LoopsFillTable` gives the full emitted table. -/
theorem emittedRules_of_loops_filled (tapes : TapeOrder) (products : List MProduct)
    (as : Assignments) (filledTransitions filledSelfWrites : List SRule)
    (h : LoopsFillTable tapes products as filledTransitions filledSelfWrites) :
    ∀ R, R ∈ filledTransitions ++ filledSelfWrites ↔ R ∈ emittedRules tapes as products := by
  intro R
  have h2 := emittedRules_of_loops tapes products as R
  rw [List.mem_append] at h2
  rw [List.mem_append, h.1, h.2]
  exact h2


/-! ## §5 `LoopsFillTable` from the iteration over (product, assignment) pairs -/

/-- **`LoopsFillTable` reduces to the iteration over the pairs.** If the rules the
transitions loop inserts are exactly `ruleFor` of the iterated (product, assignment)
pairs — which is what `build_transitions_for_product` does, inserting the rule only
when the assignment is consistent with the product — and the pair list enumerates
`products × as`, then the fill is exactly `emitProducts`; the self-writes list is
`emitSelfWrites` by construction. -/
theorem loopsFillTable_of_pairs (tapes : TapeOrder) {products : List MProduct}
    {as : Assignments} {pairs : List (MProduct × (Pos → StatePath))}
    {transitions : List SRule}
    (hpairs : ∀ (P : MProduct) (a : Pos → StatePath),
      (P, a) ∈ pairs ↔ P ∈ products ∧ a ∈ as)
    (hmem : ∀ R : SRule, R ∈ transitions ↔
      ∃ pa, pa ∈ pairs ∧ ruleFor tapes pa.1 pa.2 = some R) :
    LoopsFillTable tapes products as transitions (emitSelfWrites as []) := by
  refine ⟨?_, fun _ => Iff.rfl⟩
  intro R
  rw [hmem, mem_emitProducts]
  simp only [List.not_mem_nil, false_or, tableOfAssignments, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨P, a⟩, hpa, hr⟩
    exact ⟨P, ((hpairs P a).mp hpa).1, a, ((hpairs P a).mp hpa).2, hr⟩
  · rintro ⟨P, hPP, a, haA, hr⟩
    exact ⟨(P, a), (hpairs P a).mpr ⟨hPP, haA⟩, hr⟩


/-! ## §6 The pairs the compiler iterates -/

/-- The (product, assignment) pairs the compiler iterates: every whitelisted
assignment for every product, kept exactly when the assignment is consistent with
the product (`ruleFor`'s test). This is the list whose elements `build_transitions_for_product`
inserts rules for. -/
def iteratedPairs (tapes : TapeOrder) (products : List MProduct) (as : Assignments) :
    List (MProduct × (Pos → StatePath)) :=
  (products.flatMap (fun P => as.map (fun a => (P, a)))).filter
    (fun pa => pa.1.terms.all
      (fun t => decide (lookupPath tapes (pa.2 t.offset) t.tape = t.state)))

/-- Membership in the iteration list. -/
theorem mem_iteratedPairs {tapes : TapeOrder} {products : List MProduct}
    {as : Assignments} {P : MProduct} {a : Pos → StatePath} :
    (P, a) ∈ iteratedPairs tapes products as ↔
      P ∈ products ∧ a ∈ as ∧
        P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state))
          = true := by
  simp only [iteratedPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨P', hP', a', ha', heq1, heq2⟩, htest⟩
    rw [← heq1, ← heq2] at htest ⊢
    exact ⟨hP', ha', htest⟩
  · rintro ⟨hP, ha, htest⟩
    exact ⟨⟨P, hP, a, ha, rfl, rfl⟩, htest⟩

/-- A rule that `ruleFor` produces comes from a consistent assignment. -/
theorem consistent_of_ruleFor {tapes : TapeOrder} {P : MProduct}
    {a : Pos → StatePath} {R : SRule} (h : ruleFor tapes P a = some R) :
    P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state))
      = true := by
  unfold ruleFor at h
  split at h
  · assumption
  · exact absurd h (by simp)

/-- **`LoopsFillTable` from the iteration list alone**: if the transitions loop
inserts exactly `ruleFor` of the pairs it iterates (and iterates
`iteratedPairs tapes products as`), then the fill is the fold. -/
theorem loopsFillTable_of_iterated (tapes : TapeOrder) {products : List MProduct}
    {as : Assignments} {transitions : List SRule}
    (hmem : ∀ R : SRule, R ∈ transitions ↔
      ∃ pa, pa ∈ iteratedPairs tapes products as ∧ ruleFor tapes pa.1 pa.2 = some R) :
    LoopsFillTable tapes products as transitions (emitSelfWrites as []) := by
  refine ⟨?_, fun _ => Iff.rfl⟩
  intro R
  rw [hmem, mem_emitProducts]
  simp only [List.not_mem_nil, false_or, tableOfAssignments, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨P, a⟩, hpa, hr⟩
    obtain ⟨hP, ha, -⟩ := mem_iteratedPairs.mp hpa
    exact ⟨P, hP, a, ha, hr⟩
  · rintro ⟨P, hP, a, ha, hr⟩
    exact ⟨(P, a), mem_iteratedPairs.mpr ⟨hP, ha, consistent_of_ruleFor hr⟩, hr⟩

end AutomataBuilder.SingleTapeCompilation
