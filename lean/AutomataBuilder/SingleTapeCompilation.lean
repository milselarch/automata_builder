/-
Correctness of the multi-tape -> single-tape compiler
(`MultiTapeBuilder::compile_tapes`).

This module is deliberately **independent of the Aeneas output**: it only uses the
Lean core library (like `AutomataBuilder.CellularAutomata`), so it type-checks
without Mathlib and without `AutomataBuilder.Funs`.

Contents:

* `§1` the data model: multi-tape configurations (a state per `(tape, position)`),
  single-tape configurations (a *state path* per position, i.e. the per-tape
  states at that position, ordered by tape number), and the encoding/decoding maps
  between them (`decode_encode`: encoding is lossless on the tapes of the
  automaton).
* `§2` one simulation step on each side, mirroring
  `MultiTapeAutomata::process_step` (`src/automata/multi_tape_automata.rs`) and
  `SingleTapeAutomata::process_step` (`src/automata/single_tape_automata.rs`).
* `§3` the correspondence `Encodes` and the **proved** theorems `step_commutes` /
  `run_commutes`: if the compiled rule table corresponds to the multi-tape
  product writes at every position, then one simulation step (and hence any
  number of steps) commutes with `encode`.
* `§4` the rules the compiler must emit (`compiledRule`), the **proved** fact that
  such a rule is a function of the state paths it reads
  (`compiledRule_congr` - this is what makes a finite rule table possible at all),
  the agreement condition `SameWritesOn` (no `ConflictingWrite`), the table
  property `CompiledTable`, and the **proved** reduction
  `CompiledTable -> Encodes`.
* `§5` the refinement obligation, stated as a predicate on the emitted rules
  (`EmitsTableOf`: `compile_tapes` emits exactly the rules of the products) rather
  than as a `sorry`. It is a statement about the emitted `List SRule` only - no
  `Result`, no container models, no Aeneas output - and it is *not* asserted: the
  table is constructed explicitly and proved about in
  `AutomataBuilder.SingleTapeCompilationTable` (`emittedTable`, `emitted_pick_sound`,
  `run_commutes_of_table`), where `EmitsTableOf` becomes the one hypothesis that a
  code-level refinement proof has to discharge.
* `§6` a worked example (the hypotheses are satisfiable).
-/

set_option linter.unusedSimpArgs false

namespace AutomataBuilder.SingleTapeCompilation

/-! ## §1 Data model -/

/-- Tape numbers. -/
abbrev TapeNo := Nat
/-- Cell positions; `Int` because tapes extend in both directions. -/
abbrev Pos := Int
/-- A tape cell state (`CellState` in the rust code). -/
abbrev CellState := Nat
/-- The state of a cell that was never written to (`VOID_STATE`). A tape that has
not been allocated reads `VOID` everywhere (`product_satisfies`). -/
abbrev VOID : CellState := 0

/-- A *state path*: the states of all tapes at one position, ordered by tape
number (`StatePath = Vec<MultiTapeState>` in the rust code; the corresponding
single-tape cell state is `MultiTapeStatePathRemap::remap path`). -/
abbrev StatePath := List CellState

/-- A multi-tape configuration: `read tape position`. -/
abbrev MultiTapeConfig := TapeNo → Pos → CellState

/-- A single-tape configuration: the state path at every position. -/
abbrev SingleTapeConfig := Pos → StatePath

/-- The tapes of the automaton, in the order used to build state paths. -/
abbrev TapeOrder := List TapeNo

/-- One input term of a multi-tape product: at scan position `p`, tape `tape` at
position `p + offset` must hold `state`. -/
structure MTerm where
  offset : Pos
  tape : TapeNo
  state : CellState
deriving Repr, DecidableEq

/-- A multi-tape product (one entry of `MultiTapeBuilder::prod_to_state_map`): its
input terms, and the `(tape, state)` pairs written **at the scan position**
(`process_step` writes at `position`, never at an offset). -/
structure MProduct where
  terms : List MTerm
  writes : List (TapeNo × CellState)
deriving Repr

/-- One input term of a compiled single-tape rule: at scan position `p`, the
state path at position `p + offset` must equal `path`. -/
structure STerm where
  offset : Pos
  path : StatePath
deriving Repr, DecidableEq, Inhabited

/-- A compiled single-tape rule: the input state paths and the state path written
at the scan position. -/
structure SRule where
  terms : List STerm
  out : StatePath
deriving Repr, Inhabited

/-- Look up the state of `tape` in a state path. -/
def lookupPath : TapeOrder → StatePath → TapeNo → CellState
  | [], _, _ => VOID
  | _, [], _ => VOID
  | t :: ts, s :: ss, tape => if t = tape then s else lookupPath ts ss tape

/-- Encode a multi-tape configuration as a single-tape one: the path at `p` holds
the state of every tape at `p`. -/
def encodePath (tapes : TapeOrder) (C : MultiTapeConfig) (p : Pos) : StatePath :=
  tapes.map (fun t => C t p)

/-- Encode a whole configuration. -/
def encode (tapes : TapeOrder) (C : MultiTapeConfig) : SingleTapeConfig :=
  fun p => encodePath tapes C p

/-- Decode a single-tape configuration. -/
def decode (tapes : TapeOrder) (S : SingleTapeConfig) : MultiTapeConfig :=
  fun tape p => lookupPath tapes (S p) tape

/-- Looking up a tape in an encoded path returns its state. -/
theorem lookupPath_encodePath {tapes : TapeOrder} (hnodup : tapes.Nodup)
    (C : MultiTapeConfig) (p : Pos) :
    ∀ t ∈ tapes, lookupPath tapes (encodePath tapes C p) t = C t p := by
  induction tapes with
  | nil => intro t ht; exact absurd ht (by simp)
  | cons a as ih =>
    intro t ht
    have ha : a ∉ as := (List.nodup_cons.mp hnodup).1
    have has : as.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [encodePath, List.map_cons]
    by_cases hta : a = t
    · subst hta
      simp [lookupPath]
    · have hne : ¬ (a = t) := hta
      simp only [lookupPath, ite_eq_right hne]
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd rfl hne
      · exact ih has t ht'

/-- Decoding the encoding is the identity on the tapes of the automaton. (For a
tape outside `tapes` the decoded state is `VOID`, so the statement is restricted
to `tapes`.) -/
theorem decode_encode {tapes : TapeOrder} (hnodup : tapes.Nodup) (C : MultiTapeConfig) :
    ∀ t ∈ tapes, ∀ p, decode tapes (encode tapes C) t p = C t p := by
  intro t ht p
  exact lookupPath_encodePath hnodup C p t ht

/-! ## §2 One simulation step on each side -/

/-- Does the multi-tape product `P` match the configuration `C` at scan position
`p`? (Mirrors `MultiTapeAutomata::product_satisfies`.) -/
def mtMatch (C : MultiTapeConfig) (P : MProduct) (p : Pos) : Prop :=
  ∀ t ∈ P.terms, C t.tape (p + t.offset) = t.state

instance (C : MultiTapeConfig) (P : MProduct) (p : Pos) : Decidable (mtMatch C P p) :=
  by unfold mtMatch; infer_instance

/-- The state `P` writes to `tape`: the first `tape ↦ state` entry of the
product's write map (all entries for a tape agree — see `prove_no_conflict` in
`ProductWritesMap`; `SameWritesOn` below is the semantic counterpart). -/
def writeOf : List (TapeNo × CellState) → TapeNo → Option CellState
  | [], _ => none
  | (tape', state) :: rest, tape => if tape' = tape then some state else writeOf rest tape

/-- First-match combination of option values. -/
def orElseOpt : Option CellState → Option CellState → Option CellState
  | some state, _ => some state
  | none, other => other

/-- The state written to `tape` at scan position `p`: the first product that
matches there and writes `tape` wins, which mirrors the `writes_map` of
`MultiTapeAutomata::process_step` (every matching product writes the same state,
so the choice is immaterial — that is `SameWritesOn`). -/
def writeAt (C : MultiTapeConfig) (products : List MProduct) (p : Pos) (tape : TapeNo) :
    Option CellState :=
  match products with
  | [] => none
  | P :: rest =>
    orElseOpt (if mtMatch C P p then writeOf P.writes tape else none)
      (writeAt C rest p tape)

/-- The state of `tape` at scan position `p` after the step: the written state if
the tape is written, the previous state otherwise. -/
def stepState (C : MultiTapeConfig) (products : List MProduct) (p : Pos) (tape : TapeNo) :
    CellState :=
  (writeAt C products p tape).getD (C tape p)

/-- One step of the multi-tape automaton, restricted to the scan range (positions
outside it are unchanged). -/
def mtStep (C : MultiTapeConfig) (products : List MProduct) (inRange : Pos → Prop)
    [DecidablePred inRange] : MultiTapeConfig :=
  fun t p => if inRange p then stepState C products p t else C t p

/-- Does the compiled single-tape rule `R` match the configuration `S` at scan
position `p`? -/
def stMatch (S : SingleTapeConfig) (R : SRule) (p : Pos) : Prop :=
  ∀ t ∈ R.terms, S (p + t.offset) = t.path

instance (S : SingleTapeConfig) (R : SRule) (p : Pos) : Decidable (stMatch S R p) :=
  by unfold stMatch; infer_instance

/-- `seek_trie_match`: the single-tape automaton looks up the rule matching at `p`
in its product trie. Modelled as an abstract `pick` function so that the
simulation theorem does not depend on the trie representation; the generated
implementation has to satisfy `PickMem`, `PickMatch` and `PickComplete`. -/
abbrev Pick := SingleTapeConfig → Pos → Option SRule

/-- One step of the compiled single-tape automaton: the rule found by the trie
writes its output path at the scan position; a position with no matching rule
keeps its state (as in `SingleTapeAutomata::process_step`). -/
def stStep (pick : Pick) (S : SingleTapeConfig) (inRange : Pos → Prop) [DecidablePred inRange] : SingleTapeConfig :=
  fun p =>
    if inRange p then
      match pick S p with
      | some R => R.out
      | none => S p
    else S p

/-! ## §2b The offsets of a product, and the input terms of its rule

`build_transitions_for_product` groups the product's terms by offset
(`offset_tape_states_map: BTreeMap<i64, MultiTapeStatesMap>`) and then, for each offset,
remaps every enumerated state *path* into a single single-tape `Term`
(`_remap_position_state_paths`).  The transition it emits therefore carries **one input term
per offset**, not one per product term: two product terms at the same offset (two tapes read at
the scan position) are already both encoded in that one path, and the path is what the term
holds (`state = remap path`).  The offsets come out in the order in which the offset map
(`offset_tape_states_map: BTreeMap<i64, MultiTapeStatesMap>`) holds its keys, i.e. in
**first-occurrence order of the product's terms**: in the Aeneas model a `BTreeMap` is an
association list whose vacant-entry write-back *appends* the new key
(`TransitionProductSpecs.insertAt`, proved from `BTreeEntrySpecs.entryBack_vacant`), and
`BTreeMap::Iter` walks that list in list order (`ContainersAeneas.Iter.next_eq`).  (In the real
`std` `BTreeMap` the iteration would be ascending; that abstraction choice is Aeneas's, and the
model has to follow *it*, because the emitted transition's term list is compared entry by entry
with `ruleTermsOf`.)

(An earlier version of this module put one `STerm` per *product term* in `compiledRule`, which
duplicates the entry at a repeated offset; the worked example of §6 — a product with two terms
at offset `0` whose compiled rule reads the path `[1, 2]` **once** — is the local witness that
the one-term-per-offset shape is the intended one.) -/

/-- The distinct offsets of a product's input terms, **in first-occurrence order** — the order
in which the Aeneas model of `offset_tape_states_map` holds them, and hence the order in which
`build_transitions_for_product` emits them (see §2b). -/
def offsetsOf (P : MProduct) : List Pos :=
  (P.terms.map (fun t => t.offset)).eraseDups

/-- Membership in the offset list. -/
theorem mem_offsetsOf {P : MProduct} {o : Pos} :
    o ∈ offsetsOf P ↔ ∃ t ∈ P.terms, t.offset = o := by
  simp only [offsetsOf, List.mem_eraseDups, List.mem_map]

/-- The offset of a product term is one of the product's offsets. -/
theorem offsetsOf_mem {P : MProduct} {term : MTerm} (ht : term ∈ P.terms) :
    term.offset ∈ offsetsOf P :=
  mem_offsetsOf.mpr ⟨term, ht, rfl⟩

theorem nodup_eraseDups_aux {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [this]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      have hfil : (as.filter (fun b => !b == a)).length ≤ n := by
        have h1 := List.length_filter_le (fun b => !b == a) as
        simp only [List.length_cons] at hl
        omega
      refine List.nodup_cons.mpr ⟨?_, ih _ hfil⟩
      intro hmem
      rw [List.mem_eraseDups] at hmem
      obtain ⟨-, ha⟩ := List.mem_filter.mp hmem
      simpa using ha

theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux l.length l (Nat.le_refl _)

/-- The offset list has no repetitions (a `BTreeMap`'s key list). -/
theorem offsetsOf_nodup (P : MProduct) : (offsetsOf P).Nodup := by
  simp only [offsetsOf]
  exact nodup_eraseDups _

/-- The input terms of the rule the compiler emits for the product `P`: **one `STerm` per
offset**, holding the state path `f` assigns to that offset. -/
def ruleTermsOf (P : MProduct) (f : Pos → StatePath) : List STerm :=
  (offsetsOf P).map (fun o => { offset := o, path := f o })

/-- `ruleTermsOf` only reads `f` at the product's offsets. -/
theorem ruleTermsOf_congr {P : MProduct} {f g : Pos → StatePath}
    (h : ∀ o, o ∈ offsetsOf P → f o = g o) :
    ruleTermsOf P f = ruleTermsOf P g := by
  simp only [ruleTermsOf]
  exact List.map_congr_left (fun a ha => by rw [h a ha])

/-- Membership in a rule's input terms, for the one-term-per-offset shape. -/
theorem mem_ruleTermsOf {P : MProduct} {f : Pos → StatePath} {t : STerm} :
    t ∈ ruleTermsOf P f ↔ t.offset ∈ offsetsOf P ∧ f t.offset = t.path := by
  simp only [ruleTermsOf, List.mem_map]
  constructor
  · rintro ⟨o, ho, rfl⟩; exact ⟨ho, rfl⟩
  · rintro ⟨ho, hf⟩
    refine ⟨t.offset, ho, ?_⟩
    cases t with
    | mk off path => simp_all

/-! ## §3 The correspondence hypothesis and the simulation theorems -/

/-- `R` reads the state paths that `C` has at the offsets of `P`'s terms (one term per
offset — see §2b). -/
def ReadsProduct (tapes : TapeOrder) (C : MultiTapeConfig) (R : SRule) (P : MProduct)
    (p : Pos) : Prop :=
  R.terms = ruleTermsOf P (fun o => encodePath tapes C (p + o))

/-- `R` writes the encoded post-step path of `C` at `p`. -/
def WritesStep (tapes : TapeOrder) (C : MultiTapeConfig) (products : List MProduct)
    (R : SRule) (p : Pos) : Prop :=
  R.out = encodePath tapes (fun t _ => stepState C products p t) p

/-- **The property the compiler has to establish**, for one configuration and one
position:

* *soundness*: every rule of the emitted table that matches the encoded
  configuration at `p` writes exactly the encoded post-step path;
* *completeness*: at least one rule matches at `p`.

Soundness alone is not enough for the commuting square: `stStep` writes whichever
rule the trie finds, so all matching rules must agree on the output — which is
exactly why `compile_tapes` builds the whitelists, the priority ordering and the
"same writes" covering products. -/
def EncodesAt (tapes : TapeOrder) (C : MultiTapeConfig) (products : List MProduct)
    (rules : List SRule) (p : Pos) : Prop :=
  (∀ R, R ∈ rules → stMatch (encode tapes C) R p → WritesStep tapes C products R p)
    ∧ (∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p)

/-- `Encodes` holds at every position of the scan range. -/
def Encodes (tapes : TapeOrder) (C : MultiTapeConfig) (products : List MProduct)
    (rules : List SRule) (inRange : Pos → Prop) : Prop :=
  ∀ p, inRange p → EncodesAt tapes C products rules p

/-- The rule returned by `pick` comes from the emitted table. -/
def PickMem (pick : Pick) (rules : List SRule) : Prop :=
  ∀ (S : SingleTapeConfig) (p : Pos) (R : SRule), pick S p = some R → R ∈ rules

/-- The rule returned by `pick` actually matches. -/
def PickMatch (pick : Pick) : Prop :=
  ∀ (S : SingleTapeConfig) (p : Pos) (R : SRule), pick S p = some R → stMatch S R p

/-- `pick` finds a rule whenever one matches (the trie is complete). -/
def PickComplete (pick : Pick) (rules : List SRule) : Prop :=
  ∀ (S : SingleTapeConfig) (p : Pos), (∃ R, R ∈ rules ∧ stMatch S R p) →
    ∃ R, pick S p = some R

/-- The encoded post-step path, spelled out. -/
theorem encode_mtStep {tapes : TapeOrder} (C : MultiTapeConfig) (products : List MProduct)
    (inRange : Pos → Prop) [DecidablePred inRange] (p : Pos) (hp : inRange p) :
    encode tapes (mtStep C products inRange) p =
      encodePath tapes (fun t _ => stepState C products p t) p := by
  simp only [encode, encodePath, mtStep, ite_eq_left hp]

/-- **One simulation step commutes with the encoding.** -/
theorem step_commutes {tapes : TapeOrder} {C : MultiTapeConfig} {products : List MProduct}
    {rules : List SRule} {inRange : Pos → Prop} [DecidablePred inRange] {pick : Pick} (hmem : PickMem pick rules)
    (hmatch : PickMatch pick) (hcompl : PickComplete pick rules)
    (henc : Encodes tapes C products rules inRange) :
    stStep pick (encode tapes C) inRange = encode tapes (mtStep C products inRange) := by
  funext p
  by_cases hp : inRange p
  · obtain ⟨hsound, hcomplete⟩ := henc p hp
    obtain ⟨R₀, hR₀⟩ := hcompl (encode tapes C) p hcomplete
    cases hpick : pick (encode tapes C) p with
    | none => rw [hpick] at hR₀; exact absurd hR₀ (by simp)
    | some R =>
      have hout : WritesStep tapes C products R p :=
        hsound R (hmem _ _ _ hpick) (hmatch _ _ _ hpick)
      have hstep := encode_mtStep (tapes := tapes) C products inRange p hp
      simp only [stStep, hpick, ite_eq_left hp]
      rw [hout, hstep]
  · have hpoint : ∀ t, mtStep C products inRange t p = C t p := by
      intro t
      simp only [mtStep]
      split
      · next h => exact absurd h hp
      · rfl
    have hstep : encode tapes (mtStep C products inRange) p = encode tapes C p := by
      simp only [encode, encodePath]
      have hfun : (fun t => mtStep C products inRange t p) = (fun t => C t p) := funext hpoint
      rw [hfun]
    simp only [stStep]
    split
    · next h => exact absurd h hp
    · next _ => exact hstep.symm

/-- `n` multi-tape steps. -/
def runMT (products : List MProduct) (inRange : Pos → Prop) [DecidablePred inRange] :
    Nat → MultiTapeConfig → MultiTapeConfig
  | 0, C => C
  | n + 1, C => mtStep (runMT products inRange n C) products inRange

/-- `n` single-tape steps. -/
def runST (pick : Pick) (inRange : Pos → Prop) [DecidablePred inRange] :
    Nat → SingleTapeConfig → SingleTapeConfig
  | 0, S => S
  | n + 1, S => stStep pick (runST pick inRange n S) inRange

/-- **`n` simulation steps commute with the encoding**, as long as `Encodes` holds
at every intermediate configuration. -/
theorem run_commutes (tapes : TapeOrder) (products : List MProduct) (rules : List SRule)
    (inRange : Pos → Prop) [DecidablePred inRange] (pick : Pick) (hmem : PickMem pick rules)
    (hmatch : PickMatch pick) (hcompl : PickComplete pick rules) (n : Nat)
    (C₀ : MultiTapeConfig)
    (hstep : ∀ k, k < n → Encodes tapes (runMT products inRange k C₀) products rules inRange) :
    runST pick inRange n (encode tapes C₀) = encode tapes (runMT products inRange n C₀) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep' : ∀ j, j < k →
        Encodes tapes (runMT products inRange j C₀) products rules inRange :=
      fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self k))
    simp only [runMT, runST]
    rw [ih hstep']
    exact step_commutes hmem hmatch hcompl (hstep k (Nat.lt_succ_self k))

/-! ## §4 What the compiler has to emit, and the table-level obligation

§3 reduced the correctness of the compiled automaton to `Encodes`, a property of
the two *rule tables*. This section reduces it once more, to a statement about
the emitted table that mentions neither `Result`, nor the container models, nor
the Aeneas output: `CompiledTable` (which rules the table must contain) plus
`SameWritesOn` (that the matching products agree, i.e. that no
`AutomataError::ConflictingWrite` is hit). Everything else is proved.
-/

/-- The state path the compiler emits for the product `P` at scan position `p`:
`P`'s writes applied to the current path. -/
def outPath (tapes : TapeOrder) (C : MultiTapeConfig) (P : MProduct) (p : Pos) : StatePath :=
  encodePath tapes (fun tape _ => (writeOf P.writes tape).getD (C tape p)) p

/-- The writes of a product applied to a state path: the state path a compiled
rule writes when it reads `path` at offset `0`. Unlike `outPath` it mentions no
configuration, which is the point: the output of a rule must be a function of the
paths the rule *reads* (otherwise no finite table of rules could represent the
automaton). -/
def applyWritesToPath (tapes : TapeOrder) (path : StatePath)
    (writes : List (TapeNo × CellState)) : StatePath :=
  tapes.map (fun tape => (writeOf writes tape).getD (lookupPath tapes path tape))

/-- `outPath` sees the configuration only through the encoded path at `p`. -/
theorem outPath_eq_applyWritesToPath {tapes : TapeOrder} (hnodup : tapes.Nodup)
    (C : MultiTapeConfig) (P : MProduct) (p : Pos) :
    outPath tapes C P p = applyWritesToPath tapes (encodePath tapes C p) P.writes := by
  simp only [outPath, applyWritesToPath, encodePath]
  apply List.map_congr_left
  intro tape hmem
  have h := lookupPath_encodePath hnodup C p tape hmem
  simp only [encodePath] at h
  rw [h]

/-- The rule the compiler emits for the product `P` matched at scan position `p`:
it reads the encoded state paths at the offsets of `P`'s input terms and writes
`outPath` (this is what `build_transitions_for_product` in
`src/automata/multi_tape_builder.rs` has to produce). -/
def compiledRule (tapes : TapeOrder) (C : MultiTapeConfig) (P : MProduct) (p : Pos) : SRule :=
  { terms := ruleTermsOf P (fun o => encodePath tapes C (p + o)),
    out := outPath tapes C P p }

/-- `compiledRule` reads exactly the product's input terms (definitional). -/
theorem compiledRule_reads (tapes : TapeOrder) (C : MultiTapeConfig) (P : MProduct) (p : Pos) :
    ReadsProduct tapes C (compiledRule tapes C P p) P p := rfl

/-- `compiledRule` matches the encoded configuration wherever the product matches. -/
theorem compiledRule_matches {tapes : TapeOrder} {C : MultiTapeConfig} {P : MProduct} {p : Pos}
    (_h : mtMatch C P p) : stMatch (encode tapes C) (compiledRule tapes C P p) p := by
  intro term hterm
  simp only [compiledRule, ruleTermsOf, List.mem_map] at hterm
  obtain ⟨o, -, hto⟩ := hterm
  cases hto
  simp [encode, encodePath]

/-- **A compiled rule is a function of the state paths it reads.** Two
configurations that agree on the encoded path at offset `0` and at the offsets of
the product's terms produce the *same* rule. This is what makes it possible for
`compile_tapes` to emit a finite table of rules at all: the rule for a product is
determined by the (finitely many) paths it reads. -/
theorem compiledRule_congr {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {C₁ C₂ : MultiTapeConfig} {P : MProduct} {p : Pos}
    (h0 : encodePath tapes C₁ p = encodePath tapes C₂ p)
    (hterms : ∀ t ∈ P.terms, encodePath tapes C₁ (p + t.offset) = encodePath tapes C₂ (p + t.offset)) :
    compiledRule tapes C₁ P p = compiledRule tapes C₂ P p := by
  have hout : outPath tapes C₁ P p = outPath tapes C₂ P p := by
    rw [outPath_eq_applyWritesToPath hnodup, outPath_eq_applyWritesToPath hnodup, h0]
  have hterms' : ruleTermsOf P (fun o => encodePath tapes C₁ (p + o))
      = ruleTermsOf P (fun o => encodePath tapes C₂ (p + o)) := by
    refine ruleTermsOf_congr (fun o ho => ?_)
    obtain ⟨t, ht, rfl⟩ := mem_offsetsOf.mp ho
    exact hterms t ht
  simp only [compiledRule]
  rw [hterms', hout]

/-- The rule that a table entry is built from: given an assignment of a state path
to every offset of the product's terms, the entry exists iff the assignment is
consistent with the product's input terms, and it writes `applyWritesToPath`.
This is the shape of every rule that `build_transitions_for_product` emits. -/
def ruleFor (tapes : TapeOrder) (P : MProduct) (a : Pos → StatePath) : Option SRule :=
  if P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) then
    some { terms := ruleTermsOf P a, out := applyWritesToPath tapes (a 0) P.writes }
  else none

/-- **A table entry is the rule of the matching product.** If the assignment gives
the encoded state paths of `C` at the product's offsets (and offset `0`), then the
entry built from it is exactly the rule `compiledRule` that §4 reasons about. This
is the crux of the *shape* half of `CompiledTable`, and it is the reason the
compiler only has to enumerate the state paths (not the configurations). -/
theorem ruleFor_eq_compiledRule {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {C : MultiTapeConfig} {P : MProduct} {p : Pos} {a : Pos → StatePath}
    (htapes : ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hmatch : mtMatch C P p)
    (h0 : a 0 = encodePath tapes C p)
    (ha : ∀ o, o ∈ offsetsOf P → a o = encodePath tapes C (p + o)) :
    ruleFor tapes P a = some (compiledRule tapes C P p) := by
  have htest : P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state))
      = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [decide_eq_true_eq, ha t.offset (offsetsOf_mem ht),
      lookupPath_encodePath hnodup C (p + t.offset) t.tape (htapes t ht)]
    exact hmatch t ht
  have hterms : ruleTermsOf P a = ruleTermsOf P (fun o => encodePath tapes C (p + o)) :=
    ruleTermsOf_congr ha
  have hout : applyWritesToPath tapes (a 0) P.writes = outPath tapes C P p := by
    rw [h0, ← outPath_eq_applyWritesToPath hnodup]
  simp only [ruleFor, htest, if_true]
  simp only [compiledRule]
  rw [hterms, hout]

/-- A finite set of state-path assignments, one path per offset. -/
abbrev Assignments := List (Pos → StatePath)

/-- The table built from a finite set of path assignments: for every product, every
assignment that is consistent with the product's input terms gives one rule. This
is the shape of the table `compile_tapes` builds (the assignments are the
whitelisted path combinations of `build_whitelist_overlaps`). -/
def tableOfAssignments (tapes : TapeOrder) (as : Assignments) (products : List MProduct) :
    List SRule :=
  products.flatMap (fun P => as.filterMap (fun a => ruleFor tapes P a))

/-- A table entry whose assignment matches the encoded paths also matches the
product. -/
theorem mtMatch_of_ruleFor {tapes : TapeOrder} (hnodup : tapes.Nodup) {P : MProduct}
    {a : Pos → StatePath} {p : Pos} {C : MultiTapeConfig} {R : SRule}
    (htapes : ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hr : ruleFor tapes P a = some R)
    (ha : ∀ t ∈ P.terms, a t.offset = encodePath tapes C (p + t.offset)) :
    mtMatch C P p := by
  have htest : P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state))
      = true := by
    unfold ruleFor at hr
    split at hr
    · assumption
    · simp at hr
  rw [List.all_eq_true] at htest
  intro t ht
  have h := htest t ht
  rw [decide_eq_true_eq] at h
  rw [ha t ht, lookupPath_encodePath hnodup C (p + t.offset) t.tape (htapes t ht)] at h
  exact h

/-- The terms of a table entry are the terms of its product with the assigned
paths. -/
theorem terms_of_ruleFor {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {R : SRule} (hr : ruleFor tapes P a = some R) :
    R.terms = ruleTermsOf P a := by
  unfold ruleFor at hr
  split at hr
  · simp only [Option.some.injEq] at hr
    rw [← hr]
  · simp at hr

/-- **The shape half of `CompiledTable`, for a table built from assignments.** Every
rule of such a table that matches the encoded configuration at `p` is the rule of a
product matching at `p` — provided each product constrains offset `0` (which is how
`compile_tapes` keeps the untouched tapes of the written path) and the assignment
set is consistent (it only contains assignments whose paths agree with the encoding
where the product's terms look; that is the *coverage* hypothesis
`hcover` below, the part that depends on the overlap analysis). -/
theorem shape_of_tableOfAssignments {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {C : MultiTapeConfig} {p : Pos} {products : List MProduct} {as : Assignments}
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P) :
    ∀ R, R ∈ tableOfAssignments tapes as products → stMatch (encode tapes C) R p →
      ∃ P, P ∈ products ∧ mtMatch C P p ∧ R = compiledRule tapes C P p := by
  intro R hR hm
  simp only [tableOfAssignments, List.mem_flatMap] at hR
  obtain ⟨P, hP, hR⟩ := hR
  simp only [List.mem_filterMap] at hR
  obtain ⟨a, -, hRa⟩ := hR
  have hterms := terms_of_ruleFor hRa
  -- `a` agrees with the encoding at every offset of the product
  have hall : ∀ o, o ∈ offsetsOf P → a o = encodePath tapes C (p + o) := by
    intro o ho
    have hmem : ({ offset := o, path := a o } : STerm) ∈ R.terms := by
      rw [hterms, ruleTermsOf]
      exact List.mem_map_of_mem ho
    have := (hm _ hmem).symm
    simpa [encode, encodePath] using this
  have hon : ∀ t ∈ P.terms, a t.offset = encodePath tapes C (p + t.offset) :=
    fun t ht => hall t.offset (offsetsOf_mem ht)
  have hcompiled : ruleFor tapes P a = some (compiledRule tapes C P p) :=
    ruleFor_eq_compiledRule hnodup (htapes P hP) (mtMatch_of_ruleFor hnodup (htapes P hP) hRa hon)
      (by simpa using hall 0 (hzero P hP)) hall
  rw [hRa] at hcompiled
  simp only [Option.some.injEq] at hcompiled
  exact ⟨P, hP, mtMatch_of_ruleFor hnodup (htapes P hP) hRa hon, hcompiled⟩

/-- `Covers`, for one configuration: the whitelisted assignments contain the encoded
state paths at the offsets the products read (this is the per-configuration form
that the whitelist argument produces, see `AutomataBuilder.SingleTapeCompilationCoverage`). -/
def CoversAt (tapes : TapeOrder) (products : List MProduct) (as : Assignments)
    (C : MultiTapeConfig) : Prop :=
  ∀ (p : Pos) (P : MProduct), P ∈ products →
    ∃ a, a ∈ as ∧ ∀ o, o ∈ offsetsOf P → a o = encodePath tapes C (p + o)

/-- The offset-`0` variant, used by the neutral rules. -/
def Covers0At (tapes : TapeOrder) (as : Assignments) (C : MultiTapeConfig) : Prop :=
  ∀ p : Pos, ∃ a, a ∈ as ∧ a 0 = encodePath tapes C p

/-- `Covers`: the per-configuration form at every configuration. -/
def Covers (tapes : TapeOrder) (products : List MProduct) (as : Assignments) : Prop :=
  ∀ C, CoversAt tapes products as C

/-- **The total half of `CompiledTable`, for a table built from assignments**: if a
product matches at `p`, its rule is in the table (given coverage). -/
theorem total_of_tableOfAssignments {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {as : Assignments} (hcov : Covers tapes products as)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P) {C : MultiTapeConfig} {p : Pos}
    (hmatch : ∃ P, P ∈ products ∧ mtMatch C P p) :
    ∃ R, R ∈ tableOfAssignments tapes as products ∧ stMatch (encode tapes C) R p := by
  obtain ⟨P, hP, hm⟩ := hmatch
  obtain ⟨a, has, ha⟩ := hcov C p P hP
  have hcompiled : ruleFor tapes P a = some (compiledRule tapes C P p) :=
    ruleFor_eq_compiledRule hnodup (htapes P hP) hm (by simpa using ha 0 (hzero P hP)) ha
  refine ⟨compiledRule tapes C P p, ?_, compiledRule_matches hm⟩
  simp only [tableOfAssignments, List.mem_flatMap]
  refine ⟨P, hP, ?_⟩
  simp only [List.mem_filterMap]
  exact ⟨a, has, hcompiled⟩

/-- The part of `CompiledTable` that the *product* rules account for: every rule of
the table that matches at `p` is the rule of a matching product, and every matching
product has its rule in the table. (The `neutral` clause of `CompiledTable` — a rule
that writes the path back when nothing matches — additionally needs the priority
ordering, since a neutral rule must not win over a product rule; that is the
`TransitionPriority` part of `compile_tapes`.) -/
def ProductTableOk (tapes : TapeOrder) (products : List MProduct) (rules : List SRule) :
    Prop :=
  ∀ (C : MultiTapeConfig) (p : Pos),
    (∀ R, R ∈ rules → stMatch (encode tapes C) R p →
        ∃ P, P ∈ products ∧ mtMatch C P p ∧ R = compiledRule tapes C P p)
    ∧ ((∃ P, P ∈ products ∧ mtMatch C P p) → ∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p)

/-- **A table built from assignments is the product table**, given coverage: this is
`ProductTableOk` for `tableOfAssignments`, proved from the shape
(`shape_of_tableOfAssignments`) and totality (`total_of_tableOfAssignments`) halves.
What is left of `CompiledTable` after this lemma is exactly the neutral/priority
part and the coverage hypothesis. -/
theorem productTableOk_of_assignments {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {as : Assignments} (hcov : Covers tapes products as)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P) :
    ProductTableOk tapes products (tableOfAssignments tapes as products) := by
  intro C p
  exact ⟨shape_of_tableOfAssignments hnodup htapes hzero,
    fun hmatch => total_of_tableOfAssignments hnodup hcov htapes hzero hmatch⟩

/-- **The product-table property transfers along membership equality.** This is
the form a proof about the compiler's loops delivers: the table it fills (by
iterating the products and the whitelisted assignments and `insert`ing the result
of `ruleFor`) has exactly the same members as `tableOfAssignments`. Everything else
is then `productTableOk_of_assignments`. -/
theorem productTableOk_of_members {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {rules : List SRule} {as : Assignments}
    (hmem : ∀ R, R ∈ rules ↔ R ∈ tableOfAssignments tapes as products)
    (hcov : Covers tapes products as)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P) :
    ProductTableOk tapes products rules := by
  intro C p
  obtain ⟨hshape, htotal⟩ :=
    productTableOk_of_assignments (tapes := tapes) hnodup hcov htapes hzero C p
  refine ⟨?_, ?_⟩
  · intro R hR hm
    exact hshape R ((hmem R).mp hR) hm
  · intro hmatch
    obtain ⟨R, hR, hm⟩ := htotal hmatch
    exact ⟨R, (hmem R).mpr hR, hm⟩

/-- All products matching at a position of `C` agree on every tape: the "same
writes" condition that `compile_tapes` establishes with
`build_product_same_writes_map` and the covering products, and exactly what rules
out `AutomataError::ConflictingWrite` in `process_step`. It is stated per
configuration, because the compiler only rules out conflicts for the
configurations that the automaton can reach (the overlap whitelists). -/
def SameWritesOn (products : List MProduct) (C : MultiTapeConfig) : Prop :=
  ∀ (p : Pos) (tape : TapeNo) (P₁ : MProduct),
    P₁ ∈ products → mtMatch C P₁ p →
    ∀ P₂, P₂ ∈ products → mtMatch C P₂ p →
      writeOf P₁.writes tape = writeOf P₂.writes tape

/-- `SameWritesOn` restricts to the tail of the product list. -/
theorem SameWritesOn.sub {products : List MProduct} {C : MultiTapeConfig}
    (h : SameWritesOn products C) {P : MProduct} {rest : List MProduct}
    (hcons : products = P :: rest) : SameWritesOn rest C := by
  subst hcons
  intro p tape P₁ h₁ hm₁ P₂ h₂ hm₂
  exact h p tape P₁ (List.mem_cons_of_mem _ h₁) hm₁ P₂ (List.mem_cons_of_mem _ h₂) hm₂

/-- A matching product's write is the write of the step. -/
theorem writeAt_of_mem {C : MultiTapeConfig} {p : Pos} {products : List MProduct}
    (hw : SameWritesOn products C) {P : MProduct} (hmem : P ∈ products) (hmatch : mtMatch C P p)
    {tape : TapeNo} {state : CellState} (hwrite : writeOf P.writes tape = some state) :
    writeAt C products p tape = some state := by
  induction products with
  | nil => exact absurd hmem (by simp)
  | cons Q rest ih =>
    have hw' : SameWritesOn rest C := SameWritesOn.sub hw rfl
    show orElseOpt (if mtMatch C Q p then writeOf Q.writes tape else none)
      (writeAt C rest p tape) = some state
    by_cases hQ : mtMatch C Q p
    · rw [ite_eq_left hQ]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hwrite]
        rfl
      · have heq : writeOf Q.writes tape = writeOf P.writes tape :=
          (hw p tape P (List.mem_cons_of_mem Q hmem') hmatch Q (List.mem_cons_self) hQ).symm
        rw [heq, hwrite]
        rfl
    · rw [ite_eq_right hQ]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd hmatch hQ
      · exact ih hw' hmem'

/-- If no matching product writes `tape`, the step writes nothing there. -/
theorem writeAt_none {C : MultiTapeConfig} {p : Pos} {tape : TapeNo} :
    ∀ {products : List MProduct},
      (∀ P, P ∈ products → mtMatch C P p → writeOf P.writes tape = none) →
      writeAt C products p tape = none := by
  intro products
  induction products with
  | nil => intro _; rfl
  | cons Q rest ih =>
    intro h
    show orElseOpt (if mtMatch C Q p then writeOf Q.writes tape else none)
      (writeAt C rest p tape) = none
    by_cases hQ : mtMatch C Q p
    · rw [ite_eq_left hQ, h Q (List.mem_cons_self) hQ]
      exact ih (fun P hmem hm => h P (List.mem_cons_of_mem _ hmem) hm)
    · rw [ite_eq_right hQ]
      exact ih (fun P hmem hm => h P (List.mem_cons_of_mem _ hmem) hm)

/-- The write of a step comes from a matching product (`process_step` only writes
what a satisfied product says). -/
theorem writeAt_some {C : MultiTapeConfig} {p : Pos} {tape : TapeNo} {s : CellState} :
    ∀ {products : List MProduct}, writeAt C products p tape = some s →
      ∃ P, P ∈ products ∧ mtMatch C P p ∧ writeOf P.writes tape = some s := by
  intro products
  induction products with
  | nil => intro h; simp [writeAt] at h
  | cons Q rest ih =>
    intro h
    simp only [writeAt, orElseOpt] at h
    by_cases hQ : mtMatch C Q p
    · rw [ite_eq_left hQ] at h
      cases hw : writeOf Q.writes tape with
      | some s' =>
        rw [hw] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨Q, List.mem_cons_self, hQ, hw⟩
      | none =>
        rw [hw] at h
        obtain ⟨P, hmem, hm, hwr⟩ := ih h
        exact ⟨P, List.mem_cons_of_mem _ hmem, hm, hwr⟩
    · rw [ite_eq_right hQ] at h
      obtain ⟨P, hmem, hm, hwr⟩ := ih h
      exact ⟨P, List.mem_cons_of_mem _ hmem, hm, hwr⟩

/-- If no product matches at `p`, the step writes nothing there. -/
theorem writeAt_of_no_match {C : MultiTapeConfig} {p : Pos} {tape : TapeNo} :
    ∀ {products : List MProduct}, (∀ P, P ∈ products → ¬ mtMatch C P p) →
      writeAt C products p tape = none := by
  intro products
  induction products with
  | nil => intro _; rfl
  | cons Q rest ih =>
    intro h
    show orElseOpt (if mtMatch C Q p then writeOf Q.writes tape else none)
      (writeAt C rest p tape) = none
    rw [ite_eq_right (h Q List.mem_cons_self)]
    exact ih (fun P hmem hm => h P (List.mem_cons_of_mem _ hmem) hm)

/-- The step state is exactly the state the compiled rule for `P` writes. -/
theorem stepState_eq_outPath {C : MultiTapeConfig} {products : List MProduct} {p : Pos}
    (hw : SameWritesOn products C) {P : MProduct} (hmem : P ∈ products) (hmatch : mtMatch C P p) :
    ∀ tape : TapeNo, stepState C products p tape = (writeOf P.writes tape).getD (C tape p) := by
  intro tape
  simp only [stepState]
  cases h : writeOf P.writes tape with
  | none =>
    have hnone : writeAt C products p tape = none :=
      writeAt_none (products := products) (fun P' hmem' hmatch' => by
        have heq := hw p tape P' hmem' hmatch' P hmem hmatch
        rw [heq]; exact h)
    simp [hnone]
  | some state =>
    have hsome : writeAt C products p tape = some state :=
      writeAt_of_mem hw hmem hmatch h
    simp [hsome]

/-- The emitted table is the table of the products, and it covers every position:

* *shape*: every rule that matches the encoded configuration at `p` is the rule of
  a product that matches at `p` (no unrelated rule can fire);
* *total*: if a product matches at `p`, its rule is in the table;
* *neutral*: if no product matches, a rule writing the path back unchanged is in
  the table (`build_self_writes_map` / `insert_neutral_product`).

This is a statement about `compile_tapes`' *output*: it mentions the emitted
`rules` and the input `products`, but not the algorithm that produced them. -/
def CompiledTable (tapes : TapeOrder) (products : List MProduct) (rules : List SRule) : Prop :=
  ∀ (C : MultiTapeConfig) (p : Pos),
    (∀ R, R ∈ rules → stMatch (encode tapes C) R p →
        ∃ P, P ∈ products ∧ mtMatch C P p ∧ R = compiledRule tapes C P p)
    ∧ ((∃ P, P ∈ products ∧ mtMatch C P p) →
        ∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p)
    ∧ ((∀ P, P ∈ products → ¬ mtMatch C P p) →
        ∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p ∧ R.out = encode tapes C p)

/-- **`EncodesAt` follows from the table statement.** -/
theorem encodesAt_of_compiledTable {tapes : TapeOrder} {products : List MProduct}
    {rules : List SRule} {C : MultiTapeConfig} {p : Pos}
    (htable : (∀ R, R ∈ rules → stMatch (encode tapes C) R p →
        ∃ P, P ∈ products ∧ mtMatch C P p ∧ R = compiledRule tapes C P p)
      ∧ ((∃ P, P ∈ products ∧ mtMatch C P p) → ∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p)
      ∧ ((∀ P, P ∈ products → ¬ mtMatch C P p) →
        ∃ R, R ∈ rules ∧ stMatch (encode tapes C) R p ∧ R.out = encode tapes C p))
    (hw : SameWritesOn products C) :
    EncodesAt tapes C products rules p := by
  obtain ⟨hshape, htotal, hneutral⟩ := htable
  refine ⟨?_, ?_⟩
  · intro R hR hmatch
    obtain ⟨P, hmem, hmatchP, rfl⟩ := hshape R hR hmatch
    simp only [WritesStep, compiledRule, outPath, encodePath]
    have hf : (fun t => (writeOf P.writes t).getD (C t p)) =
        fun t => stepState C products p t :=
      funext (fun t => (stepState_eq_outPath hw hmem hmatchP t).symm)
    rw [hf]
  · by_cases hmatch : ∃ P, P ∈ products ∧ mtMatch C P p
    · exact htotal hmatch
    · obtain ⟨R, hR, hm, -⟩ := hneutral (fun P hmem hm => hmatch ⟨P, hmem, hm⟩)
      exact ⟨R, hR, hm⟩

/-- **The table statement gives `Encodes` at every position.** -/
theorem encodes_of_compiledTable {tapes : TapeOrder} {products : List MProduct}
    {rules : List SRule} (h : CompiledTable tapes products rules)
    {C : MultiTapeConfig} (hw : SameWritesOn products C) :
    Encodes tapes C products rules (fun _ => True) := by
  intro p _
  exact encodesAt_of_compiledTable (h C p) hw

/-! ## §5 The refinement obligation

`compile_tapes` emits a rule table. §4 shows: *if* that table is the table of the
products, then the compiled single-tape automaton simulates the multi-tape one.
What is left is the connection to the algorithm.

An earlier version of this file named that table with an `opaque Emitted` and
carried a `sorry` for "`compile_tapes` emits it" — an assumption in disguise.
Instead the table is **constructed** in `AutomataBuilder.SingleTapeCompilationTable`:
`emittedTable` / `emittedRules` give its contents explicitly
(`tableOfAssignments` below, plus the neutral rules of `build_self_writes_map` with
their lower `TransitionPriority`), and `emitted_pick_sound`, `pickTable_mem`,
`pickTable_complete`, `step_commutes_of_pickGood` and `run_commutes_of_table` are
proved about that construction, `sorry`-free.

What remains is therefore a *hypothesis*, not a theorem: that the Rust loop
(`build_overlaps_fsm`, the overlap whitelists, `build_transitions_for_product` and
the priority ordering) emits exactly those rules. `EmitsTableOf` below is that
statement, and `productTableOk_of_emitsTableOf` is the (proved) transfer from it to
the table property of §4. -/

/-- The refinement obligation: `rules` is exactly the table of the products, i.e.
`compile_tapes` emits one rule per (product, assignment) pair and nothing else.

The neutral rules that `build_self_writes_map` adds are *not* part of this
predicate; they are the extra entries of `emittedTable` in
`AutomataBuilder.SingleTapeCompilationTable`, which handles them. -/
def EmitsTableOf (tapes : TapeOrder) (as : Assignments) (products : List MProduct)
    (rules : List SRule) : Prop :=
  ∀ R, R ∈ rules ↔ R ∈ tableOfAssignments tapes as products

/-- **`ProductTableOk` from the refinement obligation** — i.e. the transfer that a
code-level proof of `EmitsTableOf` composes with. -/
theorem productTableOk_of_emitsTableOf {tapes : TapeOrder} (hnodup : tapes.Nodup)
    {products : List MProduct} {rules : List SRule} {as : Assignments}
    (hemit : EmitsTableOf tapes as products rules)
    (hcov : Covers tapes products as)
    (htapes : ∀ P, P ∈ products → ∀ t ∈ P.terms, t.tape ∈ tapes)
    (hzero : ∀ P, P ∈ products → (0 : Pos) ∈ offsetsOf P) :
    ProductTableOk tapes products rules :=
  productTableOk_of_members hnodup hemit hcov htapes hzero

/-! ## §6 A worked example (the hypotheses are satisfiable) -/

/-- Two tapes, one multi-tape product: at offset `0` tape `0` must hold `1` and
tape `1` must hold `2`, and the product writes `3` to tape `0` and `4` to tape
`1`. -/
def exampleProduct : MProduct :=
  { terms := [{ offset := 0, tape := 0, state := 1 }, { offset := 0, tape := 1, state := 2 }],
    writes := [(0, 3), (1, 4)] }

def exampleProducts : List MProduct := [exampleProduct]

/-- The "compiled" single-tape table for `exampleProducts`: one rule reading the
path `[1, 2]` at offset `0` and writing `[3, 4]`. -/
def exampleRule : SRule :=
  { terms := [{ offset := 0, path := [1, 2] }], out := [3, 4] }

def exampleRules : List SRule := [exampleRule]

/-- A configuration which matches the product at every position. -/
def exampleConfig : MultiTapeConfig := fun t _ => if t = 0 then 1 else 2

/-- **The worked example is exactly what `ruleFor` builds.**  The product constrains *two*
tapes at offset `0`, and the rule `ruleFor` emits has **one** single-tape term there — the state
path `[1, 2]`, which already carries both tapes' states.  (Before the §2b change `ruleFor`
emitted that term twice, once per product term, which is not what
`_remap_position_state_paths`/`build_transitions_for_product` produce.) -/
theorem exampleRule_eq_ruleFor :
    ruleFor [0, 1] exampleProduct (fun _ => [1, 2]) = some exampleRule := by
  have htest : exampleProduct.terms.all
      (fun t => decide (lookupPath [0, 1] ((fun _ => [1, 2]) t.offset) t.tape = t.state))
        = true := by
    simp [exampleProduct, lookupPath]
  have h1 : (exampleProduct.terms.map (fun t => t.offset) : List Pos) = [0, 0] := by
    simp [exampleProduct]
  have hoff : offsetsOf exampleProduct = [0] := by
    simp only [offsetsOf, h1]
    rw [List.eraseDups_cons]; simp
  have hout : applyWritesToPath [0, 1] ((fun _ => [1, 2]) 0) exampleProduct.writes = [3, 4] := by
    simp [applyWritesToPath, writeOf, exampleProduct]
  simp only [ruleFor, if_pos htest, exampleRule, ruleTermsOf, hoff, hout, List.map_cons,
    List.map_nil]

/-- The same, in the form §4 uses: the compiled rule of the example configuration *is*
`exampleRule`, so `ruleFor` and `compiledRule` agree on the example (as
`ruleFor_eq_compiledRule` says they must). -/
theorem exampleRule_eq_compiledRule (p : Pos) :
    compiledRule [0, 1] exampleConfig exampleProduct p = exampleRule := by
  have htest : exampleProduct.terms.all
      (fun t => decide (lookupPath [0, 1]
        ((fun o => encodePath [0, 1] exampleConfig (p + o)) t.offset) t.tape = t.state))
        = true := by
    simp [exampleProduct, lookupPath, encodePath, exampleConfig]
  have hpath : (fun o : Pos => encodePath [0, 1] exampleConfig (p + o)) = (fun _ => [1, 2]) := by
    funext o
    simp [encodePath, exampleConfig]
  have h1 : (exampleProduct.terms.map (fun t => t.offset) : List Pos) = [0, 0] := by
    simp [exampleProduct]
  have hoff : offsetsOf exampleProduct = [0] := by
    simp only [offsetsOf, h1]
    rw [List.eraseDups_cons]; simp
  have hout : outPath [0, 1] exampleConfig exampleProduct p = [3, 4] := by
    simp [outPath, encodePath, exampleConfig, exampleProduct, writeOf]
  simp [compiledRule, exampleRule, ruleTermsOf, hout, hoff, encodePath, exampleConfig]

/-- The rule of the worked example reads the encoded configuration. -/
theorem exampleRule_matches (p : Pos) :
    stMatch (encode [0, 1] exampleConfig) exampleRule p := by
  intro t ht
  simp only [exampleRule, List.mem_singleton] at ht
  subst ht
  simp [encode, encodePath, exampleConfig]

/-- The rule of the worked example writes the encoded post-step path. -/
theorem exampleRule_writes (p : Pos) :
    WritesStep [0, 1] exampleConfig exampleProducts exampleRule p := by
  simp [WritesStep, encodePath, stepState, writeAt, writeOf, orElseOpt, mtMatch,
    exampleProducts, exampleProduct, exampleConfig, exampleRule]

/-- The correspondence hypothesis holds for the worked example. -/
theorem exampleEncodes : Encodes [0, 1] exampleConfig exampleProducts exampleRules
    (fun _ => True) := by
  intro p _
  refine ⟨?_, exampleRule, List.mem_cons_self, exampleRule_matches p⟩
  intro R hR _
  simp only [exampleRules, List.mem_singleton] at hR
  subst hR
  exact exampleRule_writes p

/-- The (degenerate) trie lookup of the worked example: return the single rule
whenever it matches. -/
def examplePick : Pick :=
  fun S p => if stMatch S exampleRule p then some exampleRule else none

theorem examplePick_mem : PickMem examplePick exampleRules := by
  intro S p R hR
  by_cases h : stMatch S exampleRule p
  · simp only [examplePick, ite_eq_left h, Option.some.injEq] at hR
    subst hR
    exact List.mem_cons_self
  · simp [examplePick, h] at hR

theorem examplePick_match : PickMatch examplePick := by
  intro S p R hR
  by_cases h : stMatch S exampleRule p
  · simp only [examplePick, ite_eq_left h, Option.some.injEq] at hR
    subst hR
    exact h
  · simp [examplePick, h] at hR

theorem examplePick_complete : PickComplete examplePick exampleRules := by
  intro S p h
  obtain ⟨R, hR, hm⟩ := h
  simp only [exampleRules, List.mem_singleton] at hR
  subst hR
  exact ⟨exampleRule, by simp [examplePick, hm]⟩

/-- Consequently one step of the compiled automaton is the encoding of one step of
the multi-tape automaton: a concrete instance of `step_commutes`. -/
theorem example_step_commutes :
    stStep examplePick (encode [0, 1] exampleConfig) (fun _ => True) =
      encode [0, 1] (mtStep exampleConfig exampleProducts (fun _ => True)) :=
  step_commutes examplePick_mem examplePick_match examplePick_complete exampleEncodes

end AutomataBuilder.SingleTapeCompilation
