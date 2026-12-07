/-
The semantic half of residue 1c (`CompileTapesCombos.ComboRulesMatch`): *what a combo emits*.

`ComboRulesMatch` compares two lists of abstract rules for one product `P`:

* the rules the compiler emits — `app` of a combo `ts` of `specific_combos`, translated by
  `toSRuleA ρ` (`CompileTapesCombos.ComboRulesMatch`), and
* the model's `ruleFor tapes P a` over the whitelisted, consistent assignments `a`
  (`SingleTapeCompilationEmit.iteratedPairs`).

This module splits that comparison into a *shape* half and an *enumeration* half.

§1–§3 are the shape half, and they are the subject of this file:

* `app` is a function of the combo's *value* (a branch tree over `remap_single_tape_terms`,
  the representability test, the output-position singleton, `rev_lookup` and `remap`); §1
  peels it, producing the single transition the step emits (`app_of_ok` and the instances
  `app_eq_single`/`app_eq_halt`/`app_eq_nil_of_*`);
* `toSRuleA ρ` of that transition is `toSRule ρ` of `toTransition` of it, and if the combo's
  terms are *one per offset, at the id `remap` gave the assignment's paths* then that
  transition **is** `SingleTapeCompilationRemap.transitionOf ρ tapes P a` (§2).  So
  `toSRuleA_app` is `toSRule_transitionOf` (`SingleTapeCompilationRemap`) plus the term-list
  bookkeeping — no new semantics;
* consequently one combo contributes exactly the model rule of the assignment it denotes
  (`app_filterMap_eq`), which is the per-combo statement `ComboRulesMatch` needs.

§4 assembles: `ComboRulesMatch` follows from the two list-level facts about `l`

* *soundness* (`ComboDenotes` for every combo of `l`): every combo denotes an assignment which
  is in `iteratedPairs` and consistent — this is where the whitelist (`loop1`'s merge,
  `insertStates`) enters, and where `ComboWellFormed`/`WritesOk`'s `cpw = pw` half are spent;
* *completeness* (`ComboCovers`): every `iteratedPairs` assignment has a combo denoting it —
  this is the surjectivity of `cartesian_product_eq` (`combinations` enumerates *all* choices).

§5 states the concrete residue (`ComboEnumeration r rep pw ρ tapes products asg P l`) for
`l = specific_combos.val`, i.e. what is left to prove about the code's own enumeration
(`loop0`/`loop1`/`loop2` + `cartesian_product`), and discharges `ComboRulesMatch` from it.
-/
import AutomataBuilder.CompileTapesCombos
import AutomataBuilder.RemapAbstraction
import AutomataBuilder.RemapPositionStatePathsSpecs
import AutomataBuilder.BuildTransitionsLoop2Specs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.ComboAppSpecs
open AutomataBuilder.CompileTapesCombos

-- `0#i64`/`1#usize`-style literals embed a `decide (…)` proof; same block as
-- `CompileTapesCombos` (it must come *after* the `open`s).
set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le IScalar.cMin IScalar.cMax IScalarTy.rec

namespace AutomataBuilder.CompileTapesComboMatch

abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev MStateVec := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MTP := automata.terms_multitape.MultiTapeProduct

/-! ## §1 The branch tree of `app`

`app` is `emitted true` (`ComboAppSpecs`), a `match` over
`remap_single_tape_terms`, the representability test, the output-position singleton,
`rev_lookup` and `remap`.  `app_of_ok` pins the first branch (`Ok ps`) and turns the
always-true `&& w` into `isRepr …`; the instances below give the value of each branch. -/

/-- The combo emits one transition whose output state is the remapped reassigned path. -/
theorem app_eq_single {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ps : List MTP} {t : Term} {sp : MStateVec} {u : Std.U32}
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps)
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true)
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok (some sp))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u) :
    app r rep pw ts = [⟨loopTerms ts, u, ""⟩] := by
  simp only [app, emitted, hremap, Bool.and_true, hrepr, hat, hrev, href, ite_true]

/-- The combo emits one `HALT` transition (`rev_lookup` finds no state path). -/
theorem app_eq_halt {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ps : List MTP} {t : Term}
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps)
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true)
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok none) :
    app r rep pw ts = [⟨loopTerms ts, automata.rule_generator.HALT_STATE, ""⟩] := by
  simp only [app, emitted, hremap, Bool.and_true, hrepr, hat, hrev, ite_true]

/-- The combo emits nothing: `remap_single_tape_terms` failed. -/
theorem app_eq_nil_of_remapErr {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {e : automata.multi_tape_builder.CompileTapesError}
    (h : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Err e) :
    app r rep pw ts = [] := by
  simp only [app, emitted, h]

/-- The combo emits nothing: the product is not representable. -/
theorem app_eq_nil_of_notRepr {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ps : List MTP}
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps)
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = false) :
    app r rep pw ts = [] := by
  simp only [app, emitted, hremap, Bool.and_true, hrepr, Bool.false_eq_true, ite_false]

/-- The combo emits nothing: the output-position term list is not a singleton. -/
theorem app_eq_nil_of_notSingleton {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ts : TermSlice} {ps : List MTP}
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps)
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true)
    (hat : ∀ t', AutomataBuilder.ComboStepSpecs.atOutputPos ts.val ≠ [t']) :
    app r rep pw ts = [] := by
  simp only [app, emitted, hremap, Bool.and_true, hrepr]
  cases h : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => exact absurd h (hat x)
    | cons y ys => rfl

/-! ## §2 Which abstract transition a combo emits -/

/-- `toSRuleA` at the level of `toTransition`. -/
theorem toSRuleA_mk (ρ : Remap) (v : TermVec) (u : Std.U32) :
    toSRuleA ρ (⟨v, u, ""⟩ : ATr) = toSRule ρ (toTransition ⟨v, u, ""⟩) := rfl

/-- The abstract transition of an emitted transition, written out. -/
theorem toTransition_mk (v : TermVec) (u : Std.U32) :
    toTransition (⟨v, u, ""⟩ : ATr) =
      { terms := v.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))),
        output := u.val } := rfl

/-- `loopTerms` is the combo's own term list. -/
theorem loopTerms_val (ts : TermSlice) : (loopTerms ts).val = ts.val := by
  simp [loopTerms, alloc.vec.Vec.from_val]

/-- **The emitted transition is `transitionOf` of the assignment the combo denotes.**  The
combo's terms are one per offset of `P`, each holding the id of the assignment's path at that
offset (`hterms`), and the output state is the id of the path the writes produce (`hout`). -/
theorem toTransition_app_eq {v : TermVec} {ts : TermSlice} {u : Std.U32}
    {r : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    (hv : v.val = ts.val)
    (hterms : ts.val.map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf r (a o)))))
    (hout : u.val = idOf r (applyWritesToPath tapes (a 0) P.writes)) :
    toTransition (⟨v, u, ""⟩ : ATr) = transitionOf r tapes P a := by
  rw [toTransition_mk, hv, hterms, hout]
  rfl

/-! ## §3 One combo contributes exactly the model rule of the assignment it denotes -/

/-- **The per-combo statement.**  If the combo `ts` is the transition of the assignment `a`
(one input term per offset of `P`, holding the id of `a`'s path; output state the id of the
path `P`'s writes produce), and `a` is consistent with `P` (`htest`, which is `ruleFor`'s own
test) and resolvable (`hres`/`hresout`, from `RemapCovers`), then the rules the step emits for
`ts` are exactly the model's rule for `(P, a)`.

Every hypothesis but `htest` is a *value* fact about `a`/`ρ`; `htest` is the per-term
consistency the whitelist (`insertStates` + the `loop1` merge) guarantees. -/
theorem app_filterMap_eq {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ps : List MTP} {t : Term} {sp : MStateVec} {u : Std.U32}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps)
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true)
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok (some sp))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hterms : ts.val.map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))))
    (hout : u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    (app r rep pw ts).filterMap (toSRuleA ρ) = (ruleFor tapes P a).toList := by
  have htr : toTransition (⟨loopTerms ts, u, ""⟩ : ATr) = transitionOf ρ tapes P a :=
    toTransition_app_eq (loopTerms_val ts) hterms hout
  rw [app_eq_single hremap hrepr hat hrev href, List.filterMap_cons, List.filterMap_nil,
    toSRuleA_mk, htr, toSRule_transitionOf ρ tapes P a hres hresout]
  simp only [ruleFor, htest, ite_true, Option.toList_some]

/-! ## §4 The reduction: `ComboRulesMatch` from the enumeration

`ComboRulesMatch` says: the combos of `l` contribute the rules of the `iteratedPairs`
assignments *of `P`* — both directions.  Given

* for every combo of `l`: an assignment `a` it denotes, which *is* in `iteratedPairs`
  (soundness), and
* for every `iteratedPairs` assignment `a` of `P`: a combo of `l` denoting it (completeness),

the equivalence is list bookkeeping.  This section names the per-combo target
(`EmitsRuleOf`) and does that bookkeeping; §5 names the concrete enumeration residue. -/

/-- **The per-combo target**: the step's contribution for `ts` is exactly the model rule of the
assignment `a`.  This is what `app_filterMap_eq` (§3) proves from the value facts about `ts`
and `a`; the enumeration proof has to produce, for each combo, the `a` it denotes. -/
def EmitsRuleOf (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (P : MProduct) (ts : TermSlice) (a : Pos → StatePath) : Prop :=
  (app r rep pw ts).filterMap (toSRuleA ρ) = (ruleFor tapes P a).toList

/-! ## §4b The combo's term list, from the enumeration's own shape

The enumeration (`loop2`/`cartesian_product`) produces a combo as a list of `Term`s, each
`mkTerm position id` for one offset of the product (`RemapPositionStatePathsSpecs.mkTerm`).
`ComboTerms` is that list, and `comboTerms_key` is the bridge from the enumeration's shape
(positions compared as `Int` values, states as the remap ids) to the `.val`-level term list
`toTransition` reads. -/

/-- The term list of a combo: one `mkTerm position id` per element. -/
def ComboTerms (ps : List (Std.I64 × Std.U32)) : List Term :=
  ps.map (fun q => AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q.1 q.2)

/-- The abstract transition's view of `ComboTerms`, in the enumeration's coordinates. -/
theorem comboTerms_key (ps : List (Std.I64 × Std.U32)) :
    (ComboTerms ps).map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      ps.map (fun q => (q.1.val, ((0 : TapeNo), q.2.val))) := by
  simp only [ComboTerms, List.map_map]
  refine List.map_congr_left (fun q _ => ?_)
  simp [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm]

/-- **`EmitsRuleOf` from the enumeration's shape.**  All the hypotheses of
`app_filterMap_eq` (§3), with the combo's term list written as the enumeration produces it
(`hts` + `hps`) — the form in which `loop2`/`cartesian_product_eq` deliver a combo. -/
theorem emitsRuleOf_of_combo {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ps' : List MTP} {t : Term} {sp : MStateVec} {u : Std.U32}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)}
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps')
    (hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps') = true)
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok (some sp))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hout : u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a := by
  have hkey : (ps.map (fun q => (q.1.val, ((0 : TapeNo), q.2.val)))) =
      (ps.map (fun q => (q.1.val, q.2.val))).map (fun x => (x.1, ((0 : TapeNo), x.2))) := by
    simp only [List.map_map]
    rfl
  have hterms : ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) := by
    rw [hts, comboTerms_key, hkey, hps, List.map_map]
    rfl
  exact app_filterMap_eq hremap hrepr hat hrev href hterms hout hres hresout htest

/-- **`ComboRulesMatch` from the two list-level facts** (soundness + completeness). -/
theorem comboRulesMatch_of_emits {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec}
    (hsound : ∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)
    (hcomplete : ∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ ts ∈ l, EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a) :
    ComboRulesMatch r rep pw ρ tapes products asg P l := by
  intro _ R
  constructor
  · rintro ⟨ts, hts, hR⟩
    obtain ⟨a, hpa, hemits⟩ := hsound ts hts
    refine ⟨a, hpa, ?_⟩
    simp only [EmitsRuleOf] at hemits
    rw [hemits] at hR
    simpa using hR
  · rintro ⟨a, hpa, hrule⟩
    obtain ⟨ts, hts, hemits⟩ := hcomplete a hpa
    refine ⟨ts, hts, ?_⟩
    simp only [EmitsRuleOf] at hemits
    rw [hemits, hrule]
    simp

/-! ## §5 The concrete enumeration residue

`specific_combos` is `contents` of the `cartesian_product` of the product's per-offset term
lists (`CompileTapesCombos.cartesian_product_eq`, whose value is `combinations` of those
lists), and each of those lists is one `build_transitions_for_product_loop2` entry
(`BuildTransitionsLoop2Specs.entryTerms`).  What is left is the *denotation* of that
enumeration: every combo it produces denotes a whitelisted assignment of `P`, and every
whitelisted, consistent assignment of `P` is denoted by one of its combos.

That is the predicate below.  Every combo-side fact it asks for is either a value fact about
`a` (its terms are one per offset, holding the ids of `a`'s paths; its output state is the id
of the path `P`'s writes produce) or a branch fact of the step (`remap_single_tape_terms`,
representability, the output-position singleton, `rev_lookup`, `remap`); `app_filterMap_eq`
(§3) is what turns them into `EmitsRuleOf`. -/
def ComboEnumeration (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (products : List MProduct) (asg : Assignments)
    (P : MProduct) (l : List TermVec) : Prop :=
  (∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a) ∧
    (∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ ts ∈ l, EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)

/-- **Residue 1c, reduced to the enumeration of `specific_combos`.** -/
theorem comboRulesMatch_of_enumeration {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec}
    (h : ComboEnumeration r rep pw ρ tapes products asg P l) :
    ComboRulesMatch r rep pw ρ tapes products asg P l :=
  comboRulesMatch_of_emits h.1 h.2

end AutomataBuilder.CompileTapesComboMatch
