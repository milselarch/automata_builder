/-
The semantic half of residue 1c (`CompileTapesCombos.ComboRulesMatch`): *what a combo emits*.

`ComboRulesMatch` compares two lists of abstract rules for one product `P`:

* the rules the compiler emits — `app` of a combo `ts` of `specific_combos`, translated by
  `toSRuleA ρ` (`CompileTapesCombos.ComboRulesMatch`), and
* the model's `ruleFor tapes P a` over the whitelisted, consistent assignments `a`
  (`SingleTapeCompilationEmit.iteratedPairs`).

This module proves the half of that comparison that is about *what a combo means*, and reduces
the other half to a single, named statement about the code's own enumeration.

§1  `app` is a function of the combo's *value*: a branch tree over
    `remap_single_tape_terms`, the representability test, the output-position singleton,
    `rev_lookup` and `remap`.  The branch equations (`app_eq_single`, `app_eq_halt`,
    `app_eq_nil_of_*`) are its value form.

§2  The emitted transition, read through `toTransition`, is
    `SingleTapeCompilationRemap.transitionOf ρ tapes P a` whenever the combo's terms are one per
    offset of `P` holding the ids of `a`'s paths and its output state is the id of the path
    `P`'s writes produce (`toTransition_app_eq`).

§3  Hence one combo contributes exactly the model rule of the assignment it denotes
    (`app_filterMap_eq`) — modulo `ruleFor`'s own consistency test (`htest`, the whitelist's
    job) and resolvability in the remap (`hres`/`hresout`, from `RemapCovers`).

§4  `ComboRulesMatch` follows from two list-level facts about `l` (soundness: every combo
    denotes an `iteratedPairs` assignment; completeness: every `iteratedPairs` assignment of
    `P` is denoted by a combo) — `comboRulesMatch_of_emits`, with the per-combo target named
    `EmitsRuleOf`.

§4b The enumeration's own coordinates: `ComboTerms ps` (one `mkTerm position id` per offset),
    and `emitsRuleOf_of_combo`, which is §3 once the term list is written that way.

§4c–§4d Two branch facts the enumeration gets for free: `remap_single_tape_terms` succeeds as
    soon as the ids resolve (`remapTermsRes_comboTerms`), and the output-position term is the
    unique offset-`0` term with the state of `a`'s path there (`atOutputPos_comboTerms`).
    `emitsRuleOf_of_shape` assembles everything: its hypotheses are exactly what
    `loop0`/`loop1`/`loop2` + `cartesian_product` have to hand over per combo.

§5  The remaining residue, named: `ComboEnumeration r rep pw ρ tapes products asg P l` for
    `l = specific_combos.val`, and `comboRulesMatch_of_enumeration` closing
    `ComboRulesMatch` from it.  What is left is *the enumeration*: loop0's offset map is
    `offsetsOf P` (distinct, first-occurrence order), loop1's whitelist per offset, loop2's
    `entryTerms` (`addTermsV`), `cartesian_product_eq`, and the remap-side facts residue 2
    supplies (`rev_lookup` of the term states, `remap` of the reassigned path, `cpw = pw`).
-/
import AutomataBuilder.CompileTapesCombos
import AutomataBuilder.RemapAbstraction
import AutomataBuilder.RemapPositionStatePathsSpecs
import AutomataBuilder.BuildTransitionsLoop2Specs
import AutomataBuilder.EntryTermsValueSpecs
import AutomataBuilder.RemapInvariants

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.ComboAppSpecs
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL entryTerms)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)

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
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap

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

/-! ## §4c Two per-combo facts the enumeration delivers for free

The two *derivable* branch facts of a combo that `loop2` produces: its term list is
`ComboTerms ps` for the per-offset `(position, id)` pairs, so

* `remap_single_tape_terms` succeeds as soon as every id resolves (`remapTermsRes_comboTerms`),
  which is what turns the enumeration's resolvability into the `hremap` of §3, and
* `ComboWellFormed` gives the representability branch (`isRepr_of_comboWellFormed`). -/

/-- **`remap_single_tape_terms` on a combo, from resolvability of its ids.**  One product per
term, each `pathProduct position path` — so the merged product's terms are exactly the
multi-tape terms the representability index reads. -/
theorem remapTermsRes_comboTerms (r : RemapC) :
    ∀ (ps : List (Std.I64 × Std.U32)),
      (∀ q ∈ ps, ∃ sp : MStateVec,
        AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp)) →
      ∃ ps' : List MTP,
        AutomataBuilder.RemapTermsSpecs.remapTermsRes r (ComboTerms ps) = .Ok ps' ∧
          ps'.length = ps.length := by
  intro ps
  induction ps with
  | nil => exact fun _ => ⟨[], rfl, rfl⟩
  | cons q rest ih =>
    intro h
    obtain ⟨sp, hq⟩ := h q (by simp)
    obtain ⟨ps', hps', hlen⟩ := ih (fun q' hq' => h q' (by simp [hq']))
    have hstep : AutomataBuilder.RemapTermsSpecs.remapTermRes r
        (AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q.1 q.2) =
          .Ok (AutomataBuilder.RemapTermsSpecs.pathProduct q.1 sp) := by
      simp only [AutomataBuilder.RemapTermsSpecs.remapTermRes,
        AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm, hq]
    refine ⟨AutomataBuilder.RemapTermsSpecs.pathProduct q.1 sp :: ps', ?_, by simp [hlen]⟩
    simp only [ComboTerms, List.map_cons, AutomataBuilder.RemapTermsSpecs.remapTermsRes, hstep]
    simp only [ComboTerms] at hps'
    rw [hps']

/-- The representability branch, from the step's own gate. -/
theorem isRepr_of_comboWellFormed {r : RemapC} {rep : RepIdx} {ts : TermSlice}
    {ps : List MTP}
    (hwf : ComboWellFormed r rep ts)
    (hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps) :
    isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true :=
  hwf ps hremap

/-! ## §4d The output-position term, from the enumeration's shape

`_transition_for_combo` requires exactly one input term at position `0` (`loop0`, and the
`Invalid` error otherwise), and reads its state to find the output path.  For a combo whose
terms are one per offset of `P` — with the offsets distinct (`offsetsOf`, `offsetsOf_nodup`) —
that term exists and is unique: it is the term at offset `0`. -/

/-- `atOutputPos` on a combo, written in the enumeration's coordinates. -/
theorem atOutputPos_comboTerms_map (ps : List (Std.I64 × Std.U32)) :
    AutomataBuilder.ComboStepSpecs.atOutputPos (ComboTerms ps) =
      (ps.filter (fun q => decide (q.1.val = 0))).map
        (fun q => AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q.1 q.2) := by
  show List.filter (fun tm : Term => decide (tm.position = 0#i64))
      (ps.map (fun q => AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q.1 q.2)) = _
  rw [List.filter_map]
  congr 1
  refine List.filter_congr (fun q _ => ?_)
  show decide ((AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q.1 q.2).position = 0#i64) =
    decide (q.1.val = 0)
  have hiff : (q.1 = 0#i64) ↔ (q.1.val = 0) := by
    rw [Aeneas.Std.IScalar.eq_equiv]
    constructor
    · intro h; rw [h]; rfl
    · intro h; simpa using h
  by_cases h : q.1 = 0#i64
  · have h2 : q.1.val = 0 := hiff.mp h
    simp [h, h2, AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm]
  · have h2 : ¬ (q.1.val = 0) := fun hv => h (hiff.mpr hv)
    simp [h, h2, AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm]

/-- A list in which every element equals `a` and which is `Nodup` is `[a]`. -/
theorem eq_singleton_of_forall {α : Type _} :
    ∀ (l : List α) (a : α), l.Nodup → a ∈ l → (∀ x ∈ l, x = a) → l = [a] := by
  intro l
  induction l with
  | nil => intro a _ ha _; exact absurd ha (by simp)
  | cons x xs ih =>
    intro a hnd ha hall
    have hx : x = a := hall x (by simp)
    subst hx
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := hall y (by simp)
        have hnot : x ∉ y :: ys := (List.nodup_cons.mp hnd).1
        exact absurd (show x ∈ y :: ys by rw [← hy]; exact List.mem_cons_self) hnot
    rw [hxs]

/-- **The output-position term of an enumerated combo**, for a *given* offset-`0` term: the
output-position loop keeps exactly that term, and its state is the id of the assignment's path
at offset `0`. -/
theorem atOutputPos_comboTerms {ps : List (Std.I64 × Std.U32)} {offsets : List Pos}
    {f : Pos → CellState}
    (hps : ps.map (fun q => (q.1.val, q.2.val)) = offsets.map (fun o => (o, f o)))
    (hnd : offsets.Nodup) (h0 : (0 : Pos) ∈ offsets)
    {q0 : Std.I64 × Std.U32} (hq0mem : q0 ∈ ps) (hq0val : q0.1.val = 0) :
    AutomataBuilder.ComboStepSpecs.atOutputPos (ComboTerms ps) =
        [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] ∧
      q0.2.val = f 0 := by
  have hkey : ps.map (fun q => q.1.val) = offsets := by
    calc ps.map (fun q => q.1.val)
        = (ps.map (fun q => (q.1.val, q.2.val))).map Prod.fst := by
          simp only [List.map_map]; rfl
      _ = (offsets.map (fun o => (o, f o))).map Prod.fst := by rw [hps]
      _ = offsets := by
          rw [List.map_map]
          simp only [Function.comp_def]
          exact List.map_id' offsets
  have hinj : Function.Injective (fun o : Pos => (o, f o)) := by
    intro a b h
    simpa using congrArg Prod.fst h
  have hnd' : (ps.map (fun q => (q.1.val, q.2.val))).Nodup := by
    rw [hps]; exact hnd.map hinj
  have hpsnd : ps.Nodup := List.Nodup.of_map _ hnd'
  -- the state of an element with position value `0` is `f 0`
  have hstate : ∀ q ∈ ps, q.1.val = 0 → q.2.val = f 0 := by
    intro q hq hqv
    have hm : (q.1.val, q.2.val) ∈ offsets.map (fun o => (o, f o)) := by
      rw [← hps]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hm
    have ho1 : o = q.1.val := by simpa using congrArg Prod.fst hoe
    have ho2 : f o = q.2.val := by simpa using congrArg Prod.snd hoe
    rw [ho1, hqv] at ho2
    exact ho2.symm
  -- uniqueness of the offset-`0` element
  have huniq : ∀ q ∈ ps, q.1.val = 0 → q = q0 := by
    intro q hq hqv
    have h1 : q.1 = q0.1 :=
      Aeneas.Std.IScalar.val_eq_imp _ _ (by rw [hqv, hq0val])
    have h2 : q.2 = q0.2 :=
      Aeneas.Std.UScalar.val_eq_imp _ _ (by rw [hstate q hq hqv, hstate q0 hq0mem hq0val])
    exact Prod.ext h1 h2
  have hmem : q0 ∈ ps.filter (fun q => decide (q.1.val = 0)) :=
    List.mem_filter.mpr ⟨hq0mem, by simp [hq0val]⟩
  have hall : ∀ x ∈ ps.filter (fun q => decide (q.1.val = 0)), x = q0 := by
    intro x hx
    obtain ⟨hxmem, hxp⟩ := List.mem_filter.mp hx
    exact huniq x hxmem (of_decide_eq_true hxp)
  have hnodup : (ps.filter (fun q => decide (q.1.val = 0))).Nodup := hpsnd.filter _
  refine ⟨?_, hstate q0 hq0mem hq0val⟩
  rw [atOutputPos_comboTerms_map, eq_singleton_of_forall _ q0 hnodup hmem hall]
  rfl

/-- **`EmitsRuleOf` from the enumeration's shape, with the remap-side facts supplied by the
caller.**  This is the assembled form `loop0`/`loop1`/`loop2` + `cartesian_product` have to
produce for each combo of `specific_combos`:

* `hts`/`hps` — the combo is one term per offset of `P`, at the id of `a`'s path there
  (`ComboTerms`, the form `addTermsV`/`entryTerms` builds them in);
* `hzero` — `P` constrains offset `0` (the code errors out otherwise);
* `q0`/`hq0mem`/`hq0v` — the combo's term at offset `0` (a hypothesis, not a search: the
  enumeration builds the list, so it knows its first/`0`-offset element);
* `hqwf`/`hwf` — every id resolves, and the representability gate accepts the product
  (`ComboWellFormed`, which the step needs to take the emitting branch at all);
* `hsp`/`href`/`hout` — `rev_lookup`/`remap` of that term's path and of the path the product's
  writes produce (residue 2's remap ↔ `lookupOf` glue; `hqwf`/`hps`'s id side are
  `CompileTapesEnumeration` §2c's, `hsp`/`hout` are `OutputPathGlue`: `hout_of_shape` derives
  `hout` — the *value* of the id `href` produces — from `href` plus the write map's agreement with
  the product's writes, so of these three only `hsp` and `href` are assumptions);
* `hres`/`hresout` — resolvability of `a`'s paths in the model remap (`RemapCovers`);
* `htest` — `a` is consistent with `P` (the whitelist's job: `insertStates` + `loop1`'s merge). -/
theorem emitsRuleOf_of_shape {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {sp : MStateVec} {u : Std.U32}
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r q0.2 = .Ok (some sp))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hout : u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a := by
  obtain ⟨ps', hremap, -⟩ := remapTermsRes_comboTerms r ps hqwf
  obtain ⟨hat, -⟩ := atOutputPos_comboTerms hps (offsetsOf_nodup P) hzero hq0mem hq0v
  have hat' : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val =
      [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] := by
    rw [hts]; exact hat
  refine emitsRuleOf_of_combo hts hps (ps' := ps') ?_ ?_ hat' hsp href hout hres hresout htest
  · rw [hts]; exact hremap
  · exact isRepr_of_comboWellFormed hwf (by rw [hts]; exact hremap)

/-! ## §4d′ The same, with `rev_lookup` eliminated

`hsp`/`hqwf` (§4d) are stated about the code's `rev_lookup`; what `loop2` computes per binding is
the *forward* direction — the id of a whitelisted path is `(remap r sp).val`.  `RemapInvariants`
§11 turns one into the other (under `Indexed` + `RemapLinked` the reverse scan's answer is
determined, so it finds the very path that was looked up), so this variant takes the forward facts
plus `WF r` and drops `hsp`.

`HaltB`/`VoidB` are asked for explicitly and are genuinely needed: `remapRes` answers a halt path
with `HALT_STATE` *before* any lookup, and `revLookupRes r HALT_STATE = .Ok none`, so a combo whose
offset path is a halt path is not covered by this shape at all — that is `app_eq_halt`'s branch
(§3), not an enumeration of normal rules. -/

theorem emitsRuleOf_of_shape_remap {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {sp : MStateVec} {u : Std.U32}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec,
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp') = false ∧
        AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp') = false ∧
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp') = .Ok q.2)
    (hH0 : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV0 : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap0 : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok q0.2)
    (hwf : ComboWellFormed r rep ts)
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hout : u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a :=
  emitsRuleOf_of_shape hts hps hzero hq0mem hq0v
    (fun q hq => by
      obtain ⟨sp', hH, hV, hr⟩ := hqwf q hq
      exact ⟨sp', AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwfr hH hV hr⟩)
    hwf
    (AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwfr hH0 hV0 hremap0)
    href hout hres hresout htest

/-! ## §4e `entryTerms` is `ComboTerms` of the per-offset pairs

`BuildTransitionsLoop2Specs.entryTerms` is the loop's per-binding value on path *contents*;
`EntryTermsValueSpecs` proves that — when the entry's `BTreeSet` content is `Nodup` and the remap
id is injective on it — `addTerms`'s dedup branch is never taken, so the entry's term list is one
`mkTerm` per path, in path order.  In the enumeration's coordinates that is `ComboTerms` of the
pairs `(offset, id)`. -/

/-- **The per-entry term list of `loop2`, as a combo term list.** -/
theorem entryTerms_eq_comboTerms (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List automata.terms_multitape.MultiTapeState → Std.U32) (p : Std.I64 × MTSM)
    (hnd : (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp') :
    entryTerms all_tape_nos overlaps ast g p =
      ComboTerms ((insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).map
        (fun sp => (p.1, g sp))) :=
  AutomataBuilder.EntryTermsValueSpecs.entryTerms_eq_pairs all_tape_nos overlaps ast g p hnd hinj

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
(§3) is what turns them into `EmitsRuleOf`.

Two of the per-combo hypotheses have since been reduced to statements about the *whitelist*
rather than the remap, and are proved in that form elsewhere:

* `href` — the output path's id.  `RemapInvariants` §15 (`Covers`: the remap stores the paths it
  is built from) + §16 (`href_of_genList`) turn it into "the reassigned path is a `genList` path
  of its binding", whose inputs are `OutputPathGlue` §8–§9's `WritesWhitelisted` (the write map's
  states are whitelisted) and `StatesClosed`/`OverlapClosed` (the overlap relation is closed under
  the products' writes, at offset `0`);
* `hqwf`/`hremap0` — `CompileTapesEnumeration` §2c (`hqwf_remap_of_comboPairs`): the forward
  `remap` equation of the ids the enumeration hands over.

`href` itself is assembled in `WhitelistContentSpecs` §8
(`href_of_build_global_state_path_remap`): its five inputs to `href_of_genList_closed` are
`WritesWhitelisted mtsm pw` and `HaltB`/`VoidB` of the reassigned path (all three produced by
§6–§7 from `WritesBound pwm pw` — the combo's `pw` is a binding of the product writes map,
`CompileTapesRefinement.WritesBound`, container half in `ProductWritesSpecs.mem_entries_of_get` —
and the one semantic hypothesis `WhitelistContentSpecs.ProductStatesNe pwm`), plus the overlap
side (`StatesClosed`/`OverlapClosed`), which is the content of the overlap analysis
(`build_overlaps_fsm`/`insert_direct_overlap`/`apply_whitelist_loop*`, not specified yet). -/
def ComboEnumeration (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (products : List MProduct) (asg : Assignments)
    (P : MProduct) (l : List TermVec) : Prop :=
  (∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a) ∧
    (∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ ts ∈ l, EmitsRuleOf r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)

/-- **Residue 1c, reduced to the enumeration of `specific_combos`.**  Each `EmitsRuleOf`
instance is produced by `emitsRuleOf_of_shape` (§4d), whose hypotheses are the per-combo value
facts about the enumerated terms; §4d' is the form to use, since it replaces the two `rev_lookup`
hypotheses by the forward `remap` equations `loop2` actually computes. -/
theorem comboRulesMatch_of_enumeration {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec}
    (h : ComboEnumeration r rep pw ρ tapes products asg P l) :
    ComboRulesMatch r rep pw ρ tapes products asg P l :=
  comboRulesMatch_of_emits h.1 h.2

end AutomataBuilder.CompileTapesComboMatch
