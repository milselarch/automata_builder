/-
Residue 1c restated at the **rule/`app` level**: the output path comes from the rule, not from a
container invariant.

`RemapHrefSpecs` replaced `href`'s closure hypothesis by the equation the compiler's own `remap`
call computes, and showed that the equation is `app`'s value (`href_of_app_mem`).  This module
closes the same loop for the *other* end of the emitted rule — `hout`, "the id the step emits is
the model id of the assignment's written path" — and uses both to restate the enumeration residue
(`CompileTapesComboMatch` §5 `ComboEnumeration`) so that **neither `href` nor `hout` is a
hypothesis of it**.

The mechanism is `toSRule`'s own reading of a transition: for a rule `R` that came out of
`toSRuleA ρ ⟨loopTerms ts, u, ""⟩`,

* `R.out` **is** `revLookup ρ u.val` (`CompileTapesRefinement.revLookup_of_toSRuleA`), i.e. the
  *path* the emitted id names, and
* `R.terms` is the term list read back through `ρ` (`toSRule`'s `toSTerms` branch).

So a statement about the *group's* rule — `R ∈ (app …).filterMap (toSRuleA ρ)` — pins the emitted
path without mentioning `idOf` at all: that is `revLookup ρ u.val = some p`, a **path-level**
`hout`.  Conversely the id-level `hout` (`u.val = idOf ρ p`) that `emitsRuleOf_of_shape` asks for
is *derived* from the path-level one by a `getAt`/`findIdx` agreement on a duplicate-free remap
(`idOf_of_revLookup`, §5): on `ρ.Nodup` the reverse scan is a bijection, so a hit on index `c-1`
means `remap p = c`.  (This is the one list lemma `CompileTapesRefinement`'s note after
`revLookup_of_toSRuleA` asked for.)

Sections:

§1  list lemmas: `getAt`/`findIdx` agreement on a `Nodup` list (§1a), and `idOf` from a
    `revLookup` hit (§1b);
§2  what an element of `app` looks like (`app`'s elements are `⟨loopTerms ts, ·, ""⟩`);
§3  which element an emitted rule came from (`∃ u, ⟨loopTerms ts, u, ""⟩ ∈ app ∧ … = some R`);
§4  `ruleFor`'s fields, and the **path-level** reading of an `app` element's rule
    (`toSRule_appElem_eq`) — `hout`'s path form, with no container invariant;
§5  the id-level `hout` from the path-level one (`hout_of_app_mem`), and the two per-combo
    consumers: `emitsRuleOf_of_app_path` (§5a, path-level, no `Indexed`/`Nodup`/`Covers`) and
    `emitsRuleOf_of_app_mem_id` (§5b, the id-level form feeding
    `RemapHrefSpecs.emitsRuleOf_of_shape_app`);
§5c the same two `app`-level facts read off the *code*: `app_eq_single_of_combo`/
    `mem_app_of_combo` (the membership, from the `?`'s equation) and
    `revLookup_absRemap_of_reassignedPath`/`idOf_of_reassignedPath_path` (the output path, from
    `OutputPathGlue` §2 and the remap's `Indexed` insertion invariant);
§5d `emitsRuleOf_of_code`: the per-combo step with those two code facts substituted for the
    residue's `app`-level conjuncts — i.e. the residue contains nothing the compiler does not
    compute;
§6  the restated residue: `EmitsRuleOfApp` (per combo), `ComboEnumerationApp` (list-level) and
    `comboRulesMatch_of_enumerationApp`.

The *residue* (§6) mentions none of `OverlapClosed`, `PairClosedX`, `StatesClosed`, `Covers`,
`Indexed`, `ρ.Nodup`: its per-combo content is a *value* fact about the combo (`app`'s element), a
*value* fact about `ρ` (what that element's id reads back as, at the path level), and the shape
facts the enumeration already has to produce.  `Indexed` survives only in §5c, and only to read a
path the code stored back out (`RemapCodeGlue.revLookup_absRemap_of_remapRes`), never to reason
about the overlap relation or the whitelist.
-/
import AutomataBuilder.RemapHrefSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.CompileTapesRefinement (toSRuleA)
open AutomataBuilder.ComboLeafSpecs (revLookupRes remapRes)
open AutomataBuilder.ComboAppSpecs (app loopTerms isRepr)
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.CompileTapesComboMatch

namespace AutomataBuilder.ComboRuleAppSpecs

abbrev ATr := automata.rule_generator.AutomataTransition
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev MStateVec := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev MTP := automata.terms_multitape.MultiTapeProduct

/-! ## §1 Which index a `revLookup` hit came from

`revLookup ρ c = getAt ρ (c - 1)` and `idOf ρ p = remap ρ p = (findIdx p ρ) + 1`: on a
duplicate-free list the scan finds the *first* occurrence, so a hit at index `i` names the path at
index `i`, and the id of that path is `i + 1`.  Neither direction needs anything about the code;
it is a fact about `List` (the two directions are `getAt_findIdx`/`revLookup_idOf`, proved in
`SingleTapeCompilationRemap`, and the `Nodup` converses added here). -/

/-- Every `getAt` hit is an element of the list. -/
theorem getAt_mem {α : Type _} {l : List α} {i : Nat} {a : α} (h : getAt l i = some a) : a ∈ l := by
  induction l generalizing i with
  | nil => cases i <;> simp [getAt] at h
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [getAt_zero, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (ih h)

/-- **`findIdx` on a duplicate-free list is the index `getAt` found.** -/
theorem findIdx_of_getAt_nodup {p : StatePath} :
    ∀ {ps : List StatePath} {i : Nat}, ps.Nodup → getAt ps i = some p → findIdx p ps = some i := by
  intro ps
  induction ps with
  | nil => intro i _ h; cases i <;> simp [getAt] at h
  | cons q qs ih =>
    intro i hnd h
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    cases i with
    | zero =>
      simp only [getAt_zero, Option.some.injEq] at h
      subst h
      simp only [findIdx, ite_true]
    | succ j =>
      have hgs : getAt qs j = some p := by simpa using h
      have hmem : p ∈ qs := getAt_mem hgs
      have hqp : q ≠ p := fun hq' => hq (hq' ▸ hmem)
      have hfind : findIdx p qs = some j := ih hnd' hgs
      simp only [findIdx, ite_eq_right hqp, hfind, Option.map_some]

/-- **The id of a path whose index a `revLookup` hit found.**  `revLookup ρ c` reads index `c - 1`;
on a duplicate-free `ρ` the path it finds has id `c` (the `c = 0` exclusion is `getAt`'s, not the
scan's: `VOID` is `0` and no stored id is). -/
theorem idOf_of_revLookup {ρ : Remap} (hnd : ρ.Nodup) {p : StatePath} {c : CellState}
    (hc : c ≠ 0) (h : revLookup ρ c = some p) : c = idOf ρ p := by
  have hget : getAt ρ (c - 1) = some p := h
  have hfind : findIdx p ρ = some (c - 1) := findIdx_of_getAt_nodup hnd hget
  have hremap : remap ρ p = some ((c - 1) + 1) := by
    simp only [remap, hfind, Option.map_some]
  have hc' : (c - 1) + 1 = c := Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)
  rw [hc'] at hremap
  simp only [idOf, hremap, Option.getD_some]

/-- The same read the other way: a `revLookup` hit at id `idOf ρ p` is the path `p` itself
(`SingleTapeCompilationRemap.revLookup_idOf`, restated here so that §5 reads as one statement). -/
theorem revLookup_idOf_of_mem {ρ : Remap} {p : StatePath} (h : p ∈ ρ) :
    revLookup ρ (idOf ρ p) = some p :=
  AutomataBuilder.SingleTapeCompilation.revLookup_idOf h

/-! ## §2 What an element of `app` is

`app`'s value is either empty or a single transition, and every branch builds it with the combo's
own term list (`loopTerms ts`) and the empty annotation. -/

/-- **Every element of `app` is `⟨loopTerms ts, ·, ""⟩`.** -/
theorem exists_eq_of_mem_app {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {x : ATr} (hx : x ∈ app r rep pw ts) :
    ∃ u : Std.U32, x = ⟨loopTerms ts, u, ""⟩ := by
  simp only [app, AutomataBuilder.ComboAppSpecs.emitted] at hx
  repeat' split at hx
  all_goals first
    | (simp only [List.mem_singleton] at hx; exact ⟨_, hx⟩)
    | exact absurd hx List.not_mem_nil

/-- The input terms of an `app` element are the combo's. -/
theorem loopTerms_of_mem_app {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {x : ATr} (hx : x ∈ app r rep pw ts) : x.input_terms.val = ts.val := by
  obtain ⟨u, rfl⟩ := exists_eq_of_mem_app hx
  exact AutomataBuilder.CompileTapesComboMatch.loopTerms_val ts

/-! ## §3 Which element of `app` an emitted rule came from

`ComboRulesMatch` hands over the group's rules as memberships `R ∈ (app …).filterMap (toSRuleA ρ)`.
That is a statement about `app`'s *elements*, so the residue can be restated in terms of them. -/

/-- **An emitted rule names its `app` element.** -/
theorem exists_appElem_of_mem_filterMap {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ts : TermSlice} {ρ : Remap} {R : SRule}
    (hR : R ∈ (app r rep pw ts).filterMap (toSRuleA ρ)) :
    ∃ u : Std.U32,
      (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts ∧
        toSRuleA ρ (⟨loopTerms ts, u, ""⟩ : ATr) = some R := by
  obtain ⟨x, hx, hxR⟩ := List.mem_filterMap.mp hR
  obtain ⟨u, rfl⟩ := exists_eq_of_mem_app hx
  exact ⟨u, hx, hxR⟩

/-- **The rule's output path is the emitted id's path.**  `toSRule` reads the transition's output
*id* back through `revLookup`, so a rule that came from an `app` element names the path that
element's output id stands for — the path-level `hout`, read off the rule instead of the remap's
container. -/
theorem revLookup_of_appElem_rule {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {R : SRule} {u : Std.U32}
    (hx : toSRuleA ρ (⟨loopTerms ts, u, ""⟩ : ATr) = some R) :
    revLookup ρ u.val = some R.out :=
  revLookup_of_toSRuleA hx

/-! ## §4 `ruleFor`'s fields, and the path-level reading of an `app` element's rule

`ruleFor tapes P a` is the model's rule for the assignment `a`.  Its two fields are what a rule
*is*: the terms `ruleTermsOf P a` and the written path `applyWritesToPath tapes (a 0) P.writes`.
So "the group's rule is `ruleFor tapes P a`" is exactly the pair of identifications the residue
needs, both at the *path* level. -/

/-- The terms of a `ruleFor` rule. -/
theorem ruleFor_terms {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath} {R : SRule}
    (h : ruleFor tapes P a = some R) : R.terms = ruleTermsOf P a := by
  unfold ruleFor at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]
  · simp at h

/-- The written path of a `ruleFor` rule. -/
theorem ruleFor_out {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath} {R : SRule}
    (h : ruleFor tapes P a = some R) :
    R.out = applyWritesToPath tapes (a 0) P.writes := by
  unfold ruleFor at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]
  · simp at h

/-- **The rule of an `app` element, at the path level.**  The element's term list is one term per
offset of `P` (`hterms`), each holding the `revLookup`-resolvable id of `a`'s path at that offset
(`hres`), and its output id reads back as the path the product's writes produce (`houtp`) — then
`toSRule` of the element is the model's rule for `(P, a)`.

This is `CompileTapesComboMatch.toTransition_app_eq`-plus-`toSRule_transitionOf` fused, with the
output identification stated on *paths* (`revLookup ρ u.val = some p`) rather than on ids
(`u.val = idOf ρ p`): no `Indexed`, no `Nodup`, no `Covers`. -/
theorem toSRule_appElem_eq {ρ : Remap} {tapes : TapeOrder} {P : MProduct}
    {a : Pos → StatePath} {ts : TermSlice} {u : Std.U32}
    (hterms : ts.val.map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes)) :
    toSRuleA ρ (⟨loopTerms ts, u, ""⟩ : ATr) =
      some { terms := ruleTermsOf P a,
             out := applyWritesToPath tapes (a 0) P.writes } := by
  have ht : toTransition (⟨loopTerms ts, u, ""⟩ : ATr) =
      { terms := (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))),
        output := u.val } := by
    rw [AutomataBuilder.CompileTapesComboMatch.toTransition_mk,
      AutomataBuilder.CompileTapesComboMatch.loopTerms_val, hterms]
  have hst : toSTerms ρ ((offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o))))) =
      some (ruleTermsOf P a) := by
    have := toSTerms_transitionOf ρ a (offsetsOf P) hres
    simpa only [ruleTermsOf] using this
  simp only [toSRuleA, ht, toSRule, hst, houtp, Option.map_some]

/-! ## §5 The id-level `hout` from the path-level one, and the per-combo consumers -/

/-- **`hout` from the path the emitted id names.**  The id-level statement `emitsRuleOf_of_shape`
asks for (`u.val = idOf ρ p`) follows from the path-level one by `idOf_of_revLookup` — *provided*
`ρ` stores each path once and the emitted id is not `VOID`.  Those are exactly the two facts a
`revLookup`-only statement does not need, which is why §5a states the consumer in the path form
and `Indexed` never has to be assumed here. -/
theorem hout_of_app_mem {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {t : Term} {sp : MStateVec} {u : Std.U32} {tapes : TapeOrder} {P : MProduct}
    {a : Pos → StatePath}
    (hnd : ρ.Nodup) (hu : u.val ≠ 0)
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : revLookupRes r t.state = .Ok (some sp))
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes)) :
    u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes) :=
  idOf_of_revLookup hnd hu houtp

/-- **`app` *is* the transition the step emits for this combo**, in the enumeration's coordinates:
from the combo's shape (`hts`/`hps`/`hzero`/`q0`) and the step's two branch facts (`hqwf`, `hwf`)
plus the code's `remap` equation (`href`), `app` has exactly one element and it is that one.  This
is the *forward* form of `href_of_app_mem`: whoever has the equation (the `?` at
`multi_tape_builder.rs:1869`) can produce the membership the restated residue asks for. -/
theorem app_eq_single_of_combo {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {P : MProduct} {a : Pos → StatePath} {sp : MStateVec}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {u : Std.U32}
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : revLookupRes r q0.2 = .Ok (some sp))
    (href : remapRes r
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) =
      .Ok u) :
    app r rep pw ts = [⟨loopTerms ts, u, ""⟩] := by
  obtain ⟨ps', hremap, -⟩ :=
    AutomataBuilder.CompileTapesComboMatch.remapTermsRes_comboTerms r ps hqwf
  have hremap' : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps' := by
    rw [hts]; exact hremap
  have hrepr : isRepr rep (AutomataBuilder.RemapTermsSpecs.mergeTerms ps') = true :=
    AutomataBuilder.CompileTapesComboMatch.isRepr_of_comboWellFormed hwf hremap'
  obtain ⟨hat, -⟩ := AutomataBuilder.CompileTapesComboMatch.atOutputPos_comboTerms hps
    (offsetsOf_nodup P) hzero hq0mem hq0v
  have hat' : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val =
      [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] := by
    rw [hts]; exact hat
  exact AutomataBuilder.CompileTapesComboMatch.app_eq_single hremap' hrepr hat' hsp href

/-- **`EmitsRuleOf` from the enumeration's shape, with the output stated on paths.**  This is
`RemapHrefSpecs.emitsRuleOf_of_shape_app` (§4 there) with `hout`'s *id* replaced by the
`revLookup` equation the emitted rule gives — the form in which the group membership
(`§3`) hands the output over.  `hsp` is derived from `hqwf`, so the only remap-side inputs are
"every id of the combo resolves" (the enumeration's `hqwf`) and the output path's name. -/
theorem emitsRuleOf_of_app_path {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {u : Std.U32}
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a := by
  obtain ⟨hat, -⟩ := AutomataBuilder.CompileTapesComboMatch.atOutputPos_comboTerms hps
    (offsetsOf_nodup P) hzero hq0mem hq0v
  have hat' : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val =
      [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] := by
    rw [hts]; exact hat
  obtain ⟨sp, hsp⟩ := hqwf q0 hq0mem
  -- `href` from the element, and hence `app` *is* that element
  have href := AutomataBuilder.RemapHrefSpecs.href_of_app_mem
    (t := AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2) hat' hsp happ
  have happ' : app r rep pw ts = [⟨loopTerms ts, u, ""⟩] :=
    app_eq_single_of_combo hts hps hzero hq0mem hq0v hqwf hwf hsp href
  -- the combo's terms are one per offset, at the ids of `a`'s paths
  have hkey : (ps.map (fun q => (q.1.val, ((0 : TapeNo), q.2.val)))) =
      (ps.map (fun q => (q.1.val, q.2.val))).map (fun x => (x.1, ((0 : TapeNo), x.2))) := by
    simp only [List.map_map]; rfl
  have hterms : ts.val.map
      (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) := by
    rw [hts, AutomataBuilder.CompileTapesComboMatch.comboTerms_key, hkey, hps, List.map_map]
    rfl
  -- the element's rule is the model's rule
  have hrule := toSRule_appElem_eq (ρ := ρ) (tapes := tapes) (P := P) (a := a) (ts := ts)
    (u := u) hterms hres houtp
  simp only [EmitsRuleOf, happ', List.filterMap_cons, List.filterMap_nil, hrule,
    AutomataBuilder.SingleTapeCompilation.ruleFor_of_consistent htest,
    Option.toList_some]

/-- **The same, with the id-level `hout` derived.**  `RemapHrefSpecs.emitsRuleOf_of_shape_app` is
the consumer downstream proofs know; this is it fed by the path-level output and the two extra
facts §5 isolates (`ρ.Nodup`, `u.val ≠ 0`). -/
theorem emitsRuleOf_of_app_mem_id {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {t : Term} {sp : MStateVec} {u : Std.U32} {tapes : TapeOrder} {P : MProduct}
    {a : Pos → StatePath} {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32}
    (hnd : ρ.Nodup) (hu : u.val ≠ 0)
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : revLookupRes r q0.2 = .Ok (some sp))
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a :=
  emitsRuleOf_of_app_path hts hps hzero hq0mem hq0v hqwf hwf happ houtp hres htest

/-! ## §5c The restated residue's two `app`-level facts, from the code side

`EmitsRuleOfApp` (§6) asks, per combo, for (i) the element `app` emits and (ii) what its output id
reads back as.  Both are *code* facts, and both are already reachable:

* (i) needs the code's `remap` equation on the reassigned path (`href`, i.e. the `?` at
  `multi_tape_builder.rs:1869`) plus the step's branch facts — `app_eq_single_of_combo` (§5a) with
  `href` for `happ`;
* (ii) is `RemapCodeGlue.revLookup_absRemap_of_remapRes` (the model's `revLookup` resolves the
  code's id back to the path) composed with `OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath`
  (the code's `reassign_state_path` *is* the model's `applyWritesToPath`) —
  `revLookup_absRemap_of_reassignedPath` below.  This is the one place `Indexed` (the remap's
  insertion invariant: ids `2, 3, …` in `entries` order) is still used, and it is used *only* to
  read a stored path back, not to prove anything about the overlap relation. -/

/-- **The emitted output id reads back as the assignment's written path.**  `href` gives the id,
`hbridge` (from `OutputPathGlue` §2) says the code's reassignment is the model's write
application, and `Indexed` is what makes the code's id and the model's `revLookup` agree. -/
theorem revLookup_absRemap_of_reassignedPath {r : AutomataBuilder.RemapCodeGlue.MP}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    {sp : Slice automata.terms_multitape.MultiTapeState}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {u : Std.U32} {tapes : TapeOrder} {a0 : StatePath}
    {writes : List (TapeNo × CellState)}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false)
    (href : remapRes r
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = .Ok u)
    (hbridge : AutomataBuilder.RemapAbstraction.pathOfVec
      (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw) = applyWritesToPath tapes a0 writes) :
    revLookup (AutomataBuilder.RemapAbstraction.absRemap r) u.val =
      some (applyWritesToPath tapes a0 writes) := by
  rw [← hbridge]
  exact AutomataBuilder.RemapCodeGlue.revLookup_absRemap_of_remapRes hidx hH hV href

/-- **The residue's `happ`, from the code's `remap` equation.** -/
theorem mem_app_of_combo {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {P : MProduct} {a : Pos → StatePath} {sp : MStateVec}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {u : Std.U32}
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : revLookupRes r q0.2 = .Ok (some sp))
    (href : remapRes r
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) =
      .Ok u) :
    (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts := by
  rw [app_eq_single_of_combo hts hps hzero hq0mem hq0v hqwf hwf hsp href]
  exact List.mem_singleton_self _

/-- **`Indexed` makes the model remap duplicate-free.**  The stored paths are pairwise distinct
(`Indexed.paths_nodup`) and `[]` is not among them (`Indexed.sentinel_not_mem`), and `absRemap` is
the sentinel `[]` followed by them — so the `Nodup` §1b asks for is the remap's insertion
invariant, not a new hypothesis. -/
theorem absRemap_nodup {r : AutomataBuilder.RemapCodeGlue.MP}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r) :
    (AutomataBuilder.RemapAbstraction.absRemap r).Nodup := by
  refine List.nodup_cons.mpr ⟨hidx.sentinel_not_mem, hidx.paths_nodup⟩

/-- **The emitted id is not `VOID`.**  `absRemap r`'s index `0` is the sentinel `[]`, so a
`revLookup` hit at id `0` names the empty path; any other path is named by a genuine id.  (This is
the model-side content of `VoidB`, and what §5's `u.val ≠ 0` amounts to.) -/
theorem ne_zero_of_revLookup_absRemap {r : AutomataBuilder.RemapCodeGlue.MP}
    {c : CellState} {p : StatePath}
    (hp : p ≠ []) (h : revLookup (AutomataBuilder.RemapAbstraction.absRemap r) c = some p) :
    c ≠ 0 := by
  intro hc
  subst hc
  simp only [revLookup, Nat.zero_sub, AutomataBuilder.RemapAbstraction.absRemap,
    getAt_zero, Option.some.injEq] at h
  exact hp h.symm

/-- **`hout`, id-level, from the code's own `?`.**  `href` + the `OutputPathGlue` §2 bridge give
the path-level output (§5c), `Indexed` makes `ρ` duplicate-free (`absRemap_nodup`) and excludes
the `VOID` id (`ne_zero_of_revLookup_absRemap`), so §1b reads the id back — no separate `Nodup`
assumption, and no `idOf`-versus-`revLookup` agreement left to be shown at the use site. -/
theorem idOf_of_reassignedPath_path {r : AutomataBuilder.RemapCodeGlue.MP}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    {sp : Slice automata.terms_multitape.MultiTapeState}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {u : Std.U32} {tapes : TapeOrder} {a0 : StatePath}
    {writes : List (TapeNo × CellState)}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) = false)
    (href : remapRes r (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw)) =
      .Ok u)
    (hbridge : AutomataBuilder.RemapAbstraction.pathOfVec
      (AutomataBuilder.ComboAppSpecs.reassignedPath sp pw) =
      applyWritesToPath tapes a0 writes)
    (hpne : applyWritesToPath tapes a0 writes ≠ []) :
    u.val = idOf (AutomataBuilder.RemapAbstraction.absRemap r)
      (applyWritesToPath tapes a0 writes) := by
  have houtp := revLookup_absRemap_of_reassignedPath hidx hH hV href hbridge
  have hne : u.val ≠ 0 := ne_zero_of_revLookup_absRemap hpne houtp
  exact idOf_of_revLookup (absRemap_nodup hidx) hne houtp

/-! ## §5d The residue's two `app`-level facts discharged from the code

`EmitsRuleOfApp` (§6) is *not* asking for anything the compiler does not compute: substituting
the code's own values for its two `app`-level conjuncts gives `emitsRuleOf_of_code` below, whose
hypotheses are (i) the shape facts the enumeration produces (`hts`/`hps`/`hqwf`/`hwf`/`hres`/`htest`),
(ii) the `?`'s equation on the reassigned path (`href`), (iii) the `OutputPathGlue` §2 bridge
(`hbridge`: the code's `reassign_state_path` is the model's `applyWritesToPath`) and (iv) the two
`remapRes` side conditions and `Indexed`.  Nothing there is a property of the overlap relation. -/

/-- **`EmitsRuleOf` from the code's own values.**  `mem_app_of_combo` gives the element (from
`href`), `revLookup_absRemap_of_reassignedPath` gives what its id reads back as (from `hbridge`),
and §5a turns both into the model's rule. -/
theorem emitsRuleOf_of_code {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath} {sp : MStateVec}
    {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32} {u : Std.U32}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hts : ts.val = ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf (AutomataBuilder.RemapAbstraction.absRemap r) (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : revLookupRes r q0.2 = .Ok (some sp))
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)) = false)
    (href : remapRes r (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
      (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hbridge : AutomataBuilder.RemapAbstraction.pathOfVec
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw) =
      applyWritesToPath tapes (a 0) P.writes)
    (hres : ∀ o ∈ offsetsOf P,
      revLookup (AutomataBuilder.RemapAbstraction.absRemap r)
        (idOf (AutomataBuilder.RemapAbstraction.absRemap r) (a o)) = some (a o))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw (AutomataBuilder.RemapAbstraction.absRemap r) tapes P ts a :=
  emitsRuleOf_of_app_path hts hps hzero hq0mem hq0v hqwf hwf
    (mem_app_of_combo hts hps hzero hq0mem hq0v hqwf hwf hsp href)
    (revLookup_absRemap_of_reassignedPath hidx hH hV href hbridge) hres htest

/-! ## §6 The restated residue

`CompileTapesComboMatch.ComboEnumeration` asks, per combo of `specific_combos`, for an assignment
`a` it denotes (`EmitsRuleOf`), i.e. for the *conclusion* of §5a — and `EmitsRuleOf`'s derivation
there used to consume `href`, `hout` and the remap's container invariants.  The sibling below asks
for the *inputs* of §5a instead: the shape of the combo (`ComboTerms` of the per-offset ids, the
offset-0 term, resolvability, representability, the consistency test), the element the step
emits, and what that element's id reads back as.  `EmitsRuleOf` follows (`emitsRuleOf_of_app_path`),
so `ComboRulesMatch` follows too. -/

/-- **What one enumerated combo denotes, as the enumeration can state it.**  Every conjunct is
either a value fact about `ts` (its terms, the offset-0 term, the ids of `a`'s paths), a branch
fact of the step (`ComboWellFormed`, `hqwf`), the assignment's consistency with `P` (`htest`), or
one of the two identifications of the emitted *element*:

* `(⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts` — the step emits this transition (this is what
  `ComboStep` compares the group against, and `href_of_app_mem` turns it into the code's `remap`
  equation, so the element is `app`'s *only* element);
* `revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes)` — that element's output id
  names the path the product's writes produce, i.e. `hout` at the path level.

Neither mentions the remap's container (`Indexed`, `Covers`), the overlap relation
(`OverlapClosed`, `PairClosedX`) or the whitelist. -/
def EmitsRuleOfApp (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (P : MProduct) (ts : TermSlice) (a : Pos → StatePath) : Prop :=
  ∃ (ps : List (Std.I64 × Std.U32)) (q0 : Std.I64 × Std.U32) (u : Std.U32),
    ts.val = ComboTerms ps ∧
    ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o))) ∧
    (0 : Pos) ∈ offsetsOf P ∧
    q0 ∈ ps ∧ q0.1.val = 0 ∧
    (∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp')) ∧
    ComboWellFormed r rep ts ∧
    (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts ∧
    revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes) ∧
    (∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o)) ∧
    P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true

/-- **The per-combo reduction**: the residue's content gives `EmitsRuleOf`. -/
theorem emitsRuleOf_of_emitsRuleOfApp {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ρ : Remap}
    {tapes : TapeOrder} {P : MProduct} {ts : TermSlice} {a : Pos → StatePath}
    (h : EmitsRuleOfApp r rep pw ρ tapes P ts a) :
    EmitsRuleOf r rep pw ρ tapes P ts a :=
  match h with
  | ⟨ps, q0, u, hts, hps, hzero, hq0mem, hq0v, hqwf, hwf, happ, houtp, hres, htest⟩ =>
    emitsRuleOf_of_app_path hts hps hzero hq0mem hq0v hqwf hwf happ houtp hres htest

/-- **The restated residue** (the sibling of `CompileTapesComboMatch.ComboEnumeration`): the same
two list-level facts over `l = specific_combos.val`, with the per-combo content `EmitsRuleOfApp`
instead of `EmitsRuleOf`. -/
def ComboEnumerationApp (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (products : List MProduct) (asg : Assignments)
    (P : MProduct) (l : List TermVec) : Prop :=
  (∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        EmitsRuleOfApp r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a) ∧
    (∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ ts ∈ l, EmitsRuleOfApp r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)

/-- **Residue 1c, reduced to the `app`-level enumeration.**  `EmitsRuleOfApp → EmitsRuleOf`
(`emitsRuleOf_of_emitsRuleOfApp`) and `ComboRulesMatch`'s list bookkeeping
(`comboRulesMatch_of_emits`); no closure, no `Covers`, no `Indexed`, no container hypothesis. -/
theorem comboRulesMatch_of_enumerationApp {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec}
    (h : ComboEnumerationApp r rep pw ρ tapes products asg P l) :
    ComboRulesMatch r rep pw ρ tapes products asg P l :=
  comboRulesMatch_of_emits
    (fun ts hts => by
      obtain ⟨a, hpa, happ⟩ := h.1 ts hts
      exact ⟨a, hpa, emitsRuleOf_of_emitsRuleOfApp happ⟩)
    (fun a hpa => by
      obtain ⟨ts, hts, happ⟩ := h.2 a hpa
      exact ⟨ts, hts, emitsRuleOf_of_emitsRuleOfApp happ⟩)

end AutomataBuilder.ComboRuleAppSpecs
