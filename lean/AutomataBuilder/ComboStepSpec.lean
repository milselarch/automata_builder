/-
Residue 1b.ii (route B, option B): **what one combo step does to the group**.

`CompileTapesRefinement.ComboStep` is the statement

```
step = ok (res, g', u') →
  MapWF g' ∧
  (res = Ok () → ∀ R, R ∈ groupRules ρ g' ↔ R ∈ groupRules ρ g ∨ R ∈ (app ts).filterMap (toSRuleA ρ)) ∧
  (res ≠ Ok () → g' = g)
```

and `ComboAppSpecs.app` names the transitions the step contributes.  This module proves the
statement *for that `app`*, by peeling the step's `ok` equation branch by branch (the branch tree
is the one `ComboStepTotalSpecs.comboStepTotal` already walked, but the leaves now need the
*value* forms, not just totality):

| branch of `_transition_for_combo` | what the step returns | `app ts` |
|---|---|---|
| `remap_single_tape_terms` errors | `(Err e, g, u)` | `[]` |
| not representable | `(Ok (), g, u + [val])` | `[]` |
| `_apply_matching_product_writes` errors | impossible (`WritesOk`) | — |
| the output-position term count is not 1 | `(Err (Invalid _), g, u)` | `[]` |
| `rev_lookup` errors | `(Err e, g, u)` | `[]` |
| `rev_lookup` is `none` | `add_transition … HALT_STATE …`, `(Ok () / Err (Transition _), g₁, u)` | `[⟨loopTerms ts, HALT_STATE, ""⟩]` |
| `remap` of the reassigned path errors | `(Err e, g, u)` | `[]` |
| otherwise | `add_transition … u …`, `(Ok () / Err (Transition _), g₁, u)` | `[⟨loopTerms ts, u, ""⟩]` |

The two `add_transition` branches are covered by `AddTransitionMapSpecs.add_transition_ok_true`
(the group grows by exactly the appended transition, and `MapWF` is preserved) and by
`add_transition_ok_false'` below (the group is returned unchanged, and the appended rule was
already a rule of the group — which is what makes the *duplicate* branch invisible at the
`groupRules`-membership level).

Two hypotheses of `ComboStep` are *not* structural facts about the group and are carried
explicitly:

* `WritesOk pre pwm r pw ts` — the trie residue: the matching-writes step succeeds and leaves the
  write map alone, so that the output state the code computes (from that map) is the one `app`
  names;
* `RemapTermsBounded r ts` — the capacity bound of the merge inside `remap_single_tape_terms`,
  needed here because the `Ok` branch of `remap_single_tape_terms_eq` is what identifies the
  product `val`, hence the value of `is_representable`, hence whether anything is emitted at all.

Neither is a *conclusion* weakening: the conclusion is exactly `ComboStep`'s.
-/
import AutomataBuilder.ComboAppSpecs
import AutomataBuilder.AddTransitionMapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation

set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le

namespace AutomataBuilder.ComboStepSpec

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev V := Std.Usize

/-! ## §1 The small bridges -/

/-- `toSRuleA` reads the input terms' *value* and the output state, and nothing else. -/
theorem toSRuleA_congr {ρ : Remap} {t t' : ATr}
    (ht : t.input_terms.val = t'.input_terms.val)
    (ho : t.output_state = t'.output_state) :
    toSRuleA ρ t = toSRuleA ρ t' := by
  simp only [toSRuleA, toTransition, ht, ho]

/-- The `?` operator's `branch` at an `ok` value.  Stated on `branch`'s own application (not on
the `match` it unfolds to): rewriting inside the value of a `do`-bind only works through the
constant, and a `match` that is the argument of a bind is not iota-reduced by `simp`. -/
theorem branch_ok {α β : Type _} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result α β)
      = Result.ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

/-- ... and at an `err` value. -/
theorem branch_err {α β : Type _} (e : β) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result α β)
      = Result.ok (core.ops.control_flow.ControlFlow.Break
          (core.result.Result.Err e : core.result.Result Never β)) := rfl

/-- The terms of the vector `loop1`/`loop2` build are the combo's own terms. -/
theorem loopTerms_val (ts : TermSlice) :
    (AutomataBuilder.ComboAppSpecs.loopTerms ts).val = ts.val :=
  alloc.vec.Vec.from_val ts.val ts.property

/-- `remapRes` only reads the slice's list, so two slices with the same list have the same
value.  (This is what lets `app`, which builds its slice with `Vec.from`, meet the code, which
builds it with `Vec::collect`.) -/
theorem remapRes_congr (r : RemapC) {s1 s2 : Slice MTState} (h : s1.val = s2.val) :
    AutomataBuilder.ComboLeafSpecs.remapRes r s1
      = AutomataBuilder.ComboLeafSpecs.remapRes r s2 := by
  have hs : s1 = s2 := (Slice.eq_iff s1 s2).mpr h
  rw [hs]

/-- `is_representable`'s value on the product `remap_single_tape_terms` produced, in the form of
`ComboAppSpecs.isRepr` (which reads the *list* of merged terms). -/
theorem isRepr_of_val (rep : RepIdx) (ps : List MTP) (val : MTP)
    (hl : val._terms.val = AutomataBuilder.RemapTermsSpecs.mergeTerms ps) :
    automata.multi_tape_builder.RepresentabilityIndex.is_representable rep val
      = Result.ok
          (AutomataBuilder.ComboAppSpecs.isRepr rep
            (AutomataBuilder.RemapTermsSpecs.mergeTerms ps)) := by
  rw [AutomataBuilder.RepresentabilityValueSpecs.is_representable_eq]
  simp only [AutomataBuilder.ComboAppSpecs.isRepr]
  rw [← AutomataBuilder.RepresentabilityValueSpecs.anyEntryL_eq]
  simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] at hl ⊢
  rw [hl]

/-- The annotation `_transition_for_combo` puts on the emitted transition is `""`: the product
`remap_single_tape_terms` produced carries an empty annotation, and `product_repr` renders it as
the empty string. -/
theorem annotation_eq (val : MTP) (ha : val._annotation = "") :
    (if decide (val._annotation = "") = true then
        automata.multi_tape_builder.product_repr val
      else alloc.string.String.Insts.CoreCloneClone.clone val._annotation)
      = Result.ok "" := by
  rw [ha]
  simp [AutomataBuilder.ProductWritesSpecs.product_repr_eq]

/-! ## §2 The duplicate branch of `add_transition`, without the map lookup

`AddTransitionMapSpecs.add_transition_ok_false` asks for the map lookup that produced the
duplicate index; inside `_transition_for_combo` that lookup is buried in `add_transition`'s own
`do` block.  The lookup exists (the `HashMap` scan is total) and it cannot be `none` (the fresh
branch would have returned `Ok true`, not `Ok false`), so the branch is recoverable from the
`ok` equation alone. -/

theorem add_transition_ok_false' (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (ρ : Remap) (g' : Group) (hwf : MapWF self)
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann
      = Result.ok (core.result.Result.Ok false, g')) :
    g' = self ∧
    ∀ R : SRule, R ∈ [⟨ts, os, ann⟩].filterMap (toSRuleA ρ) → R ∈ groupRules ρ self := by
  obtain ⟨o, ho⟩ := AutomataBuilder.ComboStepTotalSpecs.hashMap_get_total self.transitions_map ts
  cases o with
  | some i =>
    exact AutomataBuilder.AddTransitionMapSpecs.add_transition_ok_false self ts os ban ann i ρ g'
      hwf ho h
  | none =>
    exfalso
    have h0 := h
    unfold automata.rule_generator.AutomataTransitionsGroup.add_transition at h0
    obtain ⟨o1, hget, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
    rw [ho] at hget
    simp only [Result.ok.injEq] at hget
    subst hget
    obtain ⟨ns, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
    obtain ⟨ii, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
    split at h0
    · obtain ⟨a1, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      obtain ⟨a2, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      obtain ⟨a3, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      obtain ⟨s, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      obtain ⟨s1, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      have h1 : core.result.Result.Err s1 = core.result.Result.Ok false :=
        congrArg Prod.fst (Result.ok_injective h0)
      cases h1
    · obtain ⟨it, -, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      obtain ⟨inv, hloop, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
      cases inv with
      | some err =>
        have h1 : core.result.Result.Err err = core.result.Result.Ok false :=
          congrArg Prod.fst (Result.ok_injective h0)
        cases h1
      | none =>
        obtain ⟨v, hv, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
        obtain ⟨p, hins, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
        obtain ⟨v1, hpush, h0⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h0
        have h1 : core.result.Result.Ok true = core.result.Result.Ok false :=
          congrArg Prod.fst (Result.ok_injective h0)
        cases h1

/-! ## §3 The step

Notation for the goal below: `A` and `g₁` are the two `add_transition` calls' results, and `hfm`
says that the transition `app` names has the same `toSRuleA` as the one the code appended
(`toSRuleA` reads only `input_terms.val` and `output_state`). -/

theorem comboStep
    (r : RemapC) (rep : RepIdx) (pre : MTPT)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (v : alloc.vec.Vec MTT) (b : Bool) (sc : String) (pw : WriteMap)
    (ρ : Remap) :
    ComboStep r rep pre pwm v b sc pw (AutomataBuilder.ComboAppSpecs.app r rep pw) ρ := by
  intro htrie ts g u res g' u' hwf hlen_g hlen_u hw hremb hok
  -- the annotation read, the write-map clone, the `Str` view of the annotation
  have hann : automata.terms_multitape.MultiTapeProduct.get_annotation
      { _terms := v, _optimized := b, _annotation := sc } = Result.ok sc := rfl
  have hcl : alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
      core.clone.CloneU16 core.clone.CloneU32
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone pw = Result.ok pw :=
    AutomataBuilder.CloneSpecs.btreeMap_clone_id core.clone.CloneU16 core.clone.CloneU32
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      AutomataBuilder.ComboStepTotalSpecs.u16_clone_id
      AutomataBuilder.ComboStepTotalSpecs.u32_clone_id pw
  obtain ⟨ann, hder⟩ : ∃ ann : Str,
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sc = Result.ok ann := ⟨_, rfl⟩
  unfold automata.multi_tape_builder.MultiTapeBuilder._transition_for_combo at hok
  simp only [hann, hcl, hder, Aeneas.Std.bind_ok] at hok
  rcases AutomataBuilder.RemapTermsSpecs.remap_single_tape_terms_eq r ts ann hremb
    with ⟨ps, hps, val, hres, hval1, hval2, hval3⟩ | ⟨e, he, hres⟩
  · -- ## the remap produced the product `val`
    have hisRepr : automata.multi_tape_builder.RepresentabilityIndex.is_representable rep val
        = Result.ok
          (AutomataBuilder.ComboAppSpecs.isRepr rep
            (AutomataBuilder.RemapTermsSpecs.mergeTerms ps)) :=
      isRepr_of_val rep ps val hval1
    simp only [hres, Aeneas.Std.bind_ok] at hok
    rw [branch_ok val] at hok
    simp only [Aeneas.Std.bind_ok] at hok
    simp only [hisRepr, Aeneas.Std.bind_ok] at hok
    by_cases hb : AutomataBuilder.ComboAppSpecs.isRepr rep
        (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true
    · -- ## representable
      rw [if_pos hb] at hok
      obtain ⟨res1, cpw1, hres1⟩ :=
        AutomataBuilder.ProductWritesSpecs.apply_matching_product_writes_total
          (hload := htrie) pwm val pw
      obtain ⟨hres1ok, hcpw⟩ := hw ps val hps hval1 hval2 hval3 res1 cpw1 hres1
      rw [hres1, hres1ok, hcpw] at hok
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
      rw [branch_ok ()] at hok
      simp only [Aeneas.Std.bind_ok] at hok
      -- loop 0: the terms at output position `0`
      simp only [show core.slice.Slice.iter ts
          = Result.ok (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) from rfl,
        Aeneas.Std.bind_ok] at hok
      obtain ⟨it0, hit0, hval0⟩ :=
        AutomataBuilder.ComboStepTotalSpecs.transitionForComboLoop0_eq
          (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
          (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining]
            using Slice.length_ineq ts)
      simp only [hit0, Aeneas.Std.bind_ok] at hok
      have hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = it0.val := by
        have h := hval0
        simp only [alloc.vec.Vec.new, List.nil_append,
          AutomataBuilder.LoopSpecs.remaining, List.drop_zero] at h
        exact h.symm
      by_cases hlt : (alloc.vec.Vec.len it0 != 1#usize) = true
      · -- ## the term count is not one: `Invalid`
        simp only [if_pos hlt, AutomataBuilder.ComboTotalSpecs.terms_repr_eq,
          core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, alloc.fmt.format,
          core.hint.must_use, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩
      · -- ## exactly one term at output position `0`
        simp only [if_neg hlt] at hok
        have hlen1 : it0.val.length = 1 := by simpa using hlt
        obtain ⟨t, ht, hsingle⟩ :
            ∃ t : Term, it0.val[0]? = some t ∧ it0.val = [t] := by
          cases hv : it0.val with
          | nil => simp [hv] at hlen1
          | cons x xs =>
            cases xs with
            | nil => exact ⟨x, by simp, by simp [hv]⟩
            | cons y ys => simp [hv] at hlen1
        have hat1 : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t] := by
          rw [hat, hsingle]
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Term) it0 0#usize
            = Result.ok t := by
          refine AutomataBuilder.ComboStepTotalSpecs.vec_index_eq_of_getElem? it0 0#usize ?_
          simpa using ht
        simp only [hidx, Aeneas.Std.bind_ok] at hok
        simp only [AutomataBuilder.ComboLeafSpecs.rev_lookup_eq, Aeneas.Std.bind_ok] at hok
        cases hrv : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state with
        | Err e2 =>
          rw [hrv] at hok
          rw [branch_err e2] at hok
          simp only [Aeneas.Std.bind_ok] at hok
          simp only [AutomataBuilder.ComboStepTotalSpecs.fromResidual_eq,
            Aeneas.Std.bind_ok] at hok
          simp only [Result.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl⟩ := hok
          exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩
        | Ok o =>
          rw [hrv] at hok
          cases o with
          | none =>
            -- ## the HALT transition
            rw [branch_ok (none : Option (alloc.vec.Vec MTState))] at hok
            simp only [Aeneas.Std.bind_ok] at hok
            simp only [alloc.string.String.new,
              automata.terms_multitape.MultiTapeProduct.get_annotation,
              alloc.string.String.is_empty, Aeneas.Std.bind_ok] at hok
            rw [annotation_eq val hval3] at hok
            simp only [Aeneas.Std.bind_ok] at hok
            obtain ⟨it1, hit1, hval1'⟩ :=
              AutomataBuilder.ComboStepTotalSpecs.transitionForComboLoop1_eq
                (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
                (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining]
                  using Slice.length_ineq ts)
            simp only [hit1, Aeneas.Std.bind_ok] at hok
            have hit1v : it1.val = ts.val := by
              have h := hval1'
              simp only [alloc.vec.Vec.new, List.nil_append,
                AutomataBuilder.LoopSpecs.remaining, List.drop_zero] at h
              exact h
            obtain ⟨r3, g1, h3, -⟩ :=
              AutomataBuilder.ComboStepTotalSpecs.add_transition_total_len g it1
                automata.rule_generator.HALT_STATE true "" hwf hlen_g
            simp only [h3, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
            -- what `app` names
            have happ : AutomataBuilder.ComboAppSpecs.app r rep pw ts
                = [⟨AutomataBuilder.ComboAppSpecs.loopTerms ts,
                    automata.rule_generator.HALT_STATE, ""⟩] := by
              simp only [AutomataBuilder.ComboAppSpecs.app, AutomataBuilder.ComboAppSpecs.emitted,
                hps, hb, hat1, hrv, Bool.true_and, ite_true]
            have hfm : [⟨it1, automata.rule_generator.HALT_STATE, ""⟩].filterMap (toSRuleA ρ)
                = [⟨AutomataBuilder.ComboAppSpecs.loopTerms ts,
                    automata.rule_generator.HALT_STATE, ""⟩].filterMap (toSRuleA ρ) := by
              have key := toSRuleA_congr (ρ := ρ)
                (t := (⟨it1, automata.rule_generator.HALT_STATE, ""⟩ : ATr))
                (t' := (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts,
                  automata.rule_generator.HALT_STATE, ""⟩ : ATr))
                (by rw [hit1v, loopTerms_val]) rfl
              simp only [List.filterMap_cons, List.filterMap_nil, key]
            cases r3 with
            | Ok rb =>
              rw [AutomataBuilder.ComboStepTotalSpecs.mapErr_transition_ok rb] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              rw [branch_ok rb] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              cases rb with
              | true =>
                obtain ⟨hwf1, -, -, -, hiff⟩ :=
                  AutomataBuilder.AddTransitionMapSpecs.add_transition_ok_true g it1
                    automata.rule_generator.HALT_STATE true "" ρ g1 hwf h3
                simp only [Result.ok.injEq, Prod.mk.injEq] at hok
                obtain ⟨rfl, rfl, rfl⟩ := hok
                refine ⟨hwf1, ?_, ?_⟩
                · intro _ R
                  rw [hiff R, happ, hfm]
                · intro hcon
                  exact absurd rfl hcon
              | false =>
                obtain ⟨hg1, hrule⟩ :=
                  add_transition_ok_false' g it1 automata.rule_generator.HALT_STATE true "" ρ g1
                    hwf h3
                simp only [Result.ok.injEq, Prod.mk.injEq] at hok
                obtain ⟨rfl, rfl, rfl⟩ := hok
                refine ⟨?_, ?_, ?_⟩
                · rw [hg1]; exact hwf
                · intro _ R
                  rw [hg1, happ, ← hfm]
                  constructor
                  · intro h
                    exact Or.inl h
                  · intro h
                    rcases h with h | h
                    · exact h
                    · exact hrule R h
                · intro hcon
                  exact absurd rfl hcon
            | Err msg =>
              rw [AutomataBuilder.ComboStepTotalSpecs.mapErr_transition_eq msg] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              rw [branch_err (automata.multi_tape_builder.CompileTapesError.Transition msg)]
                at hok
              simp only [Aeneas.Std.bind_ok] at hok
              simp only [AutomataBuilder.ComboStepTotalSpecs.fromResidual_eq,
                Aeneas.Std.bind_ok] at hok
              simp only [Result.ok.injEq, Prod.mk.injEq] at hok
              obtain ⟨rfl, rfl, rfl⟩ := hok
              have hg1 : g1 = g :=
                AutomataBuilder.AddTransitionMapSpecs.add_transition_err g it1
                  automata.rule_generator.HALT_STATE true "" msg g1 h3
              subst hg1
              exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩
          | some sp =>
            -- ## the reassigned, remapped state path
            rw [branch_ok (some sp)] at hok
            simp only [Aeneas.Std.bind_ok] at hok
            obtain ⟨osp, hosp, hvalosp⟩ :=
              AutomataBuilder.ComboLeafSpecs.reassign_state_path_eq
                (alloc.vec.Vec.deref sp) pw
            simp only [hosp, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
            rw [AutomataBuilder.ComboLeafSpecs.remap_eq] at hok
            simp only [Aeneas.Std.bind_ok] at hok
            cases hr : AutomataBuilder.ComboLeafSpecs.remapRes r
                (alloc.vec.Vec.deref osp) with
            | Err e2 =>
              rw [hr] at hok
              rw [branch_err e2] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              simp only [AutomataBuilder.ComboStepTotalSpecs.fromResidual_eq,
                Aeneas.Std.bind_ok] at hok
              simp only [Result.ok.injEq, Prod.mk.injEq] at hok
              obtain ⟨rfl, rfl, rfl⟩ := hok
              exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩
            | Ok val2 =>
              rw [hr] at hok
              rw [branch_ok val2] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              simp only [alloc.string.String.new,
                automata.terms_multitape.MultiTapeProduct.get_annotation,
                alloc.string.String.is_empty, Aeneas.Std.bind_ok] at hok
              rw [annotation_eq val hval3] at hok
              simp only [Aeneas.Std.bind_ok] at hok
              obtain ⟨it2, hit2, hval2'⟩ :=
                AutomataBuilder.ComboStepTotalSpecs.transitionForComboLoop2_eq
                  (⟨ts, 0#usize⟩ : core.slice.iter.Iter Term) (alloc.vec.Vec.new Term)
                  (by simpa [alloc.vec.Vec.new, AutomataBuilder.LoopSpecs.remaining]
                    using Slice.length_ineq ts)
              simp only [hit2, Aeneas.Std.bind_ok] at hok
              have hit2v : it2.val = ts.val := by
                have h := hval2'
                simp only [alloc.vec.Vec.new, List.nil_append,
                  AutomataBuilder.LoopSpecs.remaining, List.drop_zero] at h
                exact h
              obtain ⟨r4, g1, h4, -⟩ :=
                AutomataBuilder.ComboStepTotalSpecs.add_transition_total_len g it2 val2 true ""
                  hwf hlen_g
              simp only [h4, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
              -- the value `app` computes for the reassigned path
              have hr' : AutomataBuilder.ComboLeafSpecs.remapRes r
                    (alloc.vec.Vec.deref
                      (AutomataBuilder.ComboAppSpecs.reassignedPath
                        (alloc.vec.Vec.deref sp) pw))
                  = .Ok val2 := by
                rw [← hr]
                refine remapRes_congr r ?_
                simp only [AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from,
                  alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.from_val]
                rw [hvalosp]
                simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
              have happ : AutomataBuilder.ComboAppSpecs.app r rep pw ts
                  = [⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, val2, ""⟩] := by
                simp only [AutomataBuilder.ComboAppSpecs.app, AutomataBuilder.ComboAppSpecs.emitted,
                  hps, hb, hat1, hrv, hr', Bool.true_and, ite_true]
              have hfm : [⟨it2, val2, ""⟩].filterMap (toSRuleA ρ)
                  = [⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, val2, ""⟩].filterMap
                      (toSRuleA ρ) := by
                have key := toSRuleA_congr (ρ := ρ)
                  (t := (⟨it2, val2, ""⟩ : ATr))
                  (t' := (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, val2, ""⟩ : ATr))
                  (by rw [hit2v, loopTerms_val]) rfl
                simp only [List.filterMap_cons, List.filterMap_nil, key]
              cases r4 with
              | Ok rb =>
                rw [AutomataBuilder.ComboStepTotalSpecs.mapErr_transition_ok rb] at hok
                simp only [Aeneas.Std.bind_ok] at hok
                rw [branch_ok rb] at hok
                simp only [Aeneas.Std.bind_ok] at hok
                cases rb with
                | true =>
                  obtain ⟨hwf1, -, -, -, hiff⟩ :=
                    AutomataBuilder.AddTransitionMapSpecs.add_transition_ok_true g it2
                      val2 true "" ρ g1 hwf h4
                  simp only [Result.ok.injEq, Prod.mk.injEq] at hok
                  obtain ⟨rfl, rfl, rfl⟩ := hok
                  refine ⟨hwf1, ?_, ?_⟩
                  · intro _ R
                    rw [hiff R, happ, hfm]
                  · intro hcon
                    exact absurd rfl hcon
                | false =>
                  obtain ⟨hg1, hrule⟩ :=
                    add_transition_ok_false' g it2 val2 true "" ρ g1 hwf h4
                  simp only [Result.ok.injEq, Prod.mk.injEq] at hok
                  obtain ⟨rfl, rfl, rfl⟩ := hok
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hg1]; exact hwf
                  · intro _ R
                    rw [hg1, happ, ← hfm]
                    constructor
                    · intro h
                      exact Or.inl h
                    · intro h
                      rcases h with h | h
                      · exact h
                      · exact hrule R h
                  · intro hcon
                    exact absurd rfl hcon
              | Err msg =>
                rw [AutomataBuilder.ComboStepTotalSpecs.mapErr_transition_eq msg] at hok
                simp only [Aeneas.Std.bind_ok] at hok
                rw [branch_err (automata.multi_tape_builder.CompileTapesError.Transition msg)]
                  at hok
                simp only [Aeneas.Std.bind_ok] at hok
                simp only [AutomataBuilder.ComboStepTotalSpecs.fromResidual_eq,
                  Aeneas.Std.bind_ok] at hok
                simp only [Result.ok.injEq, Prod.mk.injEq] at hok
                obtain ⟨rfl, rfl, rfl⟩ := hok
                have hg1 : g1 = g :=
                  AutomataBuilder.AddTransitionMapSpecs.add_transition_err g it2 val2 true ""
                    msg g1 h4
                subst hg1
                exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩
    · -- ## not representable: push the product and emit nothing
      simp only [if_neg hb] at hok
      obtain ⟨u1, hpush, -⟩ :=
        AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq u val hlen_u
      simp only [hpush, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at hok
      simp only [Result.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl, rfl⟩ := hok
      have hbf : AutomataBuilder.ComboAppSpecs.isRepr rep
          (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = false :=
        Bool.eq_false_iff.mpr hb
      have happ : AutomataBuilder.ComboAppSpecs.app r rep pw ts = [] := by
        simp only [AutomataBuilder.ComboAppSpecs.app, AutomataBuilder.ComboAppSpecs.emitted,
          hps, hbf, Bool.false_and, Bool.false_eq_true, ite_false]
      refine ⟨hwf, ?_, ?_⟩
      · intro _ R
        rw [happ, List.filterMap_nil]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd h' (List.not_mem_nil))⟩
      · intro hcon
        exact absurd rfl hcon
  · -- ## the remap failed
    simp only [hres, Aeneas.Std.bind_ok] at hok
    rw [branch_err e] at hok
    simp only [Aeneas.Std.bind_ok] at hok
    simp only [AutomataBuilder.ComboStepTotalSpecs.fromResidual_eq, Aeneas.Std.bind_ok] at hok
    simp only [Result.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl, rfl⟩ := hok
    exact ⟨hwf, fun hcon => absurd hcon (by simp), fun _ => rfl⟩

end AutomataBuilder.ComboStepSpec
