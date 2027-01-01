/-
`href` **from the code's own `remap` equation** — the closure-free route.

`href`'s conclusion (`WhitelistContentSpecs` §8, `WhitelistPairsSpecs`) is

    ∃ u, remapRes r (reassignedPath sp0 pw) = .Ok u ∧ (reassignedPath sp0 pw, u) ∈ entries

for the **reassigned** output path.  Both existing routes get it from a *closure property of the
relation the covering map builds* (`OverlapClosed`, or its pair-level weakening `PairClosedX`), which
session 78 measured to be **false** on automata `compile_tapes` accepts
(`/workspace/summaries/claim2_pair_closed_refutation.md`).  This module is the third route, and the
one the code itself supplies:

* the transition generation calls `remap` on exactly the reassigned output path, with a `?`
  (`multi_tape_builder.rs:1869`), so **compile success gives `remap r (reassignedPath sp0 pw) =
  Ok u`** for the combos the loop processes — a value fact about the compiler's own call, not a
  property of the overlap relation;
* the *membership* half of `href` then costs nothing: `remap`'s answer **is** the entry's id, so
  the entry is the very `Vec` that was looked up (`RemapCodeGlue.mem_entries_of_remapRes`, a
  `Vec.ext` away from `remapRes_witness`).

So `§1` states the membership lemma in `remapRes`-only form, and `§2` is the `dspec`-level `href`
with **no closure hypothesis at all**: `OverlapClosed`, `StatesClosed`, `Covers`, `PairClosedX` are
all gone, and the only extra input is the forward equation on the reassigned path — the shape of
`CompileTapesEnumeration.hqwf_remap_of_comboPairs` / `hvalid`, which `loop2` already hands over for
the paths *it* remaps.  `§3` closes the loop at the per-combo level: `app`'s value (the emitting
branch of `_transition_for_combo`, `ComboStepSpec`/`ComboAppSpecs`) *is* that equation, so the
`href` hypothesis of `emitsRuleOf_of_shape` / `emitsRuleOf_of_shape_remap` is derived, not assumed;
`§4` is the per-combo consumer in that form.

Measured (`/workspace/measure59/href_eq.py`, 3 × 4000 random automata, 379 compiling): the equation
holds at **2137/2137** of the emitted rules' `remap` calls (0 failures), the *same* instances on
which `XTotal`/`OffZeroTotalX` fail (11 automata) and `PairClosedX` fails for a `genList` path the
map builds (2 automata); 120 further calls answer a sentinel (`HALT`) because the *reassigned* path
is a halt path — the `HaltB`/`VoidB` side conditions `href` already carries, not a gap.
-/
import AutomataBuilder.WhitelistContentSpecs
import AutomataBuilder.CompileTapesComboMatch

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates genList)
open AutomataBuilder.RemapInvariants (MP MPV MPaths)
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.ComboAppSpecs (app loopTerms)

namespace AutomataBuilder.RemapHrefSpecs

abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev Term := automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev MStateVec := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev reassignedPath := AutomataBuilder.ComboAppSpecs.reassignedPath

/-! ## §1 `href`'s membership half, from `remapRes` alone -/

/-- **`href` for one path, with the closure hypotheses replaced by the forward `remap`
equation.**  The membership is `RemapCodeGlue.mem_entries_of_remapRes`; nothing here reads the
overlap relation, the whitelist, or the remap's `Indexed` shape. -/
theorem href_of_remapRes {r : MP} {sp : MPV} {u : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok u) :
    AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok u ∧
      (sp, u) ∈ r.tape_state_path_remap.entries :=
  ⟨hremap, AutomataBuilder.RemapCodeGlue.mem_entries_of_remapRes hH hV hremap⟩

/-- The same at the `reassignedPath` the transition generation remaps (`:1869`). -/
theorem href_of_remapRes_reassigned {r : MP} {sp0 : Slice MTState} {pw : WriteMap}
    {u : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (reassignedPath sp0 pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (reassignedPath sp0 pw)) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (reassignedPath sp0 pw)) = .Ok u) :
    AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref (reassignedPath sp0 pw)) = .Ok u ∧
      (reassignedPath sp0 pw, u) ∈ r.tape_state_path_remap.entries :=
  href_of_remapRes hH hV hremap

/-! ## §2 `href` after the state-path phase, with no closure hypothesis

`WhitelistContentSpecs.href_of_build_global_state_path_remap` (§8) concludes exactly this statement
from `WritesBound`/`CellsNe` **plus** `StatesClosed` and `OverlapClosed`; the pair-level sibling
(`WhitelistPairsSpecs.href_of_build_global_state_path_remap_pairs`) replaces the second by
`PairClosedX`.  Both closures are false on compiling instances (session 78), and neither is needed:
the reassigned path's `remap` equation is what `href` reads, so it is *the* extra input. -/

/-- **`href` from the phase, given the forward `remap` equation on the reassigned path.**  The
`dspec` is the phase's own (`build_global_state_path_remap_loop0`), and the hypothesis of the
postcondition's implication is the equation the transition generation computes with `?` at
`multi_tape_builder.rs:1869`. -/
theorem href_of_build_global_state_path_remap_remap
    (hnext : AutomataBuilder.WhitelistContentSpecs.IndexMapIterNextSpec)
    (pwm : PWM) (pw : WriteMap)
    (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : AutomataBuilder.WhitelistContentSpecs.ProductStatesNe pwm)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ []) (r : MP) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        ∀ (sp : MPaths), sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [] →
          ∀ sp0 ∈ sp.val, ∀ u : Std.U32,
            AutomataBuilder.ComboLeafSpecs.remapRes r
              (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp0) pw)) = .Ok u →
            AutomataBuilder.ComboLeafSpecs.remapRes r
                (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp0) pw)) = .Ok u ∧
              (reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
                r.tape_state_path_remap.entries) := by
  refine Std.WP.dspec_mono
    (AutomataBuilder.WhitelistContentSpecs.outputPath_build_global_state_path_remap hnext pwm pw
      hb hne overlaps ast tns htns) ?_
  intro mtsm ⟨hw, hsent⟩
  intro sp hsp sp0 hsp0 u hremap
  obtain ⟨hH, hV⟩ := hsent sp hsp sp0 hsp0
  exact href_of_remapRes_reassigned hH hV hremap

/-- **The whole `href` surface the enumeration consumes, from the same phase.**  One `dspec`
that hands over everything `emitsRuleOf_of_shape`'s `href`/`hH`/`hV` need of the output path —
`WritesWhitelisted` (so the write table is the product's own), the two sentinel exclusions, and the
**storage** of the reassigned path, conditional on the `remap` equation.  The closures of the
`OverlapClosed`/`PairClosedX` routes are absent; the equation is the single extra input, and (E) is
`app`'s value (§3/§4), i.e. the compiler's own `?`. -/
theorem href_build_global_state_path_remap
    (hnext : AutomataBuilder.WhitelistContentSpecs.IndexMapIterNextSpec)
    (pwm : PWM) (pw : WriteMap)
    (hb : AutomataBuilder.CompileTapesRefinement.WritesBound pwm pw)
    (hne : AutomataBuilder.WhitelistContentSpecs.ProductStatesNe pwm)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (tns : List Std.U16) (htns : tns ≠ []) (r : MP) :
    Std.WP.dspec
      (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
          let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
          automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
            iter mtsm)
      (fun mtsm =>
        AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw ∧
        (∀ (sp : MPaths), sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [] →
          ∀ sp0 ∈ sp.val,
            AutomataBuilder.ComboLeafSpecs.HaltB
              (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false ∧
            AutomataBuilder.ComboLeafSpecs.VoidB
              (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false ∧
            ∀ u : Std.U32,
              AutomataBuilder.ComboLeafSpecs.remapRes r
                (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp0) pw)) = .Ok u →
              (reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
                r.tape_state_path_remap.entries)) := by
  refine Std.WP.dspec_mono
    (AutomataBuilder.WhitelistContentSpecs.outputPath_build_global_state_path_remap hnext pwm pw
      hb hne overlaps ast tns htns) ?_
  intro mtsm ⟨hw, hsent⟩
  refine ⟨hw, fun sp hsp sp0 hsp0 => ?_⟩
  obtain ⟨hH, hV⟩ := hsent sp hsp sp0 hsp0
  exact ⟨hH, hV, fun u hremap =>
    AutomataBuilder.RemapCodeGlue.mem_entries_of_remapRes hH hV hremap⟩

/-! ## §3 The equation is `app`'s value: `href` derived, not assumed

`_transition_for_combo` reaches `global_state_path_remap.remap(&output_state_path)?` only after
`rev_lookup` returned `some sp` (else it emits `HALT_STATE`), and it emits

    ⟨loopTerms ts, u, ""⟩

only in the `remap = Ok u` branch — that is exactly `ComboAppSpecs.emitted`'s `.Ok u` case.  So
`app`'s value **is** the `href` equation, and `emitsRuleOf_of_shape`'s `href` hypothesis is a
consequence of the step's own value (which `ComboStepSpec` proves for every combo).  This is the
formal content of session 78's §5: what the walk needs is not a closure of the relation, but the
remap equation the compiler already checked. -/

/-- **`href` from `app`'s *membership*.**  If the combo emits `⟨loopTerms ts, u, ""⟩` and the
output-position term's `rev_lookup` finds `sp`, then `remap` of the reassigned path is `Ok u` — the
branch tree of `emitted`, read backwards.  Membership (rather than the equality of the whole list)
is the form the refinement layer hands over: the group's rule is
`toSRuleA ρ ⟨loopTerms ts, u, ""⟩`, so what is known about `app ts` is that this element is in it.
`app`'s value is at most a singleton, so the two forms agree. -/
theorem href_of_app_mem {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex} {pw : WriteMap}
    {ts : TermSlice} {t : Term} {sp : MStateVec} {u : Std.U32}
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok (some sp))
    (hmem : (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩ : ATr) ∈
      AutomataBuilder.ComboAppSpecs.app r rep pw ts) :
    AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u := by
  simp only [AutomataBuilder.ComboAppSpecs.app, AutomataBuilder.ComboAppSpecs.emitted, hat, hrev,
    Bool.and_true] at hmem
  cases hremap : AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val with
  | Err e => simp only [hremap] at hmem; exact absurd hmem (by simp)
  | Ok ps =>
    cases hrepr : AutomataBuilder.ComboAppSpecs.isRepr rep
        (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) with
    | false => simp only [hremap, hrepr] at hmem; exact absurd hmem (by simp)
    | true =>
      simp only [hremap, hrepr] at hmem
      cases hres : AutomataBuilder.ComboLeafSpecs.remapRes r
          (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) with
      | Err e => simp only [hres] at hmem; exact absurd hmem (by simp)
      | Ok u' =>
        simp only [hres, if_true, List.mem_singleton] at hmem
        have hstruct : (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u', ""⟩ : ATr) =
            ⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩ := hmem.symm
        have huu : u' = u :=
          congrArg (fun x : ATr => x.output_state) hstruct
        rw [← huu]

/-- The list-equality form (`app`'s value is what `app_eq_single` pins). -/
theorem href_of_app {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex} {pw : WriteMap}
    {ts : TermSlice} {t : Term} {sp : MStateVec} {u : Std.U32}
    (hat : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val = [t])
    (hrev : AutomataBuilder.ComboLeafSpecs.revLookupRes r t.state = .Ok (some sp))
    (happ : AutomataBuilder.ComboAppSpecs.app r rep pw ts =
      [⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩]) :
    AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u :=
  href_of_app_mem hat hrev (by rw [happ]; simp)

/-! ## §4 The per-combo consumer: `emitsRuleOf_of_shape`'s `href` is `app`'s value -/

/-- **`EmitsRuleOf` from the enumeration's shape, with `href` derived from the step's own
value.**  This is `CompileTapesComboMatch.emitsRuleOf_of_shape` with its `href` hypothesis replaced
by `happ : ⟨loopTerms ts, u, ""⟩ ∈ app r rep pw ts` — the value fact about the combo step that
`ComboStepSpec` proves for every combo, and the form `ComboRulesMatch`'s `filterMap` hands over
(the group rule is `toSRuleA ρ` of that element).  Nothing about the overlap relation, the whitelist's
closure, or the remap's storage is asked for. -/
theorem emitsRuleOf_of_shape_app {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ts : TermSlice}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct}
    {a : Pos → StatePath} {ps : List (Std.I64 × Std.U32)} {q0 : Std.I64 × Std.U32}
    {sp : MStateVec} {u : Std.U32}
    (hts : ts.val = AutomataBuilder.CompileTapesComboMatch.ComboTerms ps)
    (hps : ps.map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp'))
    (hwf : ComboWellFormed r rep ts)
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r q0.2 = .Ok (some sp))
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (hout : u.val = idOf ρ (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (hresout : revLookup ρ (idOf ρ (applyWritesToPath tapes (a 0) P.writes)) =
      some (applyWritesToPath tapes (a 0) P.writes))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    AutomataBuilder.CompileTapesComboMatch.EmitsRuleOf r rep pw ρ tapes P ts a := by
  obtain ⟨hat, -⟩ :
      AutomataBuilder.ComboStepSpecs.atOutputPos
          (AutomataBuilder.CompileTapesComboMatch.ComboTerms ps) =
        [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] ∧
      q0.2.val = idOf ρ (a 0) :=
    AutomataBuilder.CompileTapesComboMatch.atOutputPos_comboTerms hps
      (offsetsOf_nodup P) hzero hq0mem hq0v
  have hat' : AutomataBuilder.ComboStepSpecs.atOutputPos ts.val =
      [AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2] := by
    rw [hts]; exact hat
  have href := href_of_app_mem (t := AutomataBuilder.RemapPositionStatePathsSpecs.mkTerm q0.1 q0.2)
    hat' hsp happ
  exact AutomataBuilder.CompileTapesComboMatch.emitsRuleOf_of_shape hts hps hzero hq0mem hq0v
    hqwf hwf hsp href hout hres hresout htest

end AutomataBuilder.RemapHrefSpecs
