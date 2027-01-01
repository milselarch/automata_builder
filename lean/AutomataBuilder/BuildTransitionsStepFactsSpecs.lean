/-
**The step's facts for the assignment a combo denotes** — `hstep` of
`BuildTransitionsEnumerationSpecs.productFill_of_enumeration`, in the direction the enumeration
supplies it.

`ComboStepFactsOf` bundles three things:

1. `ComboWellFormed r rep ts` — the representability gate (a residue: the product's
   representability index, `hwf` of the end theorem);
2. one element of `app r rep pw ts`, with the model id of the output path — `ComboRuleAppSpecs`
   §5c/§5d, i.e. `mem_app_of_combo` + `revLookup_absRemap_of_reassignedPath`;
3. `hres`: the model remap reads each of the assignment's paths back from its id —
   `ComboEnumerationAppSpecs.hres_of_mem` reduces that to "the assignment's paths are *stored*".

What this module adds is the two inputs of (3) that the enumeration's own whitelist supplies, and
the assembly of (2)+(3) at the assignment `mkPath l0 ch` (the one `EnumSound` produces):

* §1 `mem_absRemap_of_remapRes` — a whitelisted code path's model image is *stored* in `absRemap r`
  (`Indexed` + the code's `remap` equation, read back through `revLookup`);
* §2 `hres_of_choice` — hence `hres` holds for `mkPath l0 ch`, the assignment a choice function
  gives (`mkPath_at_mem` turns the offset into the binding, `idOf_mkPath` is not even needed);
* §3 `revLookupRes_det` — two `revLookupRes` hits at one id name the same `Vec`, which is how the
  output path the code resolves is identified with the choice's path (what `hstep`'s
  `applyWritesToPath tapes (a 0) P.writes` needs);
* §4 `comboStepFactsOf_of_choice` — `ComboStepFactsOf rr rep pw (absR rr) tapes P ts (mkPath l0 ch)`
  from (1), (2) and §2, with the code's own `remap`/`rev_lookup` equations on the combo's output
  path as the only remaining inputs;
* §5 `ComboBindingFacts` — the code's four output-path facts at *one whitelisted path of one
  binding*, with `comboOutputFacts_of_binding` (the pair at offset `0` is reconstructed, so the
  residue no longer mentions the pair list) and `comboBindingFacts_of_whitelist` (the three
  producers of §"producers", applied at a binding); `pathOfVec_eq_mkPath_of_pairs` (the resolved
  output path *is* the assignment's offset-`0` path, so those inputs need no model assignment) and
  `comboStepFactsOf_of_pairs` — the same step with those inputs taken per binding;
* §6 `ComboReassignFacts` — the *reduced* form of that residue, and the one `hstep` now takes
  (`∀ p ∈ l0, p.1.val = 0 → ComboReassignFacts … p`; no pair list, no `ComboPairs`): the binding's
  whitelist is closed under the write map, and the model image of a reassigned path is the model's
  write application.  The `p.1.val = 0` is not an accident — the step reads the pair at offset `0`
  only, and elsewhere the write map's states (which are the *output* side's) need not be in that
  position's whitelist.  `comboBindingFacts_of_reassign` shows that the four facts of §5 follow from these
  two *plus the site's standing `hvalid`/`hH`/`hV`* — so `Covers`, `Indexed` and `WF r` are not
  needed at all;
* §7 `comboReassignFacts_of_analysis` — the second conjunct of `ComboReassignFacts` has a producer
  in the tree (`genList_tape_no_val_eq` + `lookupPath_pathOfList_of_mem` + `WriteTableAgrees` for the
  bridge); the first is the code's own output-path step (`ComboOutputRemap`, what loop3's `?`s
  enforce).  At the top-level theorems
  (`BuildTransitionsDenotationSpecs.productFill_of_denotation`,
  `BuildTransitionsEnumerationSpecs.productFill_of_enumeration`) it was stated in exactly that form
  — `hout` (the per-binding `ComboOutputRemap`), `htapes`, `tapes.Nodup`, and
  `WriteTableAgrees … p.2` at the bindings at offset `0` — and `ComboReassignFacts` is a
  definition those statements no longer mention.  (Sessions 87–89 also carried
  `WritesWhitelisted p.2 pw` here; §6 records why that form is not a fact about the code.)
  Since session 94 `hout` is not a hypothesis of those statements either: §8 turns it into a
  theorem from `hsub` + the facts `WhitelistContentSpecs.remapFacts_of_remap_states` reads off the
  code's two calls, so `WritesWhitelisted p.2 pw` is nowhere in the tree — even as a hypothesis.

Sections:

§1 `mem_absRemap_of_remapRes`;
§2 `hres_of_choice`;
§3 `revLookupRes_det`;
§4 `comboStepFactsOf_of_choice`;
§5 `ComboBindingFacts`, `comboOutputFacts_of_binding`, `comboBindingFacts_of_whitelist`,
   `pathOfVec_eq_mkPath_of_pairs`, `comboStepFactsOf_congr`, `comboStepFactsOf_of_pairs`;
§6 `ComboReassignFacts`, `comboBindingFacts_of_reassign`;
§7 `mem_whitelist_reassigned`, `pathOfVec_reassigned_eq_applyWrites`,
   `comboReassignFacts_of_analysis`, and what is left of `hstep`;
§8 `comboOutputRemap_of_phase` — `comboOutputRemap_of_global` fed with the `asts`-level facts
   `WhitelistContentSpecs.remapFacts_of_remap_states` proves from the code's own two calls; the
   two top-level theorems *apply* it (session 94), deriving `hout` from `hsub`
   (`BuildTransitionsConsistencySpecs`) and `hallowed`.  Session 97 replaced that last input by the
  code's own remap equation (`ReassignedRemapOk`, `comboOutputRemap_of_remap`): `hallowed`'s route
  is refuted (`AllowedClosed` is false on compiling automata), so `comboOutputRemap_of_phase` is
  kept for the record only.
-/
import AutomataBuilder.ComboEnumerationAppSpecs
import AutomataBuilder.CompileTapesEnumeration
import AutomataBuilder.BuildTransitionsProductSpecs
import AutomataBuilder.GenListSubSpecs
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.CompileTapesEnumeration
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)
open AutomataBuilder.CompileTapesComboMatch (ComboTerms)
open AutomataBuilder.RemapAbstraction (Indexed absRemap pathOfVec)
open AutomataBuilder.BuildTransitionsProductSpecs (ComboStepFactsOf ComboOutputFacts)

namespace AutomataBuilder.BuildTransitionsStepFactsSpecs

abbrev MState := automata.terms_multitape.MultiTapeState
abbrev MStateVec := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev Term := automata.terms.Term
abbrev TermSlice := Slice automata.terms.Term
abbrev absR (r : RemapC) : Remap := AutomataBuilder.RemapAbstraction.absRemap r

/-! ## §1 A whitelisted path is stored

`RemapCodeGlue.revLookup_absRemap_of_remapRes` reads the code's id of a path back as its model
image; `revLookup` is list indexing (`RemapAbstraction.revLookup_eq_get?`), so the image is one of
the model remap's entries. -/

/-- **A whitelisted code path's model image is stored in `absRemap r`.** -/
theorem mem_absRemap_of_remapRes {r : RemapC} (hidx : Indexed r) {v : MStateVec} {i : Std.U32}
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok i) :
    pathOfVec v ∈ absR r := by
  have hget : revLookup (absR r) i.val = some (pathOfVec v) :=
    AutomataBuilder.RemapCodeGlue.revLookup_absRemap_of_remapRes hidx hH hV hremap
  rw [AutomataBuilder.RemapAbstraction.revLookup_eq_get?] at hget
  exact List.mem_iff_getElem?.mpr ⟨i.val - 1, hget⟩

/-- **The enumeration's paths are stored**: for a choice function on the offset map's bindings,
the model path of every chosen code path is one of `absRemap r`'s entries. -/
theorem mem_absRemap_of_choice {r : RemapC} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {ch : Std.I64 × MTSM → List MState}
    (hidx : Indexed r)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    {p : Std.I64 × MTSM} (hp : p ∈ l0)
    (hch : ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) :
    AutomataBuilder.CompileTapesEnumeration.pathOfList (ch p) ∈ absR r := by
  have hgen : ch p ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ (ch p)).mp hch with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv⟩ := AutomataBuilder.CompileTapesEnumeration.exists_vec_of_mem_genList
    (p := p) hgen
  have hmem : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]; exact hch
  have hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok (f v) :=
    AutomataBuilder.CompileTapesEnumeration.remapRes_of_remap (hvalid p hp v hmem)
  have hmem' := mem_absRemap_of_remapRes hidx (hH p hp v hmem) (hV p hp v hmem) hremap
  rw [← hv, ← AutomataBuilder.CompileTapesEnumeration.pathOfVec_eq]
  exact hmem'

/-! ## §2 `hres` for the assignment a choice function gives

`hres` is `∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o)`; `hres_of_mem` turns it into
"`a`'s paths are stored".  For `a = mkPath l0 ch` the path at an offset is the chosen binding's
`pathOfList` (`mkPath_at_mem`), which §1 stores. -/

theorem hres_of_choice {r : RemapC} {P : MProduct} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {ch : Std.I64 × MTSM → List MState}
    (hidx : Indexed r)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hch : ∀ p ∈ l0, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) :
    ∀ o ∈ offsetsOf P,
      revLookup (absR r)
        (idOf (absR r) (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o))
        = some (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o) := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact nodup_eraseDups _
  refine AutomataBuilder.ComboEnumerationAppSpecs.hres_of_mem (ρ := absR r) ?_
  intro o ho
  rw [hkeys] at ho
  obtain ⟨p, hp, hpv⟩ := List.mem_map.mp ho
  have hmp : AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o
      = AutomataBuilder.CompileTapesEnumeration.pathOfList (ch p) := by
    rw [← hpv]
    exact AutomataBuilder.CompileTapesEnumeration.mkPath_at_mem l0 ch hkey p hp
  rw [hmp]
  exact mem_absRemap_of_choice hidx hvalid hH hV hp (hch p hp)

/-! ## §3 Two `rev_lookup` hits at one id are one path

The code's reverse scan is a function, so the path `app` resolves at the output id is the one the
choice reads — which is how the model's `applyWritesToPath tapes (a 0) P.writes` gets identified
with the path the code actually reassigned. -/

theorem revLookupRes_det {r : RemapC} {i : Std.U32} {sp sp' : MStateVec}
    (h : AutomataBuilder.ComboLeafSpecs.revLookupRes r i = .Ok (some sp))
    (h' : AutomataBuilder.ComboLeafSpecs.revLookupRes r i = .Ok (some sp')) : sp = sp' := by
  rw [h] at h'
  cases h'
  rfl

/-- **A `revLookupRes` hit and a whitelisted path with the same id have the same image.** -/
theorem pathOfVec_eq_of_revLookupRes {r : RemapC} (hwr : AutomataBuilder.RemapInvariants.WF r)
    {i : Std.U32} {sp v : MStateVec}
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r i = .Ok (some sp))
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok i) :
    pathOfVec sp = pathOfVec v := by
  have hv : sp = v :=
    revLookupRes_det hsp
      (AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwr hH hV hremap)
  rw [hv]

/-! ## §4 `ComboStepFactsOf` for the assignment of a choice function

The three conjuncts: the representability gate (a hypothesis: it is the product index's job, and
the end theorem already carries it as `hwf`), the emitted element (`mem_app_of_combo` for the
membership, `revLookup_absRemap_of_reassignedPath` for its output id), and `hres` (§2). -/

theorem comboStepFactsOf_of_choice {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {tapes : TapeOrder} {P : MProduct} {ts : TermSlice} {ps : List (Std.I64 × Std.U32)}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {f : MStateVec → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {q0 : Std.I64 × Std.U32} {sp : MStateVec} {u : Std.U32}
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hfg : ∀ v : MStateVec, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hch : ∀ p ∈ l0, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ComboWellFormed r rep ts)
    (hpairs : ComboPairs all_tape_nos overlaps ast g l0 ps)
    (hts : ts.val = ComboTerms ps)
    (hden : ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo),
        idOf (absR r) (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o)))))
    (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r q0.2 = .Ok (some sp))
    (href : AutomataBuilder.ComboLeafSpecs.remapRes r
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hHout : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)) = false)
    (hVout : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)) = false)
    (hbridge : pathOfVec (AutomataBuilder.ComboAppSpecs.reassignedPath
        (alloc.vec.Vec.deref sp) pw)
      = applyWritesToPath tapes
          (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch 0) P.writes) :
    ComboStepFactsOf r rep pw (absR r) tapes P ts
      (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch) := by
  have hps : ps.map (fun q => (q.1.val, q.2.val))
      = (offsetsOf P).map (fun o => (o, idOf (absR r)
          (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o))) :=
    AutomataBuilder.ComboEnumerationAppSpecs.idmap_of_terms hts hden
  have hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp') :=
    AutomataBuilder.ComboEnumerationAppSpecs.resolvable_of_pairs hwr hfg hvalid hH hV hpairs
  have happ : (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩ : ATr) ∈
      AutomataBuilder.ComboAppSpecs.app r rep pw ts :=
    AutomataBuilder.ComboRuleAppSpecs.mem_app_of_combo (ρ := absR r) (P := P)
      (a := AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch)
      (sp := sp) (ps := ps) (q0 := q0) (u := u)
      hts hps hzero hq0mem hq0v hqwf hwf hsp href
  have hout : revLookup (absR r) u.val
      = some (applyWritesToPath tapes
          (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch 0) P.writes) :=
    AutomataBuilder.ComboRuleAppSpecs.revLookup_absRemap_of_reassignedPath
      hwr.toRemapLinked.toIndexed hHout hVout href hbridge
  exact ⟨hwf, ⟨u, happ, hout⟩,
    hres_of_choice hwr.toRemapLinked.toIndexed hvalid hH hV hkeys hch⟩

/-! ## §5 The residue *per combo*, and the step for the pair list

`hstep` (`productFill_of_enumeration`) quantified over *all* `ts` and `a` with only the denotation
equation, and that is false-in-context: `ComboStepFactsOf`'s third conjunct (`hres`) needs the
assignment `a` to be a *choice reading* at the product's offsets, and its first two need the combo's
*provenance* (`ComboPairs`, from which `hqwf` comes).  Both are in scope at the two use sites —
`exists_comboPairs_of_mem_combinations` for `hsound`, `EnumComplete`'s conclusion for `hcomplete` —
and neither is in scope for a predicate quantified over `∀ ts a`.  So the step is restated over the
combo's *pair list* (`ps`), in the form

    hstep : ∀ ps, ComboPairs … l0 ps → ComboOutputFacts r pw tapes P ps

whose content is purely the code's: `BuildTransitionsProductSpecs.ComboOutputFacts` is the
`rev_lookup`/`remap`/`HaltB`/`VoidB`/`OutputPathGlue` bundle at the pair at offset `0`.  The one
model-side ingredient (`hbridge`'s `applyWritesToPath tapes (a 0) …`) is replaced by the *choice-free*
`applyWritesToPath tapes (pathOfVec sp) …`, and the identity `pathOfVec sp = mkPath l0 ch 0` is
`pathOfVec_eq_mkPath_of_pairs` below — which is why `hwr : WF r` (not just `Indexed`) enters the step.

The pair list is still not the residue's natural variable: every field of `ComboOutputFacts` is a
fact about *one whitelisted path of one binding*, and all three of their producers
(`href_of_genList_mem`, `outputPath_build_global_state_path_remap`,
`pathOfVec_reassignedPath_eq_applyWritesToPath`) are stated per binding and path.  So §5 first
transfers `ComboOutputFacts` *down* to the per-binding predicate `ComboBindingFacts`, and §6 then
reduces *that* to `ComboReassignFacts` — the form `hstep` asks for:

    ∀ p ∈ l0, p.1.val = 0 → ComboReassignFacts pw tapes P all_tape_nos overlaps ast p

— no pair list, no `ComboPairs`, no `mkPath`, no `Covers`/`Indexed`/`WF` (the pair at offset `0` is
reconstructed with `hzero`, and its id is `g` of the binding's chosen path, so `revLookupRes`'s hit
is that path).  The offset condition is what the use site needs and no more: `ComboOutputFacts` is
about the pair at offset `0`, so the residue is *not* claimed at the other bindings, where the write
map's states (the output side's) need not be in that position's whitelist.
-/

/-- **The code's output-path facts at one whitelisted path of one binding.**  At every path `v` of
`p`'s whitelist: the code's `remap` of the write-reassigned path succeeds (with id `u`), that path
is neither `HALT` nor `VOID`, and its model image is the model's own write application to `v`'s
image (`OutputPathGlue`).  No model assignment, no pair list. -/
def ComboBindingFacts (r : RemapC) (pw : WriteMap) (tapes : TapeOrder) (P : MProduct)
    (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (p : Std.I64 × MTSM) : Prop :=
  ∀ v : MStateVec,
    v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = .Ok u ∧
        AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = false ∧
        AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = false ∧
        pathOfVec (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw) =
          applyWritesToPath tapes (pathOfVec v) P.writes

/-- **`ComboOutputFacts` from the per-binding residue.**  The pair at offset `0` is the binding
`p0 : p0.1.val = 0` (`hzero` + `hkeys`), its id is `g (ch p0)` (`hps`), so the path `revLookupRes`
resolves is the choice's path `v0` for `p0` (`revLookupRes_of_remapRes` + `revLookupRes_det`), and
the four code facts come from `hbind` at `v0`.  Neither `ComboPairs` nor `mkPath` is used. -/
theorem comboOutputFacts_of_binding {r : RemapC} {pw : WriteMap} {tapes : TapeOrder}
    {P : MProduct} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {ps : List (Std.I64 × Std.U32)}
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hfg : ∀ v : MStateVec, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hch : ∀ p ∈ l0, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hps : ps = l0.map (fun p => (p.1, g (ch p))))
    (hbind : ∀ p ∈ l0, p.1.val = 0 →
      ComboBindingFacts r pw tapes P all_tape_nos overlaps ast p) :
    ComboOutputFacts r pw tapes P ps := by
  obtain ⟨p0, hp0, hp0v⟩ := List.mem_map.mp (by rw [← hkeys]; exact hzero)
  have hgen : ch p0 ∈ genList p0.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ (ch p0)).mp (hch p0 hp0) with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v0, hv0⟩ := AutomataBuilder.CompileTapesEnumeration.exists_vec_of_mem_genList
    (p := p0) hgen
  have hmem : v0.val ∈ insertAll eqL [] (genList p0.2 overlaps ast all_tape_nos.val []) := by
    rw [hv0]; exact hch p0 hp0
  obtain ⟨u, href, hHout, hVout, hbridge⟩ := hbind p0 hp0 hp0v v0 hmem
  have hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r (g (ch p0)) = .Ok (some v0) :=
    AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwr
      (hH p0 hp0 v0 hmem) (hV p0 hp0 v0 hmem)
      (by rw [AutomataBuilder.CompileTapesEnumeration.remapRes_of_remap
            (hvalid p0 hp0 v0 hmem), hfg v0, hv0])
  refine ⟨(p0.1, g (ch p0)), v0, u, ?_, hp0v, hsp, href, hHout, hVout, hbridge⟩
  rw [hps]
  exact List.mem_map.mpr ⟨p0, hp0, rfl⟩

/-- **The code's own step at the *output* path.**  For a binding's whitelisted path `v`, the
write-reassigned path (`ComboAppSpecs.reassignedPath` at the combo's write table `pw`) is

* accepted by the code's `remap` (`RemapInvariants` §12's `remapRes`, i.e. `MultiTapeStatePathRemap::remap`
  with its halt/void branches), and
* neither a `HALT` nor a `VOID` path (`ComboLeafSpecs.HaltB`/`VoidB`).

This is what `_transition_for_combo`'s own `?`s discharge — `rev_lookup`, `remap` of the reassigned
output state path, and `add_transition`'s halt/void validation all *error* rather than proceed — so
it is the residue the loop3 spec (`CompileTapesRefinement.ComboStep`) is a statement about.

It replaces, in the two top-level theorems, the whitelist closure `WritesWhitelisted p.2 pw` that
sessions 87–89 carried (`hww`), which is **not** a fact about the code: an offset entry's per-tape
set is the product's *input* term cells at that offset (`build_transitions_for_product`'s
`offset_tape_states_map`), while the write at that tape is the *output* cell, so at a rewriting
transition the written cell is not in the binding's own set (see `GenListSubSpecs`, and
`summaries/claim2_denotation.md` §17).  What *is* true lives one level up: the write cells are
states of the phase's map `asts` (`WhitelistContentSpecs` §7), so
`WritesWhitelisted asts pw` + `AllowedClosed overlaps ast pw` put the reassigned path among the
paths of `genList asts …` — exactly the set the code's remap stores
(`BuildRemapStatePathsSpecs.build_remap_state_paths_dspec`) — and the three facts above follow.
That route needs the sub-whitelist `hsub : cellStates p.2 tn ⊆ cellStates asts tn` of
`GenListSubSpecs`; it is the next session's reduction of this residue. -/
def ComboOutputRemap (r : RemapC) (pw : WriteMap) (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (p : Std.I64 × MTSM) : Prop :=
  ∀ v : MStateVec,
    v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = .Ok u ∧
        AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = false ∧
        AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = false

/-- `insertAll eqL []` adds nothing beyond the list itself (`[]` is already a member of every
`genList`). -/
theorem mem_insertAll_nil_iff {l : List (List automata.terms_multitape.MultiTapeState)}
    {v : List automata.terms_multitape.MultiTapeState} :
    v ∈ insertAll eqL [] l ↔ v ∈ l :=
  (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff eqL
    AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v).trans (by simp)

/-- **`ComboOutputRemap` from the phase's map** — the honest producer of §6's residue, and the
proof that the statement is *about the code* rather than a bespoke hypothesis:

* the written cells are states of the phase's map `asts` (`WritesWhitelisted asts pw`), so the
  write-reassigned path of a path of `genList asts …` is again one of them
  (`OutputPathGlue.mem_genList_map_reassignState`), and `AllowedClosed` is what makes the overlap
  filter survive the reassignment;
* that set of paths is exactly the code's remap domain
  (`BuildRemapStatePathsSpecs.build_remap_state_paths_dspec`: `build_remap_state_paths` returns
  `genList mtsm overlaps ast tape_nos []`), so the site's standing `remap` equation and the
  halt/void exclusions (`hvalid`/`hH`/`hV`, here at `asts`) apply to the reassigned path;
* the transport from the global map to the binding's is `hsub`
  (`GenListSubSpecs.mem_insertAll_genList_mono`) — the binding's per-tape sets are sub-whitelists of
  the phase's.

So `ComboOutputRemap r pw all_tape_nos overlaps ast p` follows from `{hsub, WritesWhitelisted asts pw,
AllowedClosed overlaps ast pw, hvalid, hH, hV}`, with no `WritesWhitelisted p.2 pw` anywhere.

**Session 97.**  `ha` is the problem: `AllowedClosed` is **false** on automata `compile_tapes`
accepts (`claim2_overlap_closed_finding.md` s53, `claim2_pair_closed_refutation.md` s78), so this
route made `hout` — and with it both top-level statements — vacuous there.
`comboOutputRemap_of_remap` below is the closure-free replacement: the same conclusion from the
code's own `remap` equation on the reassigned path (`ReassignedRemapOk`), with `hH`/`hV` supplied
*pointwise* (not via a `genList` membership) by `WhitelistContentSpecs.haltB_reassignedPath` /
`voidB_reassignedPath`.  This lemma stays as the statement-level record of the refuted route. -/
theorem comboOutputRemap_of_global {r : RemapC} {pw : WriteMap} {asts : MTSM}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {p : Std.I64 × MTSM}
    (hsub : ∀ tn : Std.U16,
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates p.2 tn ⊆
        AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn)
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted asts pw)
    (ha : AutomataBuilder.OutputPathGlue.AllowedClosed overlaps ast pw)
    (hvalid : ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList asts overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList asts overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList asts overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false) :
    ComboOutputRemap r pw all_tape_nos overlaps ast p := by
  intro v hv
  have hgen : v.val ∈ genList asts overlaps ast all_tape_nos.val [] :=
    AutomataBuilder.GenListSubSpecs.mem_genList_mono hsub all_tape_nos.val [] (mem_insertAll_nil_iff.mp hv)
  have hclos : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw).val
      ∈ genList asts overlaps ast all_tape_nos.val [] := by
    have hmap := AutomataBuilder.OutputPathGlue.mem_genList_map_reassignState hw ha
      all_tape_nos.val hgen
    have hval : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw).val
        = v.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw) := by
      simp only [AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val,
        AutomataBuilder.RemapCodeGlue.deref_val]
    rw [hval]
    exact hmap
  have hmem := mem_insertAll_nil_iff.mpr hclos
  refine ⟨f (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw),
    AutomataBuilder.CompileTapesEnumeration.remapRes_of_remap (hvalid _ hmem), hH _ hmem, hV _ hmem⟩

/-- **The code's `remap` equation on the write-reassigned path** — `ComboOutputRemap`'s
existential half, named on its own because it is the *only* part of that statement that the tree
cannot prove from the write map's contents.  It is the equation the transition generation's own
`remap` call computes with `?` (`multi_tape_builder.rs:1869`), i.e. the same `?`-shaped value fact
as `hvalid` at the *input* paths; `RemapHrefSpecs.href_of_remapRes` is the same fact at the `href`
level.  The closure statements that used to manufacture it (`AllowedClosed`, `OverlapClosed`,
`PairClosedX`) are **false** on automata `compile_tapes` accepts — see
`claim2_overlap_closed_finding.md` (s53) and `claim2_pair_closed_refutation.md` (s78). -/
noncomputable def ReassignedRemapOk (r : RemapC) (pw : WriteMap) (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (p : Std.I64 × MTSM) : Prop :=
  ∀ v : MStateVec,
    v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)) = .Ok u

/-- **`ComboOutputRemap` from the remap equation, without any closure hypothesis.**  The two
sentinel exclusions are *proved*: every state of the reassigned path is a `cellStates asts` cell —
the path's own cells by `hsub` + `WhitelistContentSpecs.cellStates_of_genList`, the written ones by
`WritesWhitelisted` — and the phase's cells are neither `HALT` nor `VOID`
(`WhitelistContentSpecs.cellStates_ne_halt_void_build_global_state_path_remap`, which the endpoints
read off `hphase`).  This is the honest producer of `hout` at the two top-level theorems since
session 97: `comboOutputRemap_of_phase` above is the same conclusion from `AllowedClosed`, whose
route is refuted. -/
theorem comboOutputRemap_of_remap {r : RemapC} {pw : WriteMap} {asts : MTSM}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l0 : List (Std.I64 × MTSM)}
    (hsub : ∀ p ∈ l0, ∀ tn : Std.U16,
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates p.2 tn ⊆
        AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn)
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted asts pw)
    (hneH : ∀ (tn : Std.U16) (c : Std.U32),
      c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn →
        c ≠ automata.rule_generator.HALT_STATE)
    (hneV : ∀ (tn : Std.U16) (c : Std.U32),
      c ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn →
        c ≠ automata.rule_generator.VOID_STATE)
    (htns : all_tape_nos.val ≠ [])
    (hremap : ∀ p ∈ l0, p.1.val = 0 →
      ReassignedRemapOk r pw all_tape_nos overlaps ast p) :
    ∀ p ∈ l0, p.1.val = 0 → ComboOutputRemap r pw all_tape_nos overlaps ast p := by
  intro p hp hp0 v hv
  have hgen : v.val ∈ genList p.2 overlaps ast all_tape_nos.val [] :=
    mem_insertAll_nil_iff.mp hv
  have hsp : ∀ s ∈ (alloc.vec.Vec.deref v).val,
      s.tape_cell_state ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts s.tape_no := by
    intro s hs
    rw [AutomataBuilder.RemapCodeGlue.deref_val] at hs
    exact hsub p hp s.tape_no
      (AutomataBuilder.WhitelistContentSpecs.cellStates_of_genList hgen s hs)
  have hnilv : v.val ≠ [] := by
    intro h0
    have hlen := AutomataBuilder.GenListPaths.genList_length_eq p.2 overlaps ast
      all_tape_nos.val [] hgen
    rw [h0] at hlen
    simp only [List.length_nil, List.nil_append, Nat.zero_add] at hlen
    exact htns (List.eq_nil_of_length_eq_zero hlen.symm)
  have hnil : (alloc.vec.Vec.deref v).val ≠ [] := by
    rw [AutomataBuilder.RemapCodeGlue.deref_val]
    exact hnilv
  obtain ⟨u, hu⟩ := hremap p hp hp0 v hv
  exact ⟨u, hu,
    AutomataBuilder.WhitelistContentSpecs.haltB_reassignedPath hw hsp hneH,
    AutomataBuilder.WhitelistContentSpecs.voidB_reassignedPath hw hsp hneV hnil⟩

/-- **What the write table must give at one binding.**  Two conjuncts, both at the *list* level of
the binding's whitelist (which is where the analysis' own predicates live):

1. the code's output-path step succeeds on every write-reassigned path (`ComboOutputRemap` —
   `remap` accepts it and it is neither `HALT` nor `VOID`);
2. the model image of that reassigned path is the model's write application
   (`OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath`, whose two halves are
   `GenListPaths.genList_tape_no_val_eq` and `WritesBound`'s `WritesWhitelisted`).

This is *all* that is left of `hstep` at a binding — see `comboBindingFacts_of_reassign`.  (Up to
session 89 the first conjunct was the binding's whitelist *closure* under the write map,
`WritesWhitelisted p.2 pw`; that is false at a rewriting transition, and the true form of the
statement is `ComboOutputRemap` — see its docstring.) -/
def ComboReassignFacts (r : RemapC) (pw : WriteMap) (tapes : TapeOrder) (P : MProduct)
    (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (p : Std.I64 × MTSM) : Prop :=
  ComboOutputRemap r pw all_tape_nos overlaps ast p ∧
  (∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
        pathOfVec (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw) =
          applyWritesToPath tapes (pathOfVec v) P.writes)

/-- **`ComboBindingFacts` from `ComboReassignFacts`.**  The whole of the reduction: the three
facts `RemapInvariants.href_of_genList_mem` and `outputPath_build_global_state_path_remap` were
being asked for at the reassigned path are `ComboOutputRemap`'s content read there, and the fourth
is the bridge.  So the residue needs neither `Covers`, nor `Indexed`, nor `WF r`, and no `sp`-vector
is exhibited. -/
theorem comboBindingFacts_of_reassign {r : RemapC} {pw : WriteMap} {tapes : TapeOrder}
    {P : MProduct} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {p : Std.I64 × MTSM}
    (h : ComboReassignFacts r pw tapes P all_tape_nos overlaps ast p) :
    ComboBindingFacts r pw tapes P all_tape_nos overlaps ast p := by
  intro v hv
  obtain ⟨hout, hbridge⟩ := h
  obtain ⟨u, hu, hHv, hVv⟩ := hout v hv
  exact ⟨u, hu, hHv, hVv, hbridge v hv⟩

/-- **The per-binding residue from its three producers.**  `sp` is the binding's whitelist read as
a vector of paths (`sp.val.map (fun x => x.val) = genList p.2 …`), and the hypotheses are exactly
what the three named lemmas take at a *binding*:

* `hcov : Covers r sp.val` — the remap stores the binding's whitelist
  (`RemapInvariants.build_remap_state_paths`);
* `hclos` — the whitelist is closed under the product's writes: the reassigned path of every
  whitelisted path is again one of the binding's whitelisted paths (`WritesWhitelisted` with
  `StatesClosed`/`OverlapClosed` — this is the one piece with real content left);
* `hhv` — the reassigned paths are neither `HALT` nor `VOID`
  (`WhitelistContentSpecs.outputPath_build_global_state_path_remap`, from `WritesBound` +
  `ProductStatesNe`);
* `htapes`/`hpw` — the two halves `OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath`
  asks for (`GenListPaths.genList_tape_no_val_eq` for the first, `WritesBound`'s `WritesWhitelisted`
  for the second).

The three lemmas are then applied at each whitelisted `v`, through `v = sp0`
(`alloc.vec.Vec.ext`, the identification `Covers`/`genList` gives). -/
theorem comboBindingFacts_of_whitelist {r : RemapC} {pw : WriteMap} {tapes : TapeOrder}
    {P : MProduct} {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    (hidx : Indexed r)
    (p : Std.I64 × MTSM) (sp : alloc.vec.Vec MStateVec)
    (hsp : sp.val.map (fun x => x.val) = genList p.2 overlaps ast all_tape_nos.val [])
    (hcov : AutomataBuilder.RemapInvariants.Covers r sp.val)
    (hclos : ∀ sp0 ∈ sp.val,
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val
        ∈ genList p.2 overlaps ast all_tape_nos.val [])
    (hhv : ∀ sp0 ∈ sp.val,
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false ∧
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false)
    (htapes : ∀ sp0 ∈ sp.val, (alloc.vec.Vec.deref sp0).val.map (fun s => s.tape_no.val) = tapes)
    (hpw : ∀ sp0 ∈ sp.val, ∀ s ∈ (alloc.vec.Vec.deref sp0).val, ∃ w : Std.U32,
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 s.tape_no pw.entries
        = some w ∧
      w.val = (writeOf P.writes s.tape_no.val).getD (lookupPath tapes (pathOfVec sp0) s.tape_no.val)) :
    ComboBindingFacts r pw tapes P all_tape_nos overlaps ast p := by
  intro v hv
  have hgen : v.val ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v.val).mp hv with h | h
    · exact absurd h (by simp)
    · exact h
  rw [← hsp] at hgen
  obtain ⟨sp0, hsp0, hsp0v⟩ := List.mem_map.mp hgen
  obtain ⟨hH, hV⟩ := hhv sp0 hsp0
  obtain ⟨u, hremap, -⟩ := AutomataBuilder.RemapInvariants.href_of_genList_mem hidx hcov p.2
    overlaps ast all_tape_nos.val hsp hsp0 (hclos sp0 hsp0) hH hV
  have hveq : v = sp0 := alloc.vec.Vec.ext v sp0 hsp0v.symm
  rw [hveq]
  exact ⟨u, hremap, hH, hV,
    AutomataBuilder.OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath
      (htapes sp0 hsp0) (hpw sp0 hsp0)⟩

/-- **The path the reverse scan resolves at the pair at offset `0` is the assignment's offset-`0`
path.**  The pair's id is `g` of the binding's chosen path (`hps`), the chosen path's image is
`pathOfList (ch p0) = mkPath l0 ch 0` (`mkPath_at_mem`), and `remapRes` of the chosen path is that
same id — so `revLookupRes`'s hit *is* that path (`revLookupRes_det`). -/
theorem pathOfVec_eq_mkPath_of_pairs {r : RemapC}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {f : MStateVec → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {ps : List (Std.I64 × Std.U32)}
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hfg : ∀ v : MStateVec, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkey : (l0.map (fun p => p.1.val)).Nodup)
    (hps : ps = l0.map (fun p => (p.1, g (ch p))))
    (hch : ∀ p ∈ l0, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))
    {q0 : Std.I64 × Std.U32} (hq0mem : q0 ∈ ps) (hq0v : q0.1.val = 0)
    {sp : MStateVec}
    (hsp : AutomataBuilder.ComboLeafSpecs.revLookupRes r q0.2 = .Ok (some sp)) :
    pathOfVec sp = AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch 0 := by
  rw [hps] at hq0mem
  obtain ⟨p0, hp0, hq0⟩ := List.mem_map.mp hq0mem
  have hp0v : p0.1.val = 0 := by rw [← hq0] at hq0v; simpa using hq0v
  have hq0snd : q0.2 = g (ch p0) := by rw [← hq0]
  have hgen : ch p0 ∈ genList p0.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ (ch p0)).mp (hch p0 hp0) with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv⟩ := AutomataBuilder.CompileTapesEnumeration.exists_vec_of_mem_genList
    (p := p0) hgen
  have hmem : v.val ∈ insertAll eqL [] (genList p0.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]; exact hch p0 hp0
  have hremap : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok q0.2 := by
    rw [AutomataBuilder.CompileTapesEnumeration.remapRes_of_remap (hvalid p0 hp0 v hmem),
      hfg v, hv, hq0snd]
  have hspv : sp = v := revLookupRes_det hsp
    (AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwr
      (hH p0 hp0 v hmem) (hV p0 hp0 v hmem) hremap)
  rw [hspv, AutomataBuilder.CompileTapesEnumeration.pathOfVec_eq, hv, ← hp0v,
    AutomataBuilder.CompileTapesEnumeration.mkPath_at_mem l0 ch hkey p0 hp0]

/-- **`ComboStepFactsOf` transfers along an agreement on the product's offsets.**  The residue reads
the assignment only at `offsetsOf P` (and at `0`, which is one of them), so an assignment agreeing
with the choice's reading there has the same step facts. -/
theorem comboStepFactsOf_congr {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ρ : Remap}
    {tapes : TapeOrder} {P : MProduct} {ts : TermSlice} {a a' : Pos → StatePath}
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hagree : ∀ o ∈ offsetsOf P, a' o = a o)
    (h : ComboStepFactsOf r rep pw ρ tapes P ts a) :
    ComboStepFactsOf r rep pw ρ tapes P ts a' := by
  obtain ⟨hwf, ⟨u, hin, hout⟩, hres⟩ := h
  refine ⟨hwf, ⟨u, hin, ?_⟩, fun o ho => ?_⟩
  · rw [hagree 0 hzero]; exact hout
  · rw [hagree o ho]; exact hres o ho

/-- **The step's facts for a combo and the choice it denotes, from the per-binding residue.**
This is `comboStepFactsOf_of_choice` with `hbridge`'s model path identified (§5) and the code-side
inputs taken per binding (`ComboBindingFacts`, via `comboOutputFacts_of_binding`).  The combo's pair
list is *reconstructed* from the choice (`comboPairs_map` + `hps`), so `ComboPairs` is not a
premise: the only provenance the step uses is that the pairs are the choice's image. -/
theorem comboStepFactsOf_of_pairs {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {tapes : TapeOrder} {P : MProduct} {ts : TermSlice}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {f : MStateVec → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {ps : List (Std.I64 × Std.U32)}
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hfg : ∀ v : MStateVec, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : MStateVec,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hch : ∀ p ∈ l0, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ComboWellFormed r rep ts)
    (hts : ts.val = ComboTerms ps)
    (hps : ps = l0.map (fun p => (p.1, g (ch p))))
    (hden : ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo),
        idOf (absR r) (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch o)))))
    (hstep : ∀ p ∈ l0, p.1.val = 0 →
      ComboReassignFacts r pw tapes P all_tape_nos overlaps ast p) :
    ComboStepFactsOf r rep pw (absR r) tapes P ts
      (AutomataBuilder.CompileTapesEnumeration.mkPath l0 ch) := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact nodup_eraseDups _
  have hbind : ∀ p ∈ l0, p.1.val = 0 →
      ComboBindingFacts r pw tapes P all_tape_nos overlaps ast p :=
    fun p hp hp0 => comboBindingFacts_of_reassign (hstep p hp hp0)
  have hpairs : ComboPairs all_tape_nos overlaps ast g l0 ps := by
    rw [hps]
    exact AutomataBuilder.CompileTapesEnumeration.comboPairs_map all_tape_nos overlaps ast g l0
      ch hch
  obtain ⟨q0, sp, u, hq0mem, hq0v, hsp, href, hHout, hVout, hbridge⟩ :=
    comboOutputFacts_of_binding hwr hfg hvalid hH hV hkeys hch hzero hps hbind
  have hb := pathOfVec_eq_mkPath_of_pairs hwr hfg hvalid hH hV hkey hps hch hq0mem hq0v hsp
  refine comboStepFactsOf_of_choice hwr hfg hvalid hH hV hkeys hch hzero hwf hpairs hts hden
    hq0mem hq0v hsp href hHout hVout ?_
  rw [hbridge, hb]

/-! ## §6 What is left of `hstep`

`ComboReassignFacts` is the residue `hstep` takes, at the binding at offset `0`:

    ComboOutputRemap r pw all_tape_nos overlaps ast p
  ∧ (∀ v ∈ whitelist p, pathOfVec (reassignedPath (deref v) pw)
      = applyWritesToPath tapes (pathOfVec v) P.writes)

where the first conjunct (`ComboOutputRemap`) is the code's *own* step at the output path: the
write-reassigned path is accepted by `remap` and is neither `HALT` nor `VOID`.  That is exactly what
`_transition_for_combo`'s `?`s (`rev_lookup`, `remap` of the reassigned output state path) and
`add_transition`'s halt/void validation enforce — they *error* otherwise — so it is the residue the
loop3 spec (`CompileTapesRefinement.ComboStep`) is about, and `comboBindingFacts_of_reassign` reads
it as the first three fields of `ComboBindingFacts` while `htapes`/`hpw` supply the fourth.

Sessions 87–89 stated this first conjunct as the binding's whitelist *closure* under the write map
(`WritesWhitelisted p.2 pw`).  That form is **not** a fact about the code and had to go: the binding
map's per-tape set at offset `0` is the product's *input* term cells at that offset
(`build_transitions_for_product`'s `offset_tape_states_map`), while the write at that tape is the
*output* cell — so at a rewriting transition (`T1:0 → T1:1`) the written cell is not in the binding's
set, and no `StatesClosed`/`OverlapClosed` hypothesis can put it there.  The true statement lives at
the *global* map, which is the map the code's remap is built from: the write cells are states of the
phase's map `asts` (`WhitelistContentSpecs` §7), `WritesWhitelisted asts pw` + `AllowedClosed` put the
reassigned path among the paths of `genList asts …`, and those are exactly the remap's stored paths
(`BuildRemapStatePathsSpecs.build_remap_state_paths_dspec`).  The one missing input of that route is
the sub-whitelist `hsub : cellStates p.2 tn ⊆ cellStates asts tn` (`GenListSubSpecs`), which is the
contents statement of `loop0`'s entries and `loop1`'s merge; `mem_whitelist_reassigned` below is
already the global-map form of the closure, and `GenListSubSpecs.mem_genList_mono` transports it.

For the record, the same content stated at `ComboBindingFacts` (`∀ p ∈ l0, ComboBindingFacts r pw
tapes P all_tape_nos overlaps ast p`) is a statement about the *code* only (no assignment, no `mkPath`, no denotation
equation, and no pair list: `comboOutputFacts_of_binding` is the bridge, and `ComboOutputFacts`
itself survives only as the intermediate it is stated through).  Its four fields have named
producers, all of them unconditional on the enumeration:

* `href` — `RemapInvariants.href_of_genList_mem` (`:1174`), which wants an `sp : MPaths` with
  `sp.val.map (fun x => x.val) = genList p.2 overlaps ast all_tape_nos.val []` and `Covers r sp.val`
  (so it is a statement at the binding's own `MultiTapeStatesMap`, which is how it lines up with
  `ComboBindingFacts`'s `∀ v ∈ insertAll eqL [] (genList p.2 …)`), plus
  **(the real content)** `(reassignedPath sp0 pw).val ∈ genList p.2 overlaps ast
  all_tape_nos.val []` — the whitelist is closed under the writes (`WritesWhitelisted`,
  `StatesClosed`/`OverlapClosed`);
* `HaltB`/`VoidB` on the reassigned path — `WhitelistContentSpecs.outputPath_build_global_state_path_remap`
  (`:1080`), from `WritesBound` + `ProductStatesNe`;
* `hbridge` — `OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath` (`:103`), from the
  path's tape numbers (`GenListPaths.genList_tape_no_val_eq`) and `hpw` (`WritesBound` +
  `WritesWhitelisted`).

`comboBindingFacts_of_whitelist` is that assembly: given one vector `sp` of paths per binding with
`sp.val.map (fun x => x.val) = genList p.2 …`, the four hypotheses it takes are exactly the three
lemmas' *inputs* at that binding — `Covers r sp.val`, the closure of the whitelist under the writes
(`hclos`), the halt/void exclusions (`hhv`), and `htapes`/`hpw` for the `OutputPathGlue` bridge — and
it returns

    ComboBindingFacts r pw tapes P all_tape_nos overlaps ast p.

So what is left of `hstep` is precisely: per binding, the four lines above.  Three of them are
`outputPath_build_global_state_path_remap`'s postcondition and `WritesBound`'s two halves
(`WritesWhitelisted`, `genList_tape_no_val_eq`), all of which are dspecs over the phase's own
`mtsm` built from the *product's* terms; the fourth, `hclos`, is the only one with content of its
own (the whitelist closed under the write map: `StatesClosed`/`OverlapClosed` instantiated at the
inserted cells).

**The `hclos` half is stated at the wrong map.**  Up to session 89 `ComboReassignFacts` carried it
as `WritesWhitelisted p.2 pw`, and that is false at a rewriting transition: the binding's offset-`0`
set for a tape is the product's own *input* term cell there, not the written (output) cell.  The
statement of record is at the *global* map (`WritesWhitelisted asts pw`, `WhitelistContentSpecs` §7),
whose `genList` *is* the code's remap domain; the transport from the global map to the binding's is
`GenListSubSpecs.mem_genList_mono` under `hsub : cellStates p.2 tn ⊆ cellStates asts tn`.  So the
`hclos`-based assembly above is kept as the *statement-level* record of the global route, while the
residue `hstep` actually takes is §6's `ComboOutputRemap` (the code's own output-path step), which is
derivable along that route and is what the two top-level theorems state.
-/


/-! ## §7 `ComboReassignFacts` from the analysis' own facts

The two conjuncts of `ComboReassignFacts` have producers in the tree, so what `hstep` asks for at a
binding is not a bespoke statement at all:

* the **closure** is `OutputPathGlue.mem_genList_map_reassignState`, whose inputs are the two
  halves of "the write map's cells are whitelisted and the overlap test is preserved by them"
  (`WritesWhitelisted`, `AllowedClosed` — the latter from `StatesClosed` + `OverlapClosed`);
* the **bridge** is §7's own `pathOfVec_reassigned_eq_applyWrites` (the table-level twin of
  `OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath`, which asks for *totality* of the
  table over the path's tapes and is therefore the wrong statement for a `ProductWritesMap`
  binding), whose inputs are the tape order and its distinctness
  (`GenListPaths.genList_tape_no_val_eq`, `tapes.Nodup` — the latter also for the model's fallback
  read, `lookupPath_pathOfList_of_mem`) and `WriteTableAgrees` — "the write table *is* the product's
  writes" (`WritesBound`'s second half, `WritesOk`'s `cpw = pw` read at `pw`'s contents; the one
  residue this section does not discharge).
-/

/-- **The write table *is* the product's writes** — the one residue of `ComboReassignFacts` that is
about the *trie* rather than about the overlap analysis.

Stated as an agreement of *tables*, not as a value-wise existence: read at `U32.val`, `pw`'s entry
at the tape of a whitelisted path's state *is* the product's write there — in particular there is
no entry exactly when the product does not write that tape.  This is what the code's `reassignState` (`lookupBy`, keeping the state when
there is no entry) and the model's `applyWritesToPath` (`writeOf … |>.getD`, likewise) actually
compare, and it is what a `ProductWritesMap` binding can satisfy: `pw` holds the *written* tapes
only (`ProductToStateMap.insert` inserts one `(u16, u32)` per product), so the per-state existence
form — totality over the tapes of the path — is *false* for any product that does not write every
tape, which is what the bridge's earlier hypothesis in
`OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath` was.

This is the value-level form of `WritesOk`'s `cpw = pw` half: `pw` is the table
`ProductWritesMap::get` returned, so its agreement with `P.writes` is the trie's coherence (a
preexisting product matching this combination must write what this product writes) — not a fact
about `_apply_matching_product_writes`. -/
noncomputable def WriteTableAgrees (pw : WriteMap) (tapes : TapeOrder) (P : MProduct)
    (all_tape_nos : Slice Std.U16) (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (mtsm : MTSM) : Prop :=
  ∀ v : MStateVec,
    v.val ∈ insertAll eqL [] (genList mtsm overlaps ast all_tape_nos.val []) →
    ∀ s ∈ (alloc.vec.Vec.deref v).val,
      (AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 s.tape_no
          pw.entries).map (fun w => w.val) = writeOf P.writes s.tape_no.val

/-- **Reading a state path at one of its own tapes.**  On a path whose tape numbers are pairwise
distinct, `lookupPath` at `s`'s tape gives `s`'s own cell state — the `lookupPath`-side counterpart
of `pathOfList`, which the bridge below needs for the tapes the product does *not* write (there the
model falls back to the path's own state). -/
theorem lookupPath_pathOfList_of_mem {l : List MState} {s : MState} (hs : s ∈ l)
    (hnodup : (l.map (fun x => x.tape_no.val)).Nodup) :
    lookupPath (l.map (fun x => x.tape_no.val)) (pathOfList l) s.tape_no.val
      = s.tape_cell_state.val := by
  induction l with
  | nil => exact absurd hs (by simp)
  | cons a t ih =>
    obtain ⟨ha, htape⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hs with rfl | hst
    · simp [pathOfList, lookupPath]
    · have hne : a.tape_no.val ≠ s.tape_no.val := by
        intro heq
        refine ha (List.mem_map.mpr ⟨s, hst, ?_⟩)
        simpa using heq.symm
      simp only [pathOfList, List.map_cons, lookupPath, hne, ite_false]
      exact ih hst htape

/-- **A whitelist is closed under the writes.**  Stated at an arbitrary states map `mtsm`: it is
true at the *global* map (the one the code's remap is built from, whose per-tape sets contain every
write cell), and false at a binding's offset entry (which holds the product's *input* cells there) —
see `ComboOutputRemap`. -/
theorem mem_whitelist_reassigned {pw : WriteMap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {p : Std.I64 × MTSM}
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted p.2 pw)
    (ha : AutomataBuilder.OutputPathGlue.AllowedClosed overlaps ast pw)
    {v : MStateVec}
    (hv : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) :
    (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw).val
      ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
  have hgen : v.val ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v.val).mp hv with h | h
    · exact absurd h (by simp)
    · exact h
  have hmap := AutomataBuilder.OutputPathGlue.mem_genList_map_reassignState hw ha
    all_tape_nos.val hgen
  have hval : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw).val
      = v.val.map (AutomataBuilder.ComboLeafSpecs.reassignState pw) := by
    simp only [AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val,
      AutomataBuilder.RemapCodeGlue.deref_val]
  rw [hval]
  exact (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
    eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ _).mpr (Or.inr hmap)

/-- **The bridge at one path**, from the tape order and `WriteTableAgrees`.  Unlike
`OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath` (whose hypothesis is a per-state
existence, i.e. totality of the table over the path's tapes), this takes the table agreement in the
form a `ProductWritesMap` binding can actually have: the table's entry at a tape *is* the product's
write there (or both are absent, in which case the code and the model both keep the state).  The
tape-order hypothesis is used twice — for the table agreement and, through
`lookupPath_pathOfList_of_mem`, to identify the model's fallback `lookupPath` with the path's own
state. -/
theorem pathOfVec_reassigned_eq_applyWrites {pw : WriteMap} {tapes : TapeOrder} {P : MProduct}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {p : Std.I64 × MTSM}
    (htapes : tapes = all_tape_nos.val.map (fun u => u.val))
    (hnodup : tapes.Nodup)
    (hpw : WriteTableAgrees pw tapes P all_tape_nos overlaps ast p.2)
    {v : MStateVec}
    (hv : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) :
    pathOfVec (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref v) pw)
      = applyWritesToPath tapes (pathOfVec v) P.writes := by
  have hgen : v.val ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      eqL AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ v.val).mp hv with h | h
    · exact absurd h (by simp)
    · exact h
  have htapesv : (alloc.vec.Vec.deref v).val.map (fun s => s.tape_no.val) = tapes := by
    rw [AutomataBuilder.RemapCodeGlue.deref_val,
      AutomataBuilder.GenListPaths.genList_tape_no_val_eq p.2 overlaps ast all_tape_nos.val []
        hgen]
    simpa using htapes.symm
  have hnodupv : ((alloc.vec.Vec.deref v).val.map (fun s => s.tape_no.val)).Nodup := by
    rw [htapesv]; exact hnodup
  rw [AutomataBuilder.OutputPathGlue.pathOfVec_reassignedPath, applyWritesToPath]
  have hkey : List.map (fun tape => (writeOf P.writes tape).getD (lookupPath tapes (pathOfVec v) tape))
        tapes
      = List.map (fun s => (writeOf P.writes s.tape_no.val).getD
          (lookupPath tapes (pathOfVec v) s.tape_no.val)) (alloc.vec.Vec.deref v).val := by
    conv_lhs => enter [2]; rw [← htapesv]
    simp only [List.map_map, Function.comp_def]
  rw [hkey]
  refine List.map_congr_left (fun s hs => ?_)
  have hread : lookupPath tapes (pathOfVec v) s.tape_no.val = s.tape_cell_state.val := by
    have hpl : pathOfVec v = pathOfList (alloc.vec.Vec.deref v).val := by
      rw [AutomataBuilder.CompileTapesEnumeration.pathOfVec_eq,
        AutomataBuilder.RemapCodeGlue.deref_val]
    rw [hpl, ← htapesv]
    exact lookupPath_pathOfList_of_mem hs hnodupv
  have htab := hpw v hv s hs
  cases hlook : AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 s.tape_no
      pw.entries with
  | some w =>
    rw [(AutomataBuilder.OutputPathGlue.reassignState_some hlook).1]
    have hw : writeOf P.writes s.tape_no.val = some w.val := by
      rw [← htab, hlook]
      rfl
    rw [hw, hread]
    simp
  | none =>
    rw [AutomataBuilder.OutputPathGlue.reassignState_none hlook]
    have hw : writeOf P.writes s.tape_no.val = none := by
      rw [← htab, hlook]
      rfl
    rw [hw, hread]
    rfl

/-- **`ComboReassignFacts` from the analysis' facts.**  `hstep`'s per-binding residue is thus the
code's own output-path step (`ComboOutputRemap`), the tape order, and the value-level `hpw` — no
`WritesWhitelisted` at the binding, no `Covers`, no `Indexed`, no `WF r`, and no vector of paths
exhibited.  (`mem_whitelist_reassigned` above is the *global*-map route to the first conjunct: it
would apply to `asts`, not to `p.2`.) -/
theorem comboReassignFacts_of_analysis {r : RemapC} {pw : WriteMap} {tapes : TapeOrder}
    {P : MProduct}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {p : Std.I64 × MTSM}
    (hout : ComboOutputRemap r pw all_tape_nos overlaps ast p)
    (htapes : tapes = all_tape_nos.val.map (fun u => u.val))
    (hnodup : tapes.Nodup)
    (hpw : WriteTableAgrees pw tapes P all_tape_nos overlaps ast p.2) :
    ComboReassignFacts r pw tapes P all_tape_nos overlaps ast p :=
  ⟨hout,
   fun _ hv => pathOfVec_reassigned_eq_applyWrites htapes hnodup hpw hv⟩

/-- **`hout` from the phase's own run.**  `comboOutputRemap_of_global` asks for three facts at the
phase's map `asts` — the code's `remap` succeeds on the write-reassigned output path and neither
`HaltB` nor `VoidB` fires there — plus `WritesWhitelisted asts pw` and the sub-whitelist `hsub`.
`WhitelistContentSpecs.remapFacts_of_remap_states` *proves* all of them from the two calls the code
makes (`build_global_state_path_remap_loop0` for `asts`, `build_remap_states` for `r`), so this
lemma is how the two top-level theorems *derived* `hout` from session 94 to session 96: the
remaining inputs are the phase facts (`hw`, `hE`, `hH`, `hV`), the overlap closure `ha`
(= `hallowed`), and `hsub` — the last being
`BuildTransitionsConsistencySpecs.hsub_of_prelude`'s conclusion. -/
theorem comboOutputRemap_of_phase {r : RemapC} {pw : WriteMap} {asts : MTSM}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l0 : List (Std.I64 × MTSM)}
    (hsub : ∀ p ∈ l0, ∀ tn : Std.U16,
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates p.2 tn ⊆
        AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn)
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted asts pw)
    (ha : AutomataBuilder.OutputPathGlue.AllowedClosed overlaps ast pw)
    (hE : ∀ v : MStateVec,
      v.val ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
        all_tape_nos.val [] →
      ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok u)
    (hH : ∀ v : MStateVec,
      v.val ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
        all_tape_nos.val [] →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ v : MStateVec,
      v.val ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
        all_tape_nos.val [] →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false) :
    ∀ p ∈ l0, p.1.val = 0 →
      ComboOutputRemap r pw all_tape_nos overlaps ast p := by
  classical
  intro p hp hp0
  -- the id the remap answers, as a function of the path (`hvalid` is a `∀` over `f v`)
  let f : MStateVec → Std.U32 := fun v =>
    if h : ∃ u : Std.U32,
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok u then
      Classical.choose h else 0#u32
  have hvalid : ∀ v : MStateVec,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)) := by
    intro v hv
    have hv' : v.val ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
        all_tape_nos.val [] := mem_insertAll_nil_iff.mp hv
    have hex := hE v hv'
    have hf : f v = Classical.choose hex := by
      simp only [f, dite_eq_left hex]
    have hspec : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok (f v) := by
      rw [hf]
      exact Classical.choose_spec hex
    rw [AutomataBuilder.ComboLeafSpecs.remap_eq, hspec]
  exact comboOutputRemap_of_global (hsub p hp) hw ha hvalid
    (fun v hv => hH v (mem_insertAll_nil_iff.mp hv))
    (fun v hv => hV v (mem_insertAll_nil_iff.mp hv))

end AutomataBuilder.BuildTransitionsStepFactsSpecs

