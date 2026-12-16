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
  path as the only remaining inputs.

Sections:

§1 `mem_absRemap_of_remapRes`;
§2 `hres_of_choice`;
§3 `revLookupRes_det`;
§4 `comboStepFactsOf_of_choice`;
§5 what is left of `hstep`.
-/
import AutomataBuilder.BuildTransitionsEnumerationSpecs
import AutomataBuilder.ComboEnumerationAppSpecs
import AutomataBuilder.CompileTapesEnumeration
import AutomataBuilder.BuildTransitionsProductSpecs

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
open AutomataBuilder.BuildTransitionsProductSpecs (ComboStepFactsOf)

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
    AutomataBuilder.BuildTransitionsDenotationSpecs.pathOfList (ch p) ∈ absR r := by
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
  rw [← hv, ← AutomataBuilder.BuildTransitionsDenotationSpecs.pathOfVec_eq]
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
        (idOf (absR r) (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch o))
        = some (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch o) := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact nodup_eraseDups _
  refine AutomataBuilder.ComboEnumerationAppSpecs.hres_of_mem (ρ := absR r) ?_
  intro o ho
  rw [hkeys] at ho
  obtain ⟨p, hp, hpv⟩ := List.mem_map.mp ho
  have hmp : AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch o
      = AutomataBuilder.BuildTransitionsDenotationSpecs.pathOfList (ch p) := by
    rw [← hpv]
    exact AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath_at_mem l0 ch hkey p hp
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
        idOf (absR r) (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch o)))))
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
          (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch 0) P.writes) :
    ComboStepFactsOf r rep pw (absR r) tapes P ts
      (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch) := by
  have hps : ps.map (fun q => (q.1.val, q.2.val))
      = (offsetsOf P).map (fun o => (o, idOf (absR r)
          (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch o))) :=
    AutomataBuilder.ComboEnumerationAppSpecs.idmap_of_terms hts hden
  have hqwf : ∀ q ∈ ps, ∃ sp' : MStateVec,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp') :=
    AutomataBuilder.ComboEnumerationAppSpecs.resolvable_of_pairs hwr hfg hvalid hH hV hpairs
  have happ : (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩ : ATr) ∈
      AutomataBuilder.ComboAppSpecs.app r rep pw ts :=
    AutomataBuilder.ComboRuleAppSpecs.mem_app_of_combo (ρ := absR r) (P := P)
      (a := AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch)
      (sp := sp) (ps := ps) (q0 := q0) (u := u)
      hts hps hzero hq0mem hq0v hqwf hwf hsp href
  have hout : revLookup (absR r) u.val
      = some (applyWritesToPath tapes
          (AutomataBuilder.BuildTransitionsDenotationSpecs.mkPath l0 ch 0) P.writes) :=
    AutomataBuilder.ComboRuleAppSpecs.revLookup_absRemap_of_reassignedPath
      hwr.toRemapLinked.toIndexed hHout hVout href hbridge
  exact ⟨hwf, ⟨u, happ, hout⟩,
    hres_of_choice hwr.toRemapLinked.toIndexed hvalid hH hV hkeys hch⟩

/-! ## §5 What is left of `hstep`

`hstep` (`productFill_of_enumeration`) quantifies over *all* `ts` and `a` with only the denotation
equation, and that is not enough for §4's inputs:

* `ps` and `hpairs` (`ComboPairs`) — the combo's *provenance*: `hqwf` is "each of the combo's ids is
  `g` of a whitelisted path", which the denotation equation does not say (`idOf ρ (a o)` could be
  any number).  At both use sites the provenance is in scope (`exists_comboPairs_of_mem_combinations`
  for `hsound`, `comboPairs_of_assign` for `hcomplete`), so `hstep` should be restated over
  `(ts, ps, a)` with `hts`/`hpairs` as premises;
* `hq0`/`hsp`/`href`/`hbridge`/`hHout`/`hVout` — the code's own `rev_lookup`/`remap` equations on the
  combo's output path, which `href_of_genList_mem` + `OutputPathGlue` supply from `Covers`, the
  whitelist's closures (`WritesWhitelisted`, `StatesClosed`/`OverlapClosed`) and `WritesBound`;
* `hwf` — `ComboWellFormed`, the representability gate (the end theorem already carries it);
* for the *completeness* use, the assignment `a` is not a choice reading, so §2 does not apply:
  there `hres` comes from `EnumComplete`'s own conclusion (`a o = mkPath l0 ch o`) plus
  `whitelist_inj`, which is in scope inside `hcomplete_of_enum` but not in `hstep`'s statement.
  So `hstep` must be split: the soundness half is §4, the completeness half is §4 with §2's `hres`
  replaced by the `hres_of_mem` instance its own choice gives.
-/

end AutomataBuilder.BuildTransitionsStepFactsSpecs
