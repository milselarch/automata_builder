/-
**The enumeration's denotation, in the offset map's own coordinates** — and the product's
`ProductFill` with `hsound`/`hcomplete` replaced by two statements that mention neither a combo, a
`Result` nor a container.

`BuildTransitionsProductSpecs` (§3) reduced the product's `ProductFill` to the per-combo residues

  `hsound`, `hcomplete`, `ComboStepFactsOf` (inside the first two), `RemapTermsBounded`,
  `MatchingWritesCovered` (the trie's contents; `WritesOk` follows from it, session 98),
  `ComboWellFormed`, `hnd`, `hinj`, and the `usize` bounds,

over an *arbitrary* model remap `ρ`.  Three of those are not content:

* **`hnd`/`hinj` are the enumeration's own side conditions** (§1): the per-binding whitelist is a
  `BTreeSet`'s contents (`insertAll_eqL_nodup`), and `g`'s injectivity on it is
  `hinj_mem_of_remapRes`, whose hypotheses (`Indexed`, `hf`, `hvalid`, `hH`, `hV`) §3 already
  carries.
* **the model remap is the code's remap, abstracted** (§2–§3): with `ρ = absR rr` the denotation
  is *provable*, not a hypothesis.  `mkPath` (§2) reads a choice function on the offset map's
  bindings into a model assignment (`pathOfList` per binding, `[]` elsewhere, well defined because
  the bindings' offsets are distinct), and `idOf_mkPath` reads the code's remap id `g sp` back as
  the model's `idOf ρ (mkPath … )` (`RemapCodeGlue.idOf_absRemap_of_remapRes`).  Hence a combo's
  pair list — `CompileTapesEnumeration.exists_comboPairs_of_mem_combinations` — *is* an
  assignment, and `termReading_of_choice` is `hsound`'s denotation equation.

What is left of `hsound`/`hcomplete` after that is one statement about `l0` and its whitelists, in
both directions (§3):

* `EnumSound` — every choice of one whitelisted code path per binding is an assignment the model
  iterates, and it satisfies the product's consistency test;
* `EnumComplete` — every assignment the model iterates agrees on the product's offsets with such
  a choice (and, in §3b, the weaker per-binding form this follows from).

`hsound_of_enum`/`hcomplete_of_enum` are the reductions, and §4 (`productFill_of_denotation`)
is `BuildTransitionsProductSpecs.productFill_of_build_transitions_for_product` with `hnd` and
`hinj` dropped, `ρ` fixed to `absR rr`, and `hsound`/`hcomplete` replaced by `EnumSound`,
`EnumComplete` and the step's *code-side* residue `ComboOutputFacts` (per combo pair list, no
model assignment in it — `BuildTransitionsStepFactsSpecs.comboStepFactsOf_of_pairs` derives
`ComboStepFactsOf` from it), together with `hwf` (`ComboWellFormed` per combo) and `hzero`
(offset `0` is a key).

Sections:

§1  `whitelist_nodup`, `whitelist_inj` — the enumeration's side conditions, free;
§2  the offset-key lemmas, `exists_choice_of_comboPairs`, `idOf_mkPath`, `termReading_of_choice` —
    the denotation in the offset map's coordinates (`pathOfList`/`mkPath` themselves live in
    `CompileTapesEnumeration` §0, since the step's residue speaks of them);
§3  `EnumSound`, `EnumComplete`, `hsound_of_enum`/`hcomplete_of_enum`, and
    `enumComplete_of_covers` (`EnumComplete` from per-binding coverage, with no choice function
    in the hypothesis);
§4  `productFill_of_denotation` — the product's `ProductFill` from the denotation alone;
§5  what is left.
-/
import AutomataBuilder.BuildTransitionsProductSpecs
import AutomataBuilder.EntryTermsValueSpecs
import AutomataBuilder.CompileTapesEnumeration
import AutomataBuilder.RemapCodeGlue
import AutomataBuilder.BuildTransitionsStepFactsSpecs
import AutomataBuilder.WriteTableAgreesStateEqMapSpecs
import AutomataBuilder.BuildTransitionsConsistencySpecs
import AutomataBuilder.LoadProductsTotalSpecs
import AutomataBuilder.ComboStepTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.ResultLaws
open AutomataBuilder.ComboPreludeSpecs
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesEnumeration
open AutomataBuilder.BuildTransitionsProductSpecs (ComboStepFactsOf)

namespace AutomataBuilder.BuildTransitionsDenotationSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MState := automata.terms_multitape.MultiTapeState
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev ComboVec := alloc.vec.Vec (alloc.vec.Vec Term)
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev Tries := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev absR (r : RemapC) : Remap := AutomataBuilder.RemapAbstraction.absRemap r

/-! ## §1 The enumeration's two side conditions are free

`ComboEnumerationAppSpecs`'s residues carry two hypotheses about the per-binding whitelist
`insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])`:

* `hnd`, that it is duplicate-free — but it is a `BTreeSet`'s contents, and
  `EntryTermsValueSpecs.insertAll_eqL_nodup` proves the fold preserves `Nodup` (`[]` being
  duplicate-free);
* `hinj`, that `g` does not identify two whitelisted paths of one binding — that is
  `CompileTapesEnumeration.hinj_mem_of_remapRes`, whose hypotheses (`Indexed`, `hf`, `hvalid`,
  `hH`, `hV`) are exactly the ones `productFill_of_build_transitions_for_product` already has.

So neither is content.  The two theorems below state them in the form the enumeration consumes,
and §4 uses them to drop both from the residue list. -/

/-- **The per-binding whitelist is duplicate-free** — `insertAll` over `[]`. -/
theorem whitelist_nodup {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {p : Std.I64 × MTSM} :
    (AutomataBuilder.GetStatesForTapeSpecs.insertAll
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
        all_tape_nos.val [])).Nodup :=
  AutomataBuilder.EntryTermsValueSpecs.insertAll_eqL_nodup [] _ (by simp)

/-- **`g` is injective on each binding's whitelist**, from the code's own `remap` equation
(`hvalid`), the halt/void exclusions and the remap's insertion invariant. -/
theorem whitelist_inj {r : RemapC}
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false) :
    ∀ p ∈ l, ∀ sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []),
      ∀ sp' ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []),
        g sp = g sp' → sp = sp' :=
  AutomataBuilder.CompileTapesEnumeration.hinj_mem_of_remapRes hidx hfg hvalid hH hV

/-! ## §2 The denotation, in the offset map's coordinates

The enumeration's combos are `ComboTerms ps` with one pair per binding of the offset map, each
pair carrying the remap id `g sp` of a whitelisted code path `sp` (`CompileTapesEnumeration` §1–§2).
What a combo *denotes* is the model assignment `a` whose path at offset `o` has that id.  §2 builds
that assignment out of a choice function on the bindings (`mkPath`), reads its id back as the
code's (`idOf_mkPath`, from `RemapCodeGlue.idOf_absRemap_of_remapRes`), and hence turns a combo's
pair list into the denotation equation `ComboEnumerationAppSpecs.ComboOf`'s third conjunct uses.

Everything is a function of `l0 = (wmb (back vm)).entries`, which is the one thing the residues
below are allowed to mention: `EnumSound` and `EnumComplete` (§3) say that the model's assignment
list `asg` is exactly the readings of the bindings' whitelists, in both directions. -/

/-! The model assignment a choice induces — `pathOfList`, `pathOfVec_eq`, `mkPath` and their two
reading lemmas — is defined in `CompileTapesEnumeration` §0 (re-exported by this file's `open`):
the *step's* residue (`BuildTransitionsStepFactsSpecs`, imported below) speaks of it, and it must
therefore precede this module. -/

/-- A binding's own offset reads the path its choice picks. -/
theorem mkPath_cons_self (p : Std.I64 × MTSM) (rest : List (Std.I64 × MTSM))
    (ch : Std.I64 × MTSM → List MState) :
    mkPath (p :: rest) ch p.1.val = pathOfList (ch p) := by
  rw [mkPath_cons, if_pos rfl]

/-- **Overriding a choice at the head binding**: the head's own offset picks the new path. -/
theorem updateChoice_self (p0 : Std.I64 × MTSM) (sp0 : List MState)
    (ch : Std.I64 × MTSM → List MState) :
    (fun p => if p.1.val = p0.1.val then sp0 else ch p) p0 = sp0 := by
  simp

/-- **Overriding a choice at the head binding**: any other binding keeps its old path. -/
theorem updateChoice_other {p0 : Std.I64 × MTSM} {sp0 : List MState}
    {ch : Std.I64 × MTSM → List MState} {p : Std.I64 × MTSM}
    (h : ¬ (p.1.val = p0.1.val)) :
    (fun q => if q.1.val = p0.1.val then sp0 else ch q) p = ch p := by
  simp [h]

/-- **Offset keys are distinct** when the key list is duplicate-free — so a binding's offset names
it uniquely (which is what lets `mkPath` be a function rather than a relation). -/
theorem key_inj_of_map_nodup :
    ∀ (l : List (Std.I64 × MTSM)), (l.map (fun p => p.1.val)).Nodup →
      ∀ p ∈ l, ∀ q ∈ l, p.1.val = q.1.val → p = q
  | [], hnd => by intro p hp; exact absurd hp (by simp)
  | p0 :: rest, hnd => by
    intro p hp q hq he
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with hpe | hp'
    · subst hpe
      rcases List.mem_cons.mp hq with hqe | hq'
      · subst hqe; rfl
      · exact absurd (List.mem_map.mpr ⟨q, hq', he.symm⟩) hnot
    · rcases List.mem_cons.mp hq with hqe | hq'
      · subst hqe
        exact absurd (List.mem_map.mpr ⟨p, hp', he⟩) hnot
      · exact key_inj_of_map_nodup rest hrest p hp' q hq' he


/-- **A combo's pair list is a choice function's image**, in order: one whitelisted code path per
binding of the offset map, its pair being that binding's offset and the path's remap id.  (The
bindings' offsets are distinct — `key_inj_of_map_nodup` — which is what makes the choice a
function.) -/
theorem exists_choice_of_comboPairs {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} :
    ∀ (l0 : List (Std.I64 × MTSM)) (ps : List (Std.I64 × Std.U32)),
      (l0.map (fun p => p.1.val)).Nodup →
      ComboPairs all_tape_nos overlaps ast g l0 ps →
      ∃ ch : Std.I64 × MTSM → List MState,
        (∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val [])) ∧
        ps = l0.map (fun p => (p.1, g (ch p)))
  | [], ps, _, h => by
    cases h with
    | nil => exact ⟨fun _ => [], by simp, rfl⟩
  | p0 :: rest, ps, hnd, h => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    cases h with
    | cons h1 htail =>
      rename_i q0 ps'
      obtain ⟨qa, qb⟩ := q0
      obtain ⟨hq1, sp0, hsp0, hq2⟩ := h1
      obtain ⟨ch, hch, heq⟩ := exists_choice_of_comboPairs rest ps' hrest htail
      refine ⟨fun p => if p.1.val = p0.1.val then sp0 else ch p, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with hpe | hp'
        · subst hpe
          simpa using hsp0
        · have hne : ¬ (p.1.val = p0.1.val) := by
            intro he; exact hnot (List.mem_map.mpr ⟨p, hp', he⟩)
          rw [updateChoice_other hne]
          exact hch p hp'
      · have hqq : (qa, qb) = (p0.1, g sp0) := by
          simp only [Prod.mk.injEq]
          exact ⟨hq1, hq2⟩
        rw [List.map_cons, heq, hqq, updateChoice_self]
        congr 1
        refine List.map_congr_left (fun p hp => ?_)
        have hne : ¬ (p.1.val = p0.1.val) := by
          intro he; exact hnot (List.mem_map.mpr ⟨p, hp, he⟩)
        rw [updateChoice_other hne]

/-- **The model id of a binding's chosen path is the code's id of it**: `mkPath` reads the choice
into the model's `StatePath` (`pathOfList`), and `RemapCodeGlue.idOf_absRemap_of_remapRes` says the
code's remap id of a whitelisted path is the model remap's id of its image.  This is the identity
`hps`'s id side asks for, with the code's own `g` on the right. -/
theorem idOf_mkPath {r : RemapC}
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkey : (l0.map (fun p => p.1.val)).Nodup)
    {p : Std.I64 × MTSM} (hp : p ∈ l0)
    (hch : ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
        all_tape_nos.val [])) :
    idOf (AutomataBuilder.RemapAbstraction.absRemap r) (mkPath l0 ch p.1.val) =
      (g (ch p)).val := by
  rw [mkPath_at_mem l0 ch hkey p hp]
  have hgen : ch p ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
      all_tape_nos.val [] := by
    rcases (AutomataBuilder.EntryTermsValueSpecs.insertAll_mem_iff
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL
      AutomataBuilder.EntryTermsValueSpecs.eqL_iff [] _ (ch p)).mp hch with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv⟩ := AutomataBuilder.CompileTapesEnumeration.exists_vec_of_mem_genList
    (p := p) hgen
  have hmem : v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
        all_tape_nos.val []) := by
    rw [hv]; exact hch
  have hid := AutomataBuilder.RemapCodeGlue.idOf_absRemap_of_remapRes hidx
    (hH p hp v hmem) (hV p hp v hmem)
    (AutomataBuilder.CompileTapesEnumeration.remapRes_of_remap (hvalid p hp v hmem))
  rw [pathOfVec_eq, hv] at hid
  rw [hid, hfg v, hv]

/-- **The denotation equation**: a combo built from the bindings' whitelists reads back as the
assignment `mkPath` induces, term by term.  This is the `∃ a`-conjunct of `hsound` minus the
assignment's existence. -/
theorem termReading_of_choice {P : AutomataBuilder.SingleTapeCompilation.MProduct} {ρ : Remap}
    {l0 : List (Std.I64 × MTSM)} {ch : Std.I64 × MTSM → List MState}
    {g : List MState → Std.U32} {ts : Slice Term} {ps : List (Std.I64 × Std.U32)}
    (hts : ts.val = AutomataBuilder.CompileTapesComboMatch.ComboTerms ps)
    (hps : ps = l0.map (fun p => (p.1, g (ch p))))
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hid : ∀ p ∈ l0,
      idOf ρ (mkPath l0 ch p.1.val) = (g (ch p)).val) :
    ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (mkPath l0 ch o)))) := by
  rw [hts, AutomataBuilder.CompileTapesComboMatch.comboTerms_key, hps, hkeys]
  conv_rhs => rw [List.map_map]
  rw [List.map_map]
  refine List.map_congr_left (fun p hp => ?_)
  simp only [Function.comp_def]
  rw [hid p hp]


/-! ## §3 The denotation as one statement about the offset map

`hsound` and `hcomplete` (`ComboEnumerationAppSpecs` §4) are the two directions of *one*
statement: the model's assignment list `asg` is exactly the readings of the bindings' whitelists.
Written out in the offset map's own coordinates it splits into

* **`EnumSound`** — every choice of one whitelisted code path per binding, read into a model
  assignment by `mkPath`, is an assignment the model iterates, and it is consistent with the
  product's terms (the `htest` of `ComboStepFacts`); and
* **`EnumComplete`** — every assignment the model iterates agrees on the product's offsets with
  such a reading.

Neither mentions a combo, a `Result`, or the containers: they are statements about `l0`, the
per-binding whitelist `genList`, the id function `g` and the model's `asg` — and `g`'s agreement
with the model remap is *not* an input, it is `idOf_mkPath` (§2).  §3 proves `hsound` from
`EnumSound` and `hcomplete` from `EnumComplete`, both by the list bookkeeping of
`CompileTapesEnumeration` §1–§2 plus §2 of this file. -/

/-- **The enumeration's denotation, soundness side.**  A choice of one whitelisted code path per
binding is an assignment the model iterates, and it is consistent with the product's terms. -/
def EnumSound (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32) (l0 : List (Std.I64 × MTSM))
    (tapes : TapeOrder) (P : AutomataBuilder.SingleTapeCompilation.MProduct)
    (asg : Assignments) : Prop :=
  ∀ ch : Std.I64 × MTSM → List MState,
    (∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
        all_tape_nos.val [])) →
    mkPath l0 ch ∈ asg ∧
      P.terms.all
        (fun t => decide (lookupPath tapes (mkPath l0 ch t.offset) t.tape = t.state)) = true

/-- **The enumeration's denotation, completeness side.**  Every assignment the model iterates is
the reading of one choice of whitelisted code paths. -/
def EnumComplete (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32) (l0 : List (Std.I64 × MTSM))
    (P : AutomataBuilder.SingleTapeCompilation.MProduct)
    (asg : Assignments) : Prop :=
  ∀ a : Pos → StatePath, a ∈ asg →
    ∃ ch : Std.I64 × MTSM → List MState,
      (∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val [])) ∧
      ∀ o ∈ offsetsOf P, a o = mkPath l0 ch o

/-- **`hsound` from `EnumSound`**: the combo's pair list gives the choice
(`exists_choice_of_comboPairs`), `EnumSound` gives the assignment and its consistency test, and
`termReading_of_choice` gives the denotation equation.  What is left is the *code's* side of the
step (`ComboReassignFacts`, per binding — `BuildTransitionsStepFactsSpecs.comboStepFactsOf_of_pairs`),
the representability gate (`hwf`) and the fact that offset `0` is a key (`hzero`).
-/
theorem hsound_of_enum {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {tapes : TapeOrder} {products : List AutomataBuilder.SingleTapeCompilation.MProduct}
    {asg : Assignments}
    {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {l : List TermVec} {seqs : List (List automata.terms.Term)}
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hseqs : seqs = l0.map
      (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g))
    (hcombos : l.map (fun ts => (alloc.vec.Vec.deref ts).val) = combinations seqs)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hP : P ∈ products)
    (henum : EnumSound all_tape_nos overlaps ast g l0 tapes P asg)
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts))
    (hstep : ∀ p ∈ l0, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.ComboReassignFacts r pw tapes P
        all_tape_nos overlaps ast p) :
    ∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        (alloc.vec.Vec.deref ts).val.map
            (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
          (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf (absR r) (a o)))) ∧
        ComboStepFactsOf r rep pw (absR r) tapes P (alloc.vec.Vec.deref ts) a := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
  have hnd : ∀ p ∈ l0, (AutomataBuilder.GetStatesForTapeSpecs.insertAll
      AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
      (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
        all_tape_nos.val [])).Nodup :=
    fun p _ => whitelist_nodup
  have hinj : ∀ p ∈ l0, ∀ sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []),
      ∀ sp' ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []),
        g sp = g sp' → sp = sp' :=
    whitelist_inj hidx hfg hvalid hH hV
  intro ts hts
  have hc : (alloc.vec.Vec.deref ts).val ∈
      combinations (l0.map
        (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g)) := by
    rw [← hseqs, ← hcombos]
    exact List.mem_map.mpr ⟨ts, hts, rfl⟩
  obtain ⟨ps, htsv, hpairs⟩ :=
    AutomataBuilder.CompileTapesEnumeration.exists_comboPairs_of_mem_combinations
      (l := l0) hnd hinj hc
  obtain ⟨ch, hch, hps⟩ := exists_choice_of_comboPairs l0 ps hkey hpairs
  obtain ⟨hmem, htest⟩ := henum ch hch
  have hpa : (P, mkPath l0 ch) ∈ iteratedPairs tapes products asg :=
    AutomataBuilder.SingleTapeCompilation.mem_iteratedPairs.mpr ⟨hP, hmem, htest⟩
  have hden : (alloc.vec.Vec.deref ts).val.map
      (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf (absR r) (mkPath l0 ch o)))) :=
    termReading_of_choice htsv hps hkeys
      (fun p hp => idOf_mkPath hidx hfg hvalid hH hV hkey hp (hch p hp))
  exact ⟨mkPath l0 ch, hpa, hden,
    AutomataBuilder.BuildTransitionsStepFactsSpecs.comboStepFactsOf_of_pairs hwr hfg hvalid hH hV
      hkeys hch hzero (hwf ts hts) htsv hps hden hstep⟩

/-- **`hcomplete` from `EnumComplete`**: the assignment's own choice is the code-path function
`cp` (`EnumComplete`), and `idOf_mkPath` reads its ids back as the assignment's.  The step's facts
then come from the *code's* side (`ComboReassignFacts`, which speaks of each binding's whitelist and
of no pair list at all), transferred from the choice's reading to `a` by the agreement
`EnumComplete` gives. -/
theorem hcomplete_of_enum {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {tapes : TapeOrder} {products : List AutomataBuilder.SingleTapeCompilation.MProduct}
    {asg : Assignments}
    {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {l : List TermVec}
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (henum : EnumComplete all_tape_nos overlaps ast g l0 P asg)
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts))
    (hstep : ∀ p ∈ l0, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.ComboReassignFacts r pw tapes P
        all_tape_nos overlaps ast p) :
    ∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ l0, cp p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val [])) ∧
        (∀ p ∈ l0, (g (cp p)).val = idOf (absR r) (a p.1.val)) ∧
        (∀ ts ∈ l, (alloc.vec.Vec.deref ts).val =
            AutomataBuilder.CompileTapesComboMatch.ComboTerms
              (l0.map (fun p => (p.1, g (cp p)))) →
          ComboStepFactsOf r rep pw (absR r) tapes P (alloc.vec.Vec.deref ts) a) := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
  intro a hpa
  have hmem : a ∈ asg := (AutomataBuilder.SingleTapeCompilation.mem_iteratedPairs.mp hpa).2.1
  obtain ⟨ch, hch, hagree⟩ := henum a hmem
  refine ⟨ch, hch, ?_, ?_⟩
  · intro p hp
    have ho : p.1.val ∈ offsetsOf P := by rw [hkeys]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hagree p.1.val ho]
    exact (idOf_mkPath hidx hfg hvalid hH hV hkey hp (hch p hp)).symm
  · intro ts hts hval
    have hden : (alloc.vec.Vec.deref ts).val.map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
        (offsetsOf P).map
          (fun o => (o, ((0 : TapeNo), idOf (absR r) (mkPath l0 ch o)))) :=
      termReading_of_choice hval rfl hkeys
        (fun p hp => idOf_mkPath hidx hfg hvalid hH hV hkey hp (hch p hp))
    exact AutomataBuilder.BuildTransitionsStepFactsSpecs.comboStepFactsOf_congr hzero
      (fun o ho => hagree o ho)
      (AutomataBuilder.BuildTransitionsStepFactsSpecs.comboStepFactsOf_of_pairs hwr hfg hvalid hH
        hV hkeys hch hzero (hwf ts hts) hval rfl hden hstep)




/-! ### `EnumComplete` from per-binding coverage

`EnumComplete` asks for a *single* choice function agreeing with an assignment on all the
product's offsets.  That uniformity is free: the bindings' offsets are distinct, so a per-binding
witness (`pathOfList sp = a p.1.val` for one whitelisted `sp` of each `p`) assembles into a choice
by classical choice, and `mkPath_at_mem` reads it back.  The statement below is therefore the form
to prove from the whitelist's coverage (`RemapInvariants.Covers`, whose `href_of_genList` gives
exactly "the assignment's path at an offset is the model path of a `genList` path"). -/

/-- **`EnumComplete` from per-binding coverage.**  No choice function in the hypothesis, and no
combo: "at each binding's offset the assignment reads as one of that binding's whitelisted
paths". -/
theorem enumComplete_of_covers
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {asg : Assignments}
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hcov : ∀ a : Pos → StatePath, a ∈ asg → ∀ p ∈ l0,
      ∃ sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []), pathOfList sp = a p.1.val) :
    EnumComplete all_tape_nos overlaps ast g l0 P asg := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
  intro a ha
  have hex : ∀ p : Std.I64 × MTSM, ∃ sp : List MState,
      p ∈ l0 →
        sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []) ∧ pathOfList sp = a p.1.val := by
    intro p
    by_cases hp : p ∈ l0
    · obtain ⟨sp, hsp, hval⟩ := hcov a ha p hp
      exact ⟨sp, fun _ => ⟨hsp, hval⟩⟩
    · exact ⟨[], fun h => absurd h hp⟩
  let ch : Std.I64 × MTSM → List MState := fun p => Classical.choose (hex p)
  have hch : ∀ p ∈ l0, ch p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) ∧ pathOfList (ch p) = a p.1.val :=
    fun p hp => Classical.choose_spec (hex p) hp
  refine ⟨ch, fun p hp => (hch p hp).1, fun o ho => ?_⟩
  rw [hkeys] at ho
  obtain ⟨p, hp, hpo⟩ := List.mem_map.mp ho
  subst hpo
  rw [mkPath_at_mem l0 ch hkey p hp]
  exact ((hch p hp).2).symm

/-- **`hcomplete` from per-binding coverage** — `enumComplete_of_covers` composed with
`hcomplete_of_enum`. -/
theorem hcomplete_of_covers {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {tapes : TapeOrder} {products : List AutomataBuilder.SingleTapeCompilation.MProduct}
    {asg : Assignments}
    {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {l : List TermVec}
    {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {l0 : List (Std.I64 × MTSM)}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l0, ∀ v : alloc.vec.Vec MState,
      v.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hcov : ∀ a : Pos → StatePath, a ∈ asg → ∀ p ∈ l0,
      ∃ sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []), pathOfList sp = a p.1.val)
    (hwr : AutomataBuilder.RemapInvariants.WF r)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts))
    (hstep : ∀ p ∈ l0, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.ComboReassignFacts r pw tapes P
        all_tape_nos overlaps ast p) :
    ∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ l0, cp p ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
          AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val [])) ∧
        (∀ p ∈ l0, (g (cp p)).val = idOf (absR r) (a p.1.val)) ∧
        (∀ ts ∈ l, (alloc.vec.Vec.deref ts).val =
            AutomataBuilder.CompileTapesComboMatch.ComboTerms
              (l0.map (fun p => (p.1, g (cp p)))) →
          ComboStepFactsOf r rep pw (absR r) tapes P (alloc.vec.Vec.deref ts) a) :=
  hcomplete_of_enum hidx hfg hvalid hH hV hkeys
    (enumComplete_of_covers hkeys hcov) hwr hzero hwf hstep

/-! ## §4 The product's `ProductFill` from the denotation alone

`BuildTransitionsProductSpecs.productFill_of_build_transitions_for_product` takes the residues

  `hnd`, `hinj`, `hsound`, `hcomplete` (with `ComboStepFactsOf` inside), `RemapTermsBounded`,
  `WritesOk`, `ComboWellFormed` (and `ComboStepTotal`, a theorem since session 97);  this section
  states the per-combo writes hypothesis in the finer form `MatchingWritesCovered` and derives
  `WritesOk` from it

over an arbitrary model remap `ρ`.  This section restates it with

* `hnd` and `hinj` **removed** — §1 shows both are the enumeration's own side conditions
  (`whitelist_nodup`, `whitelist_inj`), so they are not content;
* `ρ` **fixed** to `absR rr`, the abstraction of the code's own remap (`RemapAbstraction.absRemap`):
  that is the only model remap the compiled product can mean, and fixing it is what makes the
  denotation provable at all (`idOf_mkPath`);
* `hsound`/`hcomplete` **replaced** by the two `l0`-statements of §3 (`EnumSound`, `EnumComplete`)
  together with the step's residue in the *named* form of `BuildTransitionsStepFactsSpecs` §7 —
  `tapes.Nodup`, `AllowedClosed overlaps ast pw` (`comboReassignFacts_of_analysis`
  assembles them into the `ComboReassignFacts` this theorem then feeds to
  `hsound_of_enum`/`hcomplete_of_enum`, which the statement no longer mentions), plus
  `hPprod : toMProduct P writes ∈ products` (which `hsound` used to bundle inside `iteratedPairs`),
  `hwf` and `hzero`.

Session 94: the fourth named fact of §7, `hout` (`ComboOutputRemap`, the code's own output-path
step at the bindings at offset `0`), is **derived** — by
`BuildTransitionsStepFactsSpecs.comboOutputRemap_of_phase`, from the phase's call equation for
`asts` and the remap's (`hrr`) — the tape order is `RemapInvariants.new_tape_nos` since session
97, it was `hinit` — `ProductStatesNe pwm`, the sub-whitelist `hsub`
(`BuildTransitionsConsistencySpecs.hsub_of_prelude`, whose `hterms` is
`WhitelistContentSpecs.termsWhitelisted_of_entries_eq` read off `ProductWritesMap::get`) and the
two `genList` bounds.  The statement carries those inputs instead, plus the iterator step
`hnext` and the non-emptiness `htns` of the tape list.  (Until session 97 it also carried
`AllowedClosed`, `comboOutputRemap_of_phase`'s `ha`; session 97 replaced it by the code's own
`remap` equation on the reassigned path — `ReassignedRemapOk` — because `AllowedClosed` is false
on compiling automata, see §5's session-97 note.)

Session 95 removes five hypotheses of the statement, none of them content: `hglens` (the phase's
`genList` at `Usize.max`) is `hgbound`'s consequence (`|genList| + 2 ≤ U32.max < Usize.max`);
`hcap` (`|sc|`) is `hprod` at the list's own length (`hcombos` identifies `sc` with
`combinations (pvc.val.map val)`, and `take n n = n`); `hlen` (the number of bindings) is `hlen2`'s,
since `loop2` pushes exactly one combo per binding
(`BuildTransitionsLoop2Specs.loop2_length_eq`, the converse of the loop's capacity hypothesis,
read off the loop's own equation through `Vec_push_eq_of_ok`); and the per-binding `HaltB`/`VoidB`
facts are the `asts`-level ones (`remapFacts_of_remap_states`'s second and third conjuncts)
transported along `GenListSubSpecs.mem_genList_mono` through `hsub`.

The fourth named fact, `WriteTableAgrees … p.2` at the bindings at offset `0`, is **no longer a
hypothesis** (session 89): the prelude pins `pw` as the value of `ProductWritesMap::get pwm P`
(its last conjunct), and `WriteTableAgreesStateEqMapSpecs.writeTableAgrees_of_state_eq_map` derives
the agreement from the trie's provenance — the map *is* `reverse_state_eq_map sem req` (`hrev`),
the output state of an `mpBEq`-class product is unique (`huniq`, a determinism fact about
`state_eq_map`), and `P`'s own output state is the one whose pair is `writes` (`horig`) — plus
`lookupBy_of_get`, which identifies the code's `indexmap` scan with the binding-level read
`lookupBy mpBEq`.  The agreement does not mention the binding, so the per-binding form is free.

What is left is then the three analysis facts, `EnumSound`/`EnumComplete`, `RemapTermsBounded`,
`MatchingWritesCovered` (the trie's contents — `WritesOk` is derived from it, session 98), the two
`l0`-statements, and the three trie facts
`hrev`/`huniq`/`horig` — and none of them mentions a combo, a `Result` or a container.  `EnumComplete` in the premise list may itself be replaced by the per-binding
coverage of §3b (`enumComplete_of_covers`, `hcomplete_of_covers`). -/

theorem productFill_of_denotation
    (all_tape_nos : Slice Std.U16) (asts : MTSM)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (rr : RemapC) (pre : Tries)
    (pwm : PWM) (sem : AutomataBuilder.WriteTableAgreesStateEqMapSpecs.Sem) (req : Bool)
    (rep : RepIdx) (P : MTP) (writes : List (TapeNo × CellState))
    (ast : MTSSet) (f : alloc.vec.Vec MState → Std.U32) (g : List MState → Std.U32)
    (hf : ∀ sp, f sp = g sp.val)
    (hast : ∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hphase : (do let mtsm ← automata.tape_overlaps.MultiTapeStatesMap.new
                  let iter ← automata.product_writes_map.ProductWritesMap.iter pwm
                  automata.multi_tape_builder.MultiTapeBuilder.build_global_state_path_remap_loop0
                    iter mtsm) = Result.ok asts)
    (hne : AutomataBuilder.WhitelistContentSpecs.ProductStatesNe pwm)
    (hrr : automata.multi_tape_builder.MultiTapeBuilder.build_remap_states all_tape_nos asts
      overlaps automata.multi_tape_builder.REMAP_COUNTER_START = Result.ok rr)
    (htns : all_tape_nos.val ≠ [])
    (hgbound : (AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
      all_tape_nos.val []).length + 2 ≤ Std.U32.max)
    (products : List AutomataBuilder.SingleTapeCompilation.MProduct)
    (asg : Assignments)
    (hPprod : AutomataBuilder.CompileTapesBridge.toMProduct P writes ∈ products)
    {tg : Group} {unp : alloc.vec.Vec MTP}
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product
        all_tape_nos asts overlaps rr pre pwm rep P
      = Result.ok (core.result.Result.Ok (tg, unp))) :
    ∃ (pw : WriteMap) (m1 : OffsetMap) (vmut : VMMut) (wmb : VMMut → OffsetMap)
      (vm : VMMut) (back : VMMut → VMMut) (iter2 : OffsetIter) (pvc sc : ComboVec)
      (iter3 : alloc.vec.into_iter.IntoIter TermVec),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
          iter3 rr pre pwm rep P._terms P._optimized P._annotation
          { num_states := none, transitions_map := { entries := [] },
            transitions := alloc.vec.Vec.new ATr }
          pw (alloc.vec.Vec.new MTP) none = Result.ok (tg, unp, none) ∧
      ((∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
          sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []) →
          automata.multi_tape_builder.MultiTapeStatePathRemap.remap rr
              (alloc.vec.Vec.deref sp) = Result.ok (core.result.Result.Ok (f sp))) →
       (∀ p ∈ (wmb (back vm)).entries,
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []).length ≤ Std.Usize.max) →
       (∀ k, k ≤ (alloc.vec.Vec.deref pvc).val.length →
          (combinations (((alloc.vec.Vec.deref pvc).val.take k).map (fun s => s.val))).length
            ≤ Std.Usize.max) →
       ((alloc.vec.Vec.deref pvc).val.map (fun s => s.val)).length + 1 ≤ Std.Usize.max →
       (hnodup : (all_tape_nos.val.map (fun u => u.val)).Nodup) →
       (hremapOut : ∀ p ∈ (wmb (back vm)).entries, p.1.val = 0 →
          AutomataBuilder.BuildTransitionsStepFactsSpecs.ReassignedRemapOk rr pw all_tape_nos
            overlaps ast p) →
       (hrev : automata.multi_tape_automata.MultiTapeAutomata.reverse_state_eq_map sem req
          = Result.ok (core.result.Result.Ok pwm)) →
       (huniq : AutomataBuilder.WriteTableAgreesStateEqMapSpecs.StateEqMapUnique sem) →
       (horig : AutomataBuilder.WriteTableAgreesStateEqMapSpecs.WritesOfState sem P writes) →
       (EnumSound all_tape_nos overlaps ast g ((wmb (back vm)).entries) (all_tape_nos.val.map (fun u => u.val))
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes) asg) →
       (EnumComplete all_tape_nos overlaps ast g ((wmb (back vm)).entries)
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes) asg) →
       (∀ ts ∈ sc.val,
          AutomataBuilder.CompileTapesRefinement.RemapTermsBounded rr
            (alloc.vec.Vec.deref ts)) →
       (∀ ts ∈ sc.val,
          AutomataBuilder.ComboStepTotalSpecs.MatchingWritesCovered pre pwm rr pw
            (alloc.vec.Vec.deref ts)) →
       (∀ ts ∈ sc.val, ComboWellFormed rr rep (alloc.vec.Vec.deref ts)) →
       pvc.val.map (fun x => x.val) =
          (wmb (back vm)).entries.map
            (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g) ∧
       offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) =
          (wmb (back vm)).entries.map (fun p => p.1.val) ∧
       (0 : Pos) ∈ offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) ∧
       sc.val.map (fun ts => ts.val) = combinations (pvc.val.map (fun x => x.val)) ∧
       AutomataBuilder.CompileTapesFold.ProductFill (absR rr) (all_tape_nos.val.map (fun u => u.val)) products asg
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes) tg) := by
  obtain ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop0, hvm, hloop1, hb,
    hiter2v, hloop2, hcp, hiter3, hiter3v, hloop3, hget, hcond⟩ :=
    AutomataBuilder.BuildTransitionsProductSpecs.build_transitions_for_product_prelude
      all_tape_nos asts overlaps rr pre pwm rep P writes ast f g hf hast h
  refine ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop3, ?_⟩
  intro hvalid hglen hprod hlen2 hnodup hremapOut hrev huniq horig hsoundE
    hcompleteE hrm hrw hwf
  have htot : AutomataBuilder.CompileTapesRefinement.ComboStepTotal rr rep pre pwm
      P._terms P._optimized P._annotation pw :=
    AutomataBuilder.ComboStepTotalSpecs.comboStepTotal rr rep pre pwm
      P._terms P._optimized P._annotation pw
  -- `TapeOrder` is the tape-number list: the code's is `all_tape_nos`, read as `Nat`s
  let tapes : TapeOrder := all_tape_nos.val.map (fun u => u.val)
  -- the trie's load is total, unconditionally (`LoadProductsTotalSpecs`; its §0 is the model's
  -- `Arc::deref` as the pointee, which is what the descent needs)
  have htrie : AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre :=
    AutomataBuilder.LoadProductsTotalSpecs.loadProductsTotal pre
  -- `WritesOk` is *not* a hypothesis: it follows from the trie's contents
  -- (`ComboStepTotalSpecs.MatchingWritesCovered`, the caller's coherence fact) and the merge
  -- step's faithfulness (`ProductWritesSpecs.apply_matching_product_writes_value`)
  have hrwW : ∀ ts ∈ sc.val, AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm rr pw
      (alloc.vec.Vec.deref ts) := fun ts hts =>
    AutomataBuilder.ComboStepTotalSpecs.writesOk_of_matchingWritesCovered pre pwm rr pw
      (alloc.vec.Vec.deref ts) htrie (hrw ts hts)
  -- the iterator's step is `FunsExternal`'s model, so `IndexMapIterNextSpec` is a theorem
  have hnext : AutomataBuilder.WhitelistContentSpecs.IndexMapIterNextSpec :=
    AutomataBuilder.WhitelistContentSpecs.indexMapIterNextSpec
  -- the write table's agreement is a consequence of the trie's provenance, not a hypothesis
  -- (`WriteTableAgreesStateEqMapSpecs` §3: the agreement does not mention the binding)
  have hwp : ∀ p ∈ (wmb (back vm)).entries, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.WriteTableAgrees pw tapes
        (AutomataBuilder.CompileTapesBridge.toMProduct P writes) all_tape_nos overlaps ast p.2 :=
    AutomataBuilder.WriteTableAgreesStateEqMapSpecs.writeTableAgrees_all_bindings
      (sem := sem) (req := req) (pwm := pwm) (p := P) (writes := writes) (pw := pw)
      hrev huniq horig hget ((wmb (back vm)).entries)
  -- the term whitelisting `hsub` needs, read off the phase's map and the lookup's own key
  have hterms : ∀ t ∈ P._terms.val,
      t.state.2 ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts t.state.1 := by
    obtain ⟨k, hmem, heqv⟩ :=
      AutomataBuilder.ProductWritesSpecs.mem_entries_of_get_true pwm P pw hget
    exact (Std.WP.dspec_ok asts).mp (hphase ▸
      AutomataBuilder.WhitelistContentSpecs.termsWhitelisted_of_entries_eq hnext pwm hmem
        (AutomataBuilder.ProductWritesSpecs.blanket_equivalent_true heqv))
  -- the sub-whitelist, from the prelude's own loops
  have hnodup0 : (List.map (fun b => b.1.val)
      (P._terms.val.foldl AutomataBuilder.TransitionProductSpecs.insertAt [])).Nodup := by
    rw [AutomataBuilder.TransitionProductKeys.foldl_insertAt_keys_nil]
    exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
  have hsub : ∀ p ∈ (wmb (back vm)).entries, ∀ tn : Std.U16,
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates p.2 tn ⊆
        AutomataBuilder.BuildRemapStatePathsSpecs.cellStates asts tn :=
    AutomataBuilder.BuildTransitionsConsistencySpecs.hsub_of_prelude
      (asts := asts) (ts := P._terms.val) (m1 := m1) (vmut := vmut) (wmb := wmb) (vm := vm)
      (back := back) (l0 := (wmb (back vm)).entries) hterms
      (AutomataBuilder.ComboPreludeSpecs.loop0_contents hloop0) hvm hloop1 rfl hnodup0
  -- the phase's `genList` **`usize`** bound is its `u32` counter bound: `|genList| + 2 ≤ U32.max`
  -- and `U32.max < Usize.max`
  have hglens : (AutomataBuilder.BuildRemapStatePathsSpecs.genList asts overlaps ast
      all_tape_nos.val []).length ≤ Std.Usize.max := by
    have h := hgbound
    scalar_tac
  -- the three `asts`-level remap facts, and `WF rr` itself (`WhitelistContentSpecs` §11)
  obtain ⟨hw, hHx, hVx, hEx, hwr⟩ :=
    AutomataBuilder.WhitelistContentSpecs.remapFacts_of_remap_states hnext pwm pw
      (AutomataBuilder.ProductWritesSpecs.writesBound_of_get pwm P pw hget) hne overlaps ast
      all_tape_nos htns hast hphase hrr hglens hgbound
  -- `HaltB`/`VoidB` at the *bindings'* whitelists: the `asts`-level facts, transported along
  -- `genList`'s monotonicity in the states map (`hsub`)
  have hH : ∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
      sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false := by
    intro p hp sp hsp
    exact hHx sp (AutomataBuilder.GenListSubSpecs.mem_genList_of_mem_insertAll
      (m1 := p.2) (m2 := asts) (hsub p hp) all_tape_nos.val hsp)
  have hV : ∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
      sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
        AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
        (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
          all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false := by
    intro p hp sp hsp
    exact hVx sp (AutomataBuilder.GenListSubSpecs.mem_genList_of_mem_insertAll
      (m1 := p.2) (m2 := asts) (hsub p hp) all_tape_nos.val hsp)
  -- the phase's cells are neither `HALT` nor `VOID` (`ProductStatesNe` + the phase's map)
  obtain ⟨hneH, hneV⟩ := (Std.WP.dspec_ok asts).mp (hphase ▸
    AutomataBuilder.WhitelistContentSpecs.cellStates_ne_halt_void_build_global_state_path_remap
      hnext pwm hne)
  -- ... which is `hout`, the code's own output-path step: the remap *equation* is the hypothesis
  -- (`ReassignedRemapOk`), the two sentinel exclusions are proved (`comboOutputRemap_of_remap`);
  -- `comboOutputRemap_of_phase`'s route (an `AllowedClosed` closure) is refuted on compiling
  -- automata, so session 97 replaced it
  have hout : ∀ p ∈ (wmb (back vm)).entries, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.ComboOutputRemap rr pw all_tape_nos
        overlaps ast p :=
    AutomataBuilder.BuildTransitionsStepFactsSpecs.comboOutputRemap_of_remap hsub hw hneH hneV
      htns hremapOut
  -- the step's residue, at the analysis' own facts (`comboReassignFacts_of_analysis`)
  have hstep : ∀ p ∈ (wmb (back vm)).entries, p.1.val = 0 →
      AutomataBuilder.BuildTransitionsStepFactsSpecs.ComboReassignFacts rr pw tapes
        (AutomataBuilder.CompileTapesBridge.toMProduct P writes) all_tape_nos overlaps ast p :=
    fun p hp hp0 =>
      AutomataBuilder.BuildTransitionsStepFactsSpecs.comboReassignFacts_of_analysis
        (hout p hp hp0) rfl hnodup (hwp p hp hp0)
  -- the offset map's **`usize`** bound: `loop2` pushes exactly one combo per binding
  -- (`BuildTransitionsLoop2Specs.loop2_length_eq`), so the combo list's own bound (`hlen2`)
  -- bounds it — no capacity hypothesis on `loop2` is needed for this direction
  have hlen : ((wmb (back vm)).entries.map
      (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g)).length ≤
      Std.Usize.max := by
    have hlen_eq : pvc.val.length = (wmb (back vm)).entries.length := by
      have h := AutomataBuilder.BuildTransitionsLoop2Specs.loop2_length_eq
        all_tape_nos (overlaps := overlaps) (r := rr) (v := P._terms) (b := P._optimized)
        (s := P._annotation) (l := (wmb (back vm)).entries) (iter := iter2)
        (hentries := hiter2v) (combos := alloc.vec.Vec.new (alloc.vec.Vec Term)) hloop2
      simpa using h
    have h2 : ((alloc.vec.Vec.deref pvc).val.map (fun s => s.val)).length ≤ Std.Usize.max :=
      Nat.le_trans (Nat.le_add_right _ 1) hlen2
    rw [List.length_map, AutomataBuilder.CompileTapesCombos.deref_val] at h2
    rw [List.length_map, ← hlen_eq]
    exact h2
  obtain ⟨hseqs, hkeys, hzero, hcombos⟩ := hcond hvalid hglen hlen hprod hlen2
  have hcombos' : sc.val.map (fun ts => (alloc.vec.Vec.deref ts).val) =
      combinations (pvc.val.map (fun x => x.val)) := by
    simpa only [AutomataBuilder.CompileTapesCombos.deref_val] using hcombos
  -- the combo list's **`usize`** bound is `hprod` at the list's own length (`take n n = n`)
  have hcap : sc.val.length ≤ Std.Usize.max := by
    have h := hprod (alloc.vec.Vec.deref pvc).val.length (Nat.le_refl _)
    rw [List.take_length, AutomataBuilder.CompileTapesCombos.deref_val] at h
    rw [← hcombos', List.length_map] at h
    exact h
  have hidx : AutomataBuilder.RemapAbstraction.Indexed rr := hwr.toRemapLinked.toIndexed
  have hsound' : ∀ ts ∈ sc.val, ∃ a : Pos → StatePath,
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
          iteratedPairs tapes products asg ∧
        (alloc.vec.Vec.deref ts).val.map
            (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
          (offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes)).map
            (fun o => (o, ((0 : TapeNo), idOf (absR rr) (a o)))) ∧
        AutomataBuilder.ComboEnumerationAppSpecs.ComboStepFacts rr rep pw (absR rr) tapes
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
          (alloc.vec.Vec.deref ts) a := by
    intro ts hts
    obtain ⟨a, hpa, hden, hfacts⟩ :=
      hsound_of_enum (r := rr) (rep := rep) (pw := pw) (tapes := tapes)
        (products := products) (asg := asg)
        (P := AutomataBuilder.CompileTapesBridge.toMProduct P writes)
        (l := sc.val) (seqs := pvc.val.map (fun x => x.val))
        (l0 := (wmb (back vm)).entries) hidx hf hvalid hH hV hseqs hcombos' hkeys hPprod
        hsoundE hwr hzero hwf hstep ts hts
    exact ⟨a, hpa, hden,
      AutomataBuilder.BuildTransitionsProductSpecs.comboStepFacts_of_iteratedPairs hfacts hpa⟩
  have hcomplete' : ∀ a : Pos → StatePath,
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
        iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ (wmb (back vm)).entries, cp p ∈
          AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val [])) ∧
        (∀ p ∈ (wmb (back vm)).entries, (g (cp p)).val = idOf (absR rr) (a p.1.val)) ∧
        (∀ ts ∈ sc.val,
          (alloc.vec.Vec.deref ts).val =
              AutomataBuilder.CompileTapesComboMatch.ComboTerms
                ((wmb (back vm)).entries.map (fun p => (p.1, g (cp p)))) →
          AutomataBuilder.ComboEnumerationAppSpecs.ComboStepFacts rr rep pw (absR rr) tapes
            (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
            (alloc.vec.Vec.deref ts) a) := by
    intro a hpa
    obtain ⟨cp, h1, h2, h3⟩ :=
      hcomplete_of_enum (r := rr) (rep := rep) (pw := pw) (tapes := tapes)
        (products := products) (asg := asg)
        (P := AutomataBuilder.CompileTapesBridge.toMProduct P writes)
        (l := sc.val) (l0 := (wmb (back vm)).entries)
        hidx hf hvalid hH hV hkeys hcompleteE hwr hzero hwf hstep a hpa
    exact ⟨cp, h1, h2, fun ts hts hval =>
      AutomataBuilder.BuildTransitionsProductSpecs.comboStepFacts_of_iteratedPairs
        (h3 ts hts hval) hpa⟩
  have hcorr : AutomataBuilder.CompileTapesCombos.ComboRulesMatch rr rep pw (absR rr) tapes
      products asg (AutomataBuilder.CompileTapesBridge.toMProduct P writes) sc.val :=
    AutomataBuilder.ComboEnumerationAppSpecs.comboRulesMatch_of_combinations hwr hf hvalid hH hV
      (fun p _ => whitelist_nodup)
      (whitelist_inj hidx hf hvalid hH hV)
      hseqs hcombos' hkeys hzero hsound' hcomplete'
  obtain ⟨g', u', f', hloop3', hfill⟩ :=
    AutomataBuilder.CompileTapesCombos.productFill_of_loop3_fresh htrie htot
      (AutomataBuilder.ComboStepSpec.comboStep rr rep pre pwm P._terms P._optimized
        P._annotation pw (absR rr))
      sc.val iter3 hiter3v hrm hrwW hcap hcorr hwf
  have hgu : (tg, unp, none) = (g', u', f') := by
    have h2 : Result.ok (tg, unp, none) = Result.ok (g', u', f') := by
      rw [← hloop3, hloop3']
    exact Result.ok_injective h2
  cases hgu
  exact ⟨hseqs, hkeys, hzero, hcombos, hfill rfl⟩


/-! ## §5 What is left

After §4 the residues are, in decreasing order of size:

1. **`EnumSound` and `EnumComplete`** — the code↔model whitelist correspondence.  Both sides
   already exist in the tree as *enumerations*: the code's is
   `insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])` (`GenListPaths.mem_genList_iff`,
   `genList_length_eq`), the model's is `allPaths W tapes`
   (`SingleTapeCompilationCoverage` §2–§3, `enumerateAssignments`).  What neither states is that
   they enumerate the same paths once `W` is identified with the contents of the binding's
   `MultiTapeStatesMap` (`p.2`), read through `pathOfList`; and, for `EnumSound`'s second conjunct,
   that a path of `genList` satisfies the product's terms at its offset
   (`RemapInvariants.mem_reassigned_of_mem` is the per-tape form).  Nothing here mentions the
   compilation *of a product*, only the overlap analysis' output.
2. **`hstep`** — *restated three times*: from `∀ ts a` to the combo's pair list
   (`BuildTransitionsProductSpecs.ComboOutputFacts`), from the pair list to the binding
   (`BuildTransitionsStepFactsSpecs.ComboBindingFacts`), and from the facts at a path to the two
   facts about the binding (`ComboReassignFacts`, at the binding at offset `0`: the code's own
   output-path step + the `OutputPathGlue` bridge).  Of `ComboStepFactsOf`'s three conjuncts,
   `app`'s element and `hres` are now *derived* (`BuildTransitionsStepFactsSpecs` §2–§5), and
   `ComboWellFormed` is the separate `hwf`.  What is left are the *named* facts of
   `BuildTransitionsStepFactsSpecs` §7 — `htapes`, `AllowedClosed`, and `hout`
   (`ComboOutputRemap`, the code's own output-path step) at the bindings at offset `0`
   (`ComboReassignFacts` is assembled from them inside, by `comboReassignFacts_of_analysis`, and no
   longer appears in the statement).  Since session 94 `hout` too is *derived* — the phase's
   equation, the remap's equation (with `RemapInvariants.new_tape_nos` for its `tape_nos`),
   `ProductStatesNe`, the two `genList` bounds and `htns` is what the statement carries.  Sessions
   94–96 derived it with `AllowedClosed` (`comboOutputRemap_of_phase`'s `ha`); session 97 replaced
   that input by the code's own `remap` equation on the reassigned path (`ReassignedRemapOk`),
   because `AllowedClosed` is false on compiling automata (see the session-97 note below).  Their
   companion
   `WriteTableAgrees … p.2` is *derived* since session 89 (see §4) from the trie's provenance
   `hrev`/`huniq`/`horig`.  The harder half of the old gap 1 has therefore changed *kind*:
   `WritesWhitelisted p.2 pw` (sessions 87–89) is not a fact — a binding's offset-`0` sets hold
   the product's *input* cells, not its output cell — so the residue is now the code's own
   `remap`/halt/void step on the reassigned path, whose producer is the phase's map `asts`
   (`WritesWhitelisted asts pw` + `AllowedClosed` + the sub-whitelist of `GenListSubSpecs`); see
   `BuildTransitionsStepFactsSpecs.ComboOutputRemap` and `summaries/claim2_denotation.md` §17.
3. **`RemapTermsBounded`, `MatchingWritesCovered`** — the per-combo code-level residues
   (`ComboStepTotal`, the third, is `ComboStepTotalSpecs.comboStepTotal` since session 97: the step
   is total once the trie's load is — `LoadProductsTotalSpecs` — with no hypothesis on `pre` left).
   The writes residue is no longer `WritesOk` (the *value* the merge step returns): session 98
   proved that value (`ProductWritesSpecs` §7–§10: a binding that is already present with the same
   value makes `merge_write_into` a no-op, so both loops rebuild the table unchanged) and the
   statement now carries `ComboStepTotalSpecs.MatchingWritesCovered`, a fact about the trie's
   *contents*: every product the trie returns for these terms has a write table in `pwm`, and each
   of its bindings is already in `pw` with the same value.
4. **the size bounds** — `hglen`, `hlen2`, `hprod` and `hgbound` (of the original four `usize`
   bounds, `hcap` — the product's own length — and `hlen` — the offset map's — are *derived*:
   `hprod` at the list's own length and `loop2`'s length equation, session 95, and `hglens`'
   `asts`-level `usize` bound is `hgbound`, the `u32` one).  These are not free: the whitelist has
   one path per reachable state combination, so its length is exponential in the tape count;
   `hlen2`/`hprod` are the `Vec` capacity the Aeneas model does not carry, and `hglen` does not
   follow from the `asts`-level bound without a `cellStates`-`Nodup` invariant.

**Session 96** removes two more of the statement's hypotheses, neither by new mathematics:

* **`hnext`** (`WhitelistContentSpecs.IndexMapIterNextSpec`) is a **theorem**
  (`WhitelistContentSpecs.indexMapIterNextSpec`).  It had been a residue since session 79 because
  the module's header said `indexmap`'s `Iter::next` is an `axiom` of `FunsExternal`; it is not —
  session 39 *modelled* the adaptors, `Iter` is its remaining binding list and `next` is a `match`
  on it, so the statement is `cases es` and `rfl` at both branches.
* **`htapes`** (`tapes = all_tape_nos.val.map (fun u => u.val)`) was not content either: `tapes`
  had no occurrence in the statement other than this equation, so the parameter is gone and the
  term is *substituted* for it — in `EnumSound`, `ComboWellFormed`'s consumers, `ProductFill` and
  `TapesCovered`/`Nodup`.  `TapeOrder` is `List Nat` and `Slice U16`'s contents are `Nat`s, so
  this is definitional; the proof re-introduces `let tapes := …` for readability, and the lemmas
  that state `tapes = all_tape_nos.val.map …` are fed `rfl`.
* **`htrie`** (`CompileTapesRefinement.LoadProductsTotal pre`) is a **theorem, unconditionally** —
  nothing takes its place in the statement.  The load is a `partial_fixpoint` recursion, and
  `LoadProductsTotalSpecs` proves it total by strong induction on the group path's length, whose
  tail is what each recursive call gets; both of its loops are iterator inductions that need
  nothing.  The one thing that had been missing was the *model*: `Arc::deref` was an
  `axiom : Arc T → Result T` (`FunsExternal.lean:2914`) and is now modelled as `ok a.val`, exactly
  like `Arc::new`/`Arc::make_mut`, so the descent is total by `rfl` (and the endpoints' axiom set
  loses that name).  `WritesOk`'s `cpw = pw` half was what remained of the trie; session 98
  proved it from the trie's contents (`MatchingWritesCovered`).

**Session 97** removes two more, and one axiom name, and neither removal is new mathematics:

* **`htot`** (`ComboStepTotal rr rep pre pwm …`) is a **theorem, unconditionally**:
  `ComboStepTotalSpecs.comboStepTotal` (§1–§2 of that module) peels the branch tree of
  `_transition_for_combo`; its only non-structural input was the trie's load, which session 96
  turned into a theorem (`ComboStepTotal`'s own statement carries `LoadProductsTotal → …`, so the
  theorem needed no work beyond the import).  Nothing takes its place in the statement.
* **`hinit`** ("the `new` remap carries the tape numbers it was built with") is a **theorem**:
  `new` fills `tape_nos` from `Vec::from`, which was `FunsExternal`'s `axiom`
  `alloc.vec.Vec.Insts.CoreConvertFromShared0Slice.from`; modelling it as `{ slice := s }` (the
  model's `Vec` is a `Slice` wrapper — the same `Modelled` treatment as `Arc::deref` in session 96)
  makes `RemapInvariants.new_tape_nos` two `rfl`-shaped steps.  This is the fourth model change of
  the project (after `Option::eq` s46, the iterator adaptors s39 and `Arc::deref` s96), and it
  also removes `alloc.vec.Vec…from` from the endpoints' axiom set.
* **`hallowed`** (`AllowedClosed overlaps ast pw`) is **replaced** — not by a proof, but by the
  honest statement: it is *false* on automata `compile_tapes` accepts
  (`summaries/claim2_overlap_closed_finding.md` s53; `claim2_pair_closed_refutation.md` s78 kills
  the weaker `PairClosedX` too), so sessions 94–96 derived `hout` from a hypothesis that made both
  top-level theorems vacuous on those instances.  The statement now carries
  `ReassignedRemapOk rr pw all_tape_nos overlaps ast p` at the bindings at offset `0` — the code's
  own `remap` equation on the write-reassigned path, i.e. the `?`-shaped value fact
  (`multi_tape_builder.rs:1869`) that `RemapHrefSpecs` (s79) made the tree's route for `href`.
  `BuildTransitionsStepFactsSpecs.comboOutputRemap_of_remap` turns it into `hout`, with the
  `HaltB`/`VoidB` halves *proved* from `WritesWhitelisted asts pw`, `hsub` and the phase's
  `HALT`/`VOID`-free state sets.  The hypothesis count is unchanged (23), but the statement is no
  longer vacuous on the s53/s78 witnesses; `comboOutputRemap_of_phase` stays as the record.

**Session 98** changes the *kind* of the last trie residue, without changing the count:

* **`hrw`** is no longer `WritesOk` but `ComboStepTotalSpecs.MatchingWritesCovered` — the same slot,
  stated about the trie's contents (which products the load returns, and what `pwm` binds for them)
  instead of about the value `_apply_matching_product_writes` answers with.  The step from the
  content statement to `WritesOk` is `ComboStepTotalSpecs.writesOk_of_matchingWritesCovered`
  (`ProductWritesSpecs.apply_matching_product_writes_value`: the merge is faithful because
  `BTreeMap::insert` of a present key with an equal value rebuilds the same binding list), with the
  trie's totality (`LoadProductsTotalSpecs`, s96) supplying the load's answer.  `WritesOk` remains
  the hypothesis of the *intermediate* statements (`ComboStep`, `CompileTapesCombos`), where the
  endpoint now passes the derived fact.
-/

end AutomataBuilder.BuildTransitionsDenotationSpecs

