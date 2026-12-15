/-
The enumeration residue, read off the cartesian product: **`ComboEnumerationApp` for the combos
of `combinations`**, with every shape conjunct derived from `ComboPairs`.

`ComboRuleAppSpecs` §6 restated residue 1c as `EmitsRuleOfApp`/`ComboEnumerationApp`: the
`href`/`hout` pair is no longer a hypothesis, only the combo's shape, the element the step emits
(`app`), and what that element's id reads back as.  This module removes the *shape* from it as
well, i.e. it discharges the conjuncts that are bookkeeping over the enumeration:

| `EmitsRuleOfApp` conjunct | here |
|---|---|
| `ts.val = ComboTerms ps` | derived from `ts.val ∈ combinations` (`CompileTapesEnumeration` §2) |
| `ps.map … = (offsetsOf P).map …` (`hps`) | derived from the combo's own term list (`idmap_of_terms`) |
| `q0 ∈ ps`, `q0.1.val = 0` | derived (`exists_mem_of_idmap`) |
| `∀ q ∈ ps, ∃ sp', revLookupRes r q.2 = …` | derived from `ComboPairs` + `loop2`'s `remap` equation + `WF r` (`resolvable_of_pairs`) |
| `ComboWellFormed`, `app`'s element, its output path, `hres`, `htest` | **unchanged residues** (they are the step's/trie's/whitelist's values) |

So after this module the per-combo residue is: the combo's *denotation* (`ComboOf`: which
assignment it stands for), the representability gate, the two code values, resolvability of the
assignment's paths in the model remap, and the consistency test.  Nothing about the combo's
*shape* is left, and nothing about the remap container.

`ComboOf` (the denotation) is the one statement that is *not* bookkeeping: it is the semantic
link between the paths the cartesian product enumerates and the assignment `a` the model iterates
(`iteratedPairs`).  §3 produces it from both ends — soundness (`combinations` membership plus the
combo's term reading) and completeness (`a`'s own paths, whitelisted) — so §4 assembles
`ComboEnumerationApp` for any `l` whose contents are `combinations` of `loop2`'s per-offset term
lists.  The last remaining input is the *value* of `specific_combos`
(`build_transitions_for_product`'s prelude: `cartesian_product` over `loop2`'s entries).

Sections:

§0  the denotation predicate `ComboOf`;
§1  the `ps`-side of a combo, from its term list (`idmap_of_terms`, `terms_of_ps`) and the
    offset-`0` pair (`exists_mem_of_idmap`);
§2  the shape conjuncts from `ComboPairs`: `resolvable_of_pairs` (`hqwf`), `hres_of_mem`
    (`hres` is containment of `a`'s paths), and the assembly `emitsRuleOfApp_of_comboOf` /
    `emitsRuleOf_of_comboOf`;
§3  `ComboOf` from both ends: `comboOf_of_mem_combinations` (soundness) and
    `comboOf_of_assign` (completeness, with the combo's place in the product);
§4  `combos_of_contents` (the `hcombos` bridge from `cartesian_product_eq`),
    `comboEnumerationApp_of_combinations` and `comboRulesMatch_of_combinations`: the residue for
    `l` a `combinations` list.
-/
import AutomataBuilder.ComboRuleAppSpecs
import AutomataBuilder.CompileTapesEnumeration
import AutomataBuilder.RemapInvariants
import AutomataBuilder.SingleTapeCompilationEmit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.CompileTapesEnumeration
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL entryTerms MTSSet MTSM)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)
open AutomataBuilder.ComboAppSpecs (app loopTerms)
open AutomataBuilder.CompileTapesComboMatch (ComboTerms EmitsRuleOf)
open AutomataBuilder.ComboLeafSpecs (revLookupRes remapRes)

namespace AutomataBuilder.ComboEnumerationAppSpecs

abbrev MState := automata.terms_multitape.MultiTapeState
abbrev MStateVec := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-! ## §0 The denotation of a combo

A combo is a list of terms, one per offset; the assignment `a` it stands for must read the very
state path whose id the combo's term at that offset carries.  `ComboOf` says exactly that, in two
parts: the combo is `ComboTerms` of one `(offset, id)` pair per binding of `loop2`'s offset map,
each pair carrying a whitelisted path of its binding (`ComboPairs`), and the pairs' ids are the
model ids of `a`'s paths.  The second conjunct is the whole semantic content; §1–§2 derive
everything else. -/

/-- **A combo denotes the assignment `a`.** -/
def ComboOf (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32) (l0 : List (Std.I64 × MTSM)) (ρ : Remap)
    (P : MProduct) (ts : Slice automata.terms.Term) (a : Pos → StatePath) : Prop :=
  ∃ ps : List (Std.I64 × Std.U32),
    ts.val = ComboTerms ps ∧
      ComboPairs all_tape_nos overlaps ast g l0 ps ∧
        ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o)))

/-! ## §1 The `ps`-side of a combo, from its term list

`ComboRuleAppSpecs` §6 states the residue over pairs (`ps`) because `hqwf` and the offset-`0`
term need the *ids*.  A caller of the enumeration only has the combo (`ts`) — the pairs are what
`combinations`' soundness reconstructs.  The two directions between the pair list and the term
list's `(position, state)` projection are the identity of `ComboTerms` and `mkTerm`; they are what
lets the residue be stated over `ts`'s own terms, which is what a prelude denotation can give. -/

/-- The `(offset, id)` reading of a combo's terms, in the form `ComboTerms`'s pairs have. -/
theorem terms_of_idmap (ps : List (Std.I64 × Std.U32)) :
    (AutomataBuilder.CompileTapesComboMatch.ComboTerms ps).map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      ps.map (fun q => (q.1.val, ((0 : TapeNo), q.2.val))) :=
  AutomataBuilder.CompileTapesComboMatch.comboTerms_key ps

/-- **The pair form of a combo's ids, from its term list.**  Stripping the fixed `TapeNo` from
each entry of the term reading gives `hps`'s list. -/
theorem idmap_of_terms {P : MProduct} {ρ : Remap} {a : Pos → StatePath}
    {ts : Slice automata.terms.Term} {ps : List (Std.I64 × Std.U32)}
    (hts : ts.val = AutomataBuilder.CompileTapesComboMatch.ComboTerms ps)
    (hden : ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o))))) :
    ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o))) := by
  have hkey := hden
  rw [hts, terms_of_idmap] at hkey
  have := congrArg
    (List.map (fun x : Pos × (TapeNo × CellState) => (x.1, x.2.2))) hkey
  simpa only [List.map_map, Function.comp_def] using this

/-- The same reading in the other direction: a pair list's `idOf` form is its term reading. -/
theorem terms_of_ps {P : MProduct} {ρ : Remap} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)}
    (hps : ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o)))) :
    (AutomataBuilder.CompileTapesComboMatch.ComboTerms ps).map
        (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) := by
  rw [terms_of_idmap]
  have := congrArg
    (List.map (fun x : Pos × CellState => (x.1, ((0 : TapeNo), x.2)))) hps
  simpa only [List.map_map, Function.comp_def] using this

/-- **The offset-`0` pair of a combo.**  `P` constrains offset `0` (`hzero`), so one of the
combo's pairs is at offset `0` — the pair `app`/`atOutputPos` needs. -/
theorem exists_mem_of_idmap {P : MProduct} {ρ : Remap} {a : Pos → StatePath}
    {ps : List (Std.I64 × Std.U32)}
    (hps : ps.map (fun q => (q.1.val, q.2.val)) = (offsetsOf P).map (fun o => (o, idOf ρ (a o))))
    (hzero : (0 : Pos) ∈ offsetsOf P) :
    ∃ q0 ∈ ps, q0.1.val = 0 := by
  have hmem : ((0 : Pos), idOf ρ (a 0)) ∈
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))) :=
    List.mem_map.mpr ⟨(0 : Pos), hzero, rfl⟩
  rw [← hps] at hmem
  obtain ⟨q0, hq0, hq0e⟩ := List.mem_map.mp hmem
  exact ⟨q0, hq0, by simpa using congrArg Prod.fst hq0e⟩

/-! ## §2 The shape conjuncts, from `ComboPairs`

`hqwf` (`∀ q ∈ ps, ∃ sp', revLookupRes r q.2 = .Ok (some sp')`) is
`CompileTapesEnumeration.hqwf_remap_of_comboPairs` (the forward `remap` equation of `loop2`,
turned into the *reverse* scan by `RemapInvariants.revLookupRes_of_remapRes`).  With it, and the
derived `q0`, `ComboRuleAppSpecs`' `EmitsRuleOfApp` is assembled from `ComboOf` and the step's
own values. -/

/-- **Every id of a combo resolves** (`hqwf`), from the enumeration's own forward equations. -/
theorem resolvable_of_pairs {r : RemapC}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {ps : List (Std.I64 × Std.U32)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hpairs : ComboPairs all_tape_nos overlaps ast g l0 ps) :
    ∀ q ∈ ps, ∃ sp' : MStateVec, revLookupRes r q.2 = .Ok (some sp') := by
  intro q hq
  obtain ⟨v, hHq, hVq, hremap⟩ :=
    hqwf_remap_of_comboPairs hfg hvalid hH hV hpairs q hq
  exact ⟨v, AutomataBuilder.RemapInvariants.revLookupRes_of_remapRes hwfr hHq hVq hremap⟩

/-- **`hres` is containment of the assignment's paths** (`RemapCovers`, in the form the remap's
insertion invariant produces): if the model remap stores the path `a` puts at each offset, the id
of that path reads back as the path.  So the residue's `hres` is not about ids at all — it is
"`a`'s paths are in `absRemap r`", which is what `build_remap_state_paths` (`Covers`) supplies. -/
theorem hres_of_mem {ρ : Remap} {P : MProduct} {a : Pos → StatePath}
    (hmem : ∀ o ∈ offsetsOf P, a o ∈ ρ) :
    ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o) :=
  fun o ho => AutomataBuilder.ComboRuleAppSpecs.revLookup_idOf_of_mem (hmem o ho)

/-- **`EmitsRuleOfApp` from a combo's denotation.**  The shape conjuncts (`ts.val = ComboTerms ps`,
`hps`, the offset-`0` pair, `hqwf`) are derived from `ComboOf` and `ComboPairs`; what remains is
the representability gate (`hwf`), the two values of the emitted element (`happ`/`houtp`), the
resolvability of `a`'s paths in the model remap (`hres`) and the consistency test (`htest`). -/
theorem emitsRuleOfApp_of_comboOf {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ρ : Remap}
    {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath} {ts : Slice automata.terms.Term}
    {u : Std.U32}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hden : ComboOf all_tape_nos overlaps ast g l0 ρ P ts a)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ComboWellFormed r rep ts)
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    AutomataBuilder.ComboRuleAppSpecs.EmitsRuleOfApp r rep pw ρ tapes P ts a := by
  obtain ⟨ps, hts, hpairs, hps⟩ := hden
  obtain ⟨q0, hq0mem, hq0v⟩ := exists_mem_of_idmap hps hzero
  exact ⟨ps, q0, u, hts, hps, hzero, hq0mem, hq0v,
    resolvable_of_pairs hwfr hfg hvalid hH hV hpairs, hwf, happ, houtp, hres, htest⟩

/-- **`EmitsRuleOf` from a combo's denotation** — the per-combo step of the enumeration. -/
theorem emitsRuleOf_of_comboOf {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ρ : Remap}
    {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath} {ts : Slice automata.terms.Term}
    {u : Std.U32}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hden : ComboOf all_tape_nos overlaps ast g l0 ρ P ts a)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hwf : ComboWellFormed r rep ts)
    (happ : (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts)
    (houtp : revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes))
    (hres : ∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))
    (htest : P.terms.all
      (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true) :
    EmitsRuleOf r rep pw ρ tapes P ts a :=
  AutomataBuilder.ComboRuleAppSpecs.emitsRuleOf_of_emitsRuleOfApp
    (emitsRuleOfApp_of_comboOf hwfr hfg hvalid hH hV hden hzero hwf happ houtp hres htest)

/-! ## §3 `ComboOf` from both ends

**Soundness**: a combo's `combinations` membership already gives the pair list and the
per-binding path witnesses (`CompileTapesEnumeration` §2), so the denotation is nothing but the
combo's term reading (`idmap_of_terms`).

**Completeness**: conversely, the assignment's own paths are whitelisted per offset, so the pair
list built from `a` (one pair per binding, carrying the id of `a`'s path there) is a combination
of the product, by `CompileTapesEnumeration` §3. -/

/-- **Soundness of the denotation**: `combinations` membership plus the combo's term reading
gives `ComboOf`. -/
theorem comboOf_of_mem_combinations {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)} {ρ : Remap}
    {P : MProduct} {ts : Slice automata.terms.Term} {a : Pos → StatePath}
    (hnd : ∀ p ∈ l0, (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ p ∈ l0, ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp')
    (hc : ts.val ∈ combinations (l0.map (entryTerms all_tape_nos overlaps ast g)))
    (hden : ts.val.map (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
      (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o))))) :
    ComboOf all_tape_nos overlaps ast g l0 ρ P ts a := by
  obtain ⟨ps, hts, hpairs⟩ :=
    exists_comboPairs_of_mem_combinations hnd hinj hc
  exact ⟨ps, hts, hpairs, idmap_of_terms hts hden⟩

/-- **The pair list an assignment induces**: one pair per binding of the offset map, carrying the
remap id of the *code* path (`cp`, a path of the binding's whitelist) whose model image is `a`'s
path at that offset.  The code enumerates code paths (`List MState`), the model iterates model
paths (`StatePath`); `cp` is the choice that identifies them, and `hid` is the id agreement that
makes the combo denote `a`. -/
theorem comboPairs_of_assign {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {cp : Std.I64 × MTSM → List MState} {ρ : Remap}
    {a : Pos → StatePath} :
    ∀ (l0 : List (Std.I64 × MTSM)),
      (∀ p ∈ l0, cp p ∈
        insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) →
      (∀ p ∈ l0, (g (cp p)).val = idOf ρ (a p.1.val)) →
      ComboPairs all_tape_nos overlaps ast g l0 (l0.map (fun p => (p.1, g (cp p)))) := by
  intro l0
  induction l0 with
  | nil => intro _ _; exact List.Forall₂.nil
  | cons p0 rest ih =>
    intro hwl hid
    refine List.Forall₂.cons ⟨rfl, cp p0, hwl p0 (by simp), rfl⟩
      (ih (fun p hp => hwl p (List.mem_cons_of_mem p0 hp))
        (fun p hp => hid p (List.mem_cons_of_mem p0 hp)))

/-- **Completeness of the denotation, into the product**: the pair list an assignment induces is
a combination of `loop2`'s per-offset term lists. -/
theorem mem_combinations_of_assign {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {cp : Std.I64 × MTSM → List MState} {ρ : Remap} {a : Pos → StatePath}
    (hwl : ∀ p ∈ l0, cp p ∈
      insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))
    (hid : ∀ p ∈ l0, (g (cp p)).val = idOf ρ (a p.1.val)) :
    ComboTerms (l0.map (fun p => (p.1, g (cp p)))) ∈
      combinations (l0.map (entryTerms all_tape_nos overlaps ast g)) :=
  mem_combinations_comboTerms (comboPairs_of_assign l0 hwl hid)

/-- **The id list of an induced pair list is `a`'s own `idOf` list**, given `loop0`'s keys are the
product's offsets.  This is `hps` for the pair list completeness builds. -/
theorem idmap_of_assign {l0 : List (Std.I64 × MTSM)} {P : MProduct} {ρ : Remap}
    {a : Pos → StatePath} {g : List MState → Std.U32} {cp : Std.I64 × MTSM → List MState}
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hid : ∀ p ∈ l0, (g (cp p)).val = idOf ρ (a p.1.val)) :
    (l0.map (fun p => (p.1, g (cp p)))).map (fun q => (q.1.val, q.2.val)) =
      (offsetsOf P).map (fun o => (o, idOf ρ (a o))) := by
  rw [hkeys, List.map_map, List.map_map, Function.comp_def, Function.comp_def]
  exact List.map_congr_left (fun p _ => by simp only []; rw [hid p ‹p ∈ l0›])

/-- **`hcombos`, in the form `cartesian_product_eq` hands it over.**  The code's combos are the
*contents* of the `cartesian_product` result (`CompileTapesCombos.cartesian_product_eq`), which is
the list of the elements' own lists; `deref` only changes the view of each element. -/
theorem combos_of_contents {T : Type _} {seqs : List (List T)}
    {v : alloc.vec.Vec (alloc.vec.Vec T)}
    (hv : AutomataBuilder.CompileTapesCombos.contents v = combinations seqs) :
    v.val.map (fun ts => (alloc.vec.Vec.deref ts).val) = combinations seqs := by
  simp only [AutomataBuilder.CompileTapesCombos.contents, alloc.vec.Vec.deref,
    Aeneas.Std.Slice.from_val] at hv ⊢
  exact hv


/-! ## §4 `ComboEnumerationApp` for a `combinations` list

The two per-combo leftovers (`ComboStepFacts`) are the same on both sides, so they are bundled:
the representability gate, the two values of the emitted element (`app`'s element and what its id
reads back as, i.e. `href` and the `OutputPathGlue` bridge), the resolvability of the
assignment's paths in the model remap (`RemapCovers`), and the consistency test (the whitelist's
coverage of `P`'s terms). -/

/-- **What the step and the whitelist supply for one combo.** -/
def ComboStepFacts (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (P : MProduct) (ts : Slice automata.terms.Term)
    (a : Pos → StatePath) : Prop :=
  ComboWellFormed r rep ts ∧
    (∃ u : Std.U32,
      (⟨loopTerms ts, u, ""⟩ : ATr) ∈ app r rep pw ts ∧
        revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes)) ∧
      (∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o)) ∧
        P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state)) = true

/-- **`EmitsRuleOfApp` from a combo's denotation and the step's facts** (the bundled form of
`emitsRuleOfApp_of_comboOf`). -/
theorem emitsRuleOfApp_of_comboOf' {r : RemapC} {rep : RepIdx} {pw : WriteMap} {ρ : Remap}
    {tapes : TapeOrder} {P : MProduct} {a : Pos → StatePath}
    {ts : Slice automata.terms.Term}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hden : ComboOf all_tape_nos overlaps ast g l0 ρ P ts a)
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hfacts : ComboStepFacts r rep pw ρ tapes P ts a) :
    AutomataBuilder.ComboRuleAppSpecs.EmitsRuleOfApp r rep pw ρ tapes P ts a := by
  obtain ⟨hwf, ⟨u, happ, houtp⟩, hres, htest⟩ := hfacts
  exact emitsRuleOfApp_of_comboOf hwfr hfg hvalid hH hV hden hzero hwf happ houtp hres htest

/-- **The enumeration residue, for a list of `combinations`.**

`l` is the list of combos the product's cartesian product hands over (`l.map (fun ts => ts.val) =
combinations seqs`, `seqs = loop2`'s per-offset term lists — `cartesian_product_eq` gives the
first equation with `l = specific_combos`, so the only missing input for
`l = specific_combos.val` is the prelude's value).  Each combo denotes an assignment (`ComboOf`)
and each assignment the product iterates is denoted by a combo; both directions are supplied by
`combinations`' own soundness/completeness (§3). -/
theorem comboEnumerationApp_of_combinations {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec} {seqs : List (List automata.terms.Term)}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hnd : ∀ p ∈ l0, (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ p ∈ l0, ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp')
    (hseqs : seqs = l0.map (entryTerms all_tape_nos overlaps ast g))
    (hcombos : l.map (fun ts => (alloc.vec.Vec.deref ts).val) = combinations seqs)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hsound : ∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        (alloc.vec.Vec.deref ts).val.map
            (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
          (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) ∧
        ComboStepFacts r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)
    (hcomplete : ∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ l0, cp p ∈
          insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) ∧
        (∀ p ∈ l0, (g (cp p)).val = idOf ρ (a p.1.val)) ∧
        (∀ ts ∈ l, (alloc.vec.Vec.deref ts).val =
            ComboTerms (l0.map (fun p => (p.1, g (cp p)))) →
          ComboStepFacts r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)) :
    AutomataBuilder.ComboRuleAppSpecs.ComboEnumerationApp r rep pw ρ tapes products asg P l := by
  constructor
  · intro ts hts
    obtain ⟨a, hpa, hden, hfacts⟩ := hsound ts hts
    have hc : (alloc.vec.Vec.deref ts).val ∈ combinations (l0.map (entryTerms all_tape_nos overlaps ast g)) := by
      rw [← hseqs, ← hcombos]
      exact List.mem_map.mpr ⟨ts, hts, rfl⟩
    exact ⟨a, hpa, emitsRuleOfApp_of_comboOf' hwfr hfg hvalid hH hV
      (comboOf_of_mem_combinations hnd hinj hc hden) hzero hfacts⟩
  · intro a hpa
    obtain ⟨cp, hwl, hid, hfacts⟩ := hcomplete a hpa
    have hmem : ComboTerms (l0.map (fun p => (p.1, g (cp p)))) ∈
        combinations (l0.map (entryTerms all_tape_nos overlaps ast g)) :=
      mem_combinations_of_assign hwl hid
    have hmem' : ComboTerms (l0.map (fun p => (p.1, g (cp p)))) ∈
        l.map (fun ts => (alloc.vec.Vec.deref ts).val) := by
      rw [hcombos, hseqs]; exact hmem
    obtain ⟨ts, htsl, htsval⟩ := List.mem_map.mp hmem'
    refine ⟨ts, htsl, ?_⟩
    refine emitsRuleOfApp_of_comboOf' hwfr hfg hvalid hH hV ⟨_, htsval, ?_, ?_⟩ hzero
      (hfacts ts htsl htsval)
    · exact comboPairs_of_assign l0 hwl hid
    · exact idmap_of_assign hkeys hid

/-- **Residue 1c, for a `combinations` list**: `ComboRulesMatch` itself, with the enumeration's
shape conjuncts discharged (§2/§4) and only the combos' denotation, the step's two values, the
representability gate, `RemapCovers` and the whitelist's consistency test left as inputs. -/
theorem comboRulesMatch_of_combinations {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {products : List MProduct} {asg : Assignments}
    {P : MProduct} {l : List TermVec} {seqs : List (List automata.terms.Term)}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {f : MStateVec → Std.U32} {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    (hwfr : AutomataBuilder.RemapInvariants.WF r)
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
    (hnd : ∀ p ∈ l0, (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ p ∈ l0, ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp')
    (hseqs : seqs = l0.map (entryTerms all_tape_nos overlaps ast g))
    (hcombos : l.map (fun ts => (alloc.vec.Vec.deref ts).val) = combinations seqs)
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val))
    (hzero : (0 : Pos) ∈ offsetsOf P)
    (hsound : ∀ ts ∈ l, ∃ a : Pos → StatePath,
      (P, a) ∈ iteratedPairs tapes products asg ∧
        (alloc.vec.Vec.deref ts).val.map
            (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
          (offsetsOf P).map (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) ∧
        ComboStepFacts r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)
    (hcomplete : ∀ a : Pos → StatePath, (P, a) ∈ iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ l0, cp p ∈
          insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) ∧
        (∀ p ∈ l0, (g (cp p)).val = idOf ρ (a p.1.val)) ∧
        (∀ ts ∈ l, (alloc.vec.Vec.deref ts).val =
            ComboTerms (l0.map (fun p => (p.1, g (cp p)))) →
          ComboStepFacts r rep pw ρ tapes P (alloc.vec.Vec.deref ts) a)) :
    ComboRulesMatch r rep pw ρ tapes products asg P l :=
  AutomataBuilder.ComboRuleAppSpecs.comboRulesMatch_of_enumerationApp
    (comboEnumerationApp_of_combinations hwfr hfg hvalid hH hV hnd hinj hseqs hcombos hkeys hzero
      hsound hcomplete)


/-! ## §5 What is left, precisely

`comboEnumerationApp_of_combinations` is stated for any `l` with

    l.map (fun ts => ts.val) = combinations seqs,      seqs = l0.map (entryTerms …)

i.e. `contents v = combinations (sequences.val.map (fun s => s.val))` from
`CompileTapesCombos.cartesian_product_eq` with `l = v.val`.  Composing it with
`build_transitions_for_product`'s prelude is the remaining structural work, and it is exactly the
three value forms already named in the tree:

* `specific_combos` = `contents` of `cartesian_product`'s result — `cartesian_product_eq`;
* the sequences are `product_pos_combos`, whose contents are `loop2`'s per-binding entry lists —
  `BuildTransitionsLoop2Specs.build_transitions_for_product_loop2_spec` (with
  `entryTerms_eq_comboTerms` for the closed form);
* `hkeys` (`offsetsOf P = l0.map (fun p => p.1.val)`) — `loop0`'s keys,
  `TransitionProductKeys.keys_eq_offsetsOf`.

Then the per-combo inputs of §4 are: `hsound`/`hcomplete`'s denotation (the combo's term reading
is `idOf ρ ∘ a`; the assignment's paths are whitelisted per offset — the same `Covers` content the
model-level coverage lemma `SingleTapeCompilationCoverage.coversAt_of_whitelist` states), and the
bundle `ComboStepFacts`:

* `ComboWellFormed` — the representability gate (the step skips the combo otherwise);
* `app`'s element and its id's path — the two `app`-level facts of `ComboRuleAppSpecs` §5c
  (`mem_app_of_combo` from the `?` at `multi_tape_builder.rs:1869`,
  `revLookup_absRemap_of_reassignedPath` from `OutputPathGlue` §2's bridge);
* `hres` — `RemapCovers`, i.e. that the model remap stores the paths it was built from;
* `htest` — the whitelist's consistency with `P`'s terms (`loop1`'s merge).

The trie residue (`CompileTapesRefinement.WritesOk`) is *not* an input here: it is what turns
`app`'s element and the output path into the *concrete* values §4's `ComboStepFacts` records, and
it is orthogonal to the enumeration. -/

end AutomataBuilder.ComboEnumerationAppSpecs
