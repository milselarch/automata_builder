/-
**The enumeration *defined***: the model's assignment list is the code's own enumeration of the
offset map's bindings, read into `StatePath`s — so `EnumSound`/`EnumComplete`
(`BuildTransitionsDenotationSpecs` §3) become a definition plus a coverage lemma, and the
whitelist's *consistency* with the product's terms (`hcons`) is *proved* in the body of §4
(`BuildTransitionsConsistencySpecs.hcons_of_prelude`, which is why that module sits below this
one): what the caller supplies is its three inputs — the tape order, `TapesCovered`,
`TermsConsistent`.

`BuildTransitionsDenotationSpecs` reduced the product's `ProductFill` to two statements about
`l0 = (wmb (back vm)).entries` and its per-binding whitelist
`wlOf p = insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])`:

    EnumSound    : ∀ ch choosing, mkPath l0 ch ∈ asg ∧ (P's consistency test holds)
    EnumComplete : ∀ a ∈ asg, ∃ ch choosing, a agrees with mkPath l0 ch on the product's offsets

Both are about `asg : Assignments`, which the model leaves abstract.  This module *defines* it —
there is no other candidate: the code's enumeration of the offset map is

    enumAsg l0 = (combinations (l0.map wlOf)).map (mkPathOf l0)

one assignment per choice of one whitelisted code path per binding, read through `pathOfList`
(`mkPathOf` is the choice-*list* version of `BuildTransitionsDenotationSpecs.mkPath`; the two agree
when the list is `l0.map ch`, `mkPathOf_eq_mkPath`).  Then

* `EnumComplete` is `enumComplete_of_covers` at the per-binding coverage lemma
  `exists_choice_of_mem_enumAsg` — every element of a combination is a whitelisted path of its
  binding, so it *is* the assignment's reading (no content);
* `EnumSound`'s membership half is `combinations`' completeness (`l0.map ch` is a combination) plus
  `mkPathOf_eq_mkPath` — also no content;
* `EnumSound`'s consistency half is *content*: that every whitelisted path agrees with `P`'s terms
  at its offset.  It is the statement that `loop0`'s states map holds `P`'s own states and the
  overlap merge adds none other — a per-binding statement about `MultiTapeStatesMap`'s contents.
  It is `hcons`, and §4 proves it (`hcons_of_prelude`) rather than assuming it.

Sections:

§1  `mkPathOf` and the definition of `enumAsg`;
§2  the coverage lemma (`exists_choice_of_mem_enumAsg`) and `EnumComplete` for `enumAsg`;
§3  `EnumSound` for `enumAsg`, given the consistency statement `hcons`;
§4  `productFill_of_enumeration` — the product's `ProductFill` with `asg` *defined*, the two
    enumeration residues gone, `hcons` derived (`hcons_of_prelude`) and `hstep` stated as the named
    analysis facts of `BuildTransitionsStepFactsSpecs` §7 (the trie's `WriteTableAgrees` half is
    itself derived — `WriteTableAgreesStateEqMapSpecs` §3);
§5  what is left.
-/
import AutomataBuilder.BuildTransitionsDenotationSpecs
import AutomataBuilder.BuildTransitionsConsistencySpecs
import AutomataBuilder.LoadProductsTotalSpecs
import AutomataBuilder.ComboStepTotalSpecs
import AutomataBuilder.WriteTableAgreesStateEqMapSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.BuildTransitionsDenotationSpecs
open AutomataBuilder.CompileTapesEnumeration (pathOfList mkPath mkPath_at_mem mkPath_cons)
open AutomataBuilder.BuildTransitionsProductSpecs (ComboStepFactsOf)

namespace AutomataBuilder.BuildTransitionsEnumerationSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MState := automata.terms_multitape.MultiTapeState
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev ComboVec := alloc.vec.Vec (alloc.vec.Vec Term)
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
abbrev OffsetIter := alloc.collections.btree.map.Iter Std.I64 MTSM
abbrev VMMut := alloc.collections.btree.map.ValuesMut Std.I64 MTSM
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

/-! ## §1 The canonical assignment list

A binding's whitelist is the per-offset list of state paths the code enumerates from its
`MultiTapeStatesMap` (`loop0`'s output at that offset, merged by `loop1`): `genList` walks the
states map's cell sets in tape order and keeps the walks the overlap analysis allows, and
`insertAll` deduplicates them into the `BTreeSet` `loop2` iterates. -/

/-- A binding's whitelist: `genList`'s enumeration from its states map, deduplicated. -/
noncomputable def wlOf (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (all_tape_nos : Slice Std.U16) (p : Std.I64 × MTSM) : List (List MState) :=
  AutomataBuilder.GetStatesForTapeSpecs.insertAll
    AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
    (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast all_tape_nos.val [])

/-- The head of a choice list (`[]` if empty). -/
def headOr : List (List MState) → List MState
  | [] => []
  | c :: _ => c

/-- The tail of a choice list. -/
def tailOr : List (List MState) → List (List MState)
  | [] => []
  | _ :: cs => cs

@[simp] theorem headOr_cons (c : List MState) (cs : List (List MState)) :
    headOr (c :: cs) = c := rfl

@[simp] theorem tailOr_cons (c : List MState) (cs : List (List MState)) :
    tailOr (c :: cs) = cs := rfl

/-- **The assignment a choice *list* on the offset map's bindings induces** — the list-indexed
twin of `BuildTransitionsDenotationSpecs.mkPath` (a choice *function*'s version).  At the `k`-th
binding's offset it puts the model path (`pathOfList`) of the `k`-th chosen code path, and `[]`
elsewhere. -/
noncomputable def mkPathOf :
    List (Std.I64 × MTSM) → List (List MState) → Pos → StatePath
  | [], _ => fun _ => []
  | p :: rest, cs => fun o => if o = p.1.val then pathOfList (headOr cs) else mkPathOf rest (tailOr cs) o

/-- The defining equation of `mkPathOf` at a cons. -/
theorem mkPathOf_cons (p : Std.I64 × MTSM) (rest : List (Std.I64 × MTSM))
    (cs : List (List MState)) (o : Pos) :
    mkPathOf (p :: rest) cs o =
      if o = p.1.val then pathOfList (headOr cs) else mkPathOf rest (tailOr cs) o := rfl

/-- **A choice function's assignment is its choice list's**: `mkPath` and `mkPathOf` agree on
`l0.map ch`. -/
theorem mkPathOf_eq_mkPath :
    ∀ (l0 : List (Std.I64 × MTSM)) (ch : Std.I64 × MTSM → List MState),
      mkPathOf l0 (l0.map ch) = mkPath l0 ch
  | [], ch => rfl
  | p :: rest, ch => by
    funext o
    rw [mkPathOf_cons, mkPath_cons, List.map_cons, headOr_cons, tailOr_cons,
      mkPathOf_eq_mkPath rest ch]

/-- **The model's assignment list, *defined*: one assignment per choice of one whitelisted code
path per binding of the offset map, read through `pathOfList`.**  This is the code's own
enumeration (`cartesian_product` over `loop2`'s per-offset term lists, with the terms replaced by
the paths they stand for). -/
noncomputable def enumAsg (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (all_tape_nos : Slice Std.U16) (l0 : List (Std.I64 × MTSM)) : List (Pos → StatePath) :=
  (combinations (l0.map (wlOf overlaps ast all_tape_nos))).map (mkPathOf l0)

/-! ## §2 Coverage: every combination reads as its binding's whitelisted path

`combinations`' membership gives one item per list, in order (`mem_combinations`), so the `k`-th
element of a combination is a whitelisted path of the `k`-th binding — which is exactly
`mkPathOf`'s value at that binding's offset.  Nothing is chosen here: the witness is the
combination's own element. -/

theorem exists_choice_of_mem_enumAsg {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {all_tape_nos : Slice Std.U16} :
    ∀ (l0 : List (Std.I64 × MTSM)) (cs : List (List MState)),
      (l0.map (fun p => p.1.val)).Nodup →
      cs ∈ combinations (l0.map (wlOf overlaps ast all_tape_nos)) →
      ∀ p ∈ l0, ∃ sp ∈ wlOf overlaps ast all_tape_nos p,
        pathOfList sp = mkPathOf l0 cs p.1.val
  | [], cs, _, _, p, hp => absurd hp (by simp)
  | p0 :: rest, cs, hnd, hc, p, hp => by
    rw [List.map_cons] at hnd hc
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    cases (mem_combinations.mp hc) with
    | cons hi htail =>
      rename_i i cs'
      rcases List.mem_cons.mp hp with hpe | hp'
      · subst hpe
        refine ⟨i, hi, ?_⟩
        rw [mkPathOf_cons]
        simp
      · have hne : p.1.val ≠ p0.1.val := by
          intro he
          exact hnot (List.mem_map.mpr ⟨p, hp', he⟩)
        obtain ⟨sp, hsp, hval⟩ :=
          exists_choice_of_mem_enumAsg rest cs' hrest (mem_combinations.mpr htail) p hp'
        refine ⟨sp, hsp, ?_⟩
        rw [mkPathOf_cons]
        simp only [hne, if_false]
        exact hval

/-- **`EnumComplete` for the canonical list** — `enumComplete_of_covers` at §2's coverage lemma,
with no choice function anywhere. -/
theorem enumComplete_enumAsg {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {all_tape_nos : Slice Std.U16}
    (hkeys : offsetsOf P = l0.map (fun p => p.1.val)) :
    EnumComplete all_tape_nos overlaps ast g l0 P
      (enumAsg overlaps ast all_tape_nos l0) := by
  have hkey : (l0.map (fun p => p.1.val)).Nodup := by
    rw [← hkeys]; exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
  refine enumComplete_of_covers hkeys (fun a ha p hp => ?_)
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp ha
  exact exists_choice_of_mem_enumAsg l0 cs hkey hcs p hp

/-! ## §3 Soundness: `combinations`' completeness, plus the consistency residue

The membership half of `EnumSound` is `combinations`' completeness at the choice list
`l0.map ch` and `mkPathOf_eq_mkPath`.  The consistency half is the one input of the two that is
*not* free: that every whitelisted path agrees with `P`'s own terms at its offset — i.e. that
`loop0`'s states map holds `P`'s states and the overlap merge (`loop1`) adds none other. -/

theorem mem_combinations_map_choice {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {all_tape_nos : Slice Std.U16} :
    ∀ (l0 : List (Std.I64 × MTSM)) (ch : Std.I64 × MTSM → List MState),
      (∀ p ∈ l0, ch p ∈ wlOf overlaps ast all_tape_nos p) →
      l0.map ch ∈ combinations (l0.map (wlOf overlaps ast all_tape_nos))
  | [], ch, _ => by simp [combinations]
  | p0 :: rest, ch, hch => by
    rw [List.map_cons, List.map_cons]
    exact mem_combinations.mpr
      (List.Forall₂.cons (hch p0 (by simp))
        (mem_combinations.mp
          (mem_combinations_map_choice rest ch
            (fun p hp => hch p (List.mem_cons_of_mem p0 hp)))))

/-- **`EnumSound` for the canonical list**, from the whitelist's consistency with `P`'s terms. -/
theorem enumSound_enumAsg {P : AutomataBuilder.SingleTapeCompilation.MProduct}
    {g : List MState → Std.U32} {l0 : List (Std.I64 × MTSM)}
    {tapes : TapeOrder}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {all_tape_nos : Slice Std.U16}
    (hcons : ∀ ch : Std.I64 × MTSM → List MState,
      (∀ p ∈ l0, ch p ∈ wlOf overlaps ast all_tape_nos p) →
      P.terms.all
        (fun t => decide (lookupPath tapes (mkPath l0 ch t.offset) t.tape = t.state)) = true) :
    EnumSound all_tape_nos overlaps ast g l0 tapes P
      (enumAsg overlaps ast all_tape_nos l0) := by
  intro ch hch
  exact ⟨List.mem_map.mpr
      ⟨l0.map ch, mem_combinations_map_choice l0 ch hch, mkPathOf_eq_mkPath l0 ch⟩,
    hcons ch hch⟩

/-! ## §4 The product's `ProductFill` with the enumeration *defined*

`BuildTransitionsDenotationSpecs.productFill_of_denotation` takes `EnumSound`/`EnumComplete` as
premises over an abstract `asg`.  Both are now facts about `enumAsg` (§2, §3), so the only thing the
caller still supplies about the enumeration is the whitelist's **consistency** with the product's
terms (`hcons`).  Everything else is as in §4 there — `hnd`/`hinj` free (§1 of the previous
module), `ρ = absB rr`, and `hstep` stated *per binding*, conditioned on the binding being at
offset `0` (`ComboReassignFacts`: that binding's whitelist is closed under the write map and the model
image of a reassigned path is the model's write application — no model assignment, no pair list, no
`Covers`/`Indexed`/`WF` in it), which is
what `BuildTransitionsStepFactsSpecs` §5–§6 turn into `ComboStepFactsOf` at both use sites. -/

theorem productFill_of_enumeration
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
       (AutomataBuilder.BuildTransitionsConsistencySpecs.TapesCovered
          (all_tape_nos.val.map (fun u => u.val)) P._terms.val) →
       (AutomataBuilder.BuildTransitionsConsistencySpecs.TermsConsistent P._terms.val) →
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
       AutomataBuilder.CompileTapesFold.ProductFill (absR rr) (all_tape_nos.val.map (fun u => u.val)) products (enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries))
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes) tg)  := by
  obtain ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop0, hvm, hloop1, hb,
    hiter2v, hloop2, hcp, hiter3, hiter3v, hloop3, hget, hcond⟩ :=
    AutomataBuilder.BuildTransitionsProductSpecs.build_transitions_for_product_prelude
      all_tape_nos asts overlaps rr pre pwm rep P writes ast f g hf hast h
  refine ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop3, ?_⟩
  intro hvalid hglen hprod hlen2 hnodup hremapOut hrev huniq horig hcovered
    hconf hrm hrw hwf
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
  -- and `U32.max < Usize.max`, so the remap phase's own size check implies the loop's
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
  -- the whitelist's consistency is a theorem (`hcons_of_prelude`), not a hypothesis: its inputs
  -- are the prelude's own call equations plus the three facts about the product
  have hcons : ∀ ch : Std.I64 × MTSM → List MState,
      (∀ p ∈ (wmb (back vm)).entries, ch p ∈ wlOf overlaps ast all_tape_nos p) →
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes).terms.all
        (fun t => decide
          (lookupPath tapes (mkPath ((wmb (back vm)).entries) ch t.offset) t.tape
            = t.state)) = true := by
    refine AutomataBuilder.BuildTransitionsConsistencySpecs.hcons_of_prelude
      (P := AutomataBuilder.CompileTapesBridge.toMProduct P writes) (tapes := tapes)
      (all_tape_nos := all_tape_nos) (overlaps := overlaps) (ast := ast) (asts := asts)
      (ts := P._terms.val) (m1 := m1) (vmut := vmut) (wmb := wmb) (vm := vm)
      (back := back) (l0 := (wmb (back vm)).entries)
      (AutomataBuilder.CompileTapesBridge.toMProduct_terms P writes)
      (AutomataBuilder.ComboPreludeSpecs.loop0_contents hloop0) hvm hloop1 rfl rfl
      hcovered hconf ?_
    rw [AutomataBuilder.TransitionProductKeys.foldl_insertAt_keys_nil]
    exact AutomataBuilder.SingleTapeCompilation.nodup_eraseDups _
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
          iteratedPairs tapes products
            (enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries)) ∧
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
        (products := products) (asg := enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries))
        (P := AutomataBuilder.CompileTapesBridge.toMProduct P writes)
        (l := sc.val) (seqs := pvc.val.map (fun x => x.val))
        (l0 := (wmb (back vm)).entries) hidx hf hvalid hH hV hseqs hcombos' hkeys hPprod
        (enumSound_enumAsg hcons) hwr hzero hwf hstep ts hts
    exact ⟨a, hpa, hden,
      AutomataBuilder.BuildTransitionsProductSpecs.comboStepFacts_of_iteratedPairs hfacts hpa⟩
  have hcomplete' : ∀ a : Pos → StatePath,
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
        iteratedPairs tapes products
          (enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries)) →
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
        (products := products) (asg := enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries))
        (P := AutomataBuilder.CompileTapesBridge.toMProduct P writes)
        (l := sc.val) (l0 := (wmb (back vm)).entries)
        hidx hf hvalid hH hV hkeys (enumComplete_enumAsg hkeys) hwr hzero hwf hstep a hpa
    exact ⟨cp, h1, h2, fun ts hts hval =>
      AutomataBuilder.BuildTransitionsProductSpecs.comboStepFacts_of_iteratedPairs
        (h3 ts hts hval) hpa⟩
  have hcorr : AutomataBuilder.CompileTapesCombos.ComboRulesMatch rr rep pw (absR rr) tapes
      products (enumAsg overlaps ast all_tape_nos ((wmb (back vm)).entries))
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes) sc.val :=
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

Nothing is left of the enumeration: `hcons` is *proved* in §4.  Its content was: for every choice
of one whitelisted code path per binding, and every product term `t`, the path of the binding at
`t.offset` reads `t.state` at tape `t.tape` — i.e., unwound through `mkPath_at_mem`/`pathOfList`,

    ∀ p ∈ l0, ∀ sp ∈ wlOf p, ∀ t ∈ P.terms, t.offset = p.1.val →
      lookupPath tapes (pathOfList sp) t.tape = t.state,

a statement about `MultiTapeStatesMap`'s *contents*, in two parts (both discharged in
`BuildTransitionsConsistencySpecs`):

1. **the states map holds only the product's states**: `cellStates p.2 tn`'s members are the states
   of `P`'s terms with that `(offset, tape)` — `loop0` only inserts `P`'s own terms
   (`build_transitions_for_product_loop0`'s insert-only dspec, `TransitionProductKeys`), and
   `loop1`'s merge (`values_mut` + the overlap whitelist) must add none other at that offset;
2. **reading the path**: `genList`'s walks put the map's state for tape `tn` in the `tn`-th
   component (`GenListPaths.GenPathFrom.cons_iff`), and `pathOfList` keeps that order, so
   `lookupPath tapes (pathOfList sp) tn` is that state provided `tapes = all_tape_nos.val`
   (`GenListPaths.genList_tape_no_val_eq`, `SingleTapeCompilation.lookupPath_encodePath`).

Neither part is structural, and neither is about the enumeration: they are about the *analysis'*
output at one offset, and the price of proving them is the two inputs `hcons_of_prelude` takes
besides the prelude's own call equations — `TapesCovered` (every term's tape is enumerated, so
`lookupPath` does not fall off the path) and `TermsConsistent` (a product does not demand two
states at one `(offset, tape)`).  (The tape order is not an input: session 96 *substituted*
`all_tape_nos.val.map (fun u => u.val)` for the parameter `tapes`, see the session 96 note below.)

The rest of the residue list is that of `BuildTransitionsDenotationSpecs` §5, with `hstep` stated
in the *named* form of `BuildTransitionsStepFactsSpecs` §7 (`ReassignedRemapOk` and
`tapes.Nodup` since session 97 — it was `AllowedClosed overlaps ast pw`, which is false on
compiling automata; sessions 87–89 stated the `Nodup` half as `WritesWhitelisted p.2 pw`, which is
not a fact at a rewriting transition, see `BuildTransitionsStepFactsSpecs.ComboOutputRemap` and
`summaries/claim2_denotation.md` §17):
`EnumSound`, `EnumComplete`, `RemapTermsBounded`, `MatchingWritesCovered`, `ComboWellFormed`,
and the four `usize` bounds.  (Session 98: the per-combo writes hypothesis is stated about the
trie's *contents* — `ComboStepTotalSpecs.MatchingWritesCovered` — and `WritesOk`, the value the
merge step returns, is *derived* from it by
`ComboStepTotalSpecs.writesOk_of_matchingWritesCovered`; see `BuildTransitionsDenotationSpecs`
§5's session 98 note.)

Session 94: the fourth named fact, `hout` (`ComboOutputRemap`, the code's own output-path step at
the bindings at offset `0`), is **no longer a hypothesis** either — it is derived inside, by
`BuildTransitionsStepFactsSpecs.comboOutputRemap_of_remap` (session 97; sessions 94–96 used
`comboOutputRemap_of_phase`), from the code's `remap` equation on the reassigned path plus the two
calls the code makes for `asts` and `rr` (`WhitelistContentSpecs` §11,
`BuildTransitionsConsistencySpecs.hsub_of_prelude`).
What the statement carries *instead* are their inputs: the phase's call equation for `asts`
(`hphase`), the remap's (`hrr`) — the new remap carries its tape numbers, which is
`RemapInvariants.new_tape_nos` since `Vec::from` was modelled (session 97; it was `hinit` up to
session 96) — the write map's provenance `ProductStatesNe pwm`, the
non-emptiness `htns` and the `u32` counter bound `hgbound` (the iterator step `hnext` was on this
list until session 96, when it became a theorem — `WhitelistContentSpecs.indexMapIterNextSpec`)
(`hglens`, the *same* `genList` at `Usize.max`, is its consequence — session 95 below).
`AllowedClosed` (the old route's `ha`) is **not** on the list any more: session 97 replaced it by
`ReassignedRemapOk` — the code's own `remap` equation on the reassigned path — because
`AllowedClosed` is false on compiling automata (`claim2_overlap_closed_finding.md` s53,
`claim2_pair_closed_refutation.md` s78).  `WriteTableAgrees … p.2` is *not* on the list: the
prelude pins `pw` as `ProductWritesMap::get pwm P`, and the agreement is derived from the trie's
provenance `hrev` / `huniq` / `horig` (`hrev` plus `WriteTableAgreesStateEqMapSpecs` §3, session
89) — the theorem *states* those three instead.

Session 95: five more hypotheses left the statement — four bounds and one pair of
`HaltB`/`VoidB` facts.

* `hglens` (`|genList asts overlaps ast all_tape_nos.val []| ≤ Usize.max`) is a consequence of
  `hgbound`: `|genList| + 2 ≤ U32.max`, and `U32.max < Usize.max` (`scalar_tac`).  The phase's
  *counter* bound is the stronger one, so carrying both was redundant.
* `hcap` (`|sc| ≤ Usize.max`, the cartesian product's own size) is `hprod` at the list's own
  length: `hcombos` says `sc` *is* `combinations (pvc.val.map val)`, so `|sc|` is that list's
  length, and `hprod`'s `take k` at `k = |pvc|` is `take n n = n`.
* `hlen` (`|l0.map entryTerms| ≤ Usize.max`, i.e. the number of bindings) is `hlen2`'s
  consequence: `loop2` pushes exactly one combo per binding
  (`BuildTransitionsLoop2Specs.loop2_length_eq` — the *converse* of the loop's capacity
  hypothesis, read off the loop's own equation through `Vec_push_eq_of_ok`), so
  `|pvc| = |l0|`, and `|pvc| + 1 ≤ Usize.max`.
* the per-binding `HaltB`/`VoidB` facts are the *`asts`-level* ones — `remapFacts_of_remap_states`
  §11's second and third conjuncts — transported along `GenListSubSpecs.mem_genList_mono`
  (`genList` is monotone in the states map: `allowed` reads the prefix and the overlap analysis,
  never the map) through the sub-whitelist `hsub`.  They had stayed hypotheses only because the
  producer states them at the phase's map, not at the bindings'.

So the statement carries `hglen` (`|genList p.2|`), `hlen2` (the combo list's own length),
`hprod` (the product at every prefix) and `hgbound` of the sizes — `hglen` being the only one that
does *not* follow from the others (a pointwise larger map enumerates *more* paths, but `genList` is
a `flatMap` over plain lists, so a length comparison needs `cellStates`-`Nodup`, which nothing in
the tree has) — and of the whitelist facts only `hvalid`, the caller's identification of `f` with
the code's own id function (not a consequence of `remapFacts`' `∃ u, remapRes r v = .Ok u`).

Session 96: two more hypotheses left the statement, and neither needed a new proof.

* `hnext` (`IndexMapIterNextSpec`, "`Iter::next` hands out the map's bindings in order") was
  carried as a residue since session 79 on the belief, written in `WhitelistContentSpecs`' header,
  that `FunsExternal.lean` keeps that `next` as an `axiom`.  It does not — session 39 *modelled*
  the adaptors (`Iter` is its remaining binding list), so `next` is a `match` on `it.entries` and
  the statement is two `cases` and `rfl`
  (`WhitelistContentSpecs.indexMapIterNextSpec`).
* `htapes` (`tapes = all_tape_nos.val.map (fun u => u.val)`) was never an input: `tapes` is a
  *parameter* of the statement with no other occurrence than this equation, so the parameter is
  gone and the term is substituted for it in the conclusion (the proof re-introduces it as a
  `let` for readability).  `TapeOrder` is a model type (`List Nat`) and the slice's contents are
  `Nat`s, so the substitution is definitional — no cast, no hypothesis.
* `htrie` (`LoadProductsTotal pre`, the trie's load) is a **theorem, unconditionally** — no
  hypothesis takes its place.  `LoadProductsTotalSpecs` §1–§7 prove the recursion total by strong
  induction on `group_path.val.length` (the same shape as
  `InsertProductTotalSpecs._insert_group_path_total`), since every recursive call is on the path's
  tail; the two loops of the load need nothing (`indexmap`'s iterators are modelled, so each step
  is a head/tail of a list).  The only thing that had been missing was the model: `Arc::deref` was
  an `axiom : Arc T → Result T`, and it is now modelled as `ok a.val` (like its neighbours
  `Arc::new`/`Arc::make_mut`), so the descent into a child trie is total by `rfl`.  The endpoints'
  own axiom set shrinks with it (`alloc.sync.Arc…deref` is a definition now — the first time a
  session removed a name from that list).

Session 97: two more hypotheses leave the statement.

* `htot` (`ComboStepTotal`) is `ComboStepTotalSpecs.comboStepTotal`, unconditionally — the module
  already peeled the whole branch tree of `_transition_for_combo`; its statement carried the trie's
  load as an implication, which session 96 made a theorem, so nothing had to be proved here.
* `hinit` ("the `new` remap carries the tape numbers it was built with") is
  `RemapInvariants.new_tape_nos`, because `Vec::from` is modelled (session 97) instead of being
  `FunsExternal`'s axiom: `new`'s `tape_nos` field is the input slice itself.  The endpoints also
  lose `alloc.vec.Vec…from` from their axiom set with it.
* `hallowed` (`AllowedClosed overlaps ast pw`) is **replaced** by the honest statement, not
  proved: it is false on compiling automata (s53/s78), so the derivation of `hout` from it made
  the theorem vacuous there.  The statement now carries `ReassignedRemapOk rr pw all_tape_nos
  overlaps ast p` at the bindings at offset `0` — the code's own `remap` equation on the
  write-reassigned path (`multi_tape_builder.rs:1869`'s `?`) — and
  `BuildTransitionsStepFactsSpecs.comboOutputRemap_of_remap` recovers `hout` from it with the
  `HaltB`/`VoidB` halves proved.  Same count (23), honest statement.
-/

end AutomataBuilder.BuildTransitionsEnumerationSpecs

