/-
The cartesian product, read one offset at a time: **which combos `specific_combos` holds**,
in the enumeration's coordinates.

`cartesian_product_eq` (`CompileTapesCombos` §3) gives the combos as `combinations` of the
per-offset term lists; `build_transitions_for_product_loop2_spec` gives those lists as
`l.map entryTerms`, one list per binding `p` of the offset → states map; `EntryTermsValueSpecs`
gives `entryTerms` in closed form, one `mkTerm p.1 (g sp)` per whitelisted state path `sp`.

This module states the two directions of that reading, in the form `emitsRuleOf_of_shape`
(`CompileTapesComboMatch` §4d) consumes them:

* **soundness** (`exists_comboPairs_of_mem_combinations`): a combo
  of the product is `ComboTerms ps` for some `ps : List (Std.I64 × Std.U32)` of one
  `(offset, id)` pair per offset binding, where the id is the remap id `g` of a whitelisted state
  path of that binding and the offsets are the bindings' own, in order
  (`comboPairs_offsets`) — i.e. exactly `hps`'s offset side once `loop0`'s keys are known, and one
  witness path per offset for `hqwf`/`htest`;
* **completeness** (`forall₂_comboTerms_of_comboPairs`, `mem_combinations_comboTerms`): every such
  choice of one path per binding is a combo of the product;
* **the per-combo side conditions**, in both of §4d's forms: `hqwf_of_comboPairs` (through
  `rev_lookup`) and `hqwf_remap_of_comboPairs` (§4d′, the forward `remap` equation `loop2`
  computes), plus `hps_idOf_of_comboPairs` for `hps`'s id side.

Both are pure list bookkeeping (`List.Forall₂` against `mem_combinations`); the *content* — that
the choices are the product's whitelisted paths and that `g` is `idOf ρ` of the path an
assignment `a` puts there — is residue 2/3, and is what the hypotheses below keep explicit.
-/
import AutomataBuilder.CompileTapesComboMatch
import AutomataBuilder.EntryTermsValueSpecs
import AutomataBuilder.RemapCodeGlue
import AutomataBuilder.GenListPaths

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.BuildTransitionsLoop2Specs (eqL entryTerms MTSSet MTSM)
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)
open AutomataBuilder.RemapPositionStatePathsSpecs (mkTerm termEqB)
open AutomataBuilder.CompileTapesComboMatch (ComboTerms)
open AutomataBuilder.SingleTapeCompilation (offsetsOf revLookup idOf Remap StatePath Pos)
open AutomataBuilder.RemapAbstraction (Indexed pathOfVec)
open AutomataBuilder.RemapCodeGlue (RemapLinked remap_absRemap_of_remapRes
  revLookup_absRemap_of_remapRes remapRes_inj_of_pathOfVec)
open AutomataBuilder.EntryTermsValueSpecs (insertAll_mem_iff eqL_iff)

namespace AutomataBuilder.CompileTapesEnumeration

abbrev MState := automata.terms_multitape.MultiTapeState
abbrev Term := automata.terms.Term
abbrev MProduct := AutomataBuilder.SingleTapeCompilation.MProduct

def ComboPair (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32)
    (p : Std.I64 × MTSM) (q : Std.I64 × Std.U32) : Prop :=
  q.1 = p.1 ∧ ∃ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []), q.2 = g sp

def ComboPairs (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32) :
    List (Std.I64 × MTSM) → List (Std.I64 × Std.U32) → Prop :=
  List.Forall₂ (ComboPair all_tape_nos overlaps ast g)

/-- The pairs carry their bindings' offsets, in order: `ComboPairs`'s offset side is the
binding list's. -/
theorem comboPairs_offsets {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32}
    {l : List (Std.I64 × MTSM)} {ps : List (Std.I64 × Std.U32)}
    (h : ComboPairs all_tape_nos overlaps ast g l ps) :
    ps.map (fun q => q.1.val) = l.map (fun p => p.1.val) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.map_cons, List.map_cons, h1.1, ih]

/-! ## §0 What a choice function on the bindings denotes

A choice `ch` picks one code state path per binding of the offset map; the model assignment it
induces is the path `ch` picks at each binding's offset (and nothing elsewhere).  These five items
are the definition and its two reading lemmas.  They live here, before the denotation module,
because the *step's* residue (`BuildTransitionsStepFactsSpecs`) speaks of `mkPath` and must be
importable by the module that states the denotation (`BuildTransitionsDenotationSpecs`). -/

/-- A code state path (`List MultiTapeState`, in tape order) as the model's `StatePath`. -/
def pathOfList (l : List MState) : StatePath := l.map (fun s => s.tape_cell_state.val)

/-- `pathOfVec` is `pathOfList` on the contents. -/
theorem pathOfVec_eq (v : alloc.vec.Vec MState) :
    AutomataBuilder.RemapAbstraction.pathOfVec v = pathOfList v.val := rfl

/-- **The model assignment a choice function on the offset map's bindings induces**: at the offset
of a binding, the model path of the code path the choice picks there (and `[]` elsewhere).
Defined by recursion (not `find?`) so that its value at a binding's offset is `mkPath_at_mem`. -/
noncomputable def mkPath :
    List (Std.I64 × MTSM) → (Std.I64 × MTSM → List MState) → Pos → StatePath
  | [], _ => fun _ => []
  | p :: rest, ch => fun o => if o = p.1.val then pathOfList (ch p) else mkPath rest ch o

/-- The defining equation of `mkPath`. -/
theorem mkPath_cons (p : Std.I64 × MTSM) (rest : List (Std.I64 × MTSM))
    (ch : Std.I64 × MTSM → List MState) (o : Pos) :
    mkPath (p :: rest) ch o =
      if o = p.1.val then pathOfList (ch p) else mkPath rest ch o := rfl

/-- **`mkPath` reads a binding's choice at that binding's offset.** -/
theorem mkPath_at_mem :
    ∀ (l0 : List (Std.I64 × MTSM)) (ch : Std.I64 × MTSM → List MState),
      (l0.map (fun p => p.1.val)).Nodup →
        ∀ p ∈ l0, mkPath l0 ch p.1.val = pathOfList (ch p)
  | [], _, _, p, hp => absurd hp (by simp)
  | p0 :: rest, ch, hnd, p, hp => by
    rw [List.map_cons] at hnd
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    rw [mkPath_cons]
    rcases List.mem_cons.mp hp with hpe | hp'
    · subst hpe
      rw [if_pos rfl]
    · have hne : p.1.val ≠ p0.1.val := by
        intro he
        exact hnot (List.mem_map.mpr ⟨p, hp', he⟩)
      rw [if_neg hne]
      exact mkPath_at_mem rest ch hrest p hp'

/-! ## §1 The fold's terms include every path's term

`entryTerms` may drop a path's term (a duplicate), but never a path: the fold only appends, and
what it appends is a `mkTerm` image.  `mem_entryTerms` is the entry-level form used below, and it
is what makes the *completeness* direction free of side conditions. -/

/-- **The offset side of `hps`**: if the offset map's bindings are `offsetsOf P` (which is
`TransitionProductKeys.keys_eq_offsetsOf` for `loop0`), a combo's pairs carry exactly
`offsetsOf P` as their offsets, in order. -/
theorem comboPairs_offsets_eq_offsetsOf {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l : List (Std.I64 × MTSM)}
    {ps : List (Std.I64 × Std.U32)} {P : MProduct}
    (h : ComboPairs all_tape_nos overlaps ast g l ps)
    (hkeys : offsetsOf P = l.map (fun p => p.1.val)) :
    ps.map (fun q => q.1.val) = offsetsOf P := by
  rw [comboPairs_offsets h, hkeys]

/-- **A choice function's image *is* a `ComboPairs`.**  The converse of
`exists_choice_of_comboPairs`'s second conjunct: `l.map (fun p => (p.1, g (ch p)))` is a pair list
whenever `ch` lands in each binding's whitelist.  This is what lets a caller that *has* the choice
(not just a pair list) supply `hstep`'s `ComboPairs` premise. -/
theorem comboPairs_map (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MState → Std.U32) :
    ∀ (l : List (Std.I64 × MTSM)) (ch : Std.I64 × MTSM → List MState),
      (∀ p ∈ l, ch p ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) →
      ComboPairs all_tape_nos overlaps ast g l (l.map (fun p => (p.1, g (ch p)))) := by
  intro l
  induction l with
  | nil =>
    intro ch _
    simp [ComboPairs]
  | cons p0 rest ih =>
    intro ch hch
    rw [List.map_cons]
    exact List.Forall₂.cons
      ⟨rfl, ch p0, hch p0 (by simp), rfl⟩
      (ih ch (fun p hp => hch p (List.mem_cons_of_mem p0 hp)))

/-- Each pair comes from a binding of the offset map, carrying the remap id of one of that
binding's whitelisted state paths. -/
theorem comboPairs_exists_binding {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} :
    ∀ (l : List (Std.I64 × MTSM)) (ps : List (Std.I64 × Std.U32)),
      ComboPairs all_tape_nos overlaps ast g l ps →
      ∀ q ∈ ps, ∃ p ∈ l, q.1 = p.1 ∧
        ∃ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []), q.2 = g sp := by
  intro l
  induction l with
  | nil =>
    intro ps h
    cases h with
    | nil => intro q hq; exact absurd hq (by simp)
  | cons p0 l' ih =>
    intro ps h q hq
    cases h with
    | cons h1 hrest =>
      rename_i q0 ps'
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨p0, List.mem_cons_self, h1⟩
      · obtain ⟨p', hp', hq'⟩ := ih ps' hrest q hq'
        exact ⟨p', List.mem_cons_of_mem p0 hp', hq'⟩

/-- The fold keeps everything the accumulator had. -/
theorem mem_addTermsV_acc (pos : Std.I64) (g : List MState → Std.U32) :
    ∀ (acc : List Term) (ps : List (List MState)),
      ∀ y ∈ acc, y ∈ AutomataBuilder.BuildTransitionsLoop2Specs.addTermsV pos g acc ps := by
  intro acc ps
  induction ps generalizing acc with
  | nil => intro y hy; exact hy
  | cons sp rest ih =>
    intro y hy
    rw [AutomataBuilder.BuildTransitionsLoop2Specs.addTermsV]
    by_cases hc : acc.any (fun y => termEqB (mkTerm pos (g sp)) y) = true
    · rw [if_pos hc]; exact ih acc y hy
    · rw [if_neg hc]; exact ih _ y (List.mem_append_left _ hy)

/-- A path of the list contributes a term with its position and state; since every accumulator
element is itself a `mkTerm` image, that term is *literally* in the fold's result or in the
accumulator. -/
theorem mem_addTermsV_of_mem (pos : Std.I64) (g : List MState → Std.U32) :
    ∀ (acc : List Term) (ps : List (List MState)) (sp : List MState),
      (∀ y ∈ acc, ∃ (p : Std.I64) (v : Std.U32), y = mkTerm p v) →
      sp ∈ ps →
      mkTerm pos (g sp) ∈ AutomataBuilder.BuildTransitionsLoop2Specs.addTermsV pos g acc ps ∨
        mkTerm pos (g sp) ∈ acc := by
  intro acc ps
  induction ps generalizing acc with
  | nil => intro sp _ hsp; exact absurd hsp (by simp)
  | cons sp0 rest ih =>
    intro sp hacc hsp
    rw [AutomataBuilder.BuildTransitionsLoop2Specs.addTermsV]
    rcases List.mem_cons.mp hsp with hsp0 | hsp'
    · subst hsp0
      by_cases hc : acc.any (fun y => termEqB (mkTerm pos (g sp)) y) = true
      · rw [if_pos hc]
        obtain ⟨y, hy, hb⟩ := List.any_eq_true.mp hc
        obtain ⟨p, v, rfl⟩ := hacc y hy
        have hps := (AutomataBuilder.EntryTermsValueSpecs.termEqB_mkTerm_true).mp hb
        have hpy : mkTerm p v = mkTerm pos (g sp) := by
          simp only [mkTerm] at hps ⊢
          rw [hps.1, hps.2]
        exact Or.inr (hpy ▸ hy)
      · rw [if_neg hc]
        exact Or.inl (mem_addTermsV_acc pos g _ rest _ (by simp))
    · have hacc' : ∀ y ∈ acc ++ [mkTerm pos (g sp0)], ∃ (p : Std.I64) (v : Std.U32), y = mkTerm p v := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hacc y hy
        · simp only [List.mem_singleton] at hy
          exact ⟨pos, g sp0, hy⟩
      by_cases hc : acc.any (fun y => termEqB (mkTerm pos (g sp0)) y) = true
      · rw [if_pos hc]
        exact ih acc sp hacc hsp'
      · rw [if_neg hc]
        rcases ih (acc ++ [mkTerm pos (g sp0)]) sp hacc' hsp' with h | h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h'' | h''
          · exact Or.inr h''
          · simp only [List.mem_singleton] at h''
            exact Or.inl (mem_addTermsV_acc pos g _ rest _ (by simp [h'']))

/-- A whitelisted state path of a binding contributes its term to that binding's entry list. -/
theorem mem_entryTerms {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {p : Std.I64 × MTSM}
    {sp : List MState}
    (hsp : sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])) :
    mkTerm p.1 (g sp) ∈ entryTerms all_tape_nos overlaps ast g p := by
  unfold entryTerms
  rcases mem_addTermsV_of_mem p.1 g [] _ sp (by simp) hsp with h | h
  · exact h
  · exact absurd h (by simp)


/-! ## §1b The id map is injective, from the remap's resolvability

`EntryTermsValueSpecs.entryTerms_eq` and the soundness direction below both ask for

  `∀ sp ∈ ps, ∀ sp' ∈ ps, g sp = g sp' → sp = sp'`,

i.e. that loop2's id function `g` (the remap's id of a state path, as a `U32`) does not identify
two distinct state paths.  Two facts give it:

* **resolvability** (the model's `RemapCovers`, `revLookup ρ (idOf ρ p) = some p`): an id
  determines its path; residue 2 turns `remap r sp = Ok (g sp)` into
  `revLookup ρ (g sp).val = some (f sp)` with `ρ = absRemap r`, and
* **injectivity of the code path → model path map** `f`.  This is *not* free: the model's
  `StatePath` is `List CellState`, while the code's remap is keyed by whole `MultiTapeState`s
  (`tape_no` included), so `RemapAbstraction.pathOfVec` forgets the tape numbers, and two code
  paths with the same cell states but different `tape_no`s would get different ids in the code
  and the same model path.  The enumeration's paths all come from one tape order, which is what
  discharges `hf` — keep it as a hypothesis here rather than assume it.
-/

theorem injective_of_revLookup {ρ : Remap} {α : Type _} {f : α → StatePath} {g : α → Std.U32}
    (hres : ∀ a : α, revLookup ρ (g a).val = some (f a)) (hf : Function.Injective f) :
    ∀ a a' : α, g a = g a' → a = a' := by
  intro a a' h
  have h1 := hres a
  rw [h] at h1
  rw [hres a'] at h1
  exact hf (Option.some.inj h1.symm)

/-- The `Nodup`-indexed form, which is exactly `entryTerms_eq`'s `hinj`. -/
theorem nodup_ids_of_revLookup {ρ : Remap} {α : Type _} {f : α → StatePath} {g : α → Std.U32}
    (hres : ∀ a : α, revLookup ρ (g a).val = some (f a)) (hf : Function.Injective f) :
    ∀ (ps : List α) sp, sp ∈ ps → ∀ sp' ∈ ps, g sp = g sp' → sp = sp' :=
  fun _ sp _ sp' _ h => injective_of_revLookup hres hf sp sp' h

/-! ## §2 Soundness: a combo of the product is one path per offset binding

The entry lists are `entryTerms` in closed form (`EntryTermsValueSpecs.entryTerms_eq`, under the
two side conditions the enumeration inherits: the path list is `Nodup`, the id is injective), so
each item of a combo is `mkTerm p.1 (g sp)` for a whitelisted path `sp` of its binding. -/

theorem entryTerms_closed {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {p : Std.I64 × MTSM}
    (hnd : (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp') :
    entryTerms all_tape_nos overlaps ast g p =
      (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).map
        (fun sp => mkTerm p.1 (g sp)) :=
  AutomataBuilder.EntryTermsValueSpecs.entryTerms_eq all_tape_nos overlaps ast g p hnd hinj

theorem exists_comboPairs_of_mem_entryTerms {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {p : Std.I64 × MTSM} {i : Term}
    (hnd : (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp')
    (hi : i ∈ entryTerms all_tape_nos overlaps ast g p) :
    ∃ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      i = mkTerm p.1 (g sp) := by
  rw [entryTerms_closed hnd hinj] at hi
  obtain ⟨sp, hsp, hval⟩ := List.mem_map.mp hi
  exact ⟨sp, hsp, hval.symm⟩

theorem exists_comboPairs_of_forall₂_aux {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} :
    ∀ (l : List (Std.I64 × MTSM)) (c : List Term),
      (∀ p ∈ l, (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup) →
      (∀ p ∈ l, ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
          g sp = g sp' → sp = sp') →
      List.Forall₂ (fun i s => i ∈ s) c (l.map (entryTerms all_tape_nos overlaps ast g)) →
      ∃ ps : List (Std.I64 × Std.U32),
        c = ComboTerms ps ∧ ComboPairs all_tape_nos overlaps ast g l ps := by
  intro l
  induction l with
  | nil =>
    intro c _ _ h
    have hnil : c = [] := by
      cases h with
      | nil => rfl
    refine ⟨[], ?_, List.Forall₂.nil⟩
    rw [hnil]
    rfl
  | cons p0 l' ih =>
    intro c hnd hinj h
    rw [List.map_cons] at h
    cases h with
    | cons hi hrest =>
      rename_i i c'
      obtain ⟨sp, hsp, hval⟩ :=
        exists_comboPairs_of_mem_entryTerms (p := p0) (hnd p0 (by simp))
          (fun sp hsp sp' hsp' he => hinj p0 (by simp) sp hsp sp' hsp' he) hi
      obtain ⟨ps, hc, hpairs⟩ :=
        ih c' (fun p hp => hnd p (List.mem_cons_of_mem p0 hp))
          (fun p hp sp hsp sp' hsp' he =>
            hinj p (List.mem_cons_of_mem p0 hp) sp hsp sp' hsp' he) hrest
      refine ⟨(p0.1, g sp) :: ps, ?_, List.Forall₂.cons ?_ hpairs⟩
      · rw [hc, hval]
        rfl
      · exact ⟨rfl, sp, hsp, rfl⟩

/-- **Soundness, from the product**: a combo of `combinations` of the per-offset term lists is
`ComboTerms` of one `(offset, id)` pair per offset binding, each id being the remap id of a
whitelisted state path of that binding. -/
theorem exists_comboPairs_of_mem_combinations {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l : List (Std.I64 × MTSM)} {c : List Term}
    (hnd : ∀ p ∈ l, (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val [])).Nodup)
    (hinj : ∀ p ∈ l, ∀ sp ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ sp' ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g sp = g sp' → sp = sp')
    (hc : c ∈ combinations (l.map (entryTerms all_tape_nos overlaps ast g))) :
    ∃ ps : List (Std.I64 × Std.U32),
      c = ComboTerms ps ∧ ComboPairs all_tape_nos overlaps ast g l ps :=
  exists_comboPairs_of_forall₂_aux l c hnd hinj (mem_combinations.mp hc)

/-! ## §2b The entry side conditions, from the remap itself

`build_transitions_for_product_loop2`'s own hypothesis is that `remap` *succeeds* on every
whitelisted state path (`hvalid`, `remap r (Vec.deref sp) = ok (Ok (f sp))` — the compiler turns a
failure into `remap_failure` and the caller's `ProductFill` is stated under `failure = none`).
`RemapCodeGlue` turns that into the two side conditions the soundness direction above needs:
`hinj` (`g` injective, §1b's hypothesis) and the closed form of `entryTerms`.  Nothing here is
specific to the enumeration: this is the "the remap is a function of the path" fact.

The one thing the remap does **not** give is `pathOfVec`'s injectivity (`RemapCodeGlue` §5), since
the model path forgets `tape_no`; `hpv` is that obligation, and the enumeration's paths (one tape
order) are what will discharge it. -/

/-- `remap`'s value form as `loop2` needs it (`ComboLeafSpecs.remap_eq`, read backwards). -/
theorem remapRes_of_remap {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState} {i : Std.U32}
    (h : automata.multi_tape_builder.MultiTapeStatePathRemap.remap r
        (alloc.vec.Vec.deref sp) = Result.ok (core.result.Result.Ok i)) :
    AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok i := by
  rw [AutomataBuilder.ComboLeafSpecs.remap_eq] at h
  simpa using h

/-- **`g` is injective on an entry's whitelisted state paths**, from `loop2`'s own `hvalid` (the
remap succeeds on every path of the entry's set), `Indexed`, and the halt/void exclusions.

The hypotheses are exactly `build_transitions_for_product_loop2_spec`'s (`hvalid` there is stated
over the entry's `BTreeSet` contents as `Vec`s), so this is the form a caller has to hand.  Note
what is *not* a hypothesis: `pathOfVec`'s injectivity.  The model path forgets `tape_no`
(`RemapCodeGlue`), so it had to be assumed in `RemapCodeGlue.remapRes_inj_of_pathOfVec` — but a
binding's paths all come from one `genList` call, whose paths have the tape numbers `tns` in order
(`GenListPaths.genList_cellStates_inj`), so here it is proved.

A statement over the *contents* (`∀ x ∈ insertAll eqL [] …, g x = g y → x = y`) follows by taking
the `Vec` witnesses of `x` and `y`: `insertAll_eqV_map` says the content list is the set's `val`s. -/
theorem hinj_of_remapRes {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec automata.terms_multitape.MultiTapeState → Std.U32}
    {g : List MState → Std.U32}
    (hidx : Indexed r)
    (hfg : ∀ sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState, f sp = g sp.val)
    (hvalid : ∀ p ∈ l,
      ∀ sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState,
        sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
        automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp)
          = Result.ok (core.result.Result.Ok (f sp)))
    (hH : ∀ p ∈ l, ∀ sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : ∀ p ∈ l, ∀ sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false) :
    ∀ p ∈ l, ∀ sp : alloc.vec.Vec automata.terms_multitape.MultiTapeState,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      ∀ sp' : alloc.vec.Vec automata.terms_multitape.MultiTapeState,
        sp'.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
        g sp.val = g sp'.val → sp.val = sp'.val := by
  intro p hp sp hsp sp' hsp' hz
  have h1 : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp) = .Ok (f sp) :=
    remapRes_of_remap (hvalid p hp sp hsp)
  have h2 : AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp') = .Ok (f sp') :=
    remapRes_of_remap (hvalid p hp sp' hsp')
  have hval : (f sp).val = (f sp').val := by
    have h3 : f sp = g sp.val := hfg sp
    have h4 : f sp' = g sp'.val := hfg sp'
    rw [h3, h4, hz]
  have hff : f sp = f sp' := Aeneas.Std.UScalar.val_eq_imp _ _ hval
  rw [hff] at h1
  -- the model paths agree
  have hpath : pathOfVec sp = pathOfVec sp' := by
    have e1 := revLookup_absRemap_of_remapRes hidx (hH p hp sp hsp) (hV p hp sp hsp) h1
    have e2 := revLookup_absRemap_of_remapRes hidx (hH p hp sp' hsp') (hV p hp sp' hsp') h2
    rw [e2] at e1
    exact (Option.some.inj e1).symm
  -- and the tape order turns that into equality of the code paths
  have hgr : sp.val ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ sp.val).mp hsp with h | h
    · exact absurd h (by simp)
    · exact h
  have hgr' : sp'.val ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ sp'.val).mp hsp' with h | h
    · exact absurd h (by simp)
    · exact h
  have hveq : sp.val = sp'.val :=
    AutomataBuilder.GenListPaths.genList_cellStates_inj p.2 overlaps ast all_tape_nos.val
      hgr hgr' hpath
  rw [hveq]

/-- A content-level path as the `Vec` the code would carry (`val` is the content list). -/
theorem exists_vec_of_mem_genList {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {p : Std.I64 × MTSM} {sp : List MState}
    (hsp : sp ∈ genList p.2 overlaps ast all_tape_nos.val []) :
    ∃ v : alloc.vec.Vec MState, v.val = sp := by
  have hlen : sp.length ≤ Std.Usize.max := by
    rw [AutomataBuilder.GenListPaths.genList_length_eq p.2 overlaps ast all_tape_nos.val [] hsp]
    simp only [List.length_nil, Nat.zero_add]
    exact Slice.length_ineq all_tape_nos
  exact ⟨alloc.vec.Vec.from sp hlen, alloc.vec.Vec.from_val sp hlen⟩

/-- **`hinj` in the form `entryTerms_eq` takes it** (over the entry's *contents*): the same
injectivity as `hinj_of_remapRes`, transported along `alloc.vec.Vec.from`. -/
theorem hinj_mem_of_remapRes {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    (hidx : Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false) :
    ∀ p ∈ l, ∀ x ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
      ∀ y ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []),
        g x = g y → x = y := by
  intro p hp x hx y hy hz
  have hx' : x ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ x).mp hx with h | h
    · exact absurd h (by simp)
    · exact h
  have hy' : y ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ y).mp hy with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨vx, hvx⟩ := exists_vec_of_mem_genList (p := p) hx'
  obtain ⟨vy, hvy⟩ := exists_vec_of_mem_genList (p := p) hy'
  have hmemx : vx.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hvx]; exact hx
  have hmemy : vy.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hvy]; exact hy
  have hzf : f vx = f vy := by
    rw [hfg vx, hfg vy, hvx, hvy]
    exact hz
  have hvv := hinj_of_remapRes hidx hfg hvalid hH hV p hp vx hmemx vy hmemy
    (by rw [← hfg vx, ← hfg vy]; exact hzf)
  rw [← hvx, ← hvy]
  exact hvv

/-! ## §2c `hqwf`: the code's `rev_lookup` succeeds on every id of a combo

`emitsRuleOf_of_shape`'s `hqwf` asks, for each `(offset, id)` pair of the combo, that
`rev_lookup` of the id finds *some* state path.  The pair's id is `g` of a whitelisted path
(`comboPairs_exists_binding`); `RemapCodeGlue.revLookupRes_exists` turns the remap's success on
that path into the lookup's success.  The only plumbing is turning the pair's id — a function of
the path's *contents* — into a statement about the `Vec` the code sees, which is what
`alloc.vec.Vec.from` is for. -/

/-- The `Vec` carrying a content-level path, with the remap's id of it: the plumbing both
per-pair remap facts below need. -/
theorem exists_vec_remapRes {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {p : Std.I64 × MTSM} {sp : List MState}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    (hsp : sp ∈ genList p.2 overlaps ast all_tape_nos.val [])
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v))) :
    ∃ v : alloc.vec.Vec MState, v.val = sp ∧
      AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref v) = .Ok (g sp) := by
  obtain ⟨v, hv⟩ := exists_vec_of_mem_genList (p := p) hsp
  refine ⟨v, hv, ?_⟩
  have hmem : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]
    exact (insertAll_mem_iff eqL eqL_iff [] _ sp).mpr (Or.inr hsp)
  rw [remapRes_of_remap (hvalid v hmem), hfg v, hv]

/-- **`hqwf` of `emitsRuleOf_of_shape`, from the enumeration**: every id of a combo resolves in the
code's reverse map. -/
theorem hqwf_of_comboPairs {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {ps : List (Std.I64 × Std.U32)}
    (hlink : RemapLinked r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hpairs : ComboPairs all_tape_nos overlaps ast g l ps) :
    ∀ q ∈ ps, ∃ sp' : alloc.vec.Vec MState,
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q.2 = .Ok (some sp') := by
  intro q hq
  obtain ⟨p, hp, -, sp, hsp, hqg⟩ := comboPairs_exists_binding l ps hpairs q hq
  have hgr : sp ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ sp).mp hsp with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv, hremap⟩ :=
    exists_vec_remapRes (p := p) hgr hfg (fun v hv' => hvalid p hp v hv')
  have hmem : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]
    exact hsp
  rw [← hqg] at hremap
  exact AutomataBuilder.RemapCodeGlue.revLookupRes_exists hlink
    (hH p hp v hmem) (hV p hp v hmem) hremap

/-- **The `hqwf` of `CompileTapesComboMatch` §4d′ (`emitsRuleOf_of_shape_remap`), from the
enumeration**: every id of a combo is the id of a whitelisted *normal* path, i.e. the forward
`remap` equation that `loop2` actually computes holds of the path witness.

This is §4d′'s form of `hqwf_of_comboPairs` below: no `rev_lookup` anywhere, so it is the lemma
the per-combo instance has to instantiate.  `HaltB`/`VoidB` come from the entry sets, as in
`hqwf_of_comboPairs`; §4d′ asks for them explicitly because a halt path's id is `HALT_STATE` and
such a combo is `app_eq_halt`'s branch. -/
theorem hqwf_remap_of_comboPairs {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {ps : List (Std.I64 × Std.U32)}
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hpairs : ComboPairs all_tape_nos overlaps ast g l ps) :
    ∀ q ∈ ps, ∃ sp' : alloc.vec.Vec MState,
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp') = false ∧
        AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp') = false ∧
        AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref sp') = .Ok q.2 := by
  intro q hq
  obtain ⟨p, hp, -, sp, hsp, hqg⟩ := comboPairs_exists_binding l ps hpairs q hq
  have hgr : sp ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ sp).mp hsp with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv, hremap⟩ :=
    exists_vec_remapRes (p := p) hgr hfg (fun v hv' => hvalid p hp v hv')
  have hmem : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]; exact hsp
  refine ⟨v, hH p hp v hmem, hV p hp v hmem, ?_⟩
  rw [hremap, hqg]

/-- **`hps`'s id side of `emitsRuleOf_of_shape`, from the enumeration**: the id of a combo's pair
is the model's `idOf` of a state path the enumeration chose for that offset. -/
theorem hps_idOf_of_comboPairs {r : AutomataBuilder.ComboLeafSpecs.Remap}
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {ast : MTSSet} {l : List (Std.I64 × MTSM)}
    {f : alloc.vec.Vec MState → Std.U32} {g : List MState → Std.U32}
    {ps : List (Std.I64 × Std.U32)}
    (hidx : Indexed r)
    (hfg : ∀ v : alloc.vec.Vec MState, f v = g v.val)
    (hvalid : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref v)
        = Result.ok (core.result.Result.Ok (f v)))
    (hH : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref v) = false)
    (hV : ∀ p ∈ l, ∀ v : alloc.vec.Vec MState,
      v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref v) = false)
    (hpairs : ComboPairs all_tape_nos overlaps ast g l ps) :
    ∀ q ∈ ps, ∃ (p : Std.I64 × MTSM) (v : alloc.vec.Vec MState),
      p ∈ l ∧ v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) ∧
      q.2.val = idOf (AutomataBuilder.RemapAbstraction.absRemap r) (pathOfVec v) := by
  intro q hq
  obtain ⟨p, hp, -, sp, hsp, hqg⟩ := comboPairs_exists_binding l ps hpairs q hq
  have hgr : sp ∈ genList p.2 overlaps ast all_tape_nos.val [] := by
    rcases (insertAll_mem_iff eqL eqL_iff [] _ sp).mp hsp with h | h
    · exact absurd h (by simp)
    · exact h
  obtain ⟨v, hv, hremap⟩ :=
    exists_vec_remapRes (p := p) hgr hfg (fun v hv' => hvalid p hp v hv')
  have hmem : v.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) := by
    rw [hv]; exact hsp
  refine ⟨p, v, hp, hmem, ?_⟩
  rw [hqg]
  exact (AutomataBuilder.RemapCodeGlue.idOf_absRemap_of_remapRes hidx
    (hH p hp v hmem) (hV p hp v hmem) hremap).symm

/-! ## §3 Completeness: every choice of one path per binding is a combo of the product

This direction needs no side condition: `entryTerms` may well have deduplicated, but a
whitelisted path's term is in its entry's list either way (`mem_entryTerms`). -/

/-- `ComboTerms` at a cons (definitional). -/
theorem ComboTerms_cons (q : Std.I64 × Std.U32) (ps : List (Std.I64 × Std.U32)) :
    ComboTerms (q :: ps) = mkTerm q.1 q.2 :: ComboTerms ps := rfl

theorem forall₂_comboTerms_of_comboPairs {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} :
    ∀ {l : List (Std.I64 × MTSM)} {ps : List (Std.I64 × Std.U32)},
      ComboPairs all_tape_nos overlaps ast g l ps →
      List.Forall₂ (fun i s => i ∈ s) (ComboTerms ps)
        (l.map (entryTerms all_tape_nos overlaps ast g)) := by
  intro l ps h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h1 _ ih =>
    rw [ComboTerms_cons, List.map_cons]
    refine List.Forall₂.cons ?_ ih
    obtain ⟨hq1, sp, hsp, hq2⟩ := h1
    rw [hq1, hq2]
    exact mem_entryTerms hsp

/-- **Completeness, into the product**: a choice of one whitelisted path per offset binding is a
combo of `combinations` of the per-offset term lists. -/
theorem mem_combinations_comboTerms {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l : List (Std.I64 × MTSM)}
    {ps : List (Std.I64 × Std.U32)}
    (h : ComboPairs all_tape_nos overlaps ast g l ps) :
    ComboTerms ps ∈ combinations (l.map (entryTerms all_tape_nos overlaps ast g)) :=
  mem_combinations.mpr (forall₂_comboTerms_of_comboPairs h)

/-- The combos of the product have as many terms as the offset map has entries. -/
theorem length_comboTerms {all_tape_nos : Slice Std.U16}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet}
    {g : List MState → Std.U32} {l : List (Std.I64 × MTSM)} {c : List Term}
    (hc : c ∈ combinations (l.map (entryTerms all_tape_nos overlaps ast g))) :
    c.length = l.length := by
  rw [combinations_mem_length hc, List.length_map]

end AutomataBuilder.CompileTapesEnumeration
