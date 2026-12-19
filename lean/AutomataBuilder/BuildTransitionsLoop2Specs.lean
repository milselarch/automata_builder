/-
`build_transitions_for_product_loop2`: for every `(position, offset_states_whitelist)` binding of
the offset → states map the loop

1. enumerates the entry's state paths (`build_remap_state_paths`: the value form
   `vals v1 = genList …`),
2. collects them into a `BTreeSet` (this deduplicates them: `insertAll`),
3. remaps every path through the remap (`_remap_position_state_paths`, whose value is the
   parameter `f` here) and pushes the resulting term vector onto the accumulator;
4. on a remap failure it records `remap_failure` and skips every remaining entry.

The spec is stated over the `Vec` *projection* (`fun x => x.val`) because the existing
`build_remap_state_paths` spec pins the enumerated paths only through `vals` (their contents as
`List MTState`), while the accumulator holds `Vec MTState` values. `addTermsV` is `addTerms` on
contents, and `hremap : ∀ sp, f sp = g sp.val` bridges the two (the remap's id is a function of
the path contents, which is how a caller will instantiate it).

This is obligation 2 of claim 2 for the *per-entry* part: with `build_transitions_for_product_loop0`
(offset → state map), `loop1` (whitelist merge) and this loop, the transitions map of the emitted
table is fully specified; `loop3` then only iterates the resulting vectors.

§7 adds the *converse* of the spec's capacity hypothesis: along a run that never set
`remap_failure`, the accumulator has exactly one combo per binding (`loop2_length_aux`,
`loop2_length_eq`), so the offset map's `usize` bound follows from the combo list's and the loop
needs no capacity hypothesis for it.
-/
import AutomataBuilder.RemapPositionStatePathsSpecs
import AutomataBuilder.GetStatesForTapeSpecs
import AutomataBuilder.ResultLaws

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs AutomataBuilder.MapSpecs
open AutomataBuilder.GetStatesForTapeSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs AutomataBuilder.RemapPositionStatePathsSpecs
open AutomataBuilder.VecOrdSpecs AutomataBuilder.IteratorSpecs
open AutomataBuilder.ResultLaws

namespace AutomataBuilder.BuildTransitionsLoop2Specs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTStateVec := alloc.vec.Vec MTState
abbrev Term := automata.terms.Term
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev Remap := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev CTError := automata.multi_tape_builder.CompileTapesError
abbrev ComboVec := alloc.vec.Vec (alloc.vec.Vec Term)
abbrev OffsetIter := alloc.collections.btree.map.Iter Std.I64 MTSM
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev BSet (T : Type _) := alloc.collections.btree.set.BTreeSet T alloc.alloc.Global

/-- Boolean equality on state path *contents*. -/
def eqL (a b : List MTState) : Bool := eqList mtStateBEq a b

/-- Boolean equality on state paths (definitionally `eqL` on the contents). -/
def eqV (a b : MTStateVec) : Bool := eqList mtStateBEq a.val b.val

theorem eqV_apply (a b : MTStateVec) : eqV a b = eqL a.val b.val := rfl

/-! ## §1 Projection lemmas: `setInsertBy`/`insertAll` only look at the contents -/

theorem setInsertBy_map {T U : Type _} (f : T → U) (eqT : T → T → Bool) (eqU : U → U → Bool)
    (h : ∀ a b, eqT a b = eqU (f a) (f b)) (t : T) :
    ∀ l : List T, (setInsertBy eqT t l).2.map f = (setInsertBy eqU (f t) (l.map f)).2 := by
  intro l
  induction l with
  | nil => rfl
  | cons t' rest ih =>
    simp only [setInsertBy, List.map_cons, h t t']
    by_cases hc : eqU (f t) (f t') = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, if_false, List.map_cons, ih]

theorem insertAll_map {T U : Type _} (f : T → U) (eqT : T → T → Bool) (eqU : U → U → Bool)
    (h : ∀ a b, eqT a b = eqU (f a) (f b)) :
    ∀ (acc : List T) (l : List T),
      (insertAll eqT acc l).map f = insertAll eqU (acc.map f) (l.map f) := by
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [insertAll, List.map_cons]
    rw [ih (setInsertBy eqT x acc).2]
    simp only [setInsertBy_map f eqT eqU h x acc]

theorem insertAll_eqV_map (acc : List MTStateVec) (l : List MTStateVec) :
    (insertAll eqV acc l).map (fun x => x.val) =
      insertAll eqL (acc.map (fun x => x.val)) (l.map (fun x => x.val)) :=
  insertAll_map (fun x : MTStateVec => x.val) eqV eqL (fun a b => rfl) acc l

/-! ## §2 `addTerms` on contents -/

/-- `addTerms`, but on path contents. -/
noncomputable def addTermsV (pos : Std.I64) (g : List MTState → Std.U32) :
    List Term → List (List MTState) → List Term
  | acc, [] => acc
  | acc, sp :: sps =>
    addTermsV pos g
      (if acc.any (fun y => termEqB (mkTerm pos (g sp)) y) then acc
       else acc ++ [mkTerm pos (g sp)]) sps

theorem addTerms_eq_addTermsV (pos : Std.I64) (f : MTStateVec → Std.U32)
    (g : List MTState → Std.U32) (hf : ∀ sp, f sp = g sp.val) :
    ∀ (acc : List Term) (l : List MTStateVec),
      addTerms pos f acc l = addTermsV pos g acc (l.map (fun x => x.val)) := by
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [addTerms, addTermsV, List.map_cons, hf x]
    exact ih _

/-! ## §3 Arithmetic -/

theorem setInsertBy_length_le {T : Type _} (eq : T → T → Bool) (t : T) :
    ∀ l : List T, (setInsertBy eq t l).2.length ≤ l.length + 1 := by
  intro l
  induction l with
  | nil => simp [setInsertBy]
  | cons t' rest ih =>
    simp only [setInsertBy]
    split
    · simp
    · simp only [List.length_cons]
      omega

theorem insertAll_length_le {T : Type _} (eq : T → T → Bool) :
    ∀ (acc : List T) (l : List T), (insertAll eq acc l).length ≤ acc.length + l.length := by
  intro acc l
  induction l generalizing acc with
  | nil => simp [insertAll]
  | cons x rest ih =>
    simp only [insertAll]
    have h1 : (setInsertBy eq x acc).2.length ≤ acc.length + 1 := setInsertBy_length_le eq x acc
    have h2 : (insertAll eq (setInsertBy eq x acc).2 rest).length ≤
        (setInsertBy eq x acc).2.length + rest.length := ih (setInsertBy eq x acc).2
    simp only [List.length_cons]
    omega

theorem addTermsV_length_le (pos : Std.I64) (g : List MTState → Std.U32) :
    ∀ (acc : List Term) (l : List (List MTState)),
      (addTermsV pos g acc l).length ≤ acc.length + l.length := by
  intro acc l
  induction l generalizing acc with
  | nil => simp [addTermsV]
  | cons x rest ih =>
    have hstep : ∀ b : List Term,
        (addTermsV pos g b rest).length ≤ b.length + rest.length := fun b => ih b
    have hif : ∀ b : List Term,
        (if b.any (fun y => termEqB (mkTerm pos (g x)) y) then b
         else b ++ [mkTerm pos (g x)]).length ≤ b.length + 1 := by
      intro b
      split <;> simp
    simp only [addTermsV, List.length_cons]
    have := hstep (if acc.any (fun y => termEqB (mkTerm pos (g x)) y) then acc
      else acc ++ [mkTerm pos (g x)])
    have := hif acc
    omega

/-! ## §4 The `collect` step -/

/-- The code's `collect` instance at state paths. -/
abbrev IIV := alloc.vec.into_iter.IntoIter MTStateVec

noncomputable abbrev CollectInst :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
    (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd)

/-- `into_iter` of a `Vec`, as a `dspec` triple: the value has the same `val`. -/
theorem intoIter_spec (v : alloc.vec.Vec MTStateVec) :
    Std.WP.dspec (alloc.vec.IntoIteratorVec.into_iter v) (fun ii : IIV => ii.val = v.val) := by
  rw [show alloc.vec.IntoIteratorVec.into_iter v = Result.ok (⟨v.slice⟩ : IIV) from rfl]
  exact Iff.mpr (Std.WP.dspec_ok (⟨v.slice⟩ : IIV)) rfl

/-- `BTreeSet::from_iter` over a `Vec`'s `IntoIter` (the code's `collect`) is `insertAll` from
the empty set — the *content* form, so the accumulator can keep the actual elements. -/
theorem collect_eq (v : IIV) :
    ∃ s' : BSet MTStateVec,
      core.iter.traits.iterator.Iterator.collect.default
        (core.iter.traits.iterator.IteratorVecIntoIter MTStateVec) CollectInst v = Result.ok s' ∧
      s'.elems = insertAll eqV [] v.val := by
  obtain ⟨s', hs', hcont⟩ := from_iter_aux_vec_content
    (alloc.vec.Vec.Insts.CoreCmpOrd alloc.alloc.Global
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd)
    vec_totalOrd eqV vec_cmpEq v.val v rfl { elems := [] }
  refine ⟨s', ?_, hcont⟩
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    CollectInst,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter]
  simpa using hs'

/-! ## §5 The iterator steps -/

theorem offsetIter_next_nil (iter : OffsetIter) (h : iter.entries = []) :
    ∃ it1 : OffsetIter,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          iter = Result.ok (none, it1) ∧ it1.entries = [] := by
  obtain ⟨es⟩ := iter
  simp only at h
  subst h
  exact ⟨⟨[]⟩, Iter.next_eq [], rfl⟩

theorem offsetIter_next_cons (iter : OffsetIter) (p : Std.I64 × MTSM)
    (rest : List (Std.I64 × MTSM)) (h : iter.entries = p :: rest) :
    ∃ it1 : OffsetIter,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
          iter = Result.ok (some p, it1) ∧ it1.entries = rest := by
  obtain ⟨es⟩ := iter
  simp only at h
  subst h
  exact ⟨⟨rest⟩, Iter.next_eq (p :: rest), rfl⟩

/-! ## §6 The loop -/

/-- The terms the loop appends for one binding (as contents). -/
noncomputable def entryTerms (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (ast : MTSSet)
    (g : List MTState → Std.U32) (p : Std.I64 × MTSM) : List Term :=
  addTermsV p.1 g [] (insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []))

theorem build_transitions_for_product_loop2_spec (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (r : Remap)
    (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    (ast : MTSSet) (f : MTStateVec → Std.U32) (g : List MTState → Std.U32)
    (hf : ∀ sp, f sp = g sp.val) :
    ∀ (l : List (Std.I64 × MTSM)) (iter : OffsetIter), iter.entries = l →
    ∀ (acc : List (List Term)) (combos : ComboVec), combos.val.map (fun x => x.val) = acc →
    (∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast) →
    (∀ p ∈ l, ∀ sp : MTStateVec,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp)
        = Result.ok (core.result.Result.Ok (f sp))) →
    (∀ p ∈ l, (genList p.2 overlaps ast all_tape_nos.val []).length ≤ Std.Usize.max) →
    acc.length + (l.map (entryTerms all_tape_nos overlaps ast g)).length ≤ Std.Usize.max →
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
        iter all_tape_nos overlaps r v b s none combos)
      (fun pr => pr.1 = none ∧
        pr.2.val.map (fun x => x.val) = acc ++ l.map (entryTerms all_tape_nos overlaps ast g)) := by
  intro l
  induction l with
  | nil =>
    intro iter hentries acc combos hcombos hast hvalid hglen hlen
    obtain ⟨it1, hnext, hit1⟩ := offsetIter_next_nil iter hentries
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2.eq_1,
      hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1]
    simp only [Std.WP.dspec_ok, List.map_nil, List.append_nil]
    refine ⟨trivial, ?_⟩
    rw [hcombos]
  | cons p rest ih =>
    intro iter hentries acc combos hcombos hast hvalid hglen hlen
    obtain ⟨it1, hnext, hit1⟩ := offsetIter_next_cons iter p rest hentries
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2.eq_1,
      hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1]
    simp only [core.option.Option.is_none, if_true]
    -- step 1: enumerate the entry's state paths
    refine Std.WP.dspec_bind (build_remap_state_paths_dspec all_tape_nos p.2 overlaps ast
      (fun tn h => hast tn h) (hglen p (by simp))) ?_
    intro v1 hv1
    have hv1' : v1.val.map (fun x => x.val) =
        genList p.2 overlaps ast all_tape_nos.val [] := by
      simpa [vals] using hv1
    -- step 2: collect (dedup) them into a `BTreeSet` (a deterministic computation)
    refine Std.WP.dspec_bind (intoIter_spec v1) ?_
    intro ii hii
    obtain ⟨s', hcollect, hsel⟩ := collect_eq ii
    rw [hcollect]
    simp only [Aeneas.Std.bind_ok]
    -- step 3: the remap, whose value is `f`
    have hmap : (insertAll eqV [] v1.val).map (fun x => x.val) =
        insertAll eqL [] (v1.val.map (fun x => x.val)) := by
      simpa using insertAll_eqV_map [] v1.val
    refine Std.WP.dspec_bind
      (remap_position_state_paths_spec f p.1 s' r
        { _terms := v, _optimized := b, _annotation := s } ?_ ?_) ?_
    case refine_1 =>
      intro sp hsp
      rw [hsel, hii] at hsp
      refine hvalid p (by simp) sp ?_
      have hmem : sp.val ∈ (insertAll eqV [] v1.val).map (fun x => x.val) :=
        List.mem_map.mpr ⟨sp, hsp, rfl⟩
      rw [hmap, hv1'] at hmem
      exact hmem
    case refine_2 =>
      rw [hsel]
      refine le_trans (by simpa using insertAll_length_le eqV [] ii.val) ?_
      rw [hii]
      have hlen : v1.val.length = (genList p.2 overlaps ast all_tape_nos.val []).length := by
        have hl := congrArg List.length hv1'
        simpa using hl
      rw [hlen]
      exact hglen p (by simp)
    intro res hres
    obtain ⟨terms, rfl, hterms⟩ := hres
    dsimp only []
    -- step 4: push the remapped terms
    have hcombos_len : combos.val.length = acc.length := by
      have h := congrArg List.length hcombos
      simpa using h
    have hbound : combos.val.length + 1 ≤ Std.Usize.max := by
      rw [hcombos_len]
      have h1 : ((p :: rest).map (entryTerms all_tape_nos overlaps ast g)).length =
          (rest.map (entryTerms all_tape_nos overlaps ast g)).length + 1 := by
        simp
      rw [h1] at hlen
      omega
    obtain ⟨combos1, hpush, hval1⟩ := Vec_push_eq combos terms hbound
    rw [hpush]
    simp only [Aeneas.Std.bind_ok]
    refine Std.WP.dspec_mono
      (ih it1 hit1 (acc ++ [entryTerms all_tape_nos overlaps ast g p]) combos1 ?_ ?_ ?_ ?_ ?_) ?_
    · rw [hval1, List.map_append, hcombos]
      simp only [List.map_cons, List.map_nil, List.singleton_append]
      congr 1
      rw [hterms, addTerms_eq_addTermsV p.1 f g hf [] s'.elems, hsel, hii, hmap, hv1']
      rfl
    · exact fun tn h => hast tn h
    · intro q hq sp hsp
      exact hvalid q (List.mem_cons_of_mem p hq) sp hsp
    · intro q hq
      exact hglen q (List.mem_cons_of_mem p hq)
    · have h1 : ((p :: rest).map (entryTerms all_tape_nos overlaps ast g)).length =
          (rest.map (entryTerms all_tape_nos overlaps ast g)).length + 1 := by
        simp
      rw [h1] at hlen
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_singleton]
      omega
    · intro pr hpr
      obtain ⟨h1, h2⟩ := hpr
      refine ⟨h1, ?_⟩
      rw [h2, List.map_cons]
      simp only [List.append_assoc]
      congr 2

/-! ## §7 The accumulator's length: one combo per binding

§6's value spec carries the capacity hypothesis `acc.length + |l| ≤ Usize.max`, because that is
what `Vec::push` needs.  Its *consequence* — the accumulator grows by exactly one per binding —
needs no such hypothesis: the push's `ok` result is read off the loop's own equation
(`BuildRemapStatePathsSpecs.Vec_push_eq_of_ok`), and none of the loop's other steps (the path
enumeration, the set's `collect`, the remap) touches the accumulator.  This is the form a *caller*
uses: it turns the offset map's length bound into the cartesian product's.

The two conclusions are the two states of the failure flag, which is sticky: once a `remap` on
some binding's paths fails, the loop keeps the `some err` and stops pushing, so the length relation
is only claimed along a run that started *and* stayed at `none`. -/

theorem loop2_length_aux (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (r : Remap) (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String) :
    ∀ (l : List (Std.I64 × MTSM)) (iter : OffsetIter), iter.entries = l →
    ∀ (mf : Option CTError) (combos : ComboVec) {mf' : Option CTError} {pvc : ComboVec},
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
          iter all_tape_nos overlaps r v b s mf combos = Result.ok (mf', pvc) →
      (mf ≠ none → mf' = mf ∧ pvc.val.length = combos.val.length) ∧
      (mf = none → mf' = none → pvc.val.length = combos.val.length + l.length) := by
  intro l
  induction l with
  | nil =>
    intro iter hentries mf combos mf' pvc h
    obtain ⟨it1, hnext, hit1⟩ := offsetIter_next_nil iter hentries
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => by simp⟩
  | cons p rest ih =>
    intro iter hentries mf combos mf' pvc h
    obtain ⟨it1, hnext, hit1⟩ := offsetIter_next_cons iter p rest hentries
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1] at h
    cases mf with
    | none =>
      -- not failed yet: the remap either pushes this binding's combo, or fails and sticks
      simp only [core.option.Option.is_none, Option.isNone_none, reduceIte] at h
      obtain ⟨v1, -, h⟩ := bind_eq_ok h
      obtain ⟨ii, -, h⟩ := bind_eq_ok h
      obtain ⟨s', hcollect, -⟩ := collect_eq ii
      rw [hcollect] at h
      simp only [Aeneas.Std.bind_ok] at h
      obtain ⟨res, -, h⟩ := bind_eq_ok h
      refine ⟨fun hc => absurd rfl hc, fun _ h' => ?_⟩
      cases res with
      | Ok terms =>
        obtain ⟨combos1, hpush, h⟩ := bind_eq_ok h
        have hlen1 : combos1.val.length = combos.val.length + 1 := by
          rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush]
          simp
        obtain ⟨-, h2⟩ := ih it1 hit1 none combos1 h
        rw [h2 rfl h', hlen1]
        simp only [List.length_cons]
        omega
      | Err err =>
        obtain ⟨h1, -⟩ := ih it1 hit1 (some err) combos h
        exact absurd (h1 (by simp)).1 (by rw [h']; simp)
    | some e =>
      -- the flag is set: nothing is pushed and it stays set
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
        reduceIte] at h
      refine ⟨fun _ => ?_, fun hc => absurd hc (by simp)⟩
      have hIH := ih it1 hit1 (some e) combos h
      exact hIH.1 (by simp)

/-- **The accumulator has one combo per binding after a run that never failed**: the offset map's
length bound, read off the loop's own equation (and so *without* the capacity hypothesis §6
carries). -/
theorem loop2_length_eq (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (r : Remap) (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    {l : List (Std.I64 × MTSM)} {iter : OffsetIter} (hentries : iter.entries = l)
    {combos pvc : ComboVec}
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
      iter all_tape_nos overlaps r v b s none combos = Result.ok (none, pvc)) :
    pvc.val.length = combos.val.length + l.length :=
  (loop2_length_aux all_tape_nos overlaps r v b s l iter hentries none combos h).2 rfl rfl

end AutomataBuilder.BuildTransitionsLoop2Specs
