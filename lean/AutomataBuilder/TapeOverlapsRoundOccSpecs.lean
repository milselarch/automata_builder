/-
The round's **deletions and whitelist, at the occurrence level**: what `RoundOcc` needs.

`OffZeroAccSpecs.xTotal_keep_old` (and `OffZeroAccFixpointSpecs.OldPairsKeep`) need
`StateMem tof p → p ∉ val.disappeared_states.elems`: a state the round deletes cannot occur in the
round's output.  The three steps of `transition_overlaps` contribute

| step | what it needs |
|---|---|
| the insertion phase (`transition_overlaps_loop0`) | only *grows* the relation, so it cannot remove an occurrence — but see the `Wf` note below |
| the deletions (`transition_overlaps_loop1`) | `TapeOverlapsSetNodupSpecs.deleteState_no_occurrence`, plus the *subset* direction (a triple of a deletion's output is one of its input) to carry the occurrence back |
| `apply_whitelist` | only removes (`NotRemoved`-guarded) — the `_subset` direction of `TapeOverlapsTripleRemoveSpecs`' loops, which this module finishes at the `apply_whitelist` level |

| lemma | content |
|---|---|
| `deleteState_triple_subset` | a triple of `delete_state`'s output is one of its input |
| `transitionLoop1_subset` / `transitionLoop1_wf` | the deletions only remove, and they keep `Wf` |
| **`transitionLoop1_no_occurs`** | **a state of the deleted list does not occur in the fold's output** |
| `applyWhitelistLoop0_subset` / `apply_whitelist_subset` | `apply_whitelist` only removes triples |

| `insWf` / `round_disappeared_not_occurs` | the insertion phase's `Wf` (proved by
`TapeOverlapsWfInsertSpecs`), and the round assembled: `StateMem tof p → p ∉ disappeared` |

The insertion phase's `Wf` is *proved* in `TapeOverlapsWfInsertSpecs`
(`propagate_overlap`/`insert_overlaps_for`/`transition_overlaps_loop0` only insert: `BTreeSet::insert`
deduplicates, and every write-back hands back either the set it read or one element bigger), so the
only thing left on this side is the input's `Wf` — a fixpoint invariant, not a residue.
-/
import AutomataBuilder.TapeOverlapsSetNodupSpecs
import AutomataBuilder.TapeOverlapsWfInsertSpecs
import AutomataBuilder.TapeOverlapsTripleRoundSpecs
import AutomataBuilder.OffZeroAccFixpointSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff eqI64_self mtStateBEq_self mtStateBEq_comm)
open AutomataBuilder.TapeOverlapsSetNodupSpecs
  (RowSetNodup SetNodup KeyNodup Wf lookupBy_exists_mem lookupBy_of_mem_key_nodup
   deleteState_no_occurrence deleteState_wf deleteState_keyNodup deleteState_rows
   btreeRemove_keyFacts)
open AutomataBuilder.TapeOverlapsTripleDeleteSpecs
  (lookupBy_map_snd setRemoveBy_subset removeFromOffMap removeFromSet keepKey)
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match lookupBy_set_other
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none)

namespace AutomataBuilder.TapeOverlapsRoundOccSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev IVState := alloc.vec.into_iter.IntoIter MTState
abbrev OffIter := alloc.collections.btree.map.Iter Std.I64 MTSSet
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
    alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev transition_overlaps_loop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations

/-! ## §1 The subset direction of `delete_state` -/

/-- The binding a scan reports: its key matches and its value is the scan's result. -/
theorem lookupBy_exists_mem_key {K V : Type _} (eq : K → K → Bool) (k : K) :
    ∀ (es : List (K × V)) (v : V),
      lookupBy eq k es = some v → ∃ p ∈ es, eq p.1 k = true ∧ p.2 = v := by
  intro es
  induction es with
  | nil => intro v h; exact absurd h (by simp [lookupBy])
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro v h
    by_cases hg : eq k' k = true
    · rw [lookupBy, if_pos hg] at h
      exact ⟨(k', v'), List.mem_cons_self .., hg, Option.some.inj h⟩
    · rw [lookupBy, if_neg hg] at h
      obtain ⟨p, hp, hg', hpv⟩ := ih v h
      exact ⟨p, List.mem_cons_of_mem _ hp, hg', hpv⟩

/-- **A triple of `delete_state`'s output was one of its input** (`delete_state` only removes:
the rows' keys are kept, the row values lose one element each).  The rows are addressed by
membership, which is where the input's `KeyNodup` enters. -/
theorem deleteState_triple_subset (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hkeys : KeyNodup self) {s x : MTState} {o : Std.I64} (ht : Triple self' s x o) :
    Triple self s x o := by
  obtain ⟨o', bm, hrm, hrows⟩ := deleteState_rows self state self' h
  obtain ⟨-, -, hbmmem⟩ := btreeRemove_keyFacts self.overlaps state o' bm hkeys hrm
  obtain ⟨om, ts, hrow, hoff, hx⟩ := ht
  rw [hrows, lookupBy_map_snd mtStateBEq
    (AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromOffMap state) s bm.entries] at hrow
  cases h0 : lookupBy mtStateBEq s bm.entries with
  | none =>
    rw [h0] at hrow
    exact absurd hrow (by simp)
  | some om0 =>
    rw [h0] at hrow
    simp only [Option.map_some, Option.some.injEq] at hrow
    have hmap := lookupBy_map_snd eqI64
      (AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromSet state) o om0.entries
    simp only [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromSet] at hmap
    rw [← hrow] at hoff
    simp only [AutomataBuilder.TapeOverlapsTripleDeleteSpecs.removeFromOffMap] at hoff
    rw [hmap] at hoff
    cases h5 : lookupBy eqI64 o om0.entries with
    | none =>
      rw [h5] at hoff
      exact absurd hoff (by simp)
    | some ts0 =>
      rw [h5] at hoff
      simp only [Option.map_some, Option.some.injEq] at hoff
      refine ⟨om0, ts0, ?_, h5, ?_⟩
      · obtain ⟨p0, hp0, hk0, hpv⟩ := lookupBy_exists_mem_key mtStateBEq s bm.entries om0 h0
        rw [← hpv, ← (mtStateBEq_iff p0.1 s).mp hk0]
        exact lookupBy_of_mem_key_nodup mtStateBEq mtStateBEq_iff self.overlaps.entries hkeys p0
          (hbmmem p0 hp0)
      · rw [← hoff] at hx
        exact AutomataBuilder.TapeOverlapsTripleDeleteSpecs.setRemoveBy_subset mtStateBEq state
          ts0.elems x hx

/-! ## §2 The deletions: `transition_overlaps_loop1` -/

theorem loop1_next_nil (iter : MTSetIter) (hiter : iter.elems = []) :
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter
      = Result.ok (none, { elems := [] }) := by
  rw [show iter = ({ elems := ([] : List MTState) } : MTSetIter) from by
    cases iter with
    | mk es => simp_all]
  rfl

theorem loop1_next_cons (iter : MTSetIter) (xd : MTState) (tl : List MTState)
    (hiter : iter.elems = xd :: tl) :
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next iter
      = Result.ok (some xd, { elems := tl }) := by
  rw [show iter = ({ elems := (xd :: tl) } : MTSetIter) from by
    cases iter with
    | mk es => simp_all]
  rfl

/-- **The deletions keep `Wf`.** -/
theorem transitionLoop1_wf :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps → Wf r := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h hwf
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1,
      loop1_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = overlaps := (Result.ok_injective h).symm
    rw [hr]
    exact hwf
  | cons xd tl ih =>
    intro iter hiter overlaps r h hwf
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1,
      loop1_next_cons iter xd tl hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact ih { elems := tl } rfl ov1 r h2 (deleteState_wf overlaps xd ov1 h1 hwf)

/-- **The deletions only remove**: a triple of the fold's output is one of its input. -/
theorem transitionLoop1_subset :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps →
      ∀ (s x : MTState) (o : Std.I64), Triple r s x o → Triple overlaps s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h hwf s x o ht
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1,
      loop1_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = overlaps := (Result.ok_injective h).symm
    rw [hr] at ht
    exact ht
  | cons xd tl ih =>
    intro iter hiter overlaps r h hwf s x o ht
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1,
      loop1_next_cons iter xd tl hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact deleteState_triple_subset overlaps xd ov1 h1 hwf.2
      (ih { elems := tl } rfl ov1 r h2 (deleteState_wf overlaps xd ov1 h1 hwf) s x o ht)

/-- **A deleted state does not occur in the deletions' output** — the fold of
`deleteState_no_occurrence` over the disappeared states.  This is the structural half of
`OldPairsKeep`'s non-disappearance: `StateMem tof p` (an occurrence in the round's output) will
give `p ∉ disappeared_states` through the whitelist's subset lemma (§3). -/
theorem transitionLoop1_no_occurs :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps →
      ∀ p : MTState, (∃ (y : MTState) (o : Std.I64), Triple r p y o) → p ∉ l := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ p _ hp; exact absurd hp List.not_mem_nil
  | cons xd tl ih =>
    intro iter hiter overlaps r h hwf p hp hmem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1,
      loop1_next_cons iter xd tl hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · obtain ⟨y, o, htri⟩ := hp
      refine deleteState_no_occurrence overlaps p ov1 h1 hwf ⟨y, o, ?_⟩
      exact transitionLoop1_subset tl { elems := tl } rfl ov1 r h2
        (deleteState_wf overlaps p ov1 h1 hwf) p y o htri
    · exact ih { elems := tl } rfl ov1 r h2 (deleteState_wf overlaps xd ov1 h1 hwf) p hp hmem'

/-! ## §3 `apply_whitelist` only removes -/

/-- **`apply_whitelist`'s state loop only removes triples.** -/
theorem applyWhitelistLoop0_subset :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO),
      automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0 iter self whitelist_overlaps
          verbose = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64), Triple r s x o → Triple self s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self wl verbose r h s x o ht
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = self := (Result.ok_injective h).symm
    rw [hr] at ht
    exact ht
  | cons ss tl ih =>
    intro iter hiter self wl verbose r h s x o ht
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter ss tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.apply_whitelist_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨o1, hget, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o1 with
    | none => exact ih it1 hval self wl verbose r h2 s x o ht
    | some wrow =>
      obtain ⟨iter2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨self1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      have hentries : iter2.entries = wrow.entries := by
        rw [AutomataBuilder.ContainersAeneas.BTreeMap.iter_eq] at h3
        exact (congrArg (fun m => m.entries) (Result.ok_injective h3)).symm
      have h1 : Triple self1 s x o := ih it1 hval self1 wl verbose r h6 s x o ht
      exact AutomataBuilder.TapeOverlapsTripleRemoveSpecs.applyWhitelistLoop0Loop0_subset
        wrow.entries iter2 hentries self verbose ss self1 h5 s x o h1

/-- **`apply_whitelist` only removes triples** (the loops' `_subset` lemmas, assembled). -/
theorem apply_whitelist_subset (self : TO) (whitelist_overlaps : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self whitelist_overlaps verbose
      = Result.ok r) :
    ∀ (s x : MTState) (o : Std.I64), Triple r s x o → Triple self s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.apply_whitelist at h
  obtain ⟨k, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨src, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨iter, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  have hval : iter.val = src.val := by
    rw [show alloc.vec.IntoIteratorVec.into_iter src = Result.ok (⟨src.slice⟩ : IVState)
      from rfl] at h7
    have h7' : iter = (⟨src.slice⟩ : IVState) := (Result.ok_injective h7).symm
    rw [h7']
  exact applyWhitelistLoop0_subset src.val iter hval self whitelist_overlaps verbose r h8

/-! ## §4 The round

`transition_overlaps` is `determine_state_written` → the insertion phase (`loop0`) → the deletions
(`loop1`) → `apply_whitelist`; the assembly below is the same peel `TapeOverlapsTripleRoundSpecs
.round_triple_keep` does, with the occurrence reasoning above in place of its whitelist sanction. -/

/-- **The insertion phase leaves a well-formed relation** (`transition_overlaps_loop0` only
inserts).  The loop's input is the state's own relation — `TapeOverlaps::clone` is the identity
(`CloneSpecs.tapeOverlaps_clone_id`) — and the layer's preservation is
`TapeOverlapsWfInsertSpecs.wf_transitionLoop0`; `insWf` below discharges the statement, so the
only thing a caller has to supply is the input's `Wf` (a fixpoint invariant:
`OffZeroAccFixpointSpecs`'s `XAll` is the model). -/
def InsWf (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap) : Prop :=
  ∀ (istm : ProdMap) (nrip0 : BSSet) (iter0 : BMAPIter) (nrip1 : BSSet) (ov1 : TO),
    iter0.entries = sw.entries →
    automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter0 self istm nrip0
        st.tape_overlaps = Result.ok (nrip1, ov1) →
    Wf st.tape_overlaps → Wf ov1

/-- **`InsWf` holds**: the insertion phase only inserts, so it keeps the relation's
representation invariants (`TapeOverlapsWfInsertSpecs.wf_transitionLoop0`).  The `Wf` of the
input is the `WfAll` fixpoint invariant (`OffZeroAccFixpointSpecs`, mirroring `XAll`). -/
theorem insWf (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap) :
    InsWf self st verbose sw := by
  intro istm nrip0 iter0 nrip1 ov1 hiter hcode hwf
  exact AutomataBuilder.TapeOverlapsWfInsertSpecs.wf_transitionLoop0 istm sw.entries iter0 hiter
    self nrip0 st.tape_overlaps (nrip1, ov1) hcode hwf

/-- **The round's deletions and whitelist remove no occurrence of a disappeared state**: a state
that occurs in the round's output (`Triple tof.tape_overlaps p _ _`, i.e. `StateMem tof p`) is not
one the round deleted.  This is `OldPairsKeep`'s non-disappearance half. -/
theorem round_disappeared_not_occurs (self : MTB) (st : TOFSMState) (verbose : Bool)
    (sw : SWMap) (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) :
    ∀ p : MTState, (∃ (y : MTState) (o : Std.I64), Triple tof.tape_overlaps p y o) →
      p ∉ val.disappeared_states.elems := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  rw [hswv] at hco
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  rw [hswv] at h20
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := (Result.ok_injective h20).symm
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  -- the insertion phase's `Wf`, from the residue
  rw [hiter0, hov] at h22
  have hwf1 : Wf ov1 := insWf self st verbose sw istm nrip0
    ({ entries := sw.entries } : BMAPIter) nrip1 ov1 rfl h22 hwf
  intro p hp
  obtain ⟨y, o, htri⟩ := hp
  rw [htof', htof] at htri
  have htri2 : Triple ov2 p y o := apply_whitelist_subset ov2 val.whitelist_overlaps verbose ov3
    h30 p y o htri
  exact transitionLoop1_no_occurs val.disappeared_states.elems
    ({ elems := val.disappeared_states.elems } : alloc.collections.btree.set.Iter MTState) rfl
    ov1 ov2 h26 hwf1 p ⟨y, o, htri2⟩

/-! ## §5 `OldPairsKeep`'s structural half

`OffZeroAccFixpointSpecs.OldPairsKeep` asks for three things per surviving pair: that both endpoints
are not disappeared states, and that the whitelist sanctions the pair.  §4 gives the first two
(from `Wf`, which the insertion layer preserves); only the whitelist sanction stays a residue. -/

open AutomataBuilder.OffZeroAccSpecs (StateMem WhitelistOk)
open AutomataBuilder.OffZeroAccFixpointSpecs (OldPairsKeep)

/-- **`OldPairsKeep` from the whitelist's sanction alone.**  The non-disappearance conjuncts are
`round_disappeared_not_occurs`, which needs only `Wf` of the relation the round starts from
(`hwf`, the fixpoint invariant); `hwl` is the whitelist's semantic residue. -/
theorem oldPairsKeep_of_whitelist (self : MTB) (verbose : Bool)
    (hwf : ∀ (st : TOFSMState), Wf st.tape_overlaps)
    (hwl : ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
        = Result.ok sw →
      automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
        = Result.ok (core.result.Result.Ok val) →
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
        = Result.ok (core.result.Result.Ok tof) →
      ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
        p.tape_no ≠ q.tape_no → StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
        WhitelistOk val p q 0#i64) :
    OldPairsKeep self verbose := by
  intro st sw val tof hsw hco h p q hp hq hne hsp hsq
  refine ⟨?_, ?_, hwl st sw val tof hsw hco h p q hp hq hne hsp hsq⟩
  · exact round_disappeared_not_occurs self st verbose sw val tof hsw hco h
      (hwf st) p hp
  · exact round_disappeared_not_occurs self st verbose sw val tof hsw hco h
      (hwf st) q hq

end AutomataBuilder.TapeOverlapsRoundOccSpecs
