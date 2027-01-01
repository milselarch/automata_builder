/-
The mirror shapes of `TapeOverlapsTripleChainZeroSpecs` — B and D — at **offset `0`**, from the
symmetry invariant.

Session 73 proved that the offset-`0` symmetry

    INV₀ R  :  ∀ u v, Triple R u v 0 → Triple R v u 0

is *preserved* by the whole insertion code (`TapeOverlapsTripleChainMirrorSpecs` §2b), and session
74 that the round's insertion phase preserves it too (`...MirrorSpecs` §6,
`transitionLoop0_symm0`).  That is all the mirror shapes need: at position `0` the chain lemma's
triple and the mirror triple are **each other's swap** —

| shape | chain lemma gives | mirror shape is |
|---|---|---|
| A (`out`'s row, first orientation) | `(out, z, 0)` | B `(z, out, 0)` |
| C (`inp`'s row, first orientation) | `(inp, z, 0)` | D `(z, inp, 0)` |

— so `INV₀` of the output relation turns A into B and C into D, with **no** `mtStateBEq` / `HTME`
side conditions, no coupling hypothesis, and no `z = src` case analysis.  That is why this module is
two lemmas rather than a second copy of the chain ladder: the ladder is already there
(`TapeOverlapsTripleChainZeroSpecs`), and the invariant is the only extra input.

| lemma | content |
|---|---|
| `propagate_overlap_pos0_mirror` | **shape B for one `propagate_overlap` call** at offset `0`: `(termState t, z, 0)` ⇒ `(z, out, 0)` — `propagate_overlap_pos0` (shape A) plus `propagate_overlap_symm0` |
| `transitionLoop0_zero_mirror` | **shape B for the round's insertion phase**: `(termState t, z, 0)` ⇒ `(z, e.1, 0)`, and `INV₀` carried from the phase's input to its output — `transitionLoop0_chain_zero` plus `transitionLoop0_symm0` |
| `deleteState_no_occurrence_target` / `transitionLoop1_no_occurs_target` (§3) | the **target** orientation of `deleteState_no_occurrence` (every offset set is `setRemoveBy`-ed, so the deleted state is gone from the sets too) — the missing half of the deletions' non-occurrence |
| `transitionLoop1_symm0` (§3) | the round's deletions preserve `INV₀` (`transitionLoop1_subset` + both non-occurrence orientations + `transitionLoop1_triple`) |
| **`apply_whitelist_zero_kept`** (§4) | the whitelist removes **no** offset-`0` triple at all, given `OffsetZeroEmpty` (the offset-`0` slots are empty, and a removal also needs the content's tape number in the slot's set) — no whitelist residue needed |
| **`transitionLoop0_zero_c`** (§6) | **shape C at offset `0`**: `(out, z, 0)` ⇒ `(termState t, z, 0)` (`insert_overlaps_for_ins`, call 1's first orientation) — the rung shapes A/B do not give |
| **`transitionLoop0_zero_d`** (§6) | **shape D at offset `0`**: `(out, z, 0)` ⇒ `(z, termState t, 0)` — C swapped by `INV₀`, so no `mtStateBEq`/`HTME` side condition |
| `propagate_overlap_pos0_c` (§6) | shape C for one `propagate_overlap` call |
| **`transition_overlaps_symm0`** (§5) | **a whole round preserves `INV₀`**: insertion (§2) → deletions (§3) → whitelist (§4), with `Wf` of the input and `OffsetZeroEmpty` of the round's whitelist |
| **`round_symm0`** (§5) | the same with the whitelist hypothesis *discharged* (`WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`): the round step for the fixpoint needs only `Wf` and `INV₀` of its input |

`TapeOverlapsTripleChainZeroSpecs`'s shapes B/D were stated as disjunctions
(`Triple r.2 z T 0 ∨ Triple R0 T z 0`) because the route through
`insert_overlaps_for_ins_mirror_pos0`/`propagate_overlap_ins_mirror_pos0` can land in `R0` (the
loop's `contains` short-circuit, `z = src`).  With `INV₀` the right disjunct is never needed — a pair
that is already there *is* its own mirror — so the statements below are outright triples.  A consumer
holding the disjunctive form loses nothing: `Or.inl` is the lemma's conclusion.

**Shape C/D (`inp`'s row) are a different rung**, and §6 has it: they chain the *written* state's row
into the *term's* row (call 1's two orientations), which is not shape A's swap.  §6 proves C from
`insert_overlaps_for_ins` (`transitionLoop0_zero_c`) and D from C by `INV₀` (`transitionLoop0_zero_d`)
— so all four shapes are now available at offset `0` and none of them needs a `mtStateBEq`/`HTME`
side condition.

**All four of those are the `k = 0` rung.**  `INV₀` swaps shape A into shape B *at the same offset*, so
the triples above chain a term state's row **at offset `0`**.  The mirror write, though, lands at
`-offset` (the *call's* offset), so at `t.position = 0` it also turns an entry at any *other* offset
`k` of the term state's row into an offset-`0` pair — outside `XTotal`'s reach.  Session 76 measured
that this case is needed (`/workspace/summaries/claim2_ins_pos0_anyk_finding.md`); its rung (the
closure invariant) is not here, only its ingredients
(`TapeOverlapsTripleChainZeroAnykSpecs`).
-/
import AutomataBuilder.TapeOverlapsTripleChainZeroSpecs
import AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs
import AutomataBuilder.TapeOverlapsTripleGateSpecs
import AutomataBuilder.TapeOverlapsRoundOccSpecs
import AutomataBuilder.OffZeroAccWhitelistZeroSpecs
import AutomataBuilder.WhitelistZeroSlotsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL)
open AutomataBuilder.TapeOverlapsTripleChainZeroSpecs (propagate_overlap_pos0
  transitionLoop0_chain_zero)
open AutomataBuilder.TapeOverlapsTripleChainMirrorSpecs (propagate_overlap_symm0
  transitionLoop0_symm0)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (transitionLoop1_triple)
open AutomataBuilder.TapeOverlapsRoundOccSpecs (transitionLoop1_subset transitionLoop1_no_occurs
  loop1_next_nil loop1_next_cons)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf deleteState_no_occurrence deleteState_wf
  mem_setRemoveBy_nodup)
open AutomataBuilder.TapeOverlapsTripleDeleteSpecs (deleteStateLoop0_content keepKey
  removeFromOffMap removeFromSet setRemoveBy lookupBy_map_snd mem_setRemoveBy_of_ne)
open AutomataBuilder.OverlapKeyRoundSpecs (btreeRemove_lookup)
open AutomataBuilder.VecOrdSpecs (mtState_totalOrd mtState_cmpEq)
open AutomataBuilder.KeyEqSpecs (mtStateBEq mtStateBEq_iff)
open AutomataBuilder.TapeOverlapsTripleGateSpecs (apply_whitelist_triple_gate)
open AutomataBuilder.OffZeroAccWhitelistZeroSpecs (OffsetZeroEmpty neg_eq_zero_iff)

namespace AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev VMOff := alloc.collections.btree.map.ValuesMut MTState OffMap
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-- **Offset-`0` symmetry** of a relation: the invariant the insertion code preserves. -/
abbrev INV0 (R : TO) : Prop := ∀ (u v : MTState), Triple R u v 0#i64 → Triple R v u 0#i64

/-! ## §1 One `propagate_overlap` call: shape B at offset `0` -/

/-- **Shape B for a single `propagate_overlap` call.**  At `off = 0` a position-`0` term's row at
offset `0` is inherited *in the mirror orientation*: `(termState t, z, 0)` gives `(z, out, 0)`.
`propagate_overlap_pos0` (shape A) supplies `(out, z, 0)` under the same hypotheses, and
`propagate_overlap_symm0` is `INV₀` of the call's result — no mutex/`mtStateBEq` condition on the
mirror itself. -/
theorem propagate_overlap_pos0_mirror (self : TO) (inp out : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self inp out off lo hi
      = Result.ok r)
    (hoff : off = 0#i64)
    (z : MTState)
    (htri : Triple self inp z 0#i64)
    (hlo : lo.val ≤ 0) (hhi : 0 ≤ hi.val)
    (hmx : MutexL out.tape_no out.tape_cell_state 0#i64 z = false)
    (hinv : INV0 self) :
    Triple r.2 z out 0#i64 :=
  propagate_overlap_symm0 self inp out off lo hi r h hinv out z
    (propagate_overlap_pos0 self inp out off lo hi r h hoff z htri hlo hhi hmx)

/-! ## §2 The round's insertion phase: shape B at offset `0` -/

/-- **Shape B for the round's insertion phase** (`transition_overlaps_loop0`).  For a
`states_written` entry `(out, ps)`, a product `p ∈ ps`, a term `t ∈ p._terms` at position `0`, an
input triple `(termState t, z, 0)` and offset `0` inside the extent window, the phase's output holds
`(z, out, 0)`: `transitionLoop0_chain_zero` gives `(out, z, 0)` and the phase preserves offset-`0`
symmetry (`transitionLoop0_symm0`), which the caller supplies for the phase's input relation.

The conclusion is the whole `INV₀` of the output as well, so rounds can be chained: the next round
needs the same hypothesis. -/
theorem transitionLoop0_zero_mirror (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps →
        INV0 r.2 ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps (termState t) z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL e.1.tape_no e.1.tape_cell_state 0#i64 z = false →
            Triple r.2 z e.1 0#i64) := by
  intro l iter hiter self nr overlaps r h hinv
  refine ⟨transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv,
    fun e he p hp t ht hpos z htri hlo hhi hmx =>
      transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv e.1 z
        (transitionLoop0_chain_zero ismap l iter hiter self nr overlaps r h e he p hp t ht hpos
          z htri hlo hhi hmx)⟩


/-! ## §3 The round's deletions preserve offset-`0` symmetry

`transition_overlaps_loop1` applies `delete_state` for each disappeared state.  Neither
`transitionLoop1_subset` (a triple of the output was one of the input) nor
`transitionLoop1_no_occurs` (a state occurring as a *source* in the output is not one of the deleted
ones) is symmetric, but together they are — provided the *target* orientation of the non-occurrence
fact, which the library only had in the source form (`deleteState_no_occurrence` follows the row
being removed; a target occurrence lives in *another* row's set, and `delete_state`'s inner loop
removes the state from every set).  `deleteState_no_occurrence_target` /
`transitionLoop1_no_occurs_target` are that missing orientation, read off
`TapeOverlapsTripleDeleteSpecs.deleteStateLoop0_content` + `mem_setRemoveBy_nodup`.

With it: for `(u, v, 0)` in the output, `(v, u, 0)` is in the input (`INV₀`), neither endpoint is
deleted, and `transitionLoop1_triple` keeps it. -/

/-- **No triple of `delete_state`'s result has the deleted state as its target** — the target
orientation of `TapeOverlapsSetNodupSpecs.deleteState_no_occurrence` (whose proof only sees the row
that is removed).  Every row's every offset set is `setRemoveBy mtStateBEq state`-ed
(`deleteStateLoop0_content`), so the state is gone from the sets too. -/
theorem deleteState_no_occurrence_target (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    (hwf : Wf self) :
    ¬ ∃ (y : MTState) (o : Std.I64), Triple self' y state o := by
  rintro ⟨y, o₀, om', ts', hrow', hoff', hyts'⟩
  by_cases hy : y = state
  · subst y
    exact deleteState_no_occurrence self state self' h hwf
      (show ∃ (y : MTState) (o : Std.I64), Triple self' state y o from
        ⟨state, o₀, om', ts', hrow', hoff', hyts'⟩)
  · unfold automata.tape_overlaps.TapeOverlaps.delete_state at h
    obtain ⟨o', bm, hrm, h2⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (_ : Option OffMap) (bm : TOMap) => (do
          let (iter, values_mut_back) ←
            alloc.collections.btree.map.BTreeMap.values_mut
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone bm
          let back ←
            automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
          let bm1 := values_mut_back back
          Result.ok ({ overlaps := bm1 } : TO))) h
    obtain ⟨iter, vmb, hvm, h3⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (iter : VMOff) (vmb : VMOff → TOMap) => (do
          let back ←
            automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
          let bm1 := vmb back
          Result.ok ({ overlaps := bm1 } : TO))) h2
    obtain ⟨back, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    have hself' : self' = ({ overlaps := vmb back } : TO) := (Result.ok_injective h5).symm
    obtain ⟨hit, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective hvm).symm)
    -- the loop rebuilds every row pointwise
    have hvals : back.values = (bm.entries.map (fun p => p.2)).map (removeFromOffMap state) := by
      have hlen := deleteStateLoop0_content state (iter.values) iter (fun vm => vm) [] back
        (by intro w; simp) rfl h4
      rw [hlen, hit]
      simp
    have hentries : vmb back = { entries := List.zipWith keepKey bm.entries back.values } := by
      rw [hvmb]
      rfl
    rw [hself'] at hrow'
    have hrowgen : lookupBy mtStateBEq y (vmb back).entries
        = (lookupBy mtStateBEq y bm.entries).map (removeFromOffMap state) := by
      rw [hentries, hvals, List.map_map]
      simp only [Function.comp_def]
      exact TapeOverlapsTripleDeleteSpecs.lookupBy_zipWith_snd mtStateBEq keepKey
        (fun _ _ => rfl) (fun _ _ => rfl) (removeFromOffMap state) y bm.entries
    rw [hrowgen] at hrow'
    -- the row the triple reads is the input row, processed
    cases hlk : lookupBy mtStateBEq y bm.entries with
    | none => rw [hlk] at hrow'; simp at hrow'
    | some om =>
      simp only [hlk, Option.map_some, Option.some.injEq] at hrow'
      have hlookup : lookupBy mtStateBEq y self.overlaps.entries = some om := by
        rw [← btreeRemove_lookup alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd mtState_totalOrd mtStateBEq
          mtStateBEq_iff mtState_cmpEq self.overlaps bm state o' hrm y hy]
        exact hlk
      -- the offset set is `setRemoveBy`-ed, so `state` is not in it
      rw [← hrow'] at hoff'
      have hmap := lookupBy_map_snd eqI64 (removeFromSet state) o₀ om.entries
      rw [show (removeFromOffMap state om).entries
          = om.entries.map (fun p => (p.1, removeFromSet state p.2)) from rfl, hmap] at hoff'
      cases hoff : lookupBy eqI64 o₀ om.entries with
      | none => rw [hoff] at hoff'; simp at hoff'
      | some ts =>
        rw [hoff] at hoff'
        simp only [Option.map_some, Option.some.injEq] at hoff'
        have hnd : ts.elems.Nodup := hwf.1 y om hlookup o₀ ts hoff
        rw [← hoff'] at hyts'
        exact absurd rfl
          (mem_setRemoveBy_nodup mtStateBEq mtStateBEq_iff state ts.elems hnd state hyts')

/-- **A deleted state does not occur as a target in the deletions' output** — the fold of
`deleteState_no_occurrence_target` over the disappeared states. -/
theorem transitionLoop1_no_occurs_target :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps →
      ∀ p : MTState, (∃ (y : MTState) (o : Std.I64), Triple r y p o) → p ∉ l := by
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
      refine deleteState_no_occurrence_target overlaps p ov1 h1 hwf ⟨y, o, ?_⟩
      exact transitionLoop1_subset tl { elems := tl } rfl ov1 r h2
        (deleteState_wf overlaps p ov1 h1 hwf) y p o htri
    · exact ih { elems := tl } rfl ov1 r h2 (deleteState_wf overlaps xd ov1 h1 hwf) p hp hmem'

/-- **The deletions preserve offset-`0` symmetry.** -/
theorem transitionLoop1_symm0 :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps →
      INV0 overlaps → INV0 r := by
  intro l iter hiter overlaps r h hwf hinv u v hv
  have hsub : Triple overlaps u v 0#i64 :=
    transitionLoop1_subset l iter hiter overlaps r h hwf u v 0#i64 hv
  have hu : u ∉ l :=
    transitionLoop1_no_occurs l iter hiter overlaps r h hwf u ⟨v, 0#i64, hv⟩
  have hv' : v ∉ l :=
    transitionLoop1_no_occurs_target l iter hiter overlaps r h hwf v ⟨u, 0#i64, hv⟩
  exact transitionLoop1_triple l iter hiter overlaps r h v u 0#i64 (hinv u v hsub) hv' hu

/-! ## §4 The whitelist removes no offset-`0` triple

`apply_whitelist_triple`'s obligation is stated at the offset the removal actually happens at
(`NotRemovedNeg`), and there is a *third* gate: `apply_whitelist` only removes through a slot whose
whitelist set `wos` contains the content element's tape number (`t.tape_no ∈ wos.elems.map (·.tape_no)`,
"the whitelist makes no claims at a slot whose state set is empty").  `OffsetZeroEmpty` says exactly
that the offset-`0` slots are empty (`validate_mutual_overlaps_for`'s `touch … 0` writes them back
with no content), so **no offset-`0` triple is ever removed** — which is stronger than `INV₀` and
needs no residue (unlike the old pairs' survival, `WhitelistOkNeg`). -/

/-- **The whitelist keeps every offset-`0` triple**, provided its offset-`0` slots are empty. -/
theorem apply_whitelist_zero_kept (self : TO) (wl : TO) (verbose : Bool) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.apply_whitelist self wl verbose = Result.ok r)
    (hempty : OffsetZeroEmpty wl)
    (s x : MTState) (ht : Triple self s x 0#i64) :
    Triple r s x 0#i64 :=
  apply_whitelist_triple_gate self wl verbose r h
    (fun source_state wrow hlk off wos hin t ht' hnot hgate => by
      refine ⟨fun _ ho => ?_, fun i hneg _ hi => ?_⟩
      · cases ho
        have he := hempty source_state wrow wos hlk hin
        rw [he] at hgate
        exact absurd hgate (by simp)
      · have hoff0 : off = 0#i64 := (neg_eq_zero_iff off i hneg).mp hi.symm
        subst hoff0
        have he := hempty source_state wrow wos hlk hin
        rw [he] at hgate
        exact absurd hgate (by simp))
    ht


/-! ## §5 The round preserves offset-`0` symmetry

The three steps §2–§4 now assemble: `transition_overlaps` is `determine_state_written` →
`create_optimizations` → the insertion phase (§2, `transitionLoop0_symm0`) → the deletions (§3) →
`apply_whitelist` (§4).  `Wf` of the phase's input is the fixpoint invariant the deletions' subset
lemma needs (the insertion phase's `Wf` is `TapeOverlapsRoundOccSpecs.insWf`), and `OffsetZeroEmpty`
of the round's whitelist is the hypothesis the round's keep side already carries
(`OffZeroAccWhitelistZeroSpecs`).  So `INV₀` is a *round* invariant, uniformly — no `mtStateBEq`
side conditions and no whitelist residue — which is what lets the fixpoint carry it and what makes
the offset-`0` mirror shapes free (`propagate_overlap_pos0_mirror`, `transitionLoop0_zero_mirror`).
-/

/-- **A round preserves offset-`0` symmetry** (`transition_overlaps`). -/
theorem transition_overlaps_symm0 (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf0 : Wf st.tape_overlaps)
    (hinv0 : INV0 st.tape_overlaps)
    (hempty : OffsetZeroEmpty val.whitelist_overlaps) :
    INV0 tof.tape_overlaps := by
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
  rw [hov] at h22
  have hwf1 : Wf ov1 :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.insWf self st verbose sw istm nrip0 iter0 nrip1 ov1
      (by rw [hiter0]) h22 hwf0
  rw [hiter0] at h22
  have hinv1 : INV0 ov1 :=
    transitionLoop0_symm0 istm sw.entries ({ entries := sw.entries }) rfl self nrip0
      st.tape_overlaps (nrip1, ov1) h22 hinv0
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  have hinv2 : INV0 ov2 :=
    transitionLoop1_symm0 val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems } :
        alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26 hwf1 hinv1
  -- the whitelist
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  rw [htof', htof]
  intro u v hv
  -- the pair is an offset-`0` triple of the deletions' output (the whitelist only removes)
  have hv2 : Triple ov2 u v 0#i64 :=
    AutomataBuilder.TapeOverlapsRoundOccSpecs.apply_whitelist_subset ov2 val.whitelist_overlaps
      verbose ov3 h30 u v 0#i64 hv
  -- … so its mirror is, and the whitelist removes nothing at offset `0`
  exact apply_whitelist_zero_kept ov2 val.whitelist_overlaps verbose ov3 h30 hempty v u
    (hinv2 u v hv2)


/-- **The round step for `INV₀`**, with the whitelist's empty offset-`0` slots *discharged*
(`WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations`): a round whose input is `Wf` and
offset-`0` symmetric has an offset-`0` symmetric output.  Nothing else — no whitelist residue, no
`mtStateBEq` side condition. -/
theorem round_symm0 (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf0 : Wf st.tape_overlaps)
    (hinv0 : INV0 st.tape_overlaps) :
    INV0 tof.tape_overlaps :=
  transition_overlaps_symm0 self st verbose sw val tof hsw hco h hwf0 hinv0
    (AutomataBuilder.WhitelistZeroSlotsSpecs.offsetZeroEmpty_createOptimizations st sw verbose
      val hco)

/-! ## §6 Shape C at offset `0`: the *written* state's row chains into the term's

Shapes A/B chain the term's row into the written state's row (call 2's two orientations); shapes C/D
chain the other way — an entry of the **written** state's row at offset `k` is inserted as
`(termState t, z, -. t.position + k)` (call 1's first orientation) and `(z, termState t, t.position)`
(its mirror).  At `t.position = k = 0` both land at offset `0`:

| shape | hypothesis | conclusion | whose lemma |
|---|---|---|---|
| C | `(out, z, 0)` | `(termState t, z, 0)` | `insert_overlaps_for_ins` (call 1, first orientation) |
| D | `(out, z, 0)` | `(z, termState t, 0)` | C swapped by `INV₀` (`transitionLoop0_symm0`), or call 1's mirror with `INV₀` |

C needs its own rung (it is not shape A's swap), and it is *cheaper* than B: only the first call's
`insert_overlaps_for` is involved, so the per-term step has just the loop's mutex test as a side
condition — no `mtStateBEq`/`HTME` hypotheses.  D then costs nothing over C, because `INV₀` is a
round invariant (`round_symm0`). -/

/-- **Shape C for a single `propagate_overlap` call**: at `off = 0`, an offset-`0` triple of the
*written* state's row is inherited by the term's row, `(termState t, z, 0)`.  Call 1's first
orientation (`TapeOverlapsTripleChainSpecs.insert_overlaps_for_ins`) followed by
`insertOverlapsFor_mono`/`validate_triple` to the end of the call. -/
theorem propagate_overlap_pos0_c (self : TO) (inp out : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self inp out off lo hi
      = Result.ok r)
    (hoff : off = 0#i64)
    (z : MTState)
    (htri : Triple self out z 0#i64)
    (hlo : lo.val ≤ 0) (hhi : 0 ≤ hi.val)
    (hmx : MutexL inp.tape_no inp.tape_cell_state 0#i64 z = false) :
    Triple r.2 inp z 0#i64 := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := v1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := v3
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  have hr : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14'
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
  rw [hr]
  have hss : ((off + 0#i64 : Result Std.I64) = Result.ok 0#i64) := by
    rw [hoff]
    exact AutomataBuilder.TapeOverlapsTripleChainZeroSpecs.zero_add_zero_i64
  have h1' : Triple self1 inp z 0#i64 :=
    AutomataBuilder.TapeOverlapsTripleChainSpecs.insert_overlaps_for_ins self inp out off lo hi
      (su, self1) h1 z 0#i64 0#i64 htri hss hlo hhi hmx
  have h2' : Triple self2 inp z 0#i64 :=
    AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self1 inp self2 h3 inp z 0#i64
      h1'
  have h3' : Triple self3 inp z 0#i64 :=
    AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsFor_mono self2 out inp i lo hi
      (tu, self3) h9 inp z 0#i64 h2'
  exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self3 inp self4 h11 inp z
    0#i64 h3'

/-- **The term loop, shape C**: keeps every triple, and for a term at position `0` chains the
written state's row at offset `0` into the term's row. -/
theorem transitionLoop0Loop0Loop0_c (self : MTB) (output_state : MTState) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.1 s x o) ∧
        (∀ (t : MTT), t ∈ l → t.position = 0#i64 →
            ∀ (z : MTState), Triple overlaps output_state z 0#i64 →
              self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
              MutexL (termState t).tape_no (termState t).tape_cell_state 0#i64 z = false →
              Triple r.2.1 (termState t) z 0#i64) ∧
        r.1 = self := by
  intro l
  induction l with
  | nil =>
    intro iter hrem ou overlaps r h
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun t ht => absurd ht (by simp), rfl⟩
  | cons xh rest ih =>
    intro iter hrem ou overlaps r h
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter xh rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have h1' : (⟨xh.state.1, xh.state.2⟩ : MTState) = inp := by
      simp only [automata.terms_multitape.MultiTapeState.new, Result.ok.injEq] at h1
      exact h1
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hmono := AutomataBuilder.TapeOverlapsTripleRoundSpecs.propagate_overlap_mono overlaps inp
      output_state toff self.leftmost_extent self.rightmost_extent (b, ov1) h5
    obtain ⟨hmono', hchain', hself⟩ := ih it' hrem' (ou || b) ov1 r h6
    refine ⟨fun s x o ht => hmono' s x o (hmono s x o ht), fun t ht hpos z htri hb1 hb2 hmx => ?_,
      hself⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · -- the visited term itself: call 1 chains the written state's row into its row
      have htoff : toff = 0#i64 := by
        rw [hpos] at h3
        exact Result.ok_injective (h3.symm.trans
          AutomataBuilder.TapeOverlapsTripleChainZeroSpecs.neg_zero_i64)
      have hts : termState t = inp := h1'
      refine hmono' (termState t) z 0#i64 ?_
      rw [hts]
      exact propagate_overlap_pos0_c overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) h5 htoff z htri hb1 hb2 (by simpa [hts] using hmx)
    · -- the tail: the head only grew slots
      exact hchain' t ht' hpos z (hmono output_state z 0#i64 htri) hb1 hb2 hmx

/-- **The per-product loop, shape C.** -/
theorem transitionLoop0Loop0_c (ismap : ProdMap) (output_state : MTState) :
    ∀ (l : List MTP), ∀ (iter : alloc.collections.btree.set.Iter MTP), iter.elems = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.2 s x o) ∧
        (∀ p ∈ l, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
            ∀ (z : MTState), Triple overlaps output_state z 0#i64 →
              self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
              MutexL (termState t).tape_no (termState t).tape_cell_state 0#i64 z = false →
              Triple r.2.2 (termState t) z 0#i64) ∧
        r.1 = self := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun p hp => absurd hp List.not_mem_nil, rfl⟩
  | cons x rest ih =>
    intro iter hiter self nr overlaps r h
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x rest hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, ov1, ou⟩ := v4
    have hit2 : it2 = { slice := x._terms.deref, i := 0#usize } :=
      Result.ok_injective (by rw [← h2]; exact AutomataBuilder.CompileTapesCombos.slice_iter_eq _)
    have hstep := transitionLoop0Loop0Loop0_c self output_state x._terms.val it2 (by
        rw [hit2]
        exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
          (AutomataBuilder.CompileTapesCombos.deref_val _))
      false overlaps (self1, ov1, ou) h4
    have hselfx : self1 = self := hstep.2.2
    have h5' : (if ou = true then
        (do
          let o1 ← alloc.collections.btree.map.BTreeMap.get
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd ismap output_state
          let o2 ← core.option.OptionShared0T.cloned
            (core.clone.CloneallocvecVec
              automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone) o1
          let affected_products ← core.option.Option.unwrap_or_default
            (alloc.vec.Vec.Insts.CoreDefaultDefault automata.terms_multitape.MultiTapeProduct) o2
          let iter3 ← core.slice.Slice.iter affected_products.deref
          let new_relevant_input_products1 ←
            automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop1
              iter3 nr
          automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            it1 self1 ismap new_relevant_input_products1 ov1 output_state)
        else automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
          it1 self1 ismap nr ov1 output_state) = Result.ok r := h5
    split at h5'
    · obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      obtain ⟨hmono, hkey, hself⟩ := ih it1 helems self1 nr1 ov1 r h15
      refine ⟨fun s x o ht => hmono s x o (hstep.1 s x o ht), fun p hp t ht hpos z htri hb1 hb2
        hmx => ?_, hself.trans hselfx⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono (termState t) z 0#i64
          (hstep.2.1 t ht hpos z htri hb1 hb2 hmx)
      · exact hkey p hp' t ht hpos z (hstep.1 output_state z 0#i64 htri) (by rw [hselfx]; exact hb1)
          (by rw [hselfx]; exact hb2) hmx
    · obtain ⟨hmono, hkey, hself⟩ := ih it1 helems self1 nr ov1 r h5'
      refine ⟨fun s x o ht => hmono s x o (hstep.1 s x o ht), fun p hp t ht hpos z htri hb1 hb2
        hmx => ?_, hself.trans hselfx⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono (termState t) z 0#i64
          (hstep.2.1 t ht hpos z htri hb1 hb2 hmx)
      · exact hkey p hp' t ht hpos z (hstep.1 output_state z 0#i64 htri) (by rw [hselfx]; exact hb1)
          (by rw [hselfx]; exact hb2) hmx

/-- **Shape C for the round's insertion phase** (`transition_overlaps_loop0`): an offset-`0` triple
of a written state's row chains into the row of a position-`0` term of any product writing it (and
the phase keeps every triple). -/
theorem transitionLoop0_zero_c (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2 s x o) ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps e.1 z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL (termState t).tape_no (termState t).tape_cell_state 0#i64 z = false →
            Triple r.2 (termState t) z 0#i64) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (MTState × BSSet)) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (nr, overlaps) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun e he => absurd he List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter self nr overlaps r h
    obtain ⟨st, ps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (some (st, ps), { entries := rest }) := by
      rw [show iter = ({ entries := ((st, ps) :: rest) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, nr1, ov1⟩ := v4
    have hit2 : it2 = ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) :=
      (Result.ok_injective (show Result.ok ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) = Result.ok it2 from h2)).symm
    have hstep := transitionLoop0Loop0_c ismap st ps.elems it2 (by rw [hit2]) self nr overlaps
      (self1, nr1, ov1) h4
    have hselfy : self1 = self := hstep.2.2
    obtain ⟨hmono, hkey⟩ := ih { entries := rest } rfl self1 nr1 ov1 r h5
    refine ⟨fun s x o ht => hmono s x o (hstep.1 s x o ht), fun e he p hp t ht hpos z htri hb1 hb2
      hmx => ?_⟩
    rcases List.mem_cons.mp he with heq | he'
    · subst heq
      exact hmono (termState t) z 0#i64
        (hstep.2.1 p hp t ht hpos z htri hb1 hb2 hmx)
    · exact hkey e he' p hp t ht hpos z (hstep.1 e.1 z 0#i64 htri)
        (by rw [hselfy]; exact hb1) (by rw [hselfy]; exact hb2) hmx


/-- **Shape D for the round's insertion phase**: the *mirror* of shape C, at offset `0` — an offset-`0`
triple of a written state's row gives `(z, termState t, 0)`.  C swapped by `INV₀`, which the phase
preserves (`transitionLoop0_symm0`), so this needs **no** `mtStateBEq`/`HTME` side condition (unlike
the direct route through `insert_overlaps_for_ins_mirror_pos0`). -/
theorem transitionLoop0_zero_d (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        INV0 overlaps →
        INV0 r.2 ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → t.position = 0#i64 →
          ∀ (z : MTState),
            Triple overlaps e.1 z 0#i64 →
            self.leftmost_extent.val ≤ 0 → 0 ≤ self.rightmost_extent.val →
            MutexL (termState t).tape_no (termState t).tape_cell_state 0#i64 z = false →
            Triple r.2 z (termState t) 0#i64) := by
  intro l iter hiter self nr overlaps r h hinv
  obtain ⟨-, hkey⟩ := transitionLoop0_zero_c ismap l iter hiter self nr overlaps r h
  refine ⟨transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv,
    fun e he p hp t ht hpos z htri hb1 hb2 hmx =>
      transitionLoop0_symm0 ismap l iter hiter self nr overlaps r h hinv (termState t) z
        (hkey e he p hp t ht hpos z htri hb1 hb2 hmx)⟩

end AutomataBuilder.TapeOverlapsTripleChainZeroMirrorSpecs
