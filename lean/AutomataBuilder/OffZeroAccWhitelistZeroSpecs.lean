/-
The keep-side residue in **sharp form**: the whitelist's sanction at the offset it removes at.

`OffZeroAccFixpointWfSpecs` reduced the fixpoint's hypotheses to `hwl : OldPairsKeepWl` (the
whitelist's sanction of a surviving old pair — `OffZeroAccSpecs.WhitelistOk`) and `hnew : NewPairs`.
`WhitelistOk` is the *offset-free* form of the removal lemma: its second conjunct excludes
`(t, source_state, ·)` at **every** offset, while `remove_overlaps_for` only ever removes
`(t, source_state, -. off)`.  As a residue that is too strong *and not payable*:

* `WhitelistOk val p q 0#i64` quantifies over an **arbitrary** relation `r₀`, so it says of the
  whitelist alone: "row `p`'s offset-`0` slot sanctions every state, and row `q`'s *every* slot
  contains `p`".  For a cross-tape pair that is false: `_insert_whitelisted_overlaps` inserts
  `(state_written, target_state, ·)` with `target_state` on `state_written`'s tape, so a state on
  another tape is never in all of `q`'s slots;
* so `pairClosedX_of_build_overlaps_fsm_wl` could only be applied to whitelists that sanction
  everything, which is the opposite of what a whitelist does.

This module restates the whole keep-side chain with the **sharp** hypothesis (`NotRemovedNeg`,
`TapeOverlapsTripleRemoveSpecs` §4, and `round_triple_keep_neg`,
`TapeOverlapsTripleRoundSpecs`): the second exclusion keeps its offset, so at `o = 0#i64` it reads
`-. off' = ok i → 0 = i → q ≠ source_state` — vacuous for every slot whose offset is not `0`
(`neg_eq_zero_iff`: the code's negation is the real `Neg<i64>`, zero-reflecting).

| lemma | content |
|---|---|
| `WhitelistOkNeg` / `OldPairsKeepWlNeg` | the round's keep-side residue, sharp form |
| `OffsetZeroEmpty` | the whitelist's content, *as far as it goes*: every offset-`0` slot is empty |
| `neg_eq_zero_iff` | `-. off = ok i → (i = 0 ↔ off = 0)` |
| `xTotal_keep_old_zero` / `xTotal_round_zero` | the round step for `XTotal`, from the sharp residue |
| `roundStepXW_of_rounds_zero` | **`RoundStepXW` from the round's success + the sharp residue** |
| `pairClosedX_of_build_overlaps_fsm_zero` | the assembly (ho‑63 item 1's `hwl`, sharpened) |

### Why the sharp residue is still not discharged here, and what will discharge it

`build_whitelist_overlaps` (`multi_tape_builder.rs:740`) only inserts with `write_offset != 0`, and
`insert_direct_overlap` writes exactly the slots `(src, off)` and `(tgt, -. off)` — so no slot ever
receives *content* at offset `0`.  But the offset-`0` slot is still **created** (empty):
`insert_direct_overlap` ends with `validate_mutual_overlaps_for src`, which does
`touch self src 0#i64` and writes the read set back — i.e. `(src, ⟨[]⟩)` appears in the whitelist.
Hence `OffsetZeroEmpty` below, *not* "no offset-`0` slot" (the latter is false).

An empty slot is harmless, but not for the reason `NotRemovedNeg` states: `apply_whitelist` gates
each removal on **two** tests (`tape_overlaps.rs:515-531`) — `t ∉ wos` *and*
`t.tape_no ∈ tapes(wos)` (the whitelist "makes no claims" at a slot whose state set is empty).  So
the sharp residue is payable exactly if the exclusion hypotheses also carry
`t.tape_no ∈ (wos.elems.map (·.tape_no))`:

* at a **nonzero** slot the exclusion is already vacuous at `o = 0#i64` (`neg_eq_zero_iff`) — the
  tape gate is not needed there;
* at an **offset-`0`** slot `wos` is empty (`OffsetZeroEmpty`), so `t.tape_no ∈ tapes(wos)` is
  false, and a tape-gated exclusion is vacuous too.

**Session 75 — superseded.**  `TapeOverlapsTripleChainZeroMirrorSpecs.apply_whitelist_zero_kept`
proves the statement outright (the removal needs the member's tape in the slot's set, and the
offset-`0` slots are empty), so the keep side carries **no residue** from session 75 on:
`OffZeroAccNewPairsInsXSpecs.round_triple_keep_zero` / `xTotal_keep_old_zero`.  The sharp-residue
material below is kept as the record of how the gate was found.

Threading that premise is a *mechanical* change of the four loop statements of
`TapeOverlapsTripleRemoveSpecs` §4 (`∀ t ∈ l, t ∉ wos → t.tape_no ∈ tapes(wos) → NotRemovedNeg …`),
the tape set of a loop iteration being the `closure_2` snapshot (`WTapeTapeInst`,
`snapshot_collect_wl`'s twin: `wot.val = wos.elems.map (·.tape_no)`), plus the same premise in
`round_triple_keep_neg`; after it, the round's keep side is *proved* from `OffsetZeroEmpty` alone
(a content fact of `build_whitelist_overlaps`).
-/
import AutomataBuilder.OffZeroAccFixpointWfSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)
open AutomataBuilder.OffZeroAccSpecs (StateMem XTotal Cohab xTotal_of_round)
open AutomataBuilder.OffZeroAccFixpointSpecs
  (OldPairsKeep OldPairsKeepWl NewPairs RoundStepXW round_peel InvX CounterBoundX)

namespace AutomataBuilder.OffZeroAccWhitelistZeroSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
  alloc.alloc.Global
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.collections.btree.set.BTreeSet automata.terms_multitape.MultiTapeProduct
    alloc.alloc.Global) alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations

/-! ## §1 The sharp residue, and the whitelist's content fact -/

/-- **The round's keep-side residue, sharp form**: the whitelist's exclusions are compared at the
offset `remove_overlaps_for` actually removes at.  `OffZeroAccSpecs.WhitelistOk` is the offset-free
form (strictly stronger, and not payable — see the module header). -/
def WhitelistOkNeg (val : OptRes) (p q : MTState) (o : Std.I64) : Prop :=
  ∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
    lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
    ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
      Triple r₀ source_state t' off' → t' ∉ wos.elems →
      AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off' t' p q o

/-- **The round keeps the old pairs, uniformly in the state**: a cross-tape pair present in both the
round's input and its output survives the deletions and is sanctioned by the whitelist at the offset
it is removed at (`WhitelistOkNeg`).  `OffZeroAccFixpointSpecs.OldPairsKeepWl`'s sharp form. -/
def OldPairsKeepWlNeg (self : MTB) (verbose : Bool) : Prop :=
  ∀ (st : TOFSMState) (sw : SWMap) (val : OptRes) (tof : TOFSMState),
    determine_state_written st verbose = Result.ok sw →
    create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val) →
    transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof) →
    ∀ (p q : MTState), StateMem tof.tape_overlaps p → StateMem tof.tape_overlaps q →
      p.tape_no ≠ q.tape_no → StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      WhitelistOkNeg val p q 0#i64

/-- **The whitelist's offset-`0` slots are empty.**  `build_whitelist_overlaps` only inserts with
`write_offset != 0` and `insert_direct_overlap` writes only `(src, off)`, `(tgt, -. off)`, so no slot
gets *content* at `0`; the offset-`0` slots that appear are the ones
`validate_mutual_overlaps_for`'s `touch self src 0#i64` writes back — i.e. empty.  (So "the
whitelist has no offset-`0` slot" is *false* — this is the fact that holds.) -/
def OffsetZeroEmpty (wl : TO) : Prop :=
  ∀ (st : MTState) (om : OffMap) (wos : MTSSet),
    lookupBy mtStateBEq st wl.overlaps.entries = some om →
    (0#i64, wos) ∈ om.entries → wos.elems = []

/-- **`-. off = ok i` is zero-reflecting.**  The code's negation is `IScalar.neg` (the real
`Neg<i64>`, `tryMk ty (- x.val)`), *not* the `FunsExternal` axioms, so this is `Int` arithmetic: with the
sharp residue, every `off' ≠ 0` slot is discharged by the exclusion being vacuous at `o = 0#i64`. -/
theorem neg_eq_zero_iff (off i : Std.I64) (h : (-. off : Result Std.I64) = Result.ok i) :
    (i = 0#i64 ↔ off = 0#i64) := by
  have hiv : (i = 0#i64) ↔ (i.val = 0) := by
    rw [Aeneas.Std.IScalar.eq_equiv]
    constructor
    · intro h'; rw [h']; rfl
    · intro h'; simpa using h'
  have hov : (off = 0#i64) ↔ (off.val = 0) := by
    rw [Aeneas.Std.IScalar.eq_equiv]
    constructor
    · intro h'; rw [h']; rfl
    · intro h'; simpa using h'
  have hv : i.val = -off.val := by
    have h2 : Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (-off.val)) Error.integerOverflow
        = Result.ok i := h
    have h3 := IScalar.tryMkOpt_eq IScalarTy.I64 (-off.val)
    cases hk : IScalar.tryMkOpt IScalarTy.I64 (-off.val) with
    | none => rw [hk] at h2; simp [Result.ofOption] at h2
    | some y =>
      rw [hk] at h2
      rw [hk] at h3
      obtain ⟨hyv, -⟩ := h3
      simp only [Result.ofOption, Result.ok.injEq] at h2
      rw [← h2]
      exact hyv
  rw [hiv, hov]
  omega

/-! ## §2 The round step -/

/-- **`XTotal` keeps the old pairs across a round**, sharp form: the whitelist's exclusions are
discharged by `WhitelistOkNeg` (`round_triple_keep_neg`, `TapeOverlapsTripleRoundSpecs`). -/
theorem xTotal_keep_old_zero (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : determine_state_written st verbose = Result.ok sw)
    (hco : create_optimizations st sw verbose = Result.ok (core.result.Result.Ok val))
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hx : XTotal st.tape_overlaps) :
    ∀ (p q : MTState), p.tape_no ≠ q.tape_no →
      StateMem st.tape_overlaps p → StateMem st.tape_overlaps q →
      p ∉ val.disappeared_states.elems → q ∉ val.disappeared_states.elems →
      WhitelistOkNeg val p q 0#i64 →
      Triple tof.tape_overlaps p q 0#i64 := by
  intro p q hne hp hq hpd hqd hwl
  exact AutomataBuilder.TapeOverlapsTripleRoundSpecs.round_triple_keep_neg self st verbose sw val
    tof hsw hco h p q 0#i64 (hx p q hp hq hne) hpd hqd
    (fun r₀ ss wrow hlk off' wos hin t' ht' hnot =>
      hwl r₀ ss wrow hlk off' wos hin t' ht' hnot)

/-- **One round of the fixpoint: `XTotal` in, `XTotal` out** — the `OldPairsKeepWl`-free form.  The
old pairs survive by §2 (the sharp whitelist sanction), the new ones are `NewPairs`. -/
theorem xTotal_round_zero (self : MTB) (verbose : Bool)
    (hwl : OldPairsKeepWlNeg self verbose) (hnew : NewPairs self verbose)
    {st tof : TOFSMState}
    (h : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) (hx : XTotal st.tape_overlaps) :
    XTotal tof.tape_overlaps := by
  obtain ⟨sw, val, hsw, hco⟩ := round_peel self st verbose tof h
  intro p q hp hq hne
  by_cases hsp : StateMem st.tape_overlaps p
  · by_cases hsq : StateMem st.tape_overlaps q
    · have hpd :=
        AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf p hp
      have hqd :=
        AutomataBuilder.TapeOverlapsRoundOccSpecs.round_disappeared_not_occurs self st verbose
          sw val tof hsw hco h hwf q hq
      exact xTotal_keep_old_zero self st verbose sw val tof hsw hco h hx p q hne hsp hsq hpd hqd
        (hwl st sw val tof hsw hco h p q hp hq hne hsp hsq)
    · exact hnew st sw val tof hsw hco h p q hp hq hne (Or.inr hsq)
  · exact hnew st sw val tof hsw hco h p q hp hq hne (Or.inl hsp)

/-- **The loop's per-state hypothesis** (`round_spec_wf`'s mirror for the sharp residue). -/
theorem round_spec_zero (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlNeg self verbose) (hnew : NewPairs self verbose) :
    ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val) ∧
        (Wf prev.tape_overlaps → XTotal prev.tape_overlaps → XTotal val.tape_overlaps) := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  exact ⟨val, hval, fun hwf hx => xTotal_round_zero self verbose hwl hnew hval hwf hx⟩

/-! ## §3 `RoundStepXW`, discharged from the round's success -/

/-- **`RoundStepXW` from the round's success** plus the sharp residue: the semantic half is §2, the
representation half is `TapeOverlapsWfWhitelistSpecs.round_wf`. -/
theorem roundStepXW_of_rounds_zero (self : MTB) (verbose : Bool)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlNeg self verbose) (hnew : NewPairs self verbose) :
    RoundStepXW self verbose := by
  intro prev
  obtain ⟨val, hval⟩ := hok prev
  refine ⟨val, hval, fun hwf hx => xTotal_round_zero self verbose hwl hnew hval hwf hx, ?_⟩
  intro hwf
  obtain ⟨sw, opt, hsw, hco⟩ := round_peel self prev verbose val hval
  exact AutomataBuilder.TapeOverlapsWfWhitelistSpecs.round_wf self prev verbose sw opt val hsw hco
    hval hwf

/-! ## §4 The assembly -/

/-- **The assembly with the sharp keep-side residue.**  The same as
`OffZeroAccFixpointWfSpecs.pairClosedX_of_build_overlaps_fsm_wl`, but `hwl` is
`OldPairsKeepWlNeg` — the payable form (see the module header: one tape premise away from being
discharged by `OffsetZeroEmpty`). -/
theorem pairClosedX_of_build_overlaps_fsm_zero {self : MTB} {verbose : Bool} {fsm : TOFSM}
    {mtsm : MTStatesMap} {pw : PWMap} {r w : TO} {mtsm0 : MTStatesMap}
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hx0 : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → XTotal initial.tape_overlaps)
    (hwf0 : Wf self.initial_overlaps)
    (hok : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hwl : OldPairsKeepWlNeg self verbose) (hnew : NewPairs self verbose)
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      InvX fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : automata.tape_overlaps_fsm.TapeOverlapsFSMError) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBoundX)
    (hco : Cohab mtsm fsm.fsm_states.val)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwlr : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : AutomataBuilder.OutputPathGlue.WritesWhitelisted mtsm pw) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosedX mtsm w pw :=
  AutomataBuilder.OffZeroAccFixpointSpecs.pairClosedX_of_build_overlaps_fsm_wf hres hx0 hwf0
    (roundStepXW_of_rounds_zero self verbose hok hwl hnew) hpos hins hsucc hco hmerge hwlr hw

end AutomataBuilder.OffZeroAccWhitelistZeroSpecs
