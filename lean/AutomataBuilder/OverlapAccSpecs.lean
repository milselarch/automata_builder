/-
The overlap fixpoint's accumulator, at the triple level (handover item 2 of session 35, the part
that does not depend on `insert`'s equality branch).

`TapeOverlapsTripleRoundSpecs.triple_round_written` says what one round does to the relation;
`TapeOverlapsFSM::merge` (session 29's `fsm_merge_key`) needs, for each written cell, **one
mutex-free triple in *some* state of the FSM**.  Session 31's FINDING 1 showed that the per-state
`Good` cannot be preserved by a round (a product that is relevant now need not have been relevant
at the previous state), and proposed instead the *accumulator* form: the triple may live in any
state of the FSM, and `insert` only ever grows the state list, so the accumulator needs no round
reasoning at all in its step.

| item | content |
|---|---|
| `Acc ref sts` | **the accumulator**: every write `ref`'s relevant products make has a mutex-free triple in *some* state of the state list `sts` |
| `acc_mono` | a larger state list keeps it |
| `acc_insert` | **`TapeOverlapsFSM::insert` keeps it** (both branches of `fsm_insert_spec`) |
| `acc_of_carries` / `acc_push` | a state that carries the triple, appended by `insert`, establishes the accumulator |
| `Carries ref st` | the per-state form of `Acc` |
| `round_triple` | **the round's own contribution**: its result holds the triple (from `triple_round_written`, with the round's `states_written`/optimizations peeled from the call) |

Note the level of `round_triple`: the write conditions on `p` (`p ∈ relevant_input_products`,
satisfiable, `get … = some pw`, `lookupBy eqU16 tn pw.entries = some c`) do **not** produce a *term*
of `p`, so the triple is stated per term (`t ∈ p._terms.val`, with the term's own offset equation,
the mutex-freeness, the input state's non-disappearance and the whitelist obligation).  `Carries` is
the existential form the fixpoint wants, and supplying it — "every such product has a term whose
pair is mutex-free and whose input state survives, and the whitelist sanctions the survivor" — is
the semantic residue; it cannot come out of the container arithmetic.

### What is *not* here (the residue of the fixpoint, measured)

The loop `build_overlaps_fsm_loop` starts from `TapeOverlapsFSM::new tof0`, i.e. `fsm_states =
[tof0]`, and `Acc tof0 [tof0]` is **false** (the initial relation is only the void states').  So the
invariant has to be the disjunction `Acc ref fsm ∨ fsm.fsm_states.val = [tof0]`, and its step has
two cases:

* `Acc ref fsm`: `acc_insert` — done;
* `fsm.fsm_states.val = [tof0]`: the loop's first round produces `val` with `round_triple`, and
  `insert` either **appends** it (`acc_push`, done) or **keeps** the list — and in the kept case
  `fsm_states` stays `[tof0]`, the loop terminates on the next iteration (the round of `tof0` is
  the same `val` and `next_fsm_states` now records it), and the accumulator is lost.

The kept case is `find_state … = some index`, i.e. `Vec::iter().position` over
`TapeOverlapsFSMState::eq`, whose `BTreeSet::eq` (`FunsExternal.lean:2112`) is an **axiom**, as is
`Slice::Iter::position`.  So "the round's result is PartialEq-equal to `tof0` ⇒ `tof0`'s relation
already holds the triple" is not available at this modelling level; the fixpoint statement has to
carry it as a hypothesis (or the two container equalities have to be modelled first).  That is the
one remaining piece of `hkey`'s fixpoint.
-/
import AutomataBuilder.TapeOverlapsTripleRoundSpecs
import AutomataBuilder.OverlapKeyFSMSpecs
import AutomataBuilder.OverlapKeyWrittenSpecs
import AutomataBuilder.OverlapKeyOptimizationsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)

namespace AutomataBuilder.OverlapAccSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-! ## §1 The accumulator -/

/-- **The accumulator**: every write that `ref`'s relevant products make has a *mutex-free* triple
in some state of the FSM's state list.  That is what `TapeOverlapsFSM::merge`
(`OverlapKeyFSMSpecs.fsm_merge_key`) turns into `KeyMem` of the merged relation. -/
def Acc (ref : TOFSMState) (sts : List TOFSMState) : Prop :=
  ∀ (p : MTP) (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
    p ∈ ref.relevant_input_products.elems →
    automata.tape_overlaps.is_product_satisfiable p ref.tape_overlaps false = Result.ok true →
    automata.product_writes_map.ProductWritesMap.get ref.product_writes_map p
      = Result.ok (some pw) →
    lookupBy eqU16 tn pw.entries = some c →
    ∃ st ∈ sts, ∃ (x : MTState) (off : Std.I64),
      Triple st.tape_overlaps x (⟨tn, c⟩ : MTState) off ∧
        HTME x (⟨tn, c⟩ : MTState) off = Result.ok false

/-- A state that *is* the round's triple witness: the per-state form `Acc` consumes. -/
def Carries (ref : TOFSMState) (st : TOFSMState) : Prop :=
  ∀ (p : MTP) (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
    p ∈ ref.relevant_input_products.elems →
    automata.tape_overlaps.is_product_satisfiable p ref.tape_overlaps false = Result.ok true →
    automata.product_writes_map.ProductWritesMap.get ref.product_writes_map p
      = Result.ok (some pw) →
    lookupBy eqU16 tn pw.entries = some c →
    ∃ (x : MTState) (off : Std.I64),
      Triple st.tape_overlaps x (⟨tn, c⟩ : MTState) off ∧
        HTME x (⟨tn, c⟩ : MTState) off = Result.ok false

/-- **The accumulator is monotone in the state list.** -/
theorem acc_mono {ref : TOFSMState} {sts sts' : List TOFSMState}
    (hsub : ∀ st ∈ sts, st ∈ sts') (h : Acc ref sts) : Acc ref sts' := by
  intro p pw tn c hp hsat hget hlook
  obtain ⟨st, hst, hrest⟩ := h p pw tn c hp hsat hget hlook
  exact ⟨st, hsub st hst, hrest⟩

/-- **A carrying state makes the accumulator.** -/
theorem acc_of_carries {ref : TOFSMState} {sts : List TOFSMState} {st : TOFSMState}
    (hst : st ∈ sts) (h : Carries ref st) : Acc ref sts := by
  intro p pw tn c hp hsat hget hlook
  obtain ⟨x, off, htri, hmt⟩ := h p pw tn c hp hsat hget hlook
  exact ⟨st, hst, x, off, htri, hmt⟩

/-- **`insert` keeps the accumulator** (`fsm_insert_spec`: the state list is unchanged or gains the
inserted state at its end). -/
theorem acc_insert {ref : TOFSMState} {fsm : TOFSM} {idx : Std.Usize} {st : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx st = Result.ok (r, fsm'))
    (hacc : Acc ref fsm.fsm_states.val) :
    Acc ref fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx st r fsm' h
  · rw [hkeep]
    exact hacc
  · rw [hpush]
    exact acc_mono (fun s hs => List.mem_append_left _ hs) hacc

/-- **A `insert` that appends a carrying state establishes the accumulator** — the loop's first
round step in the branch where the round's state is new. -/
theorem acc_push {ref : TOFSMState} {fsm : TOFSM} {idx : Std.Usize} {st : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (hpush : fsm'.fsm_states.val = fsm.fsm_states.val ++ [st])
    (h : Carries ref st) :
    Acc ref fsm'.fsm_states.val :=
  acc_of_carries (by rw [hpush]; exact List.mem_append_right _ (List.mem_singleton_self st)) h

/-! ## §2 The round's contribution

`transition_overlaps` starts with `determine_state_written` and `create_optimizations`, so a caller
that has `transition_overlaps … = ok (Ok st')` can peel those two values and hand them to
`triple_round_written`.  The packaging below does the peeling, so the fixpoint's step never has to
unfold the round again. -/

/-- **The round's result holds a mutex-free triple** (`triple_round_written` with the round's own
`states_written` and optimizations peeled from the call). -/
theorem round_triple (self : MTB) (prev : TOFSMState) (verbose : Bool) (st' : TOFSMState)
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self prev verbose
      = Result.ok (core.result.Result.Ok st')) :
    ∃ (sw : SWMap) (opt : OptRes),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written prev verbose
          = Result.ok sw ∧
      automata.multi_tape_builder.MultiTapeBuilder.create_optimizations prev sw verbose
          = Result.ok (core.result.Result.Ok opt) ∧
      (∀ (p : MTP) (pw : WriteMap) (tn : Std.U16) (c : Std.U32) (t : MTT),
        p ∈ prev.relevant_input_products.elems →
        automata.tape_overlaps.is_product_satisfiable p prev.tape_overlaps false
            = Result.ok true →
        automata.product_writes_map.ProductWritesMap.get prev.product_writes_map p
            = Result.ok (some pw) →
        lookupBy eqU16 tn pw.entries = some c →
        t ∈ p._terms.val →
        ∀ (off : Std.I64),
          -. t.position = Result.ok off →
          HTME (termState t) (⟨tn, c⟩ : MTState) off = Result.ok false →
          termState t ∉ opt.disappeared_states.elems →
          (∀ (r₀ : TO) (source_state : MTState)
              (wrow : alloc.collections.btree.map.BTreeMap Std.I64 MTSSet
                alloc.alloc.Global),
            lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries
                = some wrow →
            ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries →
              ∀ (t' : MTState),
                Triple r₀ source_state t' off' → t' ∉ wos.elems →
                AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved source_state off'
                  t' (termState t) (⟨tn, c⟩ : MTState) off) →
          Triple st'.tape_overlaps (termState t) (⟨tn, c⟩ : MTState) off) := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  obtain ⟨sw, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  cases r with
  | Ok opt =>
    exact ⟨sw, opt, h14, h16, fun p pw tn c t hp hsat hget hlook ht off hneg hmt hnep hwl =>
      AutomataBuilder.TapeOverlapsTripleRoundSpecs.triple_round_written self prev verbose sw opt
        st' h14 h16 h p hp pw tn c hsat hget hlook t ht off hneg hmt hnep hwl⟩
  | Err e =>
    exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok] at h17
    rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        automata.tape_overlaps_fsm.TapeOverlapsFSMState
        (core.convert.FromSame automata.multi_tape_builder.CompileTapesError)
        (core.result.Result.Err e)
        = Result.ok (core.result.Result.Err e) from by
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind]
      rfl] at h17
    exact absurd (Result.ok_injective h17) (by simp)

end AutomataBuilder.OverlapAccSpecs
