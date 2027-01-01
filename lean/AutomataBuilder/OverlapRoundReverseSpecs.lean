/-
The overlap analysis' **round** (`transition_overlaps`), backwards.

`OverlapKeyRoundSpecs.keyMem_transitionOverlaps` is the round's *survival* statement (a key that is
not a disappeared state stays a key).  The `hkeys`/`hws` chain needs the twin: **what a key of the
round's result is** — an old key (or, at the `Mentioned` level, an old key-or-row-member), a state
the round may create (`AllowedRound`), or a disappeared state.

The round is `determine_state_written` → `create_optimizations` → `loop0` (the insertions) →
`loop1` (the deletions) → `apply_whitelist` → `TapeOverlapsFSMState::create`, so the reverse
composition is

| lemma | content |
|---|---|
| `mentioned_transitionLoop0_rev` (§1) | the insertion phase: key level `transitionLoop0_keyMem` (`OverlapKeySourceSpecs`), triple level `transitionLoop0_target` (`TapeOverlapsTripleSourceRoundSpecs`) |
| `keyMem_transitionLoop1_rev_sharp` (§1) | **the deletions only remove keys** (`OverlapKeyReverseSpecs.keyMem_deleteState_rev` over the fold) |
| `mentioned_transitionLoop1_rev_sharp` (§1) | and they only remove mentions (triple level `transitionLoop1_subset`, where `Wf` enters) |
| **`mentioned_transitionOverlaps_rev_sharp`** (§2) | **the round**: a mentioned state of the result is mentioned by the input, or is `AllowedRound` — no `disappeared_states` disjunct (session 119) |
| `mentioned_transitionOverlaps_rev` (§2) | the same in the older three-disjunct form (`RoundCov`'s route consumes it; the third disjunct is vestigial) |
| `MentionedCovered` / `keysCovered_of_mentionedCovered` (§3) | the coverage predicate the fixpoint carries, and its key half (`KeysCovered`) |
| **`mentionedCovered_round_rev`** (§3) | **the fixpoint's induced step**: input relation + `AllowedRound` + `disappeared_states` covered ⟹ the result is covered |

The triple level is what makes this possible: `apply_whitelist` can *create* a key (its
`remove_overlaps_for`'s `touch_state` of a walked target, `OverlapKeyReverseSpecs.Mentioned`), so
the invariant that travels backwards can no longer be the key set alone.
-/
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.OverlapKeySourceSpecs
import AutomataBuilder.TapeOverlapsRoundOccSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned mentioned_of_keyMem mentioned_of_triple)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (RoundState AllowedRound)
open AutomataBuilder.TapeOverlapsSetNodupSpecs (Wf)

namespace AutomataBuilder.OverlapRoundReverseSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev MTSetIter := alloc.collections.btree.set.Iter MTState
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-! ## §1 The two relation-level phases -/

/-- **The insertion phase, backwards**: a mentioned state of `transition_overlaps_loop0`'s output
is mentioned by its input, or is a state the round may create.  (Key level:
`OverlapKeySourceSpecs.transitionLoop0_keyMem`; triple level:
`TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_target`.) -/
theorem mentioned_transitionLoop0_rev (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ s : MTState, Mentioned r.2 s → Mentioned overlaps s ∨ AllowedRound overlaps l s := by
  intro l iter hiter self nr overlaps r h s hm
  rcases hm with hk | ⟨s0, o, ht⟩
  · rcases AutomataBuilder.OverlapKeySourceSpecs.transitionLoop0_keyMem ismap l iter hiter self nr
      overlaps r h s hk with h' | h'
    · exact Or.inl (mentioned_of_keyMem h')
    · exact Or.inr h'
  · rcases AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_target ismap l iter
      hiter self nr overlaps r h s0 s o ht with h' | h'
    · exact Or.inl (mentioned_of_triple h')
    · exact Or.inr h'

/-- **The disposal loop only removes keys** (session 119): `transition_overlaps_loop1` is a fold of
`delete_state`, whose write-back is the input's binding list with one row dropped and the deleted
state removed from every row's set (`TapeOverlapsSetNodupSpecs.deleteState_rows`), so no key can
appear — `OverlapKeyReverseSpecs.keyMem_deleteState_rev` composes over the fold.  In particular the
`∨ s ∈ l` disjunct of `OverlapKeyReverseSpecs.keyMem_transitionLoop1_rev` is **not** needed: the
induction hypothesis below is applied to the same `s` it is handed. -/
theorem keyMem_transitionLoop1_rev_sharp :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      ∀ s : MTState, KeyMem r s → KeyMem overlaps s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : MTSetIter) = Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } : MTSetIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : overlaps = r := Result.ok_injective h
    rw [← hoi] at hm
    exact hm
  | cons x tl ih =>
    intro iter hiter overlaps r h s hm
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : MTSetIter) = Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } : MTSetIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact AutomataBuilder.OverlapKeyReverseSpecs.keyMem_deleteState_rev overlaps x ov1 h1
      (ih { elems := tl } rfl ov1 r h2 s hm)

/-- **The deletions, backwards, sharply**: a mentioned state of `transition_overlaps_loop1`'s
output is mentioned by its input — nothing is gained.  (Key level:
`keyMem_transitionLoop1_rev_sharp`; triple level:
`TapeOverlapsRoundOccSpecs.transitionLoop1_subset`, which is where `Wf` enters.) -/
theorem mentioned_transitionLoop1_rev_sharp :
    ∀ (l : List MTState), ∀ (iter : MTSetIter), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      Wf overlaps →
      ∀ s : MTState, Mentioned r s → Mentioned overlaps s := by
  intro l iter hiter overlaps r h hwf s hm
  rcases hm with hk | ⟨s0, o, ht⟩
  · exact mentioned_of_keyMem
      (keyMem_transitionLoop1_rev_sharp l iter hiter overlaps r h s hk)
  · exact mentioned_of_triple
      (AutomataBuilder.TapeOverlapsRoundOccSpecs.transitionLoop1_subset l iter hiter overlaps r h
        hwf s0 s o ht)

/-! ## §2 The round -/

/-- **The round, backwards**: every state the round's result mentions is mentioned by the state's
stored relation, or is a state the round may create (`AllowedRound`).  This is the dual of
`OverlapKeyRoundSpecs.keyMem_transitionOverlaps`, with the same peel; the deletion phase contributes
nothing (`mentioned_transitionLoop1_rev_sharp`), which is why no `disappeared_states` disjunct
appears — session 119's finding. -/
theorem mentioned_transitionOverlaps_rev_sharp (self : MTB) (st : TOFSMState) (verbose : Bool)
    (sw : SWMap) (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) :
    ∀ s : MTState, Mentioned tof.tape_overlaps s →
      Mentioned st.tape_overlaps s ∨ AllowedRound st.tape_overlaps sw.entries s := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  -- `prev_overlaps` is the state's stored relation, the clone is the identity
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
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := by
    rw [hswv] at h20
    exact (Result.ok_injective h20).symm
  rw [hiter0] at h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } : MTSetIter) :=
    (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ⟨ov3, nrip1, v1, as_⟩ := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by
    simpa using (Result.ok_injective h33).symm
  rw [htof', htof]
  intro s hm
  -- `apply_whitelist`, then the deletions, then the insertion phase
  have h1' : Mentioned ov2 s :=
    AutomataBuilder.OverlapKeyReverseSpecs.mentioned_apply_whitelist_rev ov2
      val.whitelist_overlaps verbose ov3 h30 s hm
  have hwf1 : Wf ov1 :=
    AutomataBuilder.TapeOverlapsWfInsertSpecs.wf_transitionLoop0 istm sw.entries
      ({ entries := sw.entries }) rfl self nrip0 ov (nrip1, ov1) h22 (by rw [hov]; exact hwf)
  have h2' := mentioned_transitionLoop1_rev_sharp val.disappeared_states.elems
    ({ elems := val.disappeared_states.elems }) rfl ov1 ov2 h26 hwf1 s h1'
  rcases mentioned_transitionLoop0_rev istm sw.entries ({ entries := sw.entries }) rfl self nrip0
    ov (nrip1, ov1) h22 s h2' with h3' | h3'
  · exact Or.inl (by rw [← hov]; exact h3')
  · exact Or.inr (by rw [← hov]; exact h3')

/-- The **three-disjunct form** of the round's reverse, kept for `OverlapCovFixpointSpecs`'s
`RoundCov` route: the `disappeared_states` disjunct is vestigial — a deletion cannot mention a state
(`mentioned_transitionOverlaps_rev_sharp`). -/
theorem mentioned_transitionOverlaps_rev (self : MTB) (st : TOFSMState) (verbose : Bool)
    (sw : SWMap) (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps) :
    ∀ s : MTState, Mentioned tof.tape_overlaps s →
      Mentioned st.tape_overlaps s ∨ AllowedRound st.tape_overlaps sw.entries s
        ∨ s ∈ val.disappeared_states.elems := by
  intro s hm
  rcases mentioned_transitionOverlaps_rev_sharp self st verbose sw val tof hsw hco h hwf s hm
    with h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')

/-! ## §3 The fixpoint's inductive step -/

abbrev PWMap := AutomataBuilder.OverlapKeySourceSpecs.PWMap

/-- **Coverage of a relation's mentioned states**: a `KeysCovered` that also covers the row
members (the states the products write).  This is the form the fixpoint over rounds has to carry
— `KeysCovered` alone cannot travel backwards through `apply_whitelist`
(`OverlapKeyReverseSpecs`'s finding). -/
def MentionedCovered (pw : PWMap) (r : TO) : Prop :=
  ∀ s : MTState, Mentioned r s → lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state

/-- `KeysCovered` is the key half of `MentionedCovered`. -/
theorem keysCovered_of_mentionedCovered {pw : PWMap} {r : TO}
    (h : MentionedCovered pw r) : AutomataBuilder.OverlapKeySourceSpecs.KeysCovered pw r :=
  fun s hs => h s (mentioned_of_keyMem hs)

/-- **The round's induced step.**  If the round's input relation, the states the round may create
and the states it deletes are all covered, then so is everything the round's result mentions.  This
is the step a fixpoint over `transition_overlaps` runs: the three hypotheses are the fixpoint's
invariants (`hkeys`-and-row-members at the current state, the round's `AllowedRound` set, and the
`disappeared_states` of the round that just ran). -/
theorem mentionedCovered_round_rev (self : MTB) (st : TOFSMState) (verbose : Bool)
    (sw : SWMap) (val : OptRes) (tof : TOFSMState) (pw : PWMap)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    (hwf : Wf st.tape_overlaps)
    (hin : MentionedCovered pw st.tape_overlaps)
    (hallow : ∀ s : MTState, AllowedRound st.tape_overlaps sw.entries s →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state)
    (hdis : ∀ s : MTState, s ∈ val.disappeared_states.elems →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state) :
    MentionedCovered pw tof.tape_overlaps := by
  intro s hs
  rcases mentioned_transitionOverlaps_rev self st verbose sw val tof hsw hco h hwf s hs with
    h' | h' | h'
  · exact hin s h'
  · exact hallow s h'
  · exact hdis s h'

end AutomataBuilder.OverlapRoundReverseSpecs
