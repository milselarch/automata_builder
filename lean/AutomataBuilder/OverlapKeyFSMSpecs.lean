/-
The overlap analysis' *fixpoint*, at the key level.

`OverlapKeyRoundSpecs` (sessions 27–28) finished the round: `keyMem_transitionOverlaps` says
that every written state which a product with a term writes is a key of the round's result, and
that every key which is not a disappeared state survives it; `keyMem_create_whitelist_for_offset`
says the final projection into the whitelist keeps every key.  What was left of `hkey`
(`OverlapKeySpecs.exists_statesClosed_get_states_for_tape`, i.e. `StatesClosed`) were the two
container-level things a *loop over rounds* does on top of that:

1. `TapeOverlapsFSM::{new, get_state, insert}` — the FSM's storage steps.  `insert` appends the
   round's new state at the end of `fsm_states` (fresh branch) or leaves the FSM alone
   (already-present branch), so the FSM's key set only ever grows;
2. `TapeOverlapsFSM::merge` — `merge_loop` collects the states' relations into a `Vec`
   (`LoopSpecsMerge.merge_loop_content_spec`) and `TapeOverlaps::merge` unions them row by row
   with `insert_direct_overlap`, so every mutex-free triple of every state's relation contributes
   its two states to the merged relation's key set.

The honest form of `merge`'s key statement is at the level of *triples*, not of keys: a state
with a row but only empty offset sets keeps no trace in the merged relation (`merge` only inserts
the (source, target, offset) triples), and a mutually exclusive pair is dropped by
`insert_direct_overlap` itself.  So `tapeOverlaps_merge_key` reads: *for every mutex-free triple
`(source, target, offset)` of every input relation, `source` and `target` are keys of the merge*.
The residue that leaves for `hkey` is exactly "a written state keeps a mutex-free triple", which
is an offset-level statement about the round (see the module's §8 note).

| lemma | content |
|---|---|
| `tapeOverlaps_new_no_key` | a fresh relation has no keys |
| `mergeLoop0Loop0Loop0Loop0_key` | one target state: accumulator keys survive, a mutex-free triple's two states are keys |
| `mergeLoop0Loop0Loop0_key` | the offset map: the same, uniformly over the walked sets |
| `mergeLoop0Loop0_key` | the source map: the same, uniformly over the walked rows |
| `mergeLoop0_key` | the collect loop: the same, uniformly over the input relations |
| `tapeOverlaps_merge_key` (§3) | **`TapeOverlaps::merge`, at `lookupBy`/`KeyMem`** |
| `fsm_merge_key` (§4) | **`TapeOverlapsFSM::merge`: the same for every state of the FSM** |
| `fsm_get_state_spec` (§5) | `get_state` is a `Vec` read: `ok fsm_states.val[idx]?` |
| `fsm_propagate_frame` (§5) | `propagate_to_prod_to_fsm_states` does not touch `fsm_states` |
| `fsm_new_states` (§5) | `new` starts from `fsm_states = [initial]` |
| `fsm_insert_fresh` / `fsm_insert_present` (§6) | `insert`: the fresh branch appends the state at the end, the present branch returns the FSM unchanged (`updated = false`) |
| `fsmKeyMem_insert` (§6) | **`FSMKeyMem` survives `insert`** |
| `build_overlaps_fsm_loop_key` (§7) | **the fixpoint**: what a round inserts is in the final FSM |

### §7: the next step (stated, not yet proved)

The pieces above are exactly what the fixpoint induction consumes.  The statement to prove
(`dspec_induction` on `build_overlaps_fsm_loop`, whose `verbose` flag duplicates the body):

```lean
theorem build_overlaps_fsm_loop_good (self : MTB) (Good : TOFSMState → Prop)
    (hround : ∀ prev tof, transition_overlaps self prev verbose = ok (Ok tof) → Good prev → Good tof)
    (round_no : Usize) (fsm : TOFSM) (prev_idx : Usize)
    (hinv : ∀ st ∈ fsm.fsm_states.val, Good st) :
    Std.WP.dspec (build_overlaps_fsm_loop <the round's fixed arguments> fsm prev_idx round_no)
      (fun res => ∀ fsm', res = ok (Ok fsm') → ∀ st ∈ fsm'.fsm_states.val, Good st)
```

The step: `get_state` gives `prev ∈ fsm.fsm_states.val` (`fsm_get_state_mem`) hence `Good prev`;
`transition_overlaps` gives `Good tof` (`hround`); `insert` either keeps the FSM
(`fsm_insert_spec`, left) or appends `tof` (`fsm_insert_spec`, right), and `Good` of the old states
is preserved because membership in `fsm_states.val` is (both branches of `fsm_insert_spec`).
Then `dspec_induction`'s hypothesis applies at the FSM the recursion continues with.

The `Good` this is to be instantiated at (the residue of `hkey`) is *not* "the write states are
keys" (that fails for rounds other than the one that wrote them), but the per-state form

```lean
Good st := ∀ (p : MTProduct) (pw : BTreeMap U16 U32),
  lookupBy … p st.product_writes_map.entries = some pw → p ∈ st.relevant_input_products.elems →
  ∀ tn c, lookupBy eqU16 tn pw.entries = some c → KeyMem st.tape_overlaps ⟨tn, c⟩
```

whose preservation is `keyMem_transitionOverlaps` (the round's insertion phase, for `p` with
terms) **plus** the fact that `create_optimizations`'s `new_relevant_input_products` is contained
in the previous state's `relevant_input_products` and that the still-relevant products' write
maps do not change — both read off `determine_state_written`/`create_optimizations`, which are the
next session's work.  Then §4 (`fsm_merge_key`) transports the key to the merged relation and
`keyMem_create_whitelist_for_offset` (§6 of `OverlapKeyRoundSpecs`) to the whitelist.
-/
import AutomataBuilder.OverlapKeyRoundSpecs
import AutomataBuilder.LoopSpecsMerge

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf keysMem_iff_mem mem_of_lookupBy)

namespace AutomataBuilder.OverlapKeyFSMSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev MTProduct := automata.terms_multitape.MultiTapeProduct
abbrev BTreeIter := alloc.collections.btree.map.Iter

/-- The `&Vec`-instance of `IntoIterator` that `TapeOverlaps::merge` is called at. -/
abbrev TOInst :=
  SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter TO alloc.alloc.Global

/-- The mutual-exclusion test the union's innermost step performs. -/
abbrev HTME (src tgt : MTState) (off : Std.I64) : Result Bool :=
  automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion src tgt off

/-! ## §1 A fresh relation has no keys -/

theorem tapeOverlaps_new_no_key (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.new = Result.ok r) (s : MTState) :
    ¬ KeyMem r s := by
  unfold automata.tape_overlaps.TapeOverlaps.new at h
  obtain ⟨bm, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hbm : bm = ({ entries := [] } :
      alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global) := by
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, Result.ok.injEq] at h1
    exact h1.symm
  have hr : r = { overlaps := bm } := (Result.ok_injective h2).symm
  subst hr
  rw [hbm]
  rintro ⟨m, hm⟩
  simp [lookupBy] at hm

/-! ## §2 The four merge loops of `TapeOverlaps::merge`

Every level of the union ultimately calls `insert_direct_overlap source target offset`: in the
mutex-free branch it `touch`es both states (so both become keys, see
`OverlapKeySpecs.keyMem_insertDirectOverlap_of_no_mutex`), in the mutex branch it does nothing at
all (`keyMem_insertDirectOverlap_of_mutex`).  Hence each level keeps the accumulator's keys and
adds the two states of every mutex-free triple it walks. -/

/-- **One target state**: the set walk of a single offset slot. -/
theorem mergeLoop0Loop0Loop0Loop0_key :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState),
      iter.elems = l → ∀ (new_overlaps : TO) (source_state : MTState) (offset : Std.I64)
        (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0 iter new_overlaps
            source_state offset = Result.ok r →
        (∀ s, KeyMem new_overlaps s → KeyMem r s) ∧
        (∀ x ∈ l, HTME source_state x offset = Result.ok false →
            KeyMem r source_state ∧ KeyMem r x) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state offset r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s hs => hs, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x tl ih =>
    intro iter hiter new_overlaps source_state offset r h
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0_loop0.eq_1] at h
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, no1⟩ := v1
    obtain ⟨hmono, htri⟩ := ih it1 hiter1 no1 source_state offset r h2
    constructor
    · intro s hs
      exact hmono s
        (AutomataBuilder.OverlapKeyLoopSpecs.keyMem_insertDirectOverlap_old new_overlaps
          source_state x offset (b1, no1) h1 hs)
    · intro y hy hmt
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hiff :=
          AutomataBuilder.OverlapKeySpecs.keyMem_insertDirectOverlap_of_no_mutex new_overlaps
            source_state y offset hmt (b1, no1) h1
        exact ⟨hmono source_state ((hiff source_state).mpr (Or.inr (Or.inl rfl))),
          hmono y ((hiff y).mpr (Or.inr (Or.inr rfl)))⟩
      · exact htri y hy' hmt

abbrev OffIter := BTreeIter Std.I64 MTSSet
abbrev SrcIter := BTreeIter MTState OffMap

/-- **One source state**: the walk of its offset map. -/
theorem mergeLoop0Loop0Loop0_key :
    ∀ (l : List (Std.I64 × MTSSet)), ∀ (iter : OffIter), iter.entries = l →
      ∀ (new_overlaps : TO) (source_state : MTState) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0 iter new_overlaps
            source_state = Result.ok r →
        (∀ s, KeyMem new_overlaps s → KeyMem r s) ∧
        (∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ l → ∀ x ∈ ts.elems,
            HTME source_state x off = Result.ok false →
            KeyMem r source_state ∧ KeyMem r x) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps source_state r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (Std.I64 × MTSSet)) }) := by
      rw [show iter = ({ entries := ([] : List (Std.I64 × MTSSet)) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s hs => hs, fun off ts hmem => absurd hmem List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter new_overlaps source_state r h
    obtain ⟨off0, ss⟩ := kv
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (off0, ss), { entries := rest }) := by
      rw [show iter = ({ entries := ((off0, ss) :: rest) } : OffIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2 = ({ elems := ss.elems } : alloc.collections.btree.set.Iter MTState) :=
      (Result.ok_injective h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih { entries := rest } rfl no1 source_state r h5
    have hinner := mergeLoop0Loop0Loop0Loop0_key ss.elems it2 (by rw [hit2]) new_overlaps
      source_state off0 no1 h4
    constructor
    · intro s hs
      exact hmono s (hinner.1 s hs)
    · intro off ts hmem x hx hmt
      rcases List.mem_cons.mp hmem with heq | hmem'
      · injection heq with hoff hts
        subst hoff
        subst hts
        obtain ⟨h1, h2⟩ := hinner.2 x hx hmt
        exact ⟨hmono source_state h1, hmono x h2⟩
      · exact htri off ts hmem' x hx hmt

/-- **The source map**: the walk of the relation's keys. -/
theorem mergeLoop0Loop0_key :
    ∀ (l : List (MTState × OffMap)), ∀ (iter : SrcIter), iter.entries = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0 iter new_overlaps
            = Result.ok r →
        (∀ s, KeyMem new_overlaps s → KeyMem r s) ∧
        (∀ (src : MTState) (om : OffMap), (src, om) ∈ l →
          ∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ om.entries → ∀ x ∈ ts.elems,
            HTME src x off = Result.ok false → KeyMem r src ∧ KeyMem r x) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter new_overlaps r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (none, { entries := ([] : List (MTState × OffMap)) }) := by
      rw [show iter = ({ entries := ([] : List (MTState × OffMap)) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ⟨fun s hs => hs, fun src om hmem => absurd hmem List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter new_overlaps r h
    obtain ⟨src0, om0⟩ := kv
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0_loop0.eq_1] at h
    have hnext : alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        iter = Result.ok (some (src0, om0), { entries := rest }) := by
      rw [show iter = ({ entries := ((src0, om0) :: rest) } : SrcIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2 = ({ entries := om0.entries } : OffIter) := (Result.ok_injective h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih { entries := rest } rfl no1 r h5
    have hinner := mergeLoop0Loop0Loop0_key om0.entries it2 (by rw [hit2]) new_overlaps src0
      no1 h4
    constructor
    · intro s hs
      exact hmono s (hinner.1 s hs)
    · intro src om hmem off ts hts x hx hmt
      rcases List.mem_cons.mp hmem with heq | hmem'
      · injection heq with hsrc hom
        subst hsrc
        subst hom
        obtain ⟨h1, h2⟩ := hinner.2 off ts hts x hx hmt
        exact ⟨hmono src h1, hmono x h2⟩
      · exact htri src om hmem' off ts hts x hx hmt

/-- **The collect loop**: the walk over the collected relations. -/
theorem mergeLoop0_key :
    ∀ (l : List TO), ∀ (it : core.slice.iter.Iter TO),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (new_overlaps : TO) (r : TO),
        automata.tape_overlaps.TapeOverlaps.merge_loop0 TOInst it new_overlaps = Result.ok r →
        (∀ s, KeyMem new_overlaps s → KeyMem r s) ∧
        (∀ t ∈ l, ∀ (src : MTState) (om : OffMap), (src, om) ∈ t.overlaps.entries →
          ∀ (off : Std.I64) (ts : MTSSet), (off, ts) ∈ om.entries → ∀ x ∈ ts.elems,
            HTME src x off = Result.ok false → KeyMem r src ∧ KeyMem r x) := by
  intro l
  induction l with
  | nil =>
    intro it hit new_overlaps r h
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1] at h
    have hnext : TOInst.iteratorInst.next it = Result.ok (none, it) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rename_i hlt
        have hpos := AutomataBuilder.LoopSpecs.remaining_length_pos it hlt
        rw [hit] at hpos
        simp at hpos
      · rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    exact ⟨fun s hs => by rw [← Result.ok_injective h]; exact hs,
      fun t ht => absurd ht List.not_mem_nil⟩
  | cons x tl ih =>
    intro it hit new_overlaps r h
    obtain ⟨it1, hnext, hrem⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons it x tl hit
    rw [automata.tape_overlaps.TapeOverlaps.merge_loop0.eq_1] at h
    rw [show TOInst.iteratorInst.next it = Result.ok (some x, it1) from hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hit2 : it2.entries = x.overlaps.entries := by
      unfold alloc.collections.btree.map.BTreeMap.iter at h2
      simp only [Result.ok.injEq] at h2
      exact (congrArg (fun (m : SrcIter) => m.entries) h2).symm
    obtain ⟨no1, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨hmono, htri⟩ := ih it1 hrem no1 r h5
    have hinner := mergeLoop0Loop0_key x.overlaps.entries it2 hit2 new_overlaps no1 h4
    constructor
    · intro s hs
      exact hmono s (hinner.1 s hs)
    · intro t ht src om hom off ts hts y hy hmt
      rcases List.mem_cons.mp ht with rfl | ht'
      · obtain ⟨h1, h2⟩ := hinner.2 src om hom off ts hts y hy hmt
        exact ⟨hmono src h1, hmono y h2⟩
      · exact htri t ht' src om hom off ts hts y hy hmt

/-! ## §3 `TapeOverlaps::merge`

`merge` starts from the empty relation (`new`) and unions the collected relations.  The key-level
content is therefore: every mutex-free triple of every input relation contributes both of its
states as keys. -/

theorem eqI64_true_iff (a b : Std.I64) : eqI64 a b = true ↔ a = b := by
  simp only [AutomataBuilder.MapSpecs.eqI64, decide_eq_true_eq]
  exact ⟨fun h => IScalar.eq_of_val_eq h, fun h => by rw [h]⟩

theorem tapeOverlaps_merge_key (v : alloc.vec.Vec TO) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.merge TOInst v = Result.ok r) :
    ∀ t ∈ v.val, ∀ (src : MTState) (om : OffMap),
      lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq src t.overlaps.entries = some om →
      ∀ (off : Std.I64) (ts : MTSSet), lookupBy eqI64 off om.entries = some ts →
        ∀ x ∈ ts.elems, HTME src x off = Result.ok false → KeyMem r src ∧ KeyMem r x := by
  unfold automata.tape_overlaps.TapeOverlaps.merge at h
  obtain ⟨no, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  have hiter : iter = (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) := by
    simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      Result.ok.injEq] at h3
    exact h3.symm
  rw [hiter] at h4
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref v, 0⟩ : core.slice.iter.Iter TO) = v.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  intro t ht src om hom off ts hts x hx hmt
  exact (mergeLoop0_key v.val ⟨alloc.vec.Vec.deref v, 0⟩ hrem no r h4).2 t ht src om
    (mem_of_lookupBy _ AutomataBuilder.KeyEqSpecs.mtStateBEq_iff src hom) off ts
    (mem_of_lookupBy _ eqI64_true_iff off hts) x hx hmt

/-! ## §4 `TapeOverlapsFSM::merge`

`merge` collects the states' relations (`LoopSpecsMerge.merge_loop_content_spec`) and hands the
resulting `Vec` to `TapeOverlaps::merge`, so §3 applies to every state's relation. -/

/-- Turn a `dspec` into a value equation: a `dspec` computation that lands on `ok v` satisfies
its postcondition at `v`. -/
theorem dspec_value {α : Type _} {m : Result α} {p : Std.WP.Post α}
    (h : Std.WP.dspec m p) {v : α} (hm : m = Result.ok v) : p v := by
  revert h hm
  refine Result.cases m ?_ ?_ ?_
  · intro w h hm
    have hwv : w = v := Result.ok_injective hm
    subst hwv
    exact (Std.WP.dspec_ok w).mp h
  · intro e k h hm
    exact absurd h (Std.WP.dspec_vis e k).mp
  · intro h hm
    exact absurd hm (by simp)

theorem fsm_merge_key (self : TOFSM) (r : TO)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge self = Result.ok r) :
    ∀ st ∈ self.fsm_states.val, ∀ (src : MTState) (om : OffMap),
      lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq src st.tape_overlaps.overlaps.entries
        = some om →
      ∀ (off : Std.I64) (ts : MTSSet), lookupBy eqI64 off om.entries = some ts →
        ∀ x ∈ ts.elems, HTME src x off = Result.ok false → KeyMem r src ∧ KeyMem r x := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.merge at h
  -- the first step is `let s := Vec.deref self.fsm_states`, then `Slice::iter s`
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hiter : iter =
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ : core.slice.iter.Iter TOFSMState) := by
    unfold core.slice.Slice.iter at h3
    simp only [Result.ok.injEq] at h3
    exact h3.symm
  rw [hiter] at h4
  obtain ⟨ov, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
        core.slice.iter.Iter TOFSMState) = self.fsm_states.val := by
    simp [AutomataBuilder.LoopSpecs.remaining, alloc.vec.Vec.deref]
  have hbound : (alloc.vec.Vec.new TO).val.length +
      (AutomataBuilder.LoopSpecs.remaining
        (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
          core.slice.iter.Iter TOFSMState)).length ≤ Std.Usize.max := by
    rw [hrem]
    have := self.fsm_states.property
    simp
  have hspec := AutomataBuilder.LoopSpecs.merge_loop_content_spec
    (⟨alloc.vec.Vec.deref self.fsm_states, 0⟩ :
      core.slice.iter.Iter TOFSMState) (alloc.vec.Vec.new TO) hbound
  have hov : ov.val = (self.fsm_states.val).map (fun st => st.tape_overlaps) := by
    have h := dspec_value hspec h5
    rwa [hrem] at h
  have hmem : ∀ st ∈ self.fsm_states.val, st.tape_overlaps ∈ ov.val := by
    intro st hst
    rw [hov]
    exact List.mem_map_of_mem (f := fun st => st.tape_overlaps) hst
  intro st hst src om hom off ts hts x hx hmt
  exact tapeOverlaps_merge_key ov r h6 st.tape_overlaps (hmem st hst) src om hom off ts hts
    x hx hmt

/-! ## §5 The FSM's storage steps: `get_state`, `propagate_to_prod_to_fsm_states`, `new` -/

/-- `get_state` is a `Vec` read. -/
theorem fsm_get_state_spec (self : TOFSM) (i : Std.Usize) :
    automata.tape_overlaps_fsm.TapeOverlapsFSM.get_state self i
      = Result.ok ((self.fsm_states.val)[i.val]?) := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.get_state
  simp [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref,
    Slice.getElem?_Usize_eq, alloc.vec.Vec.val]

/-- A successful `get_state` yields a state of the FSM. -/
theorem fsm_get_state_mem (self : TOFSM) (i : Std.Usize) (st : TOFSMState)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.get_state self i = Result.ok (some st)) :
    st ∈ self.fsm_states.val := by
  rw [fsm_get_state_spec] at h
  have h' : (self.fsm_states.val)[i.val]? = some st := Result.ok_injective h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h'
  have hst : self.fsm_states.val[i.val] = st := by
    rw [List.getElem?_eq_getElem hlt] at h'
    exact Option.some.inj h'
  rw [← hst]
  exact List.getElem_mem hlt

/-- `propagate_to_prod_to_fsm_states` only writes the trie and the product map. -/
theorem fsm_propagate_frame (self : TOFSM) (index : Std.Usize) (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states self index
      = Result.ok self') :
    self'.fsm_states = self.fsm_states := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states at h
  obtain ⟨a1, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a4, h4, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a5, h5, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a6, h6, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨mtpt, im⟩ := a6
  have : self' = { self with all_products_trie := mtpt, prod_to_fsm_states := im } :=
    (Result.ok_injective h).symm
  rw [this]

/-- `new` starts from the single initial state. -/
theorem fsm_new_states (initial : TOFSMState) (fsm : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.new initial = Result.ok fsm) :
    fsm.fsm_states.val = [initial] := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.new at h
  obtain ⟨a1, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨v, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hpush : v.val = (alloc.vec.Vec.new TOFSMState).val ++ [initial] :=
    AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok h4
  have hnil : (alloc.vec.Vec.new TOFSMState).val = [] := rfl
  have hframe := fsm_propagate_frame { fsm with fsm_states := v, next_fsm_states := a1, all_products_trie := a2, prod_to_fsm_states := a3 } 0#usize fsm h5
  rw [hframe, hpush, hnil]
  rfl

/-! ## §6 `TapeOverlapsFSM::insert`

`insert` either returns the FSM unchanged (the state index is out of range, the next state is
already recorded and equal, or the recorded successor conflicts) or appends the new state at the
end of `fsm_states`.  So the FSM's state list only ever grows — which is what the fixpoint's
invariant needs. -/

theorem fsm_insert_spec (self : TOFSM) (idx : Std.Usize) (st : TOFSMState)
    (r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError)
    (self' : TOFSM)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert self idx st = Result.ok (r, self')) :
    self'.fsm_states = self.fsm_states ∨ self'.fsm_states.val = self.fsm_states.val ++ [st] := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.insert at h
  dsimp only at h
  split at h
  · left
    exact congrArg automata.tape_overlaps_fsm.TapeOverlapsFSM.fsm_states
      (congrArg Prod.snd (Result.ok_injective h)).symm
  · obtain ⟨o, ho, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨o1, ho1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases o1 with
      | none =>
        simp only [] at h
        obtain ⟨p, hp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨v, ni⟩ := p
        obtain ⟨v1, hpush, hp2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hp
        obtain ⟨ni1, hsub, hp3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hp2
        have hv : v1 = v := congrArg Prod.fst (Result.ok_injective hp3)
        subst hv
        obtain ⟨u, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨self1, hprop, hlast⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hself' : self' = self1 :=
          (congrArg Prod.snd (Result.ok_injective hlast)).symm
        right
        rw [hself', fsm_propagate_frame _ ni self1 hprop]
        exact AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
      | some existing =>
        simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨u1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨self1, hprop, hlast⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hself' : self' = self1 :=
          (congrArg Prod.snd (Result.ok_injective hlast)).symm
        left
        rw [hself', fsm_propagate_frame _ _ self1 hprop]
    | some existing =>
      simp only [] at h
      obtain ⟨tof, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨b, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      split at h
      · left
        exact congrArg automata.tape_overlaps_fsm.TapeOverlapsFSM.fsm_states
          (congrArg Prod.snd (Result.ok_injective h)).symm
      · left
        exact congrArg automata.tape_overlaps_fsm.TapeOverlapsFSM.fsm_states
          (congrArg Prod.snd (Result.ok_injective h)).symm

end AutomataBuilder.OverlapKeyFSMSpecs
