/-
`build_overlaps_fsm` itself (handover item 1 of session 47).

`OverlapRunBoundsSpecs` gives the overlap fixpoint's dspec with only run-level hypotheses, but at a
*given* FSM.  The function that produces that FSM,

```
let prod_to_state_map ← ProductWritesMap::to_unfrozen self.prod_to_state_map
let k        ← ProductWritesMap::products prod_to_state_map
let m        ← Iterator::map k (|p| p.clone())
let rels     ← Iterator::collect::<BTreeSet<_>> m
let «to»     ← self.initial_overlaps.clone()
let initial  ← TapeOverlapsFSMState::create «to» rels prod_to_state_map
let fsm      ← TapeOverlapsFSM.new initial
build_overlaps_fsm_loop … fsm INITIAL_STATE_INDEX 0
```

is that FSM's producer, and this module peels it (§1) and feeds the peeled values to the fixpoint's
theorems, so that the `StatesClosed` post-condition of `OverlapRunBoundsSpecs` §5 is stated about the
FSM the *function* builds — in both the value form (§6) and the `dspec` form (§8) that a `dspec`
composition of the pipeline consumes.

| item | content |
|---|---|
| `build_overlaps_fsm_peel` | **the prefix's values and the `new` step**, peeled out of `build_overlaps_fsm`: the loop is run at `new (create «to» rels pwm0)` |
| `clone_eq` | the loop is handed the builder's own `initial_overlaps` (`clone` is the identity) |
| `mem_rels_of_binding` | every key of the builder's map is in the collected set (the `relevantCovers_of_prefix` core, at the peeled values — `UniqBEq` is what turns the collect's `mpBEq`-membership into the literal one) |
| `get_of_create` / `get_of_unfrozen` | `ProductWritesMap::get` does not see `freeze` / `to_unfrozen` (they keep the binding list) |
| `build_overlaps_fsm_loop_statesClosed_uniq` | the loop's `StatesClosed` dspec with `hp`/`hsat`/`hget` **derived** from one binding of the builder's map plus `UniqBEq` |
| `build_overlaps_fsm_loop_at` | the same at the FSM `build_overlaps_fsm` builds (`Inv`'s `[tof0]` case from `fsm_new_states`) |
| `build_overlaps_fsm_statesClosed` | **`StatesClosed` for `build_overlaps_fsm`**, value form |
| `dspec_at_ok` | `dspec` plus an `ok` equation is the value form (the bridge between the two) |
| `get_all_states_total` / `fsmState_create_total` / `spawn_root_total` / `fsm_new_total` | **the prefix does not fail**: the two container steps that were not total yet (`create`'s `get_all_states`, `new`'s fresh indexmap/trie/push/propagate) |
| `build_overlaps_fsm_statesClosed_dspec` | **`StatesClosed` for `build_overlaps_fsm`, as a `dspec` of the whole function** — the form `compile_tapes` (which calls `merge`/`create_whitelist_for_offset` on the value) composes with |

What is still a hypothesis: `hround` (a round's semantics), the run-level `RunFacts`/`hsat` about the
state `create` produces, one binding of the builder's write map plus its key uniqueness — and `merge`
/`create_whitelist_for_offset`, whose `Ok` forms are handover item 2.

Note that `fsm_new_total` needs `PropRoomAt` at the *fresh* FSM (the propagation's `Vec::push`es into
the per-product index lists, and the `entries.length ≤ Usize.max` conjunct at the state it stores);
`RunFacts` carries `∀ fsm i, PropRoomAt fsm i`, so it is already available — no new hypothesis.
-/
import AutomataBuilder.OverlapRunBoundsSpecs
import AutomataBuilder.OverlapProductsSpecs
import AutomataBuilder.ProductToStateMapUniqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)

namespace AutomataBuilder.OverlapBuildFSMSpecs

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev STMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev KeysT := indexmap.map.iter.Keys MTP PWMap
abbrev MapT := AutomataBuilder.OverlapProductsSpecs.MapT

open AutomataBuilder.OverlapProductsSpecs (KeysInst MapperInst MapInst FromIterInst ProdOrd)
open AutomataBuilder.OverlapRunBoundsSpecs (RunFacts)
open AutomataBuilder.OverlapKeyAssemblySpecs (RelevantCovers InitProductsSatisfiable
  create_fields create_prod_map)

/-- `dspec` at a value: the post-condition holds at the value the computation returns.  (`dspec` is
partial correctness, so a `dspec` plus an `ok` equation is exactly the value form.) -/
theorem dspec_at_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : Std.WP.dspec m p) {v : α} (hv : m = Result.ok v) : p v := by
  rw [hv] at h
  simpa using (Std.WP.dspec_ok v).mp h

/-! ## §1 The prefix and the `new` step -/

/-- **The values `build_overlaps_fsm` feeds to the fixpoint.**  Every step before the loop is a
plain `f … = Result.ok v`, so the function is the loop run at `TapeOverlapsFSM::new` of the state
`TapeOverlapsFSMState::create` builds. -/
theorem build_overlaps_fsm_peel (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm)) :
    ∃ (pwm0 : PWM) (k : KeysT) (m : MapT) (rels : BSSet) (to_ : TO) (initial : TOFSMState)
      (fsm0 : TOFSM),
      automata.product_writes_map.ProductWritesMap.to_unfrozen self.prod_to_state_map
        = Result.ok pwm0 ∧
      automata.product_writes_map.ProductWritesMap.products pwm0 = Result.ok k ∧
      core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k () = Result.ok m ∧
      core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst m
        = Result.ok rels ∧
      automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone self.initial_overlaps
        = Result.ok to_ ∧
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial ∧
      automata.tape_overlaps_fsm.TapeOverlapsFSM.new initial = Result.ok fsm0 ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          self.prod_to_state_map self.prod_priority_map self.transitions_group self.tape_nos
          self.leftmost_extent self.rightmost_extent self.initial_overlaps verbose fsm0
          automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize
        = Result.ok (core.result.Result.Ok fsm) := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm at h
  obtain ⟨pwm0, h1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨k, h2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, h3, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨rels, h4, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨to_, h5, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨initial, h6, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨fsm0, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact ⟨pwm0, k, m, rels, to_, initial, fsm0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `clone` is the identity, so the loop is handed the builder's own overlaps. -/
theorem clone_eq (self : MTB) (to_ : TO)
    (h : automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone self.initial_overlaps
      = Result.ok to_) :
    to_ = self.initial_overlaps :=
  Result.ok_injective
    (h.symm.trans (AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id self.initial_overlaps))

/-! ## §2 Every key of the builder's map is in the collected product set -/

/-- **`RelevantCovers`'s content at the peeled prefix values**: every binding of the builder's write
map is one of the products `collect` stored.  `UniqBEq` is needed because the `BTreeSet` deduplicates
through `mpBEq` (so a stored key may stand for an earlier `mpBEq`-equal one, and the literal
membership follows only if no two bindings are `mpBEq`-equal). -/
theorem mem_rels_of_binding (self : MTB) (pwm0 : PWM) (k : KeysT) (rels : BSSet)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (huf : automata.product_writes_map.ProductWritesMap.to_unfrozen self.prod_to_state_map
      = Result.ok pwm0)
    (hprod : automata.product_writes_map.ProductWritesMap.products pwm0 = Result.ok k)
    (hmap : core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k ()
      = Result.ok m)
    (hcoll : core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst m
      = Result.ok rels) :
    ∀ (p : MTP) (pw : PWMap),
      (p, pw) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries →
        p ∈ rels.elems := by
  have huniq : AutomataBuilder.OverlapKeyAssemblySpecs.KeyUnique self.prod_to_state_map :=
    AutomataBuilder.ProductToStateMapUniqSpecs.keyUnique_of_uniq self.prod_to_state_map huq
  have hpwm0 : pwm0
      = { prod_to_state_map := self.prod_to_state_map.prod_to_state_map, frozen := false } := by
    rw [AutomataBuilder.OverlapProductsSpecs.to_unfrozen_eq self.prod_to_state_map] at huf
    exact (Result.ok_injective huf).symm
  obtain ⟨s', hs', -, hrep, hsub⟩ :=
    AutomataBuilder.OverlapProductsSpecs.from_iter_map_products k.keys { elems := [] }
  have hk : k.keys = pwm0.prod_to_state_map.prod_to_state_map.entries.map Prod.fst := by
    obtain ⟨k', hprod', hkeys⟩ :=
      AutomataBuilder.OverlapProductsSpecs.products_spec pwm0
    have : k = k' := Result.ok_injective (hprod.symm.trans hprod')
    rw [this]
    exact hkeys
  have hm : m = ({ iter := k, f := () } : MapT) :=
    Result.ok_injective (hmap.symm.trans
      (AutomataBuilder.OverlapProductsSpecs.map_default_eq k))
  have hrels : alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
      ({ iter := { keys := k.keys }, f := () } : MapT) { elems := [] } = Result.ok rels := by
    rw [AutomataBuilder.OverlapProductsSpecs.collect_map_eq] at hcoll
    rw [hm] at hcoll
    exact hcoll
  have hs'rels : s' = rels := Result.ok_injective (hs'.symm.trans hrels)
  intro p pw hb
  have hb0 : (p, pw) ∈ pwm0.prod_to_state_map.prod_to_state_map.entries := by
    rw [hpwm0]
    exact hb
  have hpk : p ∈ k.keys := by
    rw [hk]
    exact List.mem_map.mpr ⟨(p, pw), hb0, rfl⟩
  obtain ⟨y, hy, hcase⟩ := hrep p hpk
  have hyrel : y ∈ rels.elems := by rw [← hs'rels]; exact hy
  have hykeys : y ∈ k.keys := by
    rcases hsub y hy with h' | h'
    · exact absurd h' (by simp)
    · exact h'
  rw [hk] at hykeys
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hykeys
  have hyent : (y, q.2) ∈ pwm0.prod_to_state_map.prod_to_state_map.entries := by
    rw [← hqy]; exact hq
  have hyent' : (y, q.2) ∈
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries := by
    rw [hpwm0] at hyent; exact hyent
  have hpy : p = y := by
    rcases hcase with h' | hbeq
    · exact h'.symm
    · exact huniq p y pw q.2 hb hyent' hbeq
  rw [hpy]
  exact hyrel

/-! ## §3 `ProductWritesMap::get` across `freeze` / `to_unfrozen` -/

/-- `freeze` only sets the flag, so `get` does not see it. -/
theorem get_of_create (o : TO) (rels : BSSet) (pwm : PWM) (st : TOFSMState)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create o rels pwm = Result.ok st)
    (p : MTP) :
    automata.product_writes_map.ProductWritesMap.get st.product_writes_map p
      = automata.product_writes_map.ProductWritesMap.get pwm p := by
  refine AutomataBuilder.OverlapProductsSpecs.get_congr ?_ p
  rw [create_prod_map o rels pwm st h]

/-- `to_unfrozen` keeps the binding list, so `get` does not see it. -/
theorem get_of_unfrozen {pwm pwm0 : PWM}
    (h : automata.product_writes_map.ProductWritesMap.to_unfrozen pwm = Result.ok pwm0)
    (p : MTP) :
    automata.product_writes_map.ProductWritesMap.get pwm0 p
      = automata.product_writes_map.ProductWritesMap.get pwm p := by
  have hpwm0 : pwm0
      = { prod_to_state_map := pwm.prod_to_state_map, frozen := false } := by
    rw [AutomataBuilder.OverlapProductsSpecs.to_unfrozen_eq pwm] at h
    exact (Result.ok_injective h).symm
  rw [hpwm0]
  simp only [automata.product_writes_map.ProductWritesMap.get]

/-! ## §4 The fixpoint's `StatesClosed` with the binding hypotheses derived -/

/-- **`StatesClosed` for the loop, with one binding of the builder's map + `UniqBEq`.**  The
fixpoint's `hp` (`p` is one of the state's products), `hsat` (the product is satisfiable in the
initial relation) and `hget` (the lookup at the state's own map) are all derived: `hp` from
`RelevantCovers`, `hget` from `get_of_bindings` + `UniqBEq`, transferred across `create` and
`to_unfrozen`.  This is `OverlapRunBoundsSpecs.build_overlaps_fsm_loop_statesClosed` with those
three discharged. -/
theorem build_overlaps_fsm_loop_statesClosed_uniq
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState) (rels : BSSet) (pwm0 : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm0
      = Result.ok tof0)
    (huf : automata.product_writes_map.ProductWritesMap.to_unfrozen pwm = Result.ok pwm0)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg,
          tape_nos := v, leftmost_extent := i, rightmost_extent := i1,
          initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : RunFacts tof0)
    (hcov : RelevantCovers tof0 pwm)
    (hsat : InitProductsSatisfiable tof0)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq pwm.prod_to_state_map.prod_to_state_map.entries)
    (tn : Std.U16) (p : MTP) (pw : PWMap)
    (hb : (p, pw) ∈ pwm.prod_to_state_map.prod_to_state_map.entries) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      (∃ prev : TOFSMState, fsm.fsm_states.val[prev_idx.val]? = some prev ∧
        (AutomataBuilder.OverlapAccSpecs.Acc tof0 fsm.fsm_states.val ∨
          (fsm.fsm_states.val = [tof0] ∧ prev = tof0))) →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ (fsm' : TOFSM) (r w : TO) (ast : STMap),
          res = core.result.Result.Ok fsm' →
          automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm' = Result.ok r →
          automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
            = Result.ok (ast, w) →
          ∃ ast' : MTSSet,
            automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn
              = Result.ok ast' ∧
            AutomataBuilder.OutputPathGlue.StatesClosed ast' pw) := by
  intro fsm prev_idx round_no hinv
  have hku := AutomataBuilder.ProductToStateMapUniqSpecs.keyUnique_of_uniq pwm huq
  have hbu := AutomataBuilder.ProductToStateMapUniqSpecs.bindingsUnique_of_uniq pwm huq
  have hg : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw) :=
    AutomataBuilder.OverlapProductsSpecs.get_of_bindings pwm hku hbu p pw hb
  have hg0 : automata.product_writes_map.ProductWritesMap.get pwm0 p = Result.ok (some pw) := by
    rw [get_of_unfrozen huf p]; exact hg
  have hgt : automata.product_writes_map.ProductWritesMap.get tof0.product_writes_map p
      = Result.ok (some pw) := by
    rw [get_of_create «to» rels pwm0 tof0 hcreate p]; exact hg0
  exact AutomataBuilder.OverlapRunBoundsSpecs.build_overlaps_fsm_loop_statesClosed pwm im mttg v i
    i1 «to» verbose tof0 hround hfacts p pw tn (hcov p pw hb) (hsat p (hcov p pw hb)) hgt
    fsm prev_idx round_no hinv

/-! ## §5 The fixpoint at the FSM `build_overlaps_fsm` builds

`build_overlaps_fsm_loop_at` is `build_overlaps_fsm_loop_statesClosed_uniq` at the values
`build_overlaps_fsm` hands the loop: the state `create` builds (so `Inv`'s `[tof0]` case applies,
via `fsm_new_states`) and the FSM `new` builds from it. -/
theorem build_overlaps_fsm_loop_at (self : MTB) (verbose : Bool) (pwm0 : PWM) (k : KeysT)
    (m : MapT) (rels : BSSet) (to_ : TO) (initial : TOFSMState) (fsm0 : TOFSM)
    (huf : automata.product_writes_map.ProductWritesMap.to_unfrozen self.prod_to_state_map
      = Result.ok pwm0)
    (hprod : automata.product_writes_map.ProductWritesMap.products pwm0 = Result.ok k)
    (hmap : core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k () = Result.ok m)
    (hcoll : core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst m
      = Result.ok rels)
    (hclone : automata.tape_overlaps.TapeOverlaps.Insts.CoreCloneClone.clone self.initial_overlaps
      = Result.ok to_)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
      = Result.ok initial)
    (hnew : automata.tape_overlaps_fsm.TapeOverlapsFSM.new initial = Result.ok fsm0)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
          = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : RunFacts initial)
    (hsat : InitProductsSatisfiable initial)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (tn : Std.U16) (p : MTP) (pw : PWMap)
    (hb : (p, pw) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
        self.prod_to_state_map self.prod_priority_map self.transitions_group self.tape_nos
        self.leftmost_extent self.rightmost_extent self.initial_overlaps verbose fsm0
        automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize)
      (fun res => ∀ (fsm' : TOFSM) (r w : TO) (ast : STMap),
        res = core.result.Result.Ok fsm' →
        automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm' = Result.ok r →
        automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
          = Result.ok (ast, w) →
        ∃ ast' : MTSSet,
          automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn = Result.ok ast' ∧
          AutomataBuilder.OutputPathGlue.StatesClosed ast' pw) := by
  have hto : to_ = self.initial_overlaps := clone_eq self to_ hclone
  have hcreate' : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create
      self.initial_overlaps rels pwm0 = Result.ok initial := by
    rw [← hto]
    exact hcreate
  have hrelseq : initial.relevant_input_products = rels :=
    (create_fields to_ rels pwm0 initial hcreate).2.1
  have hmem : ∀ (p' : MTP) (pw' : PWMap),
      (p', pw') ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries →
        p' ∈ rels.elems :=
    mem_rels_of_binding self pwm0 k rels huq huf hprod hmap hcoll
  have hinv : ∃ prev : TOFSMState,
      fsm0.fsm_states.val[
        automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX.val]? = some prev ∧
      (AutomataBuilder.OverlapAccSpecs.Acc initial fsm0.fsm_states.val ∨
        (fsm0.fsm_states.val = [initial] ∧ prev = initial)) := by
    have hst : fsm0.fsm_states.val = [initial] :=
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_new_states initial fsm0 hnew
    refine ⟨initial, ?_, Or.inr ⟨hst, rfl⟩⟩
    rw [hst]
    simp [automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX]
  exact
    build_overlaps_fsm_loop_statesClosed_uniq self.prod_to_state_map self.prod_priority_map
      self.transitions_group self.tape_nos self.leftmost_extent self.rightmost_extent
      self.initial_overlaps verbose initial rels pwm0 hcreate' huf hround hfacts
      (fun p' pw' hb' => by rw [hrelseq]; exact hmem p' pw' hb') hsat huq tn p pw hb fsm0
      automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize hinv

/-! ## §6 `StatesClosed` for `build_overlaps_fsm`, value form -/

/-- **`StatesClosed` for the FSM `build_overlaps_fsm` builds.**  The prefix is peeled
(`build_overlaps_fsm_peel`), and the fixpoint's `StatesClosed` (§5) is read at the FSM the function
returns.

The remaining hypotheses are exactly the run's: `hround` (a round's semantics) and `hfacts`/`hsat`
(the run-level bounds and the initial satisfiability, stated about the state `create` produces),
plus one binding of the builder's write map and its key uniqueness.  `merge` and
`create_whitelist_for_offset` are still hypotheses — the post-condition is their *value* form, the
shape `compile_tapes` (which calls both right after) peels to. -/
theorem build_overlaps_fsm_statesClosed (self : MTB) (verbose : Bool) (fsm : TOFSM)
    (hres : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = Result.ok (core.result.Result.Ok fsm))
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
          = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → RunFacts initial)
    (hsat : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → InitProductsSatisfiable initial)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (tn : Std.U16) (p : MTP) (pw : PWMap)
    (hb : (p, pw) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (r w : TO) (ast : STMap)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (ast, w)) :
    ∃ ast' : MTSSet,
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn = Result.ok ast' ∧
        AutomataBuilder.OutputPathGlue.StatesClosed ast' pw := by
  obtain ⟨pwm0, k, m, rels, to_, initial, fsm0, huf, hprod, hmap, hcoll, hclone, hcreate, hnew,
    hloop⟩ := build_overlaps_fsm_peel self verbose fsm hres
  exact dspec_at_ok
    (build_overlaps_fsm_loop_at self verbose pwm0 k m rels to_ initial fsm0 huf hprod hmap hcoll
      hclone hcreate hnew hround (hfacts to_ rels pwm0 initial hcreate)
      (hsat to_ rels pwm0 initial hcreate) huq tn p pw hb) hloop fsm r w ast rfl hmerge hwl

/-! ## §7 The prefix is total (`create` and `new`)

The two length facts the pushes need.-/
theorem one_lt_usize_max : (1 : Nat) < Std.Usize.max := by scalar_tac

theorem zero_add_one_le_usize_max : (0 : Nat) + 1 ≤ Std.Usize.max := by scalar_tac

theorem usize_zero_lt_one : (↑(0#usize) : Nat) < 0 + 1 := by scalar_tac

/-- The `dspec` form of the whole function (§8) needs the prefix to *not fail*: a `dspec` cannot be
claimed for a computation that panics (`dspec_fail`).  `to_unfrozen`/`products`/`map`/`collect`/
`clone` are total by `to_unfrozen_spec`/`products_spec`/`map_default_eq`/`from_iter_map_products`/
`tapeOverlaps_clone_id`; the two that are not yet are

* `TapeOverlapsFSMState::create` — `freeze` (total) then `TapeOverlaps::get_all_states`, i.e.
  `BTreeMap::keys` → `Iterator::map` (identity) → `Iterator::collect` into a `BTreeSet`;
* `TapeOverlapsFSM::new` — `HashMap::new`/`Trie::spawn_root`/`IndexMap::new`/`Vec::push` (all total,
  `ok …` by `rfl`) then `propagate_to_prod_to_fsm_states`, whose totality is
  `InsertProductTotalSpecs.propagateTotal` under `RangeInv`, `VecBound` and `PropRoomAt` — all three
  hold at the fresh FSM (an empty successor map, a one-element state list, and the run's global
  `PropRoomAt`).
-/

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev InnerMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev StKeysT := alloc.collections.btree.map.Keys MTState InnerMap
abbrev StKeysInst :=
  alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTState InnerMap
abbrev GAClosure := automata.tape_overlaps.TapeOverlaps.get_all_states.closure
abbrev GAMapperInst :=
  automata.tape_overlaps.TapeOverlaps.get_all_states.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev GAMapT := core.iter.adapters.map.Map StKeysT GAClosure
noncomputable abbrev GAMapInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := StKeysT) (F := GAClosure) (B := MTState) (Clause0_Item := MTState) StKeysInst GAMapperInst
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
noncomputable abbrev GAFromIterInst :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
    (T := MTState) MTStateOrd

/-- `get_all_states`'s map closure is the identity. -/
theorem ga_call_mut (c : GAClosure) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.get_all_states.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut
      c x = Result.ok (x, c) := rfl

/-- The `map` step over the key iterator. -/
theorem GAMap_next_cons (x : MTState) (rest : List MTState) :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next StKeysInst GAMapperInst
        ({ iter := { keys := x :: rest }, f := () } : GAMapT) =
      Result.ok (some x, { iter := { keys := rest }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq]
  simp [ga_call_mut]

theorem GAMap_next_nil :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next StKeysInst GAMapperInst
        ({ iter := { keys := [] }, f := () } : GAMapT) =
      Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    AutomataBuilder.ContainersAeneas.Keys.next_eq]
  simp

/-- `from_iter` over the map-iterator collects exactly the keys.  (`GetStatesForTapeSpecs.
from_iter_map_tape_nos` is the same loop with the `tape_no` closure.) -/
theorem from_iter_map_states :
    ∀ (l : List MTState) (s : MTSSet),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd GAMapInst
          ({ iter := { keys := l }, f := () } : GAMapT) s = Result.ok s' ∧
        (∀ x : MTState, x ∈ s'.elems ↔ x ∈ s.elems ∨ x ∈ l) := by
  intro l
  induction l with
  | nil =>
    intro s
    refine ⟨s, ?_, by simp⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
    rw [show GAMapInst.next ({ iter := { keys := [] }, f := () } : GAMapT)
      = Result.ok (none, { iter := { keys := [] }, f := () }) from GAMap_next_nil]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x rest ih =>
    intro s
    obtain ⟨s', hs', hmem⟩ := ih { elems := (setInsertBy mtStateBEq x s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
      rw [show GAMapInst.next ({ iter := { keys := x :: rest }, f := () } : GAMapT)
        = Result.ok (some x, { iter := { keys := rest }, f := () }) from
          GAMap_next_cons x rest]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
        mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq]
      cases hins : setInsertBy mtStateBEq x s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · intro y
      rw [hmem y, AutomataBuilder.GetStatesForTapeSpecs.mem_setInsertBy mtStateBEq
        mtStateBEq_iff x s.elems y]
      constructor
      · intro h
        rcases h with (rfl | h) | h
        · exact Or.inr (by simp)
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h

/-- **`TapeOverlaps::get_all_states` is total.** -/
theorem get_all_states_total (self : TO) :
    ∃ s : MTSSet, automata.tape_overlaps.TapeOverlaps.get_all_states self = Result.ok s := by
  obtain ⟨s', hs', -⟩ := from_iter_map_states (self.overlaps.entries.map (fun p => p.1))
    { elems := [] }
  refine ⟨s', ?_⟩
  simp only [automata.tape_overlaps.TapeOverlaps.get_all_states,
    AutomataBuilder.ContainersAeneas.BTreeMap.keys_eq,
    core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    GAFromIterInst,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
    Aeneas.Std.bind_ok]
  exact hs'

/-- **`TapeOverlapsFSMState::create` is total**: `freeze` is total (`freeze_eq`) and so is
`get_all_states`. -/
theorem fsmState_create_total (o : TO) (rels : BSSet) (pwm : PWM) :
    ∃ st : TOFSMState,
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create o rels pwm = Result.ok st := by
  obtain ⟨as_, has_⟩ := get_all_states_total o
  refine ⟨⟨o, rels, { pwm with frozen := true }, as_⟩, ?_⟩
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSMState.create
  rw [show automata.product_writes_map.ProductWritesMap.freeze pwm
    = Result.ok { pwm with frozen := true } from rfl, has_]
  simp only [Aeneas.Std.bind_ok]

/-- `MultiTapeProductTrie::spawn_root` is total (a fresh trie). -/
theorem spawn_root_total :
    ∃ mtpt, automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
      = Result.ok mtpt := by
  refine ⟨⟨none, { elems := [] }, { entries := [] }⟩, ?_⟩
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
    automata.multi_tape_product_trie.MultiTapeProductTrie.new
    indexmap.set.IndexSetTRandomState.new indexmap.map.IndexMapKVRandomState.new
  simp only [Aeneas.Std.bind_ok]

/-- **`TapeOverlapsFSM::new` is total**, given the run's global `PropRoomAt` (a conjunct of
`RunFacts`): the four `new`s are `ok …`, the push has room, and the propagation's three bounds hold
at the fresh FSM. -/
theorem fsm_new_total (initial : TOFSMState)
    (hroom : ∀ (fsm : TOFSM) (i : Std.Usize),
      AutomataBuilder.OverlapInsertTotalSpecs.PropRoomAt fsm i) :
    ∃ fsm0 : TOFSM, automata.tape_overlaps_fsm.TapeOverlapsFSM.new initial = Result.ok fsm0 := by
  obtain ⟨v, hpush, hv⟩ := AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq
    (alloc.vec.Vec.new TOFSMState) initial (by
      show (alloc.vec.Vec.new TOFSMState).val.length + 1 ≤ Std.Usize.max
      rw [show (alloc.vec.Vec.new TOFSMState).val = ([] : List TOFSMState) from rfl]
      simp only [List.length_nil]
      exact zero_add_one_le_usize_max)
  have hrev : v.val = [initial] := by rw [hv]; simp
  obtain ⟨hm, hhm⟩ : ∃ hm, std.collections.hash.map.HashMapKVRandomStateGlobal.new
      Std.Usize Std.Usize = Result.ok hm := ⟨_, rfl⟩
  obtain ⟨im, him⟩ : ∃ im, indexmap.map.IndexMapKVRandomState.new MTP (alloc.vec.Vec Std.Usize)
      = Result.ok im := ⟨_, rfl⟩
  obtain ⟨mtpt, hmtpt⟩ := spawn_root_total
  have hlen : v.val.length < Std.Usize.max := by
    rw [hrev]
    simp only [List.length_cons, List.length_nil]
    exact one_lt_usize_max
  obtain ⟨fsm', hprop⟩ :=
    AutomataBuilder.InsertProductTotalSpecs.propagateTotal
      { fsm_states := v, next_fsm_states := hm, all_products_trie := mtpt,
        prod_to_fsm_states := im } 0#usize
      (by rw [hrev]; simp only [List.length_cons, List.length_nil]; exact usize_zero_lt_one)
      (hroom _ _)
  refine ⟨fsm', ?_⟩
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSM.new
  rw [hhm, hmtpt, him, hpush]
  simp only [Aeneas.Std.bind_ok]
  exact hprop

/-! ## §8 `StatesClosed` for `build_overlaps_fsm`, as a `dspec` of the whole function -/

/-- **The whole function's `dspec`.**  This is §6 in the form a `dspec` composition consumes
(`compile_tapes` calls `build_overlaps_fsm` and then `merge`/`create_whitelist_for_offset` on its
value, so the caller has to relate to the loop's *dspec*, not to a value).

The prefix's totality is §7 — that is the only content the `dspec` form adds over §6, since a
`dspec` cannot be claimed for a computation that panics. -/
theorem build_overlaps_fsm_statesClosed_dspec (self : MTB) (verbose : Bool)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := self.prod_to_state_map,
          prod_priority_map := self.prod_priority_map,
          transitions_group := self.transitions_group,
          tape_nos := self.tape_nos,
          leftmost_extent := self.leftmost_extent,
          rightmost_extent := self.rightmost_extent,
          initial_overlaps := self.initial_overlaps } prev verbose
          = Result.ok (core.result.Result.Ok val) ∧
      AutomataBuilder.OverlapAccSpecs.Carries prev val)
    (hfacts : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → RunFacts initial)
    (hsat : ∀ (to_ : TO) (rels : BSSet) (pwm0 : PWM) (initial : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSMState.create to_ rels pwm0
        = Result.ok initial → InitProductsSatisfiable initial)
    (huq : AutomataBuilder.ProductToStateMapUniqSpecs.UniqBEq
      AutomataBuilder.MTProductOrdSpecs.mpBEq
      self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries)
    (tn : Std.U16) (p : MTP) (pw : PWMap)
    (hb : (p, pw) ∈ self.prod_to_state_map.prod_to_state_map.prod_to_state_map.entries) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose)
      (fun res => ∀ (fsm' : TOFSM) (r w : TO) (ast : STMap),
        res = core.result.Result.Ok fsm' →
        automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm' = Result.ok r →
        automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
          = Result.ok (ast, w) →
        ∃ ast' : MTSSet,
          automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn = Result.ok ast' ∧
          AutomataBuilder.OutputPathGlue.StatesClosed ast' pw) := by
  obtain ⟨pwm0, huf, -, -⟩ :=
    AutomataBuilder.OverlapProductsSpecs.to_unfrozen_spec self.prod_to_state_map
  obtain ⟨k, hprod, -⟩ := AutomataBuilder.OverlapProductsSpecs.products_spec pwm0
  obtain ⟨rels, hcoll⟩ :
      ∃ rels, core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst
        ({ iter := k, f := () } : MapT) = Result.ok rels := by
    obtain ⟨s', hs', -⟩ :=
      AutomataBuilder.OverlapProductsSpecs.from_iter_map_products k.keys { elems := [] }
    exact ⟨s', by rw [AutomataBuilder.OverlapProductsSpecs.collect_map_eq]; exact hs'⟩
  have hrels : alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
      ({ iter := k, f := () } : MapT) { elems := [] } = Result.ok rels := by
    rw [AutomataBuilder.OverlapProductsSpecs.collect_map_eq] at hcoll
    exact hcoll
  obtain ⟨initial, hcreate⟩ :=
    fsmState_create_total self.initial_overlaps rels pwm0
  obtain ⟨fsm0, hnew⟩ := fsm_new_total initial (hfacts _ rels pwm0 initial hcreate).2.1
  have heq : automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm self verbose
      = automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          self.prod_to_state_map self.prod_priority_map self.transitions_group self.tape_nos
          self.leftmost_extent self.rightmost_extent self.initial_overlaps verbose fsm0
          automata.tape_overlaps_fsm.TapeOverlapsFSM.INITIAL_STATE_INDEX 0#usize := by
    unfold automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm
    rw [huf]; simp only [Aeneas.Std.bind_ok]
    rw [hprod]; simp only [Aeneas.Std.bind_ok]
    rw [show core.iter.traits.iterator.Iterator.map.default KeysInst MapperInst k ()
      = Result.ok ({ iter := k, f := () } : MapT) from
      AutomataBuilder.OverlapProductsSpecs.map_default_eq k]
    simp only [Aeneas.Std.bind_ok]
    rw [show core.iter.traits.iterator.Iterator.collect.default MapInst FromIterInst
        ({ iter := k, f := () } : MapT)
      = alloc.collections.btree.set.BTreeSet.from_iter_aux ProdOrd MapInst
          ({ iter := k, f := () } : MapT) { elems := [] } from
      AutomataBuilder.OverlapProductsSpecs.collect_map_eq _]
    rw [hrels]; simp only [Aeneas.Std.bind_ok]
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id]; simp only [Aeneas.Std.bind_ok]
    rw [hcreate]; simp only [Aeneas.Std.bind_ok]
    rw [hnew]; simp only [Aeneas.Std.bind_ok]
  rw [heq]
  exact build_overlaps_fsm_loop_at self verbose pwm0 k ({ iter := k, f := () } : MapT) rels
    self.initial_overlaps initial fsm0 huf hprod
    (AutomataBuilder.OverlapProductsSpecs.map_default_eq k) hcoll
    (AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id self.initial_overlaps) hcreate hnew hround
    (hfacts _ rels pwm0 initial hcreate) (hsat _ rels pwm0 initial hcreate) huq tn p pw hb

end AutomataBuilder.OverlapBuildFSMSpecs
