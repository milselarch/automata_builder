/-
The assembly of `hkey` (handover item 1 of session 37).

`OverlapKeySpecs.statesClosed_of_keyMem` reduces `StatesClosed` to one fact about the *product
write map*: every cell state the map writes is a key of the overlap relation.  Session 36's
`OverlapAccFixpointSpecs.keyMem_whitelist_of_acc` supplies exactly that fact — from the fixpoint's
accumulator `Acc`, `TapeOverlapsFSM::merge` and `create_whitelist_for_offset` — but at the state's
own `product_writes_map`, with the product looked up by `ProductWritesMap.get`, while `StatesClosed`
is stated about the *combo's* write table `pw` (`CompileTapesRefinement.WritesBound`).

This module does the assembly:

| item | content |
|---|---|
| `create_fields` | **`TapeOverlapsFSMState::create`'s fields**: the state keeps the overlap relation it is handed, the products it is handed, and the *same* `prod_to_state_map` (only `frozen` is set) — this is what identifies the builder's map with the state's |
| `keyMem_of_acc_builder` | `keyMem_whitelist_of_acc` at the **builder's** `prod_to_state_map`, via `create` |
| `hkey_of_acc_builder` | the same, in the `∀ tn' v, lookupBy … → KeyMem …` shape `StatesClosed` wants |
| `statesClosed_of_acc` | **`StatesClosed ast pw`** for the combo's write table, given the state enumeration's own content (`hast`) |
| `exists_statesClosed_of_acc` | the same with `ast` instantiated at `get_states_for_tape`'s value |

The residual inputs after this: `hp` (`p ∈ tof0.relevant_input_products.elems` — `build_overlaps_fsm`
fills that set from `ProductWritesMap::products`, a prefix of the pipeline, not specified yet) and
`hsat` (`is_product_satisfiable p … = ok true`, the round's own guard).  Neither is a container
fact; both are hypotheses of the assembly, and neither mentions `pw`.
-/
import AutomataBuilder.OverlapAccFixpointSpecs
import AutomataBuilder.OverlapKeySpecs
import AutomataBuilder.GetStatesForTapeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)

namespace AutomataBuilder.OverlapKeyAssemblySpecs

abbrev KeyMem := AutomataBuilder.WhitelistContentSpecs.KeyMem

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

open AutomataBuilder.OverlapAccSpecs
open AutomataBuilder.OverlapAccFixpointSpecs

/-! ## §1 `TapeOverlapsFSMState::create`'s fields

`build_overlaps_fsm` builds its first state with
`TapeOverlapsFSMState::create «to» relevant_input_products prod_to_state_map` (after
`ProductWritesMap::to_unfrozen`); `create` freezes the map (a record update) and stores everything
else as given.  So the state's `product_writes_map` differs from the builder's only in the `frozen`
flag, and `relevant_input_products` is the map's product list. -/

/-- **`freeze` only sets the flag.** -/
theorem freeze_eq (self : PWM) :
    automata.product_writes_map.ProductWritesMap.freeze self =
      Result.ok { self with frozen := true } := rfl

/-- **`TapeOverlapsFSMState::create`'s fields.** -/
theorem create_fields (o : TO) (rels : BSSet) (pwm : PWM) (st : TOFSMState)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create o rels pwm = Result.ok st) :
    st.tape_overlaps = o ∧ st.relevant_input_products = rels ∧
      st.product_writes_map.prod_to_state_map = pwm.prod_to_state_map := by
  unfold automata.tape_overlaps_fsm.TapeOverlapsFSMState.create at h
  obtain ⟨pwm1, hf, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨as_, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  rw [freeze_eq] at hf
  simp only [Result.ok.injEq] at hf
  subst hf
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- **`create`'s first field** (the overlap relation it is handed). -/
theorem create_tape_overlaps (o : TO) (rels : BSSet) (pwm : PWM) (st : TOFSMState)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create o rels pwm = Result.ok st) :
    st.tape_overlaps = o :=
  (create_fields o rels pwm st h).1

/-- **`create`'s map is the builder's**: the state's `prod_to_state_map` *is* the one
`build_overlaps_fsm` hands to `create`. -/
theorem create_prod_map (o : TO) (rels : BSSet) (pwm : PWM) (st : TOFSMState)
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create o rels pwm = Result.ok st) :
    st.product_writes_map.prod_to_state_map = pwm.prod_to_state_map :=
  (create_fields o rels pwm st h).2.2

/-! ## §2 `hkey` at the builder's map -/

/-- **The written cells are keys, with the product looked up in the *builder's* map.**  This is
`keyMem_whitelist_of_acc` with `tof0` the state `create` built out of the builder's
`prod_to_state_map`, so the `get` hypothesis is the caller's own lookup in the builder's map. -/
theorem keyMem_of_acc_builder (fsm : TOFSM) (r w : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : Acc tof0 fsm.fsm_states.val)
    (p : MTP) (pw : WriteMap) (tn : Std.U16) (c : Std.U32)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw))
    (hlook : lookupBy eqU16 tn pw.entries = some c) :
    KeyMem w (⟨tn, c⟩ : MTState) := by
  have hmap := create_prod_map «to» rels pwm tof0 hcreate
  have hget' : automata.product_writes_map.ProductWritesMap.get tof0.product_writes_map p
      = Result.ok (some pw) := by
    simp only [automata.product_writes_map.ProductWritesMap.get]
    rw [hmap]
    exact hget
  exact keyMem_whitelist_of_acc fsm r w wmap tof0 hmerge hwl hacc p pw tn c hp hsat hget' hlook

/-- **`hkey` in the shape `StatesClosed` takes** (`OverlapKeySpecs.statesClosed_of_keyMem` asks for
`∀ tn' v, lookupBy eqU16 tn' pw.entries = some v → KeyMem overlaps ⟨tn', v⟩`). -/
theorem hkey_of_acc_builder (fsm : TOFSM) (r w : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : Acc tof0 fsm.fsm_states.val)
    (p : MTP) (pw : WriteMap)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw)) :
    ∀ (tn' : Std.U16) (v : Std.U32), lookupBy eqU16 tn' pw.entries = some v →
      KeyMem w (⟨tn', v⟩ : MTState) :=
  fun tn' v hv =>
    keyMem_of_acc_builder fsm r w wmap tof0 rels pwm hcreate hmerge hwl hacc p pw tn' v hp hsat
      hget hv

/-! ## §3 `StatesClosed`, with the enumeration's content supplied -/

/-- **`StatesClosed` at the combo's write table.**  Everything but the two product-side inputs
(`hp`, `hsat`) is discharged: `hacc` is the fixpoint (`OverlapAccFixpointSpecs.
build_overlaps_fsm_loop_acc`), `hmerge` / `hwl` are `merge` and `create_whitelist_for_offset`
(`RemapInvariants` §14/§11), `hcreate` is the builder's own first state, `hget` is the caller's
lookup in the builder's write map, and `hast` is `get_states_for_tape`'s content
(`GetStatesForTapeSpecs.get_states_for_tape_spec`). -/
theorem statesClosed_of_acc {w : TO} {ast : MTSSet} {pw : WriteMap} {tn : Std.U16}
    (fsm : TOFSM) (r : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : Acc tof0 fsm.fsm_states.val)
    (p : MTP)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw))
    (hast : ∀ x : MTState, x ∈ ast.elems ↔
      (x.tape_no = tn ∧ ∃ v, (x, v) ∈ w.overlaps.entries)) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw :=
  AutomataBuilder.OverlapKeySpecs.statesClosed_of_keyMem (pw := pw) (tn := tn) hast
    (hkey_of_acc_builder fsm r w wmap tof0 rels pwm hcreate hmerge hwl hacc p pw hp hsat hget)

/-- **The same, with `ast` produced by `get_states_for_tape`** (the enumeration's own state set). -/
theorem exists_statesClosed_of_acc (fsm : TOFSM) (r w : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM) (tn : Std.U16) (pw : WriteMap)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : Acc tof0 fsm.fsm_states.val)
    (p : MTP)
    (hp : p ∈ tof0.relevant_input_products.elems)
    (hsat : automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw)) :
    ∃ ast : MTSSet,
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape w tn = Result.ok ast ∧
        AutomataBuilder.OutputPathGlue.StatesClosed ast pw := by
  obtain ⟨ast, hget', hmem⟩ :=
    AutomataBuilder.GetStatesForTapeSpecs.get_states_for_tape_spec w tn
  exact ⟨ast, hget', statesClosed_of_acc (w := w) fsm r wmap tof0 rels pwm hcreate hmerge hwl hacc
    p hp hsat hget hmem⟩

/-! ## §4 The two inputs the assembly still asks for, named

`hp` and `hsat` are the only hypotheses of §3 that are not about the *containers* the analysis
builds:

* `hp : p ∈ tof0.relevant_input_products.elems`.  `build_overlaps_fsm` builds that set from
  `ProductWritesMap::products prod_to_state_map` (`Funs.lean:19054`: a `Keys` iteration mapped
  through `build_overlaps_fsm`'s closure and `Iterator::collect`ed into a `BTreeSet`), i.e. *all* of
  the builder's products.  Stating and proving that prefix of `build_overlaps_fsm` (the `keys`
  iterator's content and the `collect`) is the remaining work; `RelevantCovers` below is the shape
  it has to deliver.
* `hsat : is_product_satisfiable p tof0.tape_overlaps false = ok true`.  A product whose terms are
  mutually exclusive in the *initial* relation writes nothing, so the round makes no triple for it —
  an unsatisfiable product needs no key.  `InitProductsSatisfiable` names the hypothesis in the form
  the analysis wants (all of the state's products are satisfiable, or the argument is restricted to
  the satisfiable ones).

Note on the caller's `pw`: the assembly takes `ProductWritesMap.get pwm p = ok (some pw)`, which is
how the pipeline obtains a combo's write table (`CompileTapesCombos`, `compile_tapes`).
`CompileTapesRefinement.WritesBound`'s form — a *binding* `(k, pw) ∈ prod_to_state_map.entries` — is
weaker: `ProductWritesMap::get` returns the value of the **first** equivalent key of the `indexmap`,
so a binding does not determine `get` unless the map's keys are unique up to `MultiTapeProduct`'s
`Eq`.  That is why this module is stated at `get`. -/

/-- **The prefix residue of `build_overlaps_fsm`, named**: the initial state's product set covers the
builder's write map (the map's lookups succeed only for products of the state). -/
def RelevantCovers (tof0 : TOFSMState) (pwm : PWM) : Prop :=
  ∀ p : MTP, (∃ pw : WriteMap,
    automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw)) →
      p ∈ tof0.relevant_input_products.elems

/-- **The initial-satisfiability residue, named**: every product of the initial state is satisfiable
in the initial relation (`false` for `default_if_term_missing`, as the round calls it). -/
def InitProductsSatisfiable (tof0 : TOFSMState) : Prop :=
  ∀ p : MTP, p ∈ tof0.relevant_input_products.elems →
    automata.tape_overlaps.is_product_satisfiable p tof0.tape_overlaps false = Result.ok true

/-- `hp` from `RelevantCovers`. -/
theorem mem_relevant_of_covers {tof0 : TOFSMState} {pwm : PWM} {p : MTP} {pw : WriteMap}
    (hcov : RelevantCovers tof0 pwm)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw)) :
    p ∈ tof0.relevant_input_products.elems :=
  hcov p ⟨pw, hget⟩

/-- **`StatesClosed` from the two named residues** (`RelevantCovers` and
`InitProductsSatisfiable`), everything else being the fixpoint, `merge` and the whitelist. -/
theorem statesClosed_of_residues {w : TO} {ast : MTSSet} {pw : WriteMap} {tn : Std.U16}
    (fsm : TOFSM) (r : TO)
    (wmap : automata.tape_overlaps.MultiTapeStatesMap) (tof0 : TOFSMState)
    (rels : BSSet) (pwm : PWM)
    (hcreate : automata.tape_overlaps_fsm.TapeOverlapsFSMState.create «to» rels pwm
      = Result.ok tof0)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (wmap, w))
    (hacc : Acc tof0 fsm.fsm_states.val)
    (hcov : RelevantCovers tof0 pwm)
    (hsat : InitProductsSatisfiable tof0)
    (p : MTP)
    (hget : automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some pw))
    (hast : ∀ x : MTState, x ∈ ast.elems ↔
      (x.tape_no = tn ∧ ∃ v, (x, v) ∈ w.overlaps.entries)) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw :=
  let hp := mem_relevant_of_covers hcov hget
  statesClosed_of_acc fsm r wmap tof0 rels pwm hcreate hmerge hwl hacc p hp (hsat p hp) hget hast

end AutomataBuilder.OverlapKeyAssemblySpecs
