/-
The round's **write states are keys** — the three session-28/30 facts assembled.

`transition_overlaps` writes exactly the states `determine_state_written` collects
(`OverlapKeyWrittenSpecs.determine_state_written_spec`, the content half), then deletes
`disappeared_states` and applies the whitelist.  `keyMem_transitionOverlaps`
(`OverlapKeyRoundSpecs` §5) says the round's *written* states with a nonempty product are keys of
the result, *provided* the state is not a disappeared state; and
`OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written` says a key of
`states_written` is never a disappeared state.  So the two compose, and the only residue of the
assembly is the `_terms ≠ []` side condition (a product without terms writes nothing: the
insertion loop walks `product._terms`, so no `touch` happens).

This is the per-round fact a fixpoint invariant consumes, stated over *products* (so no
relevant-set reasoning is needed — `p` is taken from `st.relevant_input_products`, which is what
`determine_state_written` walks).  Note it is a **key**-level statement: `hkey`'s relation is
`tape_overlaps_fsm.merge()`, and `TapeOverlaps::merge` unions *triples*, so a state that is only a
key (with an empty or one-sided row) is not in the merged relation.  The value-level companion
(one non-mutex triple through the round's deletions and the whitelist) is the next layer, and
`OverlapKeyFSMSpecs.fsm_merge_key` is the consumer.

| lemma | content |
|---|---|
| `mpBEq_terms_ne_nil` | `mpBEq p y` transports `_terms ≠ []` (equal lengths) |
| `keyMem_round_written` | **a relevant, satisfiable product's write states are keys of the round's result** |
-/
import AutomataBuilder.OverlapKeyRoundSpecs
import AutomataBuilder.OverlapKeyWrittenSpecs
import AutomataBuilder.OverlapKeyOptimizationsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.WhitelistContentSpecs (KeyMem mem_of_lookupBy)

namespace AutomataBuilder.OverlapKeyRoundWrittenSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState PSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-- `mpBEq` compares the `_terms` *lists* only, so it transports "has at least one term". -/
theorem mpBEq_terms_ne_nil (p y : MTP)
    (h : AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true) (hp : p._terms.val ≠ []) :
    y._terms.val ≠ [] := by
  intro hy
  have hlen := AutomataBuilder.MTProductOrdSpecs.eqList_length
    AutomataBuilder.MTProductOrdSpecs.termBEq p._terms.val y._terms.val h
  rw [hy, List.length_nil] at hlen
  exact hp (List.length_eq_zero_iff.mp hlen)

/-- **The round's write states are keys.**  For a relevant product `p` of `st` that is
satisfiable and has a write map `pw`, every state `⟨tn, c⟩` that `pw` writes is a key of
`transition_overlaps`'s result.  The hypotheses are exactly
`determine_state_written_spec`'s, plus `p._terms ≠ []` (without terms the insertion loop never
runs, so nothing is touched). -/
theorem keyMem_round_written (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ p ∈ st.relevant_input_products.elems, ∀ (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
      p._terms.val ≠ [] →
      automata.tape_overlaps.is_product_satisfiable p st.tape_overlaps false
        = Result.ok true →
      automata.product_writes_map.ProductWritesMap.get st.product_writes_map p
        = Result.ok (some pw) →
      lookupBy eqU16 tn pw.entries = some c →
        KeyMem tof.tape_overlaps (⟨tn, c⟩ : MTState) := by
  intro p hp pw tn c hne hsat hget hlook
  obtain ⟨bs, hbs, y, hy, hmp⟩ :=
    AutomataBuilder.OverlapKeyWrittenSpecs.determine_state_written_spec st verbose sw hsw
      p hp pw tn c hsat hget hlook
  have hmem : ((⟨tn, c⟩ : MTState), bs) ∈ sw.entries :=
    mem_of_lookupBy mtStateBEq mtStateBEq_iff ⟨tn, c⟩ hbs
  have hyne : y._terms.val ≠ [] := mpBEq_terms_ne_nil p y hmp hne
  have hdel : (⟨tn, c⟩ : MTState) ∉ val.disappeared_states.elems := by
    intro hd
    have hnm :=
      AutomataBuilder.OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written
        st sw verbose val hco ⟨tn, c⟩ hd
    rw [hbs] at hnm
    simp at hnm
  have hk := (AutomataBuilder.OverlapKeyRoundSpecs.keyMem_transitionOverlaps self st verbose sw
    val tof hsw hco h).1
  exact hk ((⟨tn, c⟩ : MTState), bs) hmem y hy hyne hdel

end AutomataBuilder.OverlapKeyRoundWrittenSpecs
