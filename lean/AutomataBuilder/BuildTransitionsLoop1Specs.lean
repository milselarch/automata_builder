/-
`build_transitions_for_product_loop1`: the `ValuesMut` iteration over the offset → whitelist map
that merges the global whitelist into every entry (one `build_transitions_for_product_loop1_loop0`
call per entry). The value of the loop is a *continuation* (`back`) that writes the results back
into the iterator, so the spec is stated as: the returned continuation turns any iterator `w` into
`back { values := (the merged values) ++ w.values }`.
-/
import AutomataBuilder.MultiTapeStatesSpecs
import AutomataBuilder.GetStatesForTapeSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs
open AutomataBuilder.MultiTapeStatesSpecs

namespace AutomataBuilder.BuildTransitionsLoop1Specs

abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev VM := alloc.collections.btree.map.ValuesMut Std.I64 MTSM
abbrev Entries := List (Std.U16 × alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global)

/-- The merge of one whitelist's entries into the running entry list. -/
noncomputable def foldEntries (astm : MTSM) (es : Entries) : Entries :=
  astm.whitelist.entries.foldl (fun es p =>
    if (lookupBy eqU16 p.1 es).isSome then es else (insertBy eqU16 p.1 p.2 es).2) es

/-- Merging a whitelist into one entry of the offset map (the pure meaning of `loop1_loop0`). -/
noncomputable def foldWL (astm wl : MTSM) : MTSM :=
  { whitelist := { entries := foldEntries astm wl.whitelist.entries } }

/-! ## The `ValuesMut::next` steps -/

theorem valuesMut_next_nil (v : VM) (h : v.values = []) :
    ∃ (it1 : VM) (nb : VM → Option MTSM → VM),
      alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next v =
        Result.ok (none, it1, nb) ∧
      it1.values = [] ∧ (∀ (vm : VM), nb vm none = vm) := by
  simp only [alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,
    h]
  exact ⟨_, _, rfl, rfl, fun _ => rfl⟩

theorem valuesMut_next_cons (v : VM) (x : MTSM) (tl : List MTSM) (h : v.values = x :: tl) :
    ∃ (it1 : VM) (nb : VM → Option MTSM → VM),
      alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next v =
        Result.ok (some x, it1, nb) ∧
      it1.values = tl ∧
      (∀ (vm : VM), nb vm none = { values := x :: vm.values }) ∧
      (∀ (vm : VM) (y : MTSM), nb vm (some y) = { values := y :: vm.values }) := by
  simp only [alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,
    h]
  exact ⟨_, _, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-! ## The loop -/

theorem build_transitions_for_product_loop1_spec (astm : MTSM) :
    ∀ (l : List MTSM),
      (∀ (iter : VM), iter.values = l →
      ∀ (back : VM → VM),
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
          iter back astm)
        (fun pr => pr.1.values = [] ∧
          ∀ (w : VM), pr.2 w = back { values := l.map (foldWL astm) ++ w.values })) := by
  intro l
  induction l with
  | nil =>
    intro iter hv back
    obtain ⟨it1, nb, hnext, hit1, hnb⟩ := valuesMut_next_nil iter hv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1.eq_1,
      hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1, hnb]
    simp only [Std.WP.dspec_ok]
    exact ⟨by rw [hit1], fun w => by simp⟩
  | cons x rest ih =>
    intro iter hv back
    obtain ⟨it1, nb, hnext, hit1, hnb_none, hnb_some⟩ := valuesMut_next_cons iter x rest hv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1.eq_1,
      hnext]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair, hit1, hnb_some]
    rw [iter_eq]
    simp only [Aeneas.Std.bind_ok]
    refine Std.WP.dspec_bind (build_transitions_for_product_loop1_loop0_spec
      { entries := astm.whitelist.entries } x) ?_
    intro wl1 hwl1
    have hwl1' : wl1 = foldWL astm x := by
      obtain ⟨⟨es⟩⟩ := wl1
      simp only [foldWL, foldEntries] at hwl1 ⊢
      rw [hwl1]
    subst hwl1'
    refine Std.WP.dspec_mono
      (ih it1 hit1 (fun vm => back { values := foldWL astm x :: vm.values })) ?_
    intro pr hpr
    obtain ⟨h1, h2⟩ := hpr
    refine ⟨h1, fun w => ?_⟩
    rw [h2 w]
    simp only [List.map_cons, List.cons_append]

end AutomataBuilder.BuildTransitionsLoop1Specs
