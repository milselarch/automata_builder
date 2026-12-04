/-
The `MultiTapeStatesMap` operations (a `BTreeMap U16 (BTreeSet U32)` behind a wrapper) and
the whitelist-merge loop of `build_transitions_for_product`.

Specified against the association-list bridge in `MapSpecs.lean`: a whitelist is a lookup
function on `.whitelist.entries`.
-/
import AutomataBuilder.MapSpecs
import AutomataBuilder.CloneSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs AutomataBuilder.CloneSpecs

namespace AutomataBuilder.MultiTapeStatesSpecs

/-- The boolean equality used for `u16` keys. -/
abbrev eqU16 : Std.U16 → Std.U16 → Bool := fun a b => decide (a.val = b.val)

/-- The remaining bindings of a `BTreeMap` iterator. -/
def remainBT {K V : Type _} (it : alloc.collections.btree.map.Iter K V) : List (K × V) := it.entries

/-- `MultiTapeStatesMap::contains_tape` is the lookup's `isSome`. -/
@[step]
theorem contains_tape_spec (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16) :
    Std.WP.dspec (automata.tape_overlaps.MultiTapeStatesMap.contains_tape m tape_no)
      (fun r => r = (lookupBy eqU16 tape_no m.whitelist.entries).isSome) := by
  simp only [automata.tape_overlaps.MultiTapeStatesMap.contains_tape,
    btree_containsKey_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
      totalOrd_u16 eqU16 cmpEq_u16, Std.WP.dspec_ok]

/-- `MultiTapeStatesMap::set` is the association-list insert. -/
@[step]
theorem set_spec (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16)
    (states : alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global) :
    Std.WP.dspec (automata.tape_overlaps.MultiTapeStatesMap.set m tape_no states)
      (fun r => r = { whitelist := { entries :=
        (insertBy eqU16 tape_no states m.whitelist.entries).2 } }) := by
  unfold automata.tape_overlaps.MultiTapeStatesMap.set
  rw [btree_insert_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
      totalOrd_u16 eqU16 cmpEq_u16]
  simp [Aeneas.Std.bind_ok, Std.WP.dspec_ok]

/-- Value form of `contains_tape`. -/
theorem contains_tape_eq (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16) :
    automata.tape_overlaps.MultiTapeStatesMap.contains_tape m tape_no =
      Result.ok (lookupBy eqU16 tape_no m.whitelist.entries).isSome := by
  simp only [automata.tape_overlaps.MultiTapeStatesMap.contains_tape,
    btree_containsKey_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
      totalOrd_u16 eqU16 cmpEq_u16]

/-- Value form of `set`. -/
theorem set_eq (m : automata.tape_overlaps.MultiTapeStatesMap) (tape_no : Std.U16)
    (states : alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global) :
    automata.tape_overlaps.MultiTapeStatesMap.set m tape_no states =
      Result.ok { whitelist := { entries :=
        (insertBy eqU16 tape_no states m.whitelist.entries).2 } } := by
  unfold automata.tape_overlaps.MultiTapeStatesMap.set
  rw [btree_insert_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
      totalOrd_u16 eqU16 cmpEq_u16]
  simp [Aeneas.Std.bind_ok]

/-- `MultiTapeStatesMap::iter` hands out the whitelist's bindings, in list order. -/
theorem iter_eq (m : automata.tape_overlaps.MultiTapeStatesMap) :
    automata.tape_overlaps.MultiTapeStatesMap.iter m =
      Result.ok { entries := m.whitelist.entries } := by
  simp [automata.tape_overlaps.MultiTapeStatesMap.iter, BTreeMap.iter_eq]

/-- `BTreeSet::clone` of `u32`s is the identity (it clones scalars). -/
theorem btreeSet_u32_clone_id (s : alloc.collections.btree.set.BTreeSet Std.U32
    alloc.alloc.Global) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone core.clone.CloneU32
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone s = Result.ok s :=
  btreeSet_clone_id core.clone.CloneU32 alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (fun x => by simp [core.clone.CloneU32]) s

/-- The whitelist-merge loop, proved: it walks the remaining bindings and, for each tape
number not yet present, adds that tape's state set.  The resulting whitelist's bindings are
therefore a `foldl` over the remaining bindings starting from the input whitelist. -/
theorem build_transitions_for_product_loop1_loop0_spec :
    ∀ (iter : alloc.collections.btree.map.Iter Std.U16
        (alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global))
      (wl : automata.tape_overlaps.MultiTapeStatesMap),
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1_loop0
          iter wl)
        (fun res => res.whitelist.entries =
          iter.entries.foldl (fun es p =>
            if (lookupBy eqU16 p.1 es).isSome then es
            else (insertBy eqU16 p.1 p.2 es).2) wl.whitelist.entries) := by
  dspec_induction
    automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1_loop0
  intros f hf iter wl
  simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  split
  · rename_i hnil
    simp only [hnil, List.foldl_nil]
    simp
  · rename_i es hd tl hsome
    simp only [hsome, List.foldl_cons]
    simp
    obtain ⟨tape_no, tape_states⟩ := hd
    step
    by_cases hc : res = true
    · simp only [hc, if_pos]
      refine Std.WP.dspec_mono (hf ⟨tl⟩ wl) ?_
      intro x hx
      rw [hx]
      simp only [res_post] at hc ⊢
      simp [hc]
    · simp only [hc, if_neg, Bool.not_eq_true']
      simp only [btreeSet_u32_clone_id, Aeneas.Std.bind_ok]
      simp only [set_eq, Aeneas.Std.bind_ok]
      refine Std.WP.dspec_mono (hf ⟨tl⟩ _) ?_
      intro x hx
      rw [hx]
      simp only [res_post] at hc ⊢
      simp [hc]
end AutomataBuilder.MultiTapeStatesSpecs
