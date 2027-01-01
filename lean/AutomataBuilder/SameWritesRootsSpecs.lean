/-
**Stage 1's keys are the overlaps relation's combos** — the value half's `val3` residue, moved off
`build_product_same_writes_map`'s answer.

`ProductWritesEndpointSpecs`' headlines carry the value half at `val3` as

    hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k

and `PairsCovered pw k` reads `k`'s *position-0* states (`MultiTapeTerm`s at position `0`).  `val3`'s
keys are the products `build_product_same_writes_map` builds out of
`build_tape_state_combos overlaps` — one product per combination of the overlap relation's per-tape
states at the offsets the exclusion trie still allows — so every position-0 state of a key is a state
of one of those combos:

    Pos0FromCombos combos p  :=  ∀ e, Pos0State p e → ∃ combo ∈ combos, ∃ s ∈ combo,
                                    (s.tape_no, s.tape_cell_state) = e
    CombosCovered pw combos  :=  ∀ combo ∈ combos, ∀ s ∈ combo,
                                    Covered pw (s.tape_no, s.tape_cell_state)

This module proves the *term-level* half of that reduction (§1–§2): the flattening
`offset_group_path_to_product` performs, the group shape `combo_to_group` builds, and the two
bridges `pos0FromCombos_of_flatten` / `pairsCovered_of_pos0FromCombos`.  §3 states the invariants
the root builder's four mutually recursive loops carry, which is what turns `hpc` into a statement
about `combos`.

Sections:

§0 the predicates (`CombosCovered`, `GroupFromCombos`, `PathFromCombos`, `Pos0FromCombos`) and the
   two bridges;
§1 `offset_group_path_to_product`: the flat term list is the path's groups' term lists;
§2 `combo_to_group`: every term of the group is a state of its combo, at the group's offset;
§3 the four loops of `_build_product_same_writes`.

The one thing that makes §3 possible without any trie theory: the invariant is about the *product
path* and the *products vector* only, never about the exclusion trie — the recursion's descent into
`advance_exclusions`' answer is opaque to it, so the proof is the mutual fixpoint induction of the
`mutual` block (`…_build_product_same_writes.fixpoint_induct`), with no measure.
-/
import AutomataBuilder.IteratorCollectSpecs
import AutomataBuilder.NeutralWritesSpecs
import AutomataBuilder.BindingsCoveredStateEqMapSpecs
import AutomataBuilder.CompileTapesCombos
import AutomataBuilder.BuildRemapStatePathsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

-- Array literals embed a `decide (1 ≤ UScalar.cMax U8)`-style proof (see `CompileTapesCombos`).
set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le

namespace AutomataBuilder.SameWritesRootsSpecs

noncomputable section

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev Res := (core.result.Result Unit automata.multi_tape_builder.CompileTapesError) ×
  (alloc.vec.Vec OGT) × (alloc.vec.Vec MTP)

open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_succ remaining_eq_nil_of_ge
  remaining_length_pos)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)
open AutomataBuilder.NeutralWritesSpecs (Pos0State PairsCovered)
open AutomataBuilder.MapSpecs (lookupBy)
open AutomataBuilder.IterCollectSpecs (comboTerm)
open AutomataBuilder.RemapTermsSpecs (mtt_clone_id mtp_new_eq)

/-! ## §0 The predicates -/

/-- **Every state of every combo is a write `pw` has.**  `combos` is the list
`build_tape_state_combos` answers with, i.e. the overlap relation's per-tape state sets, made
explicit. -/
def CombosCovered (pw : WriteMap) (combos : List (List MTS)) : Prop :=
  ∀ combo ∈ combos, ∀ s ∈ combo, Covered pw (s.tape_no, s.tape_cell_state)

/-- **One offset group, from one combo**: its terms are `combo_to_group`'s (`comboTerm offset` of
each state), at the group's own offset. -/
def GroupFromCombos (combos : List (List MTS)) (g : OGT) : Prop :=
  ∃ off : Std.I64, ∃ combo ∈ combos, g.offset = some off ∧
    ∀ t ∈ g.terms.val, ∃ s ∈ combo,
      t.position = off ∧ t.state = (s.tape_no, s.tape_cell_state)

/-- **A product path built out of combos** — the invariant `_build_product_same_writes` carries. -/
def PathFromCombos (combos : List (List MTS)) (path : alloc.vec.Vec OGT) : Prop :=
  ∀ g ∈ path.val, GroupFromCombos combos g

/-- **The product's position-0 states are combos' states.** -/
def Pos0FromCombos (combos : List (List MTS)) (p : MTP) : Prop :=
  ∀ e : Std.U16 × Std.U32, Pos0State p e →
    ∃ combo ∈ combos, ∃ s ∈ combo, (s.tape_no, s.tape_cell_state) = e

/-- **A product list all of whose members' position-0 states come from combos.** -/
def ProductsFromCombos (combos : List (List MTS)) (products : List MTP) : Prop :=
  ∀ p ∈ products, Pos0FromCombos combos p

/-- **The identity write's value half, from the combos** — this is `hpc`'s conclusion at a product
whose position-0 states are the combos' states. -/
theorem pairsCovered_of_pos0FromCombos {combos : List (List MTS)} {pw : WriteMap} {p : MTP}
    (hpos : Pos0FromCombos combos p) (hcov : CombosCovered pw combos) : PairsCovered pw p := by
  intro e he
  obtain ⟨combo, hmem, s, hs, rfl⟩ := hpos e he
  exact hcov combo hmem s hs

/-- **A flat path's product's position-0 states come from the path's groups.** -/
theorem pos0FromCombos_of_flatten {combos : List (List MTS)} {path : alloc.vec.Vec OGT} {p : MTP}
    (hpath : PathFromCombos combos path)
    (hterms : p._terms.val = path.val.flatMap (fun g => g.terms.val)) :
    Pos0FromCombos combos p := by
  intro e he
  obtain ⟨t, ht, hpos, hst⟩ := he
  rw [hterms, List.mem_flatMap] at ht
  obtain ⟨g, hg, htg⟩ := ht
  obtain ⟨off, combo, hmem, hoff, hgrp⟩ := hpath g hg
  obtain ⟨s, hs, htp, hts⟩ := hgrp t htg
  rw [htp] at hpos
  have hzero : off = 0#i64 := hpos
  subst hzero
  exact ⟨combo, hmem, s, hs, by rw [← hts, hst]⟩

/-! ## §1 `offset_group_path_to_product` flattens the path

The two loops (`_loop0` over the path's groups, `_loop0_loop0` over one group's terms) push the
clone of every term onto the accumulator, and `MultiTapeTerm::clone` is the identity
(`RemapTermsSpecs.mtt_clone_id`). -/

/-- `List.flatMap` of the empty list (the term lists are `Vec`s, so the lemma is stated for the
projection the path loop uses). -/
theorem flatMap_nil {T : Type _} (f : OGT → List T) :
    ([] : List OGT).flatMap f = ([] : List T) := rfl

/-- **The inner loop appends the remaining terms** (`Vec::push` clones are identities). -/
theorem ogpLoop0_loop0_val {l : List MTT} :
    ∀ {iter : core.slice.iter.Iter MTT}, remaining iter = l →
    ∀ {flat v : alloc.vec.Vec MTT},
      automata.multi_tape_product_trie.offset_group_path_to_product_loop0_loop0 iter flat
        = Result.ok v → v.val = flat.val ++ l := by
  induction l with
  | nil =>
    intro iter hrem flat v h
    have hnil : core.slice.iter.IteratorSliceIter.next iter = Result.ok (none, iter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos iter hlt
        rw [hrem] at hp
        simp at hp
      · rfl
    rw [automata.multi_tape_product_trie.offset_group_path_to_product_loop0_loop0.eq_1,
      hnil] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq] at h
    rw [← h]
    simp
  | cons x rest ih =>
    intro iter hrem flat v h
    have hne : remaining iter ≠ [] := by rw [hrem]; simp
    have hlt : iter.i < iter.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons iter hlt
    rw [hrem] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next iter
        = Result.ok (some x, { slice := iter.slice, i := iter.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    rw [automata.multi_tape_product_trie.offset_group_path_to_product_loop0_loop0.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨mtt, hcl, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rw [mtt_clone_id] at hcl
    simp only [Result.ok.injEq] at hcl
    subst hcl
    obtain ⟨f1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hpushv := AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
    have hlen := ih (by rw [remaining_succ, hrem]; rfl) h
    rw [hlen, hpushv]
    simp

/-- **The group loop appends the remaining groups' term lists.** -/
theorem ogpLoop0_val {l : List OGT} :
    ∀ {iter : core.slice.iter.Iter OGT}, remaining iter = l →
    ∀ {flat v : alloc.vec.Vec MTT},
      automata.multi_tape_product_trie.offset_group_path_to_product_loop0 iter flat
        = Result.ok v → v.val = flat.val ++ l.flatMap (fun g => g.terms.val) := by
  induction l with
  | nil =>
    intro iter hrem flat v h
    have hnil : core.slice.iter.IteratorSliceIter.next iter = Result.ok (none, iter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos iter hlt
        rw [hrem] at hp
        simp at hp
      · rfl
    rw [automata.multi_tape_product_trie.offset_group_path_to_product_loop0.eq_1, hnil] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [Result.ok.injEq] at h
    rw [← h, flatMap_nil]
    simp
  | cons x rest ih =>
    intro iter hrem flat v h
    have hne : remaining iter ≠ [] := by rw [hrem]; simp
    have hlt : iter.i < iter.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hcons := remaining_cons iter hlt
    rw [hrem] at hcons
    obtain ⟨hx, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next iter
        = Result.ok (some x, { slice := iter.slice, i := iter.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, hx]
    rw [automata.multi_tape_product_trie.offset_group_path_to_product_loop0.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok] at h
    obtain ⟨it2, hit2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨f1, hstep, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    -- `Slice::iter` hands out the whole slice, so `remaining` is the group's term list
    have hrem2 : remaining it2 = x.terms.val := by
      have hit2' : it2 = (⟨alloc.vec.Vec.deref x.terms, 0#usize⟩ :
          core.slice.iter.Iter MTT) := by
        rw [AutomataBuilder.CompileTapesCombos.slice_iter_eq] at hit2
        exact (Result.ok_injective hit2).symm
      subst hit2'
      unfold remaining
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]
    have hstepv := ogpLoop0_loop0_val hrem2 hstep
    have hlen := ih (by rw [remaining_succ, hrem]; rfl) h
    rw [hlen, hstepv]
    simp [List.append_assoc]

/-- **`offset_group_path_to_product`'s terms are the path's groups' terms, concatenated.** -/
theorem ogp_terms {path : Slice OGT} {p : MTP}
    (h : automata.multi_tape_product_trie.offset_group_path_to_product path = Result.ok p) :
    p._terms.val = path.val.flatMap (fun g => g.terms.val) := by
  unfold automata.multi_tape_product_trie.offset_group_path_to_product at h
  obtain ⟨iter, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨flat, hflat, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  rw [mtp_new_eq flat] at h
  simp only [Result.ok.injEq] at h
  subst h
  have hitv : remaining iter = path.val := by
    have hit' : iter = (⟨path, 0#usize⟩ : core.slice.iter.Iter OGT) := by
      rw [AutomataBuilder.CompileTapesCombos.slice_iter_eq] at hit
      exact (Result.ok_injective hit).symm
    subst hit'
    unfold remaining
    simp
  show flat.val = path.val.flatMap _
  rw [ogpLoop0_val hitv hflat]
  simp

/-- **A position-0 state of a flattened path is a term of one of the path's groups.** -/
theorem pos0State_of_ogp {path : Slice OGT} {p : MTP}
    (h : automata.multi_tape_product_trie.offset_group_path_to_product path = Result.ok p)
    {e : Std.U16 × Std.U32} (he : Pos0State p e) :
    ∃ g ∈ path.val, ∃ t ∈ g.terms.val, t.position = 0#i64 ∧ t.state = e := by
  obtain ⟨t, ht, hpos, hst⟩ := he
  rw [ogp_terms h, List.mem_flatMap] at ht
  obtain ⟨g, hg, htg⟩ := ht
  exact ⟨g, hg, t, htg, hpos, hst⟩

/-! ## §2 `combo_to_group`'s group shape -/

/-- **A successful `debug_assert!` step can be peeled** (it only ever *fails*). -/
theorem massert_bind_eq_ok {b : Prop} [Decidable b] {α : Type _} {k : Unit → Result α} {y : α}
    (h : Aeneas.Std.bind (Aeneas.Std.massert b) k = Result.ok y) :
    ∃ u : Unit, k u = Result.ok y := by
  by_cases hb : b
  · exact ⟨(), by simpa only [Aeneas.Std.massert, hb, if_true, Aeneas.Std.bind_ok] using h⟩
  · simp only [Aeneas.Std.massert, hb, if_false, Aeneas.Std.bind_fail] at h
    exact absurd h (by simp)

/-- `OffsetGroupedTerms::new`'s value: the group carries the terms and the offset it was given. -/
theorem ogtNew_eq {terms : alloc.vec.Vec MTT} {off : Std.I64} {g : OGT}
    (h : automata.multi_tape_product_trie.OffsetGroupedTerms.new terms off = Result.ok g) :
    g.terms = terms ∧ g.offset = some off := by
  unfold automata.multi_tape_product_trie.OffsetGroupedTerms.new at h
  obtain ⟨w, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨b, w1⟩, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨u, h⟩ := massert_bind_eq_ok h
  obtain ⟨i, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨b1, i1⟩, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨u1, h⟩ := massert_bind_eq_ok h
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- **`combo_to_group`'s terms are the combo's states**, at the group's offset. -/
theorem combo_to_group_terms {combo : Slice MTS} {off : Std.I64} {g : OGT}
    (h : automata.multi_tape_builder.MultiTapeBuilder.combo_to_group combo off = Result.ok g) :
    ∀ t ∈ g.terms.val, ∃ s ∈ combo.val,
      t.position = off ∧ t.state = (s.tape_no, s.tape_cell_state) := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.combo_to_group at h
  obtain ⟨i, hi, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, hm, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨terms, hcoll, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨hterms, hoff⟩ := ogtNew_eq h
  have hval : terms.val = combo.val.map (comboTerm off) := by
    have hlen : (combo.val.map (comboTerm off)).length ≤ Std.Usize.max := by
      rw [List.length_map]; exact Slice.length_ineq combo
    have hi' : i = (⟨combo, 0#usize⟩ : core.slice.iter.Iter MTS) := by
      rw [AutomataBuilder.CompileTapesCombos.slice_iter_eq] at hi
      exact (Result.ok_injective hi).symm
    have hm' : m = ({ iter := i, f := off } :
        core.iter.adapters.map.Map (core.slice.iter.Iter MTS) _) := by
      simp only [core.iter.traits.iterator.Iterator.map.default, Aeneas.Std.bind_ok] at hm
      exact (Result.ok_injective hm).symm
    have hstep : core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter MTS)
          automata.multi_tape_builder.MultiTapeBuilder.combo_to_group.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm)
        (core.iter.traits.collect.FromIteratorVec MTT) m
        = Result.ok (alloc.vec.Vec.from (combo.val.map (comboTerm off)) hlen) := by
      rw [hm', hi']
      exact AutomataBuilder.IterCollectSpecs.collect_map_slice
        (fnInst := automata.multi_tape_builder.MultiTapeBuilder.combo_to_group.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeTerm)
        (comboTerm off) off
        (fun x => AutomataBuilder.IterCollectSpecs.comboClosure_call_mut off x) combo hlen
    rw [hstep] at hcoll
    simp only [Result.ok.injEq] at hcoll
    rw [← hcoll, alloc.vec.Vec.from_val]
  intro t ht
  rw [hterms, hval, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact ⟨s, hs, rfl, rfl⟩

/-! ## §3 The root builder's four loops

The four functions of `_build_product_same_writes`' `mutual` block carry the *same* invariant: the
products they push are the flattens of paths built out of `combos` (`Pos0FromCombos` at the pushed
suffix, `PathFromCombos` at the path they hand back).  The exclusion trie never enters it — the
descent into `advance_exclusions`' answer is opaque — so the proof is the block's mutual fixpoint
induction, with no measure and no trie theory.

Sections: §3a the invariant and its admissibility; §3b–§3e the four steps; §3f the induction. -/

/-- The invariant on a result: the path it hands back is built out of `combos`, and everything the
products vector gained is a product whose position-0 states are `combos`' states. -/
def Post (combos : List (List MTS)) (products : alloc.vec.Vec MTP) (res : Res) : Prop :=
  PathFromCombos combos res.2.1 ∧ ∃ extra : List MTP,
    res.2.2.val = products.val ++ extra ∧ ProductsFromCombos combos extra

/-! ### §3a The loop types and the four motives -/

abbrev CombosOf (combos : Slice (alloc.vec.Vec MTS)) : List (List MTS) :=
  combos.val.map (fun c => c.val)

abbrev S1 := core.slice.iter.Iter Std.I64 → alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP →
  Result Res
abbrev S2 := Std.I64 → alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res
abbrev S3 := core.slice.iter.Iter (alloc.vec.Vec MTS) → Std.I64 → alloc.vec.Vec OGT → Trie →
  alloc.vec.Vec MTP → Result Res
abbrev S4 := alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res

/-- `loop1`: the offsets loop of `_build_product_same_writes`. -/
def M1 (combos : Slice (alloc.vec.Vec MTS)) (f : S1) : Prop :=
  ∀ (iter : core.slice.iter.Iter Std.I64) (path : alloc.vec.Vec OGT) (pre : Trie)
    (products : alloc.vec.Vec MTP) (v : Res),
    f iter path pre products = Result.ok v →
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v

/-- `_for_offset`: one offset, all combos. -/
def M2 (combos : Slice (alloc.vec.Vec MTS)) (f : S2) : Prop :=
  ∀ (off : Std.I64) (path : alloc.vec.Vec OGT) (pre : Trie)
    (products : alloc.vec.Vec MTP) (v : Res),
    f off path pre products = Result.ok v →
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v

/-- The combos iterator still walks `combos`' own entries. -/
def IterFromCombos (combos : Slice (alloc.vec.Vec MTS))
    (iter : core.slice.iter.Iter (alloc.vec.Vec MTS)) : Prop :=
  ∀ c ∈ remaining iter, c.val ∈ CombosOf combos

/-- `_for_offset_loop`: the combos loop of `_for_offset`. -/
def M3 (combos : Slice (alloc.vec.Vec MTS)) (f : S3) : Prop :=
  ∀ (iter : core.slice.iter.Iter (alloc.vec.Vec MTS)) (off : Std.I64)
    (path : alloc.vec.Vec OGT) (pre : Trie) (products : alloc.vec.Vec MTP) (v : Res),
    f iter off path pre products = Result.ok v →
    IterFromCombos combos iter →
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v

/-- `_build_product_same_writes` itself. -/
def M4 (combos : Slice (alloc.vec.Vec MTS)) (f : S4) : Prop :=
  ∀ (path : alloc.vec.Vec OGT) (pre : Trie) (products : alloc.vec.Vec MTP) (v : Res),
    f path pre products = Result.ok v →
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v

/-! ### §3b The invariant's bookkeeping -/

/-- A `next` that hands out a value leaves that value at the head of `remaining`. -/
theorem remaining_next_cons {T : Type _} {it it' : core.slice.iter.Iter T} {x : T}
    (h : core.slice.iter.IteratorSliceIter.next it = Result.ok (some x, it')) :
    remaining it = x :: remaining it' := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hlt
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact remaining_cons _ hlt
  · simp at h

/-- `Vec::pop` answers the vector without its last element. -/
theorem Vec_pop_val {T : Type _} {v v' : alloc.vec.Vec T} {x : Option T}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (x, v')) :
    v'.val = v.val.dropLast := by
  unfold alloc.vec.Vec.pop at h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact alloc.vec.Vec.from_val _ _

/-- A result that keeps the products it was given is `Post`. -/
theorem Post_same {combos : List (List MTS)} {path : alloc.vec.Vec OGT}
    {products : alloc.vec.Vec MTP}
    {r : core.result.Result Unit automata.multi_tape_builder.CompileTapesError}
    (hP : PathFromCombos combos path) : Post combos products (r, path, products) :=
  ⟨hP, [], by simp, by intro p hp; exact absurd hp List.not_mem_nil⟩

/-- A result that pushes a combos-product on top is `Post`. -/
theorem Post_push {combos : List (List MTS)} {path : alloc.vec.Vec OGT}
    {products products1 : alloc.vec.Vec MTP} {mtp : MTP}
    {r : core.result.Result Unit automata.multi_tape_builder.CompileTapesError}
    (hP : PathFromCombos combos path) (hpos : Pos0FromCombos combos mtp)
    (hpush : alloc.vec.Vec.push products mtp = Result.ok products1) :
    Post combos products (r, path, products1) :=
  ⟨hP, [mtp],
    by rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush],
    by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact hpos⟩

/-- `Post` composes along the products vector. -/
theorem Post_trans {combos : List (List MTS)} {products products1 products2 : alloc.vec.Vec MTP}
    {path1 path2 : alloc.vec.Vec OGT}
    {r r' : core.result.Result Unit automata.multi_tape_builder.CompileTapesError}
    (h1 : Post combos products (r, path1, products1))
    (h2 : Post combos products1 (r', path2, products2)) :
    Post combos products (r', path2, products2) := by
  obtain ⟨-, e1, hval1, hprod1⟩ := h1
  obtain ⟨hpath2, e2, hval2, hprod2⟩ := h2
  refine ⟨hpath2, e1 ++ e2, ?_, ?_⟩
  · rw [hval2, hval1, List.append_assoc]
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hprod1 p h
    · exact hprod2 p h

/-- **A pushed path stays a combos path.** -/
theorem PathFromCombos_push {combos : List (List MTS)} {path path1 : alloc.vec.Vec OGT} {og : OGT}
    (hP : PathFromCombos combos path) (hog : GroupFromCombos combos og)
    (hpush : alloc.vec.Vec.push path og = Result.ok path1) : PathFromCombos combos path1 := by
  intro g hg
  rw [AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush] at hg
  rcases List.mem_append.mp hg with h | h
  · exact hP g h
  · rw [List.mem_singleton] at h
    subst h
    exact hog

/-- **A popped path stays a combos path.** -/
theorem PathFromCombos_pop {combos : List (List MTS)} {path2 path3 : alloc.vec.Vec OGT}
    {x : Option OGT}
    (hP : PathFromCombos combos path2)
    (hpop : alloc.vec.Vec.pop alloc.alloc.Global path2 = Result.ok (x, path3)) :
    PathFromCombos combos path3 := by
  have hval := Vec_pop_val hpop
  have hsub : path3.val.Sublist path2.val := by
    rw [hval]
    exact List.dropLast_sublist _
  exact fun g hg => hP g (hsub.subset hg)

/-- `combo_to_group` writes the offset it was given. -/
theorem combo_to_group_offset {combo : Slice MTS} {off : Std.I64} {og : OGT}
    (h : automata.multi_tape_builder.MultiTapeBuilder.combo_to_group combo off = Result.ok og) :
    og.offset = some off := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.combo_to_group at h
  obtain ⟨i, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨m, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨terms, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact (ogtNew_eq h).2

/-- **A combo of the list, made into a group, is a combos-group.** -/
theorem groupFromCombos_of_combo {combos : Slice (alloc.vec.Vec MTS)} {combo : Slice MTS}
    {off : Std.I64} {og : OGT} (hmem : combo.val ∈ CombosOf combos)
    (h : automata.multi_tape_builder.MultiTapeBuilder.combo_to_group combo off = Result.ok og) :
    GroupFromCombos (CombosOf combos) og :=
  ⟨off, combo, hmem, combo_to_group_offset h, combo_to_group_terms h⟩

/-! ### §3c The four steps -/

/-- **`loop1`'s step.** -/
theorem stepLoop1 (combos : Slice (alloc.vec.Vec MTS)) (loop1 : S1) (for_offset : S2)
    (h1 : M1 combos loop1) (h2 : M2 combos for_offset) :
    M1 combos (fun iter current_product_path product_exclusions products => do
      let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
      match o with
      | none => Result.ok (core.result.Result.Ok (), current_product_path, products)
      | some next_offset => do
        let (r, current_product_path1, products1) ←
          for_offset next_offset current_product_path product_exclusions products
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          loop1 iter1 current_product_path1 product_exclusions products1
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame automata.multi_tape_builder.CompileTapesError) residual
          Result.ok (r1, current_product_path1, products1)) := by
  intro iter path pre products v h hpath
  obtain ⟨⟨o, iter1⟩, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact Post_same hpath
  | some next_offset =>
    obtain ⟨p1, hfo, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨r, path1, products1⟩ := p1
    obtain ⟨cf, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hpost := h2 next_offset path pre products (r, path1, products1) hfo hpath
    cases cf with
    | Continue a =>
      exact Post_trans hpost (h1 iter1 path1 pre products1 v h hpost.1)
    | Break residual =>
      obtain ⟨r1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact hpost

/-- **`_for_offset`'s step.** -/
theorem stepForOffset (combos : Slice (alloc.vec.Vec MTS)) (fol : S3) (h3 : M3 combos fol) :
    M2 combos (fun next_offset current_product_path product_exclusions products => do
      let iter ← core.slice.Slice.iter combos
      fol iter next_offset current_product_path product_exclusions products) := by
  intro off path pre products v h hpath
  obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  refine h3 iter off path pre products v h ?_ hpath
  intro c hc
  have hrem : remaining iter = combos.val := by
    have h1 : iter = (⟨combos, 0#usize⟩ : core.slice.iter.Iter (alloc.vec.Vec MTS)) := by
      rw [AutomataBuilder.CompileTapesCombos.slice_iter_eq] at hiter
      exact (Result.ok_injective hiter).symm
    subst h1
    unfold remaining
    simp
  rw [hrem] at hc
  exact List.mem_map_of_mem hc

/-- **`_for_offset_loop`'s step.** -/
theorem stepForOffsetLoop (combos : Slice (alloc.vec.Vec MTS)) (fol : S3)
    (B : alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res)
    (h3 : M3 combos fol) (h4 : M4 combos B) :
    M3 combos (fun iter next_offset current_product_path product_exclusions products => do
      let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
      match o with
      | none => Result.ok (core.result.Result.Ok (), current_product_path, products)
      | some combo => do
        let s := alloc.vec.Vec.deref combo
        let offset_group ←
          automata.multi_tape_builder.MultiTapeBuilder.combo_to_group s next_offset
        let r ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions
            product_exclusions offset_group
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let current_product_path1 ← alloc.vec.Vec.push current_product_path offset_group
          let (r1, current_product_path2, products1) ←
            B current_product_path1 val products
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (_, current_product_path3) ←
              alloc.vec.Vec.pop alloc.alloc.Global current_product_path2
            fol iter1 next_offset current_product_path3 product_exclusions products1
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                (core.convert.FromSame automata.multi_tape_builder.CompileTapesError) residual
            Result.ok (r2, current_product_path2, products1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError)
              residual
          Result.ok (r1, current_product_path, products)) := by
  intro iter off path pre products v h hiter hpath
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact Post_same hpath
  | some combo =>
    obtain ⟨og, hog, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨r, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨cf, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    -- the iterator's next element is one of the combos
    have hmem : combo.val ∈ CombosOf combos := by
      have hcons := remaining_next_cons hnext
      exact hiter combo (by rw [hcons]; exact List.mem_cons_self)
    have hiter1 : IterFromCombos combos iter1 := by
      intro c hc
      have htail : remaining iter1 = (remaining iter).tail := by
        rw [remaining_next_cons hnext]
        rfl
      rw [htail] at hc
      exact hiter c (List.mem_of_mem_tail hc)
    cases cf with
    | Continue val =>
      obtain ⟨path1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hmem' : (alloc.vec.Vec.deref combo).val ∈ CombosOf combos := by
        rw [AutomataBuilder.CompileTapesCombos.deref_val]
        exact hmem
      have hogc : GroupFromCombos (CombosOf combos) og :=
        groupFromCombos_of_combo hmem' hog
      have hpath1 : PathFromCombos (CombosOf combos) path1 :=
        PathFromCombos_push hpath hogc hpush
      obtain ⟨⟨r1, path2, products1⟩, hB, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨cf1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      try simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hpost := h4 path1 val products (r1, path2, products1) hB hpath1
      cases cf1 with
      | Continue u =>
        obtain ⟨pr, hpop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨xo, path3⟩ := pr
        have hpath3 : PathFromCombos (CombosOf combos) path3 :=
          PathFromCombos_pop hpost.1 hpop
        exact Post_trans hpost (h3 iter1 off path3 pre products1 v h hiter1 hpath3)
      | Break residual =>
        obtain ⟨r2, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact hpost
    | Break residual =>
      obtain ⟨r1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact Post_same hpath

/-- **`_build_product_same_writes`'s own step.** -/
theorem stepB (combos : Slice (alloc.vec.Vec MTS)) (loop1 : S1) (h1 : M1 combos loop1) :
    M4 combos (fun current_product_path product_exclusions products => do
      let b ←
        automata.multi_tape_product_trie.MultiTapeProductTrie.has_end_product
          product_exclusions
      if b
      then Result.ok (core.result.Result.Ok (), current_product_path, products)
      else
        let b1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.has_nested_products
            product_exclusions
        if b1
        then
          let b2 ← alloc.vec.Vec.is_empty alloc.alloc.Global current_product_path
          let next_offsets ←
            if b2
            then
              do
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ some 0#i64 ] : Array
                  (Option Std.I64) 1#usize))
              Result.ok (alloc.slice.Slice.into_vec y)
            else
              automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets
                product_exclusions
          let s := alloc.vec.Vec.deref next_offsets
          let iter ← core.slice.Slice.iter s
          let offsets ←
            automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_loop0
              iter (alloc.vec.Vec.new Std.I64)
          let s1 := alloc.vec.Vec.deref offsets
          let iter1 ← core.slice.Slice.iter s1
          loop1 iter1 current_product_path product_exclusions products
        else
          let s := alloc.vec.Vec.deref current_product_path
          let mtp ←
            automata.multi_tape_product_trie.offset_group_path_to_product s
          let products1 ← alloc.vec.Vec.push products mtp
          Result.ok (core.result.Result.Ok (), current_product_path, products1)) := by
  intro path pre products v h hpath
  obtain ⟨b, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact Post_same hpath
  · rw [if_neg hb] at h
    obtain ⟨b1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h
      obtain ⟨b2, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨next_offsets, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨iter, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨offsets, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨iter1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      exact h1 iter1 path pre products v h hpath
    · rw [if_neg hb1] at h
      obtain ⟨mtp, hogp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨products1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have h' : Result.ok (core.result.Result.Ok (), path, products1) = Result.ok v := h
      simp only [Result.ok.injEq] at h'
      rw [← h']
      exact Post_push hpath
        (pos0FromCombos_of_flatten hpath
          (by rw [ogp_terms hogp, AutomataBuilder.CompileTapesCombos.deref_val]))
        hpush

/-! ### §3d Admissibility of the four motives -/

theorem admissible_ok_apply {A B : Type _} (a : A) (p : B → Prop) :
    Lean.Order.admissible (fun f : A → Result B => ∀ v : B, f a = Result.ok v → p v) := by
  intro c hc h v hv
  unfold Aeneas.Std.Result at *
  have hc' : Lean.Order.chain (fun y => ∃ f, c f ∧ f a = y) := Lean.Order.chain_apply hc a
  have hcsup : Lean.Order.CCPO.csup hc' = Data.Coinductive.ITree.ret v := by
    show Lean.Order.fun_csup c hc a = Data.Coinductive.ITree.ret v
    rw [Lean.Order.fun_csup_eq c hc]
    exact hv
  obtain ⟨f, hf, hfa⟩ := Data.Coinductive.ITree.csup_ret_mem hc' hcsup
  exact h f hf v hfa

/-- The `ok`-form with three arguments. -/
theorem admissible_ok3 {A B C D : Type _} (post : A → B → C → D → Prop) :
    Lean.Order.admissible (fun f : A → B → C → Result D =>
      ∀ a b c (v : D), f a b c = Result.ok v → post a b c v) := by
  apply Lean.Order.admissible_pi
  intro a
  apply Lean.Order.admissible_pi
  intro b
  apply Lean.Order.admissible_pi
  intro c
  refine Lean.Order.admissible_apply (P := fun (_ : A) (g : B → C → Result D) =>
    ∀ v, g b c = Result.ok v → post a b c v) a ?_
  refine Lean.Order.admissible_apply (P := fun (_ : B) (h : C → Result D) =>
    ∀ v, h c = Result.ok v → post a b c v) b ?_
  exact admissible_ok_apply c (post a b c)

/-- The `ok`-form with four arguments. -/
theorem admissible_ok4 {A B C D E : Type _} (post : A → B → C → D → E → Prop) :
    Lean.Order.admissible (fun f : A → B → C → D → Result E =>
      ∀ a b c d (v : E), f a b c d = Result.ok v → post a b c d v) := by
  apply Lean.Order.admissible_pi
  intro a
  apply Lean.Order.admissible_pi
  intro b
  apply Lean.Order.admissible_pi
  intro c
  apply Lean.Order.admissible_pi
  intro d
  refine Lean.Order.admissible_apply (P := fun (_ : A) (g : B → C → D → Result E) =>
    ∀ v, g b c d = Result.ok v → post a b c d v) a ?_
  refine Lean.Order.admissible_apply (P := fun (_ : B) (h : C → D → Result E) =>
    ∀ v, h c d = Result.ok v → post a b c d v) b ?_
  refine Lean.Order.admissible_apply (P := fun (_ : C) (i : D → Result E) =>
    ∀ v, i d = Result.ok v → post a b c d v) c ?_
  exact admissible_ok_apply d (post a b c d)

/-- The `ok`-form with five arguments. -/
theorem admissible_ok5 {A B C D E F : Type _} (post : A → B → C → D → E → F → Prop) :
    Lean.Order.admissible (fun f : A → B → C → D → E → Result F =>
      ∀ a b c d e (v : F), f a b c d e = Result.ok v → post a b c d e v) := by
  apply Lean.Order.admissible_pi
  intro a
  apply Lean.Order.admissible_pi
  intro b
  apply Lean.Order.admissible_pi
  intro c
  apply Lean.Order.admissible_pi
  intro d
  apply Lean.Order.admissible_pi
  intro e
  refine Lean.Order.admissible_apply (P := fun (_ : A) (g : B → C → D → E → Result F) =>
    ∀ v, g b c d e = Result.ok v → post a b c d e v) a ?_
  refine Lean.Order.admissible_apply (P := fun (_ : B) (h : C → D → E → Result F) =>
    ∀ v, h c d e = Result.ok v → post a b c d e v) b ?_
  refine Lean.Order.admissible_apply (P := fun (_ : C) (i : D → E → Result F) =>
    ∀ v, i d e = Result.ok v → post a b c d e v) c ?_
  refine Lean.Order.admissible_apply (P := fun (_ : D) (j : E → Result F) =>
    ∀ v, j e = Result.ok v → post a b c d e v) d ?_
  exact admissible_ok_apply e (post a b c d e)

theorem admissible_M1 (combos : Slice (alloc.vec.Vec MTS)) :
    Lean.Order.admissible (M1 combos) :=
  admissible_ok4 (fun _ path _ products v =>
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v)

theorem admissible_M2 (combos : Slice (alloc.vec.Vec MTS)) :
    Lean.Order.admissible (M2 combos) :=
  admissible_ok4 (fun _ path _ products v =>
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v)

theorem admissible_M3 (combos : Slice (alloc.vec.Vec MTS)) :
    Lean.Order.admissible (M3 combos) :=
  admissible_ok5 (fun iter _ path _ products v =>
    IterFromCombos combos iter → PathFromCombos (CombosOf combos) path →
      Post (CombosOf combos) products v)

theorem admissible_M4 (combos : Slice (alloc.vec.Vec MTS)) :
    Lean.Order.admissible (M4 combos) :=
  admissible_ok3 (fun path _ products v =>
    PathFromCombos (CombosOf combos) path → Post (CombosOf combos) products v)

/-- **The root builder's invariant**, by the block's mutual fixpoint induction. -/
theorem invBuild (combos : Slice (alloc.vec.Vec MTS)) :
    M4 combos (automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes combos) :=
  automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes.fixpoint_induct
    combos (M1 combos) (M2 combos) (M3 combos) (M4 combos)
    (admissible_M1 combos) (admissible_M2 combos) (admissible_M3 combos) (admissible_M4 combos)
    (fun loop1 for_offset h1 h2 => stepLoop1 combos loop1 for_offset h1 h2)
    (fun fol h3 => stepForOffset combos fol h3)
    (fun fol B h3 h4 => stepForOffsetLoop combos fol B h3 h4)
    (fun loop1 h1 => stepB combos loop1 h1)

/-! ## §4 The root products -/

/-- The singleton array literal's vector has one element. -/
theorem into_vec_singleton {T : Type _} (v : T) :
    (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v]))).val = [v] := by
  simp [Std.Array.to_slice, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Slice.from_val]

/-- `?` at a trie error is `ok (Err …)`. -/
theorem fromResidual_trie_eq (e : automata.multi_tape_product_trie.TrieError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec MTP)
        (automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError)
        (core.result.Result.Err e : core.result.Result Never
          automata.multi_tape_product_trie.TrieError)
      = Result.ok (core.result.Result.Err (automata.multi_tape_builder.CompileTapesError.Trie e)) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError.from,
    Aeneas.Std.bind_ok]
  rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind]

/-- **Every product `_build_product_same_writes_root` builds has combos-states at position
`0`.**  The path it starts from is the singleton `[combo_to_group combo 0]` (`invBuild`'s
premise), and the invariant carries the products. -/
theorem rootProducts (combo : Slice MTS) (combos : Slice (alloc.vec.Vec MTS)) (pre : Trie)
    (products : alloc.vec.Vec MTP) (hmem : combo.val ∈ CombosOf combos)
    (h : automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_root
      combo combos pre = Result.ok (core.result.Result.Ok products)) :
    ProductsFromCombos (CombosOf combos) products.val := by
  unfold automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_root at h
  obtain ⟨og, hog, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨r, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨cf, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i val
    obtain ⟨y, hy, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨⟨r1, path1, products1⟩, hB, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨cf1, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · rename_i u
      -- the path `B` is handed is the singleton `[og]`
      have hret : (alloc.slice.Slice.into_vec y).val = [og] := by
        have hy' : y = Std.Array.to_slice (Array.make 1#usize [og]) := by
          exact (Result.ok_injective hy).symm
        rw [hy']
        exact into_vec_singleton og
      have hpath : PathFromCombos (CombosOf combos) (alloc.slice.Slice.into_vec y) := by
        intro g hg
        rw [hret] at hg
        rw [List.mem_singleton] at hg
        subst hg
        exact groupFromCombos_of_combo hmem hog
      have hpost := invBuild combos (alloc.slice.Slice.into_vec y) val
        (alloc.vec.Vec.new MTP) (r1, path1, products1) hB hpath
      obtain ⟨-, e, hval, hprod⟩ := hpost
      simp only [Result.ok.injEq] at h
      injection h with hpp
      rw [← hpp, hval, show (alloc.vec.Vec.new MTP).val = ([] : List MTP) from rfl,
        List.nil_append]
      exact hprod
    · rename_i residual
      cases residual with
      | Ok x => nomatch x
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          at h
        rw [AutomataBuilder.ComboLeafSpecs.bind_ok_bind] at h
        simp only [Result.ok.injEq] at h
        cases h
  · rename_i residual
    cases residual with
    | Ok x => nomatch x
    | Err e =>
      rw [fromResidual_trie_eq e] at h
      simp only [Result.ok.injEq] at h
      cases h

end

end AutomataBuilder.SameWritesRootsSpecs
