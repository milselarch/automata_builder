/-
`AutomataTransitionsGroup::add_transition` as the per-combo residue consumes it.

`AddTransitionSpecs.add_transition_fresh` states the *fresh-key* branch with its three side
conditions as hypotheses (`hget`, `hguard`, `hloop`).  `_transition_for_combo` does not have them:
it is one monadic step whose `ok` result is all we know.  This module therefore states the
result in the shape the residue needs, with **no** side conditions:

* `add_transition_shape` — every `ok` result of `add_transition` is either the fresh insertion
  (explicit field equations, the appended transition being `⟨ts, os, ann⟩`) or has `r ≠ Ok true`
  and leaves the group alone (which covers the out-of-bounds guard, the invalid-term scan and the
  duplicate-key branches);
* `mapWF_of_add_transition` — `MapWF` is preserved;
* `add_transition_ok_true` — on `Ok true`: `MapWF`, the field equations and the *rules* statement
  (`groupRules` grows by exactly the new transition's rule);
* `add_transition_ok_false` — on `Ok false` (duplicate key, same output state): the group is
  unchanged, and the new transition's rule is *already* one of the group's rules — this is where
  `MapWF` is used, via `getGo_mem` (the entry the lookup found) and `eqList_map` (`toTransition`
  only reads the two fields `Term`'s `PartialEq` compares);
* `add_transition_err` — on `Err e`: the group is unchanged.

The side conditions are obtained from the `ok` hypothesis by peeling the `do` block with
`ResultLaws.bind_eq_ok`, one bind at a time — including the opaque `alloc.fmt.format` in the two
error branches (the message is irrelevant: the group is a *parameter* of that branch, not
something computed by the formatting chain).  No axiom is needed for that, and nothing here
assumes the branches terminate.
-/
import AutomataBuilder.AddTransitionSpecs
import AutomataBuilder.CompileTapesRefinement
import AutomataBuilder.HashMapAssocSpecs
import AutomataBuilder.ResultLaws

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.ResultLaws

namespace AutomataBuilder.AddTransitionMapSpecs

abbrev TermVec := alloc.vec.Vec automata.terms.Term

/-! ## §1 The pieces the duplicate branch needs -/

/-- The `Term → Transition` image of one term: exactly the fields `Term`'s Rust `PartialEq`
compares, plus the constant tape slot `0`. -/
abbrev toTermPair (tm : automata.terms.Term) :
    AutomataBuilder.SingleTapeCompilation.Pos ×
      (AutomataBuilder.SingleTapeCompilation.TapeNo ×
        AutomataBuilder.SingleTapeCompilation.CellState) :=
  (tm.position.val, (0, tm.state.val))

theorem termBEq_toTermPair (a b : automata.terms.Term)
    (h : AutomataBuilder.HashMapAssocSpecs.termBEq a b = true) :
    toTermPair a = toTermPair b := by
  simp only [AutomataBuilder.HashMapAssocSpecs.termBEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [toTermPair, h.1, h.2]

/-- **`Vec::index` that succeeds reads the element out of the list.** -/
theorem getElem?_of_vec_index {α : Type _} {v : alloc.vec.Vec α} {i : Std.Usize} {y : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok y) :
    v.val[i.val]? = some y := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · exfalso
    exact absurd h (by simp)
  · rename_i x hx
    simp only [Result.ok.injEq] at h
    rw [← h]
    exact hx

/-- A transition whose `toTransition` image is the query's: its input terms are the equal key
(field-wise, see `eqT`) and its output state is the query's. -/
theorem toTransition_eq {t : ATr} {ts : TermVec} {os : Std.U32} {ann : String} {k : TermVec}
    (hterms : t.input_terms.val = k.val)
    (heq : AutomataBuilder.HashMapAssocSpecs.eqT k ts = Result.ok true)
    (hos : t.output_state = os) :
    toTransition t = toTransition ⟨ts, os, ann⟩ := by
  obtain ⟨it, o, an⟩ := t
  simp only at hterms hos
  have hh : AutomataBuilder.KeyEqSpecs.eqList
      AutomataBuilder.HashMapAssocSpecs.termBEq k.val ts.val = true := by
    have hv := AutomataBuilder.HashMapAssocSpecs.vecTerm_eq k ts
    rw [heq, Result.ok.injEq] at hv
    exact hv.symm
  have hmap : k.val.map toTermPair = ts.val.map toTermPair :=
    AutomataBuilder.HashMapAssocSpecs.eqList_map
      AutomataBuilder.HashMapAssocSpecs.termBEq toTermPair termBEq_toTermPair hh
  simp only [toTransition]
  rw [hterms, hmap, hos]

/-! ## §2 The duplicate branch -/

/-- The duplicate-key branch of `add_transition`, in `ok` form: whichever of its two ends is
taken, the group is returned unchanged and the outcome is not `Ok true`. -/
theorem add_transition_dup_unchanged (self : Group) (ts : TermVec) (os : Std.U32)
    (ban : Bool) (ann : String) (i : Std.Usize) (r : core.result.Result Bool String)
    (g' : Group)
    (hget : std.collections.hash.map.HashMap.get
        AutomataBuilder.HashMapAssocSpecs.EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        AutomataBuilder.HashMapAssocSpecs.EQI self.transitions_map ts
      = Result.ok (some i))
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (r, g')) :
    r ≠ core.result.Result.Ok true ∧ g' = self := by
  unfold automata.rule_generator.AutomataTransitionsGroup.add_transition at h
  rw [hget, Aeneas.Std.bind_ok] at h
  obtain ⟨et, het, h⟩ := bind_eq_ok h
  split at h
  · have hp := Result.ok_injective h
    have h1 : (core.result.Result.Ok false) = r := congrArg Prod.fst hp
    have h2 : self = g' := congrArg Prod.snd hp
    subst h2
    refine ⟨?_, rfl⟩
    rw [← h1]
    intro hh
    cases hh
  · obtain ⟨s1, -, h⟩ := bind_eq_ok h
    obtain ⟨v1, -, h⟩ := bind_eq_ok h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    obtain ⟨v3, -, h⟩ := bind_eq_ok h
    obtain ⟨v4, -, h⟩ := bind_eq_ok h
    obtain ⟨v5, -, h⟩ := bind_eq_ok h
    obtain ⟨v6, -, h⟩ := bind_eq_ok h
    obtain ⟨v7, -, h⟩ := bind_eq_ok h
    obtain ⟨v8, -, h⟩ := bind_eq_ok h
    have hp := Result.ok_injective h
    have h1 : core.result.Result.Err v8 = r := congrArg Prod.fst hp
    have h2 : self = g' := congrArg Prod.snd hp
    subst h2
    refine ⟨?_, rfl⟩
    rw [← h1]
    intro hh
    cases hh

/-- The duplicate branch *at the matching output state*: the stored transition is the one the
lookup's index points at, and its output state is the query's. -/
theorem add_transition_dup_false (self : Group) (ts : TermVec) (os : Std.U32)
    (ban : Bool) (ann : String) (i : Std.Usize) (g' : Group)
    (hget : std.collections.hash.map.HashMap.get
        AutomataBuilder.HashMapAssocSpecs.EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        AutomataBuilder.HashMapAssocSpecs.EQI self.transitions_map ts
      = Result.ok (some i))
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (core.result.Result.Ok false, g')) :
    ∃ et : ATr, self.transitions.val[i.val]? = some et ∧ et.output_state = os := by
  unfold automata.rule_generator.AutomataTransitionsGroup.add_transition at h
  rw [hget, Aeneas.Std.bind_ok] at h
  obtain ⟨et, het, h⟩ := bind_eq_ok h
  split at h
  · rename_i hge
    exact ⟨et, getElem?_of_vec_index het, hge⟩
  · obtain ⟨s1, -, h⟩ := bind_eq_ok h
    obtain ⟨v11, -, h⟩ := bind_eq_ok h
    obtain ⟨v12, -, h⟩ := bind_eq_ok h
    obtain ⟨v13, -, h⟩ := bind_eq_ok h
    obtain ⟨v14, -, h⟩ := bind_eq_ok h
    obtain ⟨v15, -, h⟩ := bind_eq_ok h
    obtain ⟨v16, -, h⟩ := bind_eq_ok h
    obtain ⟨v17, -, h⟩ := bind_eq_ok h
    obtain ⟨v18, -, h⟩ := bind_eq_ok h
    have hp := Result.ok_injective h
    have h1 : core.result.Result.Err v18 = (core.result.Result.Ok false) := congrArg Prod.fst hp
    exact absurd h1 (by intro hh; cases hh)

/-- **`add_transition`, duplicate-key branch: the new transition's rule is already there.** -/
theorem add_transition_dup_rule (self : Group) (ts : TermVec) (os : Std.U32)
    (ban : Bool) (ann : String) (i : Std.Usize) (ρ : AutomataBuilder.SingleTapeCompilation.Remap) (g' : Group)
    (hwf : MapWF self)
    (hget : std.collections.hash.map.HashMap.get
        AutomataBuilder.HashMapAssocSpecs.EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        AutomataBuilder.HashMapAssocSpecs.EQI self.transitions_map ts
      = Result.ok (some i))
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (core.result.Result.Ok false, g')) :
    ∀ R : AutomataBuilder.SingleTapeCompilation.SRule,
      R ∈ [⟨ts, os, ann⟩].filterMap (toSRuleA ρ) → R ∈ groupRules ρ self := by
  obtain ⟨et, het, hos⟩ := add_transition_dup_false self ts os ban ann i g' hget h
  obtain ⟨k, hk, heq⟩ := AutomataBuilder.HashMapAssocSpecs.getGo_mem ts i
    self.transitions_map.entries (hget : std.collections.hash.map.HashMap._getGo
      (core.borrow.Borrow.Blanket TermVec) AutomataBuilder.HashMapAssocSpecs.EQI
      ts self.transitions_map.entries = Result.ok (some i))
  obtain ⟨t0, ht0, hkv⟩ := hwf k i hk
  have het0 : et = t0 := by
    rw [het] at ht0
    exact Option.some.inj ht0
  rw [het0] at hos
  have hmem : t0 ∈ self.transitions.val := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ht0
    rw [← heq]
    exact List.getElem_mem hlt
  intro R hR
  have ht : toSRuleA ρ t0 = some R := by
    rw [List.mem_filterMap] at hR
    obtain ⟨t', ht', hR'⟩ := hR
    simp only [List.mem_singleton] at ht'
    subst ht'
    simp only [toSRuleA]
    rw [toTransition_eq hkv heq hos]
    exact hR'
  rw [groupRules_eq_filterMap]
  exact List.mem_filterMap.mpr ⟨t0, hmem, ht⟩

/-- **`MapWF` is preserved by a fresh insertion**: the old entries still point at their
transitions (the list only grew at the end), and the new entry points at the appended
transition. -/
theorem mapWF_fresh {self g' : Group} {ts : TermVec} {t : ATr}
    (hwf : MapWF self)
    (hmap : g'.transitions_map.entries = self.transitions_map.entries ++
      [(ts, alloc.vec.Vec.len self.transitions)])
    (hval : g'.transitions.val = self.transitions.val ++ [t])
    (ht : t.input_terms.val = ts.val) :
    MapWF g' := by
  intro k v hv
  rw [hmap, List.mem_append] at hv
  rcases hv with hv | hv
  · obtain ⟨t0, hget0, hk⟩ := hwf k v hv
    have hlt : v.val < self.transitions.val.length := by
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hget0
      exact h
    refine ⟨t0, ?_, hk⟩
    rw [hval, List.getElem?_append_left hlt]
    exact hget0
  · simp only [List.mem_singleton] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨t, ?_, ht⟩
    rw [hval, alloc.vec.Vec.len_val, List.getElem?_concat_length]

/-! ## §3 The shapes -/

/-- **Every `ok` result of `add_transition`**, with no side conditions: either the fresh insertion
(field equations, the appended transition being `⟨ts, os, ann⟩`), or the group is returned
unchanged and the outcome is not `Ok true` (the out-of-bounds guard, the invalid-term scan and
the duplicate-key branches). -/
theorem add_transition_shape (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (r : core.result.Result Bool String) (g' : Group)
    (h0 : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (r, g')) :
    (r = core.result.Result.Ok true ∧
      g'.num_states = self.num_states ∧
      g'.transitions_map.entries = self.transitions_map.entries ++
        [(ts, alloc.vec.Vec.len self.transitions)] ∧
      g'.transitions.val = self.transitions.val ++ [⟨ts, os, ann⟩]) ∨
    (r ≠ core.result.Result.Ok true ∧ g' = self) := by
  have h := h0
  unfold automata.rule_generator.AutomataTransitionsGroup.add_transition at h
  obtain ⟨o, hget, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨ns, -, h⟩ := bind_eq_ok h
    obtain ⟨ii, -, h⟩ := bind_eq_ok h
    split at h
    · -- out-of-bounds guard: the error chain leaves the group alone
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      obtain ⟨a2, -, h⟩ := bind_eq_ok h
      obtain ⟨a3, -, h⟩ := bind_eq_ok h
      obtain ⟨s, -, h⟩ := bind_eq_ok h
      obtain ⟨s1, -, h⟩ := bind_eq_ok h
      have hp := Result.ok_injective h
      have h1 : core.result.Result.Err s1 = r := congrArg Prod.fst hp
      have h2 : self = g' := congrArg Prod.snd hp
      refine Or.inr ⟨?_, h2.symm⟩
      rw [← h1]
      intro hh
      cases hh
    · -- fresh key: the insertion
      obtain ⟨it, -, h⟩ := bind_eq_ok h
      obtain ⟨inv, hloop, h⟩ := bind_eq_ok h
      cases inv with
      | none =>
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨p, hins, h⟩ := bind_eq_ok h
        obtain ⟨p1, hm⟩ := p
        obtain ⟨v1, hpush, h⟩ := bind_eq_ok h
        have hp := Result.ok_injective h
        have h1 : core.result.Result.Ok true = r := congrArg Prod.fst hp
        have h2 : ({ self with transitions_map := hm, transitions := v1 } : Group) = g' :=
          congrArg Prod.snd hp
        subst h2
        have hvts : v = ts := by
          rw [AutomataBuilder.AddTransitionSpecs.vecTerm_clone_id ts] at hv
          exact (Result.ok_injective hv).symm
        rw [hvts] at hins
        rw [AutomataBuilder.HashMapAssocSpecs.hashMap_get_none_insert self.transitions_map ts
          (alloc.vec.Vec.len self.transitions) hget] at hins
        have hins' : hm.entries = self.transitions_map.entries ++
            [(ts, alloc.vec.Vec.len self.transitions)] := by
          have hh : ({ entries := self.transitions_map.entries ++
              [(ts, alloc.vec.Vec.len self.transitions)] } :
              std.collections.hash.map.HashMap TermVec Std.Usize
                std.hash.random.RandomState alloc.alloc.Global) = hm :=
            congrArg Prod.snd (Result.ok_injective hins)
          rw [← hh]
        have hpush' : v1.val = self.transitions.val ++ [⟨ts, os, ann⟩] :=
          AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq_of_ok hpush
        exact Or.inl ⟨h1.symm, rfl, hins', hpush'⟩
      | some err =>
        have hp := Result.ok_injective h
        have h1 : core.result.Result.Err err = r := congrArg Prod.fst hp
        have h2 : self = g' := congrArg Prod.snd hp
        refine Or.inr ⟨?_, h2.symm⟩
        rw [← h1]
        intro hh
        cases hh
  | some i =>
    obtain ⟨h1, h2⟩ := add_transition_dup_unchanged self ts os ban ann i r g' hget h0
    exact Or.inr ⟨h1, h2⟩

/-- **`MapWF` is preserved by `add_transition`** (either branch). -/
theorem mapWF_of_add_transition (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (r : core.result.Result Bool String) (g' : Group)
    (hwf : MapWF self)
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (r, g')) :
    MapWF g' := by
  rcases add_transition_shape self ts os ban ann r g' h with ⟨-, hns, hmap, hval⟩ | ⟨-, hg⟩
  · refine mapWF_fresh hwf hmap hval ?_
    rfl
  · subst hg
    exact hwf

/-- **The fresh branch, in the shape the residue consumes.**  On `Ok true` the group's rules grow
by exactly the appended transition's rule. -/
theorem add_transition_ok_true (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (ρ : AutomataBuilder.SingleTapeCompilation.Remap) (g' : Group)
    (hwf : MapWF self)
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (core.result.Result.Ok true, g')) :
    MapWF g' ∧
    g'.num_states = self.num_states ∧
    g'.transitions_map.entries = self.transitions_map.entries ++
      [(ts, alloc.vec.Vec.len self.transitions)] ∧
    g'.transitions.val = self.transitions.val ++ [⟨ts, os, ann⟩] ∧
    (∀ R : AutomataBuilder.SingleTapeCompilation.SRule,
      R ∈ groupRules ρ g' ↔
        R ∈ groupRules ρ self ∨ R ∈ [⟨ts, os, ann⟩].filterMap (toSRuleA ρ)) := by
  rcases add_transition_shape self ts os ban ann _ _ h with ⟨-, hns, hmap, hval⟩ | ⟨hne, hg⟩
  · refine ⟨mapWF_fresh hwf hmap hval rfl, hns, hmap, hval, ?_⟩
    intro R
    rw [groupRules_eq_filterMap, hval, List.filterMap_append, groupRules_eq_filterMap,
      List.mem_append]
  · exact absurd rfl hne

/-- **The duplicate branch, in the shape the residue consumes.**  On `Ok false` the group is
returned unchanged, and the new transition's rule is already one of its rules (`MapWF` says the
transition the map's index points at has the same input terms, and the branch requires the same
output state). -/
theorem add_transition_ok_false (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (i : Std.Usize) (ρ : AutomataBuilder.SingleTapeCompilation.Remap) (g' : Group)
    (hwf : MapWF self)
    (hget : std.collections.hash.map.HashMap.get
        AutomataBuilder.HashMapAssocSpecs.EQI
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        (core.borrow.Borrow.Blanket TermVec)
        (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          automata.terms.Term.Insts.CoreHashHash)
        AutomataBuilder.HashMapAssocSpecs.EQI self.transitions_map ts
      = Result.ok (some i))
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (core.result.Result.Ok false, g')) :
    g' = self ∧
    (∀ R : AutomataBuilder.SingleTapeCompilation.SRule,
      R ∈ [⟨ts, os, ann⟩].filterMap (toSRuleA ρ) → R ∈ groupRules ρ self) :=
  ⟨(add_transition_dup_unchanged self ts os ban ann i
      (core.result.Result.Ok false) g' hget h).2,
   add_transition_dup_rule self ts os ban ann i ρ g' hwf hget h⟩

/-- **The error branch: the group is returned unchanged.** -/
theorem add_transition_err (self : Group) (ts : TermVec) (os : Std.U32) (ban : Bool)
    (ann : String) (e : String) (g' : Group)
    (h : automata.rule_generator.AutomataTransitionsGroup.add_transition
        self ts os ban ann = Result.ok (core.result.Result.Err e, g')) :
    g' = self := by
  rcases add_transition_shape self ts os ban ann _ _ h with ⟨h1, -⟩ | ⟨-, hg⟩
  · exact absurd h1 (by intro hh; cases hh)
  · exact hg

end AutomataBuilder.AddTransitionMapSpecs
