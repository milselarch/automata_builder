/-
`TapeOverlaps::get_states_for_tape`: `BTreeMap::keys` → `Iterator::filter` (keep the keys whose
`tape_no` is the argument) → `Iterator::map` (the identity) → `Iterator::collect` into a
`BTreeSet`. This discharges the last stated residual of the enumeration layer
(`GetStatesForTapeSpec` in `BuildRemapStatePathsSpecs`).

The three adaptors are modelled (`Filter`/`Map` are structures, `Filter::next` is a
`partial_fixpoint` loop, `BTreeSet::from_iter` is a fuel-free insert loop), so this is now an
ordinary induction on the entry list.
-/
import AutomataBuilder.BTreeEntrySpecs
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.IteratorSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.KeyEqSpecs
open AutomataBuilder.MapSpecs AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.BuildRemapStatePathsSpecs AutomataBuilder.VecOrdSpecs

namespace AutomataBuilder.GetStatesForTapeSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev InnerMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev OuterMap := alloc.collections.btree.map.BTreeMap MTState InnerMap alloc.alloc.Global
abbrev KeysT := alloc.collections.btree.map.Keys MTState InnerMap

/-! ## §1 Membership of the pure set insert -/

theorem mem_setInsertBy {T : Type _} (eq : T → T → Bool)
    (hc : ∀ a b : T, eq a b = true ↔ a = b) (t : T) :
    ∀ (l : List T) (x : T), x ∈ (setInsertBy eq t l).2 ↔ x = t ∨ x ∈ l := by
  intro l
  induction l with
  | nil => intro x; simp [setInsertBy]
  | cons t' rest ih =>
    intro x
    rw [setInsertBy]
    split
    · rename_i heq
      have htt' : t = t' := (hc t t').mp heq
      subst htt'
      simp only [List.mem_cons, ih x]
      tauto
    · rename_i heq
      simp only [List.mem_cons, ih x]
      tauto

/-! ## §2 The composed iterator -/

abbrev Closure0 := automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure
abbrev Closure1 := automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure_1
abbrev KeysInst := alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK MTState InnerMap
abbrev PredInst := automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MultiTapeStateBool
abbrev IdentInst := automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev FilterT := core.iter.adapters.filter.Filter KeysT Closure0
abbrev MapT := core.iter.adapters.map.Map FilterT Closure1
noncomputable abbrev FilterInst := core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
  (I := KeysT) (P := Closure0) (Clause0_Item := MTState) KeysInst PredInst
noncomputable abbrev MapInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (I := FilterT) (F := Closure1) (B := MTState) (Clause0_Item := MTState) FilterInst IdentInst
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
noncomputable abbrev FromIterInst := alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
  (T := MTState) MTStateOrd

/-- The predicate closure compares the tape number. -/
theorem pred_call_mut (tn : Closure0) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0MultiTapeStateBool.call_mut
        tn x = Result.ok (decide (x.tape_no = tn), tn) := rfl

/-- The map closure is the identity. -/
theorem ident_call_mut (u : Closure1) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut
      u x = Result.ok (x, u) := by
  cases u
  simp [IdentInst,
    automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState,
    automata.tape_overlaps.TapeOverlaps.get_states_for_tape.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut,
    Aeneas.Std.bind_ok]

/-! ## §3 The filter's steps -/

theorem Filter_next_nil (tn : Closure0) :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
        ({ iter := { keys := [] }, pred := tn } : FilterT) =
      Result.ok (none, { iter := { keys := [] }, pred := tn }) := by
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [KeysInst, alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem Filter_next_true (x : MTState) (rest : List MTState) (tn : Closure0)
    (h : decide (x.tape_no = tn) = true) :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
        ({ iter := { keys := x :: rest }, pred := tn } : FilterT) =
      Result.ok (some x, { iter := { keys := rest }, pred := tn }) := by
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [KeysInst, alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    PredInst, pred_call_mut, Aeneas.Std.bind_ok, uncurry_apply_pair, h, if_pos, reduceIte]

theorem Filter_next_false (x : MTState) (rest : List MTState) (tn : Closure0)
    (h : decide (x.tape_no = tn) = false) :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
        ({ iter := { keys := x :: rest }, pred := tn } : FilterT) =
      core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
        ({ iter := { keys := rest }, pred := tn } : FilterT) := by
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [KeysInst, alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    PredInst, pred_call_mut, Aeneas.Std.bind_ok, uncurry_apply_pair, h, Bool.false_eq_true, if_neg,
    reduceIte]

/-- The filter's step: it yields the first remaining key whose tape number matches. -/
theorem Filter_next_drain :
    ∀ (l : List MTState) (tn : Closure0) (o : Option MTState) (l' : List MTState),
      core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
          ({ iter := { keys := l }, pred := tn } : FilterT) =
          Result.ok (o, { iter := { keys := l' }, pred := tn }) →
      (o = none ∧ (∀ x ∈ l, decide (x.tape_no = tn) = false) ∧ l' = []) ∨
      (∃ pre y post, l = pre ++ y :: post ∧ o = some y ∧ l' = post ∧
        decide (y.tape_no = tn) = true ∧ ∀ z ∈ pre, decide (z.tape_no = tn) = false) := by
  intro l
  induction l with
  | nil =>
    intro tn o l' h
    rw [Filter_next_nil] at h
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, hst⟩ := h
    have hl' : l' = [] := by
      have := congrArg (fun s : FilterT => s.iter.keys) hst
      simpa using this.symm
    subst hl'
    exact Or.inl ⟨rfl, by simp, rfl⟩
  | cons x rest ih =>
    intro tn o l' h
    by_cases hx : decide (x.tape_no = tn) = true
    · rw [Filter_next_true x rest tn hx] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨ho, hst⟩ := h
      have hl'v : l' = rest := by
        have hk := congrArg (fun s : FilterT => s.iter.keys) hst
        simpa using hk.symm
      refine Or.inr ⟨[], x, rest, by simp, ho.symm, ?_, hx, by simp⟩
      rw [hl'v]
    · have hx' : decide (x.tape_no = tn) = false := by
        cases hdec : decide (x.tape_no = tn) with
        | false => rfl
        | true => exact absurd hdec hx
      rw [Filter_next_false x rest tn hx'] at h
      rcases ih tn o l' h with ⟨h1, h2, h3⟩ | ⟨pre, y, post, hl, ho, hl', hy, hpre⟩
      · exact Or.inl ⟨h1, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hx'
          · exact h2 z hz, h3⟩
      · exact Or.inr ⟨x :: pre, y, post, by rw [hl]; simp, ho, hl', hy,
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hx'
            · exact hpre z hz⟩

/-! ## §4 The `from_iter` loop over the composed iterator -/

theorem Filter_next_exists :
    ∀ (l : List MTState) (tn : Closure0),
      ∃ (o : Option MTState) (l' : List MTState),
        core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next KeysInst PredInst
          ({ iter := { keys := l }, pred := tn } : FilterT) =
          Result.ok (o, { iter := { keys := l' }, pred := tn }) := by
  intro l
  induction l with
  | nil => intro tn; exact ⟨none, [], Filter_next_nil tn⟩
  | cons x rest ih =>
    intro tn
    by_cases hx : decide (x.tape_no = tn) = true
    · exact ⟨some x, rest, Filter_next_true x rest tn hx⟩
    · have hx' : decide (x.tape_no = tn) = false := by
        cases hdec : decide (x.tape_no = tn) with
        | false => rfl
        | true => exact absurd hdec hx
      obtain ⟨o, l', h⟩ := ih tn
      exact ⟨o, l', by rw [Filter_next_false x rest tn hx']; exact h⟩

theorem from_iter_aux_none_of_filter (l l' : List MTState) (tn : Closure0) (s : MTSSet)
    (hfilter : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
      KeysInst PredInst ({ iter := { keys := l }, pred := tn } : FilterT) =
      Result.ok (none, { iter := { keys := l' }, pred := tn })) :
    alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd MapInst
        ({ iter := { iter := { keys := l }, pred := tn }, f := () } : MapT) s =
      Result.ok s := by
  rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
  simp only [MapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    hfilter, Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem from_iter_aux_some_of_filter (l l' : List MTState) (y : MTState) (tn : Closure0)
    (s : MTSSet)
    (hfilter : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
      KeysInst PredInst ({ iter := { keys := l }, pred := tn } : FilterT) =
      Result.ok (some y, { iter := { keys := l' }, pred := tn })) :
    alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd MapInst
        ({ iter := { iter := { keys := l }, pred := tn }, f := () } : MapT) s =
      alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd MapInst
        ({ iter := { iter := { keys := l' }, pred := tn }, f := () } : MapT)
        { elems := (setInsertBy mtStateBEq y s.elems).2 } := by
  rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
  simp only [MapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    hfilter, Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [ident_call_mut]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [btreeSet_insertGo_eq MTStateOrd mtState_totalOrd mtStateBEq mtState_cmpEq]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  cases hins : setInsertBy mtStateBEq y s.elems with
  | mk b l1 => rfl

/-- **The `from_iter` loop over filter-then-identity-map collects exactly the matching keys.** -/
theorem from_iter_composed (tn : Closure0) (n : Nat) :
    ∀ (l : List MTState), l.length ≤ n → ∀ (s : MTSSet),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux MTStateOrd MapInst
          ({ iter := { iter := { keys := l }, pred := tn }, f := () } : MapT) s = Result.ok s' ∧
        (∀ x : MTState, x ∈ s'.elems ↔ x ∈ s.elems ∨ (x ∈ l ∧ decide (x.tape_no = tn) = true)) := by
  induction n with
  | zero =>
    intro l hl s
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl0
    refine ⟨s, ?_, ?_⟩
    · exact from_iter_aux_none_of_filter [] [] tn s (Filter_next_nil tn)
    · intro x; simp
  | succ n ih =>
    intro l hl s
    obtain ⟨o, l', hnext⟩ := Filter_next_exists l tn
    rcases Filter_next_drain l tn o l' hnext with ⟨ho, hnone, hl'0⟩ | ⟨pre, y, post, hle, ho, hl'p, hy, hpre⟩
    · -- the filter is exhausted
      rw [ho, hl'0] at hnext
      refine ⟨s, from_iter_aux_none_of_filter l [] tn s hnext, ?_⟩
      intro x
      by_cases hx : x ∈ l
      · rw [hnone x hx]; simp
      · simp [hx]
    · -- the filter yields `y`, and `l = pre ++ y :: post`
      rw [ho, hl'p] at hnext
      have hlen : post.length ≤ n := by
        rw [hle] at hl
        simp at hl ⊢
        omega
      obtain ⟨s', hs', hmem⟩ := ih post hlen { elems := (setInsertBy mtStateBEq y s.elems).2 }
      refine ⟨s', ?_, ?_⟩
      · rw [from_iter_aux_some_of_filter l post y tn s hnext, hs']
      · intro x
        have hmeml : x ∈ l ↔ x ∈ pre ∨ x = y ∨ x ∈ post := by
          rw [hle, List.mem_append, List.mem_cons]
        rw [hmem x, mem_setInsertBy mtStateBEq mtEqB_iff y s.elems x, hmeml]
        constructor
        · intro h
          rcases h with (heq | h) | ⟨h1, h2⟩
          · subst heq
            exact Or.inr ⟨Or.inr (Or.inl rfl), hy⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr (Or.inr h1), h2⟩
        · intro h
          rcases h with h | ⟨h1, h2⟩
          · exact Or.inl (Or.inr h)
          · rcases h1 with h1 | h1
            · exact absurd (hpre x h1) (by rw [h2]; simp)
            · rcases h1 with heq | h1
              · subst heq
                exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨h1, h2⟩

/-! ## §5 `from_iter` over a `Vec` iterator: membership -/

/-- `BTreeSet::from_iter` over a `Vec`'s iterator inserts exactly its elements. -/
theorem vecIter_next_nil {T : Type _} (v : alloc.vec.into_iter.IntoIter T) (h : v.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next v = Result.ok (none, v) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl heq
    rw [h] at heq
    simp at heq

theorem vecIter_next_cons {T : Type _} (v : alloc.vec.into_iter.IntoIter T) (x : T)
    (tl : List T) (h : v.val = x :: tl) :
    ∃ v' : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IteratorIntoIter.next v = Result.ok (some x, v') ∧ v'.val = tl := by
  have hb : tl.length ≤ Std.Usize.max := by
    have := v.property; rw [h] at this; simp at this; omega
  refine ⟨alloc.vec.Vec.from tl hb, ?_, by simp⟩
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq
    rw [h] at heq
    simp at heq
  · rename_i hd tl' heq
    rw [h] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl

theorem from_iter_aux_vec {T : Type _} (ord : core.cmp.Ord T) (hT : TotalOrd T ord)
    (eq : T → T → Bool) (hc : CmpEq ord eq) (heq : ∀ a b : T, eq a b = true ↔ a = b) :
    ∀ (l : List T), (∀ (v : alloc.vec.into_iter.IntoIter T), v.val = l →
      ∀ (s : alloc.collections.btree.set.BTreeSet T alloc.alloc.Global),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux ord
          (core.iter.traits.iterator.IteratorVecIntoIter T) v s = Result.ok s' ∧
        (∀ x : T, x ∈ s'.elems ↔ x ∈ s.elems ∨ x ∈ l)) := by
  intro l
  induction l with
  | nil =>
    intro v hv s
    refine ⟨s, ?_, by simp⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
    have hnil := vecIter_next_nil v hv
    rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
      = Result.ok (none, v) from hnil]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x rest ih =>
    intro v hv s
    obtain ⟨v', hnext, hv'⟩ := vecIter_next_cons v x rest hv
    obtain ⟨s', hs', hmem⟩ := ih v' hv' { elems := (setInsertBy eq x s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
      rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
        = Result.ok (some x, v') from hnext]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq ord hT eq hc]
      cases hins : setInsertBy eq x s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · intro y
      rw [hmem y, mem_setInsertBy eq heq x s.elems y]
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

/-- **`GetStatesForTapeSpec` is a theorem.** -/
theorem get_states_for_tape_spec (self : automata.tape_overlaps.TapeOverlaps) (tn : Std.U16) :
    ∃ s : MTSSet,
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape self tn = Result.ok s ∧
      ∀ x : MTState, x ∈ s.elems ↔
        (x.tape_no = tn ∧ ∃ v, (x, v) ∈ self.overlaps.entries) := by
  obtain ⟨s', hs', hmem⟩ := from_iter_composed tn
    (self.overlaps.entries.map (fun p => p.1)).length
    (self.overlaps.entries.map (fun p => p.1)) (le_refl _) { elems := [] }
  refine ⟨s', ?_, ?_⟩
  · simp only [automata.tape_overlaps.TapeOverlaps.get_states_for_tape,
      alloc.collections.btree.map.BTreeMap.keys,
      core.iter.traits.iterator.Iterator.filter.default,
      core.iter.traits.iterator.Iterator.map.default,
      core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      FromIterInst,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
      Aeneas.Std.bind_ok]
    exact hs'
  · intro x
    rw [hmem x]
    simp only [List.not_mem_nil, List.mem_map, decide_eq_true_eq, false_or]
    constructor
    · rintro ⟨⟨⟨y, v⟩, hv, hx⟩, htn⟩
      subst hx
      exact ⟨htn, v, hv⟩
    · rintro ⟨htn, v, hv⟩
      exact ⟨⟨(x, v), hv, rfl⟩, htn⟩


/-- The residual of the enumeration layer, discharged. -/
theorem getStatesForTapeSpec_holds :
    AutomataBuilder.BuildRemapStatePathsSpecs.GetStatesForTapeSpec :=
  get_states_for_tape_spec

/-! ## §6 `get_all_tape_nos` (keys → map → collect into a `BTreeSet u16`) -/

abbrev U16Set := alloc.collections.btree.set.BTreeSet Std.U16 alloc.alloc.Global
abbrev AllTapeNoClosure := automata.tape_overlaps.TapeOverlaps.get_all_tape_nos.closure
abbrev AllTapeNoInst :=
  automata.tape_overlaps.TapeOverlaps.get_all_tape_nos.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateU16
abbrev MapU16T := core.iter.adapters.map.Map KeysT AllTapeNoClosure
abbrev MapU16Inst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (I := KeysT) (F := AllTapeNoClosure) (B := Std.U16) (Clause0_Item := MTState) KeysInst AllTapeNoInst

theorem allTapeNo_call_mut (u : AllTapeNoClosure) (x : MTState) :
    automata.tape_overlaps.TapeOverlaps.get_all_tape_nos.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateU16.call_mut
      u x = Result.ok (x.tape_no, u) := rfl

/-- The `map` step over the `keys` iterator. -/
theorem MapU16_next_cons (x : MTState) (rest : List MTState) :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next KeysInst AllTapeNoInst
        ({ iter := { keys := x :: rest }, f := () } : MapU16T) =
      Result.ok (some x.tape_no, { iter := { keys := rest }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    allTapeNo_call_mut, Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem MapU16_next_nil :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next KeysInst AllTapeNoInst
        ({ iter := { keys := [] }, f := () } : MapU16T) =
      Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

/-- `from_iter` over the map-iterator collects exactly the tape numbers of the keys. -/
theorem from_iter_map_tape_nos :
    ∀ (l : List MTState) (s : U16Set),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux core.cmp.OrdU16 MapU16Inst
          ({ iter := { keys := l }, f := () } : MapU16T) s = Result.ok s' ∧
        (∀ x : Std.U16, x ∈ s'.elems ↔ x ∈ s.elems ∨ x ∈ l.map (fun m => m.tape_no)) := by
  intro l
  induction l with
  | nil =>
    intro s
    refine ⟨s, ?_, by simp⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
    rw [show MapU16Inst.next ({ iter := { keys := [] }, f := () } : MapU16T)
      = Result.ok (none, { iter := { keys := [] }, f := () }) from MapU16_next_nil]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x rest ih =>
    intro s
    obtain ⟨s', hs', hmem⟩ := ih { elems := (setInsertBy eqU16 x.tape_no s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
      rw [show MapU16Inst.next ({ iter := { keys := x :: rest }, f := () } : MapU16T)
        = Result.ok (some x.tape_no, { iter := { keys := rest }, f := () }) from
          MapU16_next_cons x rest]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq core.cmp.OrdU16 totalOrd_u16 eqU16 cmpEq_u16]
      cases hins : setInsertBy eqU16 x.tape_no s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · intro y
      rw [hmem y, mem_setInsertBy eqU16 (by intro a b; simp [eqU16, UScalar.eq_equiv])
        x.tape_no s.elems y]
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

/-- The pure content of a `from_iter` fold: insert each element in turn. -/
def insertAll {T : Type _} (eq : T → T → Bool) : List T → List T → List T
  | acc, [] => acc
  | acc, x :: rest => insertAll eq (setInsertBy eq x acc).2 rest

/-- **The content** of `BTreeSet::from_iter` over a `Vec` iterator (the membership form is
`from_iter_aux_vec`). -/
theorem from_iter_aux_vec_content {T : Type _} (ord : core.cmp.Ord T) (hT : TotalOrd T ord)
    (eq : T → T → Bool) (hc : CmpEq ord eq) :
    ∀ (l : List T), (∀ (v : alloc.vec.into_iter.IntoIter T), v.val = l →
      ∀ (s : alloc.collections.btree.set.BTreeSet T alloc.alloc.Global),
      ∃ s', alloc.collections.btree.set.BTreeSet.from_iter_aux ord
          (core.iter.traits.iterator.IteratorVecIntoIter T) v s = Result.ok s' ∧
        s'.elems = insertAll eq s.elems l) := by
  intro l
  induction l with
  | nil =>
    intro v hv s
    refine ⟨s, ?_, by simp [insertAll]⟩
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
    have hnil := vecIter_next_nil v hv
    rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
      = Result.ok (none, v) from hnil]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  | cons x rest ih =>
    intro v hv s
    obtain ⟨v', hnext, hv'⟩ := vecIter_next_cons v x rest hv
    obtain ⟨s', hs', hcont⟩ := ih v' hv' { elems := (setInsertBy eq x s.elems).2 }
    refine ⟨s', ?_, ?_⟩
    · rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1]
      rw [show (core.iter.traits.iterator.IteratorVecIntoIter T).next v
        = Result.ok (some x, v') from hnext]
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
      rw [btreeSet_insertGo_eq ord hT eq hc]
      cases hins : setInsertBy eq x s.elems with
      | mk b l1 =>
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        rw [hins] at hs'
        exact hs'
    · rw [hcont]
      simp [insertAll]


/-- The spec of `TapeOverlaps::get_all_tape_nos`. -/
theorem get_all_tape_nos_spec (self : automata.tape_overlaps.TapeOverlaps) :
    ∃ s : U16Set,
      automata.tape_overlaps.TapeOverlaps.get_all_tape_nos self = Result.ok s ∧
      ∀ x : Std.U16, x ∈ s.elems ↔
        ∃ (m : MTState) (v : InnerMap), (m, v) ∈ self.overlaps.entries ∧ m.tape_no = x := by
  obtain ⟨s', hs', hmem⟩ := from_iter_map_tape_nos
    (self.overlaps.entries.map (fun p => p.1)) { elems := [] }
  refine ⟨s', ?_, ?_⟩
  · simp only [automata.tape_overlaps.TapeOverlaps.get_all_tape_nos,
      alloc.collections.btree.map.BTreeMap.keys,
      core.iter.traits.iterator.Iterator.map.default,
      core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter,
      Aeneas.Std.bind_ok]
    exact hs'
  · intro x
    rw [hmem x]
    simp only [List.not_mem_nil, false_or, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨a, ⟨a1, b1, hmem, rfl⟩, htn⟩
      exact ⟨a1, b1, hmem, htn⟩
    · rintro ⟨m, v, hm, htn⟩
      exact ⟨m, ⟨m, v, hm, rfl⟩, htn⟩

end AutomataBuilder.GetStatesForTapeSpecs
