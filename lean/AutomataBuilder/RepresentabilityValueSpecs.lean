/-
Value forms for the *set* layer of `is_representable` (route B, option B).

`RepresentabilitySpecs` proves that `is_representable` is total.  For `ComboStep` we need the
*value*: `_transition_for_combo` branches on it, and the `app` of residue 1b.ii is a transition
list that must say which branch was taken, so `is_representable` has to be a function of the data.

This module builds that value bottom-up:

* `mtsOrd_cmp_eq_iff` — the `Ord` instance of `MultiTapeState` is equality on the two fields, so
  the set scans below compare structures;
* `containsGo_eq`, `subsetGo_eq`, `insertGo_mem` — the three `BTreeSet` scans, as `List` membership;
* `loop0_mem`, `loop1_loop0_eq`, `loop1_eq`, `is_representable_eq` — the loops, as membership /
  boolean conditions;
* `isRepresentableVal` — the pure `Bool`, defined with `satStep` (already the value of
  `terms_satisfiable_with`) and `BTreeSet` membership.
-/
import AutomataBuilder.RepresentabilitySpecs
import AutomataBuilder.KeyEqSpecs
import AutomataBuilder.GetStatesForTapeSpecs
import AutomataBuilder.VecOrdSpecs
import AutomataBuilder.BTreeEntrySpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.RepresentabilitySpecs
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)

namespace AutomataBuilder.RepresentabilityValueSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev MTSet := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev MTSOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev AllocInst := alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev Entry := alloc.vec.Vec MTT × alloc.vec.Vec MTSet
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex


/-! ## §1 The `Ord` instance compares the two fields -/

theorem u16_cmp_eq_iff (x y : Std.U16) :
    (core.cmp.impls.OrdU16.cmp x y = Ordering.eq) ↔ x = y := by
  show (compare x.val y.val = Ordering.eq) ↔ x = y
  constructor
  · intro h
    have hv : x.val = y.val := by
      rw [Nat.compare_eq_ite_lt] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · omega
    exact UScalar.eq_of_val_eq hv
  · intro h; subst h
    rw [Nat.compare_eq_ite_lt]
    simp

theorem u32_cmp_eq_iff (x y : Std.U32) :
    (core.cmp.impls.OrdU32.cmp x y = Ordering.eq) ↔ x = y := by
  show (compare x.val y.val = Ordering.eq) ↔ x = y
  constructor
  · intro h
    have hv : x.val = y.val := by
      rw [Nat.compare_eq_ite_lt] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · omega
    exact UScalar.eq_of_val_eq hv
  · intro h; subst h
    rw [Nat.compare_eq_ite_lt]
    simp

theorem u16_cmp_self (x : Std.U16) : core.cmp.impls.OrdU16.cmp x x = Ordering.eq :=
  u16_cmp_eq_iff x x |>.mpr rfl

theorem u32_cmp_self (x : Std.U32) : core.cmp.impls.OrdU32.cmp x x = Ordering.eq :=
  u32_cmp_eq_iff x x |>.mpr rfl

/-- **The order of `MultiTapeState`** is `Ordering.eq` exactly on equal states. -/
theorem mtsOrd_cmp_eq_iff (a b : MTS) :
    (MTSOrd.cmp a b = Result.ok Ordering.eq) ↔ a = b := by
  constructor
  · intro h
    rw [show MTSOrd.cmp a b = (do
        let o ← lift (core.cmp.impls.OrdU16.cmp a.tape_no b.tape_no)
        match o with
        | Ordering.lt => Result.ok Ordering.lt
        | Ordering.eq =>
          Result.ok (core.cmp.impls.OrdU32.cmp a.tape_cell_state b.tape_cell_state)
        | Ordering.gt => Result.ok Ordering.gt) from rfl] at h
    simp only [lift, Aeneas.Std.bind_ok] at h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at h ⊢
    split at h
    · exact absurd h (by simp)
    · rename_i h1
      have h32 : core.cmp.impls.OrdU32.cmp a2 b2 = Ordering.eq := by simpa using h
      rw [u16_cmp_eq_iff] at h1
      rw [u32_cmp_eq_iff] at h32
      subst h1; subst h32; rfl
    · exact absurd h (by simp)
  · intro h; subst h
    rw [show MTSOrd.cmp a a = (do
        let o ← lift (core.cmp.impls.OrdU16.cmp a.tape_no a.tape_no)
        match o with
        | Ordering.lt => Result.ok Ordering.lt
        | Ordering.eq =>
          Result.ok (core.cmp.impls.OrdU32.cmp a.tape_cell_state a.tape_cell_state)
        | Ordering.gt => Result.ok Ordering.gt) from rfl]
    simp only [lift, Aeneas.Std.bind_ok, u16_cmp_self, ↓reduceIte, u32_cmp_self]

/-- **The order of `MultiTapeState`**, as a closed form: the tape number first, then the cell
state (the shape the generated `cmp` has, with the `lift`ed comparisons inlined).  Stated as an
equation with a *pure* right-hand side so that the scans below can `rw` it and then `by_cases` on
the comparisons, without ever eliminating a `Result`. -/
theorem mtsOrd_cmp_eq (a b : MTS) :
    MTSOrd.cmp a b = Result.ok
      (if compare a.tape_no.val b.tape_no.val = Ordering.eq
        then compare a.tape_cell_state.val b.tape_cell_state.val
        else compare a.tape_no.val b.tape_no.val) := by
  rw [show MTSOrd.cmp a b = (do
      let o ← lift (core.cmp.impls.OrdU16.cmp a.tape_no b.tape_no)
      match o with
      | Ordering.lt => Result.ok Ordering.lt
      | Ordering.eq =>
        Result.ok (core.cmp.impls.OrdU32.cmp a.tape_cell_state b.tape_cell_state)
      | Ordering.gt => Result.ok Ordering.gt) from rfl]
  simp only [lift, Aeneas.Std.bind_ok, core.cmp.impls.OrdU16.cmp,
    core.cmp.impls.OrdU32.cmp]
  split <;> simp_all

/-! ## §2 The three `BTreeSet` scans -/

/-- `x` occurs in the list `es` (states are compared with `mtStateBEq`, which decides equality). -/
def memB (x : MTS) (es : List MTS) : Bool := es.any (fun y => AutomataBuilder.KeyEqSpecs.mtStateBEq y x)

theorem memB_iff (x : MTS) (es : List MTS) : memB x es = true ↔ x ∈ es := by
  simp only [memB, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hb⟩
    rw [AutomataBuilder.KeyEqSpecs.mtStateBEq_iff] at hb
    subst hb; exact hy
  · intro hx
    exact ⟨x, hx, (AutomataBuilder.KeyEqSpecs.mtStateBEq_iff x x).mpr rfl⟩

/-- **`_containsGo`**, value form: membership in the scanned list. -/
theorem containsGo_eq : ∀ (es : List MTS) (q : MTS),
    alloc.collections.btree.set.BTreeSet._containsGo
        (core.borrow.Borrow.Blanket MTS) MTSOrd q es = Result.ok (memB q es) := by
  intro es
  induction es with
  | nil => intro q; rfl
  | cons t rest ih =>
    intro q
    set borrow : core.borrow.Borrow MTS MTS := core.borrow.Borrow.Blanket MTS with hborrow
    have hb : ∀ t : MTS, borrow.borrow t = Result.ok t := fun t => rfl
    rw [show alloc.collections.btree.set.BTreeSet._containsGo borrow MTSOrd q (t :: rest) = (do
        let q' ← borrow.borrow t
        let o ← MTSOrd.cmp q' q
        if o = Ordering.eq then Result.ok true
          else alloc.collections.btree.set.BTreeSet._containsGo borrow MTSOrd q rest)
      from rfl]
    rw [hb, Aeneas.Std.bind_ok, mtsOrd_cmp_eq t q, Aeneas.Std.bind_ok]
    by_cases h16 : compare t.tape_no.val q.tape_no.val = Ordering.eq
    · simp only [if_pos h16]
      by_cases h32 : compare t.tape_cell_state.val q.tape_cell_state.val = Ordering.eq
      · -- the two states are equal: found
        simp only [if_pos h32]
        have htq : t = q := by
          refine (mtsOrd_cmp_eq_iff t q).mp ?_
          rw [mtsOrd_cmp_eq]
          simp only [if_pos h16]
          exact congrArg Result.ok h32
        subst htq
        simp [memB, AutomataBuilder.KeyEqSpecs.mtStateBEq]
      · -- the tape numbers agree but the cell states do not: not this one
        simp only [if_neg h32, ih]
        have hne : ¬ (t = q) := by
          intro h
          subst h
          exact h32 (by rw [Nat.compare_eq_ite_lt]; simp)
        have hfalse : AutomataBuilder.KeyEqSpecs.mtStateBEq t q = false := by
          by_cases h : AutomataBuilder.KeyEqSpecs.mtStateBEq t q = true
          · exact absurd ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff t q).mp h) hne
          · simpa using h
        simp only [memB, List.any_cons, hfalse, Bool.false_or]
    · -- the tape numbers differ
      simp only [if_neg h16, ih]
      have hne : ¬ (t = q) := by
        intro h
        subst h
        exact h16 (by rw [Nat.compare_eq_ite_lt]; simp)
      have hfalse : AutomataBuilder.KeyEqSpecs.mtStateBEq t q = false := by
        by_cases h : AutomataBuilder.KeyEqSpecs.mtStateBEq t q = true
        · exact absurd ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff t q).mp h) hne
        · simpa using h
      simp only [memB, List.any_cons, hfalse, Bool.false_or]

/-- **`_subsetGo`**, value form: `true` iff every scanned element occurs in `m`. -/
theorem subsetGo_eq (m : List MTS) : ∀ es : List MTS,
    alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m es
      = Result.ok (es.all (fun t => memB t m)) := by
  intro es
  induction es with
  | nil => rfl
  | cons t rest ih =>
    rw [show alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m (t :: rest) = (do
        let b ← alloc.collections.btree.set.BTreeSet._containsGo
          ({ borrow := fun x => Result.ok x } : core.borrow.Borrow MTS MTS) MTSOrd t m
        if b then alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m rest
        else Result.ok false) from rfl]
    rw [show alloc.collections.btree.set.BTreeSet._containsGo
        ({ borrow := fun x => Result.ok x } : core.borrow.Borrow MTS MTS) MTSOrd t m
        = Result.ok (memB t m) from
      containsGo_eq m t]
    rw [Aeneas.Std.bind_ok, ih]
    cases hb : memB t m with
    | true =>
      rw [if_pos rfl]
      simp only [List.all_cons, hb, Bool.true_and]
    | false =>
      rw [if_neg (by simp)]
      simp only [List.all_cons, hb, Bool.false_and]

/-! ## §3 `loop0`: the product-state set -/

abbrev setInsertBy {T : Type _} (eq : T → T → Bool) (t : T) (l : List T) : Bool × List T :=
  AutomataBuilder.BTreeEntrySpecs.setInsertBy eq t l

/-- The state a multi-tape term contributes to the product-state set. -/
def termState (t : MTT) : MTS := { tape_no := t.state.1, tape_cell_state := t.state.2 }

/-- The states of a list of terms. -/
def statesOf (l : List MTT) : List MTS := l.map termState

/-- The pure fold `is_representable_loop0` computes: insert every term's state. -/
def insAll (l : List MTT) (s : List MTS) : List MTS :=
  l.foldl (fun acc t => (setInsertBy AutomataBuilder.KeyEqSpecs.mtStateBEq (termState t) acc).2) s

theorem statesOf_cons (t : MTT) (l : List MTT) :
    statesOf (t :: l) = termState t :: statesOf l := rfl

theorem insAll_cons (t : MTT) (l : List MTT) (s : List MTS) :
    insAll (t :: l) s
      = insAll l (setInsertBy AutomataBuilder.KeyEqSpecs.mtStateBEq (termState t) s).2 := rfl

/-- `BTreeSet::insert` inserts `setInsertBy`'s result. -/
theorem btreeSet_insert_eq (ps : MTSet) (t : MTS) :
    alloc.collections.btree.set.BTreeSet.insert AllocInst MTSOrd ps t
      = Result.ok ((setInsertBy AutomataBuilder.KeyEqSpecs.mtStateBEq t ps.elems).1,
          { elems := (setInsertBy AutomataBuilder.KeyEqSpecs.mtStateBEq t ps.elems).2 }) := by
  rw [show alloc.collections.btree.set.BTreeSet.insert AllocInst MTSOrd ps t = (do
      let pr ← alloc.collections.btree.set.BTreeSet._insertGo MTSOrd t ps.elems
      Result.ok (pr.1, { elems := pr.2 })) from rfl]
  rw [AutomataBuilder.BTreeEntrySpecs.btreeSet_insertGo_eq MTSOrd
    AutomataBuilder.RepresentabilitySpecs.totalOrd_mts
    AutomataBuilder.KeyEqSpecs.mtStateBEq
    (by
      intro a b
      rw [mtsOrd_cmp_eq_iff, AutomataBuilder.KeyEqSpecs.mtStateBEq_iff])]
  rw [Aeneas.Std.bind_ok]

/-- **Loop 0**, value form. -/
theorem loop0_eq :
    ∀ (l : List MTT) (it : core.slice.iter.Iter MTT) (ps : MTSet), remaining it = l →
      ∃ ps', automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0 it ps = Result.ok ps' ∧ ps'.elems = insAll l ps.elems := by
  intro l
  induction l with
  | nil =>
    intro it ps h
    have hnext := AutomataBuilder.RepresentabilitySpecs.sliceIter_next_nil it h
    refine ⟨ps, ?_, ?_⟩
    · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    · simp [insAll]
  | cons x rest ih =>
    intro it ps h
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hrest : remaining { slice := it.slice, i := it.i + 1 } = rest := by
      have := remaining_cons it hlt
      rw [h] at this
      exact ((List.cons.injEq _ _ _ _).mp this).2.symm
    obtain ⟨pos, st, xb, xdbg⟩ := x
    obtain ⟨tn, cs⟩ := st
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some ⟨pos, (tn, cs), xb, xdbg⟩,
            { slice := it.slice, i := it.i + 1 }) :=
      AutomataBuilder.RepresentabilitySpecs.sliceIter_next_cons it hlt _ rest h
    obtain ⟨ps1, hps1, hval1⟩ :=
      ih { slice := it.slice, i := it.i + 1 }
        { elems := (setInsertBy AutomataBuilder.KeyEqSpecs.mtStateBEq
            (termState ⟨pos, (tn, cs), xb, xdbg⟩) ps.elems).2 } hrest
    refine ⟨ps1, ?_, ?_⟩
    · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      simp only []
      rw [show (automata.terms_multitape.MultiTapeState.new tn cs)
            = Result.ok { tape_no := tn, tape_cell_state := cs } from rfl]
      rw [Aeneas.Std.bind_ok]
      rw [btreeSet_insert_eq]
      rw [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact hps1
    · rw [hval1]
      rfl

/-! ## §4 The table walk -/

/-- `BTreeSet::is_subset`, value form. -/
theorem is_subset_eq (ps s : MTSet) :
    alloc.collections.btree.set.BTreeSet.is_subset AllocInst MTSOrd ps s
      = Result.ok (ps.elems.all (fun t => memB t s.elems)) := by
  rw [show alloc.collections.btree.set.BTreeSet.is_subset AllocInst MTSOrd ps s
      = alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd s.elems ps.elems from rfl]
  exact subsetGo_eq s.elems ps.elems

/-- "one of these fsm-state sets contains the product's states". -/
def anySubset (ps : MTSet) (sets : List MTSet) : Bool :=
  sets.any (fun s => ps.elems.all (fun x => memB x s.elems))

/-- **Loop 2** (the per-entry fsm-state sets), value form. -/
theorem loop1_loop0_eq :
    ∀ (l : List MTSet) (it : core.slice.iter.Iter MTSet) (ps : MTSet) (r : Bool),
      remaining it = l →
      ∃ b, automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0
            it ps r = Result.ok b ∧ b = (r || anySubset ps l) := by
  intro l
  induction l with
  | nil =>
    intro it ps r h
    have hnext := AutomataBuilder.RepresentabilitySpecs.sliceIter_next_nil it h
    refine ⟨r, ?_, ?_⟩
    · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    · simp [anySubset]
  | cons x rest ih =>
    intro it ps r h
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hrest : remaining { slice := it.slice, i := it.i + 1 } = rest := by
      have := remaining_cons it hlt
      rw [h] at this
      exact ((List.cons.injEq _ _ _ _).mp this).2.symm
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) :=
      AutomataBuilder.RepresentabilitySpecs.sliceIter_next_cons it hlt _ rest h
    obtain ⟨b1, hb1⟩ := AutomataBuilder.RepresentabilitySpecs.is_subset_total ps x
    have hb1' : b1 = (ps.elems.all (fun t => memB t x.elems)) := by
      have h := is_subset_eq ps x
      rw [hb1] at h
      exact Aeneas.Std.Result.ok_injective h
    obtain ⟨bT, hbT, hvalT⟩ := ih _ ps true hrest
    obtain ⟨bF, hbF, hvalF⟩ := ih _ ps r hrest
    by_cases hr : r = true
    · refine ⟨bF, ?_, ?_⟩
      · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_pos hr]
        exact hbF
      · rw [hvalF]
        simp only [anySubset, List.any_cons, hr]
        simp
    · have hrf : r = false := by simpa using hr
      by_cases hb2 : b1 = true
      · refine ⟨bT, ?_, ?_⟩
        · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
            hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
          simp only []
          rw [if_neg hr, hb1, Aeneas.Std.bind_ok, if_pos hb2]
          exact hbT
        · rw [hvalT]
          have hsub : (ps.elems.all (fun t => memB t x.elems)) = true := by
            rw [← hb1']; exact hb2
          simp only [anySubset, List.any_cons, hr, hsub]
          simp
      · refine ⟨bF, ?_, ?_⟩
        · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
            hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
          simp only []
          rw [if_neg hr, hb1, Aeneas.Std.bind_ok, if_neg hb2]
          exact hbF
        · rw [hvalF]
          have hb2f : b1 = false := Bool.eq_false_iff.mpr hb2
          have hbf : (ps.elems.all (fun t => memB t x.elems)) = false := by
            rw [← hb1']; exact hb2f
          simp only [anySubset, List.any_cons, hr, hbf]
          simp

/-- "one of the table entries is satisfied and one of its fsm-state sets contains the product's
states". -/
def anyEntry (entries : List Entry) (v : alloc.vec.Vec MTT) (ps : MTSet) : Bool :=
  entries.any (fun e =>
    (alloc.vec.Vec.deref v).val.all
        (AutomataBuilder.RepresentabilitySpecs.satStep (alloc.vec.Vec.deref e.1).val)
      && anySubset ps (alloc.vec.Vec.deref e.2).val)

/-- **Loop 1** (the table walk), value form. -/
theorem loop1_eq :
    ∀ (l : List Entry) (it : core.slice.iter.Iter Entry) (v : alloc.vec.Vec MTT)
      (ps : MTSet) (r : Bool), remaining it = l →
      ∃ b, automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1
            it v ps r = Result.ok b ∧ b = (r || anyEntry l v ps) := by
  intro l
  induction l with
  | nil =>
    intro it v ps r h
    have hnext := AutomataBuilder.RepresentabilitySpecs.sliceIter_next_nil it h
    refine ⟨r, ?_, ?_⟩
    · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    · simp [anyEntry]
  | cons x rest ih =>
    intro it v ps r h
    obtain ⟨x1, x2⟩ := x
    have hne : remaining it ≠ [] := by rw [h]; simp
    have hlt : it.i < it.slice.len := by
      by_contra hge
      exact hne (remaining_eq_nil_of_ge hge)
    have hrest : remaining { slice := it.slice, i := it.i + 1 } = rest := by
      have := remaining_cons it hlt
      rw [h] at this
      exact ((List.cons.injEq _ _ _ _).mp this).2.symm
    have hnext : core.slice.iter.IteratorSliceIter.next it
        = Result.ok (some (x1, x2), { slice := it.slice, i := it.i + 1 }) :=
      AutomataBuilder.RepresentabilitySpecs.sliceIter_next_cons it hlt _ rest h
    obtain ⟨b2, hb2, hval2⟩ := loop1_loop0_eq (alloc.vec.Vec.deref x2).val
      ⟨alloc.vec.Vec.deref x2, 0⟩ ps r (by simp [remaining, alloc.vec.Vec.deref])
    obtain ⟨bT, hbT, hvalT⟩ := ih _ v ps b2 hrest
    obtain ⟨bF, hbF, hvalF⟩ := ih _ v ps r hrest
    by_cases hr : r = true
    · refine ⟨bF, ?_, ?_⟩
      · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_pos hr]
        exact hbF
      · rw [hvalF]
        simp only [anyEntry, List.any_cons, hr]
        simp
    · have hrf : r = false := Bool.eq_false_iff.mpr hr
      by_cases hsat : (alloc.vec.Vec.deref v).val.all
          (AutomataBuilder.RepresentabilitySpecs.satStep (alloc.vec.Vec.deref x1).val) = true
      · refine ⟨bT, ?_, ?_⟩
        · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
            hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
          simp only []
          rw [if_neg hr, AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq,
            Aeneas.Std.bind_ok, if_pos hsat]
          rw [show core.slice.Slice.iter (alloc.vec.Vec.deref x2)
              = Result.ok ⟨alloc.vec.Vec.deref x2, 0⟩ from rfl]
          rw [Aeneas.Std.bind_ok, hb2, Aeneas.Std.bind_ok]
          exact hbT
        · rw [hvalT, hval2]
          simp only [anyEntry, List.any_cons, hrf, hsat]
          simp
      · refine ⟨bF, ?_, ?_⟩
        · rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
            hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
          simp only []
          rw [if_neg hr, AutomataBuilder.RepresentabilitySpecs.terms_satisfiable_with_eq,
            Aeneas.Std.bind_ok, if_neg hsat]
          exact hbF
        · rw [hvalF]
          have hsf : (alloc.vec.Vec.deref v).val.all
              (AutomataBuilder.RepresentabilitySpecs.satStep (alloc.vec.Vec.deref x1).val) = false := by
            simpa using hsat
          simp only [anyEntry, List.any_cons, hrf, hsf]
          simp

/-- `anyEntry` on a bare list of terms (the value form used by `ComboAppSpecs`: the merged
product's terms are a list, and no `Vec` capacity proof is available for them). -/
def anyEntryL (entries : List Entry) (v : List MTT) (ps : MTSet) : Bool :=
  entries.any (fun e =>
    v.all (AutomataBuilder.RepresentabilitySpecs.satStep (alloc.vec.Vec.deref e.1).val)
      && anySubset ps (alloc.vec.Vec.deref e.2).val)

theorem anyEntryL_eq (entries : List Entry) (v : alloc.vec.Vec MTT) (ps : MTSet) :
    anyEntryL entries (alloc.vec.Vec.deref v).val ps = anyEntry entries v ps := rfl

/-- **`is_representable`, value form**: the boolean below. -/
theorem is_representable_eq (self : RepIdx)
    (p : automata.terms_multitape.MultiTapeProduct) :
    automata.multi_tape_builder.RepresentabilityIndex.is_representable self p
      = Result.ok (anyEntry self.entries.val p._terms
          { elems := insAll (alloc.vec.Vec.deref p._terms).val [] }) := by
  obtain ⟨ps1, hps1, hval1⟩ := loop0_eq (alloc.vec.Vec.deref p._terms).val
    ⟨alloc.vec.Vec.deref p._terms, 0⟩ { elems := [] }
    (by simp [remaining, alloc.vec.Vec.deref])
  obtain ⟨b, hb, hvalb⟩ := loop1_eq self.entries.val
    ⟨alloc.vec.Vec.deref self.entries, 0⟩ p._terms ps1 false
    (by simp [remaining, alloc.vec.Vec.deref])
  have hfin : b = anyEntry self.entries.val p._terms
      { elems := insAll (alloc.vec.Vec.deref p._terms).val [] } := by
    rw [hvalb]
    simp only [Bool.false_or]
    cases ps1 with
    | mk e =>
      simp only at hval1 ⊢
      rw [hval1]
  rw [show automata.multi_tape_builder.RepresentabilityIndex.is_representable self p = (do
      let product_states ←
        alloc.collections.btree.set.BTreeSetTGlobal.new
          automata.terms_multitape.MultiTapeState
      let iter ← core.slice.Slice.iter (alloc.vec.Vec.deref p._terms)
      let product_states1 ←
        automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0
          iter product_states
      let iter1 ← core.slice.Slice.iter (alloc.vec.Vec.deref self.entries)
      automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1
        iter1 p._terms product_states1 false) from rfl]
  rw [show alloc.collections.btree.set.BTreeSetTGlobal.new
      automata.terms_multitape.MultiTapeState = Result.ok { elems := [] } from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref p._terms)
      = Result.ok ⟨alloc.vec.Vec.deref p._terms, 0⟩ from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [show automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0
        ⟨alloc.vec.Vec.deref p._terms, 0⟩ { elems := [] } = Result.ok ps1 from hps1]
  rw [Aeneas.Std.bind_ok]
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref self.entries)
      = Result.ok ⟨alloc.vec.Vec.deref self.entries, 0⟩ from rfl]
  rw [Aeneas.Std.bind_ok]
  rw [show automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1
        ⟨alloc.vec.Vec.deref self.entries, 0⟩ p._terms ps1 false = Result.ok b from hb]
  rw [hfin]

end AutomataBuilder.RepresentabilityValueSpecs
