/-
`RepresentabilityIndex::is_representable` and the product-trie predicate it uses.

`is_representable` walks the `(product terms, fsm state sets)` table of the
`RepresentabilityIndex` (built from the overlaps FSM) and decides whether the product under
consideration covers one of the indexed tape-state configurations.  It is the `false` branch
of the check that makes `_transition_for_combo` skip a product without emitting a rule, so
claim 2 needs (a) *totality* — the check always returns a `Bool` — and (b) the equation
form so that `ComboStep` can branch on its result.

The module proves the value forms of the pieces, bottom-up:

| lemma | content |
|---|---|
| `revFindAux_fixed`, `find_eq` | the `Rev::find` model (`FunsExternal`) keeps the last matching term |
| `terms_satisfiable_with_eq` | `terms_satisfiable_with` is the pure `satStep`-`all` over the other product |
| `totalOrd_mts` | the `MultiTapeState` order is total |
| `insertGo_total`, `containsGo_total`, `subsetGo_total` | the `BTreeSet` operations return |
| `is_representable_loop0_total` | the product-state set is built |
| `is_representable_loop1_loop0_total`, `is_representable_loop1_total` | the table walk |
| `is_representable_total` | the whole check returns a `Bool` |

Three generated-code shapes had to be patched first (all deterministic, all recorded in
`scripts/patch_generated_lean.py`, and all definitionally equal to the original text):

* `Rev::find` was an axiom; `FunsExternal.lean` now models it (see the doc comment there);
* the tuple-pattern `let`s (`let (a, b) := term.state`, `let (product_terms, fsm_states) := p`)
  are emitted as a `match` on the pair, which neither `simp` nor `dsimp` will iota-reduce
  inside these `Result`-typed goals; they are split into the two field projections;
* `terms_satisfiable_with.closure` is emitted as a plain `def`, unlike every other closure
  type in `Types.lean`.  A term of a non-reducible abbreviation is ill-typed at `instances`
  transparency, so *any* `simp`/`rw` on a goal containing the `find` call site failed with a
  bogus type mismatch.  It is marked `@[reducible]` (`REDUCIBLE_TYPES`).

Not yet done (the next step of route B): the *value* of `is_representable` is only known to
exist, not characterized.  `loop1`/`loop1_loop0`'s accumulator is "already true, or one of the
table entries is satisfiable and its fsm-state set contains the product's state set"; stating
that needs `is_subset`'s semantic value, i.e. a `CmpEq MTSOrd`-style bridge for
`MultiTapeState` (the `setInsertBy`/`_subsetGo` scans compare through `MTSOrd.cmp`).
-/
import AutomataBuilder.IteratorSpecs
import AutomataBuilder.LoopSpecsProof
import AutomataBuilder.MapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos
  remaining_eq_nil_of_ge)

namespace AutomataBuilder.RepresentabilitySpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev MTSet := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev MTSOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev AllocInst := alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev Cl := automata.multi_tape_product_trie.terms_satisfiable_with.closure
abbrev ClI := automata.multi_tape_product_trie.terms_satisfiable_with.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared0MultiTapeTermBool
abbrev SliceIterInst :=
  core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT MTT
abbrev RevT := core.iter.adapters.rev.Rev (core.slice.iter.Iter MTT)
abbrev Entry := alloc.vec.Vec MTT × alloc.vec.Vec MTSet
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex

/-! ## §1 `Rev::find` and `terms_satisfiable_with` -/

/-- The predicate of `terms_satisfiable_with`'s closure: same position, same tape number.
The closure's environment is `(other_term, other_tape_no)`. -/
def predFun (c : MTT × U16) (t : MTT) : Bool :=
  if t.position = c.1.position then decide (t.state.1 = c.2) else false

theorem closure_call_mut (c : MTT × U16) (t : MTT) :
    ClI.call_mut c t = Result.ok (predFun c t, c) := by
  rw [show ClI.call_mut c t = (let (mtt, i) := c
      if t.position = mtt.position then
        let (i1, _) := t.state
        Result.ok (decide (i1 = i), c)
      else Result.ok (false, c)) from rfl]
  obtain ⟨mtt, i⟩ := c
  obtain ⟨pos, ⟨tn, cs⟩, b, u, d, pd⟩ := t
  obtain ⟨mpos, ⟨mtn, mcs⟩, mb, mu, md, mpd⟩ := mtt
  simp only [predFun]
  by_cases hp : pos = mpos <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]

/-- `revFindAux` with a fixed closure state (`call_mut` returns its argument), which is the
only way it is used: it keeps the last remaining element satisfying `φ`. -/
theorem revFindAux_fixed {T P : Type _} (inst : core.ops.function.FnMut P T Bool) (c : P)
    (φ : T → Bool) (hφ : ∀ x : T, inst.call_mut c x = Result.ok (φ x, c)) :
    ∀ (xs : List T) (last : Option T),
      core.iter.adapters.rev.Rev.revFindAux inst c last xs
        = Result.ok ((xs.filter φ).getLast?.or last, c) := by
  intro xs
  induction xs with
  | nil => intro last; simp [core.iter.adapters.rev.Rev.revFindAux]
  | cons x xs ih =>
    intro last
    rw [core.iter.adapters.rev.Rev.revFindAux, hφ, Aeneas.Std.bind_ok, ih]
    by_cases hx : φ x
    · simp only [hx, List.filter_cons, if_pos, List.getLast?_cons, Option.or_some,
        Option.getD_some, Option.some_or]
    · have hxf : φ x = false := by simpa using hx
      simp only [hxf, List.filter_cons, Bool.false_eq_true, ↓reduceIte]

/-- **`Rev::find`, value form**: over a slice iterator it returns the last remaining term
satisfying the predicate. -/
theorem find_eq (self : Slice MTT) (c : MTT × U16) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find
        SliceIterInst ClI ⟨⟨self, 0⟩⟩ c
      = Result.ok ((self.val.filter (predFun c)).getLast?,
          (⟨⟨self, 0⟩⟩ : RevT)) := by
  rw [show core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.find
        SliceIterInst ClI ⟨⟨self, 0⟩⟩ c = (do
      let (o, _) ←
        core.iter.adapters.rev.Rev.revFindAux ClI c none (↑self)
      Result.ok (o, (⟨⟨self, 0⟩⟩ : RevT))) from rfl]
  rw [show core.iter.adapters.rev.Rev.revFindAux ClI c none (↑self)
      = (Result.ok (((self.val.filter (predFun c)).getLast?.or none, c) :
          Option MTT × Cl)) from
        revFindAux_fixed ClI c (predFun c) (fun x => closure_call_mut c x) self.val none]
  simp only [Option.or_none]
  rw [Aeneas.Std.bind_ok]
  rfl

/-- One term of the other product is "satisfied" when the *last* matching term of `self` has
the same cell state (that is the rust semantics: later terms shadow earlier ones). -/
def satStep (self : List MTT) (o : MTT) : Bool :=
  match (self.filter (fun t => predFun (o, o.state.1) t)).getLast? with
  | none => true
  | some e => if e.state.2 != o.state.2 then false else true

theorem sliceIter_next_nil {T : Type _} (it : core.slice.iter.Iter T) (h : remaining it = []) :
    core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hlt
    have hp := remaining_length_pos it hlt
    rw [h] at hp
    simp at hp
  · rfl

theorem sliceIter_next_cons {T : Type _} (it : core.slice.iter.Iter T) (h : it.i < it.slice.len)
    (x : T) (rest : List T) (hx : remaining it = x :: rest) :
    core.slice.iter.IteratorSliceIter.next it
      = Result.ok (some x, { slice := it.slice, i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos h]
  have hc := remaining_cons it h
  rw [hx] at hc
  have := (List.cons.injEq _ _ _ _).mp hc
  rw [this.1]

/-- **The `terms_satisfiable_with` loop**: the running conjunction of `satStep` over the
remaining terms. -/
theorem tsloop_eq (self : Slice MTT) :
    ∀ (l : List MTT) (it : core.slice.iter.Iter MTT), remaining it = l →
      automata.multi_tape_product_trie.terms_satisfiable_with_loop it self
        = Result.ok (l.all (satStep self.val)) := by
  intro l
  induction l with
  | nil =>
    intro it h
    have hnext := sliceIter_next_nil it h
    rw [automata.multi_tape_product_trie.terms_satisfiable_with_loop.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    simp only []
    simp [h]
  | cons x rest ih =>
    intro it h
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
      sliceIter_next_cons it hlt _ rest h
    rw [automata.multi_tape_product_trie.terms_satisfiable_with_loop.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    simp only []
    rw [show core.slice.Slice.iter self = Result.ok ⟨self, 0⟩ from rfl]
    rw [Aeneas.Std.bind_ok]
    rw [show core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorSliceIter MTT) SliceIterInst ⟨self, 0⟩
        = Result.ok ⟨⟨self, 0⟩⟩ from rfl]
    rw [Aeneas.Std.bind_ok]
    rw [find_eq self (⟨pos, (tn, cs), xb, xdbg⟩, tn)]
    rw [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases hf : (List.filter (predFun (⟨pos, (tn, cs), xb, xdbg⟩, tn)) self.val).getLast? with
    | none =>
      rw [ih _ hrest]
      simp [satStep, hf, List.all_cons]
    | some e =>
      obtain ⟨epos, ⟨etn, ecs⟩, eb, eu, ed, epd⟩ := e
      rw [ih _ hrest]
      simp only [satStep, hf, List.all_cons]
      by_cases hcs : ecs = cs
      · have hb : (ecs != cs) = false := by
          simp only [bne_eq_false_iff_eq]
          exact hcs
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      · have hb : (ecs != cs) = true := by
          simp only [bne_iff_ne]
          exact hcs
        simp only [hb, ↓reduceIte, Bool.false_and]

/-- **`terms_satisfiable_with`, value form.** -/
theorem terms_satisfiable_with_eq (self other : Slice MTT) :
    automata.multi_tape_product_trie.terms_satisfiable_with self other
      = Result.ok (other.val.all (satStep self.val)) := by
  rw [show automata.multi_tape_product_trie.terms_satisfiable_with self other = (do
      let iter ← core.slice.Slice.iter other
      automata.multi_tape_product_trie.terms_satisfiable_with_loop iter self) from rfl]
  rw [show core.slice.Slice.iter other = Result.ok (⟨other, 0⟩ : core.slice.iter.Iter MTT)
      from rfl]
  rw [Aeneas.Std.bind_ok]
  exact tsloop_eq self other.val ⟨other, 0⟩ (by simp [remaining, alloc.vec.Vec.deref])

/-! ## §2 The container layer: `MultiTapeState` order and the `BTreeSet` operations -/

theorem totalOrd_mts : TotalOrd MTS MTSOrd := by
  intro a b
  simp only [automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd.cmp, lift,
    core.cmp.impls.OrdU16.cmp, core.cmp.impls.OrdU32.cmp, Aeneas.Std.bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem insertGo_total (t : MTS) :
    ∀ es : List MTS, ∃ (b : Bool) (es' : List MTS),
      alloc.collections.btree.set.BTreeSet._insertGo MTSOrd t es = Result.ok (b, es') := by
  intro es
  induction es with
  | nil => exact ⟨true, [t], rfl⟩
  | cons t' rest ih =>
    obtain ⟨o, ho⟩ := totalOrd_mts t t'
    rw [alloc.collections.btree.set.BTreeSet._insertGo, ho, Aeneas.Std.bind_ok]
    by_cases heq : o = Ordering.eq
    · exact ⟨false, t' :: rest, by rw [if_pos heq]⟩
    · obtain ⟨b, es', hb⟩ := ih
      exact ⟨b, t' :: es', by rw [if_neg heq, hb, Aeneas.Std.bind_ok]⟩

theorem insert_total (ps : MTSet) (t : MTS) :
    ∃ (b : Bool) (ps' : MTSet),
      alloc.collections.btree.set.BTreeSet.insert AllocInst MTSOrd ps t
        = Result.ok (b, ps') := by
  obtain ⟨b, es', hb⟩ := insertGo_total t ps.elems
  exact ⟨b, ⟨es'⟩, by
    rw [alloc.collections.btree.set.BTreeSet.insert, hb, Aeneas.Std.bind_ok]⟩

theorem containsGo_total {T Q : Type _} (borrow : core.borrow.Borrow T Q)
    (hb : ∀ t : T, ∃ q, borrow.borrow t = Result.ok q)
    (ord : core.cmp.Ord Q) (hT : TotalOrd Q ord) (q : Q) :
    ∀ es : List T, ∃ b, alloc.collections.btree.set.BTreeSet._containsGo borrow ord q es
      = Result.ok b := by
  intro es
  induction es with
  | nil => exact ⟨false, rfl⟩
  | cons t' rest ih =>
    obtain ⟨q', hq'⟩ := hb t'
    obtain ⟨o, ho⟩ := hT q' q
    have h : alloc.collections.btree.set.BTreeSet._containsGo borrow ord q (t' :: rest) = (do
        let q' ← borrow.borrow t'
        let o ← ord.cmp q' q
        if o = Ordering.eq then Result.ok true
          else alloc.collections.btree.set.BTreeSet._containsGo borrow ord q rest) := rfl
    rw [h, hq', Aeneas.Std.bind_ok, ho, Aeneas.Std.bind_ok]
    by_cases heq : o = Ordering.eq
    · exact ⟨true, by rw [if_pos heq]⟩
    · obtain ⟨b, hb'⟩ := ih
      exact ⟨b, by rw [if_neg heq]; exact hb'⟩

theorem subsetGo_total (m : List MTS) :
    ∀ es : List MTS, ∃ b,
      alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m es = Result.ok b := by
  intro es
  induction es with
  | nil => exact ⟨true, rfl⟩
  | cons t' rest ih =>
    obtain ⟨b1, hb1⟩ := containsGo_total
      (core.borrow.Borrow.Blanket MTS) (fun t => ⟨t, rfl⟩) MTSOrd totalOrd_mts t' m
    obtain ⟨b, hbm⟩ := ih
    have h : alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m (t' :: rest) = (do
        let b ← alloc.collections.btree.set.BTreeSet._containsGo
          (core.borrow.Borrow.Blanket MTS) MTSOrd t' m
        if b then alloc.collections.btree.set.BTreeSet._subsetGo MTSOrd m rest
        else Result.ok false) := rfl
    rw [h, hb1, Aeneas.Std.bind_ok]
    by_cases hb : b1 = true
    · exact ⟨b, by rw [if_pos hb]; exact hbm⟩
    · exact ⟨false, by rw [if_neg hb]⟩

theorem is_subset_total (ps s : MTSet) :
    ∃ b, alloc.collections.btree.set.BTreeSet.is_subset AllocInst MTSOrd ps s
      = Result.ok b := by
  obtain ⟨b, hb⟩ := subsetGo_total s.elems ps.elems
  exact ⟨b, by
    rw [alloc.collections.btree.set.BTreeSet.is_subset]
    exact hb⟩

/-! ## §3 `is_representable` -/

/-- `MultiTapeState::new` is the record. -/
theorem mts_new_eq (i : U16) (i1 : U32) :
    automata.terms_multitape.MultiTapeState.new i i1
      = Result.ok { tape_no := i, tape_cell_state := i1 } := rfl

/-- **Loop 0** (the product-state set) returns. -/
theorem is_representable_loop0_total :
    ∀ (l : List MTT) (it : core.slice.iter.Iter MTT) (ps : MTSet), remaining it = l →
      ∃ ps', automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0
        it ps = Result.ok ps' := by
  intro l
  induction l with
  | nil =>
    intro it ps h
    have hnext := sliceIter_next_nil it h
    exact ⟨ps, by
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]⟩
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
      sliceIter_next_cons it hlt _ rest h
    obtain ⟨b, ps1, hins⟩ := insert_total ps { tape_no := tn, tape_cell_state := cs }
    obtain ⟨ps', hps'⟩ := ih _ ps1 hrest
    exact ⟨ps', by
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      simp only []
      rw [mts_new_eq, Aeneas.Std.bind_ok, hins, Aeneas.Std.bind_ok]
      exact hps'⟩

/-- **Loop 2** (the per-entry fsm-state sets) returns. -/
theorem is_representable_loop1_loop0_total :
    ∀ (l : List MTSet) (it : core.slice.iter.Iter MTSet) (ps : MTSet) (r : Bool),
      remaining it = l →
      ∃ b, automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0
        it ps r = Result.ok b := by
  intro l
  induction l with
  | nil =>
    intro it ps r h
    have hnext := sliceIter_next_nil it h
    exact ⟨r, by
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]⟩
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
      sliceIter_next_cons it hlt _ rest h
    obtain ⟨b1, hb1⟩ := is_subset_total ps x
    obtain ⟨bT, hbT⟩ := ih _ ps true hrest
    obtain ⟨bF, hbF⟩ := ih _ ps r hrest
    by_cases hr : r = true
    · refine ⟨bF, ?_⟩
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      simp only []
      rw [if_pos hr]
      exact hbF
    · by_cases hb2 : b1 = true
      · refine ⟨bT, ?_⟩
        rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_neg hr, hb1, Aeneas.Std.bind_ok, if_pos hb2]
        exact hbT
      · refine ⟨bF, ?_⟩
        rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1_loop0.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_neg hr, hb1, Aeneas.Std.bind_ok, if_neg hb2]
        exact hbF

/-- **Loop 1** (the table walk) returns. -/
theorem is_representable_loop1_total :
    ∀ (l : List Entry) (it : core.slice.iter.Iter Entry)
      (v : alloc.vec.Vec MTT) (ps : MTSet) (r : Bool), remaining it = l →
      ∃ b, automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1
        it v ps r = Result.ok b := by
  intro l
  induction l with
  | nil =>
    intro it v ps r h
    have hnext := sliceIter_next_nil it h
    exact ⟨r, by
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]⟩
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
      sliceIter_next_cons it hlt _ rest h
    obtain ⟨b2, hb2⟩ := is_representable_loop1_loop0_total
      (alloc.vec.Vec.deref x2).val ⟨alloc.vec.Vec.deref x2, 0⟩ ps r
      (by simp [remaining, alloc.vec.Vec.deref])
    obtain ⟨bT, hbT⟩ := ih _ v ps b2 hrest
    obtain ⟨bF, hbF⟩ := ih _ v ps r hrest
    by_cases hr : r = true
    · refine ⟨bF, ?_⟩
      rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
        hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
      simp only []
      rw [if_pos hr]
      exact hbF
    · by_cases hsat : (alloc.vec.Vec.deref v).val.all
          (satStep (alloc.vec.Vec.deref x1).val) = true
      · refine ⟨bT, ?_⟩
        rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_neg hr, terms_satisfiable_with_eq, Aeneas.Std.bind_ok, if_pos hsat]
        rw [show core.slice.Slice.iter (alloc.vec.Vec.deref x2)
            = Result.ok ⟨alloc.vec.Vec.deref x2, 0⟩ from rfl]
        rw [Aeneas.Std.bind_ok, hb2, Aeneas.Std.bind_ok]
        exact hbT
      · refine ⟨bF, ?_⟩
        rw [automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
        simp only []
        rw [if_neg hr, terms_satisfiable_with_eq, Aeneas.Std.bind_ok, if_neg hsat]
        exact hbF

/-- **`is_representable` returns a boolean.** -/
theorem is_representable_total (self : RepIdx)
    (multi_tape_product : automata.terms_multitape.MultiTapeProduct) :
    ∃ b, automata.multi_tape_builder.RepresentabilityIndex.is_representable self
      multi_tape_product = Result.ok b := by
  obtain ⟨ps1, hps1⟩ := is_representable_loop0_total multi_tape_product._terms.val
    ⟨alloc.vec.Vec.deref multi_tape_product._terms, 0⟩ ⟨[]⟩ (by simp [remaining, alloc.vec.Vec.deref])
  obtain ⟨b, hb⟩ := is_representable_loop1_total self.entries.val
    ⟨alloc.vec.Vec.deref self.entries, 0⟩ multi_tape_product._terms ps1 false
    (by simp [remaining, alloc.vec.Vec.deref])
  refine ⟨b, ?_⟩
  rw [show automata.multi_tape_builder.RepresentabilityIndex.is_representable self
        multi_tape_product = (do
      let product_states ←
        alloc.collections.btree.set.BTreeSetTGlobal.new MTS
      let iter ← core.slice.Slice.iter (alloc.vec.Vec.deref multi_tape_product._terms)
      let product_states1 ←
        automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop0
          iter product_states
      let iter1 ← core.slice.Slice.iter (alloc.vec.Vec.deref self.entries)
      automata.multi_tape_builder.RepresentabilityIndex.is_representable_loop1
        iter1 multi_tape_product._terms product_states1 false) from rfl]
  have hnew : alloc.collections.btree.set.BTreeSetTGlobal.new MTS
      = Result.ok (⟨[]⟩ : MTSet) := by
    simp [alloc.collections.btree.set.BTreeSetTGlobal.new]
  rw [hnew, Aeneas.Std.bind_ok]
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref multi_tape_product._terms)
      = Result.ok ⟨alloc.vec.Vec.deref multi_tape_product._terms, 0⟩ from rfl]
  rw [Aeneas.Std.bind_ok, hps1, Aeneas.Std.bind_ok]
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref self.entries)
      = Result.ok ⟨alloc.vec.Vec.deref self.entries, 0⟩ from rfl]
  rw [Aeneas.Std.bind_ok]
  exact hb

end AutomataBuilder.RepresentabilitySpecs
