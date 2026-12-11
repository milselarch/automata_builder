/-
`insert_direct_overlap`'s two **debug assertions**, as totality statements (handover item 2 of
session 48: the prerequisite).

`insert_direct_overlap` is the only step the whitelist route uses to write the overlap relation,
so its `Ok`-ness is what the `merge` / `create_whitelist_for_offset` totality proofs (and hence
the last value hypotheses of the `hkey` chain) reduce to.  Its body is total except for two
`debug_assert!`s, which Aeneas translates as `fail panic`:

```
self.validate_mutual_overlaps_for(source_state);    // panic if some (src, t) of slot (src, 0)
                                                    // is *mutually exclusive*
self.validate_symmetric_overlaps_for(source_state); // panic if some triple (src, t, o) has no
                                                    // mirror triple (t, src, -o)
```

So `Ok`-ness is exactly the *invariant* these assertions check, and this module proves that the
two loops return their `ok` values given it:

| lemma | content |
|---|---|
| `touch_ok` | `touch` never fails (the three branch equations of `TapeOverlapsSpecs`) |
| `btreeSetIter_all_nm` | `Iterator::all` over a `BTreeSet::Iter` is `true` when every element passes the closure |
| `validate_mutual_overlaps_for_ok` | the first assertion cannot fire given `Triple self st x 0 → ¬ mutex(st, x)` |
| `get_overlaps_for_offset_slot` | the symmetric loop's lookup is `Triple`InsertSpecs' `slot` |
| `validateSymLoop0Loop0_ok` / `validateSymLoop0_ok` | the inner / outer symmetry loops return `ok ()` given the pointwise mirror slots |
| `validate_symmetric_overlaps_for_ok` | the second assertion cannot fire given the symmetry invariant |

Both invariants are statements about the relation only (no code, no FSM), so the next step
(`insert_direct_overlap`'s own `Ok`-form) is to show that the insertion steps *preserve* them and
that the two assertions then fire; see the handover for the exact shape (it needs one more
component: the per-row "no duplicate offset" fact that links the row *iteration* to `lookupBy`,
`lookupBy_eq_of_mem` below).
-/
import AutomataBuilder.IteratorSpecs
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.OverlapKeyLoopSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot touch_triple_slot_iff)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)

namespace AutomataBuilder.OverlapAssertTotalSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev AllClos :=
  automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for.closure
abbrev AllInst :=
  automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool

/-! ## §1 `touch` never fails -/

/-- **`touch` always succeeds** (its body is two `entry` lookups and the empty defaults). -/
theorem touch_ok (self : TO) (st : MTState) (off : Std.I64) :
    ∃ bs tb, automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb) := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    exact ⟨_, _, AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk⟩
  | some p =>
    obtain ⟨bm, i⟩ := p
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      exact ⟨_, _,
        AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2⟩
    | some q =>
      obtain ⟨bs0, j⟩ := q
      exact ⟨_, _,
        AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk hk2⟩

/-! ## §2 The mutual-exclusion closure and its `all` loop -/

/-- The assertion's closure, at a known gate value: it answers `!b` (`b` = "mutually
exclusive") and hands its own state back unchanged. -/
theorem closure_call_mut (c x : MTState) {b : Bool} (hb : HTME c x 0#i64 = Result.ok b) :
    AllInst.call_mut c x = Result.ok (decide ¬b, c) := by
  simp only [
    automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateBool.call_mut,
    hb, Aeneas.Std.bind_ok]

/-- **`Iterator::all` over a `BTreeSet::Iter` with the negation closure**: if every element of the
iterated list is *not* mutually exclusive with `st`, the loop answers `true`. -/
theorem btreeSetIter_all_nm (l : List MTState) (st : MTState)
    (hx : ∀ x ∈ l, HTME st x 0#i64 = Result.ok false) :
    ∃ (b : Bool) (f' : AllClos) (c : Nat),
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux
        AllInst l st = Result.ok (b, f', c) ∧ b = true := by
  induction l with
  | nil => exact ⟨true, st, 0, rfl, rfl⟩
  | cons x xs ih =>
    have hx' : ∀ y ∈ xs, HTME st y 0#i64 = Result.ok false :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hx0 : HTME st x 0#i64 = Result.ok false := hx x (List.mem_cons_self ..)
    rw [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.allAux,
      closure_call_mut st x hx0, Aeneas.Std.bind_ok]
    obtain ⟨b, f', c, h1, h2⟩ := ih hx'
    refine ⟨b, f', c + 1, ?_, h2⟩
    rw [h1]
    simp only [Aeneas.Std.bind_ok]
    rfl

/-! ## §3 The first assertion -/

/-- **`validate_mutual_overlaps_for` returns `ok`** given that the offset-`0` slot of the source
state holds no mutually exclusive state. -/
theorem validate_mutual_overlaps_for_ok (self : TO) (st : MTState)
    (h : ∀ x : MTState, Triple self st x 0#i64 → HTME st x 0#i64 = Result.ok false) :
    ∃ self', automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self' := by
  obtain ⟨bs, tb, h1⟩ := touch_ok self st 0#i64
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for
  rw [h1]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair,
    alloc.collections.btree.set.BTreeSet.iter]
  have hx : ∀ x ∈ bs.elems, HTME st x 0#i64 = Result.ok false :=
    fun x hx => h x ((touch_triple_slot_iff self st 0#i64 bs tb h1 x).mpr hx)
  obtain ⟨b, f', c, h2, h3⟩ := btreeSetIter_all_nm bs.elems st hx
  rw [show alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
      AllInst { elems := bs.elems } st
      = Result.ok (b, { elems := bs.elems.drop c }) from by
    simp only [
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
      h2, Aeneas.Std.bind_ok]]
  rw [h3]
  refine ⟨tb bs, ?_⟩
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  simp

/-! ## §4 Lookup uniqueness: `lookupBy` at a member of a duplicate-free list -/

/-- **A duplicate-free entry list is a function**: at a member `(k, v)` of a list with no two
bindings on the same key, `lookupBy` finds exactly `v`.  (The row iteration hands out *entries*;
the invariants are stated with `lookupBy`, so getting from one to the other needs this.) -/
theorem lookupBy_eq_of_mem {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) :
    ∀ (es : List (K × V)),
      (∀ (k : K) (v w : V), (k, v) ∈ es → (k, w) ∈ es → v = w) →
      ∀ {k : K} {v : V}, (k, v) ∈ es → lookupBy eq k es = some v := by
  intro es
  induction es with
  | nil => intro _ k v h; exact absurd h (by simp)
  | cons kv rest ih =>
    intro hnd k v h
    obtain ⟨k', v'⟩ := kv
    by_cases hc : eq k' k = true
    · have hkk : k' = k := (heq k' k).mp hc
      subst hkk
      have hv : v' = v := hnd k' v' v (List.mem_cons_self ..) h
      subst hv
      rw [lookupBy]
      simp only [if_pos hc]
    · have hkv : (k, v) ∈ rest := by
        rcases List.mem_cons.mp h with hh | ht
        · exfalso
          injection hh with ha hb
          rw [ha] at hc
          exact absurd (heq k' k' |>.mpr rfl) hc
        · exact ht
      have hnd' : ∀ (k : K) (v w : V), (k, v) ∈ rest → (k, w) ∈ rest → v = w :=
        fun k v w hv hw => hnd k v w (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ hw)
      rw [lookupBy, if_neg (by simpa using hc)]
      exact ih hnd' hkv

/-! ## §5 The second assertion: the symmetry loops -/

abbrev SymClos :=
  automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for.closure
abbrev SymInst :=
  automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared0BTreeSetMultiTapeStateGlobalBool

/- The Rust `Neg<i64>` trait method is the *axiom* `Shared0I64.Insts.CoreOpsArithNegI64.neg`
(the real one panics at `i64::MIN`), so no statement here can assume anything about it: the
negated offset is a *variable* `i` with the equation `neg off = ok i` as a hypothesis, and the
mirror slots are asked for at `i`.  See `OverlapInsertTotalSpecs` for the one arithmetic fact a
caller needs (`neg` is total, and involutive where it succeeds). -/

/-- The `(state, offset)` slot of a relation map, as `get_overlaps_for_offset` computes it
(`TapeOverlapsTripleInsertSpecs.slot` at a bare map).  Named so that `rw` can use equations about
it: rewriting `match`-terms in place is unreliable, rewriting a `def` application is not. -/
def sl (bm : TOMap) (x : MTState) (i : Std.I64) : Option MTSSet :=
  match lookupBy mtStateBEq x bm.entries with
  | none => none
  | some m => lookupBy eqI64 i m.entries

/-- **`get_overlaps_for_offset` at a bare map is `sl`**, so `ok` and a value. -/
theorem get_overlaps_for_offset_sl (bm : TOMap) (x : MTState) (i : Std.I64) :
    automata.tape_overlaps.TapeOverlaps.get_overlaps_for_offset { overlaps := bm } x i
      = Result.ok (sl bm x i) := by
  rw [AutomataBuilder.BuildRemapStatePathsSpecs.get_overlaps_for_offset_eq]
  simp only [sl]
  rfl

/-- The value of `sl` from a hit in both scans. -/
theorem sl_eq {bm : TOMap} {x : MTState} {i : Std.I64} {om : OffMap} {ts' : MTSSet}
    (h1 : lookupBy mtStateBEq x bm.entries = some om)
    (h2 : lookupBy eqI64 i om.entries = some ts') : sl bm x i = some ts' := by
  unfold sl
  rw [h1]
  simpa using h2

/-- **The inner symmetry loop returns `ok ()`** when every element of the iterated set has a
mirror slot at the negated offset. -/
theorem validateSymInner_ok :
    ∀ (es : List MTState) (iter : alloc.collections.btree.set.Iter MTState), iter.elems = es →
      ∀ (bm : TOMap) (src : MTState) (off i : Std.I64),
        Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i →
        (∀ t ∈ es, ∃ (om : OffMap) (ts' : MTSSet),
          lookupBy mtStateBEq t bm.entries = some om ∧
            lookupBy eqI64 i om.entries = some ts' ∧ src ∈ ts'.elems) →
        ∃ u, automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0_loop0
          iter bm src off = Result.ok u := by
  intro es
  induction es with
  | nil =>
    intro iter hiter bm src off i hneg h
    refine ⟨(), ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  | cons x xs ih =>
    intro iter hiter bm src off i hneg h
    obtain ⟨it1, hiter1, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x xs hiter
    obtain ⟨om', ts', h1, h2, hmem⟩ := h x (List.mem_cons_self ..)
    have hslot' := sl_eq h1 h2
    have hcnt : alloc.collections.btree.set.BTreeSet.contains allocInst
        (core.borrow.Borrow.Blanket MTState) MTStateOrd MTStateOrd ts' src = Result.ok true :=
      (AutomataBuilder.BuildRemapStatePathsSpecs.btreeSet_contains_mtState ts' src true).mpr
        ⟨fun _ => hmem, fun _ => rfl⟩
    obtain ⟨u, hu⟩ := ih it1 hiter1 bm src off i hneg
      (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨u, ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0_loop0.eq_1,
      hnext]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [hneg, Aeneas.Std.bind_ok]
    rw [get_overlaps_for_offset_sl]
    simp only [Aeneas.Std.bind_ok]
    rw [hslot']
    simp only [core.option.Option.map_some,
      automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared0BTreeSetMultiTapeStateGlobalBool.call_once,
      hcnt, Aeneas.Std.bind_ok, Aeneas.Std.lift, core.option.Option.unwrap_or]
    rw [hu]
    simp

/-- **The outer symmetry loop returns `ok ()`** when every `(offset, set)` row of the iterated
entry list has its mirrors (at the negated offset) in the relation. -/
theorem validateSymOuter_ok :
    ∀ (es : List (Std.I64 × MTSSet))
      (iter : alloc.collections.btree.map.Iter Std.I64 MTSSet), iter.entries = es →
      ∀ (bm : TOMap) (src : MTState),
        (∀ (off : Std.I64), ∃ i, Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i) →
        (∀ (off i : Std.I64), Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i →
          ∀ (ts : MTSSet), (off, ts) ∈ es → ∀ t ∈ ts.elems,
            ∃ (om : OffMap) (ts' : MTSSet),
              lookupBy mtStateBEq t bm.entries = some om ∧
                lookupBy eqI64 i om.entries = some ts' ∧ src ∈ ts'.elems) →
        ∃ u, automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0
          iter bm src = Result.ok u := by
  intro es
  induction es with
  | nil =>
    intro iter hiter bm src hnegtot h
    obtain ⟨es'⟩ := iter
    simp only at hiter
    subst hiter
    refine ⟨(), ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0.eq_1,
      AutomataBuilder.ContainersAeneas.Iter.next_eq]
    simp
  | cons p rest ih =>
    intro iter hiter bm src hnegtot h
    obtain ⟨es'⟩ := iter
    simp only at hiter
    subst hiter
    obtain ⟨off, ts⟩ := p
    obtain ⟨i, hneg⟩ := hnegtot off
    have hstep : ∀ t ∈ ts.elems,
        (∃ (om : OffMap) (ts' : MTSSet),
          lookupBy mtStateBEq t bm.entries = some om ∧
            lookupBy eqI64 i om.entries = some ts' ∧ src ∈ ts'.elems) :=
      fun t ht => h off i hneg ts (List.mem_cons_self ..) t ht
    obtain ⟨u, hu⟩ := validateSymInner_ok ts.elems { elems := ts.elems } rfl bm src off i hneg hstep
    obtain ⟨u2, hu2⟩ := ih ⟨rest⟩ rfl bm src hnegtot
      (fun off i hneg ts' hmem t ht => h off i hneg ts' (List.mem_cons_of_mem _ hmem) t ht)
    refine ⟨u2, ?_⟩
    rw [automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for_loop0.eq_1,
      AutomataBuilder.ContainersAeneas.Iter.next_eq]
    simp only [List.head?_cons, List.tail_cons, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair, alloc.collections.btree.set.BTreeSet.iter]
    rw [hu]
    simp only [Aeneas.Std.bind_ok]
    rw [hu2]

/-- **`validate_symmetric_overlaps_for` returns `ok`** given the relation's symmetry invariant
(`Triple s x o → Triple x s (neg o)`) and that the source state's row is duplicate-free. -/
theorem validate_symmetric_overlaps_for_ok (self : TO) (src : MTState) (om : OffMap)
    (hget : lookupBy mtStateBEq src self.overlaps.entries = some om)
    (hnd : ∀ (o : Std.I64) (v1 v2 : MTSSet), (o, v1) ∈ om.entries →
      (o, v2) ∈ om.entries → v1 = v2)
    (hnegtot : ∀ (off : Std.I64), ∃ i, Shared0I64.Insts.CoreOpsArithNegI64.neg off = Result.ok i)
    (hmir : ∀ (s x : MTState) (o i : Std.I64),
      Shared0I64.Insts.CoreOpsArithNegI64.neg o = Result.ok i →
      Triple self s x o → Triple self x s i) :
    ∃ u, automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for self src
      = Result.ok u := by
  obtain ⟨u, hu⟩ := validateSymOuter_ok om.entries ⟨om.entries⟩ rfl self.overlaps src hnegtot
    (fun off i hneg ts hmem t ht => by
      have hlook : lookupBy eqI64 off om.entries = some ts :=
        lookupBy_eq_of_mem eqI64 eqI64_iff om.entries hnd hmem
      obtain ⟨om', ts', h1, h2, h3⟩ :=
        hmir src t off i hneg ⟨om, ts, hget, hlook, ht⟩
      exact ⟨om', ts', h1, h2, h3⟩)
  unfold automata.tape_overlaps.TapeOverlaps.validate_symmetric_overlaps_for
  rw [AutomataBuilder.MapSpecs.btree_get_eq _ _ AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq self.overlaps src]
  simp only [Aeneas.Std.bind_ok, hget]
  simp only [Aeneas.Std.bind_ok, alloc.collections.btree.map.BTreeMap.iter]
  exact ⟨u, hu⟩

end AutomataBuilder.OverlapAssertTotalSpecs
