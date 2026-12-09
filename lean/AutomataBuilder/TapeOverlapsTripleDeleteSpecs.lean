/-
The overlap relation's **triples under the round's deletions** (handover item 1(d)).

`TapeOverlapsTripleInsertSpecs`/`TapeOverlapsTripleLoopSpecs` show that the round's *insertions*
establish triples.  The round then deletes: `delete_state` (for the disappeared states) and
`apply_whitelist` (for the overlaps the whitelist does not sanction).  Since `TapeOverlaps::merge`
unions *triples*, a state's survival needs the triple to survive those steps — a key-level
statement is not enough (`keyMem_deleteState_of_ne` in `OverlapKeyRoundSpecs` is the key twin).

This module does `delete_state`:

| lemma | content |
|---|---|
| `setRemoveBy` | the pure list meaning of `BTreeSet::_removeGo` |
| `btreeSet_removeGo_eq` / `btreeSet_remove_eq` | `BTreeSet::remove` computes `setRemoveBy` |
| `mem_setRemoveBy_of_ne` / `setRemoveBy_subset` | its two membership facts |
| `deleteStateLoop0Loop0_content` | the inner `ValuesMut` loop **removes `state` from every offset set** |
| `deleteStateLoop0_content` | the outer one rebuilds the rows the same way |
| `lookupBy_zipWith_snd` / `zipWith_map_snd` | rebuilding rows from a processed value list |
| `deleteState_triple` | **a triple whose two endpoints are not the deleted state survives** |

The container layer had to be built from scratch: the crate's `BTreeSet` had only `_insertGo`
(`BTreeEntrySpecs.setInsertBy`) specified, and `delete_state` is the only `BTreeSet::remove` call
site of the analysis.  Note the shape of `_removeGo`: it drops the **first** element the order
compares equal, which is exactly `setRemoveBy`.
-/
import AutomataBuilder.OverlapKeyRoundSpecs
import AutomataBuilder.TapeOverlapsTripleLoopSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet btreeSet_contains_mtState)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot triple_slot_iff)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)

namespace AutomataBuilder.TapeOverlapsTripleDeleteSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev TOMap := alloc.collections.btree.map.BTreeMap MTState OffMap alloc.alloc.Global
abbrev VMOff := alloc.collections.btree.map.ValuesMut MTState OffMap
abbrev VMSet := alloc.collections.btree.map.ValuesMut Std.I64 MTSSet

/-! ## §1 The set removal: `BTreeSet::_removeGo` is `setRemoveBy` -/

/-- Remove the first element that compares equal to `x` (the rust `BTreeSet::remove`
semantics, and what `_removeGo` computes).  The `Bool` says whether anything was removed. -/
def setRemoveBy {T : Type _} (eq : T → T → Bool) (x : T) : List T → Bool × List T
  | [] => (false, [])
  | t' :: rest =>
    if eq t' x = true then (true, rest)
    else
      let pr := setRemoveBy eq x rest
      (pr.1, t' :: pr.2)

/-- `BTreeSet::_removeGo` computes `setRemoveBy`. -/
theorem btreeSet_removeGo_eq {T : Type _} (ord : core.cmp.Ord T) (hT : TotalOrd T ord)
    (eq : T → T → Bool) (hc : CmpEq ord eq) (x : T) :
    ∀ es : List T,
      alloc.collections.btree.set.BTreeSet._removeGo (core.borrow.Borrow.Blanket T) ord x es
        = Result.ok (setRemoveBy eq x es) := by
  intro es
  induction es with
  | nil => rfl
  | cons t' rest ih =>
    obtain ⟨o, ho⟩ := hT t' x
    by_cases heq : o = Ordering.eq
    · have hq : eq t' x = true := (hc t' x).mp (by rw [ho, heq])
      simp only [alloc.collections.btree.set.BTreeSet._removeGo,
        core.borrow.Borrow.Blanket.borrow, ho, Aeneas.Std.bind_ok,
        setRemoveBy, hq, if_pos, heq]
    · have hq : eq t' x = false := by
        cases h : eq t' x with
        | false => rfl
        | true => exact absurd ((hc t' x).mpr h) (by rw [ho]; simp [heq])
      simp only [alloc.collections.btree.set.BTreeSet._removeGo,
        core.borrow.Borrow.Blanket.borrow, ho, Aeneas.Std.bind_ok,
        setRemoveBy, hq, Bool.false_eq_true, if_neg, not_false_eq_true, heq]
      rw [ih]
      simp

/-- `BTreeSet::remove` computes `setRemoveBy`. -/
theorem btreeSet_remove_eq {T : Type _} {A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord T) (hT : TotalOrd T ord) (eq : T → T → Bool) (hc : CmpEq ord eq)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : T) :
    alloc.collections.btree.set.BTreeSet.remove allocInst (core.borrow.Borrow.Blanket T) ord ord s
        x =
      Result.ok ((setRemoveBy eq x s.elems).1, { elems := (setRemoveBy eq x s.elems).2 }) := by
  simp [alloc.collections.btree.set.BTreeSet.remove, btreeSet_removeGo_eq ord hT eq hc x s.elems,
    Aeneas.Std.bind_ok]

/-- **The removal keeps every other element.** -/
theorem mem_setRemoveBy_of_ne {T : Type _} (eq : T → T → Bool)
    (hiff : ∀ a b : T, eq a b = true ↔ a = b) (x y : T) (hne : y ≠ x) :
    ∀ l : List T, y ∈ l → y ∈ (setRemoveBy eq x l).2 := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons t' rest ih =>
    intro h
    by_cases ht : eq t' x = true
    · simp only [setRemoveBy, ht, if_pos]
      rcases List.mem_cons.mp h with heq | h'
      · exfalso
        exact hne (heq.trans ((hiff t' x).mp ht))
      · exact h'
    · simp only [setRemoveBy, ht, Bool.false_eq_true, if_neg, not_false_eq_true]
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h')

/-- **The removal removes nothing else.** -/
theorem setRemoveBy_subset {T : Type _} (eq : T → T → Bool) (x : T) :
    ∀ (l : List T) (y : T), y ∈ (setRemoveBy eq x l).2 → y ∈ l := by
  intro l
  induction l with
  | nil => intro y h; simp [setRemoveBy] at h
  | cons t' rest ih =>
    intro y h
    by_cases ht : eq t' x = true
    · simp only [setRemoveBy, ht, if_pos] at h
      exact List.mem_cons_of_mem _ h
    · simp only [setRemoveBy, ht, Bool.false_eq_true, if_neg, not_false_eq_true] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih y h')

/-! ## §2 The pure images of `delete_state`'s two levels -/

/-- One row after the deletion: the same offsets, each set with `state` removed. -/
def removeFromOffMap (state : MTState) (x : OffMap) : OffMap :=
  { entries := x.entries.map (fun p => (p.1, { elems := (setRemoveBy mtStateBEq state p.2.elems).2 })) }

/-- `lookupBy` only tests keys, so mapping the values maps the scan's result. -/
theorem lookupBy_map_snd {K V W : Type _} (eq : K → K → Bool) (g : V → W) (s : K) :
    ∀ es : List (K × V),
      lookupBy eq s (es.map (fun p => (p.1, g p.2))) = (lookupBy eq s es).map g := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    by_cases hg : eq k' s = true
    · simp only [List.map_cons, lookupBy, if_pos hg, Option.map_some]
    · simp only [List.map_cons, lookupBy, if_neg hg, ih]

/-- Rebuilding a row from its own (processed) value list is the pointwise map. -/
theorem zipWith_map_snd {K V W : Type _} (f : K × V → W → K × V)
    (hf : ∀ (p : K × V) (w : W), (f p w).1 = p.1) (g : V → W) :
    ∀ es : List (K × V),
      List.zipWith f es (es.map (fun p => g p.2)) = es.map (fun p => f p (g p.2)) := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- The `lookupBy` form of `zipWith_map_snd`, for the `BTreeMap::values_mut` write-back
(`f p v = (p.1, v)`, so the values are exactly the processed list). -/
theorem lookupBy_zipWith_snd {K V : Type _} (eq : K → K → Bool) (f : K × V → V → K × V)
    (hf1 : ∀ (p : K × V) (v : V), (f p v).1 = p.1) (hf2 : ∀ (p : K × V) (v : V), (f p v).2 = v)
    (g : V → V) (s : K) :
    ∀ es : List (K × V),
      lookupBy eq s (List.zipWith f es (es.map (fun p => g p.2))) =
        (lookupBy eq s es).map g := by
  intro es
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    have hk : (f (k', v') (g v')).1 = k' := hf1 _ _
    have hv : (f (k', v') (g v')).2 = g v' := hf2 _ _
    by_cases hg : eq k' s = true
    · simp only [List.map_cons, List.zipWith_cons_cons, lookupBy, hk, if_pos hg, hv,
        Option.map_some]
    · simp only [List.map_cons, List.zipWith_cons_cons, lookupBy, hk, if_neg hg, ih]

/-! ## §3 `delete_state` keeps the triples of the states it does not delete -/

/-- The `BTreeMap::values_mut` write-back, as a plain function of the binding: it keeps the key and
takes the value from the processed list.  (Naming it keeps the record literals below parseable.) -/
def keepKey (p : MTState × OffMap) (v : OffMap) : MTState × OffMap := (p.1, v)

/-- The set a `delete_state` row holds at one offset: `state` removed. -/
def removeFromSet (state : MTState) (ts : MTSSet) : MTSSet :=
  { elems := (setRemoveBy mtStateBEq state ts.elems).2 }

/-- **The inner `ValuesMut` loop of `delete_state`** (over one row's offset sets): it removes
`state` from every set and keeps the order of the row. -/
theorem deleteStateLoop0Loop0_content (state : MTState) :
    ∀ (l : List MTSSet) (iter : VMSet) (back : VMSet → VMSet) (pre : List MTSSet) (it1 : VMSet)
      (nb : VMSet → VMSet),
      (∀ (vm : VMSet), (back vm).values = pre ++ vm.values) →
      iter.values = l →
      automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 iter back state
        = Result.ok (it1, nb) →
      it1.values = [] ∧
        ∀ vm : VMSet, (nb vm).values = (pre ++ l.map (removeFromSet state)) ++ vm.values := by
  intro l
  induction l with
  | nil =>
    intro iter back pre it1 nb hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb⟩ := AutomataBuilder.OverlapKeyRoundSpecs.valuesMut_next_nil iter hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [hit1] at h
    have h' : Result.ok (it1', fun vm => back (nb' vm none)) = Result.ok (it1, nb) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (Result.ok_injective h')
    refine ⟨hit1, fun w => ?_⟩
    simp only []
    rw [hnb, hbk]
    simp
  | cons x rest ih =>
    intro iter back pre it1 nb hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb_none, hnb_some⟩ :=
      AutomataBuilder.OverlapKeyRoundSpecs.valuesMut_next_cons iter x rest hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have h' : (do
        let (_, offset_overlaps1) ←
          alloc.collections.btree.set.BTreeSet.remove
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd x state
        automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 it1'
          (fun vm => back (nb' vm (some offset_overlaps1))) state) = Result.ok (it1, nb) := h
    obtain ⟨_, bs', hrm, hstep⟩ :=
      AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
        (k := fun (_ : Bool) (offset_overlaps1 : MTSSet) =>
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0_loop0 it1'
            (fun vm => back (nb' vm (some offset_overlaps1))) state) h'
    have hbs' : bs' = removeFromSet state x := by
      rw [btreeSet_remove_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
        AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq
        AutomataBuilder.VecOrdSpecs.mtState_cmpEq x state] at hrm
      exact (congrArg Prod.snd (Result.ok_injective hrm)).symm
    have hbk' : ∀ (vm : VMSet),
        (back (nb' vm (some bs'))).values = (pre ++ [removeFromSet state x]) ++ vm.values := by
      intro vm
      rw [hbk, hnb_some]
      show pre ++ (bs' :: vm.values) = (pre ++ [removeFromSet state x]) ++ vm.values
      rw [hbs']
      simp
    obtain ⟨hit1', hcont⟩ := ih it1' (fun vm => back (nb' vm (some bs')))
      (pre ++ [removeFromSet state x]) it1 nb hbk' hit1 hstep
    refine ⟨hit1', fun vm => ?_⟩
    rw [hcont vm]
    simp

/-- **The outer `ValuesMut` loop of `delete_state`** (over the rows): the result's value list is the
input's, with every row `removeFromOffMap`-ed. -/
theorem deleteStateLoop0_content (state : MTState) :
    ∀ (l : List OffMap) (iter : VMOff) (back : VMOff → VMOff) (pre : List OffMap) (vm : VMOff),
      (∀ (w : VMOff), (back w).values = pre ++ w.values) →
      iter.values = l →
      automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter back state = Result.ok vm →
      vm.values = pre ++ l.map (removeFromOffMap state) := by
  intro l
  induction l with
  | nil =>
    intro iter back pre vm hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb⟩ := AutomataBuilder.OverlapKeyRoundSpecs.valuesMut_next_nil iter hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [hit1] at h
    have h' : back (nb' it1' none) = vm := Result.ok_injective h
    rw [← h', hnb, hbk, hit1]
    simp
  | cons x rest ih =>
    intro iter back pre vm hbk hv h
    obtain ⟨it1', nb', hnext, hit1, hnb_none, hnb_some⟩ :=
      AutomataBuilder.OverlapKeyRoundSpecs.valuesMut_next_cons iter x rest hv
    rw [automata.tape_overlaps.TapeOverlaps.delete_state_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    dsimp only at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨it2, vmb⟩ := v1
    obtain ⟨hit2, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective h1).symm)
    obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨vmi, back1⟩ := v2
    obtain ⟨hvi, hcont⟩ :=
      deleteStateLoop0Loop0_content state (x.entries.map (fun p => p.2)) it2 (fun vm1 => vm1)
        [] vmi back1 (by intro w; simp) (by rw [hit2]) h3
    -- the processed row is `removeFromOffMap state x`
    have hrowvals : (back1 vmi).values = (x.entries.map (fun p => p.2)).map (removeFromSet state) := by
      rw [hcont vmi, hvi]
      simp
    have hY : vmb (back1 vmi) = removeFromOffMap state x := by
      rw [hvmb]
      show ({ entries := List.zipWith (fun p (v : MTSSet) => (p.1, v)) x.entries
                (back1 vmi).values } : OffMap) = removeFromOffMap state x
      rw [hrowvals]
      simp only [List.map_map, Function.comp_def, removeFromOffMap]
      rw [zipWith_map_snd (fun p (v : MTSSet) => (p.1, v)) (fun _ _ => rfl) (removeFromSet state)]
      rfl
    have hbk' : ∀ w : VMOff,
        (back (nb' w (some (vmb (back1 vmi))))).values =
          (pre ++ [removeFromOffMap state x]) ++ w.values := by
      intro w
      rw [hbk, hnb_some, hY]
      simp
    have hfin := ih it1' (fun w => back (nb' w (some (vmb (back1 vmi)))))
      (pre ++ [removeFromOffMap state x]) vm hbk' hit1 h4
    rw [hfin]
    simp

/-- **`delete_state` keeps every triple whose two endpoints it does not delete.**  (The key twin is
`OverlapKeyRoundSpecs.keyMem_deleteState_of_ne`; `TapeOverlaps::merge` only sees triples, so this
is the level the round needs.) -/
theorem deleteState_triple (self : TO) (state : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.delete_state self state = Result.ok self')
    {s y : MTState} {o : Std.I64} (hs : s ≠ state) (hy : y ≠ state) (ht : Triple self s y o) :
    Triple self' s y o := by
  obtain ⟨om, ts, hrow, hoff, hyts⟩ := ht
  unfold automata.tape_overlaps.TapeOverlaps.delete_state at h
  obtain ⟨o', bm, hrm, h2⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (_ : Option OffMap) (bm : TOMap) => (do
        let (iter, values_mut_back) ←
          alloc.collections.btree.map.BTreeMap.values_mut
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone bm
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := values_mut_back back
        Result.ok ({ overlaps := bm1 } : TO))) h
  obtain ⟨iter, vmb, hvm, h3⟩ :=
    AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok
      (k := fun (iter : VMOff) (vmb : VMOff → TOMap) => (do
        let back ←
          automata.tape_overlaps.TapeOverlaps.delete_state_loop0 iter (fun vm => vm) state
        let bm1 := vmb back
        Result.ok ({ overlaps := bm1 } : TO))) h2
  obtain ⟨back, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
  have hself' : self' = ({ overlaps := vmb back } : TO) := (Result.ok_injective h5).symm
  obtain ⟨hit, hvmb⟩ := (Prod.mk.injEq .. |>.mp (Result.ok_injective hvm).symm)
  -- the row of `s` survives the removal
  have hlookup : lookupBy mtStateBEq s bm.entries = some om := by
    rw [AutomataBuilder.OverlapKeyRoundSpecs.btreeRemove_lookup
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
      AutomataBuilder.VecOrdSpecs.mtState_totalOrd mtStateBEq mtStateBEq_iff
      AutomataBuilder.VecOrdSpecs.mtState_cmpEq self.overlaps bm state o' hrm s hs]
    exact hrow
  -- the loop rebuilds it pointwise
  have hvals : back.values = (bm.entries.map (fun p => p.2)).map (removeFromOffMap state) := by
    have hlen := deleteStateLoop0_content state (iter.values) iter (fun vm => vm) [] back
      (by intro w; simp) rfl h4
    rw [hlen, hit]
    simp
  have hentries : vmb back = { entries := List.zipWith keepKey bm.entries back.values } := by
    rw [hvmb]
    rfl
  have hrow' : lookupBy mtStateBEq s (vmb back).entries = some (removeFromOffMap state om) := by
    rw [hentries]
    show lookupBy mtStateBEq s (List.zipWith keepKey bm.entries back.values)
      = some (removeFromOffMap state om)
    rw [hvals, List.map_map]
    simp only [Function.comp_def]
    rw [lookupBy_zipWith_snd mtStateBEq keepKey (fun _ _ => rfl) (fun _ _ => rfl)
      (removeFromOffMap state) s, hlookup]
    simp
  -- the inner level
  have hoff' : lookupBy eqI64 o (removeFromOffMap state om).entries
      = some (removeFromSet state ts) := by
    rw [show (removeFromOffMap state om).entries
        = om.entries.map (fun p => (p.1, removeFromSet state p.2)) from rfl,
      lookupBy_map_snd eqI64 (removeFromSet state) o, hoff]
    simp
  refine ⟨removeFromOffMap state om, removeFromSet state ts, ?_, hoff', ?_⟩
  · rw [hself']
    exact hrow'
  · exact mem_setRemoveBy_of_ne mtStateBEq mtStateBEq_iff state y hy ts.elems hyts

end AutomataBuilder.TapeOverlapsTripleDeleteSpecs
