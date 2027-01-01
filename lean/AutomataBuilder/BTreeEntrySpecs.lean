/-
The `BTreeSet::insert` and `BTreeMap::entry` bridges.

`build_transitions_for_product_loop0` inserts into a `BTreeMap I64 MultiTapeStatesMap` through
the entry API, and each inner insert goes through `BTreeSet::insert`.  To state what the loop
builds we need the pure list-level meaning of those two scans:

* `BTreeSet::_insertGo` is `setInsertBy` (append the element iff absent);
* `BTreeMap::_entryOfGo` is `entryIndexBy` (the value and position of the key, or "absent").

The `entry`/`or_default` write-back functions are then pure list surgery, which is what the
lemmas at the end record.
-/
import AutomataBuilder.MapSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas AutomataBuilder.MapSpecs

namespace AutomataBuilder.BTreeEntrySpecs

/-! ## §1 The set insert -/

/-- Insert into an element list: append the element iff it is absent.  The `Bool` says
whether it was actually added (the rust `BTreeSet::insert` result). -/
def setInsertBy {T : Type _} (eq : T → T → Bool) (t : T) : List T → Bool × List T
  | [] => (true, [t])
  | t' :: rest =>
    if eq t t' = true then (false, t' :: rest)
    else
      let pr := setInsertBy eq t rest
      (pr.1, t' :: pr.2)

/-- `BTreeSet::_insertGo` computes `setInsertBy`. -/
theorem btreeSet_insertGo_eq {T : Type _} (ord : core.cmp.Ord T) (hT : TotalOrd T ord)
    (eq : T → T → Bool) (hc : CmpEq ord eq) (t : T) :
    ∀ es : List T,
      alloc.collections.btree.set.BTreeSet._insertGo ord t es = Result.ok (setInsertBy eq t es) := by
  intro es
  induction es with
  | nil => rfl
  | cons t' rest ih =>
    obtain ⟨o, ho⟩ := hT t t'
    by_cases heq : o = Ordering.eq
    · have hq : eq t t' = true := (hc t t').mp (by rw [ho, heq])
      simp only [alloc.collections.btree.set.BTreeSet._insertGo, ho, Aeneas.Std.bind_ok,
        setInsertBy, hq, if_pos, heq]
    · have hq : eq t t' = false := by
        cases h : eq t t' with
        | false => rfl
        | true => exact absurd ((hc t t').mpr h) (by rw [ho]; simp [heq])
      simp only [alloc.collections.btree.set.BTreeSet._insertGo, ho, Aeneas.Std.bind_ok,
        setInsertBy, hq, Bool.false_eq_true, if_neg, not_false_eq_true, heq]
      rw [ih]
      simp

/-- `BTreeSet::insert` computes `setInsertBy`. -/
theorem btreeSet_insert_eq {T : Type _} {A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord T) (hT : TotalOrd T ord) (eq : T → T → Bool) (hc : CmpEq ord eq)
    (s : alloc.collections.btree.set.BTreeSet T A) (t : T) :
    alloc.collections.btree.set.BTreeSet.insert allocInst ord s t =
      Result.ok ((setInsertBy eq t s.elems).1, { elems := (setInsertBy eq t s.elems).2 }) := by
  simp [alloc.collections.btree.set.BTreeSet.insert, btreeSet_insertGo_eq ord hT eq hc t s.elems,
    Aeneas.Std.bind_ok]

/-! ## §2 The entry scan -/

/-- Where the key sits in the binding list (its value and index), if it is there. -/
def entryIndexBy {K V : Type _} (eq : K → K → Bool) (k : K) : List (K × V) → Option (V × Nat)
  | [] => none
  | (k', v') :: rest =>
    if eq k k' then some (v', 0)
    else (entryIndexBy eq k rest).map (fun p => (p.1, p.2 + 1))

/-- `BTreeMap::_entryOfGo` computes `entryIndexBy`. -/
theorem btree_entryOfGo_eq {K V A : Type _} (ord : core.cmp.Ord K) (hT : TotalOrd K ord)
    (eq : K → K → Bool) (hc : CmpEq ord eq) (k : K) (all : List (K × V)) :
    ∀ (es : List (K × V)) (i : Nat),
      alloc.collections.btree.map.BTreeMap._entryOfGo ord k all es i =
        Result.ok ((match entryIndexBy eq k es with
          | none => alloc.collections.btree.map.entry.Entry.Vacant
              (alloc.collections.btree.map.entry.VacantEntry.mk k all)
          | some p => alloc.collections.btree.map.entry.Entry.Occupied
              (alloc.collections.btree.map.entry.OccupiedEntry.mk k p.1 all (i + p.2))
          : alloc.collections.btree.map.entry.Entry K V A)) := by
  intro es
  induction es with
  | nil =>
    intro i
    rfl
  | cons kv rest ih =>
    intro i
    obtain ⟨k', v'⟩ := kv
    obtain ⟨o, ho⟩ := hT k k'
    by_cases heq : o = Ordering.eq
    · have hq : eq k k' = true := (hc k k').mp (by rw [ho, heq])
      simp only [alloc.collections.btree.map.BTreeMap._entryOfGo, ho, Aeneas.Std.bind_ok,
        entryIndexBy, hq, if_pos, heq, Nat.add_zero]
    · have hq : eq k k' = false := by
        cases h : eq k k' with
        | false => rfl
        | true => exact absurd ((hc k k').mpr h) (by rw [ho]; simp [heq])
      simp only [alloc.collections.btree.map.BTreeMap._entryOfGo, ho, Aeneas.Std.bind_ok,
        entryIndexBy, hq, Bool.false_eq_true, if_neg, not_false_eq_true, heq]
      rw [ih (i + 1)]
      cases h : entryIndexBy eq k rest with
      | none => rfl
      | some p =>
        obtain ⟨v, j⟩ := p
        have harith : i + (j + 1) = (i + 1) + j := by omega
        simp only [Option.map_some, harith]

/-- `BTreeMap::entry` computes `entryIndexBy` and hands out `_entryBack` as the write-back. -/
theorem btree_entry_eq {K V A : Type _} (allocInst : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord K) (hT : TotalOrd K ord) (eq : K → K → Bool) (hc : CmpEq ord eq)
    (m : alloc.collections.btree.map.BTreeMap K V A) (k : K) :
    alloc.collections.btree.map.BTreeMap.entry allocInst ord m k =
      Result.ok (((match entryIndexBy eq k m.entries with
          | none => alloc.collections.btree.map.entry.Entry.Vacant
              (alloc.collections.btree.map.entry.VacantEntry.mk k m.entries)
          | some p => alloc.collections.btree.map.entry.Entry.Occupied
              (alloc.collections.btree.map.entry.OccupiedEntry.mk k p.1 m.entries p.2)
          : alloc.collections.btree.map.entry.Entry K V A),
        alloc.collections.btree.map.BTreeMap._entryBack)) := by
  simp [alloc.collections.btree.map.BTreeMap.entry,
    btree_entryOfGo_eq ord hT eq hc k m.entries m.entries 0,
    alloc.collections.btree.map.BTreeMap._entryOf, Aeneas.Std.bind_ok]

/-! ## §3 The write-backs -/

/-- Write-back of an occupied entry replaces the binding at its index. -/
theorem entryBack_occupied {K V A : Type _} (k : K) (v : V) (es : List (K × V)) (i : Nat) :
    alloc.collections.btree.map.BTreeMap._entryBack
        (alloc.collections.btree.map.entry.Entry.Occupied
          (alloc.collections.btree.map.entry.OccupiedEntry.mk (A := A) k v es i)) =
      { entries := es } := rfl

/-- Write-back of a vacant entry keeps the bindings it carries. -/
theorem entryBack_vacant {K V A : Type _} (k : K) (es : List (K × V)) :
    alloc.collections.btree.map.BTreeMap._entryBack
        (alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk (A := A) k es)) =
      { entries := es } := rfl

end AutomataBuilder.BTreeEntrySpecs

/-! ## §4 The composite insert of the states map -/

namespace AutomataBuilder.BTreeEntrySpecs

/-- **`MultiTapeStatesMap::insert` at the level of the binding list.**  Looking the tape
number up through `entryIndexBy`: an absent tape gets a fresh one-element set appended, a
present one keeps its position and gets the state added to its set. -/
theorem multiTapeStatesMap_insert_eq (m : automata.tape_overlaps.MultiTapeStatesMap)
    (tape_no : Std.U16) (cell : Std.U32) :
    automata.tape_overlaps.MultiTapeStatesMap.insert m tape_no cell =
      Result.ok { whitelist := { entries :=
        (match entryIndexBy eqU16 tape_no m.whitelist.entries with
        | none => m.whitelist.entries ++
            [(tape_no, { elems := (setInsertBy eqU32 cell []).2 })]
        | some p => m.whitelist.entries.set p.2
            (tape_no, { elems := (setInsertBy eqU32 cell p.1.elems).2 }) :
          List (Std.U16 × alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global)) } } := by
  unfold automata.tape_overlaps.MultiTapeStatesMap.insert
  rw [btree_entry_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU16
    totalOrd_u16 eqU16 cmpEq_u16]
  simp only [Aeneas.Std.bind_ok]
  cases h : entryIndexBy eqU16 tape_no m.whitelist.entries with
  | none =>
    simp [h, alloc.collections.btree.map.entry.Entry.or_default,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
      btreeSet_insert_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU32
        totalOrd_u32 eqU32 cmpEq_u32,
      entryBack_vacant, Aeneas.Std.bind_ok]
  | some p =>
    obtain ⟨bs, idx⟩ := p
    simp [h, alloc.collections.btree.map.entry.Entry.or_default,
      btreeSet_insert_eq alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdU32
        totalOrd_u32 eqU32 cmpEq_u32,
      entryBack_occupied, Aeneas.Std.bind_ok]

end AutomataBuilder.BTreeEntrySpecs
