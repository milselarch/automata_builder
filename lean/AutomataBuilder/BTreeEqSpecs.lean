/-
`BTreeMap::eq` and `BTreeSet::eq` modelled, and their soundness (handover item 5 of session 40).

`OverlapKeepCaseSpecs` reduced the fixpoint's kept case to two container residues.  One of them,
`OverlapsEqSound` (`TapeOverlaps::eq x y = ok true → x = y`), is a consequence of `BTreeMap::eq`,
which was an **axiom** in `FunsExternal.lean`.  This module

* models `BTreeMap::eq` and `BTreeSet::eq` (`BTreeMap._eqGo` / `BTreeSet._eqGo`: a pairwise scan of
  the two binding / element lists, key before value, stopping at the first mismatch), and
* proves them sound: `ok true` forces the two *lists* to be equal, hence the two maps/sets — which
  is all `OverlapsEqSound` needs.

| item | content |
|---|---|
| `setEqGo_sound` | `BTreeSet._eqGo` sound, given the element comparison is |
| `mapEqGo_sound` | `BTreeMap._eqGo` sound, given the key and value comparisons are |
| `mtsEq_sound` | `MultiTapeState`'s `PartialEq` is sound (it compares the two scalar fields) |
| `i64Eq_sound` | `PartialEqI64` is sound (`liftFun2 (· = ·)`) |
| `setEq_sound` / `mapEq_sound` | the two instance-level comparisons, from the `_eqGo` lemmas |
| `overlapsEq_sound` | **`OverlapsEqSound`**: `TapeOverlaps`' `PartialEq` is sound, hence |
| `overlapsEqSound` | the residue of `OverlapKeepCaseSpecs` is a theorem |

The models are *sound but not complete*: the real impl checks the lengths and then
`self.iter().all(|(k, v)| other.get(k) == Some(v))`, so it also answers `true` for two maps whose
binding lists are permutations of each other.  A real `BTreeMap`'s entries are sorted and
duplicate-free, which is the only shape this model produces (`_insertGo` appends, `_entryBack`
replaces in place, `List.sortBy`-free), and on those the pairwise scan and the std impl agree.
Nothing in the tree consumes the completeness direction.
-/
import AutomataBuilder.OverlapKeepCaseSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas

namespace AutomataBuilder.BTreeEqSpecs

abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev BMSet := alloc.collections.btree.set.BTreeSet MTS alloc.alloc.Global
abbrev BMI64 := alloc.collections.btree.map.BTreeMap Std.I64 BMSet alloc.alloc.Global

noncomputable abbrev OverlapsEq : automata.tape_overlaps.TapeOverlaps →
    automata.tape_overlaps.TapeOverlaps → Result Bool :=
  automata.tape_overlaps.TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq

/-! ## §1 The two scans are sound -/

/-- **`BTreeSet`'s scan is sound**: if the element comparison never lies, a `true` answer forces
the two element lists to be equal (so the sets are). -/
theorem setEqGo_sound {T : Type _} (inst : core.cmp.PartialEq T T)
    (hs : ∀ a b, inst.eq a b = Result.ok true → a = b) :
    ∀ (l1 l2 : List T),
      alloc.collections.btree.set.BTreeSet._eqGo inst l1 l2 = Result.ok true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons _ _ =>
      simp only [alloc.collections.btree.set.BTreeSet._eqGo] at h
      exact absurd h (by simp)
  | cons a tl ih =>
    intro l2 h
    cases l2 with
    | nil =>
      simp only [alloc.collections.btree.set.BTreeSet._eqGo] at h
      exact absurd h (by simp)
    | cons b bs =>
      simp only [alloc.collections.btree.set.BTreeSet._eqGo] at h
      obtain ⟨v, hv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases v with
      | false => simp at h
      | true =>
        simp at h
        have hab : a = b := hs a b hv
        rw [hab, ih bs h]

/-- **`BTreeMap`'s scan is sound**: same, key first and then value. -/
theorem mapEqGo_sound {K V : Type _} (instK : core.cmp.PartialEq K K)
    (instV : core.cmp.PartialEq V V)
    (hK : ∀ a b, instK.eq a b = Result.ok true → a = b)
    (hV : ∀ a b, instV.eq a b = Result.ok true → a = b) :
    ∀ (l1 l2 : List (K × V)),
      alloc.collections.btree.map.BTreeMap._eqGo instK instV l1 l2 = Result.ok true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons _ _ =>
      simp only [alloc.collections.btree.map.BTreeMap._eqGo] at h
      exact absurd h (by simp)
  | cons p ps ih =>
    obtain ⟨k1, v1⟩ := p
    intro l2 h
    cases l2 with
    | nil =>
      simp only [alloc.collections.btree.map.BTreeMap._eqGo] at h
      exact absurd h (by simp)
    | cons q qs =>
      obtain ⟨k2, v2⟩ := q
      simp only [alloc.collections.btree.map.BTreeMap._eqGo] at h
      obtain ⟨b1, hb1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases b1 with
      | false => simp at h
      | true =>
        simp at h
        have hk : k1 = k2 := hK k1 k2 hb1
        rw [hk]
        obtain ⟨b2, hb2, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        cases b2 with
        | false => simp at h
        | true =>
          simp at h
          have hv : v1 = v2 := hV v1 v2 hb2
          rw [hv, ih qs h]

/-! ## §2 The two element comparisons are sound -/

/-- `MultiTapeState`'s `PartialEq` compares the two scalar fields, so it is sound. -/
theorem mtsEq_sound (a b : MTS)
    (h : automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq a b
      = Result.ok true) : a = b := by
  unfold automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState.eq at h
  split at h
  · rename_i htn
    simp only [Result.ok.injEq] at h
    cases a
    cases b
    simp_all
  · exact absurd h (by simp)

/-- `I64`'s `PartialEq` is `liftFun2 (· = ·)`, so it is sound. -/
theorem i64Eq_sound (a b : Std.I64) (h : core.cmp.PartialEqI64.eq a b = Result.ok true) :
    a = b := by
  simpa using h

/-! ## §3 The instance-level comparisons -/

/-- The element comparison of a set of `MultiTapeState`s is sound. -/
theorem setMtsEq_sound (a b : BMSet)
    (h : alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok true) : a = b := by
  unfold alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq at h
  have h' := setEqGo_sound automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
    mtsEq_sound a.elems b.elems h
  cases a
  cases b
  simp_all

/-- The element comparison of a map `I64 → BTreeSet MTS` is sound. -/
theorem mapI64SetEq_sound (a b : BMI64)
    (h : alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq core.cmp.PartialEqI64
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
        automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a b = Result.ok true) : a = b := by
  unfold alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq at h
  have he := mapEqGo_sound core.cmp.PartialEqI64
    (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
    i64Eq_sound (fun a b hh => setMtsEq_sound a b hh) a.entries b.entries h
  cases a
  cases b
  simp_all

/-! ## §4 `TapeOverlaps`' comparison is sound -/

/-- **Residue 1 of `OverlapKeepCaseSpecs`, proved.**  `TapeOverlaps::eq` is the `BTreeMap`
comparison of the two `overlaps` fields, whose keys are `MultiTapeState`s (sound, §2) and whose
values are `BTreeMap I64 (BTreeSet MultiTapeState)` (sound, §3). -/
theorem overlapsEq_sound (x y : automata.tape_overlaps.TapeOverlaps)
    (h : OverlapsEq x y = Result.ok true) : x = y := by
  have h' : alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      (alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap core.cmp.PartialEqI64
        (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone x.overlaps y.overlaps = Result.ok true := by
    simpa only [OverlapsEq,
      automata.tape_overlaps.TapeOverlaps.Insts.CoreCmpPartialEqTapeOverlaps.eq,
      Aeneas.Std.bind_ok] using h
  have hentr : x.overlaps.entries = y.overlaps.entries :=
    mapEqGo_sound automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
      (alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap core.cmp.PartialEqI64
        (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpPartialEqMultiTapeState
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone)
      mtsEq_sound (fun a b hh => mapI64SetEq_sound a b hh) x.overlaps.entries y.overlaps.entries h'
  obtain ⟨xo⟩ := x
  obtain ⟨yo⟩ := y
  have hxy : xo = yo := by
    cases xo with
    | mk xs =>
    cases yo with
    | mk ys =>
      simp only [alloc.collections.btree.map.BTreeMap.mk.injEq] at hentr ⊢
      exact hentr
  rw [hxy]

/-- **`OverlapKeepCaseSpecs.OverlapsEqSound`**, no longer a residue. -/
theorem overlapsEqSound : AutomataBuilder.OverlapKeepCaseSpecs.OverlapsEqSound :=
  overlapsEq_sound

end AutomataBuilder.BTreeEqSpecs
