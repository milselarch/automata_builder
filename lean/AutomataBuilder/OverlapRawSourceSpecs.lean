/-
The **seed's raw half**: `hcov0`'s row members.

`OverlapCovFixpointSpecs.CovR pw r` is `KeysCovered pw r` plus "every raw row member of `r` is a
write of `pw`".  The key half of the seed is `OverlapKeySourceSpecs.keysCovered_of_declareInitial`;
this module is its raw twin.

`MultiTapeBuilder::declare_initial_group_overlaps void_overlap_states` builds the relation
`compile_tapes` starts from: it walks the *void* states `(tape_no, VOID_STATE)` and inserts
`insert_direct_overlap`s between them (`_declare_overlaps_for_state_loop0` for the given state's
overlaps, `…_loop1` for the builder's tape numbers).  Nothing else touches the relation, so the raw
members it adds are exactly those void states — and `insert_direct_overlap` adds at most its two
endpoints (`OverlapRawInsertionSpecs.rawMember_insertDirect_rev`), so every lemma here has the same
three-way shape its key-level twin has.

| lemma | content |
|---|---|
| `rawMember_insertDirectOverlap_new` | the endpoint form `insert_direct_overlap`'s new raw members have |
| `declareOverlapsLoop0_raw` / `declareOverlapsLoop1_raw` / `declareOverlapsForState_raw` (§1) | `_declare_overlaps_for_state`'s loops: a new member is a void state |
| `declareInitialLoop0Loop0_raw` (§1) | one offset of `declare_initial_group_overlaps_loop0` |
| `declareInitialLoop0_raw` (§2) | the offset loop (`RangeInclusive<I64>`, induction on `OffsetsLeft`) |
| `declareInitial_raw` (§2) | the function: the seed's raw members are the initial relation's, or void |
| **`covR_of_declareInitial`** (§3) | **`hcov0`**: `CovR` travels across the seed, given `CovR` of the builder's initial relation and "`pw` covers `(t, VOID_STATE)` for the builder's tapes" |

The proofs are `OverlapKeySourceSpecs` §8–§9's, with `rawMember_insertDirectOverlap_new` replaced by
`rawMember_insertDirectOverlap_new`; nothing else changes — which is the point (the two halves of
`CovR` are carried by the same inductions).
-/
import AutomataBuilder.OverlapKeySourceSpecs
import AutomataBuilder.OverlapRawInsertionSpecs
import AutomataBuilder.OverlapCovFixpointSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.OverlapKeyReverseSpecs (RawMember)
open AutomataBuilder.OverlapKeySourceSpecs (VoidIn PWMap keysCovered_of_declareInitial)
open AutomataBuilder.RangeI64Specs (OffsetsLeft offsetsLeft_some offsetsLeft_last next_I64_none
  next_I64_some next_I64_last)
open AutomataBuilder.OverlapRawInsertionSpecs (rawMember_insertDirect_rev)
open AutomataBuilder.OverlapCovFixpointSpecs (CovR keysCovered_of_covR)

namespace AutomataBuilder.OverlapRawSourceSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet

/-- **`insert_direct_overlap`'s new raw members** (the three-way form, the raw twin of
`OverlapKeySourceSpecs.rawMember_insertDirectOverlap_new`). -/
theorem rawMember_insertDirectOverlap_new {self : TO} {src tgt : MTState} {off : Std.I64}
    {r : Bool × TO}
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) (s : MTState) :
    RawMember r.2 s → RawMember self s ∨ s = src ∨ s = tgt :=
  rawMember_insertDirect_rev self src tgt off r hr s


/-! ## §0 A fresh relation has no raw members -/

theorem tapeOverlaps_new_no_rawMember (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.new = Result.ok r) (s : MTState) :
    ¬ RawMember r s := by
  unfold automata.tape_overlaps.TapeOverlaps.new at h
  obtain ⟨bm, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hbm : bm = ({ entries := [] } :
      alloc.collections.btree.map.BTreeMap MTState
        (alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global)
        alloc.alloc.Global) := by
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, Result.ok.injEq] at h1
    exact h1.symm
  have hr : r = { overlaps := bm } := (Result.ok_injective h2).symm
  subst hr
  rw [hbm]
  rintro ⟨p, hp, -⟩
  simp at hp

/-- **A fresh relation is covered** — the base case of `hcov0` (`from_parts` starts from
`TapeOverlaps.new`).  The key half is `OverlapKeyFSMSpecs.tapeOverlaps_new_no_key`. -/
theorem covR_of_new (pw : PWMap) (r : TO)
    (h : automata.tape_overlaps.TapeOverlaps.new = Result.ok r) : CovR pw r := by
  intro s hs
  rcases hs with hk | hr
  · exact absurd hk (AutomataBuilder.OverlapKeyFSMSpecs.tapeOverlaps_new_no_key r h s)
  · exact absurd hr (tapeOverlaps_new_no_rawMember r h s)

/-! ## §1 `_declare_overlaps_for_state`, and one offset of the seed -/

/-- **`_declare_overlaps_for_state_loop0`**: the raw row members are the input's, the declared state's, or one
of the overlap states'. -/
theorem declareOverlapsLoop0_raw (tns : List Std.U16) :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      (∀ z ∈ l, VoidIn tns z) →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        VoidIn tns state →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0
            iter initial state offset = Result.ok overlaps →
        ∀ s, RawMember overlaps s → RawMember initial s ∨ VoidIn tns s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hzl initial overlaps state offset hst h s hs
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : initial = overlaps := Result.ok_injective h
    rw [← hoi] at hs
    exact Or.inl hs
  | cons y tl ih =>
    intro iter hiter hzl initial overlaps state offset hst h s hs
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter y tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, ov1⟩ := v
    rcases ih it1 helems (fun z hz => hzl z (List.mem_cons_of_mem _ hz)) ov1 overlaps state offset
      hst h2 s hs with h' | h'
    · rcases rawMember_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (h''.symm ▸ hst)
      · exact Or.inr (h''.symm ▸ hzl y List.mem_cons_self)
    · exact Or.inr h'

/-- **`_declare_overlaps_for_state_loop1`**: the same, with `⟨tape_no, VOID_STATE⟩` as the only
state it introduces (the branch that skips `offset = 0` on the state's own tape introduces
nothing). -/
theorem declareOverlapsLoop1_raw (tns : List Std.U16) :
    ∀ (l : List Std.U16), ∀ (iter : core.slice.iter.Iter Std.U16),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        VoidIn tns state → (∀ t ∈ l, t ∈ tns) →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1
            iter initial state offset = Result.ok overlaps →
        ∀ s, RawMember overlaps s → RawMember initial s ∨ VoidIn tns s := by
  intro l
  induction l with
  | nil =>
    intro iter hrem initial overlaps state offset hst hts h s hs
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : initial = overlaps := Result.ok_injective h
    rw [← hoi] at hs
    exact Or.inl hs
  | cons x tl ih =>
    intro iter hrem initial overlaps state offset hst hts h s hs
    obtain ⟨it1, hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter x tl hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hts' : ∀ t ∈ tl, t ∈ tns := fun t ht => hts t (List.mem_cons_of_mem _ ht)
    -- the branch tree: `tape_no = state.tape_no` and `offset = 0` decide only *whether* to insert
    by_cases hsame : x = state.tape_no
    · rw [if_pos hsame] at h
      by_cases hoff : offset = 0#i64
      · rw [if_pos hoff] at h
        exact ih it1 hrem' initial overlaps state offset hst hts' h s hs
      · rw [if_neg hoff] at h
        obtain ⟨tv, h0, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have htv : tv = (⟨x, automata.rule_generator.VOID_STATE⟩ : MTState) := by
          have hnew : automata.terms_multitape.MultiTapeState.new x
              automata.rule_generator.VOID_STATE
              = Result.ok (⟨x, automata.rule_generator.VOID_STATE⟩ : MTState) := by
            simp only [automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok]
          rw [hnew] at h0
          exact (Result.ok_injective h0).symm
        obtain ⟨v, h1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨b1, ov1⟩ := v
        rw [htv] at h1
        rcases ih it1 hrem' ov1 overlaps state offset hst hts' h3 s hs with h' | h'
        · rcases rawMember_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
          · exact Or.inl h''
          · exact Or.inr (h''.symm ▸ hst)
          · exact Or.inr ⟨x, hts x List.mem_cons_self, h''⟩
        · exact Or.inr h'
    · rw [if_neg hsame] at h
      obtain ⟨tv, h0, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have htv : tv = (⟨x, automata.rule_generator.VOID_STATE⟩ : MTState) := by
        have hnew : automata.terms_multitape.MultiTapeState.new x
            automata.rule_generator.VOID_STATE
            = Result.ok (⟨x, automata.rule_generator.VOID_STATE⟩ : MTState) := by
          simp only [automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok]
        rw [hnew] at h0
        exact (Result.ok_injective h0).symm
      obtain ⟨v, h1, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      obtain ⟨b1, ov1⟩ := v
      rw [htv] at h1
      rcases ih it1 hrem' ov1 overlaps state offset hst hts' h3 s hs with h' | h'
      · rcases rawMember_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
        · exact Or.inl h''
        · exact Or.inr (h''.symm ▸ hst)
        · exact Or.inr ⟨x, hts x List.mem_cons_self, h''⟩
      · exact Or.inr h'

/-- **`_declare_overlaps_for_state`**: the two loops of §8.1–§8.2 composed. -/
theorem declareOverlapsForState_raw {tns : List Std.U16}
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (tape_nos : Slice Std.U16) (initial overlaps : TO) (state : MTState) (offset : Std.I64)
    (hst : VoidIn tns state) (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (hts : ∀ t ∈ tape_nos.val, t ∈ tns)
    (h : automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state
        initial tape_nos state overlap_states offset = Result.ok overlaps) :
    ∀ s, RawMember overlaps s → RawMember initial s ∨ VoidIn tns s := by
  unfold automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state at h
  obtain ⟨iter, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ov1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨iter1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hiter : iter = ({ elems := overlap_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
  have hrem : AutomataBuilder.LoopSpecs.remaining iter1 = tape_nos.val := by
    rw [show iter1 = ({ slice := tape_nos, i := 0#usize } :
      core.slice.iter.Iter Std.U16) from (Result.ok_injective h5).symm]
    exact AutomataBuilder.CompileTapesCombos.remaining_zero tape_nos
  have hloop0 : ∀ s, RawMember ov1 s → RawMember initial s ∨ VoidIn tns s := by
    rw [hiter] at h3
    exact declareOverlapsLoop0_raw tns overlap_states.elems _ rfl hos initial ov1 state offset
      hst h3
  intro s hs
  rcases declareOverlapsLoop1_raw tns tape_nos.val iter1 hrem ov1 overlaps state offset hst
    hts h6 s hs with h' | h'
  · exact hloop0 s h'
  · exact Or.inr h'

/-- **`declare_initial_group_overlaps_loop0_loop0`** (one offset): every key it declares is a key of
the relation it started from, or a void state. -/
theorem declareInitialLoop0Loop0_raw (tns : List Std.U16) :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      (∀ z ∈ l, VoidIn tns z) →
      ∀ (seed overlaps : TO)
        (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
        (tape_nos : alloc.vec.Vec Std.U16) (offset : Std.I64),
        (∀ z ∈ overlap_states.elems, VoidIn tns z) →
        (∀ t ∈ tape_nos.val, t ∈ tns) →
        automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0
            iter seed overlap_states tape_nos offset = Result.ok overlaps →
        ∀ s, RawMember overlaps s → RawMember seed s ∨ VoidIn tns s := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hzl seed overlaps overlap_states tape_nos offset hos hts h s hs
    rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hoi : seed = overlaps := Result.ok_injective h
    rw [← hoi] at hs
    exact Or.inl hs
  | cons y tl ih =>
    intro iter hiter hzl seed overlaps overlap_states tape_nos offset hos hts h s hs
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter y tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨seed1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have h1' : automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state seed
        (alloc.vec.Vec.deref tape_nos) y overlap_states offset = Result.ok seed1 := h1
    have hinv : ∀ s, RawMember seed1 s → RawMember seed s ∨ VoidIn tns s :=
      declareOverlapsForState_raw overlap_states (alloc.vec.Vec.deref tape_nos) seed seed1 y offset
        (hzl y List.mem_cons_self) hos
        (by rw [AutomataBuilder.CompileTapesCombos.deref_val]; exact hts) h1'
    rcases ih it1 helems (fun z hz => hzl z (List.mem_cons_of_mem _ hz)) seed1 overlaps
      overlap_states tape_nos offset hos hts h2 s hs with h' | h'
    · exact hinv s h'
    · exact Or.inr h'

/-- **`declare_initial_group_overlaps_loop0`**: every key the offset loop declares is the input's or
a void state. -/
theorem declareInitialLoop0_raw (tns : List Std.U16) :
    ∀ (n : Nat) (iter : core.ops.range.RangeInclusive Std.I64) (seed overlaps : TO)
      (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
      (tape_nos : alloc.vec.Vec Std.U16),
      OffsetsLeft iter = n →
      (∀ z ∈ overlap_states.elems, VoidIn tns z) →
      (∀ t ∈ tape_nos.val, t ∈ tns) →
      automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0
          iter seed overlap_states tape_nos = Result.ok overlaps →
      ∀ s, RawMember overlaps s → RawMember seed s ∨ VoidIn tns s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro iter seed overlaps os tn hk hos hts h s hs
    by_cases hcond : iter.exhausted = true ∨ iter.«end».val < iter.start.val
    · rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
        next_I64_none iter hcond, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
      simp only [] at h
      have hoi : seed = overlaps := Result.ok_injective h
      rw [← hoi] at hs
      exact Or.inl hs
    · by_cases hlt : iter.start.val < iter.«end».val
      · obtain ⟨z, hzval, hnext⟩ := next_I64_some iter hcond hlt
        rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
          hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        simp only [] at h
        obtain ⟨iter2, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨to1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        have hiter2 : iter2.elems = os.elems := by
          have h' : iter2 = ({ elems := os.elems } :
              alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
          rw [h']
        have hloop0 : ∀ s, RawMember to1 s → RawMember seed s ∨ VoidIn tns s :=
          declareInitialLoop0Loop0_raw tns os.elems iter2 hiter2 hos seed to1 os tn
            iter.start hos hts h3
        have hdec : OffsetsLeft ⟨z, iter.«end», false⟩ < n := by
          rw [← hk]
          exact offsetsLeft_some iter z hzval hcond hlt
        rcases ih (OffsetsLeft ⟨z, iter.«end», false⟩) hdec ⟨z, iter.«end», false⟩ to1 overlaps
          os tn rfl hos hts h4 s hs with h' | h'
        · exact hloop0 s h'
        · exact Or.inr h'
      · rw [automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0.eq_1,
          next_I64_last iter hcond hlt, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        simp only [] at h
        obtain ⟨iter2, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨to1, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        have hiter2 : iter2.elems = os.elems := by
          have h' : iter2 = ({ elems := os.elems } :
              alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h1).symm
          rw [h']
        have hloop0 : ∀ s, RawMember to1 s → RawMember seed s ∨ VoidIn tns s :=
          declareInitialLoop0Loop0_raw tns os.elems iter2 hiter2 hos seed to1 os tn
            iter.start hos hts h3
        have hdec : OffsetsLeft ⟨iter.start, iter.«end», true⟩ < n := by
          rw [← hk]
          exact offsetsLeft_last iter hcond hlt
        rcases ih (OffsetsLeft ⟨iter.start, iter.«end», true⟩) hdec ⟨iter.start, iter.«end», true⟩
          to1 overlaps os tn rfl hos hts h4 s hs with h' | h'
        · exact hloop0 s h'
        · exact Or.inr h'

/-- **`declare_initial_group_overlaps`**: the seed relation's raw row members are the builder's initial
relation's keys or void states. -/
theorem declareInitial_raw {tns : List Std.U16}
    (self self1 : automata.multi_tape_builder.MultiTapeBuilder)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (hts : ∀ t ∈ self.tape_nos.val, t ∈ tns)
    (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1) :
    ∀ s, RawMember self1.initial_overlaps s → RawMember self.initial_overlaps s ∨ VoidIn tns s := by
  intro s hs
  unfold automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps at h
  obtain ⟨tn', h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨iter, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨to', h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have htn : tn' = self.tape_nos := by
    have hc : alloc.vec.CloneVec.clone core.clone.CloneU16 self.tape_nos
        = Result.ok self.tape_nos :=
      AutomataBuilder.CloneSpecs.vec_clone_id _ (fun x => by
        simp [core.clone.CloneU16, core.clone.impls.CloneU16.clone, liftFun1]) _
    rw [hc] at h1
    exact (Result.ok_injective h1).symm
  have hiter : iter = ⟨self.leftmost_extent, self.rightmost_extent, false⟩ := by
    have hn : core.ops.range.RangeInclusive.new self.leftmost_extent self.rightmost_extent
        = Result.ok ⟨self.leftmost_extent, self.rightmost_extent, false⟩ := rfl
    rw [hn] at h3
    exact (Result.ok_injective h3).symm
  have hself1 : self1 = { self with initial_overlaps := to' } := (Result.ok_injective h6).symm
  rw [hself1] at hs
  exact declareInitialLoop0_raw tns (OffsetsLeft iter) iter self.initial_overlaps to'
    overlap_states tn' rfl hos (by rw [htn]; exact hts) h5 s hs

/-! ## §3 `hcov0`: `CovR` at the seed -/

/-- **`CovR` travels across `declare_initial_group_overlaps`**: both halves are carried by the same
inductions — the keys by `OverlapKeySourceSpecs.keysCovered_of_declareInitial`, the raw row members
by §2 — and a void state is covered by `hv` itself.  This is `hcov0`. -/
theorem covR_of_declareInitial (pw : PWMap) {tns : List Std.U16}
    (hv : ∀ t ∈ tns, lookupBy eqU16 t pw.entries
      = some automata.rule_generator.VOID_STATE)
    (self self1 : MTB)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (hts : ∀ t ∈ self.tape_nos.val, t ∈ tns)
    (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1)
    (hin : CovR pw self.initial_overlaps) :
    CovR pw self1.initial_overlaps := by
  intro s hs
  rcases hs with hk | hr
  · exact keysCovered_of_declareInitial pw hv self self1 overlap_states hts hos h
      (keysCovered_of_covR hin) s hk
  · rcases declareInitial_raw self self1 overlap_states hts hos h s hr with h' | h'
    · exact hin s (Or.inr h')
    · obtain ⟨t, ht, rfl⟩ := h'
      exact hv t ht

end AutomataBuilder.OverlapRawSourceSpecs
