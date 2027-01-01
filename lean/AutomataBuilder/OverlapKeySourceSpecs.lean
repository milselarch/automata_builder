/-
The **keys** an insertion can create — the `KeyMem` twin of `TapeOverlapsTripleSourceLoopSpecs`.

`SameWritesEndpointCombosSpecs` (`hkeys`, session 112) left the value half with

    hkeys : ∀ e ∈ overlaps.overlaps.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state)

i.e. *every key of the overlap relation `compile_tapes` is handed is a write of the query's table*.
The plan for it (handover 112, item 2) is the same shape as the `hcc` chain's: show that the key set
of the analysis' relation is contained in states a caller can name (the void states the seed
declares, and the states a round's insertion phase can create), so that `hkeys` follows from a
per-round statement about those states.

`TapeOverlapsTripleSourceSpecs`/`…LoopSpecs`/`…RoundSpecs` proved that statement for **triples**
(`Cov`: every triple of the output is old, or its source/target is an allowed state).  The key set
needs its own statement, because `KeyMem` is *not* the same as "occurs in a triple": a row can exist
with an empty slot (`validate_mutual_overlaps_for` writes back the very set it read, and `touch`
creates a slot with the empty set on its absent branch), so a key with no triple at all is
reachable.  This module therefore carries the key set itself, which is what `hkeys` quantifies over.

| lemma | content |
|---|---|
| `KeyCov` / `KCov` (§1) | the invariants: every key of `cur` is a key of `base` or `Q`; the row component is `RowCov`, unchanged from the triple level (a loop's *members* are still its row's targets) |
| `KCov_touchBack` / `KCov_touchState` / `KCov_validate` / `KCov_insert` (§2) | the invariants through one body step, from the `↔` forms of `OverlapKeySpecs` (the leaves' key sets *are* exact: `keyMem_touchBack`, `keyMem_validate`, `keyMem_insertDirectOverlap_of_{no_mutex,mutex}`) |
| `insertOverlapsForLoop3_kcov` (§3) | the snapshot loop |
| `insertOverlapsForLoop0_some_kcov` (§4) | the offset loop |
| `insertOverlapsFor_kcov_gen` / `insertOverlapsFor_keyMem` / `propagate_overlap_kcov_gen` / `propagate_overlap_keyMem` (§5) | the function level: `KeyMem` of the output is an old key, `source`, `target`, or an entry of one of the input rows |
| `transitionLoop0Loop0Loop0_kcov` / `…Loop0_kcov` / `transitionLoop0_kcov` / `transitionLoop0_kcov_self` / **`transitionLoop0_keyMem`** (§6) | the round's insertion phase: a key of `transition_overlaps_loop0`'s output is an old key or a state the round may create (`AllowedRound`) |
| `KeysCovered` / `keysCovered_entries` / `keysCovered_of_insertionPhase` (§7) | the `hkeys` statement at a relation — both in `KeyMem` form and in the `entries` form `hkeys` is written in — and its transport across the insertion phase |
| `VoidIn` / `keyMem_insertDirectOverlap_new` / `declareOverlapsLoop0_keyMem` / `…Loop1_keyMem` / `declareOverlapsForState_keyMem` / `declareInitialLoop0Loop0_keyMem` / `keysCovered_of_declareInitialLoop0Loop0` (§8) | the **seed**: `declare_initial_group_overlaps` (its per-offset loop `…_loop0_loop0` and both loops below it) only declares void states `(tape_no, VOID_STATE)`, so `KeysCovered` at the seed follows from "`pw` covers the builder's void states" |
| `declareInitialLoop0_keyMem` / `declareInitial_keyMem` / `keysCovered_of_declareInitial` (§9) | the **seed's offset loop**: `declare_initial_group_overlaps`' outer loop iterates a `RangeInclusive<I64>`, so §9 is an induction on `RangeI64Specs.OffsetsLeft`; with it the seed's `hkeys` is closed (`keysCovered_of_declareInitial`) |

The three loop proofs are line-for-line the triple level's (`Cov` → `KCov`): the leaves' `↔` forms
give the key-set half, and the row half is the *same* `RowCov` (a slot's members are triples'
targets, which is where the loops take their members from).

### What this does *not* do

`hkeys` at the relation `compile_tapes` is handed still needs two things, in the order they block:

1. **the subtractive phases.**  The round is `apply_whitelist (transition_overlaps_loop1 (…loop0))`
   and those two *remove* keys, so carrying "every key is covered" through a round needs the
   direction the tree has never stated: `KeyMem out s → KeyMem in s`
   (`OverlapKeyRoundSpecs.keyMem_{deleteState_of_ne,removeOverlapsFor,applyWhitelist*}` are all the
   *survival* direction).  `TapeOverlaps::merge` is a third: its keys are the sources/targets of its
   inputs' mutex-free triples, so the inclusion is `mergeLoop`-shaped.
2. **the fixpoint and the semantic residue.**  `XAll`/`WfAll`
   (`OffZeroAccFixpointSpecs`) are the templates for the loop over rounds; the residue that remains
   is the `hws`-shaped statement about the states a round *creates*, i.e. `pw` covers
   `AllowedRound`'s states (and, one level down, that a term's input state is a write of some
   product — the piece of §36c coherence that `WritesCovered` does not supply, since it constrains
   output states only).

(The range loop that used to head this list — a `next`-equation for a *signed* `RangeInclusive`,
which the tree did not have — is `RangeI64Specs`, and the seed is §9.)
-/
import AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs
import AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs
import AutomataBuilder.OverlapKeyLoopSpecs
import AutomataBuilder.RangeI64Specs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_cons vecIter_next_nil)
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem keysOf)
open AutomataBuilder.OverlapKeySpecs
  (keyMem_touchBack keyMem_validate
   keyMem_insertDirectOverlap_of_no_mutex keyMem_insertDirectOverlap_of_mutex)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple touchBack_triple_idem touchState_triple_idem)
open AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs
  (Allowed Allowed2 R2 RowCov)
open AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs (RoundState AllowedRound)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleLoopSpecs
  (snapshot_collect closure1_call_mut body_parts)
open AutomataBuilder.OverlapKeyLoopSpecs (hasTapeMutualExclusion_ok)
open AutomataBuilder.RangeI64Specs
  (OffsetsLeft offsetsLeft_some offsetsLeft_last
   next_I64_none next_I64_some next_I64_last)

namespace AutomataBuilder.OverlapKeySourceSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev IVi := alloc.vec.into_iter.IntoIter Std.I64
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BTSIterP := alloc.collections.btree.set.Iter MTP
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTSetIterInst :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState
abbrev C1Inst :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState

/-! ## §1 The invariants

`KeyCov base cur Q` is the key-set half: every key of `cur` is a key of `base`, or a state `Q`
names.  The second component is `TapeOverlapsTripleSourceLoopSpecs.RowCov`, kept verbatim: the loops
read their *members* out of a row of the current relation and re-insert them as sources, so the row
the loop walks has to be known to hold only `Q` targets. -/

/-- Every key of `cur` is a key of `base`, or `Q`. -/
def KeyCov (base cur : TO) (Q : MTState → Prop) : Prop :=
  ∀ s, KeyMem cur s → KeyMem base s ∨ Q s

/-- The key-set half together with the row component of the triple level. -/
def KCov (base cur : TO) (rowp : MTState → Prop) (Q : MTState → Prop) : Prop :=
  KeyCov base cur Q ∧ RowCov base cur rowp Q

theorem KeyCov_mono {base cur cur' : TO} {Q : MTState → Prop}
    (hmono : ∀ s, KeyMem cur' s → KeyMem cur s) (h : KeyCov base cur Q) :
    KeyCov base cur' Q :=
  fun s hs => h s (hmono s hs)

theorem RowCov_mono {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hmono : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : RowCov base cur rowp Q) :
    RowCov base cur' rowp Q :=
  fun row hrow z k ht => h row hrow z k (hmono row z k ht)

theorem KCov_mono {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hkey : ∀ s, KeyMem cur' s → KeyMem cur s)
    (htrip : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : KCov base cur rowp Q) :
    KCov base cur' rowp Q :=
  ⟨KeyCov_mono hkey h.1, RowCov_mono htrip h.2⟩

/-- **One step of the key half**: a key of `cur'` is a key of `cur` or `Q` already, so `KeyCov`
travels.  This is the form the three body steps below produce (their leaves' key sets are known
*exactly*, as `KeyMem cur s ∨ s = st`). -/
theorem KCov_of_step {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hkey : ∀ s, KeyMem cur' s → KeyMem cur s ∨ Q s)
    (htrip : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : KCov base cur rowp Q) :
    KCov base cur' rowp Q :=
  ⟨fun s hs => by
    rcases hkey s hs with h' | h'
    · exact h.1 s h'
    · exact Or.inr h',
   RowCov_mono htrip h.2⟩

/-- The same when the step's leaf names one state (`touch`, `touch_state`, `validate` all have the
`KeyMem cur' s ↔ KeyMem cur s ∨ s = st` form): a covered `st` finishes it. -/
theorem KCov_of_named {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    {st : MTState}
    (hstep : ∀ s, KeyMem cur' s → KeyMem cur s ∨ s = st) (hQ : Q st)
    (htrip : ∀ s x o, Triple cur' s x o → Triple cur s x o) (h : KCov base cur rowp Q) :
    KCov base cur' rowp Q :=
  KCov_of_step (fun s hs => (hstep s hs).elim Or.inl (fun h' => Or.inr (h'.symm ▸ hQ))) htrip h

/-- The invariants depend on the relation only through its keys and its triples. -/
theorem KCov_iff {base cur cur' : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    (hk : ∀ s, KeyMem cur' s ↔ KeyMem cur s)
    (ht : ∀ s x o, Triple cur' s x o ↔ Triple cur s x o) (h : KCov base cur rowp Q) :
    KCov base cur' rowp Q :=
  KCov_mono (fun s hs => (hk s).mp hs) (fun s x o hs => (ht s x o).mp hs) h

/-! ## §2 The invariants through one body step -/

/-- A `touch`-and-write-back step adds exactly its own state to the key set (the `↔` form of
`OverlapKeySpecs.keyMem_touchBack`), and changes no triple. -/
theorem KCov_touchBack {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    {st : MTState} {off : Std.I64} {bs : MTSSet} {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (hQ : Q st) (hc : KCov base self rowp Q) : KCov base (tb bs) rowp Q :=
  KCov_of_named (fun s hs => (keyMem_touchBack self st off bs tb h bs s).mp hs) hQ
    (fun s x o => (touchBack_triple_idem self st off bs tb h s x o).mp) hc

/-- A `touch_state`-and-write-back step behaves the same way. -/
theorem KCov_touchState {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    {st : MTState} {bm : OffMap} {back : OffMap → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (hQ : Q st) (hc : KCov base self rowp Q) : KCov base (back bm) rowp Q :=
  KCov_of_named (fun s hs =>
      (AutomataBuilder.OverlapKeyLoopSpecs.keyMem_touchState self st bm back h bm s).mp hs) hQ
    (fun s x o => (touchState_triple_idem self st bm back h s x o).mp) hc

/-- `validate_mutual_overlaps_for` adds its own state to the key set and no triple. -/
theorem KCov_validate {base self : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    {st : MTState} {self' : TO}
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self')
    (hQ : Q st) (hc : KCov base self rowp Q) : KCov base self' rowp Q :=
  KCov_of_named (fun s hs => (keyMem_validate self st self' h s).mp hs) hQ
    (fun s x o ht =>
      (AutomataBuilder.OverlapInsertGoodSpecs.validate_triple_iff self st self' h s x o).mp ht) hc

/-- One `insert_direct_overlap` step keeps both invariants, provided its two states are `Q`. -/
theorem KCov_insert {base cur : TO} {rowp : MTState → Prop} {Q : MTState → Prop}
    {a b : MTState} {off : Std.I64} {r : Bool × TO}
    (hc : KCov base cur rowp Q) (ha : Q a) (hb : Q b)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap cur a b off = Result.ok r) :
    KCov base r.2 rowp Q := by
  obtain ⟨bm, hmt⟩ := hasTapeMutualExclusion_ok a b off
  have hstep : ∀ s, KeyMem r.2 s → KeyMem cur s ∨ s = a ∨ s = b := by
    intro s hs
    cases bm with
    | true => exact Or.inl ((keyMem_insertDirectOverlap_of_mutex cur a b off hmt r hr s).mp hs)
    | false => exact (keyMem_insertDirectOverlap_of_no_mutex cur a b off hmt r hr s).mp hs
  refine ⟨fun s hs => ?_, fun row hrow z k ht => ?_⟩
  · rcases hstep s hs with h' | h' | h'
    · exact hc.1 s h'
    · exact Or.inr (h'.symm ▸ ha)
    · exact Or.inr (h'.symm ▸ hb)
  rcases (AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs.insertDirect_triple_new
    cur a b off r hr row z k ht) with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc.2 row hrow z k h'
  · exact Or.inr hb
  · exact Or.inr ha


/-! ## §3 The snapshot loop -/

/-- **The snapshot loop keeps both invariants.**  Each iteration either writes its set back (adding
only the source state, which is `Q`) or inserts the pair `(source, member)`; the member is `Q` by the
list hypothesis. -/
theorem insertOverlapsForLoop3_kcov (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (scs1 : Std.U32) (sso : Std.I64) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l → (∀ z ∈ l, Q z) → Q ⟨i, scs⟩ →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
          scs1 oi sso = Result.ok r →
        KCov base self rowp Q → KCov base r.1 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQl hQsrc oi self r h hc
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hc
  | cons y tl ih =>
    intro iter hiter hQl hQsrc oi self r h hc
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter y tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    have hc1 : KCov base (tb bs) rowp Q := KCov_touchBack h1 hQsrc hc
    have hQtail : ∀ z ∈ tl, Q z := fun z hz => hQl z (List.mem_cons_of_mem _ hz)
    have hQy : Q y := hQl y List.mem_cons_self
    cases b with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      exact ih it1 hval hQtail hQsrc oi (tb bs) r h3 hc1
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h3
      obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨self1, iter2, tgt1, hme⟩ := v2
      have h4' : (if sso = 0#i64 then _ else _) = Result.ok (self1, iter2, tgt1, hme) := h4
      obtain ⟨hself1, hiter2, htgt1, hme_eq⟩ := body_parts (y := y) h4'
      have hc1' : KCov base self1 rowp Q := by rw [hself1]; exact hc1
      have hiter2' : iter2.val = tl := by rw [hiter2]; exact hval
      have h5' : (if hme = true then
          automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs off
            scs1 oi sso
          else do
            let (b1, self2) ← self1.insert_direct_overlap
              ({ tape_no := i, tape_cell_state := scs } : MTState) tgt1 sso
            let (bs1, touch_back1) ← self2.touch
              ({ tape_no := i, tape_cell_state := scs } : MTState) sso
            let b2 ←
              alloc.collections.btree.set.BTreeSet.contains
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
                automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd bs1 tgt1
            massert (b2 = true)
            let i1 ← -.off
            let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
              ({ tape_no := i, tape_cell_state := scs } : MTState) i1
            let self5 ← self4.validate_mutual_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            self5.validate_symmetric_overlaps_for
              ({ tape_no := i, tape_cell_state := scs } : MTState)
            automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
              off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
      by_cases hmeT : hme = true
      · rw [if_pos hmeT] at h5'
        exact ih iter2 hiter2' hQtail hQsrc oi self1 r h5' hc1'
      · rw [if_neg hmeT] at h5'
        obtain ⟨v4, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
        obtain ⟨b1, self2⟩ := v4
        obtain ⟨v5, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨bs1, tb1⟩ := v5
        obtain ⟨b2, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
        obtain ⟨i1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
        obtain ⟨v6, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
        obtain ⟨b3, self4⟩ := v6
        obtain ⟨self5, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
        obtain ⟨u', hvs, h19'⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
        have hc2 : KCov base self2 rowp Q :=
          KCov_insert hc1' hQsrc (by rw [htgt1]; exact hQy) h6
        have hc3 : KCov base (tb1 bs1) rowp Q := KCov_touchBack h8 hQsrc hc2
        have hc4 : KCov base self4 rowp Q :=
          KCov_insert hc3 (by rw [htgt1]; exact hQy) hQsrc h16
        have hc5 : KCov base self5 rowp Q := KCov_validate h18 hQsrc hc4
        exact ih iter2 hiter2' hQtail hQsrc ((oi || b1) || b3) self5 r h19' hc5

/-! ## §4 The offset loop -/

/-- **The offset loop.**  It hands `target`'s slot at every window offset to the snapshot loop of
§3; the slot's members are `Q` because `target`'s row was — exactly `KCov`'s second component. -/
theorem insertOverlapsForLoop0_some_kcov (i : Std.U16) (scs : Std.U32) (off : Std.I64)
    (tgt : MTState) (lo hi : Std.I64) (scs1 : Std.U32) (base : TO) (rowp : MTState → Prop)
    (Q : MTState → Prop) (hQsrc : Q ⟨i, scs⟩) (hQtgt : Q tgt) (htgt : rowp tgt)
    (hrow : ∀ z k, Triple base tgt z k → Q z) :
    ∀ (l : List Std.I64), ∀ (iter : IVi), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
          (some lo) (some hi) scs1 oi = Result.ok r →
        KCov base self rowp Q → KCov base r.1 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h hc
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1,
      GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, oi) := (Result.ok_injective h).symm
    exact hc
  | cons x tl ih =>
    intro iter hiter oi self r h hc
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso, hss, hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    split at hr1
    · next hlt => exact ih it1 hval oi self r hr1 hc
    · next hlt =>
      split at hr1
      · next hgt => exact ih it1 hval oi self r hr1 hc
      · next hgt =>
        obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
        obtain ⟨bs, tb⟩ := v1
        obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨bs1, tb1⟩ := v2
        obtain ⟨i1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
        obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨prev, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨iter2, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
        obtain ⟨self2, oi1⟩ := v3
        -- the snapshot's content: `iter2.val = bs1.elems`
        have hi1 : i1 = ({ elems := bs1.elems } : alloc.collections.btree.set.Iter MTState) :=
          (Result.ok_injective (h5 : alloc.collections.btree.set.BTreeSet.iter
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone bs1 = Result.ok i1)).symm
        have hm : m = ({ iter := ({ elems := bs1.elems } :
            alloc.collections.btree.set.Iter MTState), f :=
            (() : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1) } :
            core.iter.adapters.map.Map _ _) := by
          rw [← hi1]
          exact (Result.ok_injective (h7 : core.iter.traits.iterator.Iterator.map.default
            (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT MTState)
            C1Inst i1 () = Result.ok m)).symm
        have hprev : prev.val = bs1.elems := by
          rw [hm] at h9
          exact snapshot_collect bs1 () prev h9
        have hiter2val : iter2.val = bs1.elems := by
          rw [show iter2 = prev from (Result.ok_injective (h11 :
            alloc.vec.IntoIteratorVec.into_iter prev = Result.ok iter2)).symm]
          exact hprev
        have hCto : KCov base (tb1 bs1) rowp Q :=
          KCov_touchBack h3 hQtgt (KCov_touchBack h1 hQsrc hc)
        -- the slot's members are `Q`: they were `target`'s row
        have hQl : ∀ z ∈ iter2.val, Q z := by
          intro z hz
          have hz1 : z ∈ bs1.elems := by rw [← hiter2val]; exact hz
          have ht1 : Triple (tb1 bs1) tgt z x :=
            (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_self_iff
              (tb bs) tgt x bs1 tb1 h3 bs1 z).mpr hz1
          rcases hCto.2 tgt htgt z x ht1 with h' | h'
          · exact hrow z x h'
          · exact h'
        have hC2 : KCov base self2 rowp Q :=
          insertOverlapsForLoop3_kcov i scs off scs1 sso base rowp Q iter2.val iter2 rfl hQl hQsrc
            oi (tb1 bs1) (self2, oi1) h13 hCto
        exact ih it1 hval oi1 self2 r h14 hC2


/-! ## §5 `insert_overlaps_for` and `propagate_overlap` -/

/-- **The function level, for an abstract `Q`.**  `hrow` is what a caller has to know about the row
`tgt` of the *input*; the rest is bookkeeping (two `touch_state`s, the offset loop, the direct
insert of the non-mutex branch, two validations). -/
theorem insertOverlapsFor_kcov_gen (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQsrc : Q src) (hQtgt : Q tgt) (htgt : rowp tgt)
    (hrow : ∀ z k, Triple base tgt z k → Q z)
    (hc : KCov base self rowp Q)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r) :
    KCov base r.2 rowp Q := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨k, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨mp, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨toset, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨itr, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨v3, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  obtain ⟨self2, oi⟩ := v3
  obtain ⟨b, h15, h16⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h14
  obtain ⟨v4, h17, h18⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h16
  obtain ⟨self3, oi1⟩ := v4
  obtain ⟨self4, h19, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h18
  obtain ⟨u, h21, h22⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h20
  obtain ⟨⟨rfl, rfl⟩⟩ : ((oi1, self4) : Bool × TO) = r := Result.ok_injective h22
  have hc2 : KCov base (tsb1 bm1) rowp Q := KCov_touchState h3 hQtgt (KCov_touchState h1 hQsrc hc)
  -- the loop's own source state `⟨tape_no, tape_cell_state⟩` is `src`
  have hQsrc' : Q (⟨src.tape_no, src.tape_cell_state⟩ : MTState) := hQsrc
  have hc3 : KCov base self2 rowp Q :=
    insertOverlapsForLoop0_some_kcov src.tape_no src.tape_cell_state off tgt mn mx
      src.tape_cell_state base rowp Q hQsrc' hQtgt htgt hrow itr.val itr rfl false (tsb1 bm1)
      (self2, oi) h13 hc2
  have hc4 : KCov base self3 rowp Q := by
    split at h17
    · next hb =>
      obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact hc3
    · next hb =>
      obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      exact KCov_validate h25 hQsrc (KCov_insert hc3 hQsrc hQtgt h23)
  exact KCov_validate h19 hQsrc hc4

/-- **`insert_overlaps_for`'s new keys.**  A key of the output is a key of the input, `source`,
`target`, or an entry of the *input's* `target` row. -/
theorem insertOverlapsFor_keyMem (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (s : MTState) (hs : KeyMem r.2 s) :
    KeyMem self s ∨ s = src ∨ s = tgt ∨ ∃ k : Std.I64, Triple self tgt s k := by
  have hgen := (insertOverlapsFor_kcov_gen self src tgt off mn mx r self
    (fun u => u = tgt)
    (Allowed self src tgt) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (fun z k hz => Or.inr (Or.inr ⟨k, hz⟩))
    ⟨fun s hs => Or.inl hs, (fun row hrow z k hz => Or.inl hz)⟩ h).1 s hs
  rcases hgen with h' | h'
  · exact Or.inl h'
  · unfold Allowed at h'
    rcases h' with h' | h' | ⟨k, h'⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr ⟨k, h'⟩))

/-- **`propagate_overlap` for an abstract `Q` and a fixed base** (the form the round's loops need:
each loop feeds the next iteration's map in, so the invariant is relative to the round's input). -/
theorem propagate_overlap_kcov_gen (self : TO) (src tgt : MTState) (off lo hi : Std.I64)
    (r : Bool × TO) (base : TO) (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQsrc : Q src) (hQtgt : Q tgt) (hsrc : rowp src) (htgt : rowp tgt)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z)
    (hc : KCov base self rowp Q)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r) :
    KCov base r.2 rowp Q := by
  unfold automata.tape_overlaps.TapeOverlaps.propagate_overlap at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨su, self1⟩ := v1
  obtain ⟨self2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨u1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨i, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨v3, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  obtain ⟨tu, self3⟩ := v3
  obtain ⟨self4, h11, h12⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
  obtain ⟨u2, h13, h14⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h12
  have hr : r.2 = self4 := by
    split at h14
    · exact (congrArg Prod.snd (Result.ok_injective h14)).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14)).symm
  -- the first call walks `target`'s row, the second `source`'s
  have hC1 : KCov base self1 rowp Q :=
    insertOverlapsFor_kcov_gen self src tgt off lo hi (su, self1) base rowp Q hQsrc hQtgt htgt
      (hrow tgt htgt) hc h1
  have hC2 : KCov base self2 rowp Q := KCov_validate h3 hQsrc hC1
  have hC3 : KCov base self3 rowp Q :=
    insertOverlapsFor_kcov_gen self2 tgt src i lo hi (tu, self3) base rowp Q hQtgt hQsrc hsrc
      (hrow src hsrc) hC2 h9
  have hC4 : KCov base self4 rowp Q := KCov_validate h11 hQsrc hC3
  rw [hr]
  exact hC4

/-- **`propagate_overlap`'s new keys**: the two endpoints, or an entry of *either* input row. -/
theorem propagate_overlap_keyMem (self : TO) (src tgt : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r)
    (s : MTState) (hs : KeyMem r.2 s) :
    KeyMem self s ∨ s = src ∨ s = tgt ∨
      (∃ k : Std.I64, Triple self src s k) ∨ ∃ k : Std.I64, Triple self tgt s k := by
  have hgen := (propagate_overlap_kcov_gen self src tgt off lo hi r self (R2 src tgt)
    (Allowed2 self src tgt) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr rfl) (Or.inl rfl)
    (fun u hu z k hz => by
      rcases hu with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨k, hz⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨k, hz⟩)))
    ⟨fun s hs => Or.inl hs, (fun row hrow z k hz => Or.inl hz)⟩ h).1 s hs
  rcases hgen with h' | h'
  · exact Or.inl h'
  · unfold Allowed2 at h'
    rcases h' with h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · obtain ⟨k, hk⟩ := h'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk⟩)))
    · obtain ⟨k, hk⟩ := h'
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk⟩)))


/-! ## §6 The round's insertion phase

The three loops of `TapeOverlapsTripleSourceRoundSpecs` §1–§3, with `Cov` replaced by `KCov`.  Every
step's `Q` obligations are unchanged (each `propagate_overlap` runs from a term's input state to the
state its product writes, both of which are `RoundState` states), and the row component is the same
`RowCov`, so the proofs are the triple level's verbatim. -/

/-- **The term loop.**  Each iteration is one `propagate_overlap` from the term's input state to the
state the product writes, both of which are `Q`. -/
theorem transitionLoop0Loop0Loop0_kcov (self : MTB) (output_state : MTState) (base : TO)
    (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQout : Q output_state) (hout : rowp output_state)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      (∀ t ∈ l, Q (termState t)) → (∀ t ∈ l, rowp (termState t)) →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        KCov base overlaps rowp Q → KCov base r.2.1 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hrem hQt hrt ou overlaps r h hc
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact hc
  | cons xh rest ih =>
    intro iter hrem hQt hrt ou overlaps r h hc
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter xh rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have h1' : termState xh = inp := by
      simp only [automata.terms_multitape.MultiTapeState.new, Result.ok.injEq] at h1
      exact h1
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hC1 : KCov base ov1 rowp Q :=
      propagate_overlap_kcov_gen overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) base rowp Q
        (by rw [← h1']; exact hQt xh List.mem_cons_self) hQout
        (by rw [← h1']; exact hrt xh List.mem_cons_self) hout hrow hc h5
    exact ih it' hrem' (fun t ht => hQt t (List.mem_cons_of_mem _ ht))
      (fun t ht => hrt t (List.mem_cons_of_mem _ ht)) (ou || b) ov1 r h6 hC1

/-- **The per-product loop.**  The product's terms are walked by §1, and the `if overlaps_updated`
branch only grows `new_relevant_input_products`. -/
theorem transitionLoop0Loop0_kcov (ismap : ProdMap) (output_state : MTState) (base : TO)
    (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQout : Q output_state) (hout : rowp output_state)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List MTP), ∀ (iter : BTSIterP), iter.elems = l →
      (∀ p ∈ l, ∀ t ∈ p._terms.val, Q (termState t)) →
      (∀ p ∈ l, ∀ t ∈ p._terms.val, rowp (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        KCov base overlaps rowp Q → KCov base r.2.2 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQt hrt self nr overlaps r h hc
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact hc
  | cons x rest ih =>
    intro iter hiter hQt hrt self nr overlaps r h hc
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x rest hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, ov1, ou⟩ := v4
    have hit2 : it2 = { slice := x._terms.deref, i := 0#usize } :=
      Result.ok_injective (by rw [← h2]; exact AutomataBuilder.CompileTapesCombos.slice_iter_eq _)
    have hC1 : KCov base ov1 rowp Q :=
      transitionLoop0Loop0Loop0_kcov self output_state base rowp Q hQout hout hrow
        x._terms.val it2 (by
          rw [hit2]
          exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
            (AutomataBuilder.CompileTapesCombos.deref_val _))
        (fun t ht => hQt x List.mem_cons_self t ht)
        (fun t ht => hrt x List.mem_cons_self t ht)
        false overlaps (self1, ov1, ou) h4 hc
    have h5' : (if ou = true then
        (do
          let o1 ← alloc.collections.btree.map.BTreeMap.get
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone
            (core.borrow.Borrow.Blanket automata.terms_multitape.MultiTapeState)
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
            automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd ismap output_state
          let o2 ← core.option.OptionShared0T.cloned
            (core.clone.CloneallocvecVec
              automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone) o1
          let affected_products ← core.option.Option.unwrap_or_default
            (alloc.vec.Vec.Insts.CoreDefaultDefault automata.terms_multitape.MultiTapeProduct) o2
          let iter3 ← core.slice.Slice.iter affected_products.deref
          let new_relevant_input_products1 ←
            automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop1
              iter3 nr
          automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            it1 self1 ismap new_relevant_input_products1 ov1 output_state)
        else automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
          it1 self1 ismap nr ov1 output_state) = Result.ok r := h5
    split at h5'
    · next hb =>
      obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      exact ih it1 helems (fun p hp t ht => hQt p (List.mem_cons_of_mem _ hp) t ht)
        (fun p hp t ht => hrt p (List.mem_cons_of_mem _ hp) t ht) self1 nr1 ov1 r h15 hC1
    · exact ih it1 helems (fun p hp t ht => hQt p (List.mem_cons_of_mem _ hp) t ht)
        (fun p hp t ht => hrt p (List.mem_cons_of_mem _ hp) t ht) self1 nr ov1 r h5' hC1

/-- **The `states_written` loop.**  It walks the map's entries, handing each
`(output_state, writing_products)` pair to §2. -/
theorem transitionLoop0_kcov (ismap : ProdMap) (base : TO) (rowp : MTState → Prop)
    (Q : MTState → Prop)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      (∀ e ∈ l, Q e.1) → (∀ e ∈ l, rowp e.1) →
      (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val, Q (termState t)) →
      (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val, rowp (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        KCov base overlaps rowp Q → KCov base r.2 rowp Q := by
  intro l
  induction l with
  | nil =>
    intro iter hiter hQe hre hQt hrt self nr overlaps r h hc
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (MTState × BSSet)) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (nr, overlaps) := (Result.ok_injective h).symm
    exact hc
  | cons kv rest ih =>
    intro iter hiter hQe hre hQt hrt self nr overlaps r h hc
    obtain ⟨st, ps⟩ := kv
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : BMAPIter) = Result.ok (some (st, ps), { entries := rest }) := by
      rw [show iter = ({ entries := ((st, ps) :: rest) } : BMAPIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨it2, h2, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨v4, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
    obtain ⟨self1, nr1, ov1⟩ := v4
    have hit2 : it2 = ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) :=
      (Result.ok_injective (show Result.ok ({ elems := ps.elems } :
        alloc.collections.btree.set.Iter MTP) = Result.ok it2 from h2)).symm
    have hC1 : KCov base ov1 rowp Q :=
      transitionLoop0Loop0_kcov ismap st base rowp Q (hQe (st, ps) List.mem_cons_self)
        (hre (st, ps) List.mem_cons_self) hrow ps.elems it2 (by rw [hit2])
        (fun p hp t ht => hQt (st, ps) List.mem_cons_self p hp t ht)
        (fun p hp t ht => hrt (st, ps) List.mem_cons_self p hp t ht)
        self nr overlaps (self1, nr1, ov1) h4 hc
    exact ih { entries := rest } rfl (fun e he => hQe e (List.mem_cons_of_mem _ he))
      (fun e he => hre e (List.mem_cons_of_mem _ he))
      (fun e he p hp t ht => hQt e (List.mem_cons_of_mem _ he) p hp t ht)
      (fun e he p hp t ht => hrt e (List.mem_cons_of_mem _ he) p hp t ht)
      self1 nr1 ov1 r h5 hC1

/-- **The insertion phase, instantiated**: the round's three loops keep `KCov` for the round's own
state set `RoundState l` and allowed set `AllowedRound overlaps l`. -/
theorem transitionLoop0_kcov_self (ismap : ProdMap) (l : List (MTState × BSSet))
    (iter : BMAPIter) (hiter : iter.entries = l) (self : MTB) (nr : BSSet) (overlaps : TO)
    (r : BSSet × TO)
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
        nr overlaps = Result.ok r) :
    KCov overlaps r.2 (RoundState l) (AllowedRound overlaps l) :=
  transitionLoop0_kcov ismap overlaps (RoundState l) (AllowedRound overlaps l)
    (fun u hu z k hz => Or.inr ⟨u, hu, k, hz⟩) l iter hiter
    (fun e he => Or.inl (Or.inl ⟨e, he, rfl⟩))
    (fun e he => Or.inl ⟨e, he, rfl⟩)
    (fun e he p hp t ht => Or.inl (Or.inr ⟨e, he, p, hp, t, ht, rfl⟩))
    (fun e he p hp t ht => Or.inr ⟨e, he, p, hp, t, ht, rfl⟩)
    self nr overlaps r h ⟨fun s hs => Or.inl hs, fun row hrow z k hz => Or.inl hz⟩

/-- **The insertion phase's new keys** — the `KeyMem` twin of
`TapeOverlapsTripleSourceRoundSpecs.transitionLoop0_source`: a key of `transition_overlaps_loop0`'s
output is a key of its input, or a state the round may create (a state it writes, a term's input
state, or an entry of one of those states' rows in the input). -/
theorem transitionLoop0_keyMem (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ (s : MTState), KeyMem r.2 s → KeyMem overlaps s ∨ AllowedRound overlaps l s := by
  intro l iter hiter self nr overlaps r h s hs
  exact (transitionLoop0_kcov_self ismap l iter hiter self nr overlaps r h).1 s hs

/-! ## §7 The `hkeys` statement at a relation -/

/-- **Every key of the relation is a write of the table `pw`** — the shape of `hkeys`
(`SameWritesEndpointCombosSpecs`), at the key list rather than at `entries`. -/
def KeysCovered (pw : PWMap) (r : TO) : Prop :=
  ∀ s, KeyMem r s → lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state

/-- `KeysCovered` at the binding list is the `entries` form `hkeys` is written in. -/
theorem keysCovered_entries {pw : PWMap} {r : TO} {es : List (MTState × OffMap)}
    (he : r.overlaps.entries = es) (h : KeysCovered pw r) :
    ∀ e ∈ es, lookupBy eqU16 e.1.tape_no pw.entries = some e.1.tape_cell_state := by
  intro e he'
  have hmem : e.1 ∈ keysOf es := List.mem_map.mpr ⟨e, he', rfl⟩
  exact h e.1 (by
    show KeysMem r.overlaps.entries e.1
    rw [he]
    exact (AutomataBuilder.WhitelistContentSpecs.keysMem_iff_mem es e.1).mpr hmem)

/-- **`KeysCovered` is preserved by the insertion phase**, provided every state the round may create
is covered: `transitionLoop0_keyMem` is the key-set inclusion that makes it true. -/
theorem keysCovered_of_insertionPhase (pw : PWMap) (ismap : ProdMap)
    (l : List (MTState × BSSet)) (iter : BMAPIter) (hiter : iter.entries = l)
    (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO)
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
        nr overlaps = Result.ok r)
    (hin : KeysCovered pw overlaps)
    (hQ : ∀ s, AllowedRound overlaps l s →
      lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state) :
    KeysCovered pw r.2 := by
  intro s hs
  rcases transitionLoop0_keyMem ismap l iter hiter self nr overlaps r h s hs with h' | h'
  · exact hin s h'
  · exact hQ s h'


/-! ## §8 The seed: `declare_initial_group_overlaps` declares only void states

The relation `compile_tapes` is handed starts as `MultiTapeBuilder::from_parts`'s
`declare_initial_group_overlaps void_overlap_states`, whose `void_overlap_states` are
`(tape_no, VOID_STATE)` pairs (`from_parts`' closure is `MultiTapeState::new t VOID_STATE`) and whose
insertions are `insert_direct_overlap` between those and further void states
(`_declare_overlaps_for_state_loop1` builds `MultiTapeState::new tape_no VOID_STATE` itself).  So the
seed's key set is contained in the void states, and `KeysCovered` at the seed follows from "`pw`
covers `(t, VOID_STATE)` for every tape `t`".

The module stops at the *per-offset* statement (`…_loop0_loop0`): the outer loop of
`declare_initial_group_overlaps` iterates a `RangeInclusive<I64>`, for which the tree has no
`next`-equation yet (nothing in the tree reasons about a signed range loop), so the offset loop
itself is the next session's leaf. -/

/-- The states the seed can declare: `(tape_no, VOID_STATE)` for one of the builder's tape numbers. -/
def VoidIn (tns : List Std.U16) (s : MTState) : Prop :=
  ∃ t ∈ tns, s = (⟨t, automata.rule_generator.VOID_STATE⟩ : MTState)

/-- **`insert_direct_overlap`'s new keys** (the three-way form of the leaves' `↔` lemmas). -/
theorem keyMem_insertDirectOverlap_new {self : TO} {src tgt : MTState} {off : Std.I64}
    {r : Bool × TO}
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) (s : MTState) :
    KeyMem r.2 s → KeyMem self s ∨ s = src ∨ s = tgt := by
  obtain ⟨b, hmt⟩ := hasTapeMutualExclusion_ok src tgt off
  cases b with
  | true =>
    exact fun hs =>
      Or.inl ((keyMem_insertDirectOverlap_of_mutex self src tgt off hmt r hr s).mp hs)
  | false => exact fun hs => (keyMem_insertDirectOverlap_of_no_mutex self src tgt off hmt r hr s).mp hs

/-- **`_declare_overlaps_for_state_loop0`**: the keys are the input's, the declared state's, or one
of the overlap states'. -/
theorem declareOverlapsLoop0_keyMem (tns : List Std.U16) :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      (∀ z ∈ l, VoidIn tns z) →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        VoidIn tns state →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop0
            iter initial state offset = Result.ok overlaps →
        ∀ s, KeyMem overlaps s → KeyMem initial s ∨ VoidIn tns s := by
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
    · rcases keyMem_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (h''.symm ▸ hst)
      · exact Or.inr (h''.symm ▸ hzl y List.mem_cons_self)
    · exact Or.inr h'

/-- **`_declare_overlaps_for_state_loop1`**: the same, with `⟨tape_no, VOID_STATE⟩` as the only
state it introduces (the branch that skips `offset = 0` on the state's own tape introduces
nothing). -/
theorem declareOverlapsLoop1_keyMem (tns : List Std.U16) :
    ∀ (l : List Std.U16), ∀ (iter : core.slice.iter.Iter Std.U16),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (initial overlaps : TO) (state : MTState) (offset : Std.I64),
        VoidIn tns state → (∀ t ∈ l, t ∈ tns) →
        automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state_loop1
            iter initial state offset = Result.ok overlaps →
        ∀ s, KeyMem overlaps s → KeyMem initial s ∨ VoidIn tns s := by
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
        · rcases keyMem_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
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
      · rcases keyMem_insertDirectOverlap_new h1 s h' with h'' | h'' | h''
        · exact Or.inl h''
        · exact Or.inr (h''.symm ▸ hst)
        · exact Or.inr ⟨x, hts x List.mem_cons_self, h''⟩
      · exact Or.inr h'

/-- **`_declare_overlaps_for_state`**: the two loops of §8.1–§8.2 composed. -/
theorem declareOverlapsForState_keyMem {tns : List Std.U16}
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (tape_nos : Slice Std.U16) (initial overlaps : TO) (state : MTState) (offset : Std.I64)
    (hst : VoidIn tns state) (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (hts : ∀ t ∈ tape_nos.val, t ∈ tns)
    (h : automata.multi_tape_builder.MultiTapeBuilder._declare_overlaps_for_state
        initial tape_nos state overlap_states offset = Result.ok overlaps) :
    ∀ s, KeyMem overlaps s → KeyMem initial s ∨ VoidIn tns s := by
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
  have hloop0 : ∀ s, KeyMem ov1 s → KeyMem initial s ∨ VoidIn tns s := by
    rw [hiter] at h3
    exact declareOverlapsLoop0_keyMem tns overlap_states.elems _ rfl hos initial ov1 state offset
      hst h3
  intro s hs
  rcases declareOverlapsLoop1_keyMem tns tape_nos.val iter1 hrem ov1 overlaps state offset hst
    hts h6 s hs with h' | h'
  · exact hloop0 s h'
  · exact Or.inr h'

/-- **`declare_initial_group_overlaps_loop0_loop0`** (one offset): every key it declares is a key of
the relation it started from, or a void state. -/
theorem declareInitialLoop0Loop0_keyMem (tns : List Std.U16) :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      (∀ z ∈ l, VoidIn tns z) →
      ∀ (seed overlaps : TO)
        (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
        (tape_nos : alloc.vec.Vec Std.U16) (offset : Std.I64),
        (∀ z ∈ overlap_states.elems, VoidIn tns z) →
        (∀ t ∈ tape_nos.val, t ∈ tns) →
        automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0
            iter seed overlap_states tape_nos offset = Result.ok overlaps →
        ∀ s, KeyMem overlaps s → KeyMem seed s ∨ VoidIn tns s := by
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
    have hinv : ∀ s, KeyMem seed1 s → KeyMem seed s ∨ VoidIn tns s :=
      declareOverlapsForState_keyMem overlap_states (alloc.vec.Vec.deref tape_nos) seed seed1 y offset
        (hzl y List.mem_cons_self) hos
        (by rw [AutomataBuilder.CompileTapesCombos.deref_val]; exact hts) h1'
    rcases ih it1 helems (fun z hz => hzl z (List.mem_cons_of_mem _ hz)) seed1 overlaps
      overlap_states tape_nos offset hos hts h2 s hs with h' | h'
    · exact hinv s h'
    · exact Or.inr h'

/-- **`KeysCovered` at the seed**: if `pw` covers the void states of the builder's tapes, it covers
every key `declare_initial_group_overlaps_loop0_loop0` declares. -/
theorem keysCovered_voidIn {pw : PWMap} {tns : List Std.U16}
    (hv : ∀ t ∈ tns, lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE)
    {s : MTState} (h : VoidIn tns s) :
    lookupBy eqU16 s.tape_no pw.entries = some s.tape_cell_state := by
  obtain ⟨t, ht, rfl⟩ := h
  exact hv t ht

/-- **The seed's `KeysCovered`**, from the per-offset key statement of §8.4. -/
theorem keysCovered_of_declareInitialLoop0Loop0 (pw : PWMap) (tns : List Std.U16)
    (hv : ∀ t ∈ tns, lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE)
    (l : List MTState) (iter : alloc.collections.btree.set.Iter MTState) (hiter : iter.elems = l)
    (hzl : ∀ z ∈ l, VoidIn tns z)
    (seed overlaps : TO)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (tape_nos : alloc.vec.Vec Std.U16) (offset : Std.I64)
    (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (hts : ∀ t ∈ tape_nos.val, t ∈ tns)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0_loop0
        iter seed overlap_states tape_nos offset = Result.ok overlaps)
    (hin : KeysCovered pw seed) :
    KeysCovered pw overlaps := by
  intro s hs
  rcases declareInitialLoop0Loop0_keyMem tns l iter hiter hzl seed overlaps overlap_states tape_nos
    offset hos hts h s hs with h' | h'
  · exact hin s h'
  · exact keysCovered_voidIn hv h'

/-! ## §9 The offset loop: `declare_initial_group_overlaps`

The seed's outer loop iterates a `RangeInclusive<I64>`.  §1–§8 stopped at the per-offset statement
because the tree had no `next`-equation for a *signed* range; `RangeI64Specs` supplies the three
cases of `next` and the measure `OffsetsLeft` (the number of offsets still to come), and the loop is
then an induction on that measure:

    next = none                     ⇒ the loop answers `to`, so the keys are the input's
    start < end   (yields start)    ⇒ the body is §8.4's per-offset statement, and `OffsetsLeft`
                                      decreases (`offsetsLeft_some`)
    start = end   (yields start)    ⇒ the same, with `offsetsLeft_last`

`declareInitial_keyMem` then peels the function's three binds (`CloneVec.clone` — the identity on
`U16`, `RangeInclusive::new`, the loop) and `keysCovered_of_declareInitial` is the seed's `hkeys`
given "`pw` covers `(t, VOID_STATE)` for every tape of the builder". -/

/-- **`declare_initial_group_overlaps_loop0`**: every key the offset loop declares is the input's or
a void state. -/
theorem declareInitialLoop0_keyMem (tns : List Std.U16) :
    ∀ (n : Nat) (iter : core.ops.range.RangeInclusive Std.I64) (seed overlaps : TO)
      (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
      (tape_nos : alloc.vec.Vec Std.U16),
      OffsetsLeft iter = n →
      (∀ z ∈ overlap_states.elems, VoidIn tns z) →
      (∀ t ∈ tape_nos.val, t ∈ tns) →
      automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps_loop0
          iter seed overlap_states tape_nos = Result.ok overlaps →
      ∀ s, KeyMem overlaps s → KeyMem seed s ∨ VoidIn tns s := by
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
        have hloop0 : ∀ s, KeyMem to1 s → KeyMem seed s ∨ VoidIn tns s :=
          declareInitialLoop0Loop0_keyMem tns os.elems iter2 hiter2 hos seed to1 os tn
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
        have hloop0 : ∀ s, KeyMem to1 s → KeyMem seed s ∨ VoidIn tns s :=
          declareInitialLoop0Loop0_keyMem tns os.elems iter2 hiter2 hos seed to1 os tn
            iter.start hos hts h3
        have hdec : OffsetsLeft ⟨iter.start, iter.«end», true⟩ < n := by
          rw [← hk]
          exact offsetsLeft_last iter hcond hlt
        rcases ih (OffsetsLeft ⟨iter.start, iter.«end», true⟩) hdec ⟨iter.start, iter.«end», true⟩
          to1 overlaps os tn rfl hos hts h4 s hs with h' | h'
        · exact hloop0 s h'
        · exact Or.inr h'

/-- **`declare_initial_group_overlaps`**: the seed relation's keys are the builder's initial
relation's keys or void states. -/
theorem declareInitial_keyMem {tns : List Std.U16}
    (self self1 : automata.multi_tape_builder.MultiTapeBuilder)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (hts : ∀ t ∈ self.tape_nos.val, t ∈ tns)
    (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1) :
    ∀ s, KeyMem self1.initial_overlaps s → KeyMem self.initial_overlaps s ∨ VoidIn tns s := by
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
  exact declareInitialLoop0_keyMem tns (OffsetsLeft iter) iter self.initial_overlaps to'
    overlap_states tn' rfl hos (by rw [htn]; exact hts) h5 s hs

/-- **The seed's keys are covered**: `KeysCovered` travels across `declare_initial_group_overlaps`
once `pw` covers the builder's void states. -/
theorem keysCovered_of_declareInitial (pw : AutomataBuilder.OverlapKeySourceSpecs.PWMap)
    {tns : List Std.U16}
    (hv : ∀ t ∈ tns, lookupBy eqU16 t pw.entries = some automata.rule_generator.VOID_STATE)
    (self self1 : automata.multi_tape_builder.MultiTapeBuilder)
    (overlap_states : alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global)
    (hts : ∀ t ∈ self.tape_nos.val, t ∈ tns)
    (hos : ∀ z ∈ overlap_states.elems, VoidIn tns z)
    (h : automata.multi_tape_builder.MultiTapeBuilder.declare_initial_group_overlaps
        self overlap_states = Result.ok self1)
    (hin : KeysCovered pw self.initial_overlaps) :
    KeysCovered pw self1.initial_overlaps := by
  intro s hs
  rcases declareInitial_keyMem self self1 overlap_states hts hos h s hs with h' | h'
  · exact hin s h'
  · exact keysCovered_voidIn hv h'

end AutomataBuilder.OverlapKeySourceSpecs
