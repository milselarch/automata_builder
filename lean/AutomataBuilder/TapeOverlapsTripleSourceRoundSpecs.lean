/-
The **sources** the round's insertion phase can create (`transition_overlaps_loop0`).

`TapeOverlapsTripleSourceLoopSpecs` did `insert_overlaps_for` / `propagate_overlap`; this module
carries the same invariants through the round's three nested loops, which is the statement
`OffZeroAccNewPairsInsSpecs.NewPairsIns` needs before it can be cased:

> a triple of `transition_overlaps_loop0`'s output whose source (resp. target, resp. occurrence) is
> absent from the round's input is **a state the round writes** (a `states_written` key or a term's
> input state) **or an entry of one of those states' rows in the round's input**.

| lemma | content |
|---|---|
| `RoundState` / `AllowedRound` | the round's state set (map keys and `termState`s) and the source set built from it (the two endpoints, or an entry of their rows in the input) |
| `transitionLoop0Loop0Loop0_cov` (§1) | the term loop — one `propagate_overlap` per term (`Cov base overlaps rowp Q` carried) |
| `transitionLoop0Loop0_cov` (§2) | the per-product loop (its `if overlaps_updated` branch only touches the product set, not the relation) |
| `transitionLoop0_cov` (§3) | the `states_written` loop |
| `transitionLoop0_cov_self` (§3) | the three invariants instantiated at the round's own state set (`RoundState`/`AllowedRound`) |
| `transitionLoop0_source` / `transitionLoop0_target` (§3) | **the answer**, in both directions: a triple of the output is an old triple, or its **source** / its **target** is a state the round may create |
| `transitionLoop0_stateMem` (§3) | the state-occurrence form (`NewPairsIns`'s shape): a state occurring in the output occurred in the input, or is one the round may create |

The invariants are `Cov`/`RowCov`/`TgtCov` of `TapeOverlapsTripleSourceLoopSpecs` (`rowp` = the
states whose rows a call walks, `Q` = the states it may create): the row component is what turns
"the next term reads `output_state`'s row" into "its members are `Q`", and `AllowedRound`'s second
disjunct is exactly `Q`'s row-entry case, so the whole chain instantiates at the end with
`rowp = RoundState` and `Q = AllowedRound` (`transitionLoop0_cov_self`).  The `TgtCov` component is
what makes `transitionLoop0_target` — and hence the class split in
`OffZeroAccNewPairsInsCasesSpecs` — available in the target direction.
-/
import AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs
import AutomataBuilder.TapeOverlapsTripleRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.OffZeroAccSpecs (StateMem)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.TapeOverlapsTripleSourceLoopSpecs
  (Cov Cov2 RowCov TgtCov propagate_overlap_cov_gen)

namespace AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BTSIterP := alloc.collections.btree.set.Iter MTP
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet

/-! ## §0 The round's state set -/

/-- The states the round's insertion phase walks: the `states_written` keys (the states a product
writes) and the `termState`s of every product's terms (the states their inputs sit at). -/
def RoundState (l : List (MTState × BSSet)) (s : MTState) : Prop :=
  (∃ e ∈ l, e.1 = s) ∨
    ∃ e ∈ l, ∃ p ∈ e.2.elems, ∃ t ∈ p._terms.val, termState t = s

/-- The sources the insertion phase may create: the round's states, or an entry of one of their
rows in the relation the phase started from. -/
def AllowedRound (base : TO) (l : List (MTState × BSSet)) (s : MTState) : Prop :=
  RoundState l s ∨ ∃ u, RoundState l u ∧ ∃ k : Std.I64, Triple base u s k

/-! ## §1 The term loop -/

/-- **The term loop** keeps the invariants: each iteration is one `propagate_overlap` from the
term's input state to the state the product writes, both of which are `Q`. -/
theorem transitionLoop0Loop0Loop0_cov (self : MTB) (output_state : MTState) (base : TO)
    (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQout : Q output_state) (hout : rowp output_state)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      (∀ t ∈ l, Q (termState t)) → (∀ t ∈ l, rowp (termState t)) →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        Cov base overlaps rowp Q → Cov base r.2.1 rowp Q := by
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
    have hC1 : Cov base ov1 rowp Q :=
      propagate_overlap_cov_gen overlaps inp output_state toff self.leftmost_extent
        self.rightmost_extent (b, ov1) base rowp Q
        (by rw [← h1']; exact hQt xh List.mem_cons_self) hQout
        (by rw [← h1']; exact hrt xh List.mem_cons_self) hout hrow hc h5
    exact ih it' hrem' (fun t ht => hQt t (List.mem_cons_of_mem _ ht))
      (fun t ht => hrt t (List.mem_cons_of_mem _ ht)) (ou || b) ov1 r h6 hC1

/-! ## §2 The per-product loop -/

/-- **The per-product loop** keeps the invariants: the product's terms are walked by §1, and the
`if overlaps_updated` branch only grows `new_relevant_input_products`. -/
theorem transitionLoop0Loop0_cov (ismap : ProdMap) (output_state : MTState) (base : TO)
    (rowp : MTState → Prop) (Q : MTState → Prop)
    (hQout : Q output_state) (hout : rowp output_state)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List MTP), ∀ (iter : BTSIterP), iter.elems = l →
      (∀ p ∈ l, ∀ t ∈ p._terms.val, Q (termState t)) →
      (∀ p ∈ l, ∀ t ∈ p._terms.val, rowp (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        Cov base overlaps rowp Q → Cov base r.2.2 rowp Q := by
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
    have hC1 : Cov base ov1 rowp Q :=
      transitionLoop0Loop0Loop0_cov self output_state base rowp Q hQout hout hrow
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

/-! ## §3 The `states_written` loop, and the answer -/

/-- **The `states_written` loop** keeps the invariants: it walks the map's entries, handing each
`(output_state, writing_products)` pair to §2. -/
theorem transitionLoop0_cov (ismap : ProdMap) (base : TO) (rowp : MTState → Prop)
    (Q : MTState → Prop)
    (hrow : ∀ u, rowp u → ∀ z k, Triple base u z k → Q z) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      (∀ e ∈ l, Q e.1) → (∀ e ∈ l, rowp e.1) →
      (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val, Q (termState t)) →
      (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val, rowp (termState t)) →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        Cov base overlaps rowp Q → Cov base r.2 rowp Q := by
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
    have hC1 : Cov base ov1 rowp Q :=
      transitionLoop0Loop0_cov ismap st base rowp Q (hQe (st, ps) List.mem_cons_self)
        (hre (st, ps) List.mem_cons_self) hrow ps.elems it2 (by rw [hit2])
        (fun p hp t ht => hQt (st, ps) List.mem_cons_self p hp t ht)
        (fun p hp t ht => hrt (st, ps) List.mem_cons_self p hp t ht)
        self nr overlaps (self1, nr1, ov1) h4 hc
    exact ih { entries := rest } rfl (fun e he => hQe e (List.mem_cons_of_mem _ he))
      (fun e he => hre e (List.mem_cons_of_mem _ he))
      (fun e he p hp t ht => hQt e (List.mem_cons_of_mem _ he) p hp t ht)
      (fun e he p hp t ht => hrt e (List.mem_cons_of_mem _ he) p hp t ht)
      self1 nr1 ov1 r h5 hC1

/-- **The insertion phase, instantiated**: the round's three loops keep `Cov` for the round's own
state set `RoundState l` and allowed set `AllowedRound overlaps l`.  The three answers below are
its three components. -/
theorem transitionLoop0_cov_self (ismap : ProdMap) (l : List (MTState × BSSet))
    (iter : BMAPIter) (hiter : iter.entries = l) (self : MTB) (nr : BSSet) (overlaps : TO)
    (r : BSSet × TO)
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
        nr overlaps = Result.ok r) :
    Cov overlaps r.2 (RoundState l) (AllowedRound overlaps l) :=
  transitionLoop0_cov ismap overlaps (RoundState l) (AllowedRound overlaps l)
    (fun u hu z k hz => Or.inr ⟨u, hu, k, hz⟩) l iter hiter
    (fun e he => Or.inl (Or.inl ⟨e, he, rfl⟩))
    (fun e he => Or.inl ⟨e, he, rfl⟩)
    (fun e he p hp t ht => Or.inl (Or.inr ⟨e, he, p, hp, t, ht, rfl⟩))
    (fun e he p hp t ht => Or.inr ⟨e, he, p, hp, t, ht, rfl⟩)
    self nr overlaps r h ⟨fun s x o hs => Or.inl hs, fun row hrow z k hz => Or.inl hz,
      fun s x o hs => Or.inl hs⟩

/-- **The insertion phase's new sources.**  A triple of `transition_overlaps_loop0`'s output is a
triple of its input, or has a source the round may create: a state it writes (a `states_written`
key or a term's input state), or an entry of one of those states' rows in the input. -/
theorem transitionLoop0_source (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ (s : MTState) (x : MTState) (o : Std.I64), Triple r.2 s x o →
          Triple overlaps s x o ∨ AllowedRound overlaps l s := by
  intro l iter hiter self nr overlaps r h s x o ht
  exact (transitionLoop0_cov_self ismap l iter hiter self nr overlaps r h).1 s x o ht

/-- **The insertion phase's new targets** (the dual of `transitionLoop0_source`).  A triple of
`transition_overlaps_loop0`'s output is a triple of its input, or has a **target** the round may
create.  For `AllowedRound`'s disjuncts this is the same statement with the two roles swapped: the
pair an insertion writes is `(source, z)` and `(z, source)`, so its new targets are the same states
as its new sources. -/
theorem transitionLoop0_target (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ (s : MTState) (x : MTState) (o : Std.I64), Triple r.2 s x o →
          Triple overlaps s x o ∨ AllowedRound overlaps l x := by
  intro l iter hiter self nr overlaps r h s x o ht
  exact (transitionLoop0_cov_self ismap l iter hiter self nr overlaps r h).2.2 s x o ht

/-- **The insertion phase's new states** — the state-occurrence (`StateMem`) form of
`transitionLoop0_source`, which is the form `NewPairsIns` is stated in: a state that occurs in the
output relation either occurred in the input's, or is a state the round may create (a state it
writes, or an entry of one of those states' rows in the input). -/
theorem transitionLoop0_stateMem (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0 iter self ismap
            nr overlaps = Result.ok r →
        ∀ (s : MTState), StateMem r.2 s → StateMem overlaps s ∨ AllowedRound overlaps l s := by
  intro l iter hiter self nr overlaps r h s ⟨x, o, ht⟩
  rcases transitionLoop0_source ismap l iter hiter self nr overlaps r h s x o ht with h' | h'
  · exact Or.inl ⟨x, o, h'⟩
  · exact Or.inr h'

end AutomataBuilder.TapeOverlapsTripleSourceRoundSpecs
