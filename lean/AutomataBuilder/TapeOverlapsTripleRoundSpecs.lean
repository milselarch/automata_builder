/-
The analysis' round `transition_overlaps`, at the triple level (handover item 1 of session 35).

`TapeOverlapsTripleInsertSpecs` (session 32) and `TapeOverlapsTripleRemoveSpecs` (session 34)
finished the *leaves* of the round's relation manipulation; `TapeOverlapsTripleDeleteSpecs`
(session 33) did `delete_state`.  What was left was the round's three nested *insertion* loops and
the assembly with the deletions and the whitelist — this module.

The statement the fixpoint consumes is not `KeyMem` but a **mutex-free triple**
(session 31's FINDING 2): `TapeOverlaps::merge` only unions triples, and
`insert_direct_overlap` drops mutually exclusive pairs, so a written state keeps a trace in the
merged relation exactly when some state's relation holds a `(·, written, off)` triple with
`has_tape_mutual_exclusion … = ok false`.  The establish direction of the round is therefore

> the round's per-term call `propagate_overlap input_state output_state (-. position) …` inserts
> `(input_state, output_state, -. position)` when that pair is mutex-free

whose offset is `-. position`, i.e. Aeneas' `IScalar.neg` (`tryMk ty (- x.val)`, so it panics at
`IScalar.min`; the Rust trait method `I64.Insts.CoreOpsArithNegI64.neg` that
`insert_direct_overlap` calls is the axiom, and it does not surface here).  So every statement
below carries the offset as a variable with the equation `-. t.position = Result.ok off` as a
hypothesis: the caller names the negated offset (it must, since it also has to know the pair is
mutex-free there), and the loop's own success already forces that equation.

| lemma | content |
|---|---|
| `propagate_overlap_mono` | `propagate_overlap` keeps every triple (the insertions grow slots) |
| `eqList_mem_right` / `termBEq_imp` / `mpBEq_mem` | the term correspondence across `mpBEq` (the round walks the *stored* product) |
| `transitionLoop0Loop0Loop0_triple` | the term loop: keeps every triple, and inserts the term's own |
| `transitionLoop0Loop0_triple` | the per-product loop |
| `transitionLoop0_triple` | **the round's insertion phase** (`transition_overlaps_loop0`) |
| `transitionLoop1_triple` | the deletions (`transition_overlaps_loop1`) |
| `triple_round_written` | **the round: a written state keeps a mutex-free triple** |
| `round_triple_keep` | **the round keeps every triple its endpoints survive** (monotone insertions + `delete_state` + the whitelist's sanction) |
-/
import AutomataBuilder.TapeOverlapsTripleRemoveSpecs
import AutomataBuilder.MTProductOrdSpecs
import AutomataBuilder.OverlapKeyRoundWrittenSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.ContainersAeneas
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple slot triple_slot_iff validate_triple insertOverlapsFor_mono)
open AutomataBuilder.ComboStepSpecs

namespace AutomataBuilder.TapeOverlapsTripleRoundSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev ProdMap := alloc.collections.btree.map.BTreeMap MTState
  (alloc.vec.Vec MTP) alloc.alloc.Global
abbrev BTSIterP := alloc.collections.btree.set.Iter MTP
abbrev BMAPIter := alloc.collections.btree.map.Iter MTState BSSet

/-- The `(source, target)` pair a term of a product contributes to the relation's walk. -/
def termState (t : MTT) : MTState := ⟨t.state.1, t.state.2⟩

/-- **`propagate_overlap` keeps every triple.**  The two `insert_overlaps_for` calls only grow
slots (`insertOverlapsFor_mono`), the `validate_mutual_overlaps_for` calls write back what they
read (`validate_triple`), and the two `validate_symmetric_overlaps_for` calls' results are
discarded by the generated code (so they cannot lose anything either). -/
theorem propagate_overlap_mono (self : TO) (src tgt : MTState) (off : Std.I64)
    (lo hi : Std.I64) (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self src tgt off lo hi
      = Result.ok r)
    (s : MTState) (x : MTState) (o : Std.I64) (ht : Triple self s x o) :
    Triple r.2 s x o := by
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
  rw [hr]
  exact validate_triple self3 src self4 h11 s x o
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsFor_mono self2 tgt src i lo hi
      (tu, self3) h9 s x o
      (validate_triple self1 src self2 h3 s x o
        (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsFor_mono self src tgt off lo
          hi (su, self1) h1 s x o ht)))

/-! ## §1 The term correspondence across `mpBEq`

The round walks the *stored* product (an `mpBEq`-equal member of `states_written`'s row), while
the per-round statement is keyed on the product the caller has (`st.relevant_input_products`).
`mpBEq` compares the `_terms` lists pointwise (`termBEq`, i.e. position and state), so a term of
one has a partner in the other with the same state and position — hence the same `termState` and
the same negated offset. -/

/-- Membership on the right of `eqList`. -/
theorem eqList_mem_right {T : Type _} (eq : T → T → Bool) :
    ∀ (l₁ l₂ : List T), eqList eq l₁ l₂ = true → ∀ a ∈ l₁, ∃ b ∈ l₂, eq a b = true := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h a ha; exact absurd ha (by simp)
  | cons x t ih =>
    intro l₂ h a ha
    cases l₂ with
    | nil => simp [eqList] at h
    | cons y ys =>
      simp only [eqList, Bool.and_eq_true] at h
      obtain ⟨hxy, hrest⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨y, List.mem_cons_self .., hxy⟩
      · obtain ⟨b, hb, hb'⟩ := ih ys hrest a ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- `termBEq` is position and state equality. -/
theorem termBEq_imp {a b : MTT} (h : AutomataBuilder.MTProductOrdSpecs.termBEq b a = true) :
    b.position = a.position ∧ b.state = a.state := by
  simp only [AutomataBuilder.MTProductOrdSpecs.termBEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h

/-- **`mpBEq` gives a term partner**: every term of `p` has an `mpBEq`-partner in `y` with the same
state and position. -/
theorem mpBEq_mem {p y : MTP} (h : AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true) :
    ∀ t ∈ p._terms.val, ∃ t' ∈ y._terms.val,
      t'.position = t.position ∧ t'.state = t.state := by
  intro t ht
  obtain ⟨t', ht', heq⟩ :=
    eqList_mem_right AutomataBuilder.MTProductOrdSpecs.termBEq p._terms.val y._terms.val h t ht
  obtain ⟨h1, h2⟩ := termBEq_imp heq
  exact ⟨t', ht', h1.symm, h2.symm⟩


/-! ## §2 The round's insertion phase, at the triple level

`transition_overlaps_loop0` walks `states_written` (`output_state ↦ the products that write it`),
`loop0_loop0` walks the products, and `loop0_loop0_loop0` walks the product's terms, calling
`propagate_overlap input_state output_state (-. position) leftmost rightmost` per term.  So each
loop carries two facts: it *keeps* every triple (`propagate_overlap_mono`), and — for a term it
visits — it *establishes* `(term input state, output_state, -. position)` whenever that pair is
mutex-free (`propagate_overlap_triple`). -/

/-- **The term loop**: keeps every triple, and inserts the visited term's own triple (in the
mutex-free case). -/
theorem transitionLoop0Loop0Loop0_triple (self : MTB) (output_state : MTState) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.1 s x o) ∧
        (∀ (t : MTT), t ∈ l → ∀ (off : Std.I64),
            -. t.position = Result.ok off →
            HTME (termState t) output_state off = Result.ok false →
            Triple r.2.1 (termState t) output_state off) := by
  intro l
  induction l with
  | nil =>
    intro iter hrem ou overlaps r h
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun t ht => absurd ht (by simp)⟩
  | cons xh rest ih =>
    intro iter hrem ou overlaps r h
    obtain ⟨it', hnext, hrem'⟩ :=
      AutomataBuilder.CompileTapesCombos.sliceIter_next_cons iter xh rest hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨inp, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have h1' : (⟨xh.state.1, xh.state.2⟩ : MTState) = inp := by
      simp only [automata.terms_multitape.MultiTapeState.new, Result.ok.injEq] at h1
      exact h1
    obtain ⟨toff, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨v5, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    obtain ⟨b, ov1⟩ := v5
    have hmono := propagate_overlap_mono overlaps inp output_state toff
      self.leftmost_extent self.rightmost_extent (b, ov1) h5
    obtain ⟨hmono', hkey'⟩ := ih it' hrem' (ou || b) ov1 r h6
    refine ⟨fun s x o ht => hmono' s x o (hmono s x o ht), fun t ht off hneg hmt => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · -- the visited term itself: `propagate_overlap` inserts the direct triple
      have hoff : toff = off := Result.ok_injective (h3.symm.trans hneg)
      have hmt' : HTME inp output_state toff = Result.ok false := by
        rw [hoff, ← h1']
        exact hmt
      have htri : Triple ov1 inp output_state toff :=
        AutomataBuilder.TapeOverlapsTripleInsertSpecs.propagate_overlap_triple overlaps inp
          output_state toff self.leftmost_extent self.rightmost_extent hmt' (b, ov1) h5
      rw [← h1', hoff] at htri
      exact hmono' (termState t) output_state off htri
    · exact hkey' t ht' off hneg hmt

/-- **The per-product loop**: keeps every triple, and inserts the triple of every term of every
product it visits (the products of the `states_written` row). -/
theorem transitionLoop0Loop0_triple (ismap : ProdMap) (output_state : MTState) :
    ∀ (l : List MTP), ∀ (iter : BTSIterP), iter.elems = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.2 s x o) ∧
        (∀ p ∈ l, ∀ (t : MTT), t ∈ p._terms.val → ∀ (off : Std.I64),
            -. t.position = Result.ok off →
            HTME (termState t) output_state off = Result.ok false →
            Triple r.2.2 (termState t) output_state off) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun p hp => absurd hp List.not_mem_nil⟩
  | cons x rest ih =>
    intro iter hiter self nr overlaps r h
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
    have hstep := transitionLoop0Loop0Loop0_triple self output_state
      x._terms.val it2 (by
        rw [hit2]
        exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
          (AutomataBuilder.CompileTapesCombos.deref_val _))
      false overlaps (self1, ov1, ou) h4
    have hstep1 : ∀ s x o, Triple overlaps s x o → Triple ov1 s x o := hstep.1
    have hstep2 : ∀ (t : MTT), t ∈ x._terms.val → ∀ (off : Std.I64),
        -. t.position = Result.ok off →
        HTME (termState t) output_state off = Result.ok false →
        Triple ov1 (termState t) output_state off := hstep.2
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
    · obtain ⟨o1, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5'
      obtain ⟨o2, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
      obtain ⟨aff, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
      obtain ⟨it3, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
      obtain ⟨nr1, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
      obtain ⟨hmono, hkey⟩ := ih it1 helems self1 nr1 ov1 r h15
      refine ⟨fun s x o ht => hmono s x o (hstep1 s x o ht), fun p hp t ht off hneg hmt => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono (termState t) output_state off (hstep2 t ht off hneg hmt)
      · exact hkey p hp' t ht off hneg hmt
    · obtain ⟨hmono, hkey⟩ := ih it1 helems self1 nr ov1 r h5'
      refine ⟨fun s x o ht => hmono s x o (hstep1 s x o ht), fun p hp t ht off hneg hmt => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono (termState t) output_state off (hstep2 t ht off hneg hmt)
      · exact hkey p hp' t ht off hneg hmt

/-- **The round's insertion phase (`transition_overlaps_loop0`)**: keeps every triple, and inserts
the triple of every term of every product the walk visits, at the state the term writes. -/
theorem transitionLoop0_triple (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2 s x o) ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → ∀ (off : Std.I64),
            -. t.position = Result.ok off →
            HTME (termState t) e.1 off = Result.ok false →
            Triple r.2 (termState t) e.1 off) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h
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
    exact ⟨fun s x o ht => ht, fun e he => absurd he List.not_mem_nil⟩
  | cons kv rest ih =>
    intro iter hiter self nr overlaps r h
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
    have hstep := transitionLoop0Loop0_triple ismap st ps.elems it2
      (by rw [hit2]) self nr overlaps (self1, nr1, ov1) h4
    obtain ⟨hmono, hkey⟩ := ih { entries := rest } rfl self1 nr1 ov1 r h5
    refine ⟨fun s x o ht => hmono s x o (hstep.1 s x o ht), fun e he p hp t ht off hneg hmt => ?_⟩
    rcases List.mem_cons.mp he with heq | he'
    · subst heq
      exact hmono (termState t) st off (hstep.2 p hp t ht off hneg hmt)
    · exact hkey e he' p hp t ht off hneg hmt

/-- **The round's deletions (`transition_overlaps_loop1`)**: `delete_state` keeps every triple whose
two endpoints are not the deleted state. -/
theorem transitionLoop1_triple :
    ∀ (l : List MTState), ∀ (iter : alloc.collections.btree.set.Iter MTState), iter.elems = l →
      ∀ (overlaps r : TO),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1 iter overlaps
          = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64), Triple overlaps s x o → s ∉ l → x ∉ l → Triple r s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter overlaps r h s x o ht hs hx
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTState) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact ht
  | cons xd tl ih =>
    intro iter hiter overlaps r h s x o ht hs hx
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop1.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : alloc.collections.btree.set.Iter MTState) =
          Result.ok (some xd, { elems := tl }) := by
      rw [show iter = ({ elems := (xd :: tl) } :
        alloc.collections.btree.set.Iter MTState) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨ov1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    exact ih { elems := tl } rfl ov1 r h2 s x o
      (AutomataBuilder.TapeOverlapsTripleDeleteSpecs.deleteState_triple overlaps xd ov1 h1
        (fun he => hs (he ▸ List.mem_cons_self)) (fun he => hx (he ▸ List.mem_cons_self)) ht)
      (fun htl => hs (List.mem_cons_of_mem _ htl))
      (fun htl => hx (List.mem_cons_of_mem _ htl))


/-! ## §3 The round

`transition_overlaps` is `determine_state_written` → the insertion phase (§2) →
`transition_overlaps_loop1` (the deletions) → `apply_whitelist`.  Assembling the three gives the
fact the fixpoint consumes: **a state a relevant, satisfiable product with a term writes keeps a
mutex-free triple in the round's result.**

Two of the hypotheses are not derivable from the value equations and are the statement's honest
price:

* the input state of the term must not be a disappeared state (`delete_state` removes it from every
  set, so the triple dies); the *written* state's non-disappearance **is** derived
  (`create_optimizations_disappeared_not_written`);
* the whitelist must sanction the surviving triple, stated as `apply_whitelist_triple`'s
  obligation over an **arbitrary** relation (so it is dedup-free and mentions only the whitelist,
  the pair and the offset).  A caller whose member is in the whitelist's set at that offset
  discharges it by contradiction; the second conjunct of `NotRemoved` (the symmetric triple)
  additionally needs the whitelist's symmetry — that is
  `SingleTapeCompilationCoverage.Whitelist.closed`, the round's semantic residue. -/

abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-- **The round: a written state keeps a mutex-free triple.** -/
theorem triple_round_written (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ p ∈ st.relevant_input_products.elems, ∀ (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
      automata.tape_overlaps.is_product_satisfiable p st.tape_overlaps false
        = Result.ok true →
      automata.product_writes_map.ProductWritesMap.get st.product_writes_map p
        = Result.ok (some pw) →
      lookupBy eqU16 tn pw.entries = some c →
      ∀ (t : MTT), t ∈ p._terms.val → ∀ (off : Std.I64),
        -. t.position = Result.ok off →
        HTME (termState t) ⟨tn, c⟩ off = Result.ok false →
        termState t ∉ val.disappeared_states.elems →
        (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
          lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
          ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
            Triple r₀ source_state t' off' → t' ∉ wos.elems →
            AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved source_state off' t'
              (termState t) ⟨tn, c⟩ off) →
        Triple tof.tape_overlaps (termState t) ⟨tn, c⟩ off := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  rw [hswv] at hco
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  rw [hswv] at h20
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := (Result.ok_injective h20).symm
  rw [hiter0] at h22
  obtain ⟨hmono1, hkey1⟩ :=
    transitionLoop0_triple istm sw.entries ({ entries := sw.entries }) rfl self nrip0 _
      (nrip1, ov1) h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  intro p hp pw tn c hsat hget hlook t ht off hneg hmt hnep hwl
  -- the stored product and the term's partner in it
  obtain ⟨bs, hbs, y, hy, hmp⟩ :=
    AutomataBuilder.OverlapKeyWrittenSpecs.determine_state_written_spec st verbose sw hsw
      p hp pw tn c hsat hget hlook
  have hmem : ((⟨tn, c⟩ : MTState), bs) ∈ sw.entries :=
    AutomataBuilder.WhitelistContentSpecs.mem_of_lookupBy mtStateBEq
      AutomataBuilder.KeyEqSpecs.mtStateBEq_iff ⟨tn, c⟩ hbs
  obtain ⟨t', ht', hpos, hstate⟩ := mpBEq_mem hmp t ht
  have hneg' : -. t'.position = Result.ok off := by rw [hpos]; exact hneg
  have hts : termState t' = termState t := by
    unfold termState
    rw [hstate]
  have hmt' : HTME (termState t') ⟨tn, c⟩ off = Result.ok false := by
    rw [hts]; exact hmt
  have hne_out : (⟨tn, c⟩ : MTState) ∉ val.disappeared_states.elems := by
    intro hd
    have hnm :=
      AutomataBuilder.OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written
        st sw verbose val hco ⟨tn, c⟩ hd
    rw [hbs] at hnm
    simp at hnm
  -- insertion, deletions, whitelist
  have htri1 : Triple ov1 (termState t') ⟨tn, c⟩ off :=
    hkey1 (⟨tn, c⟩, bs) hmem y hy t' ht' off hneg' hmt'
  have htri2 : Triple ov2 (termState t') ⟨tn, c⟩ off :=
    transitionLoop1_triple val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems } :
        alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26
      (termState t') ⟨tn, c⟩ off htri1 (by rw [hts]; exact hnep) hne_out
  have htri3 : Triple ov3 (termState t') ⟨tn, c⟩ off :=
    AutomataBuilder.TapeOverlapsTripleRemoveSpecs.apply_whitelist_triple ov2
      val.whitelist_overlaps verbose ov3 h30 (s := termState t') (x := ⟨tn, c⟩) (o := off)
      (fun source_state wrow hlk off' wos hin t'' ht'' hnot => by
        rw [hts]
        exact hwl ov2 source_state wrow hlk off' wos hin t'' ht'' hnot)
      htri2
  rw [hts] at htri3
  rw [htof', htof]
  exact htri3

/-- **The round keeps every triple** — the round's *deletions* are the only thing a triple has to
survive (plus the whitelist's sanction): the insertion phase is monotone
(`transitionLoop0_triple`'s first component), `transition_overlaps_loop1` keeps what is not a
disappeared state (`transitionLoop1_triple`), and `apply_whitelist` keeps what its rows sanction
(`apply_whitelist_triple_neg`).

`triple_round_written` is the *other* direction (the round establishes triples); this one is what an
invariant that carries triples across a round needs, and it is what makes "the offset-`0` pairs that
were already there survive" provable (`OffZeroAccSpecs.xTotal_keep_old`). -/
theorem round_triple_keep_neg (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ (p q : MTState) (o : Std.I64),
      Triple st.tape_overlaps p q o →
      p ∉ val.disappeared_states.elems →
      q ∉ val.disappeared_states.elems →
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemovedNeg source_state off' t' p q o) →
      Triple tof.tape_overlaps p q o := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨istm, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨u0, h8, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨nrip0, h10, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
  obtain ⟨ov, h12, h13⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h11
  have hov : ov = st.tape_overlaps := by
    rw [AutomataBuilder.CloneSpecs.tapeOverlaps_clone_id] at h12
    rw [← hpo]
    exact (Result.ok_injective h12).symm
  obtain ⟨swv, h14, h15⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h13
  have hswv : swv = sw := by
    rw [hsw] at h14
    exact (Result.ok_injective h14).symm
  rw [← hswv] at hco
  obtain ⟨r, h16, h17⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h15
  rw [hco] at h16
  have hr : r = core.result.Result.Ok val := (Result.ok_injective h16).symm
  rw [hr] at h17
  rw [hswv] at hco
  obtain ⟨cf, h18, h19⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
  rw [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val) = Result.ok (core.ops.control_flow.ControlFlow.Continue val)
    from rfl] at h18
  have hcf : cf = core.ops.control_flow.ControlFlow.Continue val :=
    (Result.ok_injective h18).symm
  rw [hcf] at h19
  simp only [] at h19
  -- the insertion phase
  obtain ⟨iter0, h20, h21⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
  rw [hswv] at h20
  obtain ⟨v0, h22, h23⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h21
  obtain ⟨nrip1, ov1⟩ := v0
  have hiter0 : iter0 = ({ entries := sw.entries } : BMAPIter) := (Result.ok_injective h20).symm
  rw [hiter0] at h22
  obtain ⟨hmono1, hkey1⟩ :=
    transitionLoop0_triple istm sw.entries ({ entries := sw.entries }) rfl self nrip0 _
      (nrip1, ov1) h22
  -- the deletions
  obtain ⟨iter1, h24, h25⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h23
  have hiter1 : iter1 = ({ elems := val.disappeared_states.elems } :
      alloc.collections.btree.set.Iter MTState) := (Result.ok_injective h24).symm
  rw [hiter1] at h25
  obtain ⟨ov2, h26, h27⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h25
  obtain ⟨u1, h28, h29⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h27
  obtain ⟨ov3, h30, h31⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h29
  obtain ⟨tof', h32, h33⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h31
  have htof : tof'.tape_overlaps = ov3 := by
    obtain ⟨v1, h34, h35⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h32
    obtain ⟨as_, h36, h37⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h35
    have h38 : tof' = ({ tape_overlaps := ov3, relevant_input_products := nrip1, product_writes_map := v1, all_states := as_ } : automata.tape_overlaps_fsm.TapeOverlapsFSMState) := (Result.ok_injective h37).symm
    rw [h38]
  have htof' : tof = tof' := by simpa using (Result.ok_injective h33).symm
  intro p q o htri hp hq hwl
  have hov' : Triple ov p q o := by rw [hov]; exact htri
  have htri1 : Triple ov1 p q o := hmono1 p q o hov'
  have htri2 : Triple ov2 p q o :=
    transitionLoop1_triple val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems } :
        alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26 p q o htri1 hp hq
  have htri3 : Triple ov3 p q o :=
    AutomataBuilder.TapeOverlapsTripleRemoveSpecs.apply_whitelist_triple_neg ov2
      val.whitelist_overlaps verbose ov3 h30 (s := p) (x := q) (o := o)
      (fun source_state wrow hlk off' wos hin t' ht' hnot =>
        hwl ov2 source_state wrow hlk off' wos hin t' ht' hnot) htri2
  rw [htof', htof]
  exact htri3

/-- **The round keeps every triple** (offset-free form, from `round_triple_keep_neg`): the
whitelist's second exclusion is dropped to `s = t → x ≠ source_state`, i.e. the whitelist has to
sanction the pair at *every* offset.  `OffZeroAccFixpointWfSpecs`' `OldPairsKeepWl` carries this
form; `OffZeroAccWhitelistZeroSpecs` replaces it by the sharp one. -/
theorem round_triple_keep (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof)) :
    ∀ (p q : MTState) (o : Std.I64),
      Triple st.tape_overlaps p q o →
      p ∉ val.disappeared_states.elems →
      q ∉ val.disappeared_states.elems →
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved source_state off' t' p q o) →
      Triple tof.tape_overlaps p q o :=
  fun p q o htri hp hq hwl =>
    round_triple_keep_neg self st verbose sw val tof hsw hco h p q o htri hp hq
      (fun r₀ source_state wrow hlk off' wos hin t' ht' hnot =>
        AutomataBuilder.TapeOverlapsTripleRemoveSpecs.notRemovedNeg_of_notRemoved
          (hwl r₀ source_state wrow hlk off' wos hin t' ht' hnot))

end AutomataBuilder.TapeOverlapsTripleRoundSpecs
