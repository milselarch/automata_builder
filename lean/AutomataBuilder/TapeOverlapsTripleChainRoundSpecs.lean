/-
The analysis' round `transition_overlaps`, at the level of the **chained** pairs (handover 54,
item 1).

`TapeOverlapsTripleRoundSpecs.triple_round_written` gives the round's *direct* triples: a relevant,
satisfiable product's term `t` writes `⟨tn, c⟩`, so the round's result holds
`(termState t, ⟨tn, c⟩, -. t.position)` whenever that pair is mutex-free.  The remap code's
`genList` residue needs the *other* orientation: pairs of **written** states
`(⟨n₁, v₁⟩, ⟨n₂, v₂⟩, 0)`.  Those are never inserted directly; they come from
`propagate_overlap`'s chaining, i.e. from `TapeOverlapsTripleChainSpecs.propagate_overlap_ins`:

> if the relation holds `(S, z, k)` — `S` the term state of `t` on tape `n₂`, `z = ⟨n₂, v₂⟩` —
> then `propagate_overlap self S T off lo hi` holds `(T, z, -.off + k)` for any source `T`.

So this module mirrors the three insertion loops of `TapeOverlapsTripleRoundSpecs` with the chained
conclusion, and re-assembles the round with the deletions and the whitelist.  The statements are
keyed on `off = -. t.position` and carry `-.off = ok nOff`, `(nOff + k) = ok sso` and the window
bounds `leftmost_extent ≤ sso ≤ rightmost_extent` as hypotheses — the offset arithmetic is the
caller's to name (`TapeOverlapsTripleChainSpecs.propagate_overlap_ins` takes them as equations).
At the `genList` application `off = 0` (the term sits at position `0`), so `nOff = 0`, and the
hypothesis `(S, z, 0)` is the previous round's `triple_round_written`.

Two hypotheses of the round assembly are the honest price of the chain (neither is derivable from
the value equations):

* the chained row's state `z` must not be a disappeared state (`delete_state` removes every set
  entry with that state, so the chained triple would die);
* the whitelist's obligation (`NotRemoved`), now with the *pair* `(⟨tn, c⟩, z)` as the preserved
  triple instead of the term's own pair.

| lemma | content |
|---|---|
| `MutexL_of_HTME` (§0) | the converse of `HTME_of_MutexL`: the analysis' `has_tape_mutual_exclusion = false` gives the loop's inline test (with `⟨i, scs⟩` as the source) |
| `transitionLoop0Loop0Loop0_chain` | the term loop: keeps every triple, and chains the visited term's row |
| `transitionLoop0Loop0_chain` | the per-product loop |
| `transitionLoop0_chain` | **the round's insertion phase**, chained |
| `triple_round_chain` | **the round: a written state keeps the chained pair** |
-/
import AutomataBuilder.TapeOverlapsTripleChainSpecs
import AutomataBuilder.TapeOverlapsTripleRoundSpecs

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

namespace AutomataBuilder.TapeOverlapsTripleChainRoundSpecs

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
open AutomataBuilder.TapeOverlapsTripleChainSpecs (MutexL HTME_of_MutexL)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)

/-! ## §0 The two directions of the mutex test

`TapeOverlapsTripleChainSpecs.HTEM_of_MutexL` reads the loop's inline test as
`has_tape_mutual_exclusion`; the converse is what a caller holding the analysis' statement
(`has_tape_mutual_exclusion src tgt offset = ok false`) needs to feed the chained lemmas.  Both
speak about `⟨i, scs⟩` as the source state, and the two tests agree on **every** input: at offset
`0` the loop asks "same tape and a different cell state", which is exactly
`has_tape_mutual_exclusion`'s "different cell state and offset `0`", and away from `0` both are
`false`. -/

/-- **`MutexL` from `has_tape_mutual_exclusion`**: the converse of `HTME_of_MutexL`. -/
theorem MutexL_of_HTME (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState)
    (h : HTME ⟨i, scs⟩ w sso = Result.ok false) : MutexL i scs sso w = false := by
  unfold MutexL
  unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion at h
  by_cases hs : sso = 0#i64
  · rw [if_pos hs]
    by_cases hc : (w.tape_cell_state != scs) = true
    · rw [if_pos hc]
      by_cases hi : i = w.tape_no
      · exfalso
        subst hi
        rw [if_pos rfl] at h
        have hc' : (scs != w.tape_cell_state) = true := by
          simp only [bne_iff_ne] at hc ⊢
          exact fun he => hc he.symm
        rw [if_pos hc'] at h
        have hv : ¬ (sso = 0#i64) := by
          have h' := Result.ok_injective h
          simpa using h'
        exact absurd hs hv
      · have hne : w.tape_no ≠ i := fun he => hi he.symm
        simp [hne]
    · have hc' : (w.tape_cell_state != scs) = false := by
        cases hv : (w.tape_cell_state != scs) <;> simp_all
      rw [if_neg (by rw [hc']; simp)]
  · rw [if_neg hs]

/-! ## §1 The term loop

The body of `transition_overlaps_loop0_loop0_loop0` is

```rust
for term in product._terms {
    self.propagate_overlap(term.state, output_state, -term.position,
                           self.leftmost_extent, self.rightmost_extent)
}
```

so the loop carries two facts: it keeps every triple (`propagate_overlap_mono`), and — for a term
it visits — it establishes the *chained* triple `(output_state, z, sso)` whenever the relation
already holds `(termState t, z, k)` and the offset arithmetic lands in the window (`sso = -.off + k`
with `off = -.t.position`) and the pair is mutex-free. -/

/-- **The term loop, chained.** -/
theorem transitionLoop0Loop0Loop0_chain (self : MTB) (output_state : MTState) :
    ∀ (l : List MTT), ∀ (iter : core.slice.iter.Iter MTT),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      ∀ (ou : Bool) (overlaps : TO) (r : MTB × TO × Bool),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0
            iter self overlaps output_state ou = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.1 s x o) ∧
        (∀ (t : MTT), t ∈ l → ∀ (off : Std.I64), -. t.position = Result.ok off →
            ∀ (z : MTState) (k nOff sso : Std.I64),
              Triple overlaps (termState t) z k →
              (-. off : Result Std.I64) = Result.ok nOff →
              ((nOff + k : Result Std.I64) = Result.ok sso) →
              self.leftmost_extent.val ≤ sso.val →
              sso.val ≤ self.rightmost_extent.val →
              MutexL output_state.tape_no output_state.tape_cell_state sso z = false →
              Triple r.2.1 output_state z sso) ∧
        r.1 = self := by
  intro l
  induction l with
  | nil =>
    intro iter hrem ou overlaps r h
    obtain ⟨it', hnext⟩ := AutomataBuilder.CompileTapesCombos.sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, overlaps, ou) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun t ht => absurd ht (by simp), rfl⟩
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
    have hmono := TapeOverlapsTripleRoundSpecs.propagate_overlap_mono overlaps inp output_state
      toff self.leftmost_extent self.rightmost_extent (b, ov1) h5
    obtain ⟨hmono', hchain', hself⟩ := ih it' hrem' (ou || b) ov1 r h6
    refine ⟨fun s x o ht => hmono' s x o (hmono s x o ht), fun t ht off hneg z k nOff sso htri
      hnegn hss hb1 hb2 hmx => ?_, hself⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · -- the visited term itself: `propagate_overlap` chains through its row
      have hoff : toff = off := Result.ok_injective (h3.symm.trans hneg)
      have hnegn' : (-. toff : Result Std.I64) = Result.ok nOff := by rw [hoff]; exact hnegn
      have htri' : Triple overlaps inp z k := by rw [← h1']; exact htri
      have hchain : Triple ov1 output_state z sso :=
        TapeOverlapsTripleChainSpecs.propagate_overlap_ins overlaps inp output_state toff
          self.leftmost_extent self.rightmost_extent (b, ov1) h5 z k nOff sso htri' hnegn' hss
          hb1 hb2 hmx
      exact hmono' output_state z sso hchain
    · -- the tail: the head only grew slots
      exact hchain' t ht' off hneg z k nOff sso (hmono (termState t) z k htri) hnegn hss hb1 hb2
        hmx

/-! ## §2 The per-product loop

`transition_overlaps_loop0_loop0` walks a `states_written` row (the products that write one
output state) and runs §1 on each product's terms, so the chained triple is established for every
the pair `(output_state, z)` that some term of a visited product chains to. -/

/-- **The per-product loop, chained.** -/
theorem transitionLoop0Loop0_chain (ismap : ProdMap) (output_state : MTState) :
    ∀ (l : List MTP), ∀ (iter : BTSIterP), iter.elems = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : MTB × BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0
            iter self ismap nr overlaps output_state = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2.2 s x o) ∧
        (∀ p ∈ l, ∀ (t : MTT), t ∈ p._terms.val → ∀ (off : Std.I64),
            -. t.position = Result.ok off →
            ∀ (z : MTState) (k nOff sso : Std.I64),
              Triple overlaps (termState t) z k →
              (-. off : Result Std.I64) = Result.ok nOff →
              ((nOff + k : Result Std.I64) = Result.ok sso) →
              self.leftmost_extent.val ≤ sso.val →
              sso.val ≤ self.rightmost_extent.val →
              MutexL output_state.tape_no output_state.tape_cell_state sso z = false →
              Triple r.2.2 output_state z sso) ∧
        r.1 = self := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self nr overlaps r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain rfl : r = (self, nr, overlaps) := (Result.ok_injective h).symm
    exact ⟨fun s x o ht => ht, fun p hp => absurd hp List.not_mem_nil, rfl⟩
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
    have hstep := transitionLoop0Loop0Loop0_chain self output_state
      x._terms.val it2 (by
        rw [hit2]
        exact (AutomataBuilder.CompileTapesCombos.remaining_zero x._terms.deref).trans
          (AutomataBuilder.CompileTapesCombos.deref_val _))
      false overlaps (self1, ov1, ou) h4
    have hstep1 : ∀ s x o, Triple overlaps s x o → Triple ov1 s x o := hstep.1
    have hstep2 : ∀ (t : MTT), t ∈ x._terms.val → ∀ (off : Std.I64),
        -. t.position = Result.ok off →
        ∀ (z : MTState) (k nOff sso : Std.I64),
          Triple overlaps (termState t) z k →
          (-. off : Result Std.I64) = Result.ok nOff →
          ((nOff + k : Result Std.I64) = Result.ok sso) →
          self.leftmost_extent.val ≤ sso.val →
          sso.val ≤ self.rightmost_extent.val →
          MutexL output_state.tape_no output_state.tape_cell_state sso z = false →
          Triple ov1 output_state z sso := hstep.2.1
    have hselfx : self1 = self := hstep.2.2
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
      obtain ⟨hmono, hkey, hself⟩ := ih it1 helems self1 nr1 ov1 r h15
      refine ⟨fun s x o ht => hmono s x o (hstep1 s x o ht), fun p hp t ht off hneg z k nOff sso
        htri hnegn hss hb1 hb2 hmx => ?_, hself.trans hselfx⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono output_state z sso
          (hstep2 t ht off hneg z k nOff sso htri hnegn hss hb1 hb2 hmx)
      · exact hkey p hp' t ht off hneg z k nOff sso (hstep1 (termState t) z k htri) hnegn hss
          (by rw [hselfx]; exact hb1) (by rw [hselfx]; exact hb2) hmx
    · obtain ⟨hmono, hkey, hself⟩ := ih it1 helems self1 nr ov1 r h5'
      refine ⟨fun s x o ht => hmono s x o (hstep1 s x o ht), fun p hp t ht off hneg z k nOff sso
        htri hnegn hss hb1 hb2 hmx => ?_, hself.trans hselfx⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmono output_state z sso
          (hstep2 t ht off hneg z k nOff sso htri hnegn hss hb1 hb2 hmx)
      · exact hkey p hp' t ht off hneg z k nOff sso (hstep1 (termState t) z k htri) hnegn hss
          (by rw [hselfx]; exact hb1) (by rw [hselfx]; exact hb2) hmx

/-! ## §3 The round's insertion phase

`transition_overlaps_loop0` walks the whole `states_written` map; its rows are the output states,
so the chained conclusion is `(e.1, z, sso)`. -/

/-- **The round's insertion phase, chained** (`transition_overlaps_loop0`). -/
theorem transitionLoop0_chain (ismap : ProdMap) :
    ∀ (l : List (MTState × BSSet)), ∀ (iter : BMAPIter), iter.entries = l →
      ∀ (self : MTB) (nr : BSSet) (overlaps : TO) (r : BSSet × TO),
        automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps_loop0
            iter self ismap nr overlaps = Result.ok r →
        (∀ s x o, Triple overlaps s x o → Triple r.2 s x o) ∧
        (∀ e ∈ l, ∀ p ∈ e.2.elems, ∀ (t : MTT), t ∈ p._terms.val → ∀ (off : Std.I64),
            -. t.position = Result.ok off →
            ∀ (z : MTState) (k nOff sso : Std.I64),
              Triple overlaps (termState t) z k →
              (-. off : Result Std.I64) = Result.ok nOff →
              ((nOff + k : Result Std.I64) = Result.ok sso) →
              self.leftmost_extent.val ≤ sso.val →
              sso.val ≤ self.rightmost_extent.val →
              MutexL e.1.tape_no e.1.tape_cell_state sso z = false →
              Triple r.2 e.1 z sso) := by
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
    have hstep := transitionLoop0Loop0_chain ismap st ps.elems it2
      (by rw [hit2]) self nr overlaps (self1, nr1, ov1) h4
    have hselfy : self1 = self := hstep.2.2
    obtain ⟨hmono, hkey⟩ := ih { entries := rest } rfl self1 nr1 ov1 r h5
    refine ⟨fun s x o ht => hmono s x o (hstep.1 s x o ht), fun e he p hp t ht off hneg z k nOff sso
      htri hnegn hss hb1 hb2 hmx => ?_⟩
    rcases List.mem_cons.mp he with heq | he'
    · subst heq
      exact hmono st z sso
        (hstep.2.1 p hp t ht off hneg z k nOff sso htri hnegn hss hb1 hb2 hmx)
    · exact hkey e he' p hp t ht off hneg z k nOff sso (hstep.1 (termState t) z k htri) hnegn
        hss (by rw [hselfy]; exact hb1) (by rw [hselfy]; exact hb2) hmx


/-! ## §4 The round

The assembly is `TapeOverlapsTripleRoundSpecs.triple_round_written`'s, with the chained pair as the
conclusion: the insertion phase (§3) gives `(⟨tn, c⟩, z, sso)`, `transitionLoop1_triple` keeps it
provided neither endpoint is a disappeared state (`⟨tn, c⟩` is derived not to be one, `z` is a
hypothesis), and `apply_whitelist_triple` keeps it under the caller's `NotRemoved` obligation. -/

abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations

/-- **The round, chained: a written state keeps the chained pair.**  The hypotheses are
`triple_round_written`'s, with the row triple `(termState t, z, k)` in place of the mutex test, and
the disappeared/whitelist obligations moved onto the chained pair's endpoints. -/
theorem triple_round_chain (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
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
        ∀ (z : MTState) (k nOff sso : Std.I64),
          Triple st.tape_overlaps (termState t) z k →
          (-. off : Result Std.I64) = Result.ok nOff →
          ((nOff + k : Result Std.I64) = Result.ok sso) →
          self.leftmost_extent.val ≤ sso.val →
          sso.val ≤ self.rightmost_extent.val →
          MutexL (⟨tn, c⟩ : MTState).tape_no (⟨tn, c⟩ : MTState).tape_cell_state sso z = false →
          z ∉ val.disappeared_states.elems →
          (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
            lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
            ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
              Triple r₀ source_state t' off' → t' ∉ wos.elems →
              AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved source_state off' t'
                ⟨tn, c⟩ z sso) →
          Triple tof.tape_overlaps ⟨tn, c⟩ z sso := by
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
    transitionLoop0_chain istm sw.entries ({ entries := sw.entries }) rfl self nrip0 _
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
  intro p hp pw tn c hsat hget hlook t ht off hneg z k nOff sso htri hnegn hss hb1 hb2 hmx hnez
    hwl
  -- the stored product and the term's partner in it
  obtain ⟨bs, hbs, y, hy, hmp⟩ :=
    AutomataBuilder.OverlapKeyWrittenSpecs.determine_state_written_spec st verbose sw hsw
      p hp pw tn c hsat hget hlook
  have hmem : ((⟨tn, c⟩ : MTState), bs) ∈ sw.entries :=
    AutomataBuilder.WhitelistContentSpecs.mem_of_lookupBy mtStateBEq
      AutomataBuilder.KeyEqSpecs.mtStateBEq_iff ⟨tn, c⟩ hbs
  obtain ⟨t', ht', hpos, hstate⟩ := TapeOverlapsTripleRoundSpecs.mpBEq_mem hmp t ht
  have hneg' : -. t'.position = Result.ok off := by rw [hpos]; exact hneg
  have hts : termState t' = termState t := by
    unfold termState
    rw [hstate]
  have hne_out : (⟨tn, c⟩ : MTState) ∉ val.disappeared_states.elems := by
    intro hd
    have hnm :=
      AutomataBuilder.OverlapKeyOptimizationsSpecs.create_optimizations_disappeared_not_written
        st sw verbose val hco ⟨tn, c⟩ hd
    rw [hbs] at hnm
    simp at hnm
  -- the chained triple in the loop's entry relation
  have htri_in : Triple ov (termState t') z k := by rw [hov, hts]; exact htri
  -- insertion, deletions, whitelist
  have htri1 : Triple ov1 (⟨tn, c⟩ : MTState) z sso :=
    hkey1 (⟨tn, c⟩, bs) hmem y hy t' ht' off hneg' z k nOff sso htri_in hnegn hss hb1 hb2 hmx
  have htri2 : Triple ov2 (⟨tn, c⟩ : MTState) z sso :=
    TapeOverlapsTripleRoundSpecs.transitionLoop1_triple val.disappeared_states.elems
      ({ elems := val.disappeared_states.elems } :
        alloc.collections.btree.set.Iter MTState) rfl ov1 ov2 h26
      (⟨tn, c⟩ : MTState) z sso htri1 hne_out hnez
  have htri3 : Triple ov3 (⟨tn, c⟩ : MTState) z sso :=
    AutomataBuilder.TapeOverlapsTripleRemoveSpecs.apply_whitelist_triple ov2
      val.whitelist_overlaps verbose ov3 h30 (s := (⟨tn, c⟩ : MTState)) (x := z) (o := sso)
      (fun source_state wrow hlk off' wos hin t'' ht'' hnot =>
        hwl ov2 source_state wrow hlk off' wos hin t'' ht'' hnot)
      htri2
  rw [htof', htof]
  exact htri3

end AutomataBuilder.TapeOverlapsTripleChainRoundSpecs
