/-
**What `determine_state_written` *reads*** — the reverse of `OverlapKeyWrittenSpecs`.

`OverlapKeyWrittenSpecs.dswLoop0_content` says what the analysis' `states_written` map *contains*:
for every relevant, satisfiable product `p` with a write map `pw` and every `(tn, c) ∈ pw.entries`,
the state `⟨tn, c⟩` is a key of the result and its set holds an `mpBEq`-equal product.  The round's
coverage residue (`OverlapCovFixpointSpecs.RoundCov`) needs the other direction: a state that *is* a
key of `states_written` was written by some product, and a product that *is* in one of its sets is
`mpBEq`-equal to a satisfiable relevant product.  This module proves both, as one statement about
the two loops:

    every (key, member) the map holds comes from a relevant, satisfiable product of the state's
    write map:  e.1 = ⟨tn, c⟩  with  lookupBy eqU16 tn w.entries = some c  for  get map p₀ = ok (some w)
    and  mpBEq p₀ p = true

| lemma | content |
|---|---|
| `mem_list_set` / `mem_setInsertBy` (§1) | the two container steps: `List.set` only rewrites one entry, and a set insert only adds the inserted product (the order may keep an older `mpBEq`-equal element) |
| `dswLoop0Loop0_rev` (§2) | the write-map loop, backwards |
| `dswLoop0_rev` (§3) | the product loop, backwards |
| **`determine_state_written_rev`** (§4) | **the function**: every entry of `states_written` and every element of its set comes from a relevant satisfiable product |
| `writtenKeyCovered` (§5) | hence `OverlapKeySourceSpecs.Covered` at every **key** of `states_written`, from "the write map's answers are covered" |
| `writtenMemberMentioned` (§5) | and `OverlapKeyReverseSpecs.Mentioned` at every **member** of a set, from `OverlapSatisfiableSpecs` (no coverage hypothesis at all) |

The `§5` pair is what `OverlapCovFixpointSpecs.RoundCov`'s `AllowedRound` half splits into: the first
half is the residue about `pw` (`MapAnswersCovered`), the second is *proved*.
-/
import AutomataBuilder.OverlapKeyWrittenSpecs
import AutomataBuilder.OverlapSatisfiableSpecs
import AutomataBuilder.ProductWritesMergeTablesSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BTreeEntrySpecs (setInsertBy entryIndexBy)
open AutomataBuilder.OverlapKeyWrittenSpecs
  (psSetInsert dswStep_absent dswStep_present defPSSet WriteIter ProdIter)
open AutomataBuilder.WhitelistContentSpecs
  (KeyMem mem_of_lookupBy lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none)

namespace AutomataBuilder.OverlapWrittenReverseSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState PSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder

open AutomataBuilder.OverlapSatisfiableSpecs (satisfiable_terms_mentioned
  satisfiable_terms_mentioned_of_mpBEq)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned mentioned_of_keyMem)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.ProductWritesMergeTablesSpecs (Covered)

noncomputable abbrev dswLoop0Loop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0
noncomputable abbrev dswLoop0 :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0
noncomputable abbrev dsw :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written

abbrev mpBEq := AutomataBuilder.MTProductOrdSpecs.mpBEq

/-! ## §1 The two container steps -/

/-- `List.set` only rewrites the entry at its index. -/
theorem mem_list_set {α : Type _} (es : List α) (i : Nat) (kv : α) :
    ∀ e ∈ es.set i kv, e ∈ es ∨ e = kv := by
  induction es generalizing i with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons a rest ih =>
    intro e he
    cases i with
    | zero =>
      rw [List.set] at he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ he')
    | succ n =>
      rw [List.set] at he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih n e he' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- A set insert (`setInsertBy`) only adds the inserted product: an element of the result was
already there, or is `mpBEq`-equal to what was inserted. -/
theorem mem_setInsertBy {p x : MTP} :
    ∀ l : List MTP, x ∈ (setInsertBy mpBEq p l).2 → x ∈ l ∨ mpBEq p x = true := by
  intro l
  induction l with
  | nil =>
    intro hx
    refine Or.inr ?_
    have hxp : x = p := by simpa [setInsertBy] using hx
    rw [hxp]
    exact AutomataBuilder.MTProductOrdSpecs.mpBEq_self p
  | cons a rest ih =>
    intro hx
    rw [setInsertBy] at hx
    by_cases hc : mpBEq p a = true
    · rw [if_pos hc] at hx
      exact Or.inl hx
    · rw [if_neg hc] at hx
      simp only [] at hx
      rcases List.mem_cons.mp hx with heq | hx'
      · exact Or.inl (heq ▸ List.mem_cons_self ..)
      · rcases ih hx' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h



/-! ## §2 The write-map loop, backwards

The two ways the loop grows the map are separate statements: a *key* of the result is an old key or
the state of one of the walked write entries, and a *member* of a result set is an old member or
`mpBEq`-equal to the product being written.  (Keeping them apart is what makes them compose: the
key half says nothing about the sets, the member half nothing about the keys.) -/

/-- **`determine_state_written_loop0_loop0`, backwards: the keys.** -/
theorem dswLoop0Loop0_keys :
    ∀ (l : List (Std.U16 × Std.U32)) (iter : WriteIter), iter.entries = l →
      ∀ (sw : SWMap) (product : MTP) (r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0
          iter sw product = Result.ok r →
      ∀ e ∈ r.entries,
        (∃ e0 ∈ sw.entries, e.1 = e0.1) ∨
        (∃ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ l ∧ e.1 = (⟨tn, c⟩ : MTState)) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter sw product r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0.eq_1]
      at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : WriteIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (Std.U16 × Std.U32)) } : WriteIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = sw := (Result.ok_injective h).symm
    subst hr
    intro e he
    exact Or.inl ⟨e, he, rfl⟩
  | cons x tl ih =>
    obtain ⟨tn, c⟩ := x
    intro iter hiter sw product r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0.eq_1]
      at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : WriteIter) = Result.ok (some (tn, c), { entries := tl }) := by
      rw [show iter = ({ entries := ((tn, c) :: tl) } : WriteIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨os_, hnew, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hos : os_ = (⟨tn, c⟩ : MTState) := by
      simp only [automata.terms_multitape.MultiTapeState.new] at hnew
      exact (Result.ok_injective hnew).symm
    subst hos
    cases hk : entryIndexBy mtStateBEq (⟨tn, c⟩ : MTState) sw.entries with
    | none =>
      rw [dswStep_absent sw ⟨tn, c⟩ product { entries := tl } hk] at h
      have ihk := ih { entries := tl } rfl _ product r h
      intro e he
      rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨tn', c', hmem, he1⟩
      · rcases List.mem_append.mp he0 with h0 | h0
        · exact Or.inl ⟨e0, h0, he1⟩
        · rw [List.mem_singleton.mp h0] at he1
          exact Or.inr ⟨tn, c, List.mem_cons_self .., he1⟩
      · exact Or.inr ⟨tn', c', List.mem_cons_of_mem _ hmem, he1⟩
    | some q =>
      obtain ⟨bs0, i⟩ := q
      rw [dswStep_present sw ⟨tn, c⟩ bs0 i product { entries := tl } hk] at h
      have ihk := ih { entries := tl } rfl _ product r h
      intro e he
      rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨tn', c', hmem, he1⟩
      · rcases mem_list_set sw.entries i (⟨tn, c⟩, psSetInsert product bs0) e0 he0 with h0 | h0
        · exact Or.inl ⟨e0, h0, he1⟩
        · rw [h0] at he1
          exact Or.inr ⟨tn, c, List.mem_cons_self .., he1⟩
      · exact Or.inr ⟨tn', c', List.mem_cons_of_mem _ hmem, he1⟩

/-- **`determine_state_written_loop0_loop0`, backwards: the members.** -/
theorem dswLoop0Loop0_mem :
    ∀ (l : List (Std.U16 × Std.U32)) (iter : WriteIter), iter.entries = l →
      ∀ (sw : SWMap) (product : MTP) (r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0
          iter sw product = Result.ok r →
      ∀ e ∈ r.entries, ∀ p ∈ e.2.elems,
        (∃ e0 ∈ sw.entries, p ∈ e0.2.elems) ∨ mpBEq product p = true := by
  intro l
  induction l with
  | nil =>
    intro iter hiter sw product r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0.eq_1]
      at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : WriteIter) = Result.ok (none, { entries := [] }) := by
      rw [show iter = ({ entries := ([] : List (Std.U16 × Std.U32)) } : WriteIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = sw := (Result.ok_injective h).symm
    subst hr
    intro e he p hp
    exact Or.inl ⟨e, he, hp⟩
  | cons x tl ih =>
    obtain ⟨tn, c⟩ := x
    intro iter hiter sw product r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0.eq_1]
      at h
    have hnext :
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            (iter : WriteIter) = Result.ok (some (tn, c), { entries := tl }) := by
      rw [show iter = ({ entries := ((tn, c) :: tl) } : WriteIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨os_, hnew, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hos : os_ = (⟨tn, c⟩ : MTState) := by
      simp only [automata.terms_multitape.MultiTapeState.new] at hnew
      exact (Result.ok_injective hnew).symm
    subst hos
    cases hk : entryIndexBy mtStateBEq (⟨tn, c⟩ : MTState) sw.entries with
    | none =>
      rw [dswStep_absent sw ⟨tn, c⟩ product { entries := tl } hk] at h
      have ihm := ih { entries := tl } rfl _ product r h
      intro e he p hp
      rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | hbeq
      · rcases List.mem_append.mp he0 with h0 | h0
        · exact Or.inl ⟨e0, h0, hp0⟩
        · rw [List.mem_singleton.mp h0] at hp0
          simp only [List.mem_singleton] at hp0
          rw [hp0]
          exact Or.inr (AutomataBuilder.MTProductOrdSpecs.mpBEq_self product)
      · exact Or.inr hbeq
    | some q =>
      obtain ⟨bs0, i⟩ := q
      rw [dswStep_present sw ⟨tn, c⟩ bs0 i product { entries := tl } hk] at h
      have ihm := ih { entries := tl } rfl _ product r h
      intro e he p hp
      rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | hbeq
      · rcases mem_list_set sw.entries i (⟨tn, c⟩, psSetInsert product bs0) e0 he0 with h0 | h0
        · exact Or.inl ⟨e0, h0, hp0⟩
        · rw [h0] at hp0
          rcases mem_setInsertBy bs0.elems hp0 with hbs | hbeq'
          · have hlook : lookupBy mtStateBEq (⟨tn, c⟩ : MTState) sw.entries = some bs0 :=
              lookupBy_of_entryIndexBy_some mtStateBEq
                AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ hk
            exact Or.inl ⟨(⟨tn, c⟩, bs0), mem_of_lookupBy mtStateBEq
              AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ hlook, hbs⟩
          · exact Or.inr hbeq'
      · exact Or.inr hbeq

/-! ## §3 The product loop, backwards -/

/-- **`determine_state_written_loop0`, backwards: the keys.**  Every key of the result is an old key
or the state one of the walked products' write entries names — with the guard and the map's answer
recorded. -/
theorem dswLoop0_keys :
    ∀ (l : List MTP) (iter : ProdIter), iter.elems = l →
      ∀ (verbose : Bool) (po : TO) (ppm : PWM) (sw : SWMap) (r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0
          iter verbose po ppm sw = Result.ok r →
      ∀ e ∈ r.entries,
        (∃ e0 ∈ sw.entries, e.1 = e0.1) ∨
        (∃ p0 ∈ l,
          automata.tape_overlaps.is_product_satisfiable p0 po false = Result.ok true ∧
          ∃ w : WriteMap,
            automata.product_writes_map.ProductWritesMap.get ppm p0 = Result.ok (some w) ∧
            ∃ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ w.entries ∧
              e.1 = (⟨tn, c⟩ : MTState)) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter verbose po ppm sw r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : ProdIter) = Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTP) } : ProdIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = sw := (Result.ok_injective h).symm
    subst hr
    intro e he
    exact Or.inl ⟨e, he, rfl⟩
  | cons x tl ih =>
    intro iter hiter verbose po ppm sw r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : ProdIter) = Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } : ProdIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    by_cases hbtrue : b = true
    · have hsat : automata.tape_overlaps.is_product_satisfiable x po false
          = Result.ok true := by rw [hb, hbtrue]
      rw [if_pos hbtrue] at h2
      obtain ⟨it2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      have hit2 : it2 = { elems := tl } := by
        by_cases hvb : verbose
        · rw [if_pos hvb] at h4
          obtain ⟨a, _, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
          obtain ⟨a1, _, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
          obtain ⟨a2, _, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
          obtain ⟨a3, _, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
          obtain ⟨a4, _, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
          obtain ⟨u, _, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
          exact (Result.ok_injective h11).symm
        · rw [if_neg hvb] at h4
          exact (Result.ok_injective h4).symm
      rw [hit2] at h5
      obtain ⟨o1, hget, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5
      cases o1 with
      | none =>
        have ihk := ih { elems := tl } rfl verbose po ppm sw r h6
        intro e he
        rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨p0, hp0, hsat0, w, hw, tn', c', hc', he1⟩
        · exact Or.inl ⟨e0, he0, he1⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, w, hw, tn', c', hc', he1⟩
      | some pw0 =>
        obtain ⟨iter3, hiter3, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        have hiter3' : iter3 = ({ entries := pw0.entries } : WriteIter) := by
          unfold alloc.collections.btree.map.BTreeMap.iter at hiter3
          simp only [Result.ok.injEq] at hiter3
          exact hiter3.symm
        rw [hiter3'] at h7
        obtain ⟨sw1, hsw1, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        have innerk := dswLoop0Loop0_keys pw0.entries { entries := pw0.entries } rfl sw x sw1 hsw1
        have ihk := ih { elems := tl } rfl verbose po ppm sw1 r h8
        intro e he
        rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨p0, hp0, hsat0, w, hw, tn', c', hc', he1⟩
        · rcases innerk e0 he0 with ⟨e0', he0', he1'⟩ | ⟨tn'', c'', hc'', he1'⟩
          · exact Or.inl ⟨e0', he0', he1.trans he1'⟩
          · exact Or.inr ⟨x, List.mem_cons_self .., hsat, pw0, hget, tn'', c'', hc'',
              he1.trans he1'⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, w, hw, tn', c', hc', he1⟩
    · have hbfalse : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd rfl hbtrue
      rw [if_neg (by rw [hbfalse]; simp)] at h2
      by_cases hvb : verbose
      · rw [if_pos hvb] at h2
        obtain ⟨a, _, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨a1, _, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨a2, _, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨a3, _, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨a4, _, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, _, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        have ihk := ih { elems := tl } rfl verbose po ppm sw r h11
        intro e he
        rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨p0, hp0, hsat0, w, hw, tn', c', hc', he1⟩
        · exact Or.inl ⟨e0, he0, he1⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, w, hw, tn', c', hc', he1⟩
      · rw [if_neg hvb] at h2
        have ihk := ih { elems := tl } rfl verbose po ppm sw r h2
        intro e he
        rcases ihk e he with ⟨e0, he0, he1⟩ | ⟨p0, hp0, hsat0, w, hw, tn', c', hc', he1⟩
        · exact Or.inl ⟨e0, he0, he1⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, w, hw, tn', c', hc', he1⟩

/-- **`determine_state_written_loop0`, backwards: the members.**  Every member of a set the result
holds is an old member, or `mpBEq`-equal to a relevant, satisfiable product whose write map was
walked. -/
theorem dswLoop0_mem :
    ∀ (l : List MTP) (iter : ProdIter), iter.elems = l →
      ∀ (verbose : Bool) (po : TO) (ppm : PWM) (sw : SWMap) (r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0
          iter verbose po ppm sw = Result.ok r →
      ∀ e ∈ r.entries, ∀ p ∈ e.2.elems,
        (∃ e0 ∈ sw.entries, p ∈ e0.2.elems) ∨
        (∃ p0 ∈ l,
          automata.tape_overlaps.is_product_satisfiable p0 po false = Result.ok true ∧
          (∃ w : WriteMap,
            automata.product_writes_map.ProductWritesMap.get ppm p0 = Result.ok (some w)) ∧
          mpBEq p0 p = true) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter verbose po ppm sw r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : ProdIter) = Result.ok (none, { elems := [] }) := by
      rw [show iter = ({ elems := ([] : List MTP) } : ProdIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = sw := (Result.ok_injective h).symm
    subst hr
    intro e he p hp
    exact Or.inl ⟨e, he, hp⟩
  | cons x tl ih =>
    intro iter hiter verbose po ppm sw r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1] at h
    have hnext :
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
            (iter : ProdIter) = Result.ok (some x, { elems := tl }) := by
      rw [show iter = ({ elems := (x :: tl) } : ProdIter) from by
        cases iter with
        | mk es => simp_all]
      rfl
    rw [hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    by_cases hbtrue : b = true
    · have hsat : automata.tape_overlaps.is_product_satisfiable x po false
          = Result.ok true := by rw [hb, hbtrue]
      rw [if_pos hbtrue] at h2
      obtain ⟨it2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      have hit2 : it2 = { elems := tl } := by
        by_cases hvb : verbose
        · rw [if_pos hvb] at h4
          obtain ⟨a, _, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
          obtain ⟨a1, _, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
          obtain ⟨a2, _, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
          obtain ⟨a3, _, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
          obtain ⟨a4, _, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
          obtain ⟨u, _, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
          exact (Result.ok_injective h11).symm
        · rw [if_neg hvb] at h4
          exact (Result.ok_injective h4).symm
      rw [hit2] at h5
      obtain ⟨o1, hget, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h5
      cases o1 with
      | none =>
        have ihm := ih { elems := tl } rfl verbose po ppm sw r h6
        intro e he p hp
        rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | ⟨p0, hp0, hsat0, hex, hbeq⟩
        · exact Or.inl ⟨e0, he0, hp0⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, hex, hbeq⟩
      | some pw0 =>
        obtain ⟨iter3, hiter3, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        have hiter3' : iter3 = ({ entries := pw0.entries } : WriteIter) := by
          unfold alloc.collections.btree.map.BTreeMap.iter at hiter3
          simp only [Result.ok.injEq] at hiter3
          exact hiter3.symm
        rw [hiter3'] at h7
        obtain ⟨sw1, hsw1, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        have innerm := dswLoop0Loop0_mem pw0.entries { entries := pw0.entries } rfl sw x sw1 hsw1
        have ihm := ih { elems := tl } rfl verbose po ppm sw1 r h8
        intro e he p hp
        rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | ⟨p0, hp0, hsat0, hex, hbeq⟩
        · rcases innerm e0 he0 p hp0 with ⟨e0', he0', hp0'⟩ | hbeq'
          · exact Or.inl ⟨e0', he0', hp0'⟩
          · exact Or.inr ⟨x, List.mem_cons_self .., hsat, ⟨pw0, hget⟩, hbeq'⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, hex, hbeq⟩
    · have hbfalse : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd rfl hbtrue
      rw [if_neg (by rw [hbfalse]; simp)] at h2
      by_cases hvb : verbose
      · rw [if_pos hvb] at h2
        obtain ⟨a, _, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨a1, _, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨a2, _, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨a3, _, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨a4, _, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, _, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        have ihm := ih { elems := tl } rfl verbose po ppm sw r h11
        intro e he p hp
        rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | ⟨p0, hp0, hsat0, hex, hbeq⟩
        · exact Or.inl ⟨e0, he0, hp0⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, hex, hbeq⟩
      · rw [if_neg hvb] at h2
        have ihm := ih { elems := tl } rfl verbose po ppm sw r h2
        intro e he p hp
        rcases ihm e he p hp with ⟨e0, he0, hp0⟩ | ⟨p0, hp0, hsat0, hex, hbeq⟩
        · exact Or.inl ⟨e0, he0, hp0⟩
        · exact Or.inr ⟨p0, List.mem_cons_of_mem _ hp0, hsat0, hex, hbeq⟩

/-! ## §4 `determine_state_written`, backwards

The function peels to `loop0` over `st.relevant_input_products`, from the empty map — so the
"already in the input map" halves of §2–§3 are vacuous. -/

/-- The peel of `determine_state_written` the two reverse lemmas below share. -/
theorem dsw_peel (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw) :
    automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0
        ({ elems := st.relevant_input_products.elems } : ProdIter) verbose
        st.tape_overlaps st.product_writes_map ({ entries := [] } : SWMap) = Result.ok sw := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.determine_state_written at h
  obtain ⟨po, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨ppm, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨sw0, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨bs, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  have hpo : po = st.tape_overlaps := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.tape_overlaps] at h1
    exact (Result.ok_injective h1).symm
  have hppm : ppm = st.product_writes_map := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.product_writes_map] at h3
    exact (Result.ok_injective h3).symm
  have hbs : bs = st.relevant_input_products := by
    simp only [automata.tape_overlaps_fsm.TapeOverlapsFSMState.impl.relevant_input_products]
      at h7
    exact (Result.ok_injective h7).symm
  have hsw0 : sw0 = ({ entries := [] } : SWMap) := by
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new, Result.ok.injEq] at h5
    exact h5.symm
  have hiter : iter = ({ elems := bs.elems } : ProdIter) := by
    unfold alloc.collections.btree.set.BTreeSet.iter at h9
    simp only [Result.ok.injEq] at h9
    exact h9.symm
  rw [hpo, hppm, hsw0, hiter, hbs] at h10
  exact h10

/-- **Every key of `states_written` is the state of a write entry of a relevant, satisfiable
product's write map.** -/
theorem determine_state_written_keys (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw) :
    ∀ e ∈ sw.entries,
      ∃ p0 ∈ st.relevant_input_products.elems,
        automata.tape_overlaps.is_product_satisfiable p0 st.tape_overlaps false = Result.ok true ∧
        ∃ w : WriteMap,
          automata.product_writes_map.ProductWritesMap.get st.product_writes_map p0
            = Result.ok (some w) ∧
          ∃ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ w.entries ∧
            e.1 = (⟨tn, c⟩ : MTState) := by
  intro e he
  have h10 := dsw_peel st verbose sw h
  rcases dswLoop0_keys st.relevant_input_products.elems
      { elems := st.relevant_input_products.elems } rfl verbose st.tape_overlaps
      st.product_writes_map { entries := [] } sw h10 e he with ⟨e0, he0, -⟩ | hbig
  · exact absurd he0 (by simp)
  · exact hbig

/-- **Every member of a set of `states_written` is `mpBEq`-equal to a relevant, satisfiable
product** (one whose write map was walked). -/
theorem determine_state_written_mem (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw) :
    ∀ e ∈ sw.entries, ∀ p ∈ e.2.elems,
      ∃ p0 ∈ st.relevant_input_products.elems,
        automata.tape_overlaps.is_product_satisfiable p0 st.tape_overlaps false
          = Result.ok true ∧
        (∃ w : WriteMap,
          automata.product_writes_map.ProductWritesMap.get st.product_writes_map p0
            = Result.ok (some w)) ∧
        mpBEq p0 p = true := by
  intro e he p hp
  have h10 := dsw_peel st verbose sw h
  rcases dswLoop0_mem st.relevant_input_products.elems
      { elems := st.relevant_input_products.elems } rfl verbose st.tape_overlaps
      st.product_writes_map { entries := [] } sw h10 e he p hp with ⟨e0, he0, -⟩ | hbig
  · exact absurd he0 (by simp)
  · exact hbig

/-! ## §5 The two consequences

`OverlapCovFixpointSpecs.RoundCov`'s `AllowedRound` half is about the states `states_written`
holds: its *keys* (which have to be covered by the query's table `pw`) and the *members* of its
sets (the products the round's insertion phase walks — those only have to be satisfiable).  §4
splits it exactly that way: the first is one statement about `pw` (`MapAnswersCovered`), the second
is *proved* (from `OverlapSatisfiableSpecs`). -/

/-- **`pw` covers every entry of every table the analysis' map answers.**  This is the residue the
round's written-state coverage reduces to: no relation, no round, no `tof` — a statement about the
map `MultiTapeAutomata::new` builds (`BindingsCovered`/`TablesCovered` are its shapes,
`BindingsCoveredStateEqMapSpecs.covered_of_get` is its `sem` form). -/
def MapAnswersCovered (pw : WriteMap) (pwm : PWM) : Prop :=
  ∀ (p : MTP) (w : WriteMap),
    automata.product_writes_map.ProductWritesMap.get pwm p = Result.ok (some w) →
      ∀ x ∈ w.entries, Covered pw x

/-- **Every key of `states_written` is covered by `pw`**, from `MapAnswersCovered`. -/
theorem writtenKeyCovered (pw : WriteMap) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hmap : MapAnswersCovered pw st.product_writes_map) :
    ∀ e ∈ sw.entries, Covered pw (e.1.tape_no, e.1.tape_cell_state) := by
  intro e he
  obtain ⟨p0, -, hsat, w, hw, tn, c, hmem, he1⟩ :=
    determine_state_written_keys st verbose sw h e he
  have hc : Covered pw (tn, c) := hmap p0 w hw (tn, c) hmem
  rw [he1]
  simpa using hc

/-- **Every member of a set of `states_written` is a product whose every term state the relation
mentions** — no coverage hypothesis at all. -/
theorem writtenMemberMentioned (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw) :
    ∀ e ∈ sw.entries, ∀ p ∈ e.2.elems, ∀ t ∈ p._terms.val,
      Mentioned st.tape_overlaps (termState t) := by
  intro e he p hp t ht
  obtain ⟨p0, -, hsat, ⟨w, hw⟩, hbeq⟩ :=
    determine_state_written_mem st verbose sw h e he p hp
  exact satisfiable_terms_mentioned_of_mpBEq hbeq hsat t ht

end AutomataBuilder.OverlapWrittenReverseSpecs
