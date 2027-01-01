/-
**What `is_product_satisfiable` answers `true` about**: the states a product's terms sit at are
*mentioned* by the relation it is asked about.

`determine_state_written` (`OverlapKeyWrittenSpecs`) walks `st.relevant_input_products` and skips
every product the relation rejects — but its content lemma carries the round's own guard
(`is_product_satisfiable p st.tape_overlaps false = Result.ok true`) as a hypothesis, and so do
`OverlapKeyRoundWrittenSpecs.keyMem_round_written` and the assembly of `OverlapKeyAssemblySpecs`
(`InitProductsSatisfiable`).  Nothing in the tree said what that guard *means*.  It is the analysis'
own well-formedness check — "the terms of the product sit at states the relation can chain" — and
this module turns it into the only fact its consumers need.

| lemma | content |
|---|---|
| `contains_true` (§1) | `TapeOverlaps::contains` answering `true` is `KeyMem` |
| `can_overlap_exist_true` (§1) | `can_overlap_exist … false` answering `true` **is a `Triple`**: the source has a row, the offset is in it, and the target is one of that slot's members |
| `loop_mentioned_aux` (§2) | **the windows loop**: if the loop answers `true`, both terms of every window it walked are mentioned by the relation |
| `pairsOfMTT` / `winOf` / `windowsTwo_eq_map` / `mem_pairsOfMTT` (§2) | the code's window list, as a list of term pairs (so no `Slice` reasoning is left after the loop) |
| **`satisfiable_terms_mentioned`** (§3) | **the guard's meaning**: every term state of a satisfiable product is mentioned |
| `eqList_exists_right` / **`satisfiable_terms_mentioned_of_mpBEq`** (§3) | and the same for a product only `mpBEq`-equal to a satisfiable one — the form `determine_state_written`'s sets actually hold (`OverlapKeyWrittenSpecs.dswLoop0_content`'s `∃ y ∈ bs.elems, mpBEq p y = true`) |

Why "mentioned" and not "a key": a product with one term is checked by `contains` (`KeyMem`), but a
product with several is checked window by window, and a window's *second* state is only asked to be
one of the first's slot members (`RawMember`, or in the triple form a `Triple` target).  So the
guard gives exactly `Mentioned = KeyMem ∨ Triple target` (`OverlapKeyReverseSpecs`) — the invariant
the round's chain carries (`OverlapRoundReverseSpecs.mentioned_transitionOverlaps_rev`).

What this does *not* do: the converse.  Nothing here says an unsatisfiable product writes nothing
(that is the code's own `if` in `determine_state_written_loop0`, i.e. the hypothesis of
`OverlapKeyWrittenSpecs.dswLoop0_content`), and nothing turns a `RawMember` into a `Triple` target
(`Wf` does not imply that; see `OverlapCovFixpointSpecs`' header).
-/
import AutomataBuilder.InsertProductTotalSpecs
import AutomataBuilder.OverlapKeyReverseSpecs
import AutomataBuilder.OverlapMergeReverseSpecs
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.ComboStepTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs

namespace AutomataBuilder.OverlapSatisfiableSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSet := alloc.collections.btree.set.BTreeSet MTState alloc.alloc.Global
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSet alloc.alloc.Global
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct

open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)
open AutomataBuilder.OverlapMergeReverseSpecs (MentionedList)
open AutomataBuilder.OverlapKeyReverseSpecs (Mentioned mentioned_of_keyMem
  mentioned_of_triple mentionedList_of_mentioned)
open AutomataBuilder.TapeOverlapsTripleRoundSpecs (termState)
open AutomataBuilder.WhitelistContentSpecs (KeyMem)

/-! ## §1 The two leaves

Both leaves of the guard are container scans, and both answers are exactly what `Mentioned` asks
for: `contains` is a `lookupBy … .isSome` (`MapSpecs.btree_containsKey_eq`), and
`can_overlap_exist` is a row lookup, an offset lookup, and a set membership
(`BuildRemapStatePathsSpecs.btreeSet_contains_mtState`). -/

/-- **`contains` answering `true` is a key.** -/
theorem contains_true (base : TO) (s : MTState)
    (h : automata.tape_overlaps.TapeOverlaps.contains base s = Result.ok true) : KeyMem base s := by
  unfold automata.tape_overlaps.TapeOverlaps.contains at h
  rw [btree_containsKey_eq _ _ AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq] at h
  have h' : (lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s base.overlaps.entries).isSome
      = true := Result.ok_injective h
  cases hl : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s base.overlaps.entries with
  | none => rw [hl] at h'; simp at h'
  | some om => exact ⟨om, hl⟩

/-- **`can_overlap_exist` answering `true` is a triple**: the target is a member of the source's
slot at that offset.  (`default_if_term_missing = false`, the value the analysis passes: on a
missing row or offset the call answers `false`, so a `true` answer forces both lookups.) -/
theorem can_overlap_exist_true (base : TO) (s x : MTState) (o : Std.I64)
    (h : automata.tape_overlaps.TapeOverlaps.can_overlap_exist base s x o false
      = Result.ok true) : Triple base s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.can_overlap_exist at h
  rw [btree_get_eq _ _ AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    AutomataBuilder.KeyEqSpecs.mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq] at h
  cases h1 : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq s base.overlaps.entries with
  | none =>
    rw [h1] at h
    simp only [Aeneas.Std.bind_ok] at h
    exact absurd (Result.ok_injective h) (by simp)
  | some om =>
    rw [h1] at h
    simp only [Aeneas.Std.bind_ok] at h
    rw [btree_get_eq _ _ ContainersAeneas.totalOrd_i64 eqI64 cmpEq_i64] at h
    cases h2 : lookupBy eqI64 o om.entries with
    | none =>
      rw [h2] at h
      simp only [Aeneas.Std.bind_ok] at h
      exact absurd (Result.ok_injective h) (by simp)
    | some ts =>
      rw [h2] at h
      simp only [Aeneas.Std.bind_ok] at h
      have hb : alloc.collections.btree.set.BTreeSet.contains
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket MTState)
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
          automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd ts x = Result.ok true := h
      have hmem := (AutomataBuilder.BuildRemapStatePathsSpecs.btreeSet_contains_mtState
        ts x true).mp hb
      exact ⟨om, ts, h1, h2, hmem.mp rfl⟩
/-! ## §2 The window list, as pairs of terms

`windowsTwo` (`InsertProductTotalSpecs`) is the code's `Slice.windows(2)` on the term list; the
guard only ever consumes it pair by pair, so this section fixes the pairing once
(`pairsOfMTT`/`winOf`) and proves the two facts §4 needs: the `Slice` list *is* the pair list, and
every term of a list of length `≥ 2` occurs in one of its pairs. -/

/-- The two-element window of a pair of terms, as the code builds it. -/
def winOf (ab : MTT × MTT) : Slice MTT :=
  Slice.from (ab.1 :: ab.2 :: []) (AutomataBuilder.InsertProductTotalSpecs.pairLen_le ab.1 ab.2)

/-- The windows of a term list, as pairs: `windowsTwo`'s index sequence. -/
def pairsOfMTT : List MTT → List (MTT × MTT)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pairsOfMTT (b :: t)

/-- Indexing the window `winOf (a, b)`: its first term. -/
theorem index_winOf_fst (a b : MTT) :
    Slice.index_usize (winOf (a, b)) 0#usize = Result.ok a :=
  AutomataBuilder.InsertProductTotalSpecs.index_pair_zero a b


/-- Indexing the window `winOf (a, b)`: its second term. -/
theorem index_winOf_snd (a b : MTT) :
    Slice.index_usize (winOf (a, b)) 1#usize = Result.ok b :=
  AutomataBuilder.InsertProductTotalSpecs.index_pair_one a b

/-- **`windowsTwo` is `pairsOfMTT`'s windows.** -/
theorem windowsTwo_eq_map : ∀ l : List MTT,
    AutomataBuilder.InsertProductTotalSpecs.windowsTwo l = (pairsOfMTT l).map winOf
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    show Slice.from (a :: b :: []) (AutomataBuilder.InsertProductTotalSpecs.pairLen_le a b)
        :: AutomataBuilder.InsertProductTotalSpecs.windowsTwo (b :: t)
      = winOf (a, b) :: (pairsOfMTT (b :: t)).map winOf
    rw [windowsTwo_eq_map (b :: t)]
    rfl

/-- The helper of `mem_pairsOfMTT`: the head is a parameter, so the recursion (which moves the head
one place right) applies the induction hypothesis at the *new* head. -/
theorem mem_pairsOfMTT_aux :
    ∀ (t : List MTT) (a : MTT), 2 ≤ (a :: t).length → ∀ x ∈ (a :: t),
      ∃ ab ∈ pairsOfMTT (a :: t), x = ab.1 ∨ x = ab.2 := by
  intro t
  induction t with
  | nil => intro a h; exact absurd h (by simp)
  | cons b t ih =>
    intro a h x hx
    have hhead : (a, b) ∈ pairsOfMTT (a :: b :: t) := by
      rw [show pairsOfMTT (a :: b :: t) = (a, b) :: pairsOfMTT (b :: t) from rfl]
      exact List.mem_cons_self ..
    rcases List.mem_cons.mp hx with heq | hx
    · rw [heq]
      exact ⟨(a, b), hhead, Or.inl rfl⟩
    rcases List.mem_cons.mp hx with heq | hx
    · rw [heq]
      exact ⟨(a, b), hhead, Or.inr rfl⟩
    · cases t with
      | nil => exact absurd hx List.not_mem_nil
      | cons c t' =>
        obtain ⟨ab, hab, hxb⟩ := ih b (by simp) x (List.mem_cons_of_mem b hx)
        refine ⟨ab, ?_, hxb⟩
        rw [show pairsOfMTT (a :: b :: c :: t') = (a, b) :: pairsOfMTT (b :: c :: t')
          from rfl]
        exact List.mem_cons_of_mem _ hab

/-- **Every term of a list of length `≥ 2` sits in one of its windows.** -/
theorem mem_pairsOfMTT (l : List MTT) (h : 2 ≤ l.length) :
    ∀ x ∈ l, ∃ ab ∈ pairsOfMTT l, x = ab.1 ∨ x = ab.2 := by
  cases l with
  | nil => simp at h
  | cons a t => exact mem_pairsOfMTT_aux t a (by simpa using h)

/-! ## §3 The windows loop

`is_product_satisfiable_loop` walks the windows of the product's term list and asks
`can_overlap_exist` about each window's two states.  §1 turns a `true` answer into a triple, so
everything this loop checks is a mention; the loop's own run supplies the offsets and the two
`MultiTapeState::new`s, so nothing about them has to be known in advance. -/

/-- `Windows::next` on a cons list. -/
theorem Windows_next_cons {T : Type _} (w : Slice T) (ws : List (Slice T)) :
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
        ({ windows := w :: ws } : core.slice.iter.Windows T)
      = Result.ok (some w, { windows := ws }) := rfl

/-- **The windows loop, what it checks.**  If the loop answers `true`, then both terms of every
window of the list are `Mentioned` by the relation.  (`ws` is the iterator's tail: the induction is
over the pairs, so the statement keeps the tail general.) -/
theorem loop_mentioned_aux (base : TO) :
    ∀ (l : List (MTT × MTT)) (ws : List (Slice MTT)),
      automata.tape_overlaps.is_product_satisfiable_loop
        ({ windows := (l.map winOf) ++ ws } : core.slice.iter.Windows MTT) base false
          = Result.ok true →
      ∀ ab ∈ l, Mentioned base (termState ab.1) ∧ Mentioned base (termState ab.2) := by
  intro l
  induction l with
  | nil => intro ws h ab hab; exact absurd hab List.not_mem_nil
  | cons ab rest ih =>
    intro ws h
    obtain ⟨a, b⟩ := ab
    have hmain : Mentioned base (termState a) ∧ Mentioned base (termState b) ∧
        automata.tape_overlaps.is_product_satisfiable_loop
          ({ windows := (rest.map winOf) ++ ws } : core.slice.iter.Windows MTT) base false
            = Result.ok true := by
      rw [show ((a, b) :: rest).map winOf ++ ws = winOf (a, b) :: (rest.map winOf ++ ws)
        from rfl] at h
      rw [automata.tape_overlaps.is_product_satisfiable_loop.eq_1,
        Windows_next_cons (winOf (a, b)) (rest.map winOf ++ ws)] at h
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨ta, hta, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨tb, htb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      have hta' : ta = a := by
        rw [index_winOf_fst] at hta
        exact (Result.ok_injective hta).symm
      have htb' : tb = b := by
        rw [index_winOf_snd] at htb
        exact (Result.ok_injective htb).symm
      rw [hta', htb'] at h3
      simp only [automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok] at h3
      obtain ⟨off, hoff, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
      obtain ⟨bb, hbb, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
      cases bb with
      | false => exact absurd (Result.ok_injective h5) (by simp)
      | true =>
        refine ⟨?_, ?_, by simpa using h5⟩
        · obtain ⟨om, -, hlr, -, -⟩ :=
            can_overlap_exist_true base (termState a) (termState b) off hbb
          exact mentioned_of_keyMem ⟨om, hlr⟩
        · exact mentioned_of_triple
            (can_overlap_exist_true base (termState a) (termState b) off hbb)
    intro ab' hab'
    rcases List.mem_cons.mp hab' with heq | hab'
    · rw [heq]
      exact ⟨hmain.1, hmain.2.1⟩
    · exact ih ws hmain.2.2 ab' hab'

/-! ## §4 The guard's meaning -/

/-- `Vec::len` of a one-element term list is `1`. -/
theorem vecLen_eq_one {p : MTP} (h : p._terms.val.length = 1) :
    alloc.vec.Vec.len p._terms = 1#usize := by
  apply UScalar.eq_of_val_eq
  simp [h]

/-- `Vec::len` of a list of length `≥ 2` is not `1`. -/
theorem vecLen_ne_one {p : MTP} (h : 2 ≤ p._terms.val.length) :
    ¬ (alloc.vec.Vec.len p._terms = 1#usize) := by
  intro he
  have hv : p._terms.val.length = (1#usize).val := congrArg UScalar.val he
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  omega

/-- **The guard's meaning**: every term state of a satisfiable product is `Mentioned` by the
relation.  The one-term case is `contains` (`KeyMem`), the multi-term case the windows loop (§3). -/
theorem satisfiable_terms_mentioned (p : MTP) (base : TO)
    (h : automata.tape_overlaps.is_product_satisfiable p base false = Result.ok true) :
    ∀ t ∈ p._terms.val, Mentioned base (termState t) := by
  unfold automata.tape_overlaps.is_product_satisfiable at h
  cases hv : p._terms.val with
  | nil => intro t ht; exact absurd ht List.not_mem_nil
  | cons x xs =>
    cases xs with
    | nil =>
      intro t ht
      have hlen : alloc.vec.Vec.len p._terms = 1#usize := vecLen_eq_one (by rw [hv]; rfl)
      rw [if_pos hlen] at h
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice MTT) p._terms
          0#usize = Result.ok x := by
        rw [alloc.vec.Vec.index_slice_index]
        unfold alloc.vec.Vec.index_usize
        split <;> simp_all
      rw [hidx] at h
      simp only [AutomataBuilder.InsertProductTotalSpecs.multiTapeTerm_clone_id,
        automata.terms_multitape.MultiTapeState.from_term,
        automata.terms_multitape.MultiTapeState.new, Aeneas.Std.bind_ok] at h
      have hk : KeyMem base (termState x) := contains_true base (termState x) h
      rw [List.mem_singleton.mp ht]
      exact mentioned_of_keyMem hk
    | cons b t =>
      intro u hu
      have hbig : 2 ≤ p._terms.val.length := by
        rw [hv]; simp only [List.length_cons]; omega
      rw [if_neg (vecLen_ne_one hbig)] at h
      simp only [] at h
      obtain ⟨it, hit, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hdval : ↑(alloc.vec.Vec.deref p._terms) = x :: b :: t := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        exact hv
      have h1 : (core.slice.Slice.windows (alloc.vec.Vec.deref p._terms) 2#usize)
          = Result.ok ({ windows :=
              AutomataBuilder.InsertProductTotalSpecs.windowsTwo (x :: b :: t) } :
              core.slice.iter.Windows MTT) := by
        rw [core.slice.Slice.windows]
        rw [if_neg (by rw [AutomataBuilder.InsertProductTotalSpecs.usize_two_val]; simp)]
        rw [hdval]
        simp only [AutomataBuilder.InsertProductTotalSpecs.usize_two_val,
          AutomataBuilder.InsertProductTotalSpecs.windowsAux_two_eq]
      rw [h1] at hit
      have hwin : it = ({ windows :=
          AutomataBuilder.InsertProductTotalSpecs.windowsTwo (x :: b :: t) } :
          core.slice.iter.Windows MTT) := (Result.ok_injective hit).symm
      have h2' : automata.tape_overlaps.is_product_satisfiable_loop
          ({ windows := (pairsOfMTT (x :: b :: t)).map winOf ++ [] } :
            core.slice.iter.Windows MTT) base false = Result.ok true := by
        rw [← windowsTwo_eq_map, List.append_nil, ← hwin]
        exact h2
      obtain ⟨ab, hab, hu'⟩ :=
        mem_pairsOfMTT (x :: b :: t) (by simp only [List.length_cons]; omega) u hu
      have hloop := loop_mentioned_aux base (pairsOfMTT (x :: b :: t)) [] h2' ab hab
      rcases hu' with heq | heq
      · rw [heq]; exact hloop.1
      · rw [heq]; exact hloop.2

/-- The same in the `MentionedList` form the fixpoint's invariant (`OverlapCovFixpointSpecs.CovR`)
is stated over. -/
theorem satisfiable_terms_mentionedList (p : MTP) (base : TO)
    (h : automata.tape_overlaps.is_product_satisfiable p base false = Result.ok true) :
    ∀ t ∈ p._terms.val, MentionedList base (termState t) :=
  fun t ht => mentionedList_of_mentioned (satisfiable_terms_mentioned p base h t ht)

/-! ## §5 Transport along `mpBEq`

`determine_state_written`'s sets hold the product that was *inserted* only up to `mpBEq`
(`OverlapKeyWrittenSpecs.dswLoop0_content`), so the guard's meaning has to be transported along it.
`mpBEq` compares the term lists pointwise on `(position, state)` (`MTProductOrdSpecs.termBEq`), and
both the guard and `termState` read nothing else. -/

/-- A left-to-right `eqList` match pairs every element of the right list with one of the left. -/
theorem eqList_exists_right {T : Type _} (eq : T → T → Bool) :
    ∀ (l₁ l₂ : List T), eqList eq l₁ l₂ = true → ∀ b ∈ l₂, ∃ a ∈ l₁, eq a b = true := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h b hb
    cases l₂ with
    | nil => exact absurd hb List.not_mem_nil
    | cons b' bs => simp [eqList] at h
  | cons a t ih =>
    intro l₂ h b hb
    cases l₂ with
    | nil => simp [eqList] at h
    | cons b' bs =>
      simp only [eqList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with heq | hb'
      · rw [heq]
        exact ⟨a, List.mem_cons_self .., h.1⟩
      · obtain ⟨x, hx, hxb⟩ := ih bs h.2 b hb'
        exact ⟨x, List.mem_cons_of_mem _ hx, hxb⟩

/-- **The guard's meaning along `mpBEq`**: a product `mpBEq`-equal to a satisfiable one has all its
term states mentioned too.  This is the form the analysis' own sets (`sw.entries`) are in. -/
theorem satisfiable_terms_mentioned_of_mpBEq {p y : MTP} {base : TO}
    (hmp : AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true)
    (hs : automata.tape_overlaps.is_product_satisfiable p base false = Result.ok true) :
    ∀ t ∈ y._terms.val, Mentioned base (termState t) := by
  intro t ht
  obtain ⟨t0, ht0, heq⟩ :=
    eqList_exists_right AutomataBuilder.MTProductOrdSpecs.termBEq p._terms.val y._terms.val
      hmp t ht
  have hst : t0.state = t.state := by
    have h := heq
    simp only [AutomataBuilder.MTProductOrdSpecs.termBEq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.2
  have hts : termState t0 = termState t := by
    rw [termState, termState, hst]
  rw [← hts]
  exact satisfiable_terms_mentioned p base hs t0 ht0

end AutomataBuilder.OverlapSatisfiableSpecs
