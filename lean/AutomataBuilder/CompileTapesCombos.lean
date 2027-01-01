/-
The combos that `build_transitions_for_product` iterates.

`build_transitions_for_product` collects, for every offset of the product's terms, the
list of remapped terms that could sit at that offset (`build_transitions_for_product_loop2`),
and then takes the **cartesian product** of those lists (`cartesian_product`): every
"combo" is one term per offset, i.e. one choice of state path per offset.  `loop3` then calls
`_transition_for_combo` once per combo, and that step emits the single-tape rule of the combo.

This module supplies the value form of `cartesian_product` — the piece that was missing to
say anything about `specific_combos`:

    `combinations` (pure model)     = the fold of "extend every combo by every item"
    `cartesian_product_eq`          = the code's result has those contents, in code order

and the trivial-but-required facts about the group the product starts from
(`AutomataTransitionsGroup::spawn_new none`: empty index map, empty transition list), which
is what `loop3_rules_spec` needs to start its fold.

§6 then *applies* the fold: `loop3_fresh_rules` specialises `loop3_rules_spec` to
`build_transitions_for_product`'s own call (fresh group, fresh accumulator), which removes the
three side conditions the fold has (group `MapWF` and two capacities) and leaves the group's
rules as the `app`-fold over `specific_combos`.  §7 names what is still missing:
`ComboRulesMatch`, the semantic statement that a combo *denotes* the assignment `a` for which
`ruleFor tapes P a` is the model's rule (the code emits one term per offset; the model emits one
per product term, so this predicate is also where the duplicate-offset question is settled).
-/
import AutomataBuilder.CompileTapesFold
import AutomataBuilder.ComboStepSpec
import AutomataBuilder.LoopSpecsCartesian
import AutomataBuilder.CloneSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.LoopSpecs AutomataBuilder.CloneSpecs
open AutomataBuilder.CompileTapesRefinement
open AutomataBuilder.SingleTapeCompilation

-- Array literals (the `Array.make 1#usize [...]` of `cartesian_product`) embed a
-- `decide (1 ≤ UScalar.cMax U8)`-style proof, which makes goals ill-typed at `implicit`
-- transparency and silently blocks every `simp`/`rw` that touches them.  Same fix as
-- `ComboStepTotalSpecs`; the block must come after the `open`.
set_option allowUnsafeReducibility true in
attribute [implicit_reducible] UScalar.cMax UScalar.rMax UScalarTy.rec U32.rMax U8.rMax
  OfNat.ofNat LE.le

namespace AutomataBuilder.CompileTapesCombos

/-! ## §1 The pure model of the cartesian product -/

/-- Extend every combo of `acc` by every item of `seq` (the inner two loops of
`cartesian_product`).  The order is the code's: outer loop over `acc`, inner loop over
`seq`. -/
def prodStep {T : Type _} (acc : List (List T)) (seq : List T) : List (List T) :=
  acc.flatMap (fun c => seq.map (fun i => c ++ [i]))

/-- All combos of one item per list, in the code's order: fold `prodStep` over the lists,
starting from the single empty combo. -/
def combinations {T : Type _} (seqs : List (List T)) : List (List T) :=
  seqs.foldl prodStep [[]]

theorem mem_prodStep {T : Type _} {acc : List (List T)} {seq : List T} {c : List T} :
    c ∈ prodStep acc seq ↔ ∃ c0 ∈ acc, ∃ i ∈ seq, c = c0 ++ [i] := by
  simp only [prodStep, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c0, hc0, i, hi, rfl⟩
    exact ⟨c0, hc0, i, hi, rfl⟩
  · rintro ⟨c0, hc0, i, hi, rfl⟩
    exact ⟨c0, hc0, i, hi, rfl⟩

/-- The fold view: a combo produced by folding `prodStep` over `seqs` starting from `pre`
is one of `pre`'s combos extended by one item of every list of `seqs`. -/
theorem mem_foldl_prodStep {T : Type _} :
    ∀ (seqs : List (List T)) (pre : List (List T)) (c : List T),
      c ∈ seqs.foldl prodStep pre ↔
        ∃ p ∈ pre, ∃ r : List T, c = p ++ r ∧ List.Forall₂ (fun i s => i ∈ s) r seqs := by
  intro seqs
  induction seqs with
  | nil =>
    intro pre c
    simp only [List.foldl_nil, List.Forall₂.nil]
    constructor
    · intro hc; exact ⟨c, hc, [], (by simp), List.Forall₂.nil⟩
    · rintro ⟨p, hp, r, rfl, hforall⟩
      rw [List.forall₂_nil_right_iff] at hforall
      subst hforall
      simpa using hp
  | cons s ss ih =>
    intro pre c
    rw [List.foldl_cons, ih]
    simp only [mem_prodStep]
    constructor
    · rintro ⟨p, ⟨c0, hc0, i, hi, rfl⟩, r, hc, hforall⟩
      refine ⟨c0, hc0, i :: r, ?_, ?_⟩
      · rw [hc]; simp
      · exact List.Forall₂.cons hi hforall
    · rintro ⟨c0, hc0, r, hc, hforall⟩
      cases r with
      | nil =>
        cases hforall
      | cons i r' =>
        rw [List.forall₂_cons] at hforall
        obtain ⟨hi, hforall'⟩ := hforall
        refine ⟨c0 ++ [i], ⟨c0, hc0, i, hi, rfl⟩, r', ?_, hforall'⟩
        rw [hc]
        simp

/-- **Membership in the cartesian product**: a combo is an element of `combinations seqs`
exactly when it has one item of every list, in order. -/
theorem mem_combinations {T : Type _} {seqs : List (List T)} {c : List T} :
    c ∈ combinations seqs ↔ List.Forall₂ (fun i s => i ∈ s) c seqs := by
  rw [combinations, mem_foldl_prodStep]
  constructor
  · rintro ⟨p, hp, r, hc, hforall⟩
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [List.nil_append] at hc
    rw [hc]
    exact hforall
  · intro hforall
    exact ⟨[], by simp, c, by simp, hforall⟩

/-- Every combo of `combinations seqs` has one item per list. -/
theorem combinations_mem_length {T : Type _} {seqs : List (List T)} {c : List T}
    (h : c ∈ combinations seqs) : c.length = seqs.length :=
  List.Forall₂.length_eq (mem_combinations.1 h)

theorem combinations_append {T : Type _} (pre seqs : List (List T)) :
    combinations (pre ++ seqs) = seqs.foldl prodStep (combinations pre) := by
  simp [combinations, List.foldl_append]

/-! ## §2 The iterator steps -/

theorem sliceIter_next_nil {T : Type _} (it : core.slice.iter.Iter T)
    (h : remaining it = []) :
    ∃ it' : core.slice.iter.Iter T,
      core.slice.iter.IteratorSliceIter.next it = Result.ok (none, it') := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hlt
    have hpos := remaining_length_pos it hlt
    rw [h] at hpos
    simp at hpos
  · exact ⟨_, rfl⟩

theorem sliceIter_next_cons {T : Type _} (it : core.slice.iter.Iter T) (x : T)
    (rest : List T) (h : remaining it = x :: rest) :
    ∃ it' : core.slice.iter.Iter T,
      core.slice.iter.IteratorSliceIter.next it = Result.ok (some x, it') ∧
      remaining it' = rest := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hlt
    have hcons := remaining_cons it hlt
    rw [h] at hcons
    injection hcons with hx hrest
    subst hx
    subst hrest
    exact ⟨_, rfl, rfl⟩
  · rename_i hge
    exact absurd h (by
      have := remaining_eq_nil_of_ge hge; simp [this])

/-- The pure contents of a `Vec` of `Vec`s. -/
def contents {T : Type _} (v : alloc.vec.Vec (alloc.vec.Vec T)) : List (List T) :=
  v.val.map (fun x => x.val)


/-! ## §3 The cartesian product, value form -/

/-- `Vec::push` appends, when the capacity allows it. -/
theorem vec_push_eq {T : Type _} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length + 1 ≤ Std.Usize.max) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] :=
  AutomataBuilder.BuildRemapStatePathsSpecs.Vec_push_eq v x h

theorem deref_val {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]

theorem slice_iter_eq {T : Type _} (s : Slice T) :
    core.slice.Slice.iter s = Result.ok { slice := s, i := 0#usize } := rfl

theorem remaining_zero {T : Type _} (s : Slice T) :
    remaining ({ slice := s, i := 0#usize } : core.slice.iter.Iter T) = s.val := by
  simp [remaining]

/-- **`cartesian_product_loop0_loop0_loop0`, value form**: every remaining item of `iter`
extends `combo` by one entry of `next_combos`, in order. -/
theorem cartesian_product_loop0_loop0_loop0_eq {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (combo : alloc.vec.Vec T) (hcombo : combo.val.length + 1 ≤ Std.Usize.max) :
    ∀ (items : List T) (iter : core.slice.iter.Iter T), remaining iter = items →
    ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec T)),
      next_combos.val.length + items.length ≤ Std.Usize.max →
    ∃ v : alloc.vec.Vec (alloc.vec.Vec T),
      automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0 inst iter next_combos combo
        = Result.ok v ∧
      contents v = contents next_combos ++ items.map (fun i => combo.val ++ [i]) := by
  intro items
  induction items with
  | nil =>
    intro iter hnext next_combos hbound
    obtain ⟨it', hst⟩ := sliceIter_next_nil iter hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst]
    refine ⟨next_combos, by simp, ?_⟩
    simp [contents]
  | cons x rest ih =>
    intro iter hnext next_combos hbound
    obtain ⟨it', hst, hrem⟩ := sliceIter_next_cons iter x rest hnext
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0.eq_1, hst]
    simp only [Aeneas.Std.bind_ok]
    rw [vec_clone_id inst hclone combo]
    simp only [Aeneas.Std.bind_ok]
    show ∃ v, (do
          let t ← inst.clone x
          let extended1 ← combo.push t
          let next_combos1 ← next_combos.push extended1
          automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0 inst it' next_combos1
            combo) = Result.ok v ∧
        contents v = contents next_combos ++ List.map (fun i => ↑combo ++ [i]) (x :: rest)
    rw [hclone x]
    simp only [Aeneas.Std.bind_ok]
    obtain ⟨ext1, hpush, hval1⟩ := vec_push_eq combo x hcombo
    rw [hpush]
    simp only [Aeneas.Std.bind_ok]
    have hnb : next_combos.val.length + 1 ≤ Std.Usize.max := by
      simp only [List.length_cons] at hbound; omega
    obtain ⟨nc1, hpush2, hval2⟩ := vec_push_eq next_combos ext1 hnb
    rw [hpush2]
    simp only [Aeneas.Std.bind_ok]
    have hb2 : nc1.val.length + rest.length ≤ Std.Usize.max := by
      rw [hval2]
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega
    obtain ⟨v, hloop, hcont⟩ := ih it' hrem nc1 hb2
    refine ⟨v, hloop, ?_⟩
    simp only [contents] at *
    rw [hcont, hval2, List.map_append, List.map_cons, List.map_nil, hval1]
    simp

/-- **`cartesian_product_loop0_loop0`, value form**: walking the combos, extend each one by
every term of `sequence`. -/
theorem cartesian_product_loop0_loop0_eq {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (sequence : alloc.vec.Vec T) :
    ∀ (combos : List (alloc.vec.Vec T)) (iter : core.slice.iter.Iter (alloc.vec.Vec T)),
      remaining iter = combos →
      ∀ (next_combos : alloc.vec.Vec (alloc.vec.Vec T)),
        (∀ c ∈ combos, c.val.length + 1 ≤ Std.Usize.max) →
        next_combos.val.length +
            (prodStep (combos.map (fun c => c.val)) sequence.val).length ≤ Std.Usize.max →
        ∃ v : alloc.vec.Vec (alloc.vec.Vec T),
          automata.multi_tape_builder.cartesian_product_loop0_loop0 inst iter sequence next_combos
            = Result.ok v ∧
          contents v = contents next_combos ++
            prodStep (combos.map (fun c => c.val)) sequence.val := by
  intro combos
  induction combos with
  | nil =>
    intro iter hrem next_combos hcombo hbound
    obtain ⟨it', hst⟩ := sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst]
    refine ⟨next_combos, by simp, ?_⟩
    simp [prodStep]
  | cons c cs ih =>
    intro iter hrem next_combos hcombo hbound
    obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons iter c cs hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0_loop0.eq_1, hst]
    simp only [Aeneas.Std.bind_ok]
    show ∃ v, (do
          let s := alloc.vec.Vec.deref sequence
          let iter2 ← core.slice.Slice.iter s
          let next_combos1 ←
            automata.multi_tape_builder.cartesian_product_loop0_loop0_loop0 inst iter2 next_combos c
          automata.multi_tape_builder.cartesian_product_loop0_loop0 inst it' sequence next_combos1)
        = Result.ok v ∧
      contents v = contents next_combos ++
        prodStep ((c :: cs).map (fun c => c.val)) sequence.val
    try simp only []
    rw [slice_iter_eq]
    simp only [Aeneas.Std.bind_ok]
    have hc : c.val.length + 1 ≤ Std.Usize.max := hcombo c (by simp)
    have hb : next_combos.val.length + sequence.val.length ≤ Std.Usize.max := by
      simp only [List.map_cons, prodStep, List.flatMap_cons, List.length_append,
        List.length_map] at hbound
      omega
    have hremIter : remaining ({ slice := alloc.vec.Vec.deref sequence, i := 0#usize } :
        core.slice.iter.Iter T) = sequence.val := by
      simp only [remaining, deref_val]
      simp
    obtain ⟨nc1, hloop, hcont⟩ :=
      cartesian_product_loop0_loop0_loop0_eq inst hclone c hc sequence.val _ hremIter next_combos hb
    rw [hloop]
    simp only [Aeneas.Std.bind_ok]
    have hlen1 : nc1.val.length = next_combos.val.length + sequence.val.length := by
      have h := congrArg List.length hcont
      simpa [contents, List.length_map, List.length_append] using h
    have hb2 : nc1.val.length +
        (prodStep (cs.map (fun c => c.val)) sequence.val).length ≤ Std.Usize.max := by
      rw [hlen1]
      simp only [List.map_cons, prodStep, List.flatMap_cons, List.length_append,
        List.length_map] at hbound ⊢
      omega
    obtain ⟨v, hloop2, hcont2⟩ :=
      ih it' hrem' nc1 (fun x hx => hcombo x (List.mem_cons_of_mem _ hx)) hb2
    refine ⟨v, hloop2, ?_⟩
    rw [hcont2, hcont]
    simp only [contents, List.map_cons, prodStep, List.flatMap_cons, List.map_append,
      List.append_assoc]


/-! ## §4 The outer loop and the whole cartesian product -/

theorem usize_mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, a * b = Result.ok c := by
  show ∃ c : Std.Usize, UScalar.mul a b = Result.ok c
  simp only [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds]
  split
  · exact ⟨_, rfl⟩
  · rename_i h2
    exact absurd h (by scalar_tac)

theorem vec_with_capacity_val {T : Type _} (n : Std.Usize) :
    (alloc.vec.Vec.with_capacity T n).val = [] := by
  simp [alloc.vec.Vec.with_capacity]

theorem prodStep_length {T : Type _} (acc : List (List T)) (seq : List T) :
    (prodStep acc seq).length = acc.length * seq.length := by
  induction acc with
  | nil => simp [prodStep]
  | cons c cs ih =>
    simp only [prodStep] at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

theorem combinations_snoc {T : Type _} (pre : List (List T)) (s : List T) :
    combinations (pre ++ [s]) = prodStep (combinations pre) s := by
  simp [combinations_append]

/-- The contents of the sequence list of `cartesian_product_loop0`. -/
def seqContents {T : Type _} (seqs : List (alloc.vec.Vec T)) : List (List T) :=
  seqs.map (fun s => s.val)

@[simp] theorem seqContents_nil {T : Type _} : seqContents ([] : List (alloc.vec.Vec T)) = [] :=
  rfl

@[simp] theorem seqContents_cons {T : Type _} (s : alloc.vec.Vec T)
    (ss : List (alloc.vec.Vec T)) : seqContents (s :: ss) = s.val :: seqContents ss := rfl

/-- **`cartesian_product_loop0`, value form**: fold the cartesian product over the
sequences, starting from the combos of the already-processed prefix `pre`. -/
theorem cartesian_product_loop0_eq {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x) :
    ∀ (seqs : List (alloc.vec.Vec T)) (iter : core.slice.iter.Iter (alloc.vec.Vec T)),
      remaining iter = seqs →
      ∀ (pre : List (List T)) (combos : alloc.vec.Vec (alloc.vec.Vec T)),
        contents combos = combinations pre →
        (∀ k, k ≤ seqs.length →
          (combinations (pre ++ (seqs.take k).map (fun s => s.val))).length ≤ Std.Usize.max) →
        (pre ++ seqs.map (fun s => s.val)).length + 1 ≤ Std.Usize.max →
        ∃ v : alloc.vec.Vec (alloc.vec.Vec T),
          automata.multi_tape_builder.cartesian_product_loop0 inst iter combos = Result.ok v ∧
          contents v = combinations (pre ++ seqs.map (fun s => s.val)) := by
  intro seqs
  induction seqs with
  | nil =>
    intro iter hrem pre combos hpre hprod hlen
    obtain ⟨it', hst⟩ := sliceIter_next_nil iter hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst]
    refine ⟨combos, by simp, ?_⟩
    rw [hpre]
    simp
  | cons sequence rest ih =>
    intro iter hrem pre combos hpre hprod hlen
    obtain ⟨it', hst, hrem'⟩ := sliceIter_next_cons iter sequence rest hrem
    rw [automata.multi_tape_builder.cartesian_product_loop0.eq_1, hst]
    simp only [Aeneas.Std.bind_ok]
    -- the product of the extended prefix fits
    have hprod1 : (prodStep (combinations pre) sequence.val).length ≤ Std.Usize.max := by
      have h := hprod 1 (by simp)
      rw [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        combinations_snoc] at h
      exact h
    have hclen : combos.val.length = (combinations pre).length := by
      have := congrArg List.length hpre
      simpa [contents, List.length_map] using this
    have hmul : (alloc.vec.Vec.len combos).val * (alloc.vec.Vec.len sequence).val
        ≤ Std.Usize.max := by
      have h1 : (alloc.vec.Vec.len combos).val = (combinations pre).length := by
        rw [alloc.vec.Vec.len_val]; exact hclen
      rw [h1, alloc.vec.Vec.len_val, ← prodStep_length]
      exact hprod1
    obtain ⟨i2, hmul'⟩ := usize_mul_ok _ _ hmul
    show ∃ v, (do
          let i := alloc.vec.Vec.len combos
          let i1 := alloc.vec.Vec.len sequence
          let i2 ← i * i1
          let next_combos := alloc.vec.Vec.with_capacity (alloc.vec.Vec T) i2
          let s := alloc.vec.Vec.deref combos
          let iter2 ← core.slice.Slice.iter s
          let next_combos1 ←
            automata.multi_tape_builder.cartesian_product_loop0_loop0 inst iter2 sequence
              next_combos
          automata.multi_tape_builder.cartesian_product_loop0 inst it' next_combos1)
        = Result.ok v ∧
      contents v = combinations (pre ++ (sequence :: rest).map (fun s => s.val))
    simp only []
    rw [hmul']
    simp only [Aeneas.Std.bind_ok]
    rw [slice_iter_eq]
    simp only [Aeneas.Std.bind_ok]
    simp only [contents] at hpre
    have hremIter : remaining ({ slice := alloc.vec.Vec.deref combos, i := 0#usize } :
        core.slice.iter.Iter (alloc.vec.Vec T)) = combos.val := by
      simp only [remaining, deref_val]
      simp
    have hcombo : ∀ c ∈ combos.val, c.val.length + 1 ≤ Std.Usize.max := by
      intro c hc
      have hprec : c.val ∈ combinations pre := by
        rw [← hpre]
        exact List.mem_map_of_mem hc
      have hcl : c.val.length = pre.length := combinations_mem_length hprec
      have hpl : pre.length + 1 ≤ Std.Usize.max := by
        rw [List.length_append] at hlen
        simp only [List.length_map, List.length_cons] at hlen
        omega
      omega
    have hb : (alloc.vec.Vec.with_capacity (alloc.vec.Vec T) i2).val.length +
        (prodStep (combos.val.map (fun c => c.val)) sequence.val).length
          ≤ Std.Usize.max := by
      rw [vec_with_capacity_val, hpre]
      simpa using hprod1
    obtain ⟨nc1, hloop, hcont⟩ :=
      cartesian_product_loop0_loop0_eq inst hclone sequence combos.val _ hremIter
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec T) i2) hcombo hb
    rw [hloop]
    simp only [Aeneas.Std.bind_ok]
    have hpre' : contents nc1 = combinations (pre ++ [sequence.val]) := by
      rw [hcont]
      simp only [contents, vec_with_capacity_val, List.map_nil, List.nil_append]
      rw [hpre, combinations_snoc]
    have hprod' : ∀ k, k ≤ rest.length →
        (combinations ((pre ++ [sequence.val]) ++ (rest.take k).map (fun s => s.val))).length
          ≤ Std.Usize.max := by
      intro k hk
      have h := hprod (k + 1) (by simp; omega)
      rw [List.take_succ_cons, List.map_cons] at h
      simpa [List.append_assoc] using h
    have hlen' : ((pre ++ [sequence.val]) ++ rest.map (fun s => s.val)).length + 1
        ≤ Std.Usize.max := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hlen ⊢
      omega
    obtain ⟨v, hloop2, hcont2⟩ := ih it' hrem' (pre ++ [sequence.val]) nc1 hpre' hprod' hlen'
    refine ⟨v, hloop2, ?_⟩
    rw [hcont2, List.map_cons]
    simp

theorem into_vec_singleton {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v]))).val = [v] := by
  simp [Std.Array.to_slice, alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Slice.from_val]

/-- **`cartesian_product`, value form** (residue-1 item (i), structure half): the combos are
exactly the cartesian product of the sequences' contents, in the code's order. -/
theorem cartesian_product_eq {T : Type _}
    (inst : core.clone.Clone T) (hclone : ∀ x, inst.clone x = Result.ok x)
    (sequences : Slice (alloc.vec.Vec T))
    (hprod : ∀ k, k ≤ sequences.val.length →
      (combinations ((sequences.val.take k).map (fun s => s.val))).length ≤ Std.Usize.max)
    (hlen : (sequences.val.map (fun s => s.val)).length + 1 ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec (alloc.vec.Vec T),
      automata.multi_tape_builder.cartesian_product inst sequences = Result.ok v ∧
      contents v = combinations (sequences.val.map (fun s => s.val)) := by
  simp only [automata.multi_tape_builder.cartesian_product]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rw [slice_iter_eq]
  simp only [Aeneas.Std.bind_ok]
  have hremIter : remaining ({ slice := sequences, i := 0#usize } :
      core.slice.iter.Iter (alloc.vec.Vec T)) = sequences.val := by
    simp only [remaining]
    simp
  have hpre : contents (alloc.slice.Slice.into_vec
      (Std.Array.to_slice (Array.make 1#usize
        [alloc.vec.Vec.with_capacity T (Slice.len sequences)] :
        Array (alloc.vec.Vec T) 1#usize))) = combinations ([] : List (List T)) := by
    simp only [contents, into_vec_singleton, vec_with_capacity_val, List.map_cons, List.map_nil]
    rfl
  obtain ⟨v, hloop, hcont⟩ :=
    cartesian_product_loop0_eq inst hclone sequences.val _ hremIter [] _ hpre
      (by
        intro k hk
        simpa using hprod k hk)
      (by simpa using hlen)
  exact ⟨v, hloop, hcont⟩

/-! ## §5 The group `build_transitions_for_product` starts from -/

/-- The empty transition group (`AutomataTransitionsGroup::spawn_new`): empty index map,
empty transition list.  These are the two facts `loop3_rules_spec`'s induction needs at its
starting point (`MapWF` and `groupRules ρ g = []`), plus the capacity of the list. -/
theorem spawn_new_eq (n : Option Std.Usize) :
    automata.rule_generator.AutomataTransitionsGroup.spawn_new n =
      Result.ok
        { num_states := n,
          transitions_map := { entries := [] },
          transitions := alloc.vec.Vec.new automata.rule_generator.AutomataTransition } := by
  simp [automata.rule_generator.AutomataTransitionsGroup.spawn_new,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new, Aeneas.Std.bind_ok]

theorem spawn_new_rules (ρ : SingleTapeCompilation.Remap) (n : Option Std.Usize) :
    groupRules ρ
      { num_states := n, transitions_map := { entries := [] },
        transitions := alloc.vec.Vec.new automata.rule_generator.AutomataTransition } = [] := by
  simp only [groupRules, groupTransitions]
  rfl

theorem spawn_new_mapWF (n : Option Std.Usize) :
    MapWF
      { num_states := n, transitions_map := { entries := [] },
        transitions := alloc.vec.Vec.new automata.rule_generator.AutomataTransition } := by
  intro k v hk
  simp at hk

/-! ## §6 The caller fold: the product's group is `app` folded over the combos

`build_transitions_for_product` spawns a *fresh* group, computes the combos, and runs
`loop3`.  This section applies `loop3_rules_spec` to that call: it removes the three
side conditions of the fold (`MapWF` and the two capacities), leaving the group's rules as
the `app`-fold over the combos in `specific_combos`.

What is left after this is the *semantic* half of residue 1 (see
`ProductFill`/`iteratedPairs`): identifying, for each combo, the emitted rule with
`ruleFor tapes P a` for the assignment the combo denotes. -/
theorem not_mem_nil_or {α : Type _} {a : α} {p : Prop} : (a ∈ ([] : List α) ∨ p) ↔ p :=
  ⟨fun h => h.elim (fun h' => absurd h' List.not_mem_nil) id, Or.inr⟩

/-- **The group `build_transitions_for_product` builds, as a fold of `app`.**  Given the two
residues of the combo step (`ComboStepTotal`, `ComboStep` for `ComboAppSpecs.app`) and the
per-combo `RemapTermsBounded`/`WritesOk`, the fresh group that `loop3` produces carries exactly
the rules `app` of the combos it walked. -/
theorem loop3_fresh_rules
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    {pwm : automata.product_writes_map.ProductWritesMap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {ρ : SingleTapeCompilation.Remap}
    (htrie : LoadProductsTotal pre)
    (htot : ComboStepTotal r rep pre pwm v b s pw)
    (hstep : ComboStep r rep pre pwm v b s pw
      (AutomataBuilder.ComboAppSpecs.app r rep pw) ρ)
    (l : List TermVec) (iter : alloc.vec.into_iter.IntoIter TermVec) (hiter : iter.val = l)
    (hrm : ∀ ts ∈ l, RemapTermsBounded r (alloc.vec.Vec.deref ts))
    (hrw : ∀ ts ∈ l, WritesOk pre pwm r pw (alloc.vec.Vec.deref ts))
    (hcap : l.length ≤ Std.Usize.max) :
    ∃ (g' : Group) (u' : alloc.vec.Vec MTP) (failure' : Option CTErr),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3 iter r pre
          pwm rep v b s
          { num_states := none, transitions_map := { entries := [] },
            transitions := alloc.vec.Vec.new ATr }
          pw (alloc.vec.Vec.new MTP) none
        = Result.ok (g', u', failure') ∧
      MapWF g' ∧
      (failure' = none →
        ∀ R : SRule, R ∈ groupRules ρ g' ↔
          ∃ ts ∈ l,
            R ∈ (AutomataBuilder.ComboAppSpecs.app r rep pw (alloc.vec.Vec.deref ts)).filterMap
              (toSRuleA ρ)) := by
  obtain ⟨g', u', f', hloop, hwf, -, -, himp, -⟩ :=
    loop3_rules_spec htrie htot hstep l iter hiter hrm hrw
      { num_states := none, transitions_map := { entries := [] },
        transitions := alloc.vec.Vec.new ATr }
      (alloc.vec.Vec.new MTP) none (spawn_new_mapWF none)
      (by
        simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil, Nat.zero_add]
        exact hcap)
      (by
        simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil, Nat.zero_add]
        exact hcap)
  refine ⟨g', u', f', hloop, hwf, fun hf R => ?_⟩
  have h := himp rfl hf R
  rw [h, spawn_new_rules ρ none, not_mem_nil_or]

/-! ## §7 Residue 1c: the semantic half, stated once

`loop3_fresh_rules` reduces the product's group to "the `app`-fold over `specific_combos`".
`ProductFill` (in `CompileTapesFold`) asks for `ruleFor tapes P a` instead, over the pairs
`iteratedPairs` keeps.  The remaining obligation is therefore a statement about *what a combo
denotes*: each combo `ts` is one remapped term per offset, and it must denote an assignment
`a : Pos → StatePath` such that

* its emitted term list is `P`'s terms at the paths of `a` (item (i) of the residue), and
* its emitted output state is `idOf ρ (applyWritesToPath tapes (a 0) P.writes)` — the model
  side of `reassign_state_path` + `remap`, where `WritesOk`'s `cpw = pw` half supplies "the
  writes are the product's own" (item (ii));

under `ComboWellFormed` (the representability gate: `is_representable` must accept the
product the combo remaps to — the step *silently* skips a combo it cannot represent and pushes
it onto `unrepresentable_products`, which the caller turns into
`all_unrepresentable_products`, so a *successful* compile supplies this).

The model's side of item (i) is now faithful: `SingleTapeCompilation.ruleFor` /
`compiledRule` emit **one input term per offset** (in first-occurrence order, the order the
Aeneas model of `offset_tape_states_map` holds them — see `SingleTapeCompilation` §2b), like
the transition the
compiler builds (`SingleTapeCompilationRemap.transitionOf`), see
`ruleTermsOf`/`offsetsOf` there and the acceptance test `exampleRule_eq_ruleFor`.

That is the predicate below, quantified over the `specific_combos` list the prelude computes.
Nothing about it is structural: it needs the value forms of `build_transitions_for_product_loop0`
(the offset → states map), `loop1` (the whitelist merge), `loop2` (the per-offset term lists) and
`cartesian_product_eq` (this module, §3) to know *which* `l` it is applied to. -/
def ComboWellFormed (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (rep : automata.multi_tape_builder.RepresentabilityIndex) (ts : TermSlice) : Prop :=
  ∀ ps, AutomataBuilder.RemapTermsSpecs.remapTermsRes r ts.val = .Ok ps →
    AutomataBuilder.ComboAppSpecs.isRepr rep
      (AutomataBuilder.RemapTermsSpecs.mergeTerms ps) = true

def ComboRulesMatch (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (rep : automata.multi_tape_builder.RepresentabilityIndex)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (ρ : SingleTapeCompilation.Remap) (tapes : TapeOrder) (products : List MProduct)
    (asg : Assignments) (P : MProduct) (l : List TermVec) : Prop :=
  (∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts)) →
  ∀ R : SRule,
    (∃ ts ∈ l,
        R ∈ (AutomataBuilder.ComboAppSpecs.app r rep pw (alloc.vec.Vec.deref ts)).filterMap
          (toSRuleA ρ)) ↔
      ∃ a : Pos → StatePath,
        (P, a) ∈ iteratedPairs tapes products asg ∧ ruleFor tapes P a = some R

/-- **The semantic half gives `ProductFill`**, given the group is the `app`-fold over `l`. -/
theorem productFill_of_comboRulesMatch {ρ : SingleTapeCompilation.Remap} {tapes : TapeOrder}
    {products : List MProduct} {asg : Assignments} {P : MProduct} {G : Group}
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {l : List TermVec}
    (hgroup : ∀ R : SRule, R ∈ groupRules ρ G ↔
      ∃ ts ∈ l,
        R ∈ (AutomataBuilder.ComboAppSpecs.app r rep pw (alloc.vec.Vec.deref ts)).filterMap
          (toSRuleA ρ))
    (hcorr : ComboRulesMatch r rep pw ρ tapes products asg P l)
    (hwf : ∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts)) :
    AutomataBuilder.CompileTapesFold.ProductFill ρ tapes products asg P G :=
  fun R => (hgroup R).trans (hcorr hwf R)

/-- **Residue 1, product level**: `build_transitions_for_product`'s group satisfies
`ProductFill`, modulo the two combo-step residues (`ComboStepTotal`, `ComboStep`), the per-combo
`RemapTermsBounded`/`WritesOk`, and the semantic residue `ComboRulesMatch`. -/
theorem productFill_of_loop3_fresh
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {rep : automata.multi_tape_builder.RepresentabilityIndex}
    {pre : automata.multi_tape_product_trie.MultiTapeProductTrie}
    {pwm : automata.product_writes_map.ProductWritesMap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global}
    {ρ : SingleTapeCompilation.Remap} {tapes : TapeOrder} {products : List MProduct}
    {asg : Assignments} {P : MProduct}
    (htrie : LoadProductsTotal pre)
    (htot : ComboStepTotal r rep pre pwm v b s pw)
    (hstep : ComboStep r rep pre pwm v b s pw
      (AutomataBuilder.ComboAppSpecs.app r rep pw) ρ)
    (l : List TermVec) (iter : alloc.vec.into_iter.IntoIter TermVec) (hiter : iter.val = l)
    (hrm : ∀ ts ∈ l, RemapTermsBounded r (alloc.vec.Vec.deref ts))
    (hrw : ∀ ts ∈ l, WritesOk pre pwm r pw (alloc.vec.Vec.deref ts))
    (hcap : l.length ≤ Std.Usize.max)
    (hcorr : ComboRulesMatch r rep pw ρ tapes products asg P l)
    (hwf : ∀ ts ∈ l, ComboWellFormed r rep (alloc.vec.Vec.deref ts)) :
    ∃ (g' : Group) (u' : alloc.vec.Vec MTP) (failure' : Option CTErr),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3 iter r pre
          pwm rep v b s
          { num_states := none, transitions_map := { entries := [] },
            transitions := alloc.vec.Vec.new ATr }
          pw (alloc.vec.Vec.new MTP) none
        = Result.ok (g', u', failure') ∧
      (failure' = none →
        AutomataBuilder.CompileTapesFold.ProductFill ρ tapes products asg P g') := by
  obtain ⟨g', u', f', hloop, -, hrules⟩ :=
    loop3_fresh_rules htrie htot hstep l iter hiter hrm hrw hcap
  exact ⟨g', u', f', hloop,
    fun hf => productFill_of_comboRulesMatch (hrules hf) hcorr hwf⟩

end AutomataBuilder.CompileTapesCombos
