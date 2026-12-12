/-
The overlap relation's **chaining insertion**: the inner loops of `TapeOverlaps::insert_overlaps_for`
add, for every (target-row) triple `(tgt, z, k)`, the chained triple `(src, z, off + k)`.

Why this is the missing piece (session 53's handover, item 1): the analysis' round only ever
establishes *direct* triples `(term state, written state, -.position)` (`TapeOverlapsTripleRoundSpecs.
triple_round_written`), i.e. pairs whose first component is one of a product's **input** states.
The `RemapInvariants.href_of_genList_mem` residue needs, instead, pairs of *written* states -- the
combo path's images under a product's write table -- and those are not inserted directly.  They are
inserted by `insert_overlaps_for`'s *chaining*: when the source is a written state `⟨n1, v1⟩` and
the target is an input state `x` whose row holds a previously established triple `(x, ⟨n2, v2⟩, 0)`,
the loop inserts `(⟨n1, v1⟩, ⟨n2, v2⟩, 0)`.

The code (`tape_overlaps.rs:369-432`) iterates the target's row offsets (`insert_overlaps_for_loop0`),
and for each offset iterates the slot's states (`…_loop0_loop3`), inserting `(src, z, off + k)` into
`(src, off + k)` (and the mirror `(z, src, -off)`).  The module proves the first direction, which is
the one the round's call order needs (`propagate_overlap`'s second call has the written state as the
*source*).

| lemma | content |
|---|---|
| `slotVec_collect` (§1) | the loop's snapshot of a slot (`BTreeSet::iter().map(|x| *x).collect()`) is exactly the slot's element list |
| `MutexL` / `HTME_of_MutexL` (§2) | the loop's own (inline) mutual-exclusion test, and that it implies `has_tape_mutual_exclusion = ok false` |
| **`insertOverlapsForLoop3_ins`** (§2) | the inner state loop inserts `(src, w, sso)` for every state `w` of its snapshot, unless the same-tape mutual exclusion applies |
| `add_ok_val` (§3) | the value of a successful `i64` addition (the loop's `off + k`) |
| **`insertOverlapsForLoop0_ins`** (§3) | the offset loop: a triple `(tgt, z, k)` of the relation, at a `k` the loop walks and with `off + k` inside the window, yields `(src, z, off + k)` |
| `keysVec_collect` / `mem_keys_of_lookupBy` (§4) | the offsets snapshot (`BTreeMap::keys().map(..).collect()`) is the row's key list, and a triple's offset is one of them |
| `touchState_row_self` (§4) | `touch_state`'s write-back hands the row back unchanged (so the keys snapshot is *that* row) |
| **`insert_overlaps_for_ins`** (§4) | `insert_overlaps_for` inserts the chained triple `(src, z, off + k)` |
| **`propagate_overlap_ins`** (§5) | `propagate_overlap` chains through the *source's* row: `(S, z, k)` gives `(T, z, -.off + k)`, i.e. the written state as the source — the shape the round's chain needs |

### What is next (the round level)

`propagate_overlap_ins` is the leaf the round's chain consumes.  What remains is to route it
through `MultiTapeBuilder.transition_overlaps`, in the same shape as
`TapeOverlapsTripleRoundSpecs.triple_round_written` but with the chained triple as the conclusion:

* `transitionLoop0Loop0Loop0_chain`, `transitionLoop0Loop0_chain`, `transitionLoop0_chain` — the
  three insertion loops with a `propagate_overlap_ins` conclusion instead of the direct triple
  (the existing modules' `∀ s x o, Triple … → Triple …` conjunct gives the "the triple is still in
  the relation at the current iteration" half the chain needs);
* the same assembly as `triple_round_written` for the deletions
  (`transitionLoop1_triple`, needs the chained pair's endpoints not to be disappeared states) and
  the whitelist (`NotRemoved`, with the pair as a variable rather than the term's own pair);
* then the `RemapInvariants.href_of_genList_mem` residue: with `T` the product's written state on
  tape `n1`, `S` the term state of the product's term on tape `n2`, `z` the written state on tape
  `n2` (the previous round's `triple_round_written` at offset `0`), the chain gives
  `Triple M ⟨n1, pw n1⟩ ⟨n2, pw n2⟩ 0` — the pair of `genList` paths' images.  `genList`'s
  membership then also needs the write images to be in the *whitelist* cell sets (`cellStates`),
  which is the `mtsm` layer's residue, not this one's.
-/
import AutomataBuilder.TapeOverlapsTripleInsertSpecs
import AutomataBuilder.BuildRemapStatePathsLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet memB memB_iff)
open AutomataBuilder.BTreeEntrySpecs (entryIndexBy)
open AutomataBuilder.TapeOverlapsTripleSpecs (eqI64_iff)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs
  (Triple slot triple_slot_iff touch_triple_slot_iff touchBack_triple_self_iff
   touchBack_triple_idem touchBack_triple validate_triple insertOverlapsFor_mono
   insert_direct_overlap_triple insert_direct_overlap_triple_preserve
   insertOverlapsForLoop3_triple)

namespace AutomataBuilder.TapeOverlapsTripleChainSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev IV := alloc.vec.into_iter.IntoIter MTState
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion

/-! ## §1 The slot snapshot the loop's inner loop walks

`insert_overlaps_for_loop0`'s body snapshots the slot at the offset it is about to chain through:

```rust
let prev_target_overlap_states: Vec<MultiTapeState> = self.touch(target_state, target_state_offset)
    .iter().map(|x| *x).collect();
```

which Aeneas turns into `BTreeSet::iter` → `Iterator::map` (with the identity closure
`insert_overlaps_for::closure_1`) → `Iterator::collect` at `Vec`.  `slotVec_collect` is its value:
the vector's elements are the set's elements, in order. -/

abbrev SetIterMT := alloc.collections.btree.set.Iter MTState
abbrev SetIterInstMT : core.iter.traits.iterator.Iterator SetIterMT MTState :=
  alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (T := MTState)
abbrev Clos := automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1
abbrev ClosInst : core.ops.function.FnMut Clos MTState MTState :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState
abbrev MapMT := core.iter.adapters.map.Map SetIterMT Clos
abbrev MapInst : core.iter.traits.iterator.Iterator MapMT MTState :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := SetIterMT) (F := Clos) (B := MTState) (Clause0_Item := MTState) SetIterInstMT ClosInst

/-- The identity closure the `map` adapter runs. -/
theorem closCall (x : MTState) : ClosInst.call_mut () x = Result.ok (x, ()) := by
  simp [ClosInst, Clos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut]

theorem MapMT_next_cons (x : MTState) (rest : List MTState) :
    MapInst.next ({ iter := { elems := x :: rest }, f := () } : MapMT)
      = Result.ok (some x, { iter := { elems := rest }, f := () }) := by
  simp [MapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    ClosInst, Clos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut]

theorem MapMT_next_nil :
    MapInst.next ({ iter := { elems := [] }, f := () } : MapMT)
      = Result.ok (none, { iter := { elems := [] }, f := () }) := by
  simp [MapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    ClosInst, Clos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0MultiTapeStateMultiTapeState.call_mut]

/-- **The fold** over the map adapter collects exactly the slot's elements. -/
theorem iterToList_map (es acc : List MTState) :
    alloc.vec.FromIteratorVec.iterToList MapInst
        ({ iter := { elems := es }, f := () } : MapMT) acc
      = Result.ok (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => rw [alloc.vec.FromIteratorVec.iterToList.eq_1, MapMT_next_nil]; simp
  | cons x rest ih =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, MapMT_next_cons]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih]
    simp

/-- **The slot snapshot**: the vector the loop's inner loop walks holds exactly the slot's
elements. -/
theorem slotVec_collect (es : List MTState) (hlen : es.length ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec MTState,
      core.iter.traits.iterator.Iterator.collect.default MapInst
        (core.iter.traits.collect.FromIteratorVec MTState)
        ({ iter := { elems := es }, f := () } : MapMT) = Result.ok v ∧ v.val = es := by
  refine ⟨alloc.vec.Vec.from es hlen, ?_, by simp [alloc.vec.Vec.from_val]⟩
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
    Aeneas.Std.bind_ok]
  rw [iterToList_map]
  simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok]
  rw [dif_pos hlen]




/-! ## §2 The inner (state) loop inserts its chained triples

`insert_overlaps_for_loop0_loop3` walks the slot snapshot and, at the offset `sso` the outer loop
derived, writes `(src, w, sso)` for every `w` of the snapshot — either because `w` is already there
(the `contains` test) or by `insert_direct_overlap`.  The only way it does *not* is the same-tape
mutual exclusion, which is the `MutexL` hypothesis.

`MutexL` is the loop's own inline test (`tape_overlaps.rs:405-409`); `has_tape_mutual_exclusion`
says the same thing in a different order, and `HTME_of_MutexL` is the translation (`scs1` and `scs`
are the same value at every call site — `insert_overlaps_for` passes `source_state.tape_cell_state`
for both — which is the `hcs` hypothesis). -/

/-- The loop's inline mutual-exclusion test, at the offset it is inserting at. -/
def MutexL (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState) : Bool :=
  if sso = 0#i64 then (if w.tape_cell_state != scs then w.tape_no = i else false) else false

/-- `MutexL` is `has_tape_mutual_exclusion` written the way the loop computes it. -/
theorem HTME_of_MutexL (i : Std.U16) (scs : Std.U32) (sso : Std.I64) (w : MTState)
    (h : MutexL i scs sso w = false) :
    HTME ⟨i, scs⟩ w sso = Result.ok false := by
  unfold MutexL at h
  unfold HTME automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  by_cases hs : sso = 0#i64
  · rw [if_pos hs] at h
    by_cases hc : (w.tape_cell_state != scs) = true
    · rw [if_pos hc] at h
      have hne : w.tape_no ≠ i := by simpa using h
      have hne' : i ≠ w.tape_no := fun he => hne he.symm
      simp [hne']
    · have hc' : (w.tape_cell_state != scs) = false := by
        cases hv : (w.tape_cell_state != scs) <;> simp_all
      have hcs : w.tape_cell_state = scs := by simpa [bne_iff_ne] using hc'
      by_cases hi : i = w.tape_no
      · simp [hi, hcs]
      · simp [hi]
  · rw [if_neg hs] at h
    by_cases hi : i = w.tape_no
    · subst hi
      by_cases hc : (scs != w.tape_cell_state) = true
      · have hne : scs ≠ w.tape_cell_state := by simpa [bne_iff_ne] using hc
        simp [hs, hne]
      · simp [hc]
    · simp [hi]

/-- **The inner loop inserts its chained triples**: for every state `w` of the snapshot that is not
mutually exclusive with the source at the offset, the result holds `(src, w, sso)`, where
`src = ⟨i, scs⟩` is the loop's source state. -/
theorem insertOverlapsForLoop3_ins (i : Std.U16) (scs : Std.U32) (off sso : Std.I64)
    (scs1 : Std.U32) (hcs : scs1 = scs) :
    ∀ (l : List MTState), ∀ (iter : IV), iter.val = l →
      ∀ (oi : Bool) (self : TO) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter self i scs off
            scs1 oi sso = Result.ok r →
      ∀ w : MTState, w ∈ l → MutexL i scs1 sso w = false → Triple r.1 ⟨i, scs⟩ w sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self r h w hw
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil iter hiter, Aeneas.Std.bind_ok,
      Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    exact absurd hw (by simp)
  | cons x tl ih =>
    intro iter hiter oi self r h w hw hmx
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := v1
    obtain ⟨b, hb, h3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    -- one iteration: the recursive call, plus the head's triple *given* the head is mutex-free
    have hstep : ∃ (self' : TO) (oi' : Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 it1 self' i scs off
            scs1 oi' sso = Result.ok r ∧
        (MutexL i scs1 sso x = false → Triple self' ⟨i, scs⟩ x sso) := by
      cases b with
      | true =>
        have hxin : x ∈ bs.elems :=
          ((AutomataBuilder.BuildRemapStatePathsSpecs.btreeSet_contains_mtState bs x true).mp
            hb).mp rfl
        exact ⟨tb bs, oi, h3, fun _ =>
          (touchBack_triple_self_iff self ⟨i, scs⟩ sso bs tb h1 bs x).mpr hxin⟩
      | false =>
        obtain ⟨v2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h3
        obtain ⟨self1, iter2, tgt1, hme⟩ := v2
        have h4' : (if sso = 0#i64 then
            (do
              let (v, b1) ← (if x.tape_cell_state != scs1 then
                  (let self2 := tb bs
                   Result.ok (self2, (x.tape_no = i : Bool)))
                else (let self2 := tb bs
                      Result.ok (self2, false)))
              Result.ok (v, it1, x, b1))
          else
            (let self2 := tb bs
             Result.ok (self2, it1, x, false))) = Result.ok (self1, iter2, tgt1, hme) := h4
        -- what the iteration computed: the target state, the iterator, and the mutex flag
        have hcomp : tgt1 = x ∧ iter2 = it1 ∧ hme = MutexL i scs1 sso x := by
          have hM : MutexL i scs1 sso x =
              (if sso = 0#i64 then
                (if x.tape_cell_state != scs1 then (x.tape_no = i : Bool) else false) else false) := rfl
          split at h4'
          · next h0 =>
            obtain ⟨v3, h6, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4'
            obtain ⟨tto, bb1⟩ := v3
            have h7' := Result.ok_injective h7
            refine ⟨congrArg (fun p => p.2.2.1) h7'.symm,
              congrArg (fun p => p.2.1) h7'.symm, ?_⟩
            have hbb : hme = bb1 := congrArg (fun p => p.2.2.2) h7'.symm
            rw [hM, hbb]
            simp only [h0, if_true]
            split at h6
            · next hne =>
              have hb1 : bb1 = (x.tape_no = i : Bool) :=
                (congrArg Prod.snd (Result.ok_injective h6)).symm
              rw [hb1]
              simp [hne]
            · next hne =>
              have hb1 : bb1 = false :=
                (congrArg Prod.snd (Result.ok_injective h6)).symm
              rw [hb1]
              simp [hne]
          · next h0 =>
            have h4'' := Result.ok_injective h4'
            refine ⟨congrArg (fun p => p.2.2.1) h4''.symm,
              congrArg (fun p => p.2.1) h4''.symm, ?_⟩
            have hf : hme = false := (congrArg (fun p => p.2.2.2) h4'').symm
            rw [hM, hf]
            simp [h0]
        obtain ⟨htgt1, hiter2, hmeEq⟩ := hcomp
        have h5' : (if hme = true then
              automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self1 i scs
                off scs1 oi sso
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
              let i1 ← -. off
              let (b3, self4) ← (touch_back1 bs1).insert_direct_overlap tgt1
                ({ tape_no := i, tape_cell_state := scs } : MTState) i1
              let self5 ← self4.validate_mutual_overlaps_for
                ({ tape_no := i, tape_cell_state := scs } : MTState)
              self5.validate_symmetric_overlaps_for
                ({ tape_no := i, tape_cell_state := scs } : MTState)
              automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0_loop3 iter2 self5 i scs
                off scs1 ((oi || b1) || b3) sso) = Result.ok r := h5
        by_cases hmeT : hme = true
        · refine ⟨self1, oi, ?_, ?_⟩
          · rw [hmeT] at h5'
            simp only [eq_self_iff_true, if_true] at h5'
            rw [← hiter2]
            exact h5'
          · intro hmxh
            exfalso
            have hT : MutexL i scs1 sso x = true := by rw [← hmeEq, hmeT]
            rw [hmxh] at hT
            exact absurd hT (by simp)
        · have hmeF : hme = false := by
            cases hv : hme <;> simp_all
          
          rw [hmeF] at h5'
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
          have hchain : MutexL i scs1 sso x = false → Triple self5 ⟨i, scs⟩ x sso := by
            intro hmxh
            have hmxf : MutexL i scs sso x = false := by
              rw [← hcs]
              exact hmxh
            have hhtm : HTME ⟨i, scs⟩ x sso = Result.ok false :=
              HTME_of_MutexL i scs sso x hmxf
            have hhtm1 : HTME ⟨i, scs⟩ tgt1 sso = Result.ok false := by
              rw [htgt1]
              exact hhtm
            have h2' : Triple self2 ⟨i, scs⟩ tgt1 sso :=
              insert_direct_overlap_triple self1 ⟨i, scs⟩ tgt1 sso hhtm1 (b1, self2) h6
            have h3' : Triple (tb1 bs1) ⟨i, scs⟩ tgt1 sso :=
              (touchBack_triple_idem self2 ⟨i, scs⟩ sso bs1 tb1 h8 ⟨i, scs⟩ tgt1 sso).mpr h2'
            have h4'' : Triple self4 ⟨i, scs⟩ tgt1 sso :=
              insert_direct_overlap_triple_preserve (tb1 bs1) tgt1 ⟨i, scs⟩ i1 (b3, self4) h16
                ⟨i, scs⟩ tgt1 sso h3'
            have h5'' : Triple self5 ⟨i, scs⟩ tgt1 sso :=
              validate_triple self4 ⟨i, scs⟩ self5 h18 ⟨i, scs⟩ tgt1 sso h4''
            rw [htgt1] at h5''
            exact h5''
          obtain ⟨u', hvs, h20⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h19
          exact ⟨self5, ((oi || b1) || b3), by rw [← hiter2]; exact h20, hchain⟩
    obtain ⟨self', oi', heq, htri⟩ := hstep
    rcases List.mem_cons.mp hw with heq2 | hw'
    · rw [heq2] at hmx ⊢
      exact insertOverlapsForLoop3_triple i scs off scs1 sso tl it1 hval oi' self' r heq
        ⟨i, scs⟩ x sso (htri hmx)
    · exact ih it1 hval oi' self' r heq w hw' hmx


/-! ## §3 The offset loop chains the target's own row

`insert_overlaps_for_loop0` walks the *target's* row offsets.  At the offset `k` that a triple
`(tgt, z, k)` of the relation names, and provided the shifted offset `off + k` is inside the
`propagate_overlap` window, the body touches the target at `k` (so its slot snapshot holds `z`) and
runs the inner loop of §2 at `off + k`, which inserts `(src, z, off + k)`. -/

/-- The value of a successful scalar addition. -/
theorem add_ok_val {ty : IScalarTy} {x y z : IScalar ty}
    (h : (x + y : Result (IScalar ty)) = Result.ok z) : z.val = x.val + y.val := by
  have hh := IScalar.add_equiv x y
  rw [h] at hh
  simp only [IScalar.inBounds, and_assoc] at hh
  rcases hh with ⟨-, -, hz, -⟩
  exact hz

/-- **The offset loop inserts the chained triples**: for a triple `(tgt, z, k)` of the relation, if
the shifted offset `off + k = sso` is inside the window and mutex-free, the result holds
`(src, z, sso)`. -/
theorem insertOverlapsForLoop0_ins (i : Std.U16) (scs scs1 : Std.U32) (off mn mx sso : Std.I64)
    (hcs : scs1 = scs) :
    ∀ (l : List Std.I64), ∀ (iter : alloc.vec.into_iter.IntoIter Std.I64), iter.val = l →
      ∀ (oi : Bool) (self : TO) (tgt : MTState) (r : TO × Bool),
        automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0 iter self i scs tgt off
            (some mn) (some mx) scs1 oi = Result.ok r →
      ∀ (z : MTState) (k : Std.I64), k ∈ l → Triple self tgt z k →
        ((off + k : Result Std.I64) = Result.ok sso) →
        mn.val ≤ sso.val → sso.val ≤ mx.val →
        MutexL i scs1 sso z = false →
        Triple r.1 ⟨i, scs⟩ z sso := by
  intro l
  induction l with
  | nil =>
    intro iter hiter oi self tgt r h z k hk htri hss hb1 hb2 hmx
    exact absurd hk (by simp)
  | cons x tl ih =>
    intro iter hiter oi self tgt r h z k hk htri hss hb1 hb2 hmx
    obtain ⟨it1, hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.insert_overlaps_for_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨sso', hss', hr1⟩ :=
      AutomataBuilder.ResultLaws.bind_eq_ok (x := (off + x : Result Std.I64)) h
    rcases List.mem_cons.mp hk with hxk | hk'
    · -- the head *is* the triple's offset: the body runs, and the inner loop chains
      cases hxk
      have hsso : sso' = sso := Result.ok_injective (hss'.symm.trans hss)
      split at hr1
      · next hlt =>
        exfalso
        rw [hsso] at hlt
        exact absurd hlt (by simpa [not_lt] using hb1)
      · next hlt =>
        split at hr1
        · next hgt =>
          exfalso
          rw [hsso] at hgt
          exact absurd hgt (by simpa [not_lt] using hb2)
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
          have hi1 : i1 = ({ elems := bs1.elems } : SetIterMT) :=
            Result.ok_injective (by rw [← h5]; rfl)
          have hm : m = ({ iter := i1, f := () } : MapMT) :=
            Result.ok_injective (by rw [← h7]; rfl)
          have hprev : prev.val = bs1.elems := by
            have h9' := h9
            simp only [core.iter.traits.iterator.Iterator.collect.default,
              core.iter.traits.collect.IntoIterator.Blanket,
              core.iter.traits.collect.IntoIterator.Blanket.into_iter,
              core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
              Aeneas.Std.bind_ok] at h9'
            rw [hm, hi1, iterToList_map] at h9'
            simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok] at h9'
            split at h9'
            · next hle =>
              have hp : prev = alloc.vec.Vec.from bs1.elems hle := (Result.ok_injective h9').symm
              rw [hp]
              simp [alloc.vec.Vec.from_val]
            · next hgt => exact absurd h9' (by simp)
          have hiter2 : iter2 = prev := Result.ok_injective (by rw [← h11]; rfl)
          have htri1 : Triple (tb bs) tgt z x :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 tgt z x).mpr htri
          have hmem : z ∈ bs1.elems :=
            (touch_triple_slot_iff (tb bs) tgt x bs1 tb1 h3 z).mp htri1
          have hmem' : z ∈ iter2.val := by
            rw [hiter2]
            exact hprev ▸ hmem
          have hmx' : MutexL i scs1 sso' z = false := by
            rw [hsso]
            exact hmx
          have hchain : Triple self2 ⟨i, scs⟩ z sso' :=
            insertOverlapsForLoop3_ins i scs off sso' scs1 hcs iter2.val iter2 rfl oi (tb1 bs1)
              (self2, oi1) h13 z hmem' hmx'
          rw [hsso] at hchain
          exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsForLoop0_some_triple
            i scs off tgt mn mx scs1 tl it1 hval oi1 self2 r h14 ⟨i, scs⟩ z sso hchain
    · -- another offset of the row: the loop recurses with the triple untouched
      split at hr1
      · next hlt => exact ih it1 hval oi self tgt r hr1 z k hk' htri hss hb1 hb2 hmx
      · next hlt =>
        split at hr1
        · next hgt => exact ih it1 hval oi self tgt r hr1 z k hk' htri hss hb1 hb2 hmx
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
          have htri1 : Triple (tb bs) tgt z k :=
            (touchBack_triple_idem self ⟨i, scs⟩ sso' bs tb h1 tgt z k).mpr htri
          have htri2 : Triple (tb1 bs1) tgt z k :=
            (touchBack_triple_idem (tb bs) tgt x bs1 tb1 h3 tgt z k).mpr htri1
          have htri3 : Triple self2 tgt z k :=
            insertOverlapsForLoop3_triple i scs off scs1 sso' iter2.val iter2 rfl oi (tb1 bs1)
              (self2, oi1) h13 tgt z k htri2
          exact ih it1 hval oi1 self2 tgt r h14 z k hk' htri3 hss hb1 hb2 hmx



/-! ## §4 The offsets snapshot, and the offsets loop at the function level

`insert_overlaps_for` snapshots the *target's row keys* the same way §1 snapshots a slot:
`BTreeMap::keys().map(|k| *k).collect()`.  `keysVec_collect` is its value, and
`mem_keys_of_lookupBy` is the fact that ties a triple's offset to a key of the row (so the loop
really does walk the offset the triple names). -/

abbrev KeysIter := alloc.collections.btree.map.Keys Std.I64 MTSSet
abbrev KeysInstMT : core.iter.traits.iterator.Iterator KeysIter Std.I64 :=
  alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK
    (K := Std.I64) (V := MTSSet)
abbrev KClos := automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure
abbrev KClosInst : core.ops.function.FnMut KClos Std.I64 Std.I64 :=
  automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64I64
abbrev KMapMT := core.iter.adapters.map.Map KeysIter KClos
abbrev KMapInst : core.iter.traits.iterator.Iterator KMapMT Std.I64 :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := KeysIter) (F := KClos) (B := Std.I64) (Clause0_Item := Std.I64) KeysInstMT KClosInst

theorem KClos_call (x : Std.I64) : KClosInst.call_mut () x = Result.ok (x, ()) := by
  simp [KClosInst, KClos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64I64.call_mut]

theorem KMap_next_cons (x : Std.I64) (rest : List Std.I64) :
    KMapInst.next ({ iter := { keys := x :: rest }, f := () } : KMapMT)
      = Result.ok (some x, { iter := { keys := rest }, f := () }) := by
  simp [KMapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    KeysInstMT, alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    KClosInst, KClos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64I64.call_mut]

theorem KMap_next_nil :
    KMapInst.next ({ iter := { keys := [] }, f := () } : KMapMT)
      = Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp [KMapInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    KeysInstMT, alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    KClosInst, KClos,
    automata.tape_overlaps.TapeOverlaps.insert_overlaps_for.closure.Insts.CoreOpsFunctionFnMutTupleShared0I64I64.call_mut]

theorem iterToList_keys (es acc : List Std.I64) :
    alloc.vec.FromIteratorVec.iterToList KMapInst
        ({ iter := { keys := es }, f := () } : KMapMT) acc
      = Result.ok (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => rw [alloc.vec.FromIteratorVec.iterToList.eq_1, KMap_next_nil]; simp
  | cons x rest ih =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, KMap_next_cons]
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
    rw [ih]
    simp

/-- **The offsets snapshot**: the vector `insert_overlaps_for` iterates holds exactly the target
row's offsets. -/
theorem keysVec_collect (es : List Std.I64) (hlen : es.length ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec Std.I64,
      core.iter.traits.iterator.Iterator.collect.default KMapInst
        (core.iter.traits.collect.FromIteratorVec Std.I64)
        ({ iter := { keys := es }, f := () } : KMapMT) = Result.ok v ∧ v.val = es := by
  refine ⟨alloc.vec.Vec.from es hlen, ?_, by simp [alloc.vec.Vec.from_val]⟩
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
    Aeneas.Std.bind_ok]
  rw [iterToList_keys]
  simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok]
  rw [dif_pos hlen]

/-- **A triple's offset is one of its row's keys.** -/
theorem mem_keys_of_lookupBy {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) :
    ∀ {es : List (K × V)} {k : K} {v : V}, lookupBy eq k es = some v →
      k ∈ es.map (fun p => p.1) := by
  intro es
  induction es with
  | nil => intro k v h; simp [lookupBy] at h
  | cons kv rest ih =>
    intro k v h
    simp only [lookupBy] at h
    by_cases hc : eq kv.1 k = true
    · rw [if_pos hc] at h
      have hk : kv.1 = k := (heq kv.1 k).mp hc
      simp [hk]
    · rw [if_neg hc] at h
      exact List.mem_cons_of_mem _ (ih h)



/-- **`touch_state`'s write-back hands the row back unchanged**: after the write-back, the state's
row is exactly the map the caller filled in. -/
theorem touchState_row_self (self : TO) (st : MTState) (bm : OffMap) (back : OffMap → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch_state self st = Result.ok (bm, back))
    (bm' : OffMap) :
    lookupBy mtStateBEq st (back bm').overlaps.entries = some bm' := by
  cases hk : entryIndexBy mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_absent self st hk, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hrow : lookupBy mtStateBEq st self.overlaps.entries = none :=
      AutomataBuilder.WhitelistContentSpecs.lookupBy_none_of_entryIndexBy_none mtStateBEq
        AutomataBuilder.KeyEqSpecs.mtStateBEq_iff st hk
    simp only []
    rw [AutomataBuilder.WhitelistContentSpecs.lookupBy_append_none mtStateBEq st hrow]
    simp only [lookupBy, AutomataBuilder.TapeOverlapsTripleSpecs.mtStateBEq_self, reduceIte]
  | some p =>
    obtain ⟨bm0, i⟩ := p
    rw [AutomataBuilder.OverlapKeyLoopSpecs.touchState_present self st bm0 i hk,
      Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact AutomataBuilder.WhitelistContentSpecs.lookupBy_set_first_match mtStateBEq
      AutomataBuilder.KeyEqSpecs.mtStateBEq_iff st hk bm'

/-- **`insert_overlaps_for` inserts the chained triples.**  The target's row holds the triple's
offset (so the offsets snapshot walks it), the shifted offset is inside the window, and the pair is
mutex-free: then the result holds `(src, z, off + k)`. -/
theorem insert_overlaps_for_ins (self : TO) (src tgt : MTState) (off mn mx : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.insert_overlaps_for self src tgt off
      (some mn) (some mx) = Result.ok r)
    (z : MTState) (k sso : Std.I64) (htri : Triple self tgt z k)
    (hss : ((off + k : Result Std.I64) = Result.ok sso))
    (hb1 : mn.val ≤ sso.val) (hb2 : sso.val ≤ mx.val)
    (hmx : MutexL src.tape_no src.tape_cell_state sso z = false) :
    Triple r.2 src z sso := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bm, tsb⟩ := v1
  try simp only [] at h2
  obtain ⟨v2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨bm1, tsb1⟩ := v2
  obtain ⟨kvec, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨m, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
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
  show Triple self4 src z sso
  -- the triple survives the two `touch_state`s
  have hTa : Triple (tsb bm) tgt z k :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem self src bm tsb h1
      tgt z k).mpr htri
  have hTb : Triple (tsb1 bm1) tgt z k :=
    (AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchState_triple_idem (tsb bm) tgt bm1 tsb1 h3
      tgt z k).mpr hTa
  -- the offsets snapshot walks `k`
  have hrow : lookupBy mtStateBEq tgt (tsb1 bm1).overlaps.entries = some bm1 :=
    touchState_row_self (tsb bm) tgt bm1 tsb1 h3 bm1
  have hTbkeep : Triple (tsb1 bm1) tgt z k := hTb
  obtain ⟨om, os, hlk, hos, hmem⟩ := hTb
  have hom : om = bm1 := by
    rw [hrow] at hlk
    exact (Option.some.inj hlk).symm
  have hlook : lookupBy eqI64 k bm1.entries = some os := by
    rw [← hom]
    exact hos
  have hkkeys : k ∈ bm1.entries.map (fun p => p.1) :=
    mem_keys_of_lookupBy eqI64 eqI64_iff hlook
  have hkvec : Std.I64 := k
  have hkvecmem : k ∈ toset.val := by
    have hk2 : kvec = ({ keys := bm1.entries.map (fun p => p.1) } : KeysIter) :=
      Result.ok_injective (by rw [← h5]; rfl)
    have hm2 : m = ({ iter := kvec, f := () } : KMapMT) :=
      Result.ok_injective (by rw [← h7]; rfl)
    have h9' := h9
    simp only [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
      Aeneas.Std.bind_ok] at h9'
    rw [hm2, hk2, iterToList_keys] at h9'
    simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok] at h9'
    split at h9'
    · next hle =>
      have hp : toset = alloc.vec.Vec.from (bm1.entries.map (fun p => p.1)) hle :=
        (Result.ok_injective h9').symm
      rw [hp]
      simpa [alloc.vec.Vec.from_val] using hkkeys
    · next hgt => exact absurd h9' (by simp)
  have hitr : itr.val = toset.val := by
    have := h11
    rw [show (alloc.vec.IntoIteratorVec.into_iter toset) = Result.ok toset from rfl] at this
    exact congrArg (fun v => v.val) (Result.ok_injective this).symm
  -- the offsets loop inserts it
  have hloop : Triple self2 src z sso := by
    have hsrc : (⟨src.tape_no, src.tape_cell_state⟩ : MTState) = src := by
      obtain ⟨a, b⟩ := src
      rfl
    have := insertOverlapsForLoop0_ins src.tape_no src.tape_cell_state src.tape_cell_state
      off mn mx sso rfl toset.val itr hitr false (tsb1 bm1) tgt (self2, oi) h13 z k
      hkvecmem hTbkeep hss hb1 hb2 hmx
    rwa [hsrc] at this
  -- the tail of the function only grows slots
  have hfin : Triple self3 src z sso := by
    split at h17
    · next hb =>
      obtain h23' : self2 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h17)
      rw [← h23']
      exact hloop
    · next hb =>
      obtain ⟨v5, h23, h24⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h17
      obtain ⟨b1, self5⟩ := v5
      obtain ⟨self6, h25, h26⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h24
      have h3' : self6 = self3 := by
        simpa using congrArg Prod.fst (Result.ok_injective h26)
      rw [← h3']
      exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self5 src self6 h25
        src z sso
        (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insert_direct_overlap_triple_preserve
          self2 src tgt off (b1, self5) h23 src z sso hloop)
  exact AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self3 src self4 h19 src z sso
    hfin



/-- **`propagate_overlap` chains through the source's row.**  Its *second* `insert_overlaps_for`
call has the written state as the source and the term state as the target, so a triple
`(S, z, k)` of the relation — `S` being the term state, `z` the state the target's row holds at
`k` — makes the result hold `(T, z, -.off + k)`.  This is the shape the round's chain needs: `T` is
the product's written state and `z` the written state the previous round's triple put in `S`'s row
on `S`'s own tape. -/
theorem propagate_overlap_ins (self : TO) (S T : MTState) (off lo hi : Std.I64)
    (r : Bool × TO)
    (h : automata.tape_overlaps.TapeOverlaps.propagate_overlap self S T off lo hi = Result.ok r)
    (z : MTState) (k nOff sso : Std.I64) (htri : Triple self S z k)
    (hneg : (-. off : Result Std.I64) = Result.ok nOff)
    (hss : ((nOff + k : Result Std.I64) = Result.ok sso))
    (hb1 : lo.val ≤ sso.val) (hb2 : sso.val ≤ hi.val)
    (hmx : MutexL T.tape_no T.tape_cell_state sso z = false) :
    Triple r.2 T z sso := by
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
  have hmono : Triple self2 S z k :=
    AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self1 S self2 h3 S z k
      (AutomataBuilder.TapeOverlapsTripleInsertSpecs.insertOverlapsFor_mono self S T off lo hi
        (su, self1) h1 S z k htri)
  have hieq : i = nOff := Result.ok_injective (h7.symm.trans hneg)
  have hss' : ((i + k : Result Std.I64) = Result.ok sso) := by rw [hieq]; exact hss
  have hins : Triple self3 T z sso :=
    insert_overlaps_for_ins self2 T S i lo hi (tu, self3) h9 z k sso hmono hss' hb1 hb2 hmx
  have hfin : Triple self4 T z sso :=
    AutomataBuilder.TapeOverlapsTripleInsertSpecs.validate_triple self3 S self4 h11 T z sso hins
  have hr : r.2 = self4 := by
    have h14' : (if su = true then Result.ok (true, self4) else Result.ok (tu, self4))
        = Result.ok r := h14
    split at h14'
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
    · exact (congrArg Prod.snd (Result.ok_injective h14')).symm
  rw [hr]
  exact hfin

end AutomataBuilder.TapeOverlapsTripleChainSpecs
