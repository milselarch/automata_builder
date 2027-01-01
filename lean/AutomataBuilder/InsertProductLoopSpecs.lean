/-
**Chains of insertions from the code's own insert loops.**

Session 100 reduced the combo step's write residue (`hrw` in the two top-level theorems) to a
caller's product list (`MatchingWritesContentsSpecs.storedWritesCovered_of_inserts`):

    InsertsFrom t0 L pre,   t0 holds nothing,   ∀ p ∈ L, WritesIn pwm pw p
      ⟹ StoredWritesCovered pre pwm pw.

This module produces the first premise from the *code*.  Every trie in this crate is built by a
plain loop of `insert_product`, one product per iteration, so `InsertsFrom` is exactly such a
loop's value statement.  The loops covered here:

* `compile_tapes_loop1` — the loop that starts the endpoints' `pre` (a `Slice` of products,
  each inserted into the freshly spawned root, `compile_tapes`'s `preexisting_products_trie`);
* `propagate_to_prod_to_fsm_states_loop` — the FSM's own `all_products_trie` (a `Vec` into-iter
  loop; it also fills the per-product state lists, so its statement carries the room hypothesis
  of its totality proof).

The remaining loops of the same shape (`_insert_extended_products`, whose insert is guarded by
the writes map's own insert) compose with §0's `insertsFrom_append`; nothing in s100's residue
forces them, so they are not stated here.

Sections:

§0 `InsertsFrom`'s algebra: one step, and concatenation of chains;
§1 `insert_product` as a `@[step]` `dspec` — `InsertsFrom t [p]` (s100's `storedIn_insert_product`
   gives the contents half only, so the value half is the totality of `InsertProductTotalSpecs`);
§2 `compile_tapes_loop1`, by strong recursion on the iterator's remaining length;
§3 the residue from that loop, with the trie's provenance supplied;
§4 `propagate_to_prod_to_fsm_states_loop`, the same argument with the `Vec` into-iter view.
-/
import AutomataBuilder.InsertProductContentsSpecs
import AutomataBuilder.MatchingWritesContentsSpecs
import AutomataBuilder.LoopSpecsProof
import AutomataBuilder.InsertProductTotalSpecs
import AutomataBuilder.ResultLaws

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.InsertProductLoopSpecs

open AutomataBuilder.InsertProductContentsSpecs (InsertsFrom mem_or_storedIn_of_insertsFrom
  not_storedIn_empty)
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_length_pos remaining_succ
  remaining_eq_nil_of_ge)

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ProdMap := indexmap.map.IndexMap MTP (alloc.vec.Vec Std.Usize)
  std.hash.random.RandomState
abbrev VecU := alloc.vec.Vec Std.Usize
abbrev IntoIter := alloc.vec.into_iter.IntoIter MTP

/-- The empty node `MultiTapeProductTrie::spawn_root` builds: no products, no groups. -/
abbrev root : Trie := ⟨none, ⟨[]⟩, ⟨[]⟩⟩

/-! ## §0 `InsertsFrom`'s algebra -/

/-- One insertion is a chain of length one (in the direction the loops produce: the insert's
value exists). -/
theorem insertsFrom_single {t r : Trie} {p : MTP}
    (hr : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p
      = Result.ok r) :
    InsertsFrom t [p] r :=
  InsertsFrom.cons hr InsertsFrom.nil

/-- A one-element chain names its insertion. -/
theorem insert_ok_of_insertsFrom_single {t r : Trie} {p : MTP}
    (h : InsertsFrom t [p] r) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p = Result.ok r := by
  cases h with
  | cons hp hrest => cases hrest; exact hp

/-- **Chains concatenate**: `L1` then `L2` is one chain.  This is what turns a sequence of
loop runs (the spawn-root loop, then the extension loop) into one `InsertsFrom`. -/
theorem insertsFrom_append {t0 : Trie} {L1 : List MTP} {t1 : Trie}
    (h1 : InsertsFrom t0 L1 t1) :
    ∀ {L2 : List MTP} {t2 : Trie}, InsertsFrom t1 L2 t2 → InsertsFrom t0 (L1 ++ L2) t2 := by
  induction h1 with
  | nil => intro L2 t2 h2; exact h2
  | cons hp _ ih => intro L2 t2 h2; exact InsertsFrom.cons hp (ih h2)

/-- A chain of insertions into the empty root holds only products of its list. -/
theorem mem_of_insertsFrom_root {t : Trie} {L : List MTP}
    (h : InsertsFrom root L t) {mp : MTP}
    (hm : AutomataBuilder.LoadProductsContentsSpecs.StoredIn t mp) : mp ∈ L :=
  (mem_or_storedIn_of_insertsFrom h hm).resolve_right (not_storedIn_empty none mp)

/-! ## §1 `insert_product` as a step -/

/-- **`insert_product`, as a `dspec`**: the result is the input's chain plus this product.
The contents half is s100's `storedIn_insert_product`; what is added here is that the insertion
*lands* (`InsertProductTotalSpecs.insert_product_total`). -/
theorem insert_product_dspec (t : Trie) (p : MTP) :
    Std.WP.dspec (automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t p)
      (fun r => InsertsFrom t [p] r) := by
  obtain ⟨r, hr⟩ := AutomataBuilder.InsertProductTotalSpecs.insert_product_total t p
  rw [hr]
  simp only [Std.WP.dspec_ok]
  exact insertsFrom_single hr

/-! ## §2 `compile_tapes_loop1` -/

/-- The loop's recursive step, stated against the successor iterator: the trie it answers with
is one product further along the remaining list. -/
theorem compileTapesLoop1_inserts_aux :
    ∀ (n : Nat) (it : core.slice.iter.Iter MTP), (remaining it).length ≤ n →
      ∀ (t r : Trie),
        automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1 it t = Result.ok r →
        InsertsFrom t (remaining it) r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro it hlen t r hr
    rw [automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1.eq_1] at hr
    simp only [core.slice.iter.IteratorSliceIter.next] at hr
    split at hr
    · rename_i hlt
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
      change (Aeneas.Std.bind
          (automata.multi_tape_product_trie.MultiTapeProductTrie.insert_product t
            (it.slice[it.i]))
          (fun t1 => automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
            ⟨it.slice, it.i + 1⟩ t1)) = Result.ok r at hr
      obtain ⟨t1, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
      have hpos := remaining_length_pos it hlt
      have hlen' : (remaining (⟨it.slice, it.i + 1⟩ : core.slice.iter.Iter MTP)).length < n := by
        rw [remaining_cons it hlt] at hlen
        simp only [List.length_cons] at hlen
        omega
      rw [remaining_cons it hlt]
      exact InsertsFrom.cons hins
        (ih _ hlen' ⟨it.slice, it.i + 1⟩ le_rfl t1 r hrec)
    · rename_i hge
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
      change (Result.ok t) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      rw [remaining_eq_nil_of_ge hge]
      exact InsertsFrom.nil

/-- **`compile_tapes_loop1` inserts exactly the elements it iterates over, in order.** -/
theorem compileTapesLoop1_inserts (it : core.slice.iter.Iter MTP) (t r : Trie)
    (hr : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1 it t = Result.ok r) :
    InsertsFrom t (remaining it) r :=
  compileTapesLoop1_inserts_aux _ it le_rfl t r hr

/-- `MultiTapeProductTrie::spawn_root` is the empty node (`new none`). -/
theorem spawn_root_val :
    automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root
      = Result.ok (root : Trie) := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root]
  exact AutomataBuilder.InsertProductContentsSpecs.trieNew_val none

/-- **The endpoints' `pre`, from the code**: `compile_tapes_loop1` over a product slice,
started at the spawned root, is a chain (`InsertsFrom`) of that slice, in order. -/
theorem compileTapesLoop1_inserts_from_root (products : Slice MTP) (pre : Trie)
    (hr : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
      ⟨products, 0#usize⟩ (root : Trie) = Result.ok pre) :
    InsertsFrom (root : Trie) products.val pre := by
  have h := compileTapesLoop1_inserts ⟨products, 0#usize⟩ _ _ hr
  simpa [AutomataBuilder.LoopSpecs.remaining] using h

/-- The same, in `compile_tapes`' own shape: the loop iterates a `Vec` through its `Slice`
(`let s := Vec::deref preexisting_products; Slice::iter s`). -/
theorem compileTapesLoop1_inserts_from_vec (products : alloc.vec.Vec MTP) (pre : Trie)
    (hr : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
      ⟨alloc.vec.Vec.deref products, 0#usize⟩ (root : Trie) = Result.ok pre) :
    InsertsFrom (root : Trie) products.val pre := by
  have h := compileTapesLoop1_inserts_from_root (alloc.vec.Vec.deref products) pre hr
  simpa [alloc.vec.Vec.deref] using h

/-! ## §3 The residue from the loop

`MatchingWritesContentsSpecs.storedWritesCovered_of_inserts` takes the empty starting trie and
the caller's per-product facts.  With §2's chain, the trie side is discharged by the loop's own
`ok` equation; what remains is the caller's list and its `WritesIn` facts. -/

/-- **`StoredWritesCovered` from the loop that builds the trie.**  No hypothesis about the trie:
it is the root with `products` inserted, so everything it stores is one of `products`. -/
theorem storedWritesCovered_of_compileTapes
    (products : Slice MTP) (pre : Trie)
    (pwm : automata.product_writes_map.ProductWritesMap)
    (pw : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global)
    (hr : automata.multi_tape_builder.MultiTapeBuilder.compile_tapes_loop1
      ⟨products, 0#usize⟩ (root : Trie) = Result.ok pre)
    (hL : ∀ p, p ∈ products.val →
      AutomataBuilder.MatchingWritesContentsSpecs.WritesIn pwm pw p) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm pw :=
  AutomataBuilder.MatchingWritesContentsSpecs.storedWritesCovered_of_inserts pre pwm pw
    (root : Trie) products.val
    (compileTapesLoop1_inserts_from_root products pre hr)
    (fun mp => not_storedIn_empty none mp) hL

/-! ## §4 `propagate_to_prod_to_fsm_states_loop` -/

/-- The FSM's insert loop, value form.  The room hypothesis is the one its totality proof needs
(a `Vec::push` into a per-product index list); nothing here reads the index lists otherwise. -/
theorem propagate_loop_inserts (index : Std.Usize) :
    ∀ (v : IntoIter) (mtpt : Trie) (im : ProdMap)
      (r : Trie × ProdMap),
      AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom im v.val.length →
      automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop
        v mtpt im index = Result.ok r →
      InsertsFrom mtpt v.val r.1 := by
  intro v
  induction hn : v.val.length using Nat.strong_induction_on generalizing v with
  | _ n ihn =>
    intro mtpt im r hroom hr
    cases hv : v.val with
    | nil =>
      rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop.eq_1,
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil v hv, Aeneas.Std.bind_ok] at hr
      change (Result.ok (mtpt, im)) = Result.ok r at hr
      simp only [Result.ok.injEq] at hr
      subst hr
      exact InsertsFrom.nil
    | cons p ps =>
      obtain ⟨v', hnext, hv'⟩ :=
        AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons v p ps hv
      rw [automata.tape_overlaps_fsm.TapeOverlapsFSM.propagate_to_prod_to_fsm_states_loop.eq_1,
        hnext, Aeneas.Std.bind_ok] at hr
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
      rw [AutomataBuilder.MTProductOrdSpecs.product_clone_id p, Aeneas.Std.bind_ok] at hr
      have hn' : n = ps.length + 1 := by rw [← hn, hv]; simp
      have hroom' : AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom im (ps.length + 1) := by
        rw [← hn']; exact hroom
      have hprop : ps.length + 1 ≤ Std.Usize.max := by
        have := alloc.vec.Vec.property v
        rw [hv] at this
        simpa using this
      rcases AutomataBuilder.OverlapPropagateTotalSpecs.entry_spec im p with
        ⟨ve, hentry, hve, hkey⟩ | ⟨oe, hentry, hoe, hkey, hmem⟩
      · rw [hentry, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.OverlapPropagateTotalSpecs.or_default_vacant
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize)
          (alloc.vec.Vec.new Std.Usize) rfl ve, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨bt, hb⟩ := AutomataBuilder.OverlapPropagateTotalSpecs.usizeContains_total
          (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.Usize)) index
        rw [hb, Aeneas.Std.bind_ok] at hr
        obtain ⟨fs1, hfs1, hfs1b⟩ :=
          AutomataBuilder.OverlapPropagateTotalSpecs.contains_branch_bound
            (alloc.vec.Vec.new Std.Usize) index bt hb
            (AutomataBuilder.OverlapPropagateTotalSpecs.emptyVec_bound Std.Usize)
        rw [hfs1, Aeneas.Std.bind_ok] at hr
        obtain ⟨mtpt1, hins'⟩ :=
          AutomataBuilder.InsertProductTotalSpecs.insert_product_total mtpt p
        rw [hins', Aeneas.Std.bind_ok] at hr
        have hempty : (alloc.vec.Vec.new Std.Usize).val.length = 0 := rfl
        have hroom1 : AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom
            { entries := ve.entries ++ [(ve.key, fs1)] } ps.length := by
          refine AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom_append ve.entries ve.key
            fs1 (n := ps.length) ?_ ?_
          · intro k v hv1
            exact hroom' k v (hve ▸ hv1)
          · omega
        refine InsertsFrom.cons hins' ?_
        rw [← hv']
        exact ihn ps.length (by omega) v' (by rw [hv']) mtpt1
          { entries := ve.entries ++ [(ve.key, fs1)] } r hroom1 hr
      · rw [hentry, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        rw [AutomataBuilder.OverlapPropagateTotalSpecs.or_default_occupied
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize) oe, Aeneas.Std.bind_ok] at hr
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hr
        obtain ⟨bt, hb⟩ := AutomataBuilder.OverlapPropagateTotalSpecs.usizeContains_total
          (alloc.vec.Vec.deref oe.value) index
        rw [hb, Aeneas.Std.bind_ok] at hr
        obtain ⟨k0, hmem0⟩ := hmem
        have hval : oe.value.val.length + (ps.length + 1) ≤ Std.Usize.max :=
          hroom' k0 oe.value (hoe ▸ hmem0)
        obtain ⟨fs1, hfs1, hfs1b⟩ :=
          AutomataBuilder.OverlapPropagateTotalSpecs.contains_branch_bound
            oe.value index bt hb (by omega)
        rw [hfs1, Aeneas.Std.bind_ok] at hr
        obtain ⟨mtpt1, hins'⟩ :=
          AutomataBuilder.InsertProductTotalSpecs.insert_product_total mtpt p
        rw [hins', Aeneas.Std.bind_ok] at hr
        have hroom1 : AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom
            { entries := oe.entries.set oe.idx (oe.key, fs1) } ps.length := by
          refine AutomataBuilder.OverlapPropagateTotalSpecs.prodListRoom_set oe.entries oe.idx
            oe.key fs1 (n := ps.length) ?_ ?_
          · intro k v hv1
            exact hroom' k v (hoe ▸ hv1)
          · omega
        refine InsertsFrom.cons hins' ?_
        rw [← hv']
        exact ihn ps.length (by omega) v' (by rw [hv']) mtpt1
          { entries := oe.entries.set oe.idx (oe.key, fs1) } r hroom1 hr

end

end AutomataBuilder.InsertProductLoopSpecs
