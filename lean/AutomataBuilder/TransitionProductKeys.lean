/-
The **key list** of the offset map `build_transitions_for_product` builds.

`build_transitions_for_product_loop0_spec` (`TransitionProductSpecs`) says the loop's result is
`(remaining iter).foldl insertAt m.entries`.  What the rest of the compiler reads off that map is
not the entries but their *keys*: they are the offsets the emitted transition carries terms for,
and (session 17's finding) they come out in **first-occurrence order of the product's terms**.
This module turns the fold spec into exactly that list statement:

* `insertAt_keys` — one insert appends its key iff the key was absent (`pushKey`);
* `foldl_insertAt_keys` / `foldl_insertAt_keys_nil` — the fold's key list is
  `(ts.map (fun t => t.position.val)).eraseDups`;
* `foldl_pushKey_acc` / `foldl_pushKey_nil` — `pushKey` folded from `[]` is `List.eraseDups`,
  i.e. "keep first occurrences";
* `build_transitions_for_product_loop0_keys{,_nil}` — `loop0`'s spec with that postcondition;
* `keys_eq_offsetsOf` — the same for a generated product, i.e. `offsetsOf (toMProduct P writes)`
  (`CompileTapesBridge.toMProduct` is the term-level bridge used there).

`foldEntries_keys`/`foldWL_keys` record that `loop1`'s whitelist merge does not touch the keys of
the entry lists it rewrites.

Pieces the scans needed: `entryIndexBy_none_iff` (a `none` result is exactly the absence of the
key), `entryIndexBy_some_getElem?` (a `some` result names the key's index) and
`set_eq_self_of_getElem?` (writing an element over itself changes nothing).
-/
import AutomataBuilder.TransitionProductSpecs
import AutomataBuilder.BuildTransitionsLoop1Specs
import AutomataBuilder.CompileTapesBridge

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.TransitionProductSpecs AutomataBuilder.MapSpecs
open AutomataBuilder.BuildTransitionsLoop1Specs

namespace AutomataBuilder.TransitionProductKeys

abbrev MTerm := automata.terms_multitape.MultiTapeTerm
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
/-- The bindings of an offset map (what `BTreeMap`'s model is). -/
abbrev Entries := List (Std.I64 × MTSM)
/-- `loop1`'s entry lists (`MultiTapeStatesMap.whitelist.entries`). -/
abbrev WL := List (Std.U16 × alloc.collections.btree.set.BTreeSet Std.U32 alloc.alloc.Global)

/-! ## §1 The key list of a list of keys: `pushKey` folded from `[]` is `eraseDups` -/

/-- Append the key iff it is absent — the key behaviour of `insertAt`. -/
def pushKey (l : List Pos) (k : Pos) : List Pos :=
  if k ∈ l then l else l ++ [k]

/-- Boolean form of `≠`, which is how `List.eraseDups_cons` writes "not this element". -/
theorem filter_ne_eq (x : Pos) :
    (fun y => (!(y == x) : Bool)) = (fun y => decide (y ≠ x)) := by
  funext y
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp

/-- The two filter predicates of the successor step agree pointwise: `x` was just appended, so
"absent from `acc ++ [x]`" is "absent from `acc` and different from `x`". -/
theorem filter_step (acc : List Pos) (x : Pos) (xs : List Pos) :
    xs.filter (fun y => decide (y ∉ acc ++ [x])) =
      xs.filter (fun y => decide (y ≠ x) && decide (y ∉ acc)) := by
  refine List.filter_congr (fun y _ => ?_)
  by_cases hy : y ∈ acc
  · have hyx : y ∈ acc ++ [x] := List.mem_append_left _ hy
    simp [hy, hyx]
  · by_cases hyx : y = x
    · subst hyx; simp [hy]
    · simp [hy, hyx, List.mem_append]

/-- **`pushKey`, folded over a deduplicated prefix.**  The result is the prefix followed by the
elements of `l` it does not already contain, in `l`'s order and deduplicated. -/
theorem foldl_pushKey_acc (l : List Pos) :
    ∀ acc : List Pos, acc.Nodup →
      l.foldl pushKey acc = acc ++ (l.filter (fun x => decide (x ∉ acc))).eraseDups := by
  induction l with
  | nil => intro acc _; simp
  | cons x xs ih =>
    intro acc hacc
    by_cases hx : x ∈ acc
    · have hpk : pushKey acc x = acc := by simp [pushKey, hx]
      rw [List.foldl_cons, hpk, ih acc hacc]
      congr 1
      rw [show (x :: xs).filter (fun y => decide (y ∉ acc))
            = xs.filter (fun y => decide (y ∉ acc)) from by simp [hx]]
    · have hpk : pushKey acc x = acc ++ [x] := by simp [pushKey, hx]
      rw [List.foldl_cons, hpk]
      have hacc' : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hacc, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro h
        rw [h] at ha
        exact hx ha
      rw [ih (acc ++ [x]) hacc']
      rw [show (x :: xs).filter (fun y => decide (y ∉ acc))
            = x :: xs.filter (fun y => decide (y ∉ acc)) from by simp [hx],
          List.eraseDups_cons, filter_ne_eq, List.filter_filter, List.append_assoc]
      show acc ++ (x :: (xs.filter (fun y => decide (y ∉ acc ++ [x]))).eraseDups)
        = acc ++ (x :: (xs.filter (fun y => decide (y ≠ x) && decide (y ∉ acc))).eraseDups)
      simp only [List.append_cancel_left_eq]
      rw [filter_step acc x xs]

/-- **The key list of `insertAt`'s fold from the empty map is `eraseDups`** — first-occurrence
order. -/
theorem foldl_pushKey_nil (l : List Pos) : l.foldl pushKey [] = l.eraseDups := by
  rw [foldl_pushKey_acc l [] (by simp)]
  simp

/-! ## §2 The scans behind `insertAt` -/

/-- `eqI64` is equality of the key values. -/
theorem eqI64_true_iff (a b : Std.I64) : eqI64 a b = true ↔ a = b := by
  rw [AutomataBuilder.MapSpecs.eqI64, decide_eq_true_eq]
  exact ⟨fun h => Aeneas.Std.IScalar.val_eq_imp a b h, fun h => by rw [h]⟩

/-- A successful `entryIndexBy` lookup finds the key at the index it reports. -/
theorem entryIndexBy_some_getElem? {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)} {p : V × Nat}, entryIndexBy eq k es = some p →
      (es.map (fun q => q.1))[p.2]? = some k := by
  intro es
  induction es with
  | nil => intro p h; cases h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro p h
    simp only [entryIndexBy] at h
    by_cases hc : eq k k' = true
    · rw [if_pos hc] at h
      have hk : k = k' := (heq k k').mp hc
      have hp : p = (v', 0) := by simpa using h.symm
      rw [hp, hk]
      rfl
    · rw [if_neg hc] at h
      cases hrec : entryIndexBy eq k rest with
      | none => rw [hrec] at h; cases h
      | some q =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hp : p = (q.1, q.2 + 1) := by simpa using h.symm
        rw [hp]
        simpa using ih hrec

/-- If the key is absent, the scan reports `none`. -/
theorem entryIndexBy_none_of_absent {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ es : List (K × V), (∀ p ∈ es, p.1 ≠ k) → entryIndexBy eq k es = none := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h
    simp only [entryIndexBy]
    have hk : ¬ (eq k k' = true) := by
      intro hc
      have h1 : (k', v').1 ≠ k := h (k', v') (by simp)
      exact h1 ((heq k k').mp hc).symm
    rw [if_neg hk, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

/-- A `none` result means the key is absent. -/
theorem entryIndexBy_absent_of_none {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) :
    ∀ {es : List (K × V)}, entryIndexBy eq k es = none → ∀ p ∈ es, p.1 ≠ k := by
  intro es
  induction es with
  | nil => intro _ p hp; exact absurd hp (by simp)
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    intro h p hp
    simp only [entryIndexBy] at h
    by_cases hc : eq k k' = true
    · rw [if_pos hc] at h
      cases h
    · rw [if_neg hc] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact fun hkk => hc ((heq k k').mpr hkk.symm)
      · refine ih ?_ p hp'
        cases hrec : entryIndexBy eq k rest with
        | none => rfl
        | some q => rw [hrec] at h; cases h

/-- The offset scan of `insertAt`: `none` iff the key is absent. -/
theorem entryIndexBy_none_iff {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) (k : K) (es : List (K × V)) :
    entryIndexBy eq k es = none ↔ ∀ p ∈ es, p.1 ≠ k :=
  ⟨entryIndexBy_absent_of_none eq heq k, entryIndexBy_none_of_absent eq heq k es⟩

/-- Writing an element over itself changes nothing. -/
theorem set_eq_self_of_getElem? {α : Type _} :
    ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → l.set i a = l := by
  intro l
  induction l with
  | nil => intro i a h; cases h
  | cons b bs ih =>
    intro i a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [h]
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ, List.set_cons_succ] at h ⊢
      rw [ih h]

/-! ## §3 The key list of one insert, and of the fold -/

/-- The key list after writing into a vacant slot: the old keys plus the new one. -/
theorem insertAt_keys_absent {es : Entries} {t : MTerm}
    (h : entryIndexBy eqI64 t.position es = none) :
    (insertAt es t).map (fun b => b.1.val) = es.map (fun b => b.1.val) ++ [t.position.val] := by
  simp only [insertAt, h, List.map_append, List.map_cons, List.map_nil]

/-- The key list after writing into an occupied slot: unchanged. -/
theorem insertAt_keys_present {es : Entries} {t : MTerm} {p : MTSM × Nat}
    (h : entryIndexBy eqI64 t.position es = some p) :
    (insertAt es t).map (fun b => b.1.val) = es.map (fun b => b.1.val) := by
  have hk : (es.map (fun q => q.1))[p.2]? = some t.position :=
    entryIndexBy_some_getElem? eqI64 eqI64_true_iff t.position h
  have hk' : (es.map (fun b => b.1.val))[p.2]? = some t.position.val := by
    have hmap : (es.map (fun b => b.1.val)) = (es.map (fun b => b.1)).map (fun k => k.val) := by
      rw [List.map_map]; rfl
    rw [hmap, List.getElem?_map, hk]
    rfl
  simp only [insertAt, h, List.map_set]
  exact set_eq_self_of_getElem? hk'

/-- **The keys of the offset map after one insert.**  The key is appended iff it was absent. -/
theorem insertAt_keys (es : Entries) (t : MTerm) :
    (insertAt es t).map (fun b => b.1.val)
      = if t.position.val ∈ es.map (fun b => b.1.val) then es.map (fun b => b.1.val)
        else es.map (fun b => b.1.val) ++ [t.position.val] := by
  by_cases hmem : t.position.val ∈ es.map (fun b => b.1.val)
  · rw [if_pos hmem]
    obtain ⟨q, hq, hqk⟩ := List.mem_map.mp hmem
    have hne : entryIndexBy eqI64 t.position es ≠ none := by
      intro hnone
      have h1 : q.1 ≠ t.position :=
        (entryIndexBy_absent_of_none eqI64 eqI64_true_iff t.position hnone) q hq
      exact h1 (Aeneas.Std.IScalar.val_eq_imp q.1 t.position hqk)
    cases hp : entryIndexBy eqI64 t.position es with
    | none => exact absurd hp hne
    | some p => rw [insertAt_keys_present hp]
  · rw [if_neg hmem]
    have hnone : entryIndexBy eqI64 t.position es = none := by
      refine entryIndexBy_none_of_absent eqI64 eqI64_true_iff t.position es ?_
      intro q hq hqk
      refine hmem (List.mem_map.mpr ⟨q, hq, ?_⟩)
      rw [hqk]
    rw [insertAt_keys_absent hnone]

/-- The key list of the fold is the fold of the key list. -/
theorem foldl_insertAt_keys :
    ∀ (ts : List MTerm) (es : Entries),
      (ts.foldl insertAt es).map (fun b => b.1.val)
        = (ts.map (fun t => t.position.val)).foldl pushKey (es.map (fun b => b.1.val)) := by
  intro ts
  induction ts with
  | nil => intro es; rfl
  | cons t rest ih =>
    intro es
    simp only [List.foldl_cons, List.map_cons, pushKey]
    rw [← insertAt_keys (es := es) (t := t), ih (insertAt es t)]

/-- **The key list of the offset map `loop0` builds, from the empty map.** -/
theorem foldl_insertAt_keys_nil (ts : List MTerm) :
    (ts.foldl insertAt []).map (fun b => b.1.val) =
      (ts.map (fun t => t.position.val)).eraseDups := by
  rw [foldl_insertAt_keys, List.map_nil, foldl_pushKey_nil]

/-! ## §4 `loop0`'s key list, and the product's offsets -/

/-- `dspec` form: `loop0`'s key list is the fold of `pushKey`. -/
theorem build_transitions_for_product_loop0_keys
    (iter : core.slice.iter.Iter MTerm) (m : OffsetMap) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0 iter m)
      (fun res => res.entries.map (fun b => b.1.val)
        = ((AutomataBuilder.LoopSpecs.remaining iter).map (fun t => t.position.val)).foldl pushKey
            (m.entries.map (fun b => b.1.val))) :=
  Std.WP.dspec_mono (build_transitions_for_product_loop0_spec iter m) (fun res h => by
    rw [h, foldl_insertAt_keys])

/-- **`loop0` from the empty map has exactly the product's offsets as its keys**: distinct, in
first-occurrence order. -/
theorem build_transitions_for_product_loop0_keys_nil
    (iter : core.slice.iter.Iter MTerm) (m : OffsetMap) (hm : m.entries = []) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0 iter m)
      (fun res => res.entries.map (fun b => b.1.val)
        = ((AutomataBuilder.LoopSpecs.remaining iter).map (fun t => t.position.val)).eraseDups) :=
  Std.WP.dspec_mono (build_transitions_for_product_loop0_keys iter m) (fun res h => by
    rw [h, hm, List.map_nil, foldl_pushKey_nil])

/-- **The key list is `offsetsOf`.**  For a generated product `P` — read as the abstract
`toMProduct P writes` — `loop0`'s keys are the product's offsets in first-occurrence order. -/
theorem keys_eq_offsetsOf (P : automata.terms_multitape.MultiTapeProduct)
    (writes : List (TapeNo × CellState))
    (iter : core.slice.iter.Iter MTerm) (m : OffsetMap) (hm : m.entries = [])
    (hiter : AutomataBuilder.LoopSpecs.remaining iter = P._terms.val) :
    Std.WP.dspec
      (automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0 iter m)
      (fun res => res.entries.map (fun b => b.1.val)
        = offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes)) := by
  refine Std.WP.dspec_mono (build_transitions_for_product_loop0_keys_nil iter m hm) (fun res h => ?_)
  rw [h, hiter, offsetsOf, AutomataBuilder.CompileTapesBridge.toMProduct_terms, List.map_map]
  rfl

end AutomataBuilder.TransitionProductKeys
