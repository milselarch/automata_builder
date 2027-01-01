/-
The `build_transitions_for_product` **prelude**, in the form `ComboEnumerationAppSpecs` consumes
it: the three value facts about the loops above `loop3`, each read off that loop's own `dspec`
(`loop0`'s keys, `loop1`'s key preservation, `loop2`'s per-offset term lists) plus the one
container fact nothing in the tree stated yet — that `BTreeMap::values_mut`'s write-back keeps the
outer key list.

`ComboEnumerationAppSpecs.comboEnumerationApp_of_combinations` asks for

    hcombos : l.map (fun ts => ts.val) = combinations seqs
    hseqs   : seqs = l0.map (entryTerms …)
    hkeys   : offsetsOf P = l0.map (fun p => p.1.val)

with `l = specific_combos.val`, `l0` the offset map's entries.  This module produces the last two
(and, with `cartesian_product_eq`, the first) from *call equations* of the code's own loops:

| fact | from |
|---|---|
| `hseqs` | `BuildTransitionsLoop2Specs.build_transitions_for_product_loop2_spec` (`loop2_contents`) |
| `hkeys` | `TransitionProductKeys.keys_eq_offsetsOf` (`loop0_keys`) + `loop1`'s merge keeping the keys (`loop1_keys`, via `values_mut_keys`) |
| `hcombos` | `CompileTapesCombos.cartesian_product_eq` (`hcontents`) + `ComboEnumerationAppSpecs.combos_of_contents` |
| `hzero` (`0 ∈ offsetsOf P`) | the code's own `contains_key … 0` check (`zero_mem_offsetsOf`), which the `else` branch turns into an error |
| `m1.entries = ts.foldl insertAt []` | `TransitionProductSpecs.build_transitions_for_product_loop0_spec` (`loop0_contents`) — `hcons_of_prelude`'s `h0` |

so the prelude's remaining obligation is exactly "`compile_tapes` calls these four functions with
these arguments" — a `let`-by-`let` unfold, no mathematics.

Sections:

§1  the `values_mut` write-back keeps the key list (`zipWith_keys`, `values_mut_keys`);
§2  `loop1`'s continuation produces as many values as it consumed (`loop1_values_length`), and
    hence does not touch the offset map's keys (`loop1_keys`);
§3  `loop0`'s and `loop2`'s value forms, read off their `dspec`s (`loop0_keys`, `loop0_contents`,
    `loop2_contents` — the first two from the call equation the prelude hands out);
§3b `hzero` from the code's offset-`0` check (`zero_mem_offsetsOf`);
§4  the assembled prelude (`prelude_value_facts`).
-/
import AutomataBuilder.ComboEnumerationAppSpecs
import AutomataBuilder.BuildTransitionsLoop2Specs
import AutomataBuilder.BuildTransitionsLoop1Specs
import AutomataBuilder.TransitionProductKeys

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.BuildTransitionsLoop2Specs
open AutomataBuilder.BuildTransitionsLoop1Specs
open AutomataBuilder.GetStatesForTapeSpecs (insertAll)
open AutomataBuilder.BuildRemapStatePathsSpecs (genList)

namespace AutomataBuilder.ComboPreludeSpecs

abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev Term := automata.terms.Term
abbrev ComboVec := alloc.vec.Vec (alloc.vec.Vec Term)
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
abbrev OffsetIter := alloc.collections.btree.map.Iter Std.I64 MTSM
abbrev VMMut := alloc.collections.btree.map.ValuesMut Std.I64 MTSM

/-! ## §1 `values_mut`'s write-back keeps the keys

`BTreeMap::values_mut` hands back a `ValuesMut` iterator and a continuation that rebuilds the map
by zipping the *original* key list with the values the iteration produced (the `values_mut` model
in `FunsExternal`).  So the key list can only change by a length mismatch (`List.zipWith`
truncates), and on a length match the keys are literally the original ones.  This is what `loop1`
(which rewrites every value) needs. -/

/-- **`zipWith` keeps the first projection** when the value list is as long as the pair list. -/
theorem zipWith_keys {K V W : Type _} (f : K × V → W → K × V)
    (hf : ∀ (p : K × V) (w : W), (f p w).1 = p.1) :
    ∀ (es : List (K × V)) (vs : List W), vs.length = es.length →
      (List.zipWith f es vs).map (fun p => p.1) = es.map (fun p => p.1) := by
  intro es
  induction es with
  | nil =>
    intro vs h
    cases vs with
    | nil => rfl
    | cons w ws => simp at h
  | cons kv rest ih =>
    intro vs h
    cases vs with
    | nil => simp at h
    | cons w ws =>
      obtain ⟨k', v'⟩ := kv
      have h' : ws.length = rest.length := by simpa using h
      simp only [List.zipWith_cons_cons, List.map_cons, hf, ih ws h']

/-- **The `values_mut` write-back keeps the outer key list.** -/
theorem values_mut_keys {K V A : Type _} (inst : core.alloc.AllocatorClone A)
    (m : alloc.collections.btree.map.BTreeMap K V A)
    (vmut : alloc.collections.btree.map.ValuesMut K V)
    (back : alloc.collections.btree.map.ValuesMut K V →
      alloc.collections.btree.map.BTreeMap K V A)
    (h : alloc.collections.btree.map.BTreeMap.values_mut inst m = Result.ok (vmut, back)) :
    ∀ vm : alloc.collections.btree.map.ValuesMut K V,
      vm.values.length = m.entries.length →
      (back vm).entries.map (fun p => p.1) = m.entries.map (fun p => p.1) := by
  simp only [alloc.collections.btree.map.BTreeMap.values_mut, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  intro vm hlen
  exact zipWith_keys (fun p v => (p.1, v)) (fun p w => rfl) m.entries vm.values hlen

/-- The two halves of a `values_mut` call, at the offset map: the iterator's values are the map's,
and the write-back zips the original key list with the produced values. -/
theorem values_mut_witness {m : OffsetMap} {vmut : VMMut} {back : VMMut → OffsetMap}
    (h : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m = Result.ok (vmut, back)) :
    vmut.values = m.entries.map (fun p => p.2) ∧
      (∀ vm : VMMut,
        (back vm).entries = List.zipWith (fun p v => (p.1, v)) m.entries vm.values) := by
  simp only [alloc.collections.btree.map.BTreeMap.values_mut, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun vm => ?_⟩
  · rw [← h1]
  · rw [← h2]

/-! ## §2 `loop1` keeps the offset map's keys

`loop1` walks the map's *values* (one whitelist merge per entry) and hands back a continuation that
prepends the merged values (`build_transitions_for_product_loop1_spec`).  The code applies it to
the iterator's own state (`back := fun vm => vm`), so the rebuilt value list is exactly the merged
one — as long as the values the iterator held, hence (by §1) the same keys. -/

/-- **`loop1`'s continuation produces as many values as the iterator held.** -/
theorem loop1_values_length (astm : MTSM) :
    ∀ (iter : VMMut) (vm' : VMMut) (back' : VMMut → VMMut),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
          iter (fun vm => vm) astm = Result.ok (vm', back') →
      ∀ (w : VMMut), (back' w).values.length = iter.values.length + w.values.length := by
  intro iter vm' back' h w
  have hspec := build_transitions_for_product_loop1_spec astm iter.values iter rfl (fun vm => vm)
  rw [h] at hspec
  obtain ⟨-, hbk⟩ := (Std.WP.dspec_ok (vm', back')).mp hspec
  have hbkw : back' w = { values := List.map (foldWL astm) iter.values ++ w.values } := hbk w
  rw [hbkw]
  simp [List.length_map]

/-- **`loop1` does not touch the offset map's keys.**  The code's pattern is
`let (vmut, back) ← values_mut m; let (vm, back') ← loop1 vmut (fun vm => vm) astm;
back (back' vm)`. -/
theorem loop1_keys {m : OffsetMap} {astm : MTSM} {vmut : VMMut} {back : VMMut → OffsetMap}
    {vm' : VMMut} {back' : VMMut → VMMut}
    (hvm : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m = Result.ok (vmut, back))
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
      vmut (fun vm => vm) astm = Result.ok (vm', back')) :
    (back (back' vm')).entries.map (fun p => p.1.val) = m.entries.map (fun p => p.1.val) := by
  obtain ⟨hvals, hentries⟩ := values_mut_witness hvm
  have hspec := build_transitions_for_product_loop1_spec astm vmut.values vmut rfl (fun vm => vm)
  rw [h] at hspec
  obtain ⟨hnil, hbk⟩ := (Std.WP.dspec_ok (vm', back')).mp hspec
  have hbkw : back' vm' = { values := List.map (foldWL astm) vmut.values ++ vm'.values } := hbk vm'
  have hlen : (back' vm').values.length = m.entries.length := by
    rw [hbkw, hnil, hvals]
    simp [List.length_map]
  have hk := values_mut_keys alloc.alloc.Global.Insts.CoreAllocAllocatorClone m vmut back hvm
    (back' vm') hlen
  have := congrArg (List.map (fun (k : Std.I64) => k.val)) hk
  simpa only [List.map_map, Function.comp_def] using this

/-! ## §3 `loop0`'s and `loop2`'s value forms, off their `dspec`s -/

/-- **`loop0`'s key list is the product's offsets** (from `keys_eq_offsetsOf`). -/
theorem loop0_keys (P : automata.terms_multitape.MultiTapeProduct)
    (writes : List (TapeNo × CellState)) (iter : core.slice.iter.Iter
      automata.terms_multitape.MultiTapeTerm) (m : OffsetMap) (hm : m.entries = [])
    (hiter : AutomataBuilder.LoopSpecs.remaining iter = P._terms.val)
    (res : OffsetMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0 iter m
      = Result.ok res) :
    res.entries.map (fun b => b.1.val) =
      offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) := by
  have hspec := AutomataBuilder.TransitionProductKeys.keys_eq_offsetsOf P writes iter m hm hiter
  rw [h] at hspec
  exact (Std.WP.dspec_ok res).mp hspec

/-- **`loop0`'s contents, from the prelude's own call**: the map is the fold of `insertAt` over the
product's terms, starting from the empty map.  This is the `h0` of
`BuildTransitionsConsistencySpecs.hcons_of_prelude`, read off the call equation
`build_transitions_for_product_loop0 ⟨P._terms.deref, 0#usize⟩ { entries := [] } = Result.ok m1`
that the prelude hands out (both the empty map and the iterator at `0` are the code's own). -/
theorem loop0_contents {P : automata.terms_multitape.MultiTapeProduct} {m1 : OffsetMap}
    (hloop0 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
        (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter
          automata.terms_multitape.MultiTapeTerm) { entries := [] }
      = Result.ok m1) :
    m1.entries = P._terms.val.foldl AutomataBuilder.TransitionProductSpecs.insertAt [] := by
  have hspec := AutomataBuilder.TransitionProductSpecs.build_transitions_for_product_loop0_spec
    (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter
      automata.terms_multitape.MultiTapeTerm)
    ({ entries := [] } : OffsetMap)
  rw [hloop0] at hspec
  have h := (Std.WP.dspec_ok m1).mp hspec
  rw [h]
  have hrem : AutomataBuilder.LoopSpecs.remaining
      (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter
        automata.terms_multitape.MultiTapeTerm) = P._terms.val := by
    rw [AutomataBuilder.CompileTapesCombos.remaining_zero,
      AutomataBuilder.CompileTapesCombos.deref_val]
  rw [hrem]

/-- **`loop2`'s value: one term list per offset binding**, appended to the accumulator. -/
theorem loop2_contents (all_tape_nos : Slice Std.U16)
    (overlaps : automata.tape_overlaps.TapeOverlaps)
    (r : automata.multi_tape_builder.MultiTapeStatePathRemap)
    (v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm) (b : Bool) (s : String)
    (ast : AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet)
    (f : alloc.vec.Vec MTState → Std.U32) (g : List MTState → Std.U32)
    (hf : ∀ sp, f sp = g sp.val)
    (l : List (Std.I64 × MTSM)) (iter : OffsetIter) (hentries : iter.entries = l)
    (acc : List (List Term)) (combos : ComboVec)
    (hacc : combos.val.map (fun x => x.val) = acc)
    (hast : ∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hvalid : ∀ p ∈ l, ∀ sp : alloc.vec.Vec MTState,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp)
        = Result.ok (core.result.Result.Ok (f sp)))
    (hglen : ∀ p ∈ l, (genList p.2 overlaps ast all_tape_nos.val []).length ≤ Std.Usize.max)
    (hlen : acc.length + (l.map (entryTerms all_tape_nos overlaps ast g)).length ≤ Std.Usize.max)
    (combos' : ComboVec)
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
      iter all_tape_nos overlaps r v b s none combos = Result.ok (none, combos')) :
    combos'.val.map (fun x => x.val) = acc ++ l.map (entryTerms all_tape_nos overlaps ast g) := by
  have hspec := build_transitions_for_product_loop2_spec all_tape_nos overlaps r v b s ast f g hf
    l iter hentries acc combos hacc hast hvalid hglen hlen
  rw [h] at hspec
  exact ((Std.WP.dspec_ok (none, combos')).mp hspec).2

/-! ## §3b `hzero`: the code's own offset-`0` check

`build_transitions_for_product` refuses a product that has no term at offset `0`
(`BTreeMap::contains_key … 0`, the `else` branch prints `product has no terms at the output
position`).  A successful compile therefore *has* offset `0`, which is `EmitsRuleOfApp`'s `hzero`
— read off the key list §3 produces. -/

/-- **`0` is one of the product's offsets**, from the code's `contains_key` check. -/
theorem zero_mem_offsetsOf {P : automata.terms_multitape.MultiTapeProduct}
    {writes : List (TapeNo × CellState)} {m : OffsetMap}
    (hkeys : offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) =
      m.entries.map (fun p => p.1.val))
    (hb : alloc.collections.btree.map.BTreeMap.contains_key
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 core.cmp.OrdI64 m (0#i64)
      = Result.ok true) :
    (0 : Pos) ∈ offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) := by
  rw [AutomataBuilder.MapSpecs.btree_containsKey_eq _ _ AutomataBuilder.ContainersAeneas.totalOrd_i64
    AutomataBuilder.MapSpecs.eqI64 AutomataBuilder.MapSpecs.cmpEq_i64] at hb
  have hsome : (AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqI64 (0#i64)
      m.entries).isSome = true := by
    simpa using hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨kv, hmem, he, -⟩ :=
    AutomataBuilder.RemapInvariants.lookupBy_some_witness AutomataBuilder.MapSpecs.eqI64 (0#i64) hv
  have hzero : kv.1.val = 0 := by
    simpa [AutomataBuilder.MapSpecs.eqI64] using he
  rw [hkeys]
  exact List.mem_map.mpr ⟨kv, hmem, hzero⟩

/-! ## §4 The assembled prelude -/

/-- **The prelude's two `l0`-facts**, from the code's own call equations: `loop0` (offset map),
`values_mut` + `loop1` (whitelist merge, keys untouched), `loop2` (per-offset term lists).  The
remaining structural obligation is that `build_transitions_for_product` makes exactly these calls
— a `let`-by-`let` unfold of its `do` block, no mathematics. -/
theorem prelude_value_facts {P : automata.terms_multitape.MultiTapeProduct}
    {writes : List (TapeNo × CellState)}
    {iter0 : core.slice.iter.Iter automata.terms_multitape.MultiTapeTerm}
    {m0 : OffsetMap} (hm0 : m0.entries = [])
    (hiter0 : AutomataBuilder.LoopSpecs.remaining iter0 = P._terms.val)
    {m1 : OffsetMap}
    (hloop0 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
      iter0 m0 = Result.ok m1)
    {vmut : VMMut} {wmb : VMMut → OffsetMap}
    (hvm : alloc.collections.btree.map.BTreeMap.values_mut
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone m1 = Result.ok (vmut, wmb))
    {astm : MTSM} {vm' : VMMut} {back' : VMMut → VMMut}
    (hloop1 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
      vmut (fun vm => vm) astm = Result.ok (vm', back'))
    (m2 : OffsetMap) (hm2 : m2 = wmb (back' vm'))
    {all_tape_nos : Slice Std.U16} {overlaps : automata.tape_overlaps.TapeOverlaps}
    {r : automata.multi_tape_builder.MultiTapeStatePathRemap}
    {v : alloc.vec.Vec automata.terms_multitape.MultiTapeTerm} {b : Bool} {s : String}
    {ast : AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet}
    {f : alloc.vec.Vec MTState → Std.U32} {g : List MTState → Std.U32}
    (hf : ∀ sp, f sp = g sp.val)
    (iter2 : OffsetIter) (hiter2 : iter2.entries = m2.entries)
    {combos : ComboVec} (hacc : combos.val.map (fun x => x.val) = ([] : List (List Term)))
    (hast : ∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hvalid : ∀ p ∈ m2.entries, ∀ sp : alloc.vec.Vec MTState,
      sp.val ∈ insertAll eqL [] (genList p.2 overlaps ast all_tape_nos.val []) →
      automata.multi_tape_builder.MultiTapeStatePathRemap.remap r (alloc.vec.Vec.deref sp)
        = Result.ok (core.result.Result.Ok (f sp)))
    (hglen : ∀ p ∈ m2.entries,
      (genList p.2 overlaps ast all_tape_nos.val []).length ≤ Std.Usize.max)
    (hlen : ([] : List (List Term)).length +
      (m2.entries.map (entryTerms all_tape_nos overlaps ast g)).length ≤ Std.Usize.max)
    {pvc : ComboVec}
    (hloop2 : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
      iter2 all_tape_nos overlaps r v b s none combos = Result.ok (none, pvc)) :
    pvc.val.map (fun x => x.val) =
        m2.entries.map (entryTerms all_tape_nos overlaps ast g) ∧
      offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) =
        m2.entries.map (fun p => p.1.val) := by
  have hkeys0 : m1.entries.map (fun b => b.1.val) =
      offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) :=
    loop0_keys P writes iter0 m0 hm0 hiter0 m1 hloop0
  have hkeys1 : m2.entries.map (fun p => p.1.val) = m1.entries.map (fun p => p.1.val) := by
    rw [hm2]; exact loop1_keys hvm hloop1
  refine ⟨?_, ?_⟩
  · exact loop2_contents all_tape_nos overlaps r v b s ast f g hf m2.entries iter2 hiter2 []
      combos hacc hast hvalid hglen hlen pvc hloop2
  · rw [hkeys1, hkeys0]

end AutomataBuilder.ComboPreludeSpecs
