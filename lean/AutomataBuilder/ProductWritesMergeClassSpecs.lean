/-
**The two merges read at *one class*** — `hval` without stage 1's tables.

`ProductWritesMergeTablesSpecs.hval_of_merges_neutral` splits the value half at `pwm2` into

    epw's half   : BindingsCovered pw (Bindings epw)   (s108: from `hpwm`, i.e. from `WritesCovered pw sem`)
    val3's half  : NeutralTables val3 + PairsCovered pw (s106/s113: from `hcc`, the overlap relation's combos)

This module removes the second one *for the products the load reads*.  The load only ever asks
`get pwm2 mp` at a product the trie `pre` stores (`StoredWritesCovered`), and every such product is
one the extension pass installed in `epw` (`ShapeOK epw mp`, s103b).  So the only fact still needed
about `val3` is that its bindings live at *other* classes:

    ClassDisjoint pre val3  :=  ∀ mp, StoredIn pre mp → lookupBy mpBEq mp (Bindings val3) = none

and then "the table at `mp`'s class is untouched by the second merge" is `merge`'s per-class
behaviour (§1–§3), which needs no `KeyPresent`, no `UniqBEq` and no table-content theory:

| item | content |
|---|---|
| `TableAt` | one class's table is covered (the per-class form of `TablesCovered`) |
| `insertWritesLoop_class_other` / `insertWrites_class_other` | `_insert_writes` at another class leaves the scan alone |
| `mergeLoop_class_other` / **`merge_class_other`** | the same for `merge` |
| `covered_of_tableAt` | the class's table, read through `get` |
| **`entriesCovered_of_merges_absent`** | `get pwm2 p`'s entries are covered from `epw`'s tables alone, at a class `val3` does not bind |
| **`storedWritesCovered_of_merges_absent`** | the same at `StoredWritesCovered`, from `ShapeOK epw` + `ClassDisjoint` |
| **`storedWritesCovered_of_compileTapes_absent`** | the same at `compile_tapes`' own steps: `hpwm` (= `WritesCovered pw sem`) + `ClassDisjoint`, nothing about `val3`'s tables |

Why this is the *whole* `val3` half here: `merge` is `_insert_writes` per binding, and
`_insert_writes` inserts at the *binding's* key (`ptsm_insert_class_other`), so a merge can only
change the table at the classes it binds.  Hence at a class `val3` does not bind, `get pwm2 p` is
`get pwm1 p`'s table, and `pwm1 = new ⊕ epw`'s tables are `epw`'s.

`ClassDisjoint` is a statement about the compiler's *containers*, not about the inputs: the products
`build_product_same_writes_map` builds are the ones the exclusion trie `pre` does not already hold
(`_build_product_same_writes`' `has_end_product`).  It is not proved here (that needs the trie's own
`insert_product`/`advance_exclusions` theory, see `summaries/claim2_hv_finding.md`); what this
module does is *site* it, so that the value half's semantic residue is `WritesCovered pw sem` alone.
-/
import AutomataBuilder.ProductWritesMergeTablesSpecs
import AutomataBuilder.InsertExtendedProductsTablesSpecs
import AutomataBuilder.ProductWritesMapUniqSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesMergeClassSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BMapIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev ProdIter := indexmap.map.iter.Iter MTP WriteMap
abbrev ResUnit := core.result.Result Unit PWE
abbrev ResErr := core.result.Result Unit automata.multi_tape_builder.CompileTapesError
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev IndexSet := indexmap.set.IndexSet MTP std.hash.random.RandomState

/-- The map's binding list. -/
abbrev Bindings (self : PWM) : List (MTP × WriteMap) :=
  self.prod_to_state_map.prod_to_state_map.entries

open AutomataBuilder.ResultLaws
open AutomataBuilder.MapSpecs (lookupBy eqU16)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (UniqBEq mpBEq_symm)

/-! ## §0 One class's table

`TablesCovered pw es` is "every table the scan answers is covered"; the merge steps here are only
about *one* class, so the invariant is that class's table.  The two predicates are interderivable
(`tableAt_of_tablesCovered`); the point of the weaker one is that `merge` preserves it without any
knowledge of `other`'s tables. -/

/-- **`pw` binds every entry of `p`'s table.** -/
def TableAt (pw : WriteMap) (p : MTP) (self : PWM) : Prop :=
  ∀ B : WriteMap, lookupBy mpBEq p (Bindings self) = some B → ∀ x ∈ B.entries,
    AutomataBuilder.ProductWritesMergeTablesSpecs.Covered pw x

/-- The scanned invariant, at one class. -/
theorem tableAt_of_tablesCovered {pw : WriteMap} {p : MTP} {self : PWM}
    (h : AutomataBuilder.ProductWritesMergeTablesSpecs.TablesCovered pw (Bindings self)) :
    TableAt pw p self :=
  fun B hB x hx => h p B hB x hx

/-- The scanned invariant of the empty receiver (`ProductWritesMap::new`). -/
theorem tablesCovered_new {pw : WriteMap} {pwm0 : PWM}
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0) :
    AutomataBuilder.ProductWritesMergeTablesSpecs.TablesCovered pw (Bindings pwm0) := by
  have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm0 hnew
  intro p B hB
  rw [show Bindings pwm0 = ([] : List (MTP × WriteMap)) from he] at hB
  cases hB

/-- **A class's covered table, read through `get`.** -/
theorem covered_of_tableAt {pw : WriteMap} {p : MTP} {self : PWM} {w : WriteMap}
    (h : TableAt pw p self)
    (hget : automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w)) :
    ∀ x ∈ w.entries, AutomataBuilder.ProductWritesMergeTablesSpecs.Covered pw x := by
  have h1 : AutomataBuilder.IndexMapSpecs.lookupEq mpBEq p (Bindings self) = some w := by
    rw [AutomataBuilder.ProductWritesGetSpecs.get_eq_lookupEq] at hget
    exact Result.ok_injective hget
  rw [AutomataBuilder.ProductWritesGetSpecs.lookupEq_eq_lookupBy mpBEq mpBEq_symm p
    (Bindings self)] at h1
  exact h w h1

/-- **A `none` scan at a key means no binding of that class** — the list-level form of "`p` is not a
class of `other`", which is what the merge steps below want. -/
theorem class_ne_of_lookupBy_none {p : MTP} {es : List (MTP × WriteMap)}
    (h : lookupBy mpBEq p es = none) :
    ∀ (k : MTP) (w : WriteMap), (k, w) ∈ es → mpBEq p k = false := by
  intro k w hmem
  have hk : mpBEq k p = false :=
    (AutomataBuilder.RemapCodeGlue.lookupBy_none_iff mpBEq p es).mp h (k, w) hmem
  rw [mpBEq_symm p k]
  exact hk

/-! ## §1 `_insert` and `_insert_writes` at another class

`ProductWritesMergeTablesSpecs.insertRaw_class_other` is the single-insert step (it is
`ProductToStateMapContentsSpecs.ptsm_insert_class_other` one `unfold` shorter); the loop below
repeats it over a table. -/

/-- **`_insert_writes_loop` at another class leaves the scan alone.** -/
theorem insertWritesLoop_class_other (p : MTP) (product : MTP) (hcls : mpBEq p product = false) :
    ∀ (n : Nat) (es : List (Std.U16 × Std.U32)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap._insert_writes_loop
            (⟨es⟩ : BMapIter) self product = Result.ok (r, self') →
        lookupBy mpBEq p (Bindings self') = lookupBy mpBEq p (Bindings self) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        AutomataBuilder.ProductWritesMergeSpecs.bmapNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h
      subst h2
      rfl
    | cons x xs =>
      obtain ⟨tn, cs⟩ := x
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        AutomataBuilder.ProductWritesMergeSpecs.bmapNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hstep : lookupBy mpBEq p (Bindings self1) = lookupBy mpBEq p (Bindings self) :=
        AutomataBuilder.ProductWritesMergeTablesSpecs.insertRaw_class_other
          (self := self) (product := product) (tn := tn) (cs := cs) (r := r1) (self' := self1)
          (p := p) hcls hins
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact (ih xs.length hlen' xs le_rfl self1 r self' h).trans hstep
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ProductWritesMergeSpecs.fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        subst h2
        exact hstep

/-- **`_insert_writes` at another class leaves the scan alone.** -/
theorem insertWrites_class_other (p : MTP) (product : MTP) (hcls : mpBEq p product = false)
    (self : PWM) (writes : WriteMap) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert_writes self product writes
      = Result.ok (r, self')) :
    lookupBy mpBEq p (Bindings self') = lookupBy mpBEq p (Bindings self) := by
  unfold automata.product_writes_map.ProductWritesMap._insert_writes at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [AutomataBuilder.ProductWritesMergeSpecs.bmapIter_eq] at hit
  have his : it = (⟨writes.entries⟩ : BMapIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact insertWritesLoop_class_other p product hcls writes.entries.length writes.entries le_rfl
    self r self' h

/-! ## §2 `merge` at another class

`merge_loop` walks `other`'s bindings and inserts each table at the binding's key (§1), so the scan
at a class none of those bindings is of never changes. -/

/-- **`merge_loop` at a class `es` does not bind leaves the scan alone.** -/
theorem mergeLoop_class_other (p : MTP) :
    ∀ (n : Nat) (es : List (MTP × WriteMap)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.merge_loop (⟨es⟩ : ProdIter) self
            = Result.ok (r, self') →
        (∀ (k : MTP) (w : WriteMap), (k, w) ∈ es → mpBEq p k = false) →
        lookupBy mpBEq p (Bindings self') = lookupBy mpBEq p (Bindings self) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h hne
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1,
        AutomataBuilder.ProductWritesMergeSpecs.prodNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h
      subst h2
      rfl
    | cons x xs =>
      obtain ⟨k, w⟩ := x
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1,
        AutomataBuilder.ProductWritesMergeSpecs.prodNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hstep : lookupBy mpBEq p (Bindings self1) = lookupBy mpBEq p (Bindings self) :=
        insertWrites_class_other p k (hne k w List.mem_cons_self) self w r1 self1 hins
      have hne' : ∀ (k' : MTP) (w' : WriteMap), (k', w') ∈ xs → mpBEq p k' = false :=
        fun k' w' hmem => hne k' w' (List.mem_cons_of_mem _ hmem)
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact (ih xs.length hlen' xs le_rfl self1 r self' h hne').trans hstep
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ProductWritesMergeSpecs.fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        subst h2
        exact hstep

/-- **`merge` at a class `other` does not bind leaves the scan alone** — the container step the
`val3` half of `hval` costs. -/
theorem merge_class_other (p : MTP) (self other : PWM) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.merge self other = Result.ok (r, self'))
    (hne : ∀ (k : MTP) (w : WriteMap), (k, w) ∈ Bindings other → mpBEq p k = false) :
    lookupBy mpBEq p (Bindings self') = lookupBy mpBEq p (Bindings self) := by
  unfold automata.product_writes_map.ProductWritesMap.merge at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [AutomataBuilder.WhitelistContentSpecs.productWritesMap_iter_eq] at hit
  have his : it = (⟨Bindings other⟩ : ProdIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact mergeLoop_class_other p (Bindings other).length (Bindings other) le_rfl self r self' h hne

/-! ## §3 The value half at a class `val3` does not bind -/

/-- **`get pwm2 p`'s entries are covered, from `epw`'s tables alone.**  The first merge's receiver
is `new` (empty), so `pwm1`'s tables are `epw`'s (`hval_of_merges`' `hm1`); the second merge cannot
touch `p`'s class because `val3` does not bind it (§2). -/
theorem entriesCovered_of_merges_absent (pw : WriteMap) (pwm0 epw val3 pwm1 pwm2 : PWM)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hepw : AutomataBuilder.ProductWritesMergeTablesSpecs.BindingsCovered pw (Bindings epw))
    (p : MTP)
    (hne : ∀ (k : MTP) (w : WriteMap), (k, w) ∈ Bindings val3 → mpBEq p k = false) :
    ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ x ∈ w.entries, AutomataBuilder.ProductWritesMergeTablesSpecs.Covered pw x := by
  have h0 := tablesCovered_new (pw := pw) hnew
  have hm1 : AutomataBuilder.ProductWritesMergeTablesSpecs.TablesCovered pw (Bindings pwm1) :=
    AutomataBuilder.ProductWritesMergeTablesSpecs.merge_tablesCovered pw pwm0 epw
      (core.result.Result.Ok ()) pwm1 h1 h0 hepw
  have hlook : lookupBy mpBEq p (Bindings pwm2) = lookupBy mpBEq p (Bindings pwm1) :=
    merge_class_other p pwm1 val3 (core.result.Result.Ok ()) pwm2 h2 hne
  have htab : TableAt pw p pwm2 := by
    intro B hB
    rw [hlook] at hB
    exact tableAt_of_tablesCovered hm1 B hB
  exact fun w hget => covered_of_tableAt htab hget

/-- The `WritesIn` shape of a covered table (`Covered`'s pair form, destructured). -/
theorem writesIn_of_entries {pw : WriteMap} {w : WriteMap}
    (h : ∀ x ∈ w.entries, AutomataBuilder.ProductWritesMergeTablesSpecs.Covered pw x) :
    ∀ (k : Std.U16) (v : Std.U32), (k, v) ∈ w.entries →
      AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v :=
  fun k v hv => h (k, v) hv

/-! ## §4 `StoredWritesCovered` from `epw`'s tables plus `ClassDisjoint`

The load reads `pwm2` only at the trie's products (`StoredWritesCovered`), and every one of those is
a product the extension pass installed with a non-empty table (`ShapeOK epw`, the pass's own
invariant), so its class is `epw`'s and `val3` does not bind it. -/

/-- **The trie's products are not `other`'s classes** — the container fact this module's theorems
consume.  For `other = val3` it is the exclusion trie's correctness (the products
`build_product_same_writes_map` builds are the ones `pre` does not already hold). -/
def ClassDisjoint (pre : Trie) (other : PWM) : Prop :=
  ∀ mp : MTP, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp →
    lookupBy mpBEq mp (Bindings other) = none

/-- **`StoredWritesCovered pre pwm2 pw` without `val3`'s tables.** -/
theorem storedWritesCovered_of_merges_absent (pre : Trie) (pwm0 epw val3 pwm1 pwm2 : PWM)
    (pw : WriteMap)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (huniq : UniqBEq mpBEq (Bindings pwm2))
    (hcont : ∀ mp : MTP, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp →
      AutomataBuilder.InsertExtendedProductsShapeSpecs.ShapeOK epw mp)
    (hepw : AutomataBuilder.ProductWritesMergeTablesSpecs.BindingsCovered pw (Bindings epw))
    (hdisj : ∀ mp : MTP, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp →
      lookupBy mpBEq mp (Bindings val3) = none) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm2 pw := by
  have hm1 := AutomataBuilder.ProductWritesMergeSpecs.keyPresent_merge pwm0 epw
    (core.result.Result.Ok ()) pwm1 h1
  have hm2 := AutomataBuilder.ProductWritesMergeSpecs.keyPresent_merge pwm1 val3
    (core.result.Result.Ok ()) pwm2 h2
  intro mp hmp
  have hepwNE : AutomataBuilder.ProductWritesMergeSpecs.KeyPresentNE (Bindings epw) mp :=
    AutomataBuilder.InsertExtendedProductsShapeSpecs.keyPresentNE_of_shapeOK (hcont mp hmp)
  have hkp : AutomataBuilder.ProductWritesGetSpecs.KeyPresent pwm2 mp :=
    hm2.1 mp (hm1.2 rfl mp hepwNE)
  obtain ⟨w, hget⟩ :=
    AutomataBuilder.ProductWritesGetSpecs.get_eq_some_of_keyPresent pwm2 mp huniq hkp
  exact ⟨w, hget,
    writesIn_of_entries (entriesCovered_of_merges_absent pw pwm0 epw val3 pwm1 pwm2 hnew h1 h2
      hepw mp (class_ne_of_lookupBy_none (hdisj mp hmp)) w hget)⟩

/-! ## §5 At `compile_tapes`' own steps

§4's `hcont` is the extension pass's invariant (s103b) and `huniq` is s104 §7's distinct-key
invariant of the merged map; the pass starts from `spawn_root`, so no `L0` is needed.  This is the
analog of `ProductWritesMapUniqSpecs.storedWritesCovered_of_compileTapes` with `val3`'s tables
replaced by `ClassDisjoint`. -/

/-- **`StoredWritesCovered` from `compile_tapes`' steps, without stage 1's tables.**  The only input
residue is `hpwm` (the analysis' map; s109 turns it into `WritesCovered pw sem`) plus the container
fact `hdisj`. -/
theorem storedWritesCovered_of_compileTapes_absent
    (self : MTB) (products : Slice MTP) (exts : alloc.vec.Vec IndexSet)
    (pwm pwm0 epw val3 pwm1 pwm2 : PWM) (pw : WriteMap)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (pre0 pre : Trie)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (hspawn :
      automata.multi_tape_product_trie.MultiTapeProductTrie.spawn_root = Result.ok pre0)
    (hpass : automata.multi_tape_builder.MultiTapeBuilder._insert_extended_products
      self products exts pwm pwm0 pre0 = Result.ok (core.result.Result.Ok (), epw, pre))
    (hbuild : automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map
      overlaps pre = Result.ok (core.result.Result.Ok val3))
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hpwm : AutomataBuilder.ProductWritesMergeTablesSpecs.BindingsCovered pw (Bindings pwm))
    (hdisj : ∀ mp : MTP, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp →
      lookupBy mpBEq mp (Bindings val3) = none) :
    AutomataBuilder.MatchingWritesContentsSpecs.StoredWritesCovered pre pwm2 pw := by
  have hpre0 : ∀ mp : MTP, ¬ AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre0 mp := by
    intro mp hmp
    have hroot : pre0 = (AutomataBuilder.InsertProductLoopSpecs.root : Trie) := by
      have h := hspawn
      rw [AutomataBuilder.InsertProductLoopSpecs.spawn_root_val] at h
      exact (Result.ok_injective h).symm
    subst hroot
    exact AutomataBuilder.InsertProductContentsSpecs.not_storedIn_empty none mp hmp
  have hshape0 :=
    AutomataBuilder.InsertExtendedProductsShapeSpecs.insertExtendedProducts_shapeOK
      self products exts pwm pwm0 pre0 (core.result.Result.Ok ()) epw pre ([] : List MTP)
      hpass (fun mp hmp => absurd hmp (hpre0 mp))
  have hcont : ∀ mp : MTP, AutomataBuilder.LoadProductsContentsSpecs.StoredIn pre mp →
      AutomataBuilder.InsertExtendedProductsShapeSpecs.ShapeOK epw mp :=
    fun mp hmp => (hshape0 mp hmp).resolve_left (fun h => by simp at h)
  have he : UniqBEq mpBEq (Bindings epw) :=
    AutomataBuilder.ProductWritesMapUniqSpecs.extensionPass_uniq self products exts pwm pwm0
      pre0 (core.result.Result.Ok ()) epw pre hnew hpass
  have hv : UniqBEq mpBEq (Bindings val3) :=
    AutomataBuilder.ProductWritesMapUniqSpecs.productSameWritesMap_uniq overlaps pre
      (core.result.Result.Ok val3) hbuild val3 rfl
  have huniq : UniqBEq mpBEq (Bindings pwm2) :=
    AutomataBuilder.ProductWritesMapUniqSpecs.pipeline_uniq pwm0 epw val3 pwm1 pwm2 hnew h1 h2
      he hv
  have hepw : AutomataBuilder.ProductWritesMergeTablesSpecs.BindingsCovered pw (Bindings epw) :=
    AutomataBuilder.InsertExtendedProductsTablesSpecs.bindingsCovered_of_extensionPass'
      self products exts pwm pwm0 pre0 (core.result.Result.Ok ()) epw pre pw hnew hpass hpwm
  exact storedWritesCovered_of_merges_absent pre pwm0 epw val3 pwm1 pwm2 pw hnew h1 h2 huniq
    hcont hepw hdisj

end

end AutomataBuilder.ProductWritesMergeClassSpecs
