/-
**The two merges of `compile_tapes`, at *tables*** — the step that joins stage 1's tables
(`NeutralWritesSpecs` §5–§6) to the map the matching load reads.

`ProductWritesMergeSpecs` transfers the *classes* (`KeyPresent`) through `_insert_writes` and
`merge`.  The value half of `WritesIn` needs the same two loops at the **entries** of the tables:

    Covered pw x        :=  lookupBy eqU16 x.1 pw.entries = some x.2
    TablesCovered pw es :=  every table the list is scanned at (`lookupBy mpBEq p es = some B`)
                            has all its entries `Covered`
    BindingsCovered pw es := every *binding's* table has all its entries `Covered`

`merge self other` walks `other`'s bindings and inserts each of their pairs at the binding's key, so
an entry of the merged map's table at `p`'s class is either an entry of `self`'s table at that class
or one of `other`'s pairs.  Hence

    merge self other = .Ok (Ok (), self') →
    TablesCovered pw self → BindingsCovered pw other → TablesCovered pw self'

with no distinct-key hypothesis anywhere: the step is `ProductToStateMapContentsSpecs`' §5.5
(`ptsm_insert_class_self` gives "the new table's pairs are the old ones or the inserted pair",
`…_class_other` gives "another class's table is untouched"), and the conversion from "scanned at a
class" to "a binding's table" is `RemapInvariants.lookupBy_some_witness`.

| item | content |
|---|---|
| `tablesCovered_of_bindingsCovered` | per-binding coverage ⟹ scanned coverage (no `UniqBEq`) |
| `insertRaw_class_self` / `…_class_other` | §5.5 of the contents module, at `_insert` |
| `insertRaw_tablesCovered` | one `_insert` adds `(tn, cs)` to one class's table |
| `insertWritesLoop_tablesCovered` / `insertWrites_tablesCovered` | `_insert_writes` walks a table |
| `mergeLoop_tablesCovered` / **`merge_tablesCovered`** | `merge` |
| **`hval_of_merges`** | `WritesIn`'s value half at `pwm2`, from the two halves at `epw`/`val3` |
| **`hval_of_merges_neutral`** | the same, with `val3`'s side in `NeutralWritesSpecs`' form |
| `bindingsCovered_of_hval`, `hval_of_bindingsCovered` | the two shapes of a residue at one map |

`hval_of_merges` is the statement session 106's ledger calls "the merge step, at tables": it is a
*drop-in* for the `hval` premise of `ProductWritesMapUniqSpecs.storedWritesCovered_of_compileTapes`
and of `ProductWritesEndpointSpecs`, so the container chain's last premise becomes two premises, one
per map that `compile_tapes` merges in.  `hval_of_merges_neutral` discharges the second one from
`NeutralWritesSpecs` (`NeutralTables val3` is a theorem there; `PairsCovered pw` is the state-level
residue), leaving the `epw` half — the extension pass's tables — and the state-level residue.

Note what `hval_of_merges` does **not** need: `pwm0`'s tables are vacuous, because `compile_tapes`
merges the extension map into `ProductWritesMap::new` (§5 derives it from `new_eq`), and no premise
of the loop inductions mentions a `KeyPresent` or a distinct-key invariant.
-/
import AutomataBuilder.NeutralWritesSpecs
import AutomataBuilder.ProductWritesMergeSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ProductWritesMergeTablesSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev BMapIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev ProdIter := indexmap.map.iter.Iter MTP WriteMap
abbrev ResUnit := core.result.Result Unit PWE

/-- The map's binding list. -/
abbrev Bindings (self : PWM) : List (MTP × WriteMap) :=
  self.prod_to_state_map.prod_to_state_map.entries

open AutomataBuilder.ResultLaws
open AutomataBuilder.MapSpecs (lookupBy insertBy eqU16)
open AutomataBuilder.MTProductOrdSpecs (mpBEq mpBEq_self)
open AutomataBuilder.ProductToStateMapUniqSpecs (UniqBEq mpBEq_symm mpBEq_trans)
open AutomataBuilder.ProductWritesGetSpecs (KeyPresent get_eq_some_of_mem_uniq
  lookupEq_eq_lookupBy get_eq_lookupEq)
open AutomataBuilder.ProductWritesMergeSpecs (bmapNext_nil bmapNext_cons bmapIter_eq
  prodNext_nil prodNext_cons fromResidual_pwe_eq)
open AutomataBuilder.NeutralWritesSpecs (NeutralTables PairsCovered table_covered_of_neutral)

/-! ## §0 The predicate

The value half of `WritesIn` is a statement about the *pairs* a table holds: `pw` binds the tape and
the cell state.  `Covered` names one such pair; the two list predicates name "every table the list
carries is covered", in the two shapes the loops need — `TablesCovered` is what a `lookupBy`-shaped
invariant needs (an insert at another class is invisible to it), and `BindingsCovered` is what the
*walked* list needs (the loop has the binding in hand). -/

/-- **`pw` binds the pair** — the value half's one assertion about a table entry. -/
def Covered (pw : WriteMap) (x : Std.U16 × Std.U32) : Prop :=
  lookupBy eqU16 x.1 pw.entries = some x.2

/-- **Every table of the map, read by class, is covered.**  This is the form the merge's step
preserves (`ptsm_insert_class_other`/`…_class_self` are statements about `lookupBy mpBEq`). -/
def TablesCovered (pw : WriteMap) (es : List (MTP × WriteMap)) : Prop :=
  ∀ (p : MTP) (B : WriteMap), lookupBy mpBEq p es = some B → ∀ x ∈ B.entries, Covered pw x

/-- **Every binding's table is covered.**  This is the form a loop over the map's *bindings* hands
out (`merge_loop` iterates them). -/
def BindingsCovered (pw : WriteMap) (es : List (MTP × WriteMap)) : Prop :=
  ∀ (k : MTP) (w : WriteMap), (k, w) ∈ es → ∀ x ∈ w.entries, Covered pw x

/-- Scanned coverage ⟹ per-binding coverage: the scan answers *a* binding of the class, and
`lookupBy_some_witness` names it (`B` is that binding's table). -/
theorem tablesCovered_of_bindingsCovered {pw : WriteMap} {es : List (MTP × WriteMap)}
    (h : BindingsCovered pw es) : TablesCovered pw es := by
  intro p B hB x hx
  obtain ⟨kv, hmem, -, hval⟩ :=
    AutomataBuilder.RemapInvariants.lookupBy_some_witness mpBEq p hB
  rw [← hval] at hx
  exact h kv.1 kv.2 hmem x hx

/-! ## §1 One `_insert`, seen from one class

`ReverseStateEqMapContentsSpecs.pwmap_insert_class_self` is these two lemmas at
`ProductWritesMap::insert` (which is `_insert` at the state's two fields); the loops here call
`_insert` directly, so the step is repeated at `_insert` — the same proof, one `unfold` shorter. -/

/-- **An `_insert` at another class does nothing to this class's table.** -/
theorem insertRaw_class_other {self : PWM} {product : MTP} {tn : Std.U16} {cs : Std.U32}
    {r : ResUnit} {self' : PWM} {p : MTP} (hcls : mpBEq p product = false)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self')) :
    lookupBy mpBEq p (Bindings self') = lookupBy mpBEq p (Bindings self) := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    rfl
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    exact AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_class_other
      self.prod_to_state_map product tn cs rp ptsm p hcls hins

/-- **An `_insert` of this class extends its table by the one pair, and by nothing else.** -/
theorem insertRaw_class_self {self : PWM} {product : MTP} {tn : Std.U16} {cs : Std.U32}
    {r : ResUnit} {self' : PWM} {p : MTP} (hcls : mpBEq p product = true)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self')) :
    ∀ (W : WriteMap), lookupBy mpBEq p (Bindings self') = some W →
      ∀ x ∈ W.entries,
        (x ∈ (match lookupBy mpBEq p (Bindings self) with
              | none => ([] : List (Std.U16 × Std.U32))
              | some B => B.entries)) ∨ x = (tn, cs) := by
  have hh := h
  unfold automata.product_writes_map.ProductWritesMap._insert at hh
  split at hh
  · -- frozen: the map is returned unchanged
    have hp := Result.ok_injective hh
    have h2 : self = self' := (Prod.mk.inj hp).2
    subst h2
    intro W hW x hx
    cases hlook : lookupBy mpBEq p (Bindings self) with
    | none => rw [hlook] at hW; cases hW
    | some B =>
      have hBW : B = W := Option.some.inj (by rw [← hlook]; exact hW)
      subst hBW
      exact Or.inl (by simpa [hlook] using hx)
  · obtain ⟨p1, hins, hh⟩ := bind_eq_ok hh
    obtain ⟨rp, ptsm⟩ := p1
    have hp := Result.ok_injective hh
    have h2 : ({ self with prod_to_state_map := ptsm } : PWM) = self' := (Prod.mk.inj hp).2
    subst h2
    exact AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_class_self
      self.prod_to_state_map product tn cs rp ptsm p hcls hins

/-- **The coverage step of the insert.**  One `_insert` of a covered pair adds only covered pairs to
one class's table, so the scanned invariant is preserved — no distinct-key hypothesis. -/
theorem insertRaw_tablesCovered {pw : WriteMap} {self : PWM} {product : MTP} {tn : Std.U16}
    {cs : Std.U32} {r : ResUnit} {self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hself : TablesCovered pw (Bindings self)) (hx : Covered pw (tn, cs)) :
    TablesCovered pw (Bindings self') := by
  intro p B hB x hw
  cases hc : mpBEq p product with
  | true =>
    have hd := insertRaw_class_self (self := self) (product := product) (tn := tn) (cs := cs)
      (r := r) (self' := self') (p := p) hc h
    rcases hd B hB x hw with hold | heq
    · cases hlook : lookupBy mpBEq p (Bindings self) with
      | none => simp only [hlook] at hold; exact absurd hold List.not_mem_nil
      | some B0 => exact hself p B0 hlook x (by simpa only [hlook] using hold)
    · rw [heq]
      exact hx
  | false =>
    have hd := insertRaw_class_other (self := self) (product := product) (tn := tn) (cs := cs)
      (r := r) (self' := self') (p := p) hc h
    rw [hd] at hB
    exact hself p B hB x hw

/-! ## §1b `BindingsCovered` at one insert

The extension pass installs one pair per insert (`_insert_extended_product_write` calls
`ProductWritesMap::insert(extended_product, state)`), so the invariant its three loops need is the
*per-binding* one.  `entryInsert` replaces the binding at the product's class
(`ptsm_insert_contents`), so the step is: the replacement's table is the old table with the pair
inserted, and every entry of *that* is covered — the old entries because the replaced binding is one
of the map's bindings (`lookupBy_some_witness`), the pair by hypothesis.

Everything is stated at a *successful* insert (`Ok ()`), the only branch the loops recurse on (the
`Frozen`/`ConflictingOutput` branches return `.Err`, where the value half is vacuous). -/

/-- **`entryInsert` transmits per-binding coverage**: a binding of the result is either the inserted
one (covered by `hW`) or an old one (covered by `h`). -/
theorem bindingsCovered_entryInsert (pw : WriteMap) (k : MTP) (W : WriteMap)
    (hW : ∀ x ∈ W.entries, Covered pw x) :
    ∀ (es : List (MTP × WriteMap)), BindingsCovered pw es →
      BindingsCovered pw (AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert mpBEq k W es) := by
  intro es
  induction es with
  | nil =>
    intro _ k' w' hmem x hx
    simp only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert, List.mem_singleton,
      Prod.mk.injEq] at hmem
    obtain ⟨hk, hw⟩ := hmem
    rw [hw] at hx
    exact hW x hx
  | cons kv rest ih =>
    obtain ⟨k'', v''⟩ := kv
    intro h k' w' hmem x hx
    have hrest : BindingsCovered pw rest := fun a b hb => h a b (List.mem_cons_of_mem _ hb)
    simp only [AutomataBuilder.ProductToStateMapUniqSpecs.entryInsert] at hmem
    split at hmem
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | hin
      · obtain ⟨hk, hw⟩ := Prod.mk.inj heq
        rw [hw] at hx
        exact hW x hx
      · exact hrest k' w' hin x hx
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | hin
      · obtain ⟨hk, hw⟩ := Prod.mk.inj heq
        rw [hw] at hx
        exact h k'' v'' List.mem_cons_self x hx
      · exact ih hrest k' w' hin x hx

/-- **A product absent from the map gets the singleton table**, which is covered by the pair. -/
theorem insertBy_absent_covered (pw : WriteMap) (tn : Std.U16) (cs : Std.U32)
    (hx : Covered pw (tn, cs)) :
    ∀ x ∈ (insertBy eqU16 tn cs ([] : List (Std.U16 × Std.U32))).2, Covered pw x := by
  have heqU16 : ∀ a b : Std.U16, eqU16 a b = true → a = b := fun a b hv =>
    Aeneas.Std.UScalar.val_eq_imp a b (decide_eq_true_eq.mp hv)
  intro x hx'
  rcases AutomataBuilder.ProductToStateMapContentsSpecs.insertBy_subset eqU16 heqU16 tn cs
    ([] : List (Std.U16 × Std.U32)) x hx' with hmem | heq
  · exact absurd hmem List.not_mem_nil
  · rw [heq]; exact hx

/-- **A product present in the map keeps its (covered) table and gains the pair.** -/
theorem insertBy_lookup_covered (pw : WriteMap) (product : MTP) (tn : Std.U16) (cs : Std.U32)
    {es : List (MTP × WriteMap)} {B : WriteMap}
    (hlook : lookupBy mpBEq product es = some B)
    (hself : BindingsCovered pw es) (hx : Covered pw (tn, cs)) :
    ∀ x ∈ (insertBy eqU16 tn cs B.entries).2, Covered pw x := by
  have heqU16 : ∀ a b : Std.U16, eqU16 a b = true → a = b := fun a b hv =>
    Aeneas.Std.UScalar.val_eq_imp a b (decide_eq_true_eq.mp hv)
  intro x hx'
  rcases AutomataBuilder.ProductToStateMapContentsSpecs.insertBy_subset eqU16 heqU16 tn cs
    B.entries x hx' with hmem | heq
  · obtain ⟨kv, hmemes, -, hval⟩ :=
      AutomataBuilder.RemapInvariants.lookupBy_some_witness mpBEq product hlook
    rw [← hval] at hmem
    exact hself kv.1 kv.2 hmemes x hmem
  · rw [heq]; exact hx

/-- **A successful insert of a covered pair preserves per-binding coverage.** -/
theorem insert_bindingsCovered {pw : WriteMap} {self : PWM} {product : MTP}
    {ts : automata.terms_multitape.MultiTapeState} {self' : PWM}
    (h : automata.product_writes_map.ProductWritesMap.insert self product ts
      = Result.ok (core.result.Result.Ok (), self'))
    (hself : BindingsCovered pw (Bindings self))
    (hx : Covered pw (ts.tape_no, ts.tape_cell_state)) :
    BindingsCovered pw (Bindings self') := by
  obtain ⟨self₂, hptsm, hmap⟩ :=
    AutomataBuilder.ProductWritesGetSpecs.insert_ok_ptsm self product ts self' h
  change BindingsCovered pw self'.prod_to_state_map.prod_to_state_map.entries
  rw [hmap]
  rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents
    self.prod_to_state_map product ts.tape_no ts.tape_cell_state self₂ hptsm]
  cases hix : AutomataBuilder.BTreeEntrySpecs.entryIndexBy mpBEq product
      self.prod_to_state_map.prod_to_state_map.entries with
  | none =>
    exact bindingsCovered_entryInsert pw product _
      (insertBy_absent_covered pw ts.tape_no ts.tape_cell_state hx) _ hself
  | some q =>
    obtain ⟨B, i⟩ := q
    have hlook : lookupBy mpBEq product self.prod_to_state_map.prod_to_state_map.entries
        = some B :=
      AutomataBuilder.ProductToStateMapContentsSpecs.lookupBy_eq_of_entryIndexBy product hix
    exact bindingsCovered_entryInsert pw product _
      (insertBy_lookup_covered pw product ts.tape_no ts.tape_cell_state hlook hself hx) _ hself

/-! ## §2 `_insert_writes`

The loop walks a table and inserts each of its pairs; every pair it sees is `Covered` by hypothesis,
so §1's step applies at each iteration and the receiver's invariant never changes shape. -/

/-- **`_insert_writes_loop` preserves the scanned invariant.** -/
theorem insertWritesLoop_tablesCovered (pw : WriteMap) (product : MTP) :
    ∀ (n : Nat) (es : List (Std.U16 × Std.U32)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap._insert_writes_loop
            (⟨es⟩ : BMapIter) self product = Result.ok (r, self') →
        TablesCovered pw (Bindings self) →
        (∀ x ∈ es, Covered pw x) →
        TablesCovered pw (Bindings self') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h hself hcov
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        bmapNext_nil, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h
      subst h2
      exact hself
    | cons x xs =>
      obtain ⟨tn, cs⟩ := x
      rw [automata.product_writes_map.ProductWritesMap._insert_writes_loop.eq_1,
        bmapNext_cons, Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hstep : TablesCovered pw (Bindings self1) :=
        insertRaw_tablesCovered (pw := pw) (self := self) (product := product) (tn := tn)
          (cs := cs) (r := r1) (self' := self1) hins hself
          (hcov (tn, cs) List.mem_cons_self)
      have hcov' : ∀ y ∈ xs, Covered pw y := fun y hy => hcov y (List.mem_cons_of_mem _ hy)
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact ih xs.length hlen' xs le_rfl self1 r self' h hstep hcov'
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        subst h2
        exact hstep

/-- **`_insert_writes` preserves the scanned invariant.** -/
theorem insertWrites_tablesCovered (pw : WriteMap) (self : PWM) (product : MTP)
    (writes : WriteMap) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert_writes self product writes
      = Result.ok (r, self'))
    (hself : TablesCovered pw (Bindings self))
    (hcov : ∀ x ∈ writes.entries, Covered pw x) :
    TablesCovered pw (Bindings self') := by
  unfold automata.product_writes_map.ProductWritesMap._insert_writes at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [bmapIter_eq] at hit
  have his : it = (⟨writes.entries⟩ : BMapIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact insertWritesLoop_tablesCovered pw product writes.entries.length writes.entries le_rfl
    self r self' h hself hcov

/-! ## §3 `merge`

`merge` iterates `other`'s *bindings*, so the hypothesis about `other` is the per-binding
`BindingsCovered` (§2's `hcov` at each walked binding's table), and the invariant on `self` stays in
the scanned form. -/

/-- **`merge_loop` preserves the scanned invariant.** -/
theorem mergeLoop_tablesCovered (pw : WriteMap) :
    ∀ (n : Nat) (es : List (MTP × WriteMap)), es.length ≤ n →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.merge_loop (⟨es⟩ : ProdIter) self
            = Result.ok (r, self') →
        TablesCovered pw (Bindings self) →
        BindingsCovered pw es →
        TablesCovered pw (Bindings self') := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro es hlen self r self' h hself hcov
    cases es with
    | nil =>
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_nil,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h
      subst h2
      exact hself
    | cons x xs =>
      obtain ⟨k, w⟩ := x
      rw [automata.product_writes_map.ProductWritesMap.merge_loop.eq_1, prodNext_cons,
        Aeneas.Std.bind_ok] at h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨p1, hins, h⟩ := bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hlen' : xs.length < n := by simp only [List.length_cons] at hlen; omega
      have hstep : TablesCovered pw (Bindings self1) :=
        insertWrites_tablesCovered pw self k w r1 self1 hins hself
          (hcov k w List.mem_cons_self)
      have hcov' : BindingsCovered pw xs :=
        fun k' w' hmem => hcov k' w' (List.mem_cons_of_mem _ hmem)
      cases r1 with
      | Ok u =>
        cases u
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        simp only [] at h
        exact ih xs.length hlen' xs le_rfl self1 r self' h hstep hcov'
      | Err e =>
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        subst h2
        exact hstep

/-- **`merge` transmits coverage** — the merge step of the value half. -/
theorem merge_tablesCovered (pw : WriteMap) (self other : PWM) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.merge self other = Result.ok (r, self'))
    (hself : TablesCovered pw (Bindings self))
    (hother : BindingsCovered pw (Bindings other)) :
    TablesCovered pw (Bindings self') := by
  unfold automata.product_writes_map.ProductWritesMap.merge at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  rw [AutomataBuilder.WhitelistContentSpecs.productWritesMap_iter_eq] at hit
  have his : it = (⟨Bindings other⟩ : ProdIter) := (Result.ok_injective hit).symm
  rw [his] at h
  exact mergeLoop_tablesCovered pw (Bindings other).length (Bindings other) le_rfl self r self'
    h hself hother

/-! ## §4 The scanned invariant, at `get`

`WritesIn`'s value half reads `get pwm p`, which is `lookupEq mpBEq` (§1 of `ProductWritesGetSpecs`),
which is `lookupBy mpBEq` (`lookupEq_eq_lookupBy`), so the scanned invariant is exactly the residue
— and `KeyPresent`, which the residue carries, is not needed to deduce an entry's coverage from it.
The two directions are here so that a caller can keep whichever form its own proof produced. -/

/-- **The value half's one-entry form, from the scanned invariant.** -/
theorem get_covered {pw : WriteMap} {self : PWM} {p : MTP} {w : WriteMap}
    (hcov : TablesCovered pw (Bindings self))
    (hget : automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w)) :
    ∀ x ∈ w.entries, Covered pw x := by
  rw [get_eq_lookupEq] at hget
  have h1 : AutomataBuilder.IndexMapSpecs.lookupEq mpBEq p (Bindings self) = some w :=
    Result.ok_injective hget
  rw [lookupEq_eq_lookupBy mpBEq mpBEq_symm p (Bindings self)] at h1
  exact hcov p w h1

/-- **The per-binding form, from the `get`-shaped residue** (the residue's exact statement, at every
binding of the map).  The binding's own key is `KeyPresent` (`mpBEq_self`), and with the map's
distinct-key invariant the scan answers that binding's table. -/
theorem bindingsCovered_of_hval {pw : WriteMap} {self : PWM}
    (huniq : UniqBEq mpBEq (Bindings self))
    (h : ∀ p : MTP, KeyPresent self p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w) →
      ∀ x ∈ w.entries, Covered pw x) :
    BindingsCovered pw (Bindings self) := by
  intro k w hmem x hx
  have hk : KeyPresent self k := ⟨k, w, hmem, mpBEq_self k⟩
  have hget : automata.product_writes_map.ProductWritesMap.get self k = Result.ok (some w) :=
    get_eq_some_of_mem_uniq self k k w hmem huniq (mpBEq_self k)
  exact h k hk w hget x hx

/-- **The residue, from the scanned invariant**: the same fact in `hval`'s own shape (`KeyPresent`,
which the residue carries, is not used). -/
theorem hval_of_tablesCovered {pw : WriteMap} {self : PWM}
    (h : TablesCovered pw (Bindings self)) :
    ∀ p : MTP, KeyPresent self p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v :=
  fun p _ w hget k v hv => get_covered h hget (k, v) hv

/-- **The residue, from the per-binding form**: the same fact in `hval`'s own shape. -/
theorem hval_of_bindingsCovered {pw : WriteMap} {self : PWM}
    (h : BindingsCovered pw (Bindings self)) :
    ∀ p : MTP, KeyPresent self p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get self p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v :=
  hval_of_tablesCovered (tablesCovered_of_bindingsCovered h)

/-! ## §5 The value half at the map the two merges build -/

/-- **`compile_tapes`' `hval`, from the two merged maps' halves.**  The receiver of the first merge is
`ProductWritesMap::new` (empty, so its coverage is vacuous — `new_eq`), so the residue at `pwm2` is
exactly "the extension pass's tables are covered" (`BindingsCovered pw (Bindings epw)`, the `epw`
half) together with "stage 1's tables are covered" (`BindingsCovered pw (Bindings val3)`).

This is a drop-in replacement of the `hval` premise of
`ProductWritesMapUniqSpecs.storedWritesCovered_of_compileTapes` (and hence of
`ProductWritesEndpointSpecs`' two headlines): same conclusion, same arguments, two premises instead of
one. -/
theorem hval_of_merges (pw : WriteMap) (pwm0 epw val3 pwm1 pwm2 : PWM)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hepw : BindingsCovered pw (Bindings epw))
    (hval3 : BindingsCovered pw (Bindings val3)) :
    ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v := by
  have h0 : TablesCovered pw (Bindings pwm0) := by
    have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm0 hnew
    intro p B hB
    rw [show Bindings pwm0 = ([] : List (MTP × WriteMap)) from he] at hB
    cases hB
  have hm1 : TablesCovered pw (Bindings pwm1) :=
    merge_tablesCovered pw pwm0 epw (core.result.Result.Ok ()) pwm1 h1 h0 hepw
  have hm2 : TablesCovered pw (Bindings pwm2) :=
    merge_tablesCovered pw pwm1 val3 (core.result.Result.Ok ()) pwm2 h2 hm1 hval3
  exact hval_of_tablesCovered hm2

/-- **`val3`'s half, from session 106's reduction**: with `NeutralTables val3` (a theorem there) the
binding's table is the product's own position-0 states, so covering the binding is the *state-level*
statement `PairsCovered pw` at the binding's key — no compiler-built map occurs in it. -/
theorem bindingsCovered_of_neutral (pw : WriteMap) (val3 : PWM)
    (hnt : NeutralTables val3)
    (hcov : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    BindingsCovered pw (Bindings val3) :=
  fun k w hmem x hx => table_covered_of_neutral pw (hnt k w hmem) (hcov k w hmem) x hx

/-- **`compile_tapes`' `hval`, with stage 1's side discharged**: the residue at `pwm2` is the `epw`
half plus the state-level `PairsCovered` at `val3`'s bindings (`NeutralTables val3` is
`NeutralWritesSpecs.build_product_same_writes_map_neutral`). -/
theorem hval_of_merges_neutral (pw : WriteMap) (pwm0 epw val3 pwm1 pwm2 : PWM)
    (hnew : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm0)
    (h1 : automata.product_writes_map.ProductWritesMap.merge pwm0 epw
      = Result.ok (core.result.Result.Ok (), pwm1))
    (h2 : automata.product_writes_map.ProductWritesMap.merge pwm1 val3
      = Result.ok (core.result.Result.Ok (), pwm2))
    (hepw : BindingsCovered pw (Bindings epw))
    (hnt : NeutralTables val3)
    (hpc : ∀ k w, (k, w) ∈ Bindings val3 → PairsCovered pw k) :
    ∀ p : MTP, KeyPresent pwm2 p → ∀ w : WriteMap,
      automata.product_writes_map.ProductWritesMap.get pwm2 p = Result.ok (some w) →
      ∀ k v, (k, v) ∈ w.entries →
        AutomataBuilder.MapSpecs.lookupBy AutomataBuilder.MapSpecs.eqU16 k pw.entries = some v :=
  hval_of_merges pw pwm0 epw val3 pwm1 pwm2 hnew h1 h2 hepw
    (bindingsCovered_of_neutral pw val3 hnt hpc)

end

end AutomataBuilder.ProductWritesMergeTablesSpecs
