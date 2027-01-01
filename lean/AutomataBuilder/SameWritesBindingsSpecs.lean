/-
**`bindings val3`'s keys are among the products the same-writes pass pushed** — step (5) of the
`ClassDisjoint` ledger (`summaries/claim2_hv_finding.md`).

`build_product_same_writes_map` builds `val3` by folding `insert_neutral_product` over the product
list `loop1` collected from the pushed products.  An insertion touches the binding list only by
`ProductToStateMap::insert`'s `entryInsert`, which writes the *query key* (the product being
inserted) or keeps an old binding, so every key of `val3` is literally one of the products that was
fed to `insert_neutral_product` — the pushed products.

That is what the last step of the `ClassDisjoint` argument needs: a stored product `q` absent from
the pushed list (under `mpBEq`) is absent from `val3`'s bindings, hence
`lookupBy mpBEq q (Bindings val3) = none` (`lookupBy_eq_none_of_keysAmong`).

| item | content |
|---|---|
| §1 `KeysAmong` | the invariant: every binding's key is a member of a given product list |
| §2 `keysAmong_ptsm_insert` / `keysAmong_insert` / `keysAmong_neutralInsert` | one insert preserves it (adds its own key) |
| §3 `keysAmong_loop2` | the root-products loop preserves it when the list is the loop's remaining products |
| §4 `lookupBy_eq_none_of_keysAmong` / `exists_key_of_lookupBy_ne_none` | absence/presence at the class level |
-/
import AutomataBuilder.SameWritesMapSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.SameWritesBindingsSpecs

noncomputable section

abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTS := automata.terms_multitape.MultiTapeState
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev P2S := automata.product_writes_map.ProductToStateMap
abbrev PWE := automata.product_writes_map.ProductWritesError
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev Bindings (self : PWM) : List (MTP × WriteMap) :=
  self.prod_to_state_map.prod_to_state_map.entries
abbrev ResUnit := core.result.Result Unit PWE
abbrev TermIter := alloc.vec.into_iter.IntoIter MTT
abbrev RootIter := core.slice.iter.Iter MTP
abbrev CTE := automata.multi_tape_builder.CompileTapesError

open AutomataBuilder.ResultLaws
open AutomataBuilder.MapSpecs (lookupBy eqU16)
open AutomataBuilder.MTProductOrdSpecs (mpBEq)
open AutomataBuilder.NeutralWritesSpecs (mem_entryInsert)

/-! ## §1 The invariant -/

/-- **Every key bound by the map is a member of `L`** (literally: `entryInsert` writes the query
product as key, and keeps old bindings otherwise). -/
def KeysAmong (L : List MTP) (self : PWM) : Prop :=
  ∀ k w, (k, w) ∈ Bindings self → k ∈ L

theorem keysAmong_empty (L : List MTP) (pwm : PWM)
    (h : automata.product_writes_map.ProductWritesMap.new = Result.ok pwm) :
    KeysAmong L pwm := by
  intro k w hmem
  have he := AutomataBuilder.ReverseStateEqMapUniqSpecs.new_eq pwm h
  rw [Bindings, he] at hmem
  exact absurd hmem List.not_mem_nil

/-! ## §2 One insert preserves `KeysAmong` -/

/-- **`ProductToStateMap::insert` keeps every key in `L`** when its own product is in `L` (both
the successful and the conflict branch write `entryInsert mpBEq product W`). -/
theorem keysAmong_ptsm_insert (L : List MTP) (self : P2S) (product : MTP)
    (tn : Std.U16) (cs : Std.U32) (r : ResUnit) (self' : P2S)
    (h : automata.product_writes_map.ProductToStateMap.insert self product tn cs
      = Result.ok (r, self'))
    (hinv : ∀ k w, (k, w) ∈ self.prod_to_state_map.entries → k ∈ L)
    (hkey : product ∈ L) :
    ∀ k w, (k, w) ∈ self'.prod_to_state_map.entries → k ∈ L := by
  cases r with
  | Ok u =>
    cases u
    rw [AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents self product tn cs
      self' h]
    intro k w hmem
    rcases mem_entryInsert (k := product) _ _ hmem with hnew | hold
    · rw [(Prod.mk.inj hnew).1]
      exact hkey
    · exact hinv k w hold
  | Err e =>
    obtain ⟨W, hent, -⟩ :=
      AutomataBuilder.ProductToStateMapContentsSpecs.ptsm_insert_contents_err self product tn cs
        e self' h
    rw [hent]
    intro k w hmem
    rcases mem_entryInsert (k := product) (v := W) _ _ hmem with hnew | hold
    · rw [(Prod.mk.inj hnew).1]
      exact hkey
    · exact hinv k w hold

/-- **`_insert` keeps every key in `L`.** -/
theorem keysAmong_insert (L : List MTP) (self : PWM) (product : MTP)
    (tn : Std.U16) (cs : Std.U32) (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap._insert self product tn cs
      = Result.ok (r, self'))
    (hinv : KeysAmong L self) (hkey : product ∈ L) :
    KeysAmong L self' := by
  intro k w hmem
  unfold automata.product_writes_map.ProductWritesMap._insert at h
  split at h
  · obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact hinv k w hmem
  · obtain ⟨p, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨r1, ptsm⟩ := p
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin] at hmem
    exact keysAmong_ptsm_insert L self.prod_to_state_map product tn cs r1 ptsm hins
      hinv hkey k w hmem

/-- **`insert_neutral_product`'s loop keeps every key in `L`** — it inserts `product` itself at
whatever position-0 terms it finds. -/
theorem keysAmong_neutralLoop (L : List MTP) (product : MTP) :
    ∀ (l : List MTT) (it : TermIter), it.val = l →
      ∀ (self : PWM) (r : ResUnit) (self' : PWM),
        automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop it self product
            = Result.ok (r, self') →
        KeysAmong L self → product ∈ L → KeysAmong L self' := by
  intro l
  induction l with
  | nil =>
    intro it hit self r self' h hinv hkey
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_nil it hit,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← hfin]
    exact hinv
  | cons x xs ih =>
    intro it hit self r self' h hinv hkey
    obtain ⟨v', hnext, hval⟩ :=
      AutomataBuilder.GetStatesForTapeSpecs.vecIter_next_cons it x xs hit
    rw [automata.product_writes_map.ProductWritesMap.insert_neutral_product_loop.eq_1,
      hnext, Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · exact ih v' hval self r self' h hinv hkey
    · rw [AutomataBuilder.ProductCopySpecs.product_copy_eq, Aeneas.Std.bind_ok] at h
      obtain ⟨p1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : KeysAmong L self1 :=
        keysAmong_insert L self product x.state.1 x.state.2 r1 self1 hins hinv hkey
      cases r1 with
      | Ok u =>
        cases u
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_ok, Aeneas.Std.bind_ok] at h
        dsimp only at h
        exact ih v' hval self1 r self' h hinv1 hkey
      | Err e =>
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ComboStepSpec.branch_err, Aeneas.Std.bind_ok] at h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        rw [AutomataBuilder.ProductWritesMergeSpecs.fromResidual_pwe_eq, Aeneas.Std.bind_ok] at h
        obtain ⟨-, hfin⟩ := Prod.mk.inj (Result.ok_injective h)
        cases hfin
        exact hinv1

/-- **`insert_neutral_product` keeps every key in `L`.** -/
theorem keysAmong_neutralInsert (L : List MTP) (self : PWM) (product : MTP)
    (r : ResUnit) (self' : PWM)
    (h : automata.product_writes_map.ProductWritesMap.insert_neutral_product self product
      = Result.ok (r, self'))
    (hinv : KeysAmong L self) (hkey : product ∈ L) :
    KeysAmong L self' := by
  unfold automata.product_writes_map.ProductWritesMap.insert_neutral_product at h
  obtain ⟨v, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨it, hit, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  refine keysAmong_neutralLoop L product v.val it ?_ self r self' h hinv hkey
  have hit' : it = (⟨v.slice⟩ : TermIter) := by
    rw [show alloc.vec.IntoIteratorVec.into_iter v = Result.ok (⟨v.slice⟩ : TermIter) from rfl]
      at hit
    exact (Result.ok_injective hit).symm
  rw [hit']

/-! ## §3 The root-products loop (`loop2`) -/

/-- **`build_product_same_writes_map_loop2` keeps every key in `L`** when every product it still
has to insert is in `L` — in particular for `L = root_products.val` (all the pushed products). -/
theorem keysAmong_loop2 (L : List MTP) :
    ∀ (l : List MTP) (iter : RootIter),
      AutomataBuilder.LoopSpecs.remaining iter = l →
      (∀ p ∈ l, p ∈ L) →
      ∀ (self : PWM) (failure : Option CTE) (self' : PWM) (f : Option CTE),
        automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2
            iter self failure = Result.ok (self', f) →
        KeysAmong L self → KeysAmong L self' := by
  intro l
  induction l with
  | nil =>
    intro iter hrem hmem self failure self' f h hinv
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_none iter (by
        unfold AutomataBuilder.LoopSpecs.remaining at hrem
        exact hrem)] at h
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← h1]
    exact hinv
  | cons p ps ih =>
    intro iter hrem hmem self failure self' f h hinv
    have hdrop : AutomataBuilder.LoopSpecs.remaining
        ({ slice := iter.slice, i := iter.i + 1 } : RootIter) = ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem ⊢
      rw [← List.tail_drop, hrem]
      rfl
    have hsome : iter.slice.val.drop iter.i = p :: ps := by
      unfold AutomataBuilder.LoopSpecs.remaining at hrem
      exact hrem
    rw [automata.multi_tape_builder.MultiTapeBuilder.build_product_same_writes_map_loop2.eq_1,
      AutomataBuilder.ReverseStateEqMapUniqSpecs.next_some iter p ps hsome,
      Aeneas.Std.bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hmem' : ∀ q ∈ ps, q ∈ L :=
      fun q hq => hmem q (List.mem_cons_of_mem _ hq)
    split at h
    · obtain ⟨p1, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨r1, self1⟩ := p1
      have hinv1 : KeysAmong L self1 :=
        keysAmong_neutralInsert L self p r1 self1 hins hinv (hmem p List.mem_cons_self)
      cases r1 with
      | Ok u =>
        cases u
        exact ih _ hdrop hmem' self1 failure self' f h hinv1
      | Err err =>
        obtain ⟨cte, -, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        exact ih _ hdrop hmem' self1 (some cte) self' f h hinv1
    · exact ih _ hdrop hmem' self failure self' f h hinv

/-! ## §4 `lookupBy` at the class level -/

/-- `lookupBy` scans the binding's key first: if every key is in `L` and no member of `L` is
`mpBEq`-equal to `p`, then the scan answers `none`. -/
theorem lookupBy_eq_none_of_keysAmong {L : List MTP} {es : List (MTP × WriteMap)} {p : MTP}
    (hka : ∀ k w, (k, w) ∈ es → k ∈ L)
    (hno : ∀ q ∈ L, mpBEq q p = false) :
    lookupBy mpBEq p es = none := by
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    have hk : mpBEq k' p = false := hno k' (hka k' v' List.mem_cons_self)
    simp only [lookupBy, hk, Bool.false_eq_true, if_false]
    exact ih (fun k w h => hka k w (List.mem_cons_of_mem _ h))

/-- The converse: a non-`none` scan reports some member of `L` `mpBEq`-equal to `p`. -/
theorem exists_key_of_lookupBy_ne_none {L : List MTP} {es : List (MTP × WriteMap)} {p : MTP}
    (hka : ∀ k w, (k, w) ∈ es → k ∈ L)
    (h : lookupBy mpBEq p es ≠ none) :
    ∃ q ∈ L, mpBEq q p = true := by
  induction es with
  | nil => simp [lookupBy] at h
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [lookupBy] at h
    by_cases hb : mpBEq k' p = true
    · exact ⟨k', hka k' v' List.mem_cons_self, hb⟩
    · rw [if_neg (by simpa using hb)] at h
      exact ih (fun k w hm => hka k w (List.mem_cons_of_mem _ hm)) h

end

end AutomataBuilder.SameWritesBindingsSpecs
