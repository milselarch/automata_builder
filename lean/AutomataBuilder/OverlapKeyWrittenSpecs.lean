/-
What `determine_state_written` *writes*.

`transition_overlaps` starts every round with `states_written = determine_state_written st`,
a `BTreeMap MultiTapeState (BTreeSet MultiTapeProduct)`: for every satisfiable relevant
product `p` of `st` and every `(tape_no, cell)` of `p`'s write map, the state
`⟨tape_no, cell⟩` is a key of the map, and `p` is in that key's set.  `keyMem_transitionOverlaps`
(`OverlapKeyRoundSpecs` §5) consumes exactly that (`∀ e ∈ sw.entries, ∀ p ∈ e.2.elems`), so this
module supplies its content half.

Two loops (§1–§2 of the code): `determine_state_written_loop0` walks
`st.relevant_input_products`, and `loop0_loop0` walks one product's write map, inserting through
`BTreeMap::entry` + `Entry::or_default` + `BTreeSet::insert`.

Two things make the statement what it is:

* the **inner sets are keyed by the product order**, which compares `_terms` only
  (`MTProductOrdSpecs.mpBEq`), so an insert may keep an *older*, `mpBEq`-equal element instead of
  the product that was handed to it.  The conclusion is therefore
  `∃ y ∈ bs.elems, mpBEq p y = true` — never `p ∈ bs.elems`;
* the outer iteration is over a `BTreeSet` of products, so the same caveat applies to the
  `p ∈ l` hypothesis of the outer lemma (`l` is the iterator's element list).

| lemma | content |
|---|---|
| `mtStateBEq_self` | a state is `mtStateBEq`-equal to itself |
| `orDefault_insert_vacant` / `…_present` | the two branches of the entry/or_default/set-insert step, at the level of the `Entry` |
| `mem_setInsertBy_beq` | the set insert keeps an element `mpBEq`-equal to the inserted product |
| `dswStep_absent` / `dswStep_present` | the write-map loop's step (with the recursive call), as the two `entries`-level equations the loop consumes |
| `dswLoop0Loop0_content` | **the write-map loop**: the states of the walked bindings are keys carrying such a product, and the old keys survive |
| `dswLoop0_content` | **the product loop**: the same for every relevant product's write map |
-/
import AutomataBuilder.MTProductOrdSpecs
import AutomataBuilder.BTreeEntrySpecs
import AutomataBuilder.ProductWritesSpecs
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.WhitelistContentSpecs
  (lookupBy_append_none lookupBy_append_snoc lookupBy_set_first_match lookupBy_set_other
   lookupBy_of_entryIndexBy_some lookupBy_none_of_entryIndexBy_none mem_setInsertBy_of_mem)

namespace AutomataBuilder.OverlapKeyWrittenSpecs

abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev PSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState PSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev WriteIter := alloc.collections.btree.map.Iter Std.U16 Std.U32
abbrev ProdIter := alloc.collections.btree.set.Iter MTP
abbrev Entry := alloc.collections.btree.map.entry.Entry MTState PSSet alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState

abbrev MTStateOrd := automata.terms_multitape.MultiTapeState.Insts.CoreCmpOrd
abbrev MTPOrd := automata.terms_multitape.MultiTapeProduct.Insts.CoreCmpOrd
abbrev defPSSet : core.default.Default PSSet :=
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault MTP
abbrev allocInst : core.alloc.AllocatorClone alloc.alloc.Global :=
  alloc.alloc.Global.Insts.CoreAllocAllocatorClone

/-- The set a write-map step writes into the state's slot: `bs` with `p` added (the product
order may keep an older, `mpBEq`-equal element instead of `p`). -/
def psSetInsert (p : MTP) (bs : PSSet) : PSSet :=
  { elems := (setInsertBy AutomataBuilder.MTProductOrdSpecs.mpBEq p bs.elems).2 }

/-- The state equality is reflexive. -/
theorem mtStateBEq_self (s : MTState) : mtStateBEq s s = true :=
  AutomataBuilder.KeyEqSpecs.mtStateBEq_iff s s |>.mpr rfl

/-! ## §1 The entry/or_default/set-insert step

`determine_state_written_loop0_loop0`'s body is

```
let (o, iter1) ← iter.next
match o with
| some (write_tape_no, output_tape_cell_state) =>
  let output_state ← MultiTapeState::new write_tape_no output_tape_cell_state  --  `ok ⟨·, ·⟩`
  let (e, entry_back) ← BTreeMap::entry states_written output_state
  let (bs, or_default_back) ← Entry::or_default e
  let mtp ← MultiTapeProduct::clone product                                   --  the identity
  let (_, bs1) ← BTreeSet::insert bs mtp
  loop0_loop0 iter1 (entry_back (or_default_back bs1)) product
```

The two lemmas below are the entry/or_default/insert chain at the level of the `Entry`; the
`*Step` lemmas are the same chain with the loop's recursive call attached, which is the shape the
loop proof rewrites with.  The product comparison has to be *evaluated* for them
(`MTProductOrdSpecs`), which is why `BTreeSet::insert` at this key type was out of reach before. -/
/-- `Entry::or_default` on a vacant entry: the empty set and the write-back that appends the
state's row. -/
theorem orDefault_vacant (k : MTState) (es : List (MTState × PSSet)) :
    (alloc.collections.btree.map.entry.Entry.or_default MTStateOrd defPSSet allocInst
        (alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk k es))) =
      Result.ok (({ elems := ([] : List MTP) } : PSSet),
        fun bs1 => alloc.collections.btree.map.entry.Entry.Vacant
          (alloc.collections.btree.map.entry.VacantEntry.mk k (es ++ [(k, bs1)]))) := by
  simp only [alloc.collections.btree.map.entry.Entry.or_default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    Aeneas.Std.bind_ok]

/-- `Entry::or_default` on an occupied entry: the stored set and the write-back that replaces the
slot. -/
theorem orDefault_present (k : MTState) (bs0 : PSSet) (es : List (MTState × PSSet)) (i : Nat) :
    (alloc.collections.btree.map.entry.Entry.or_default MTStateOrd defPSSet allocInst
        (alloc.collections.btree.map.entry.Entry.Occupied
          (alloc.collections.btree.map.entry.OccupiedEntry.mk k bs0 es i))) =
      Result.ok (bs0, fun bs1 => alloc.collections.btree.map.entry.Entry.Occupied
        (alloc.collections.btree.map.entry.OccupiedEntry.mk k bs1 (es.set i (k, bs1)) i)) := by
  simp only [alloc.collections.btree.map.entry.Entry.or_default, Aeneas.Std.bind_ok]

/-! ## §2 The set insert keeps an `mpBEq`-equal element -/

/-- **The set insert keeps an element `mpBEq`-equal to the inserted product.**  The element may be
an older one already in the set (the order ignores `_optimized` and `_annotation`), which is why
the loop's statement cannot say `p ∈ bs.elems`. -/
theorem mem_setInsertBy_beq (p : MTP) :
    ∀ l : List MTP, ∃ y ∈ (setInsertBy AutomataBuilder.MTProductOrdSpecs.mpBEq p l).2,
      AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true := by
  intro l
  induction l with
  | nil =>
    refine ⟨p, ?_, AutomataBuilder.MTProductOrdSpecs.mpBEq_self p⟩
    simp only [setInsertBy]
    exact List.mem_cons_self
  | cons a rest ih =>
    simp only [setInsertBy]
    by_cases hc : AutomataBuilder.MTProductOrdSpecs.mpBEq p a = true
    · rw [if_pos hc]
      exact ⟨a, List.mem_cons_self, hc⟩
    · rw [if_neg hc]
      obtain ⟨y, hy, hpy⟩ := ih
      exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-! ## §3 The write-map loop -/

/-- The write-map loop's step, absent state: the new row is appended with the singleton set. -/
theorem dswStep_absent (sw : SWMap) (k : MTState) (product : MTP) (iter1 : WriteIter)
    (hk : entryIndexBy mtStateBEq k sw.entries = none) :
    (do
      let (e, entry_back) ← alloc.collections.btree.map.BTreeMap.entry allocInst MTStateOrd sw k
      let (bs, or_default_back) ←
        alloc.collections.btree.map.entry.Entry.or_default MTStateOrd defPSSet allocInst e
      let mtp ← automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone product
      let (_, bs1) ← alloc.collections.btree.set.BTreeSet.insert allocInst MTPOrd bs mtp
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0 iter1
        (entry_back (or_default_back bs1)) product) =
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0 iter1
        ({ entries := sw.entries ++ [(k, ({ elems := [product] } : PSSet))] } : SWMap) product := by
  rw [btree_entry_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq sw k, hk]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  rw [orDefault_vacant]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
    AutomataBuilder.MTProductOrdSpecs.product_clone_id,
    btreeSet_insert_eq allocInst MTPOrd AutomataBuilder.MTProductOrdSpecs.mtProduct_cmp_total
      AutomataBuilder.MTProductOrdSpecs.mpBEq AutomataBuilder.MTProductOrdSpecs.mtProduct_cmpEq,
    setInsertBy, entryBack_vacant]

/-- The write-map loop's step, present state: it keeps its slot, and the product joins its set. -/
theorem dswStep_present (sw : SWMap) (k : MTState) (bs0 : PSSet) (i : Nat) (product : MTP)
    (iter1 : WriteIter) (hk : entryIndexBy mtStateBEq k sw.entries = some (bs0, i)) :
    (do
      let (e, entry_back) ← alloc.collections.btree.map.BTreeMap.entry allocInst MTStateOrd sw k
      let (bs, or_default_back) ←
        alloc.collections.btree.map.entry.Entry.or_default MTStateOrd defPSSet allocInst e
      let mtp ← automata.terms_multitape.MultiTapeProduct.Insts.CoreCloneClone.clone product
      let (_, bs1) ← alloc.collections.btree.set.BTreeSet.insert allocInst MTPOrd bs mtp
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0 iter1
        (entry_back (or_default_back bs1)) product) =
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0 iter1
        ({ entries := sw.entries.set i (k, psSetInsert product bs0) } : SWMap) product := by
  rw [btree_entry_eq allocInst MTStateOrd AutomataBuilder.VecOrdSpecs.mtState_totalOrd
    mtStateBEq AutomataBuilder.VecOrdSpecs.mtState_cmpEq sw k, hk]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
  rw [orDefault_present]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
    AutomataBuilder.MTProductOrdSpecs.product_clone_id,
    btreeSet_insert_eq allocInst MTPOrd AutomataBuilder.MTProductOrdSpecs.mtProduct_cmp_total
      AutomataBuilder.MTProductOrdSpecs.mpBEq AutomataBuilder.MTProductOrdSpecs.mtProduct_cmpEq,
    psSetInsert, entryBack_occupied]

/-- **`determine_state_written_loop0_loop0`**: walking one product's write map marks every
written state as a key carrying a product `mpBEq`-equal to `product`, and keeps the old keys
(their sets only grow). -/
theorem dswLoop0Loop0_content :
    ∀ (l : List (Std.U16 × Std.U32)) (iter : WriteIter), iter.entries = l →
      ∀ (sw : SWMap) (product : MTP) (r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0_loop0
          iter sw product = Result.ok r →
      (∀ (st : MTState) (bs : PSSet), lookupBy mtStateBEq st sw.entries = some bs →
          ∃ bs', lookupBy mtStateBEq st r.entries = some bs' ∧ ∀ x ∈ bs.elems, x ∈ bs'.elems) ∧
      (∀ (tn : Std.U16) (c : Std.U32), (tn, c) ∈ l →
          ∃ bs, lookupBy mtStateBEq (⟨tn, c⟩ : MTState) r.entries = some bs ∧
            ∃ y ∈ bs.elems, AutomataBuilder.MTProductOrdSpecs.mpBEq product y = true) := by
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
    refine ⟨fun st bs hbs => ⟨bs, hbs, fun x hx => hx⟩, ?_⟩
    intro tn c hc
    exact absurd hc (by simp)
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
      obtain ⟨hmono1, hkey1⟩ := ih { entries := tl } rfl _ product r h
      have hnone := lookupBy_none_of_entryIndexBy_none mtStateBEq
        AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ hk
      have hbsA : lookupBy mtStateBEq (⟨tn, c⟩ : MTState)
          (sw.entries ++ [((⟨tn, c⟩ : MTState), ({ elems := [product] } : PSSet))]) =
            some { elems := [product] } := by
        rw [lookupBy_append_none mtStateBEq (⟨tn, c⟩ : MTState) hnone]
        simp only [lookupBy, AutomataBuilder.KeyEqSpecs.mtStateBEq_iff, reduceIte]
      obtain ⟨bs', hbs', hsub'⟩ :=
        hmono1 (⟨tn, c⟩ : MTState) { elems := [product] } hbsA
      refine ⟨?_, ?_⟩
      · intro st bs hbs
        by_cases hst : st = (⟨tn, c⟩ : MTState)
        · subst hst
          rw [hnone] at hbs
          simp at hbs
        · exact hmono1 st bs (by
            rw [lookupBy_append_snoc mtStateBEq st ⟨tn, c⟩ _
              (by
                cases he : mtStateBEq ⟨tn, c⟩ st with
                | false => rfl
                | true =>
                  exact absurd ((AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ _).mp he).symm hst)]
            exact hbs)
      · intro tn' c' hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨bs', hbs', product, hsub' product (by simp),
            AutomataBuilder.MTProductOrdSpecs.mpBEq_self product⟩
        · exact hkey1 tn' c' hmem'
    | some q =>
      obtain ⟨bs0, i⟩ := q
      rw [dswStep_present sw ⟨tn, c⟩ bs0 i product { entries := tl } hk] at h
      obtain ⟨hmono1, hkey1⟩ := ih { entries := tl } rfl _ product r h
      have hbsA : lookupBy mtStateBEq (⟨tn, c⟩ : MTState)
          (sw.entries.set i ((⟨tn, c⟩ : MTState), psSetInsert product bs0)) =
            some (psSetInsert product bs0) :=
        lookupBy_set_first_match mtStateBEq AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ hk _
      obtain ⟨bs', hbs', hsub'⟩ :=
        hmono1 (⟨tn, c⟩ : MTState) (psSetInsert product bs0) hbsA
      refine ⟨?_, ?_⟩
      · intro st bs hbs
        by_cases hst : st = (⟨tn, c⟩ : MTState)
        · subst hst
          have hlook : lookupBy mtStateBEq (⟨tn, c⟩ : MTState) sw.entries = some bs0 :=
            lookupBy_of_entryIndexBy_some mtStateBEq
              AutomataBuilder.KeyEqSpecs.mtStateBEq_iff _ hk
          rw [hlook] at hbs
          have hbseq : bs = bs0 := (Option.some.inj hbs).symm
          subst hbseq
          exact ⟨bs', hbs', fun x hx => hsub' x (mem_setInsertBy_of_mem _ product x hx)⟩
        · exact hmono1 st bs (by
            rw [lookupBy_set_other mtStateBEq AutomataBuilder.KeyEqSpecs.mtStateBEq_iff
              _ hk st _ hst]
            exact hbs)
      · intro tn' c' hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · obtain ⟨rfl, rfl⟩ := hEq
          obtain ⟨y, hy, hpy⟩ := mem_setInsertBy_beq product bs0.elems
          exact ⟨bs', hbs', y, hsub' y hy, hpy⟩
        · exact hkey1 tn' c' hmem'

/-! ## §4 The product loop -/

/-- **`determine_state_written_loop0`**: every satisfiable product's write map is walked, so
every state it writes is a key of the result carrying a product `mpBEq`-equal to that product,
and every old key survives (with its set only growing). -/
theorem dswLoop0_content :
    ∀ (l : List MTP) (iter : ProdIter), iter.elems = l →
      ∀ (verbose : Bool) (po : TO) (ppm : PWM) (sw r : SWMap),
      automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0
          iter verbose po ppm sw = Result.ok r →
      (∀ (st : MTState) (bs : PSSet), lookupBy mtStateBEq st sw.entries = some bs →
          ∃ bs', lookupBy mtStateBEq st r.entries = some bs' ∧ ∀ x ∈ bs.elems, x ∈ bs'.elems) ∧
      (∀ p ∈ l, ∀ (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
          automata.tape_overlaps.is_product_satisfiable p po false = Result.ok true →
          automata.product_writes_map.ProductWritesMap.get ppm p = Result.ok (some pw) →
          lookupBy eqU16 tn pw.entries = some c →
            ∃ bs, lookupBy mtStateBEq (⟨tn, c⟩ : MTState) r.entries = some bs ∧
              ∃ y ∈ bs.elems, AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true) := by
  intro l
  induction l with
  | nil =>
    intro iter hiter verbose po ppm sw r h
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1,
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_nil iter hiter,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    have hr : r = sw := (Result.ok_injective h).symm
    subst hr
    refine ⟨fun st bs hbs => ⟨bs, hbs, fun x hx => hx⟩, ?_⟩
    intro p hp
    exact absurd hp List.not_mem_nil
  | cons x tl ih =>
    intro iter hiter verbose po ppm sw r h
    obtain ⟨it1, helems, hnext⟩ :=
      AutomataBuilder.BuildRemapStatePathsSpecs.btreeSetIter_next_cons iter x tl hiter
    rw [automata.multi_tape_builder.MultiTapeBuilder.determine_state_written_loop0.eq_1,
      hnext, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨b, hb, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    by_cases hbtrue : b = true
    · -- the product is satisfiable: its write map (if any) is walked
      have hbisat : automata.tape_overlaps.is_product_satisfiable x po false
          = Result.ok true := by rw [hb, hbtrue]
      rw [if_pos hbtrue] at h2
      obtain ⟨it2, h4, h5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
      have hit2 : it2 = it1 := by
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
        obtain ⟨hmono, hkey⟩ := ih it1 helems verbose po ppm sw r h6
        refine ⟨hmono, ?_⟩
        intro p hp pw tn c hisat hgpw htc
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hgpw] at hget
          simp at hget
        · exact hkey p hp' pw tn c hisat hgpw htc
      | some pw0 =>
        obtain ⟨iter3, hiter3, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        have hiter3' : iter3 = ({ entries := pw0.entries } : WriteIter) := by
          unfold alloc.collections.btree.map.BTreeMap.iter at hiter3
          simp only [Result.ok.injEq] at hiter3
          exact hiter3.symm
        rw [hiter3'] at h7
        obtain ⟨sw1, hsw1, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨hmono0, hkey0⟩ :=
          dswLoop0Loop0_content pw0.entries { entries := pw0.entries } rfl sw x sw1 hsw1
        obtain ⟨hmono1, hkey1⟩ := ih it1 helems verbose po ppm sw1 r h8
        refine ⟨fun st bs hbs => ?_, ?_⟩
        · obtain ⟨bs1, hbs1, hsub1⟩ := hmono0 st bs hbs
          obtain ⟨bs2, hbs2, hsub2⟩ := hmono1 st bs1 hbs1
          exact ⟨bs2, hbs2, fun y hy => hsub2 y (hsub1 y hy)⟩
        · intro p hp pw tn c hisat hgpw htc
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [hget] at hgpw
            have hpw : pw0 = pw := Option.some.inj (Result.ok_injective hgpw)
            obtain ⟨bs, hbs, hmem⟩ := hkey0 tn c (by
              rw [hpw]
              exact AutomataBuilder.WhitelistContentSpecs.mem_of_lookupBy eqU16
                AutomataBuilder.WhitelistContentSpecs.eqU16_true_iff tn htc)
            obtain ⟨bs', hbs', hsub'⟩ := hmono1 (⟨tn, c⟩ : MTState) bs hbs
            obtain ⟨y, hy, hpy⟩ := hmem
            exact ⟨bs', hbs', y, hsub' y hy, hpy⟩
          · exact hkey1 p hp' pw tn c hisat hgpw htc
    · -- not satisfiable: the product is skipped entirely
      have hbfalse : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd rfl hbtrue
      rw [if_neg (by rw [hbfalse]; simp)] at h2
      have hnotsat : ¬ (automata.tape_overlaps.is_product_satisfiable x po false
          = Result.ok true) := by rw [hb, hbfalse]; simp
      by_cases hvb : verbose
      · rw [if_pos hvb] at h2
        obtain ⟨a, _, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
        obtain ⟨a1, _, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
        obtain ⟨a2, _, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
        obtain ⟨a3, _, h9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
        obtain ⟨a4, _, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h9
        obtain ⟨u, _, h11⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h10
        obtain ⟨hmono, hkey⟩ := ih it1 helems verbose po ppm sw r h11
        refine ⟨hmono, ?_⟩
        intro p hp pw tn c hisat hgpw htc
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd hisat hnotsat
        · exact hkey p hp' pw tn c hisat hgpw htc
      · rw [if_neg hvb] at h2
        obtain ⟨hmono, hkey⟩ := ih it1 helems verbose po ppm sw r h2
        refine ⟨hmono, ?_⟩
        intro p hp pw tn c hisat hgpw htc
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd hisat hnotsat
        · exact hkey p hp' pw tn c hisat hgpw htc

/-! ## §5 `determine_state_written` -/

/-- The accessors the function starts with are plain projections. -/
theorem determine_state_written_spec (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (h : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw) :
    ∀ p ∈ st.relevant_input_products.elems, ∀ (pw : WriteMap) (tn : Std.U16) (c : Std.U32),
      automata.tape_overlaps.is_product_satisfiable p st.tape_overlaps false
        = Result.ok true →
      automata.product_writes_map.ProductWritesMap.get st.product_writes_map p
        = Result.ok (some pw) →
      lookupBy eqU16 tn pw.entries = some c →
        ∃ bs, lookupBy mtStateBEq (⟨tn, c⟩ : MTState) sw.entries = some bs ∧
          ∃ y ∈ bs.elems, AutomataBuilder.MTProductOrdSpecs.mpBEq p y = true := by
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
  intro p hp pw tn c hisat hget htc
  obtain ⟨hmono, hkey⟩ :=
    dswLoop0_content st.relevant_input_products.elems
      { elems := st.relevant_input_products.elems } rfl verbose st.tape_overlaps
      st.product_writes_map { entries := [] } sw h10
  exact hkey p hp pw tn c hisat hget htc

end AutomataBuilder.OverlapKeyWrittenSpecs
