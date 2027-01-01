/-
The **keys** of the overlap relation, and what the analysis' insertion step does to them.

`WhitelistContentSpecs` §9–§10 reduced `href`'s two remaining inputs (`StatesClosed`,
`OverlapClosed`) to statements about `overlaps.overlaps.entries`, and gave the container layer
for the `touch` write-backs (`keyMem_touchBack_{absent,new_offset,present}`).  This module is the
next layer: the key effect of the functions the overlap analysis actually runs.

| lemma | content |
|---|---|
| `keyMem_touchBack` | one `touch`, uniformly over its three branches: the key set grows by exactly the touched state |
| `keyMem_validate` | `validate_mutual_overlaps_for` touches the source state only, so its result has the same keys (plus the source) |
| `keyMem_insertDirectOverlap_of_no_mutex` | `insert_direct_overlap` grows the key set by exactly `{source, target}` (and not at all in the mutual-exclusion branch, `keyMem_insertDirectOverlap_of_mutex`) |
| `keyMem_reassignState` (§4) | `StatesClosed`'s per-state step: a key reassigns to a key as soon as the write map's images are keys |
| `statesClosed_of_keyMem` / `exists_statesClosed_get_states_for_tape` (§4) | `StatesClosed` modulo one fact: every cell state the write map writes is a key of the analysis |

Why only the keys: `StatesClosed` (`OutputPathGlue` §9) is a statement about the *key set* of the
overlap relation — "every key, reassigned, is again a key" — so the key dynamics of the analysis
is what its proof needs.  `OverlapClosed` additionally reads the offset-`0` slots, which is the
next layer (the same functions, at the value level).

Note the asymmetry that makes `insert_direct_overlap` cheap at this level: `touch` is called on
the source and on the target *unconditionally* (before the `BTreeSet::insert` returns whether the
overlap was new), so both states are keys of the result whatever the return value says.

§4 records the reduction that makes the closure target small: `reassignState` only changes the
cell state *on a key's own tape*, so `StatesClosed` follows from "the write map's images are keys
of the overlap relation" — i.e. from *the products' written states being states of the analysis*
(no cross-tape or offset-`0` reasoning). -/
import AutomataBuilder.WhitelistContentSpecs

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.BTreeEntrySpecs

namespace AutomataBuilder.OverlapKeySpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64
  AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet alloc.alloc.Global
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet

/-- **A bind whose continuation destructures the pair (`uncurry`)**: the step's value and the
rest of the computation, with the pair split.  (`ResultLaws.bind_pair_eq_ok` expects the
`match`-form of the destructuring bind, `Aeneas.Std.uncurry` is what the generated code uses for
`let (a, b) ← …`.) -/
theorem bind_uncurry_eq_ok {α β γ : Type _} {x : Result (α × β)} {k : α → β → Result γ} {y : γ}
    (h : Aeneas.Std.bind x (Aeneas.Std.uncurry k) = Result.ok y) :
    ∃ a b, x = Result.ok (a, b) ∧ k a b = Result.ok y := by
  obtain ⟨p, hx, hp⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨a, b⟩ := p
  refine ⟨a, b, ?_, ?_⟩
  · simpa using hx
  · simpa only [Aeneas.Std.uncurry_apply_pair] using hp

/-! ## §1 One `touch`, at the key level

`TapeOverlapsSpecs` has the three value forms of `touch` (absent state, absent offset, present
slot).  All three agree on the keys: the write-back is either an append of the state's row or a
`set` at the state's own index (`WhitelistContentSpecs` §10), so it adds the state and nothing
else.  Stated against the returned write-back closure, so call sites never have to case-split. -/

/-- A state that is already a key makes the second disjunct redundant. -/
theorem keyMem_or_eq_of_mem {self : TO} {st s : MTState}
    (hm : AutomataBuilder.WhitelistContentSpecs.KeyMem self st) :
    (AutomataBuilder.WhitelistContentSpecs.KeyMem self s ∨ s = st) ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem self s :=
  ⟨fun h => h.elim id (fun he => he ▸ hm), Or.inl⟩

/-- **One `touch` grows the key set by exactly the touched state.** -/
theorem keyMem_touchBack (self : TO) (st : MTState) (off : Std.I64) (bs : MTSSet)
    (tb : MTSSet → TO)
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTSSet) (s : MTState) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem (tb x) s ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem self s ∨ s = st := by
  cases hk : entryIndexBy AutomataBuilder.KeyEqSpecs.mtStateBEq st self.overlaps.entries with
  | none =>
    rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_absent self st off hk,
      Result.ok.injEq] at h
    have htb : tb = _ := (congrArg Prod.snd h).symm
    simpa only [htb] using
      AutomataBuilder.WhitelistContentSpecs.keyMem_touchBack_absent self st off x hk s
  | some p =>
    obtain ⟨bm, i⟩ := p
    cases hk2 : entryIndexBy eqI64 off bm.entries with
    | none =>
      -- the state's row is already there: the key set does not change
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_new_offset self st off bm i hk hk2,
        Result.ok.injEq] at h
      have htb : tb = _ := (congrArg Prod.snd h).symm
      have hm : AutomataBuilder.WhitelistContentSpecs.KeyMem self st :=
        ⟨bm, AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some _
          AutomataBuilder.KeyEqSpecs.mtStateBEq_iff st hk⟩
      rw [htb]
      simp only []
      rw [keyMem_or_eq_of_mem hm]
      exact AutomataBuilder.WhitelistContentSpecs.keysMem_set self.overlaps.entries st bm i _ hk s
    | some q =>
      obtain ⟨bs0, j⟩ : MTSSet × Nat := q
      rw [AutomataBuilder.TapeOverlapsSpecs.tapeOverlaps_touch_present self st off bm i bs0 j hk hk2,
        Result.ok.injEq] at h
      have htb : tb = _ := (congrArg Prod.snd h).symm
      have hm : AutomataBuilder.WhitelistContentSpecs.KeyMem self st :=
        ⟨bm, AutomataBuilder.WhitelistContentSpecs.lookupBy_of_entryIndexBy_some _
          AutomataBuilder.KeyEqSpecs.mtStateBEq_iff st hk⟩
      rw [htb]
      simp only []
      rw [keyMem_or_eq_of_mem hm]
      exact AutomataBuilder.WhitelistContentSpecs.keysMem_set self.overlaps.entries st bm i _ hk s

/-- **The keys of a write-back do not depend on the set it is handed**: `touch` writes the
*slot* of the state it touched, so `touch_back bs'` has the same key set for every `bs'`. -/
theorem keyMem_touchBack_any {self : TO} {st : MTState} {off : Std.I64} {bs : MTSSet}
    {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x y : MTSSet) (s : MTState) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem (tb x) s ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem (tb y) s :=
  (keyMem_touchBack self st off bs tb h x s).trans
    (keyMem_touchBack self st off bs tb h y s).symm

/-- A `touch` write-back keeps the old keys. -/
theorem keyMem_touchBack_old {self : TO} {st : MTState} {off : Std.I64} {bs : MTSSet}
    {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    {s : MTState} (x : MTSSet)
    (hs : AutomataBuilder.WhitelistContentSpecs.KeyMem self s) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem (tb x) s :=
  (keyMem_touchBack self st off bs tb h x s).mpr (Or.inl hs)

/-- A `touch` write-back makes the touched state a key. -/
theorem keyMem_touchBack_self {self : TO} {st : MTState} {off : Std.I64} {bs : MTSSet}
    {tb : MTSSet → TO}
    (h : automata.tape_overlaps.TapeOverlaps.touch self st off = Result.ok (bs, tb))
    (x : MTSSet) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem (tb x) st :=
  (keyMem_touchBack self st off bs tb h x st).mpr (Or.inr rfl)

/-! ## §2 `validate_mutual_overlaps_for`

The function `touch`es the source state at offset `0` (creating the slot if it is absent), runs the
debug assertion over that slot and writes the slot back — so the result's keys are the input's
keys plus the source state, and nothing else.  The assertion's failure branch is a `panic` (a
`Result.fail`), which cannot be the `ok self'` the hypothesis names. -/

/-- **`validate_mutual_overlaps_for` only touches the source state.** -/
theorem keyMem_validate (self : TO) (st : MTState) (self' : TO)
    (h : automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for self st
      = Result.ok self') (s : MTState) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem self' s ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem self s ∨ s = st := by
  unfold automata.tape_overlaps.TapeOverlaps.validate_mutual_overlaps_for at h
  obtain ⟨v1, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨bs, tb⟩ := v1
  obtain ⟨it, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨v2, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨b, c⟩ := v2
  have h6' : (if b = true then Result.ok (tb bs) else _) = Result.ok self' := h6
  split at h6'
  · next hb =>
    rw [← Result.ok_injective h6']
    exact keyMem_touchBack self st 0#i64 bs tb h1 bs s
  · next hb =>
    obtain ⟨a, -, h7⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6'
    obtain ⟨u, -, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h7
    exact absurd h8 (by simp)

/-! ## §3 `insert_direct_overlap`

The body touches `(source, offset)` and `(target, -offset)` *before* the set insert reports
whether the overlap was already present, so the keys of the result are the input's keys plus the
two states — including when the insert returns `false` ("overlap already exists"), and including
the `set`-back.  In the same-tape mutual-exclusion branch the function returns the input
unchanged, so there the key set is untouched. -/

/-- **`insert_direct_overlap` grows the key set by exactly its two states.** -/
theorem keyMem_insertDirectOverlap_of_no_mutex (self : TO) (src tgt : MTState) (off : Std.I64)
    (hmt : automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion src tgt off
      = Result.ok false)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) (s : MTState) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem r.2 s ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem self s ∨ s = src ∨ s = tgt := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  rw [hmt] at hr
  simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false] at hr
  -- touch source off
  obtain ⟨v1, h1, hr1⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr
  obtain ⟨bs1, tb1⟩ := v1
  -- i := -off
  obtain ⟨i, h2, hr2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr1
  -- touch target i
  obtain ⟨v3, h3, hr3⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr2
  obtain ⟨bsT, tbT⟩ := v3
  -- touch source off again
  obtain ⟨v4, h4, hr4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr3
  obtain ⟨bsS, tbS⟩ := v4
  -- the set insert of the target
  obtain ⟨v5, h5, hr5⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr4
  obtain ⟨b1, bs6⟩ := v5
  cases b1 with
  | true =>
    -- inserted: touch the target again, insert the source, validate
    obtain ⟨v6, h6, hr6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr5
    obtain ⟨bs7, tb7⟩ := v6
    obtain ⟨b7, bs8, h7, hr7⟩ := bind_uncurry_eq_ok hr6
    obtain ⟨self', h8, hr8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr7
    obtain ⟨u, h9, hr9⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hr8
    have hfin : Result.ok (true, self') = Result.ok r := hr9
    rw [show r.2 = self' from (congrArg Prod.snd (Result.ok_injective hfin)).symm]
    rw [keyMem_validate (tb7 bs8) src self' h8 s]
    rw [keyMem_touchBack (tbS bs6) tgt i bs7 tb7 h6 bs8 s]
    rw [keyMem_touchBack (tbT bsT) src off bsS tbS h4 bs6 s]
    rw [keyMem_touchBack (tb1 bs1) tgt i bsT tbT h3 bsT s]
    rw [keyMem_touchBack self src off bs1 tb1 h1 bs1 s]
    tauto
  | false =>
    have hfin : Result.ok (false, tbS bs6) = Result.ok r := hr5
    rw [show r.2 = tbS bs6 from (congrArg Prod.snd (Result.ok_injective hfin)).symm]
    rw [keyMem_touchBack (tbT bsT) src off bsS tbS h4 bs6 s]
    rw [keyMem_touchBack (tb1 bs1) tgt i bsT tbT h3 bsT s]
    rw [keyMem_touchBack self src off bs1 tb1 h1 bs1 s]
    tauto

/-- **The mutual-exclusion branch returns the input unchanged.** -/
theorem keyMem_insertDirectOverlap_of_mutex (self : TO) (src tgt : MTState) (off : Std.I64)
    (hmt : automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion src tgt off
      = Result.ok true)
    (r : Bool × TO)
    (hr : automata.tape_overlaps.TapeOverlaps.insert_direct_overlap self src tgt off
      = Result.ok r) (s : MTState) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem r.2 s ↔
      AutomataBuilder.WhitelistContentSpecs.KeyMem self s := by
  unfold automata.tape_overlaps.TapeOverlaps.insert_direct_overlap at hr
  rw [hmt] at hr
  simp only [Aeneas.Std.bind_ok, ite_true, Result.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  exact Iff.rfl

/-! ## §4 What `StatesClosed` really needs

`reassignState` replaces the cell state of a key by the write map's image *on that key's own
tape*, so the closure of the key set under the reassignment is exactly "the write map writes
keys": no cross-tape reasoning, and no offset-`0` slot reading.  This is the reduction the
closure proof of §3's callers should use — the remaining code-level target is then
`∀ tn v, lookupBy eqU16 tn pw.entries = some v → KeyMem overlaps (tn, v)`, i.e. *the products'
written states are states of the overlap relation*. -/

/-- **A key reassigns to a key as soon as the write map's images are keys.** -/
theorem keyMem_reassignState {pw : AutomataBuilder.ComboLeafSpecs.PWMap} (overlaps : TO)
    (h : ∀ (tn : Std.U16) (v : Std.U32),
      lookupBy eqU16 tn pw.entries = some v →
        AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps
          (⟨tn, v⟩ : automata.terms_multitape.MultiTapeState))
    (s : MTState) (hs : AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps s) :
    AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps
      (AutomataBuilder.ComboLeafSpecs.reassignState pw s) := by
  unfold AutomataBuilder.ComboLeafSpecs.reassignState
  split
  · exact hs
  · next v hv => exact h s.tape_no v hv

/-- **`StatesClosed` from `get_states_for_tape`'s value and "the write map writes keys".**

`ast` is the state set `get_states_for_tape` returns (`GetStatesForTapeSpecs.
get_states_for_tape_spec`: its elements are exactly the keys of the overlap relation on tape `tn`),
and `hkey` is the only remaining code-level input: every cell state `pw` writes is itself a key of
the analysis.  Then every state of `ast`, reassigned, is again in `ast` — which is `href`'s
`StatesClosed`. -/
theorem statesClosed_of_keyMem {overlaps : TO} {ast : MTSSet}
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap} {tn : Std.U16}
    (hast : ∀ x : MTState, x ∈ ast.elems ↔
      (x.tape_no = tn ∧ ∃ v, (x, v) ∈ overlaps.overlaps.entries))
    (hkey : ∀ (tn' : Std.U16) (v : Std.U32),
      lookupBy eqU16 tn' pw.entries = some v →
        AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps
          (⟨tn', v⟩ : automata.terms_multitape.MultiTapeState)) :
    AutomataBuilder.OutputPathGlue.StatesClosed ast pw := by
  intro s hs
  rw [AutomataBuilder.BuildRemapStatePathsSpecs.memB_iff] at hs ⊢
  obtain ⟨htn, v, hv⟩ := (hast s).mp hs
  have hkm : AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps s := by
    show AutomataBuilder.WhitelistContentSpecs.KeysMem overlaps.overlaps.entries s
    rw [AutomataBuilder.WhitelistContentSpecs.keysMem_iff_mem]
    exact List.mem_map_of_mem hv
  have hkm' := keyMem_reassignState overlaps hkey s hkm
  have htn' : (AutomataBuilder.ComboLeafSpecs.reassignState pw s).tape_no = tn := by
    rw [AutomataBuilder.OutputPathGlue.reassignState_tape_no]; exact htn
  rw [hast]
  refine ⟨htn', ?_⟩
  have hm : (AutomataBuilder.ComboLeafSpecs.reassignState pw s) ∈
      AutomataBuilder.WhitelistContentSpecs.keysOf overlaps.overlaps.entries :=
    (AutomataBuilder.WhitelistContentSpecs.keysMem_iff_mem _ _).mp hkm'
  obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hm
  exact ⟨p.2, hpk ▸ hp⟩

/-- **The same, with `ast` instantiated at `get_states_for_tape`'s value** (the state set the
enumeration is handed).  This is `StatesClosed` with the only remaining input being `hkey`:
"every cell state the product write map writes is a key of the overlap relation". -/
theorem exists_statesClosed_get_states_for_tape (overlaps : TO) (tn : Std.U16)
    {pw : AutomataBuilder.ComboLeafSpecs.PWMap}
    (hkey : ∀ (tn' : Std.U16) (v : Std.U32),
      lookupBy eqU16 tn' pw.entries = some v →
        AutomataBuilder.WhitelistContentSpecs.KeyMem overlaps
          (⟨tn', v⟩ : automata.terms_multitape.MultiTapeState)) :
    ∃ ast : MTSSet,
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast ∧
        AutomataBuilder.OutputPathGlue.StatesClosed ast pw := by
  obtain ⟨ast, hget, hmem⟩ :=
    AutomataBuilder.GetStatesForTapeSpecs.get_states_for_tape_spec overlaps tn
  exact ⟨ast, hget, statesClosed_of_keyMem (pw := pw) (tn := tn) hmem hkey⟩

end AutomataBuilder.OverlapKeySpecs
