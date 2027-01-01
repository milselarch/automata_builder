/-
The `genList` half of handover 54's item 2: the **path-level** closure, with the pair hypothesis
restricted to whitelisted states.

`OutputPathGlue` §8 proved that the reassignment of a `genList` path is again a `genList` path,
from `WritesWhitelisted` and `AllowedClosed`.  `AllowedClosed` in turn was reduced (§9) to
`StatesClosed` + `OverlapClosed`, and `OverlapClosed` is *not* derivable from the analysis' rounds:
its `TripleClosed` reads the offset-`0` slot for **arbitrary** members, and the "mixed" cases (one
state's tape written by the product, the other's not) are false for the merged relation of a
general automata (see `OverlapClosedSpecs`' module header and
`/workspace/summaries/claim2_overlap_closed_finding.md`).

What the rounds *do* establish (`TapeOverlapsTripleChainRoundSpecs.triple_round_chain`) is the
pair of the products' **written** states, i.e. the case where both sides are whitelist cell states
of their tapes.  This module keeps that restriction all the way through the walk:

| lemma | content |
|---|---|
| `PairClosed` | the offset-`0` closure for **whitelisted** states (`reassign` on both sides) |
| **`PairClosedX`** | the **cross-tape** closure — `PairClosed` without the same-tape case, which is the half the walk reads and the one the analysis supplies (handover-58 finding 1: `PairClosed`'s same-tape case is *false* for a compiling instance) |
| `pairClosedX_of_pairClosed` | the all-pairs closure implies it |
| `pairClosed_of_cases` | `PairClosed` from `reassignState`'s four cases, each restricted (so the pair case is the one the rounds supply) |
| `allowed_map_reassign` | `allowed`'s closure for one step, from `StatesClosed` + `PairClosedX` + the last state's tape differing (`hne`) |
| `genPathFrom_map_reassignState` | the walk `GenPathFrom` is preserved (`Nodup` tape list: the prefix's tapes are never among the tapes still to come, which supplies `hne`) |
| **`mem_genList_map_reassignState`** | the reassigned path is a `genList` path — `RemapInvariants.href_of_genList_mem`'s residue |
| **`chained_pair_of_round`** (§4) | the rounds' contribution to `PairClosed`: at position `0` the round chains `(termState t, ⟨n₂, v₂⟩, 0)` into `(⟨n₁, v₁⟩, ⟨n₂, v₂⟩, 0)` (`TapeOverlapsTripleChainRoundSpecs.triple_round_chain` at offset `0`); `n₁ = n₂` gives `hsame` too |
| **`href_of_genList_pairs`** (§5) | `RemapInvariants.href_of_genList_mem` with `hp` supplied by §3: `href` without `OverlapClosed` |

The difference from `OutputPathGlue`'s versions is only in the *hypotheses*: `AllowedClosed`
(`∀ pfx s`) is replaced by `PairClosedX` on whitelisted states, which is exactly
`triple_round_chain`'s conclusion shape (both endpoints written states, different tapes) plus the
caller's own handling of the mixed cases.  `PairClosed` (all pairs) is kept because
`PairAccFixpointSpecs`' accumulator route produces it; `PairClosedX` is what the walk consumes, and
`PairOffZeroSpecs.pairClosedX_of_offZeroTotalX` derives it from a single cross-tape totality
hypothesis for an *arbitrary* write table.
-/
import AutomataBuilder.OutputPathGlue
import AutomataBuilder.OverlapClosedSpecs
import AutomataBuilder.TapeOverlapsTripleChainRoundSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet memB memB_iff cellStates
  allowed genList)
open AutomataBuilder.GenListPaths (GenPathFrom mem_genList_iff)
open AutomataBuilder.ComboLeafSpecs (reassignState)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted StatesClosed reassignState_tape_no
  mem_cellStates_reassignState)
open AutomataBuilder.OverlapClosedSpecs (slot0_of_some lookupBy_some_unique)
open AutomataBuilder.WhitelistContentSpecs (KeyMem KeysMem)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple slot triple_slot_iff)

namespace AutomataBuilder.OutputPathGluePairsSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-! ## §1 The pair hypothesis, on whitelisted states -/

/-- **The offset-`0` closure, restricted to whitelisted states**: reassigning an offset-`0` pair
of *whitelist* states (`cellStates`) is again an offset-`0` pair.  This is the form
`TapeOverlapsTripleChainRoundSpecs.triple_round_chain` supplies for the two-written case. -/
noncomputable def PairClosed (mtsm : automata.tape_overlaps.MultiTapeStatesMap) (overlaps : TO)
    (pw : PWMap) : Prop :=
  ∀ (prev s : MTState),
    prev.tape_cell_state ∈ cellStates mtsm prev.tape_no →
    s.tape_cell_state ∈ cellStates mtsm s.tape_no →
    Triple overlaps prev s 0#i64 →
    Triple overlaps (reassignState pw prev) (reassignState pw s) 0#i64

/-- **The cross-tape offset-`0` closure** — `PairClosed` with the same-tape case dropped, which is
the half the remap's `allowed` chain reads (`_build_remap_state_paths` appends one state per tape,
so the prefix's last state and the next state are always on different tapes).

The same-tape half is **not** a theorem about the merged relation: a state produced by a write (and
absent from `declare_initial_group_overlaps`' group) can lack `(s, s)` at offset `0` while
`compile_tapes` still succeeds — measured, see `PairOffZeroSpecs`' header and
`/workspace/measure58/counterexample_s58.txt`.  The cross-tape half held in every instance measured,
and `PairOffZeroSpecs.pairClosedX_of_offZeroTotalX` derives it from a single totality hypothesis
(for an *arbitrary* write table). -/
noncomputable def PairClosedX (mtsm : automata.tape_overlaps.MultiTapeStatesMap) (overlaps : TO)
    (pw : PWMap) : Prop :=
  ∀ (prev s : MTState),
    prev.tape_cell_state ∈ cellStates mtsm prev.tape_no →
    s.tape_cell_state ∈ cellStates mtsm s.tape_no →
    prev.tape_no ≠ s.tape_no →
    Triple overlaps prev s 0#i64 →
    Triple overlaps (reassignState pw prev) (reassignState pw s) 0#i64

/-- **The all-pairs closure implies the cross-tape one** (forget the same-tape half). -/
theorem pairClosedX_of_pairClosed {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {overlaps : TO} {pw : PWMap} (h : PairClosed mtsm overlaps pw) :
    PairClosedX mtsm overlaps pw := by
  intro prev s hprev hs _ htri
  exact h prev s hprev hs htri

/-- **`PairClosed` from the four `reassignState` cases, restricted.**  Same case analysis as
`OverlapClosedSpecs.tripleClosed_of_cases`, with every hypothesis restricted to whitelisted
states:

* `hpair` — both tapes written, distinct: the case `triple_round_chain` establishes;
* `hsame` — both written on the same tape (then the two lookups agree);
* `hmixedL` / `hmixedR` — exactly one side written (the caller's own case, false in general). -/
theorem pairClosed_of_cases {mtsm : automata.tape_overlaps.MultiTapeStatesMap} {overlaps : TO}
    {pw : PWMap} (hw : WritesWhitelisted mtsm pw)
    (hpair : ∀ (n1 n2 : Std.U16) (v v' : Std.U32), n1 ≠ n2 →
      lookupBy eqU16 n1 pw.entries = some v →
      lookupBy eqU16 n2 pw.entries = some v' →
      Triple overlaps (⟨n1, v⟩ : MTState) ⟨n2, v'⟩ 0#i64)
    (hsame : ∀ (n : Std.U16) (v : Std.U32),
      lookupBy eqU16 n pw.entries = some v →
      Triple overlaps (⟨n, v⟩ : MTState) ⟨n, v⟩ 0#i64)
    (hmixedL : ∀ (prev s : MTState) (v : Std.U32), Triple overlaps prev s 0#i64 →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      prev.tape_cell_state ∈ cellStates mtsm prev.tape_no →
      lookupBy eqU16 prev.tape_no pw.entries = some v →
      Triple overlaps (⟨prev.tape_no, v⟩ : MTState) s 0#i64)
    (hmixedR : ∀ (prev s : MTState) (v : Std.U32), Triple overlaps prev s 0#i64 →
      prev.tape_cell_state ∈ cellStates mtsm prev.tape_no →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      lookupBy eqU16 s.tape_no pw.entries = some v →
      Triple overlaps prev (⟨s.tape_no, v⟩ : MTState) 0#i64) :
    PairClosed mtsm overlaps pw := by
  intro prev s hprev hs htri
  show Triple overlaps (AutomataBuilder.ComboLeafSpecs.reassignState pw prev)
    (AutomataBuilder.ComboLeafSpecs.reassignState pw s) 0#i64
  unfold AutomataBuilder.ComboLeafSpecs.reassignState
  split
  · split
    · exact htri
    · rename_i h2
      exact hmixedR prev s _ htri hprev hs h2
  · rename_i v hv
    split
    · exact hmixedL prev s v htri hs hprev hv
    · rename_i v' hv'
      by_cases htn : prev.tape_no = s.tape_no
      · have hv'' : lookupBy eqU16 prev.tape_no pw.entries = some v' := by
          rw [htn]; exact hv'
        have hvv : v = v' :=
          AutomataBuilder.OverlapClosedSpecs.lookupBy_some_unique eqU16 hv hv''
        subst hvv
        simpa [htn] using hsame prev.tape_no v hv
      · exact hpair prev.tape_no s.tape_no v v' htn hv hv'

/-! ## §2 `allowed`, one step

`allowed overlaps ast pfx s` reads the prefix only through its last state (`allowed_cons`), so the
closure of `allowed` under the reassignment needs

* `StatesClosed` for the empty prefix, and
* `PairClosed` for a non-empty one — applied to the pair `(last pfx, s)`, both whitelisted (the
  prefix's last state because the walk put it there). -/

/-- `getLast?` commutes with `map`. -/
theorem getLast?_map {α β : Type _} (f : α → β) :
    ∀ l : List α, (l.map f).getLast? = (l.getLast?).map f
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys => getLast?_map f (y :: ys)

/-- **`allowed`'s closure for one step.**  The pair hypothesis is the *cross-tape* closure, so the
caller supplies that the prefix's last state is on a different tape than `s` (`hne`) — the remap's
walk gets it from the tape list being `Nodup` (`genPathFrom_map_reassignState`). -/
theorem allowed_map_reassign {mtsm : automata.tape_overlaps.MultiTapeStatesMap} {overlaps : TO}
    {ast : MTSSet} {pw : PWMap}
    (hst : StatesClosed ast pw) (hpair : PairClosedX mtsm overlaps pw)
    (pfx : List MTState) (s : MTState)
    (hwl : ∀ x ∈ pfx, x.tape_cell_state ∈ cellStates mtsm x.tape_no)
    (hs : s.tape_cell_state ∈ cellStates mtsm s.tape_no)
    (hne : ∀ (prev : MTState), pfx.getLast? = some prev → prev.tape_no ≠ s.tape_no)
    (h : allowed overlaps ast pfx s = true) :
    allowed overlaps ast (pfx.map (reassignState pw)) (reassignState pw s) = true := by
  cases hl : pfx.getLast? with
  | none =>
    have hpfx : pfx = [] := by
      cases pfx with
      | nil => rfl
      | cons x xs => simp at hl
    subst hpfx
    simpa [AutomataBuilder.BuildRemapStatePathsSpecs.allowed] using hst s h
  | some prev =>
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have hprevwl : prev.tape_cell_state ∈ cellStates mtsm prev.tape_no :=
      hwl prev (List.mem_append_right _ (List.mem_singleton_self prev))
    rw [AutomataBuilder.BuildRemapStatePathsSpecs.allowed_cons] at h
    cases hm : lookupBy mtStateBEq prev overlaps.overlaps.entries with
    | none => simp only [hm] at h; exact absurd h (by simp)
    | some m =>
      cases ho : lookupBy eqI64 0#i64 m.entries with
      | none => simp only [hm, ho] at h; exact absurd h (by simp)
      | some os =>
        simp only [hm, ho] at h
        have hmem : s ∈ os.elems := memB_iff s os.elems |>.mp h
        have htri : Triple overlaps prev s 0#i64 :=
          (AutomataBuilder.OverlapClosedSpecs.slot0_of_some prev hm ho s).mpr hmem
        obtain ⟨m', os', hm', ho', hx⟩ := hpair prev s hprevwl hs (hne prev hl) htri
        rw [show (l' ++ [prev]).map (reassignState pw) =
          l'.map (reassignState pw) ++ [reassignState pw prev] from by simp,
          AutomataBuilder.BuildRemapStatePathsSpecs.allowed_cons]
        simp only [hm', ho']
        exact memB_iff (reassignState pw s) os'.elems |>.mpr hx

/-! ## §3 The walk

The walk `GenPathFrom` carries, per step, the state's tape number, its whitelisted cell state and
its acceptance by `allowed`; §2 handles the last, `reassignState_tape_no` the first, and
`mem_cellStates_reassignState` the second.  The prefix's whitelisting is the extra induction
hypothesis that makes §2 applicable. -/

/-- **The walk is preserved by the reassignment** (whitelisted prefix, `Nodup` tape list).

The walk visits the tape list in order, one state per tape, so the prefix's tapes are never among
the tapes still to come (`hdisj`) — that is what supplies `allowed_map_reassign`'s `hne`.  The
invariant is preserved because the tape list is `Nodup`. -/
theorem genPathFrom_map_reassignState {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {overlaps : TO} {ast : MTSSet} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (hst : StatesClosed ast pw)
    (hpair : PairClosedX mtsm overlaps pw) :
    ∀ (tns : List Std.U16) (pfx rest : List MTState),
      tns.Nodup →
      (∀ x ∈ pfx, x.tape_no ∉ tns) →
      (∀ x ∈ pfx, x.tape_cell_state ∈ cellStates mtsm x.tape_no) →
      GenPathFrom mtsm overlaps ast tns pfx rest →
      GenPathFrom mtsm overlaps ast tns (pfx.map (reassignState pw)) (rest.map (reassignState pw)) := by
  intro tns
  induction tns with
  | nil =>
    intro pfx rest _ _ _ h
    have h' : rest = [] := h
    show rest.map (reassignState pw) = []
    rw [h']
    rfl
  | cons tn tns ih =>
    intro pfx rest hnd hdisj hwl h
    have hnd' : tns.Nodup := hnd.of_cons
    have htn : tn ∉ tns := (List.nodup_cons.mp hnd).1
    match rest with
    | [] => exact h
    | s :: rest' =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [AutomataBuilder.OutputPathGlue.reassignState_tape_no, h1]
      · exact AutomataBuilder.OutputPathGlue.mem_cellStates_reassignState hw s h1 h2
      · refine allowed_map_reassign hst hpair pfx s hwl (by rw [h1]; exact h2) ?_ h3
        intro prev hl
        obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hl
        have hnotin : prev.tape_no ∉ tn :: tns :=
          hdisj prev (List.mem_append_right _ (List.mem_singleton_self prev))
        intro he
        rw [h1] at he
        exact hnotin (by rw [he]; exact List.mem_cons_self)
      · have hmap : (pfx ++ [s]).map (reassignState pw) =
            pfx.map (reassignState pw) ++ [reassignState pw s] := by simp
        rw [← hmap]
        refine ih (pfx ++ [s]) rest' hnd' ?_ ?_ h4
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact fun hc => hdisj x hx' (List.mem_cons_of_mem tn hc)
          · rw [List.mem_singleton] at hx'
            subst hx'
            rw [h1]
            exact htn
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hwl x hx'
          · rw [List.mem_singleton] at hx'
            subst hx'
            rw [h1]
            exact h2

/-- **The reassigned path is a `genList` path.**  This is `RemapInvariants.href_of_genList_mem`'s
`hp`, with `OutputPathGlue`'s `AllowedClosed` replaced by the whitelisted-state pair closure. -/
theorem mem_genList_map_reassignState {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {overlaps : TO} {ast : MTSSet} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (hst : StatesClosed ast pw)
    (hpair : PairClosedX mtsm overlaps pw) :
    ∀ (tns : List Std.U16), tns.Nodup → ∀ {l : List MTState},
      l ∈ genList mtsm overlaps ast tns [] →
      l.map (reassignState pw) ∈ genList mtsm overlaps ast tns [] := by
  intro tns hnd l hl
  obtain ⟨rest, hrest, hval⟩ :=
    (AutomataBuilder.GenListPaths.mem_genList_iff mtsm overlaps ast tns []).mp hl
  have hgen := genPathFrom_map_reassignState hw hst hpair tns [] rest hnd
    (by intro x hx; exact absurd hx (by simp))
    (by intro x hx; exact absurd hx (by simp)) hrest
  refine (AutomataBuilder.GenListPaths.mem_genList_iff mtsm overlaps ast tns []).mpr
    ⟨rest.map (reassignState pw), ?_, ?_⟩
  · simpa using hgen
  · rw [hval]; simp


/-! ## §4 From the round to the pair surface

`TapeOverlapsTripleChainRoundSpecs.triple_round_chain` is the round-level statement, stated with
the offset arithmetic (`off`, `-.off`, `off + k`) as free variables with equations — the caller has
to name them.  For the `genList` residue the offsets are all `0`: the term sits at position `0`
(so the round calls `propagate_overlap` with `off = 0`), the previous round wrote the pair at
offset `0`, and `-. 0 + 0 = 0`.  This section fixes that instantiation, which is what turns
`triple_round_chain` into `PairClosed`'s `hpair`.

Three remarks on the hypotheses, all inherited from `triple_round_chain`:

* the *row* triple `(termState t, ⟨n₂, v₂⟩, 0)` must already be in the round's **input** relation
  (`st.tape_overlaps`) — it is the *previous* round's `triple_round_written` at the same term (same
  tape, hence the same row), so a caller running the rounds in order has it;
* `z = ⟨n₂, v₂⟩` must survive the round's deletions (`delete_state`), i.e. not be a disappeared
  state, and the whitelist must sanction the chained pair (`hwl`);
* the mutex test is taken in `has_tape_mutual_exclusion`'s form (the analysis' statement) and
  turned into the loop's inline test by `MutexL_of_HTME`.

`n₁ = n₂` is *not* excluded: with `v₁ = v₂ = v` the same lemma gives `(⟨n, v⟩, ⟨n, v⟩, 0)`, which
is `pairClosed_of_cases`' `hsame` (and there the mutex test is trivially `ok false`, since the two
states agree).  What is left for a caller is the *mixed* cases — where one side's tape is not a
key of `pw`, so `reassignState` leaves it alone — and, for `hpair`, the existence of a term of `p`
on tape `n₂` at position `0` (a fact about the combos the product comes from, not about the
relation): the round can only chain through a row a *term* of the product touches. -/

/-- The negated zero offset (the round's `-term.position` at position `0`). -/
theorem neg_zero : (-. (0#i64) : Result Std.I64) = Result.ok 0#i64 := by
  rw [show (-. (0#i64) : Result Std.I64) = IScalar.neg 0#i64 from rfl]
  unfold IScalar.neg
  rfl

/-- The chained offset at position `0`: `-. 0 + 0 = 0`. -/
theorem zero_add_zero : ((0#i64 + 0#i64 : Result Std.I64) = Result.ok 0#i64) := rfl

abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev MProductSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState MProductSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev MutexL := AutomataBuilder.TapeOverlapsTripleChainSpecs.MutexL
abbrev termState := AutomataBuilder.TapeOverlapsTripleRoundSpecs.termState

/-- **The round chains a pair of written states.**  `triple_round_chain` at position `0`: the
term `t` of the product `p` sits at position `0` on tape `n₂`, the input relation holds
`(termState t, ⟨n₂, v₂⟩, 0)` (the previous round's direct triple), and the round's result — the
*output* state `(tof)` — holds `(⟨n₁, v₁⟩, ⟨n₂, v₂⟩, 0)`.  This is `PairClosed`'s `hpair`, with
the product's write map supplying both written states. -/
theorem chained_pair_of_round
    (self : MTB) (st : TOFSMState) (verbose : Bool) (sw : SWMap)
    (val : OptRes) (tof : TOFSMState)
    (hsw : automata.multi_tape_builder.MultiTapeBuilder.determine_state_written st verbose
      = Result.ok sw)
    (hco : automata.multi_tape_builder.MultiTapeBuilder.create_optimizations st sw verbose
      = Result.ok (core.result.Result.Ok val))
    (h : automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps self st verbose
      = Result.ok (core.result.Result.Ok tof))
    {p : MTP} (hp : p ∈ st.relevant_input_products.elems)
    {pw : WriteMap} {n1 n2 : Std.U16} {v1 v2 : Std.U32}
    (hsat : automata.tape_overlaps.is_product_satisfiable p st.tape_overlaps false
      = Result.ok true)
    (hget : automata.product_writes_map.ProductWritesMap.get st.product_writes_map p
      = Result.ok (some pw))
    (h1 : lookupBy eqU16 n1 pw.entries = some v1)
    (h2 : lookupBy eqU16 n2 pw.entries = some v2)
    {t : MTT} (ht : t ∈ p._terms.val)
    (hpos : t.position = 0#i64)
    (hprev : Triple st.tape_overlaps (termState t) (⟨n2, v2⟩ : MTState) 0#i64)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hmx : AutomataBuilder.TapeOverlapsTripleChainRoundSpecs.HTME
      (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 = Result.ok false)
    (hnez : (⟨n2, v2⟩ : MTState) ∉ val.disappeared_states.elems)
    (hwl : ∀ (r₀ : AutomataBuilder.TapeOverlapsTripleChainRoundSpecs.TO)
        (source_state : MTState)
        (wrow : AutomataBuilder.TapeOverlapsTripleChainRoundSpecs.OffMap),
        lookupBy mtStateBEq source_state val.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved source_state off' t'
            (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64) :
    Triple tof.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  have hneg' : -. t.position = Result.ok 0#i64 := by rw [hpos]; exact neg_zero
  have hmx' : MutexL n1 v1 0#i64 (⟨n2, v2⟩ : MTState) = false :=
    AutomataBuilder.TapeOverlapsTripleChainRoundSpecs.MutexL_of_HTME n1 v1 0#i64 ⟨n2, v2⟩ hmx
  exact AutomataBuilder.TapeOverlapsTripleChainRoundSpecs.triple_round_chain self st verbose sw
    val tof hsw hco h p hp pw n1 v1 hsat hget h1 t ht 0#i64 hneg' (⟨n2, v2⟩ : MTState) 0#i64
    0#i64 0#i64 hprev neg_zero zero_add_zero (by simpa using hlo) (by simpa using hhi) hmx'
    hnez hwl


/-! ## §5 `href` from the pair surface

`RemapInvariants.href_of_genList_mem` asks for exactly one thing (`hp`): the *reassigned* path is
one of the enumeration's paths.  §3 supplies it from `WritesWhitelisted`, `StatesClosed` and
`PairClosed`, so the `href` of the remap can be had without `OutputPathGlue.OverlapClosed` — the
false-for-a-general-automata statement — provided the caller covers `PairClosed`'s same-tape and
mixed cases (or has no such pairs). -/

/-- **`href` from the three pair-level halves.**  The `OverlapClosed`-free form of
`RemapInvariants.href_of_genList_closed`. -/
theorem href_of_genList_pairs {r : AutomataBuilder.RemapInvariants.MP}
    (hidx : AutomataBuilder.RemapAbstraction.Indexed r)
    {sp : AutomataBuilder.RemapInvariants.MPaths}
    (hcov : AutomataBuilder.RemapInvariants.Covers r sp.val)
    {mtsm : automata.tape_overlaps.MultiTapeStatesMap} {overlaps : TO} {ast : MTSSet}
    {tns : List Std.U16} {pw : PWMap}
    (hsp : sp.val.map (fun x => x.val) = genList mtsm overlaps ast tns [])
    (htnd : tns.Nodup)
    (hw : WritesWhitelisted mtsm pw) (hst : StatesClosed ast pw)
    (hpair : PairClosedX mtsm overlaps pw)
    {sp0 : AutomataBuilder.RemapInvariants.MPV} (hsp0 : sp0 ∈ sp.val)
    (hH : AutomataBuilder.ComboLeafSpecs.HaltB
      (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false)
    (hV : AutomataBuilder.ComboLeafSpecs.VoidB
      (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) = false) :
    ∃ u : Std.U32,
      AutomataBuilder.ComboLeafSpecs.remapRes r
        (alloc.vec.Vec.deref
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw)) = .Ok u ∧
      (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw, u) ∈
        r.tape_state_path_remap.entries := by
  have hmem : sp0.val ∈ genList mtsm overlaps ast tns [] := by
    rw [← hsp]
    exact List.mem_map_of_mem hsp0
  have hrv : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val
      = sp0.val.map (reassignState pw) := by
    simp [AutomataBuilder.ComboAppSpecs.reassignedPath, alloc.vec.Vec.from_val,
      alloc.vec.Vec.deref]
  have hp : (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp0) pw).val
      ∈ genList mtsm overlaps ast tns [] := by
    rw [hrv]
    exact mem_genList_map_reassignState hw hst hpair tns htnd hmem
  exact AutomataBuilder.RemapInvariants.href_of_genList_mem hidx hcov mtsm overlaps ast tns hsp
    hsp0 hp hH hV

end AutomataBuilder.OutputPathGluePairsSpecs
