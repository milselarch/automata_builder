/-
The pair-route accumulator over the overlap fixpoint (handover 56, item 1).

`OverlapAccSpecs`/`OverlapAccFixpointSpecs` carry the *key* side of `TapeOverlapsFSM::merge`: a
mutex-free triple `(x, ⟨tn,c⟩, off)` for every written cell lives in *some* state of the FSM, and
`fsm_merge_key` turns it into the merged relation's keys.  The pair route of `PairClosed`
(`PairClosedRoundSpecs`) needs a different accumulator, because

* the object accumulated is a **pair of two written cells** at offset `0`
  (`Triple tof.tape_overlaps ⟨n₁,v₁⟩ ⟨n₂,v₂⟩ 0`), not a term-state triple, and
* `PairClosed` reads its pairs off **one write table** `pw` (the one being remapped,
  `WhitelistPairsSpecs`), so the accumulator is indexed by that table.

| lemma | content |
|---|---|
| `PairHere pw st` (§1) | `st`'s relation holds every pair of `pw`'s cells at offset `0` — the per-state fact |
| `PairAcc pw sts` (§1) | **the accumulator**: every pair of `pw`'s cells has its offset-`0` triple in *some* state of the list |
| `pairAcc_mono` / `pairAcc_insert` / `pairAcc_push` / `pairAcc_of_here` (§1) | the container layer: monotone in the list, preserved by `TapeOverlapsFSM::insert`, established by an appended `PairHere` state |
| `ReadyDZ pw pred prev` (§2) | the pair route's **two-state** readiness: `DirectZero pred prev` (the chain's input, handover-55) **and** `PairCover pred prev pw` |
| `pairHere_of_ready` (§2) | readiness + one round ⟹ `PairHere` of the round's output (`PairClosedRoundSpecs.pairTriple_of_zero`) |
| `pairCover_of_product` (§2) | the cover from **one product** (`pw` is a single product's write table): its per-pair existential collapses, so the item-3 residue is per-round facts about that product |
| `directZero_step` (§2) | the round's direct triples, uniformly in the state (`directZero_of_round`): the loop's `hdz` |
| `Inv` / `CounterBound` (§3) | the loop's invariant and the run-level termination bound |
| `insertPhase_pair_spec` (§3) | the loop's step: `insert` + the induction hypothesis |
| **`build_overlaps_fsm_loop_pairAcc`** (§3) | **the fixpoint**: from `Inv` at the start, every `Ok` result's state list satisfies `PairAcc pw` |
| `triple_pair_of_acc` / **`pairClosed_of_acc`** (§4) | `PairAcc` + `fsm_merge_triple` + `pairClosed_of_cases` ⟹ **`PairClosed` at the merged relation** |
| `triple_create_whitelist_for_offset` (§6) | `create_whitelist_for_offset` only `touch`es (empty rows), so it keeps every triple |
| **`pairClosed_of_merge_whitelist`** (§6) | the same at the relation `compile_tapes` actually hands to the remap (the merge transported through `create_whitelist_for_offset`'s `touch` write-backs) |

### Why the accumulator needs *two* states (`ReadyDZ`)

The pair route composes **two** rounds (`pairTriple_of_rounds`): the pair is chained out of the
direct triple at offset `0` that the *previous* round wrote.  So the facts the next round consumes
are about the pair `(pred, prev)` of states, and are produced one round earlier.  `DirectZero pred
prev` (not `DirectZero prev prev`) is what the chain reads, so the invariant cannot be per-state.
Two design points make the threading cheap:

* the step uses `PairClosedRoundSpecs.pairTriple_of_zero`, i.e. it takes `DirectZero pred prev` as a
  *hypothesis* instead of deriving it from the round `pred → prev`.  The invariant therefore carries
  no round equation, which is what lets the *initial* call supply a virtual predecessor (finding 4 of
  handover 56: `DirectZero tof0 tof0` is false, so the base case is a genuine caller residue);
* the next invariant's readiness is `ReadyDZ pw prev val`, and `DirectZero prev val` is the *current*
  round's own `directZero_of_round` (§2) — nothing has to be chained across two rounds.

### The hypotheses (all residues, none of them a container fact)

* `hround` — the round of any state succeeds (the fixpoint's reachable states are not `Err`);
* `hdz` / `hcov` — per round `a → val`: the round's output carries the direct triples of `a`'s
  products (`directZero_step`) and `PairCover a val pw` (`pw` is still a write table of the
  product, and the product is still relevant and satisfiable — handover 56's finding 3: the write map
  is a *sub*-map of the previous round's, so this follows from a purge lemma that does not exist yet;
  relevance is recomputed non-monotonically, so it is a genuine residue);
* `hres` — the round's per-term whitelist/deletion residue of the *pair* chain
  (`pairTriple_of_zero`'s `hside_cur`), uniform in the state;
* `hkeep` — `insert` did not append the round's state (`find_state`/`PartialEq`), so the list keeps
  the pairs and the state it points at is ready for the next chain.  Not provable at this modelling
  level (`BTreeSet::eq` is an axiom, `Slice::Iter::position` has no model) — same status as
  `OverlapAccFixpointSpecs.hkeep`;
* `hpos` — the index `find_state` returns is a valid index;
* `hins` — `insert` does not panic;
* `hsucc` — the run-level termination bound `CounterBound`.

### The base case (handover 56, finding 4)

The pre of `build_overlaps_fsm_loop_pairAcc` at the loop's start is `Inv` with the list still
`[tof0]`, i.e. the caller supplies a **virtual predecessor** `pred₀` of `tof0` with
`DirectZero pred₀ tof0` and `PairCover pred₀ tof0 pw`.  The first round then chains the pairs into
its own output (`pairHere_of_ready`) and `pairAcc_push` establishes the accumulator; nothing else is
needed from the base case.
-/
import AutomataBuilder.PairClosedRoundSpecs
import AutomataBuilder.OverlapAccFixpointSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)

namespace AutomataBuilder.PairAccFixpointSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM
abbrev TOFErr := automata.tape_overlaps_fsm.TapeOverlapsFSMError
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev PWM := automata.product_writes_map.ProductWritesMap
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations
noncomputable abbrev is_product_satisfiable := automata.tape_overlaps.is_product_satisfiable
noncomputable abbrev PWMget := automata.product_writes_map.ProductWritesMap.get
abbrev termState := AutomataBuilder.TapeOverlapsTripleRoundSpecs.termState
abbrev NotRemoved := AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved
abbrev PairCover := AutomataBuilder.PairClosedRoundSpecs.PairCover
abbrev DirectZero := AutomataBuilder.PairClosedRoundSpecs.DirectZero

/-! ## §1 The accumulator

`PairClosed`'s `hpair`/`hsame` are exactly `PairHere` for the merged relation, so the thing to
accumulate is the pair itself; the list form `PairAcc` is what `TapeOverlapsFSM::merge` makes
available (`fsm_merge_triple` only needs *one* state holding the triple). -/

/-- **The per-state fact**: `st`'s relation holds the offset-`0` triple of every pair of `pw`'s
cells.  (This is `triple_pair_of_cover`'s conclusion, with the cover's data discharged.) -/
def PairHere (pw : WriteMap) (st : TOFSMState) : Prop :=
  ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
    lookupBy eqU16 n1 pw.entries = some v1 →
    lookupBy eqU16 n2 pw.entries = some v2 →
    Triple st.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64

/-- **The accumulator**: every pair of `pw`'s cells has its offset-`0` triple in *some* state of the
list.  This is `Acc`'s shape (`OverlapAccSpecs`) with the written-cell triple replaced by the pair
triple, and the write table fixed. -/
def PairAcc (pw : WriteMap) (sts : List TOFSMState) : Prop :=
  ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
    lookupBy eqU16 n1 pw.entries = some v1 →
    lookupBy eqU16 n2 pw.entries = some v2 →
    ∃ st ∈ sts, Triple st.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64

/-- **The accumulator is monotone in the state list.** -/
theorem pairAcc_mono {pw : WriteMap} {sts sts' : List TOFSMState}
    (hsub : ∀ st ∈ sts, st ∈ sts') (h : PairAcc pw sts) : PairAcc pw sts' := by
  intro n1 n2 v1 v2 h1 h2
  obtain ⟨st, hst, htri⟩ := h n1 n2 v1 v2 h1 h2
  exact ⟨st, hsub st hst, htri⟩

/-- **A `PairHere` state makes the accumulator.** -/
theorem pairAcc_of_here {pw : WriteMap} {sts : List TOFSMState} {st : TOFSMState}
    (hst : st ∈ sts) (h : PairHere pw st) : PairAcc pw sts := by
  intro n1 n2 v1 v2 h1 h2
  exact ⟨st, hst, h n1 n2 v1 v2 h1 h2⟩

/-- **`insert` keeps the accumulator** (`fsm_insert_spec`: the state list is unchanged or gains the
inserted state at its end). -/
theorem pairAcc_insert {pw : WriteMap} {fsm : TOFSM} {idx : Std.Usize} {st : TOFSMState}
    {r : core.result.Result (Std.Usize × Bool) automata.tape_overlaps_fsm.TapeOverlapsFSMError}
    {fsm' : TOFSM}
    (h : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx st = Result.ok (r, fsm'))
    (hacc : PairAcc pw fsm.fsm_states.val) :
    PairAcc pw fsm'.fsm_states.val := by
  obtain hkeep | hpush :=
    AutomataBuilder.OverlapKeyFSMSpecs.fsm_insert_spec fsm idx st r fsm' h
  · rw [hkeep]
    exact hacc
  · rw [hpush]
    exact pairAcc_mono (fun s hs => List.mem_append_left _ hs) hacc

/-- **A `insert` that appends a `PairHere` state establishes the accumulator.** -/
theorem pairAcc_push {pw : WriteMap} {fsm : TOFSM} {st : TOFSMState} {fsm' : TOFSM}
    (hpush : fsm'.fsm_states.val = fsm.fsm_states.val ++ [st])
    (h : PairHere pw st) :
    PairAcc pw fsm'.fsm_states.val :=
  pairAcc_of_here (by rw [hpush]; exact List.mem_append_right _ (List.mem_singleton_self st)) h

/-! ## §2 The round's contribution

Two rounds are needed to make a pair, so the readiness the next round consumes is about a *pair* of
states: `DirectZero pred prev` (the chain's input, the previous round's own output) and
`PairCover pred prev pw` (one product, relevant at both rounds, with the same write table).
`pairTriple_of_zero` takes the first as a hypothesis, so the step below never needs the round
equation `pred → prev`. -/

/-- **The pair route's readiness**: the chain's input at `prev` (from `pred`'s products) and the
product cover for the write table `pw`. -/
def ReadyDZ (pw : WriteMap) (pred prev : TOFSMState) : Prop :=
  DirectZero pred prev ∧ PairCover pred prev pw

/-- **Readiness + one round give the pairs in the round's output** — `pairTriple_of_zero` with the
cover supplying the product data and the caller's `hres` the round's per-term residue.  This is the
`Carries`-analogue of the pair route: what the loop's step needs from the semantics. -/
theorem pairHere_of_ready (self : MTB) (verbose : Bool) {pw : WriteMap}
    {pred prev val : TOFSMState}
    (hcur : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok val))
    (hready : ReadyDZ pw pred prev)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres : ∀ (st : TOFSMState) (sw : SWMap) (opt : OptRes) (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    PairHere pw val := by
  intro n1 n2 v1 v2 h1 h2
  obtain ⟨hzero, hcover⟩ := hready
  obtain ⟨p, t, hp_st, hp_prev, hsat_st, hsat_prev, hget_st, hget_prev, ht, hpos⟩ :=
    hcover n1 n2 v1 v2 h1 h2
  exact AutomataBuilder.PairClosedRoundSpecs.pairTriple_of_zero self prev val verbose hcur hzero
    hp_st hp_prev hsat_st hsat_prev hget_st hget_prev h1 h2 ht hpos hlo hhi
    (fun sw opt hsw hopt => hres prev sw opt n1 n2 v1 v2 hsw hopt)

/-- **The cover from a single product** — the form the pipeline has (handover 56's item 3): `pw` is
*one* product's write table (`CompileTapesRefinement.WritesBound`), so the cover's per-pair
existential is discharged by the same product `p` (and the same position-`0` term) for every pair of
`pw`'s cells.  What is left of the cover is then a per-round statement about `p` alone: it is
relevant and satisfiable at both rounds and still writes `pw` there (handover 56's finding 3: the
write map is a sub-map of the previous round's, relevance is recomputed). -/
theorem pairCover_of_product {pred prev : TOFSMState} {p : MTP} {pw : WriteMap} {t : MTT}
    (hp_prev : p ∈ prev.relevant_input_products.elems)
    (hp_pred : p ∈ pred.relevant_input_products.elems)
    (hsat_prev : is_product_satisfiable p prev.tape_overlaps false = Result.ok true)
    (hsat_pred : is_product_satisfiable p pred.tape_overlaps false = Result.ok true)
    (hget_prev : PWMget prev.product_writes_map p = Result.ok (some pw))
    (hget_pred : PWMget pred.product_writes_map p = Result.ok (some pw))
    (ht : t ∈ p._terms.val) (hpos : t.position = 0#i64) :
    PairCover pred prev pw := by
  intro n1 n2 v1 v2 _ _
  exact ⟨p, t, hp_prev, hp_pred, hsat_prev, hsat_pred, hget_prev, hget_pred, ht, hpos⟩

/-- **The round's direct triples, uniformly in the state** — `directZero_of_round` with the per-term
residue pulled out, in the form the fixpoint's `hdz` uses. -/
theorem directZero_step (self : MTB) (verbose : Bool)
    (hres : ∀ (a : TOFSMState) (sw : SWMap) (opt : OptRes) (p : MTP) (pw : WriteMap)
        (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written a verbose = Result.ok sw →
      create_optimizations a sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ a.relevant_input_products.elems →
      is_product_satisfiable p a.tape_overlaps false = Result.ok true →
      PWMget a.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64)) :
    ∀ (a val : TOFSMState),
      transition_overlaps self a verbose = Result.ok (core.result.Result.Ok val) →
      DirectZero a val := by
  intro a val h
  exact AutomataBuilder.PairClosedRoundSpecs.directZero_of_round self a val verbose h
    (fun sw opt p pw n2 v2 t hsw hopt hp hsat hget h2 ht hpos =>
      hres a sw opt p pw n2 v2 t hsw hopt hp hsat hget h2 ht hpos)

/-! ## §3 The fixpoint

`build_overlaps_fsm_loop` walks the rounds `tof0 → tof1 → …` and appends each to the list, so the
invariant has to carry the round's *input* together with its predecessor (`ReadyDZ pw pred prev`).
The accumulator part is the disjunction "`PairAcc` holds, or the list is still the initial
singleton" — in the second case the next step establishes it (`pairAcc_push` + `pairHere_of_ready`),
which is why the base case only has to supply a virtual predecessor (§2's header). -/

/-- The loop's invariant. -/
def Inv (self : MTB) (verbose : Bool) (tof0 : TOFSMState) (pw : WriteMap)
    (fsm : TOFSM) (prev_idx : Std.Usize) : Prop :=
  ∃ (pred prev : TOFSMState),
    fsm.fsm_states.val[prev_idx.val]? = some prev ∧
      ReadyDZ pw pred prev ∧
      (PairAcc pw fsm.fsm_states.val ∨ fsm.fsm_states.val = [tof0])

/-- **The run-level termination bound** (as `OverlapAccFixpointSpecs.CounterBound`): on every state
reachable with `Inv`, the round counter is below `Usize.max`. -/
def CounterBound (self : MTB) (verbose : Bool) (tof0 : TOFSMState) (pw : WriteMap) : Prop :=
  ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
    Inv self verbose tof0 pw fsm prev_idx → round_no.val < Std.Usize.max

/-- **The round's insert phase for the pair accumulator.**

`insert` either appends the round's state — and then the accumulator is kept (`pairAcc_mono`) or
established from the new state's own pairs (`pairAcc_push`, `hhere`) — or it keeps the list, in
which case `hkeep` supplies both the kept pairs and the readiness of the state it points at. -/
theorem insertPhase_pair_spec
    (f : TOFSM → Std.Usize → Std.Usize →
      Result (core.result.Result TOFSM CTErr))
    (self : MTB) (verbose : Bool) (tof0 : TOFSMState) (pw : WriteMap)
    (fsm : TOFSM) (prev_idx rn1 : Std.Usize) (pred prev val : TOFSMState)
    (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM)
    (hhere : PairHere pw val)
    (hdz1 : DirectZero prev val)
    (hcov1 : PairCover prev val pw)
    (hinv : PairAcc pw fsm.fsm_states.val ∨ fsm.fsm_states.val = [tof0])
    (hins1 : automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm prev_idx val
      = Result.ok (core.result.Result.Ok (ni, upd), fsm1))
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hkeep : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize)
        (upd : Bool) (fsm1 : TOFSM) (prev : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states →
      ReadyDZ pw prev val → PairHere pw val →
      PairAcc pw fsm1.fsm_states.val ∧
        ∃ prev' : TOFSMState, fsm1.fsm_states.val[ni.val]? = some prev' ∧
          ReadyDZ pw prev prev')
    (hf : ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      Inv self verbose tof0 pw fsm prev_idx →
      Std.WP.dspec (f fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → PairAcc pw fsm'.fsm_states.val)) :
    Std.WP.dspec (if upd = true then f fsm1 ni rn1
        else Result.ok (core.result.Result.Ok fsm1))
      (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → PairAcc pw fsm'.fsm_states.val) := by
  have hcases := AutomataBuilder.OverlapAccFixpointSpecs.fsm_insert_cases fsm prev_idx val ni upd
    fsm1 hins1
  split
  · -- the loop continues
    rename_i hupd
    have hnext : Inv self verbose tof0 pw fsm1 ni := by
      rcases hcases with ⟨hpush, hni, -⟩ | ⟨hframe, hkeepcase⟩
      · -- appended: the new readiness is the round's own output, the pairs come from `val`
        refine ⟨prev, val, ?_, ⟨hdz1, hcov1⟩, Or.inl ?_⟩
        · rw [hpush, hni]; simp
        · rcases hinv with hacc | hsts
          · rw [hpush]
            exact pairAcc_mono (fun s hs => List.mem_append_left _ hs) hacc
          · exact pairAcc_push hpush hhere
      · rcases hkeepcase with hfalse | ⟨i, hfind, hni⟩
        · rw [hfalse] at hupd
          exact absurd hupd (by simp)
        · obtain ⟨st, hst⟩ := hpos fsm val i hfind
          obtain ⟨hacc, prev', hprev', hready'⟩ :=
            hkeep fsm prev_idx val ni upd fsm1 prev hins1 hframe ⟨hdz1, hcov1⟩ hhere
          exact ⟨prev, prev', hprev', hready', Or.inl hacc⟩
    exact hf fsm1 ni rn1 hnext
  · -- the loop stops
    rename_i hupd
    have hacc : PairAcc pw fsm1.fsm_states.val := by
      rcases hcases with ⟨-, -, hupdt⟩ | ⟨hframe, -⟩
      · exact absurd hupdt hupd
      · rcases hinv with hacc | hsts
        · rw [hframe]; exact hacc
        · exact (hkeep fsm prev_idx val ni upd fsm1 prev hins1 hframe ⟨hdz1, hcov1⟩ hhere).1
    simp only [Std.WP.dspec_ok]
    intro fsm' h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact hacc

/-! ## §4 The fixpoint and the merged relation -/

/-- **The pair accumulator over the overlap fixpoint.**  Starting from a state list satisfying `Inv`
(`TapeOverlapsFSM::new tof0` plus the caller's virtual predecessor, §2's header), every `Ok` result
keeps a `PairHere` state for every pair of `pw`'s cells.

The hypotheses are §3's residues; `hdz`/`hcov` are the per-round facts (`directZero_step` and the
cover lemma the caller has for each round), `hres` is `pairHere_of_ready`'s, and
`hkeep`/`hpos`/`hins`/`hsucc` are the container facts that are not available at this modelling level
(`OverlapAccFixpointSpecs`). -/
theorem build_overlaps_fsm_loop_pairAcc
    (pwm : PWM)
    (im : indexmap.map.IndexMap MTP Std.U32 std.hash.random.RandomState)
    (mttg : automata.multi_tape_transition.MultiTapeTransitionsGroup)
    (v : alloc.vec.Vec Std.U16) (i i1 : Std.I64) («to» : TO)
    (verbose : Bool) (tof0 : TOFSMState) (pw : WriteMap)
    (hround : ∀ (prev : TOFSMState), ∃ (val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } prev verbose = Result.ok (core.result.Result.Ok val))
    (hdz : ∀ (a val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } a verbose = Result.ok (core.result.Result.Ok val) →
      DirectZero a val)
    (hcov : ∀ (a val : TOFSMState),
      automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
        { prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } a verbose = Result.ok (core.result.Result.Ok val) →
      PairCover a val pw)
    (hlo : i.val ≤ 0) (hhi : 0 ≤ i1.val)
    (hres : ∀ (st : TOFSMState) (sw : SWMap) (opt : OptRes) (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64))
    (hkeep : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState) (ni : Std.Usize)
        (upd : Bool) (fsm1 : TOFSM) (prev : TOFSMState),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1) →
      fsm1.fsm_states = fsm.fsm_states →
      ReadyDZ pw prev val → PairHere pw val →
      PairAcc pw fsm1.fsm_states.val ∧
        ∃ prev' : TOFSMState, fsm1.fsm_states.val[ni.val]? = some prev' ∧
          ReadyDZ pw prev prev')
    (hpos : ∀ (fsm : TOFSM) (val : TOFSMState) (idx : Std.Usize),
      automata.tape_overlaps_fsm.TapeOverlapsFSM.find_state fsm val = Result.ok (some idx) →
      ∃ st, fsm.fsm_states.val[idx.val]? = some st)
    (hins : ∀ (fsm : TOFSM) (idx : Std.Usize) (val : TOFSMState),
      Inv ({ prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } : MTB) verbose tof0 pw fsm idx →
      (∃ (ni : Std.Usize) (upd : Bool) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Ok (ni, upd), fsm1)) ∨
      (∃ (e : TOFErr) (fsm1 : TOFSM),
        automata.tape_overlaps_fsm.TapeOverlapsFSM.insert fsm idx val
          = Result.ok (core.result.Result.Err e, fsm1)))
    (hsucc : CounterBound ({ prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } : MTB) verbose tof0 pw) :
    ∀ (fsm : TOFSM) (prev_idx round_no : Std.Usize),
      Inv ({ prod_to_state_map := pwm, prod_priority_map := im, transitions_group := mttg, tape_nos := v, leftmost_extent := i, rightmost_extent := i1, initial_overlaps := «to» } : MTB) verbose tof0 pw fsm prev_idx →
      Std.WP.dspec
        (automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
          pwm im mttg v i i1 «to» verbose fsm prev_idx round_no)
        (fun res => ∀ fsm', res = core.result.Result.Ok fsm' → PairAcc pw fsm'.fsm_states.val) := by
  dspec_induction automata.multi_tape_builder.MultiTapeBuilder.build_overlaps_fsm_loop
  intros f hf fsm prev_idx round_no hpre
  simp only
  split
  · -- verbose: the debug prints are discarded, then the body is the same
    rename_i hv
    simp only [hv, ite_true]
    rw [hv] at hres hdz hcov hround
    obtain ⟨pred, prev, hget, hready, hinv'⟩ := hpre
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      by have := hsucc fsm prev_idx round_no ⟨pred, prev, hget, hready, hinv'⟩; omega
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, core.fmt.rt.Argument.new_display,
      core.fmt.Arguments.new, std.io.stdio._print, Aeneas.Std.bind_ok,
      AutomataBuilder.ComboLeafSpecs.bind_ok_bind,
      automata.tape_overlaps_fsm.TapeOverlapsFSM.len,
      AutomataBuilder.IndexMapSpecs.hashmap_len_eq]
    obtain ⟨val, hval⟩ := hround prev
    have hdz1 : DirectZero prev val := hdz prev val hval
    have hcov1 : PairCover prev val pw := hcov prev val hval
    have hhere : PairHere pw val :=
      pairHere_of_ready _ true hval hready hlo hhi hres
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨pred, prev, hget, hready, hinv'⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_pair_spec f _ verbose tof0 pw fsm prev_idx rn1 pred prev val ni upd fsm1
        hhere hdz1 hcov1 hinv' hins1 hpos hkeep hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)
  · -- non-verbose
    rename_i hv
    have hv' : verbose = false := by cases verbose <;> simp_all
    simp only [hv', ite_false]
    rw [hv'] at hres hdz hcov hround
    obtain ⟨pred, prev, hget, hready, hinv'⟩ := hpre
    have hbound : round_no.val + 1 ≤ Std.Usize.max :=
      by have := hsucc fsm prev_idx round_no ⟨pred, prev, hget, hready, hinv'⟩; omega
    obtain ⟨rn1, hadd, -⟩ :=
      AutomataBuilder.OverlapAccFixpointSpecs.usize_add_one_ok round_no hbound
    simp only [hadd, Aeneas.Std.bind_ok,
      AutomataBuilder.OverlapKeyFSMSpecs.fsm_get_state_spec, hget,
      core.option.Option.unwrap, Result.ofOption, Aeneas.Std.bind_ok]
    obtain ⟨val, hval⟩ := hround prev
    have hdz1 : DirectZero prev val := hdz prev val hval
    have hcov1 : PairCover prev val pw := hcov prev val hval
    have hhere : PairHere pw val :=
      pairHere_of_ready _ false hval hready hlo hhi hres
    simp only [hval, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    obtain (⟨ni, upd, fsm1, hins1⟩ | ⟨e, fsm1, hins1⟩) :=
      hins fsm prev_idx val ⟨pred, prev, hget, hready, hinv'⟩
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      exact insertPhase_pair_spec f _ verbose tof0 pw fsm prev_idx rn1 pred prev val ni upd fsm1
        hhere hdz1 hcov1 hinv' hins1 hpos hkeep hf
    · simp only [hins1, Aeneas.Std.bind_ok]
      simp
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError,
        automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTapeOverlapsFSMError.from,
        Aeneas.Std.bind_ok]
      simp only [AutomataBuilder.ComboLeafSpecs.bind_ok_bind, Aeneas.Std.bind_ok, Std.WP.dspec_ok]
      intro fsm' h
      exact absurd h (by simp)

/-! ## §5 The accumulator reaches the merged relation -/

/-- **The accumulator reaches the merged relation's pairs.**  Every pair of `pw`'s cells is a triple
of `TapeOverlapsFSM::merge`'s result: `PairAcc` names a state holding it and `fsm_merge_triple`
transports it (mutex-free, by `HTME_pair_of_lookup`). -/
theorem triple_pair_of_acc {pw : WriteMap} (fsm : TOFSM) (r : TO)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hacc : PairAcc pw fsm.fsm_states.val) :
    ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      Triple r (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  intro n1 n2 v1 v2 h1 h2
  obtain ⟨st, hst, htri⟩ := hacc n1 n2 v1 v2 h1 h2
  exact AutomataBuilder.MergeTripleSpecs.fsm_merge_triple fsm r hmerge st hst
    (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 htri
    (AutomataBuilder.PairClosedRoundSpecs.HTME_pair_of_lookup h1 h2)

/-- **`PairClosed` at the merged relation, from the accumulator** — handover 56's item 1 endpoint:
the fixpoint's `PairAcc` + the merge transport + `pairClosed_of_cases`, with the mixed cases as the
caller's only relational residue. -/
theorem pairClosed_of_acc {mtsm : automata.tape_overlaps.MultiTapeStatesMap} {pw : WriteMap}
    (fsm : TOFSM) (r : TO)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hacc : PairAcc pw fsm.fsm_states.val)
    (hw : WritesWhitelisted mtsm pw)
    (hmixedL : ∀ (prev' s : MTState) (v : Std.U32), Triple r prev' s 0#i64 →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      lookupBy eqU16 prev'.tape_no pw.entries = some v →
      Triple r (⟨prev'.tape_no, v⟩ : MTState) s 0#i64)
    (hmixedR : ∀ (prev' s : MTState) (v : Std.U32), Triple r prev' s 0#i64 →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      lookupBy eqU16 s.tape_no pw.entries = some v →
      Triple r prev' (⟨s.tape_no, v⟩ : MTState) 0#i64) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosed mtsm r pw := by
  have htri := triple_pair_of_acc fsm r hmerge hacc
  refine AutomataBuilder.OutputPathGluePairsSpecs.pairClosed_of_cases hw ?_ ?_ hmixedL hmixedR
  · exact fun n1 n2 v1 v2 _ h1 h2 => htri n1 n2 v1 v2 h1 h2
  · intro n v hv
    exact htri n n v v hv hv

/-! ## §6 Through `create_whitelist_for_offset`

The caller of everything above is `compile_tapes`
(`src/automata/multi_tape_builder.rs:2033-2100`):

```
let tape_overlaps_fsm = self.build_overlaps_fsm(verbose)?;
let mut global_overlaps = tape_overlaps_fsm.merge();
let all_tape_states_per_tape = global_overlaps.create_whitelist_for_offset(0);
...
let global_state_path_remap =
    Self::build_global_state_path_remap(&self_writes_map, &global_overlaps);
```

So **the relation every downstream consumer reads is the merge's result** — there is no
whitelist-*filtered* relation (`build_whitelist_overlaps`/`apply_whitelist` are the FSM's internal
step, not `compile_tapes`'s call), and `create_whitelist_for_offset` is only the
`MultiTapeStatesMap` (`cellStates`, `genList`'s per-tape domain) plus the `touch` write-backs.  That
settles handover 56's item 2: the whitelist bridge is *not* needed; the pair half goes through the
merged relation, and the only transport left is `touch` (which inserts empty rows, so triples are
unchanged — `touchBack_triple_idem`).

(`_build_remap_state_paths`'s empty-prefix branch reads `tape_overlaps.get_states_for_tape tape_no`
— the `ast` of `StatesClosed` — while its per-tape domain is
`multi_tape_states_map.get_ref tape_no` = `cellStates mtsm tn`.  That `mtsm` is
`build_global_state_path_remap`'s own map: every write *and every input term* of every product of
`product_writes_map` (`build_global_state_path_remap`, `multi_tape_builder.rs:1564-1585`) — it is
**not** the whitelist map, so `pairClosed_of_merge_whitelist` keeps it a free parameter.) -/

open AutomataBuilder.GetStatesForTapeSpecs (vecIter_next_nil vecIter_next_cons)

abbrev MTStatesMap := automata.tape_overlaps.MultiTapeStatesMap
abbrev IVState := alloc.vec.into_iter.IntoIter MTState

/-- **`create_whitelist_for_offset_loop0` keeps every triple**: each iteration `touch`es one source
state at `offset` and writes back the *same* set it got, so `touchBack_triple_idem` leaves the
triples unchanged (the slot projection into the whitelist does not touch the relation at all). -/
theorem triple_createWhitelistLoop0 :
    ∀ (l : List MTState), ∀ (iter : IVState), iter.val = l →
      ∀ (self : TO) (offset : Std.I64) (whitelist : MTStatesMap) (r : MTStatesMap × TO),
      automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 iter self offset
          whitelist = Result.ok r →
      ∀ (s x : MTState) (o : Std.I64), Triple self s x o → Triple r.2 s x o := by
  intro l
  induction l with
  | nil =>
    intro iter hiter self offset whitelist r h s x o hs
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1,
      vecIter_next_nil iter hiter, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    rw [← Result.ok_injective h]
    exact hs
  | cons x tl ih =>
    intro iter hiter self offset whitelist r h s y o hs
    obtain ⟨it1, hnext, hval⟩ := vecIter_next_cons iter x tl hiter
    rw [automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0.eq_1, hnext,
      Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    simp only [] at h
    obtain ⟨p, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨bs, tb⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨it2, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
    obtain ⟨wl1, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
    have h6' : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset_loop0 it1
        (tb bs) offset wl1 = Result.ok r := h6
    exact ih it1 hval (tb bs) offset wl1 r h6' s y o
      ((AutomataBuilder.TapeOverlapsTripleInsertSpecs.touchBack_triple_idem self x offset bs tb h1
        s y o).mpr hs)

/-- **`create_whitelist_for_offset`: the whitelist projection keeps every triple.** -/
theorem triple_create_whitelist_for_offset (self : TO) (offset : Std.I64)
    (r : MTStatesMap × TO)
    (h : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset self offset
      = Result.ok r) :
    ∀ (s x : MTState) (o : Std.I64), Triple self s x o → Triple r.2 s x o := by
  unfold automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset at h
  obtain ⟨wl, h1, h2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨k, h3, h4⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h2
  obtain ⟨m, h5, h6⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h4
  obtain ⟨ss, h7, h8⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h6
  obtain ⟨iter, h9, h10⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h8
  exact triple_createWhitelistLoop0 iter.val iter rfl self offset wl r h10

/-- **`PairClosed` at the relation `compile_tapes` hands to the remap**: the merge's pairs
(`pairClosed_of_acc`) transported through `create_whitelist_for_offset`, at the whitelist
`MultiTapeStatesMap` the enumeration itself uses. -/
theorem pairClosed_of_merge_whitelist {mtsm : MTStatesMap} {pw : WriteMap}
    (fsm : TOFSM) (r w : TO) (mtsm0 : MTStatesMap)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hacc : PairAcc pw fsm.fsm_states.val)
    (hwl : automata.tape_overlaps.TapeOverlaps.create_whitelist_for_offset r 0#i64
      = Result.ok (mtsm0, w))
    (hw : WritesWhitelisted mtsm pw)
    (hmixedL : ∀ (prev' s : MTState) (v : Std.U32), Triple w prev' s 0#i64 →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      lookupBy eqU16 prev'.tape_no pw.entries = some v →
      Triple w (⟨prev'.tape_no, v⟩ : MTState) s 0#i64)
    (hmixedR : ∀ (prev' s : MTState) (v : Std.U32), Triple w prev' s 0#i64 →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      lookupBy eqU16 s.tape_no pw.entries = some v →
      Triple w prev' (⟨s.tape_no, v⟩ : MTState) 0#i64) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosed mtsm w pw := by
  have htri := triple_pair_of_acc fsm r hmerge hacc
  refine AutomataBuilder.OutputPathGluePairsSpecs.pairClosed_of_cases hw ?_ ?_ hmixedL hmixedR
  · intro n1 n2 v1 v2 _ h1 h2
    exact triple_create_whitelist_for_offset r 0#i64 (mtsm0, w) hwl _ _ _
      (htri n1 n2 v1 v2 h1 h2)
  · intro n v hv
    exact triple_create_whitelist_for_offset r 0#i64 (mtsm0, w) hwl _ _ _
      (htri n n v v hv hv)

end AutomataBuilder.PairAccFixpointSpecs
