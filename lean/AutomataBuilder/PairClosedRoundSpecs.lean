/-
The round side of `PairClosed` (handover 55's item 1, the remainder).

`OutputPathGluePairsSpecs` reduced `OutputPathGlue.OverlapClosed` to `PairClosed` — the offset-`0`
closure read only at *whitelist* states — and packaged the round's contribution as
`chained_pair_of_round` (`triple_round_chain` at position `0`), leaving the caller three things: the
mixed cases (`pairClosed_of_cases`' `hmixedL`/`hmixedR`), a term of the product at position `0`,
and the chain hypothesis `Triple st.tape_overlaps (termState t) ⟨n₂,v₂⟩ 0`.  This module removes the
last two:

| lemma | content |
|---|---|
| `HTME_self` / `HTME_pair` (§1) | the pair's mutex test is **derived**: `false` at a state and itself, and `false` on two distinct tapes at any offset — so `PairClosed`'s pair case needs no mutex hypothesis (unlike `triple_round_written`, which needs one per term) |
| `direct_zero_of_round` (§2) | **the chain hypothesis is the previous round's direct triple at the same term**: `triple_round_written` at offset `0` (via `round_triple`, with `-. 0 = 0`) |
| **`pairTriple_of_rounds`** (§3) | **the two rounds, composed in order**: `prev → st → tof`, the chain reads `st.tape_overlaps`, and the output holds `(⟨n₁,v₁⟩, ⟨n₂,v₂⟩, 0)` for two cells of one write table — `n₁ = n₂` included (that is `PairClosed`'s `hsame`) |
| `PairCover` / `triple_pair_of_cover` (§4) | the same, per write table: the cover is the enumeration's fact ("each printed pair of cells has a common product with a position-`0` term"), and `triple_pair_of_cover_tape` accepts the handover's stronger `t.state.1 = n₂` form |
| `pairClosed_of_rounds` (§5) | `PairClosed` from the cover + the two round residues + the caller's mixed cases |
| `triple_pair_of_cover_merged` / `pairClosed_of_rounds_merged` (§6) | the same at the **merged** relation (`MergeTripleSpecs.fsm_merge_triple`), which is the relation the whitelist and `genList` read |

Two facts worth noting, both of which is why the *pair* route is cheaper than `OverlapClosed`:

* the **mutex test of the pair is not a hypothesis** (§1): at `n₁ ≠ n₂` it fails on the tape numbers,
  at `n₁ = n₂` the two lookups of one table agree, so it fails on the cell states;
* **the term's tape need not be `n₂`**: `termState t`'s row is the chain's row and the previous round
  wrote it at offset `0`, so the cover only has to name a term at position `0`.  (The handover's
  form also fixes `t.state.1 = n₂`; it is accepted by `triple_pair_of_cover_tape`.)

The honest residue that remains (nothing below is derivable from the containers):

* **the cover** — a combinatorial fact about the products (for the combos: offset `0` is one of the
  product's offsets, `ComboPairs`/`iteratedPairs`);
* **the two round residues** — per term at position `0`: mutex-freeness of the direct triple, the
  term's state surviving the round's deletions, and the whitelist's sanction of the direct triple
  (previous round), resp. of the *pair* (current round);
* **the mixed cases** — `pairClosed_of_cases`' `hmixedL`/`hmixedR`, false in general.

What is *not* a residue: the mutex test (§1), the chain hypothesis (§2, it is the previous round's
own `triple_round_written`), and the merge (§6, `MergeTripleSpecs`).
-/
import AutomataBuilder.OutputPathGluePairsSpecs
import AutomataBuilder.OverlapAccSpecs
import AutomataBuilder.MergeTripleSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.KeyEqSpecs
open AutomataBuilder.BuildRemapStatePathsSpecs (MTState MTSSet cellStates)
open AutomataBuilder.OutputPathGlue (WritesWhitelisted StatesClosed)
open AutomataBuilder.TapeOverlapsTripleInsertSpecs (Triple)

namespace AutomataBuilder.PairClosedRoundSpecs

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global
abbrev MTB := automata.multi_tape_builder.MultiTapeBuilder
abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev TOFSMState := automata.tape_overlaps_fsm.TapeOverlapsFSMState
abbrev BSSet := alloc.collections.btree.set.BTreeSet MTP alloc.alloc.Global
abbrev SWMap := alloc.collections.btree.map.BTreeMap MTState BSSet alloc.alloc.Global
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev OptRes := automata.multi_tape_builder.TransitionOptimizations
abbrev HTME := automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
abbrev termState := AutomataBuilder.TapeOverlapsTripleRoundSpecs.termState
abbrev NotRemoved := AutomataBuilder.TapeOverlapsTripleRemoveSpecs.NotRemoved
noncomputable abbrev transition_overlaps :=
  automata.multi_tape_builder.MultiTapeBuilder.transition_overlaps
noncomputable abbrev determine_state_written :=
  automata.multi_tape_builder.MultiTapeBuilder.determine_state_written
noncomputable abbrev create_optimizations :=
  automata.multi_tape_builder.MultiTapeBuilder.create_optimizations
noncomputable abbrev is_product_satisfiable := automata.tape_overlaps.is_product_satisfiable
noncomputable abbrev PWMget := automata.product_writes_map.ProductWritesMap.get

/-! ## §1 The mutex test of a *pair* is derived, not assumed

`has_tape_mutual_exclusion s t off` is `s.tape_no = t.tape_no && s.cell ≠ t.cell && off = 0`, so

* at a state and itself it is `false` (`HTME_self`), and
* on two distinct tapes it is `false` at every offset (`HTME_pair`).

Both offsets `PairClosed` reads are `0`, so its pair case carries no mutex hypothesis. -/

/-- **The mutex test is `false` at a state and itself** (the tape numbers agree, so the cell states
are compared with themselves). -/
theorem HTME_self (s : MTState) (off : Std.I64) : HTME s s off = Result.ok false := by
  show automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion s s off = Result.ok false
  unfold automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  simp

/-- **The mutex test is `false` on two different tapes** at every offset (its first condition
fails). -/
theorem HTME_pair {n1 n2 : Std.U16} (h : n1 ≠ n2) (v1 v2 : Std.U32) (off : Std.I64) :
    HTME (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ off = Result.ok false := by
  show automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
    (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ off = Result.ok false
  unfold automata.tape_overlaps.TapeOverlaps.has_tape_mutual_exclusion
  simp [h]

/-- **The mutex test of two cells of one write table is `false` at offset `0`** — the form both the
round (§3) and the merge (§6) need: on equal tapes the two lookups agree, otherwise the tape numbers
differ. -/
theorem HTME_pair_of_lookup {pw : WriteMap} {n1 n2 : Std.U16} {v1 v2 : Std.U32}
    (h1 : lookupBy eqU16 n1 pw.entries = some v1)
    (h2 : lookupBy eqU16 n2 pw.entries = some v2) :
    HTME (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 = Result.ok false := by
  by_cases hnn : n1 = n2
  · subst hnn
    have hvv : v1 = v2 :=
      AutomataBuilder.OverlapClosedSpecs.lookupBy_some_unique eqU16 h1 h2
    subst hvv
    exact HTME_self _ 0#i64
  · exact HTME_pair hnn v1 v2 0#i64

/-! ## §2 The previous round supplies the chain hypothesis

`TapeOverlapsTripleChainRoundSpecs.triple_round_chain` chains through the row of the product's term,
at the term's own offset `-. t.position`.  For the `genList` residue the term sits at position `0`,
so the chain hypothesis the *previous* round must justify is the direct triple at offset `0` for
that term — which is `triple_round_written` at `off = 0` (its `-. t.position` equation is
`-. 0 = 0`).  `OverlapAccSpecs.round_triple` peels the round's `states_written` and optimizations,
which is what makes the round's residue expressible at the caller's side. -/

/-- **The previous round's direct triple at offset `0`** — the chain hypothesis of
`chained_pair_of_round`, from `triple_round_written` at the term's own (zero) offset. -/
theorem direct_zero_of_round (self : MTB) (prev st : TOFSMState) (verbose : Bool)
    (h : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    {p : MTP} {pw : WriteMap} {n2 : Std.U16} {v2 : Std.U32} {t : MTT}
    (hp : p ∈ prev.relevant_input_products.elems)
    (hsat : is_product_satisfiable p prev.tape_overlaps false = Result.ok true)
    (hget : PWMget prev.product_writes_map p = Result.ok (some pw))
    (h2 : lookupBy eqU16 n2 pw.entries = some v2)
    (ht : t ∈ p._terms.val) (hpos : t.position = 0#i64)
    (hside : ∀ (sw : SWMap) (opt : OptRes),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64)) :
    Triple st.tape_overlaps (termState t) (⟨n2, v2⟩ : MTState) 0#i64 := by
  obtain ⟨sw, opt, hsw, hopt, htr⟩ :=
    AutomataBuilder.OverlapAccSpecs.round_triple self prev verbose st h
  obtain ⟨hmt, hne, hwl⟩ := hside sw opt hsw hopt
  have hneg : -. t.position = Result.ok 0#i64 := by
    rw [hpos]
    exact AutomataBuilder.OutputPathGluePairsSpecs.neg_zero
  exact htr p pw n2 v2 t hp hsat hget h2 ht 0#i64 hneg hmt hne hwl

/-- **The invariant the chain consumes**: a state's relation holds the direct triple at offset `0`
for every term at position `0` of every relevant, satisfiable product's write.  This is what the
*previous* round establishes (§2) and what the fixpoint's next round chains through, so it is the
pair route's per-state invariant (the `Acc`-style "the triple lives in some state" trick does not
work for the chain: the chain reads the relation of the state being rounded).

Note it is a *clean* statement (no round intermediates): proving it needs §2's residue, consuming it
needs nothing. -/
def DirectZero (ref st : TOFSMState) : Prop :=
  ∀ (p : MTP) (pw : WriteMap) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
    p ∈ ref.relevant_input_products.elems →
    is_product_satisfiable p ref.tape_overlaps false = Result.ok true →
    PWMget ref.product_writes_map p = Result.ok (some pw) →
    lookupBy eqU16 n2 pw.entries = some v2 →
    t ∈ p._terms.val → t.position = 0#i64 →
    Triple st.tape_overlaps (termState t) (⟨n2, v2⟩ : MTState) 0#i64

/-- **`DirectZero` from one round**, i.e. from `direct_zero_of_round` with the residue pulled out over
the whole write table: the round's output carries the direct triples at offset `0` that the *next*
round chains through. -/
theorem directZero_of_round (self : MTB) (prev st : TOFSMState) (verbose : Bool)
    (h : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hres : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (pw : WriteMap) (n2 : Std.U16)
        (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64)) :
    DirectZero prev st := by
  intro p pw n2 v2 t hp hsat hget h2 ht hpos
  exact direct_zero_of_round self prev st verbose h hp hsat hget h2 ht hpos
    (fun sw opt hsw hopt => hres sw opt p pw n2 v2 t hsw hopt hp hsat hget h2 ht hpos)

/-! ## §3 The two rounds, composed in order

The chain hypothesis lives in the round's **input** relation (`st.tape_overlaps`), so the rounds
must be composed in order: `prev → st` produces the direct triple (§2) and `st → tof` chains it into
the pair.  The endpoint `z = ⟨n₂,v₂⟩` must survive `st`'s deletions and the whitelist must sanction
the pair — both are the *current* round's residue, and both are needed by `chained_pair_of_round`.
-/

/-- **The round's contribution to `PairClosed`: two cells of one write table.**  The mutex test is
derived (§1: `n₁ = n₂` is the equal-cell case), so the hypotheses are the two rounds' successes, the
product's data at **both** rounds with the **same** write table, a term at position `0`, and the two
rounds' residues. -/
theorem pairTriple_of_rounds (self : MTB) (prev st tof : TOFSMState) (verbose : Bool)
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    {p : MTP} {pw : WriteMap} {n1 n2 : Std.U16} {v1 v2 : Std.U32} {t : MTT}
    (hp_st : p ∈ st.relevant_input_products.elems)
    (hp_prev : p ∈ prev.relevant_input_products.elems)
    (hsat_st : is_product_satisfiable p st.tape_overlaps false = Result.ok true)
    (hsat_prev : is_product_satisfiable p prev.tape_overlaps false = Result.ok true)
    (hget_st : PWMget st.product_writes_map p = Result.ok (some pw))
    (hget_prev : PWMget prev.product_writes_map p = Result.ok (some pw))
    (h1 : lookupBy eqU16 n1 pw.entries = some v1)
    (h2 : lookupBy eqU16 n2 pw.entries = some v2)
    (ht : t ∈ p._terms.val) (hpos : t.position = 0#i64)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hside_prev : ∀ (sw : SWMap) (opt : OptRes),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hside_cur : ∀ (sw : SWMap) (opt : OptRes),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    Triple tof.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  have hchain : Triple st.tape_overlaps (termState t) (⟨n2, v2⟩ : MTState) 0#i64 :=
    direct_zero_of_round self prev st verbose hprev hp_prev hsat_prev hget_prev h2 ht hpos
      hside_prev
  have hmx : HTME (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 = Result.ok false :=
    HTME_pair_of_lookup h1 h2
  obtain ⟨sw, opt, hsw, hopt, -⟩ :=
    AutomataBuilder.OverlapAccSpecs.round_triple self st verbose tof hcur
  obtain ⟨hne, hwl⟩ := hside_cur sw opt hsw hopt
  exact AutomataBuilder.OutputPathGluePairsSpecs.chained_pair_of_round self st verbose sw opt tof
    hsw hopt hcur hp_st hsat_st hget_st h1 h2 ht hpos hchain hlo hhi hmx hne hwl

/-- **The pair from `DirectZero`**: `pairTriple_of_rounds` with the *previous* state's relation
supplying the chain hypothesis instead of the previous round's data.  This is the form a fixpoint
step uses: it only has to know that the state it is rounding carries the direct triples. -/
theorem pairTriple_of_zero (self : MTB) (st tof : TOFSMState) (verbose : Bool)
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    {prev : TOFSMState} (hzero : DirectZero prev st)
    {p : MTP} {pw : WriteMap} {n1 n2 : Std.U16} {v1 v2 : Std.U32} {t : MTT}
    (hp_st : p ∈ st.relevant_input_products.elems)
    (hp_prev : p ∈ prev.relevant_input_products.elems)
    (hsat_st : is_product_satisfiable p st.tape_overlaps false = Result.ok true)
    (hsat_prev : is_product_satisfiable p prev.tape_overlaps false = Result.ok true)
    (hget_st : PWMget st.product_writes_map p = Result.ok (some pw))
    (hget_prev : PWMget prev.product_writes_map p = Result.ok (some pw))
    (h1 : lookupBy eqU16 n1 pw.entries = some v1)
    (h2 : lookupBy eqU16 n2 pw.entries = some v2)
    (ht : t ∈ p._terms.val) (hpos : t.position = 0#i64)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hside_cur : ∀ (sw : SWMap) (opt : OptRes),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    Triple tof.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  have hchain : Triple st.tape_overlaps (termState t) (⟨n2, v2⟩ : MTState) 0#i64 :=
    hzero p pw n2 v2 t hp_prev hsat_prev hget_prev h2 ht hpos
  have hmx : HTME (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 = Result.ok false :=
    HTME_pair_of_lookup h1 h2
  obtain ⟨sw, opt, hsw, hopt, -⟩ :=
    AutomataBuilder.OverlapAccSpecs.round_triple self st verbose tof hcur
  obtain ⟨hne, hwl⟩ := hside_cur sw opt hsw hopt
  exact AutomataBuilder.OutputPathGluePairsSpecs.chained_pair_of_round self st verbose sw opt tof
    hsw hopt hcur hp_st hsat_st hget_st h1 h2 ht hpos hchain hlo hhi hmx hne hwl

/-! ## §4 The same, per write table

`PairClosed` reads its pairs off one write table `pw`, so the cover has to produce a *product* per
pair of written cells (and a term at position `0` for it), not the other way round.  That is the
combinatorial residue: for the combos, "offset `0` is one of the product's offsets". -/

/-- **The cover**: every pair of cells of the write table `pw` has one product of both rounds whose
write table is `pw` itself, and a term at position `0`.  (The term's tape is not constrained — see
the module header; `PairCoverTape` is the handover's stronger form.) -/
def PairCover (prev st : TOFSMState) (pw : WriteMap) : Prop :=
  ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
    lookupBy eqU16 n1 pw.entries = some v1 →
    lookupBy eqU16 n2 pw.entries = some v2 →
    ∃ (p : MTP) (t : MTT),
      p ∈ st.relevant_input_products.elems ∧
      p ∈ prev.relevant_input_products.elems ∧
      is_product_satisfiable p st.tape_overlaps false = Result.ok true ∧
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true ∧
      PWMget st.product_writes_map p = Result.ok (some pw) ∧
      PWMget prev.product_writes_map p = Result.ok (some pw) ∧
      t ∈ p._terms.val ∧ t.position = 0#i64

/-- **The pair, per write table**, from the cover and the two rounds' residues.  No side condition
on `n₁`/`n₂` (`n₁ = n₂` is the `hsame` case). -/
theorem triple_pair_of_cover (self : MTB) (prev st tof : TOFSMState) (verbose : Bool) {pw : WriteMap}
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hcover : PairCover prev st pw)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres_prev : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hres_cur : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n1 n2 : Std.U16) (v1 v2 : Std.U32)
        (t : MTT),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ st.relevant_input_products.elems →
      is_product_satisfiable p st.tape_overlaps false = Result.ok true →
      PWMget st.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      Triple tof.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  intro n1 n2 v1 v2 h1 h2
  obtain ⟨p, t, hp_st, hp_prev, hsat_st, hsat_prev, hget_st, hget_prev, ht, hpos⟩ :=
    hcover n1 n2 v1 v2 h1 h2
  exact pairTriple_of_rounds self prev st tof verbose hprev hcur hp_st hp_prev hsat_st hsat_prev
    hget_st hget_prev h1 h2 ht hpos hlo hhi
    (fun sw opt hsw hopt => hres_prev sw opt p n2 v2 t hsw hopt hp_prev hsat_prev hget_prev h2
      ht hpos)
    (fun sw opt hsw hopt => hres_cur sw opt p n1 n2 v1 v2 t hsw hopt hp_st hsat_st hget_st h1 h2
      ht hpos)

/-- **The handover's cover**: as `PairCover`, but the term is required to sit on the second tape
(`t.state.1 = n₂`).  The extra conjunct is not used — `triple_pair_of_round_cover` discards it — so a
caller holding this form loses nothing. -/
def PairCoverTape (prev st : TOFSMState) (pw : WriteMap) : Prop :=
  ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
    lookupBy eqU16 n1 pw.entries = some v1 →
    lookupBy eqU16 n2 pw.entries = some v2 →
    ∃ (p : MTP) (t : MTT),
      p ∈ st.relevant_input_products.elems ∧
      p ∈ prev.relevant_input_products.elems ∧
      is_product_satisfiable p st.tape_overlaps false = Result.ok true ∧
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true ∧
      PWMget st.product_writes_map p = Result.ok (some pw) ∧
      PWMget prev.product_writes_map p = Result.ok (some pw) ∧
      t ∈ p._terms.val ∧ t.position = 0#i64 ∧ t.state.1 = n2

/-- `PairCover` from `PairCoverTape` (the tape conjunct is dropped). -/
theorem pairCover_of_tape {prev st : TOFSMState} {pw : WriteMap}
    (h : PairCoverTape prev st pw) : PairCover prev st pw := by
  intro n1 n2 v1 v2 h1 h2
  obtain ⟨p, t, h1', h2', h3, h4, h5, h6, ht, hpos, -⟩ := h n1 n2 v1 v2 h1 h2
  exact ⟨p, t, h1', h2', h3, h4, h5, h6, ht, hpos⟩

/-- **`triple_pair_of_cover` with the handover's term condition.** -/
theorem triple_pair_of_cover_tape (self : MTB) (prev st tof : TOFSMState) (verbose : Bool)
    {pw : WriteMap}
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hcover : PairCoverTape prev st pw)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres_prev : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hres_cur : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n1 n2 : Std.U16) (v1 v2 : Std.U32)
        (t : MTT),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ st.relevant_input_products.elems →
      is_product_satisfiable p st.tape_overlaps false = Result.ok true →
      PWMget st.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      Triple tof.tape_overlaps (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 :=
  triple_pair_of_cover self prev st tof verbose hprev hcur (pairCover_of_tape hcover) hlo hhi
    hres_prev hres_cur

/-! ## §5 `PairClosed` from the rounds

`OutputPathGluePairsSpecs.pairClosed_of_cases` splits `PairClosed` into the four
`reassignState` cases; §4 supplies the pair case (`hpair`) *and* the same-tape case (`hsame`, which
is §4 at `n₁ = n₂`), so the caller is left with the two mixed cases. -/

/-- **`PairClosed` from the two rounds.**  `overlaps` is the current round's output relation
(`hov`), i.e. the relation `genList`/`allowed` read. -/
theorem pairClosed_of_rounds {mtsm : automata.tape_overlaps.MultiTapeStatesMap} {overlaps : TO}
    {pw : WriteMap} (self : MTB) (prev st tof : TOFSMState) (verbose : Bool)
    (hov : tof.tape_overlaps = overlaps)
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hw : WritesWhitelisted mtsm pw)
    (hcover : PairCover prev st pw)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres_prev : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hres_cur : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n1 n2 : Std.U16) (v1 v2 : Std.U32)
        (t : MTT),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ st.relevant_input_products.elems →
      is_product_satisfiable p st.tape_overlaps false = Result.ok true →
      PWMget st.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64))
    (hmixedL : ∀ (prev' s : MTState) (v : Std.U32), Triple overlaps prev' s 0#i64 →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      lookupBy eqU16 prev'.tape_no pw.entries = some v →
      Triple overlaps (⟨prev'.tape_no, v⟩ : MTState) s 0#i64)
    (hmixedR : ∀ (prev' s : MTState) (v : Std.U32), Triple overlaps prev' s 0#i64 →
      prev'.tape_cell_state ∈ cellStates mtsm prev'.tape_no →
      s.tape_cell_state ∈ cellStates mtsm s.tape_no →
      lookupBy eqU16 s.tape_no pw.entries = some v →
      Triple overlaps prev' (⟨s.tape_no, v⟩ : MTState) 0#i64) :
    AutomataBuilder.OutputPathGluePairsSpecs.PairClosed mtsm overlaps pw := by
  have htri := triple_pair_of_cover self prev st tof verbose hprev hcur hcover hlo hhi
    hres_prev hres_cur
  refine AutomataBuilder.OutputPathGluePairsSpecs.pairClosed_of_cases hw ?_ ?_ hmixedL hmixedR
  · intro n1 n2 v1 v2 hne h1 h2
    rw [← hov]
    exact htri n1 n2 v1 v2 h1 h2
  · intro n v hv
    rw [← hov]
    exact htri n n v v hv hv

/-! ## §6 Through the merge

`PairClosed`'s `overlaps` is not a state's relation but the **merged** one
(`TapeOverlapsFSM::merge`, which is where the whitelist comes from), so the pair has to survive the
union as a *triple*, not merely as a key.  `MergeTripleSpecs.fsm_merge_triple` is exactly that
transport; composed with §4 it gives the pair surface at the merged relation.

Note that `PairClosed`'s pair case never *reads* the relation it closes (its hypothesis
`Triple overlaps prev s 0` is discarded by `pairClosed_of_cases` in the both-written case): the pair
case is a statement about the reassigned states, so this composition needs no hypothesis on the
merged relation's contents. -/

abbrev TOFSM := automata.tape_overlaps_fsm.TapeOverlapsFSM

/-- **The pair, in the merged relation.** -/
theorem triple_pair_of_cover_merged (self : MTB) (prev st tof : TOFSMState) (verbose : Bool)
    {pw : WriteMap} (fsm : TOFSM) (r : TO)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hmem : tof ∈ fsm.fsm_states.val)
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hcover : PairCover prev st pw)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres_prev : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hres_cur : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n1 n2 : Std.U16) (v1 v2 : Std.U32)
        (t : MTT),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ st.relevant_input_products.elems →
      is_product_satisfiable p st.tape_overlaps false = Result.ok true →
      PWMget st.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64)) :
    ∀ (n1 n2 : Std.U16) (v1 v2 : Std.U32),
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      Triple r (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64 := by
  intro n1 n2 v1 v2 h1 h2
  exact AutomataBuilder.MergeTripleSpecs.fsm_merge_triple fsm r hmerge tof hmem
    (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64
    (triple_pair_of_cover self prev st tof verbose hprev hcur hcover hlo hhi hres_prev hres_cur
      n1 n2 v1 v2 h1 h2)
    (HTME_pair_of_lookup h1 h2)

/-- **`PairClosed` at the merged relation, from the two rounds.** -/
theorem pairClosed_of_rounds_merged {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {pw : WriteMap} {r : TO} (self : MTB) (prev st tof : TOFSMState) (verbose : Bool)
    (fsm : TOFSM)
    (hmerge : automata.tape_overlaps_fsm.TapeOverlapsFSM.merge fsm = Result.ok r)
    (hmem : tof ∈ fsm.fsm_states.val)
    (hprev : transition_overlaps self prev verbose = Result.ok (core.result.Result.Ok st))
    (hcur : transition_overlaps self st verbose = Result.ok (core.result.Result.Ok tof))
    (hw : WritesWhitelisted mtsm pw)
    (hcover : PairCover prev st pw)
    (hlo : self.leftmost_extent.val ≤ 0) (hhi : 0 ≤ self.rightmost_extent.val)
    (hres_prev : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n2 : Std.U16) (v2 : Std.U32) (t : MTT),
      determine_state_written prev verbose = Result.ok sw →
      create_optimizations prev sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ prev.relevant_input_products.elems →
      is_product_satisfiable p prev.tape_overlaps false = Result.ok true →
      PWMget prev.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      HTME (termState t) (⟨n2, v2⟩ : MTState) 0#i64 = Result.ok false ∧
      termState t ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (termState t) (⟨n2, v2⟩ : MTState) 0#i64))
    (hres_cur : ∀ (sw : SWMap) (opt : OptRes) (p : MTP) (n1 n2 : Std.U16) (v1 v2 : Std.U32)
        (t : MTT),
      determine_state_written st verbose = Result.ok sw →
      create_optimizations st sw verbose = Result.ok (core.result.Result.Ok opt) →
      p ∈ st.relevant_input_products.elems →
      is_product_satisfiable p st.tape_overlaps false = Result.ok true →
      PWMget st.product_writes_map p = Result.ok (some pw) →
      lookupBy eqU16 n1 pw.entries = some v1 →
      lookupBy eqU16 n2 pw.entries = some v2 →
      t ∈ p._terms.val → t.position = 0#i64 →
      (⟨n2, v2⟩ : MTState) ∉ opt.disappeared_states.elems ∧
      (∀ (r₀ : TO) (source_state : MTState) (wrow : OffMap),
        lookupBy mtStateBEq source_state opt.whitelist_overlaps.overlaps.entries = some wrow →
        ∀ (off' : Std.I64) (wos : MTSSet), (off', wos) ∈ wrow.entries → ∀ (t' : MTState),
          Triple r₀ source_state t' off' → t' ∉ wos.elems →
          NotRemoved source_state off' t' (⟨n1, v1⟩ : MTState) ⟨n2, v2⟩ 0#i64))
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
  have htri := triple_pair_of_cover_merged self prev st tof verbose fsm r hmerge hmem hprev hcur
    hcover hlo hhi hres_prev hres_cur
  refine AutomataBuilder.OutputPathGluePairsSpecs.pairClosed_of_cases hw ?_ ?_ hmixedL hmixedR
  · exact fun n1 n2 v1 v2 _ h1 h2 => htri n1 n2 v1 v2 h1 h2
  · intro n v hv
    exact htri n n v v hv hv

end AutomataBuilder.PairClosedRoundSpecs
