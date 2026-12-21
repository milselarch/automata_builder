/-
`build_transitions_for_product`'s **prelude**, read off its own `do` block: the call equations
`ComboPreludeSpecs.prelude_value_facts` consumes, plus the value facts themselves.

`ComboPreludeSpecs` proved that *if* the prelude makes the calls

    loop0 iter m0 = ok m1
    values_mut m1 = ok (vmut, wmb)
    loop1 vmut (fun vm => vm) ast = ok (vm, back)
    contains_key (wmb (back vm)) 0 = ok true
    loop2 iter2 … = ok (none, pvc)      (iter2.entries = (wmb (back vm)).entries)
    cartesian_product … (Vec.deref pvc) = ok sc

then `pvc`'s contents are `loop2`'s per-offset entry lists, the offset map's keys are the
product's offsets, offset `0` is one of them, and `sc`'s contents are the cartesian product
(`hseqs`/`hkeys`/`hzero`/`hcombos` — the four `l0`-inputs of
`ComboEnumerationAppSpecs.comboEnumerationApp_of_combinations`).  What was missing was that the
`do` block of `build_transitions_for_product` *is* those calls, in that order, with those
arguments.  That is what this module does: one `unfold` of the definition, then a peel of the
`do` block with `ResultLaws.bind_eq_ok`, branch by branch.

The peeling is where all the work is, and it is the same pattern throughout:

| step of the `do` block | how it is read |
|---|---|
| `get_annotation`, `spawn_new`, `BTreeMap::new`, `Slice::iter`, `values_mut`, `loop0`, `loop1`, `contains_key`, `BTreeMap::iter`, `loop2`, `cartesian_product`, `into_iter`, `loop3` | `bind_eq_ok` (the `let … ←` binds), `bind_uncurry_eq_ok` for the two pair-destructuring ones |
| `ProductWritesMap::get` + `Option::ok_or_else` + `?` | `ok_or_else_eq_ok` and `branch_ok`/`branch_err`: a result of `ok (Ok …)` comes from `some pw` and `Continue pw` |
| `if contains_key … 0` | `split at h`; the `else` branch returns `ok (Err (Invalid …))`, so the successful path has the offset |
| `match remap_failure` / `match failure` | `cases` — the `some` branches return `ok (Err …)`, which cannot equal `ok (Ok …)` |

So the statement below is *exactly* what the code does, with no mathematics in it: the only
non-structural part is the conditional clause at the end, which is `prelude_value_facts` (whose
per-binding premises are stated over the offset map §2 produces, so a caller discharges them
uniformly with `intro`) together with `zero_mem_offsetsOf` and `cartesian_product_eq`'s contents.

Sections:

§1  the small bridges: `ok_or_else_eq_ok`, the `IntoIter` value, the clone identities
    `cartesian_product_eq` needs (`term_clone_id`), and `ComboStepFacts` minus its consistency
    test (`ComboStepFactsOf`, `comboStepFacts_of_iteratedPairs`) and the *code-side* bundle the
    step's residue is stated with (`ComboOutputFacts`);
§2  the prelude dspec (`build_transitions_for_product_prelude`);
§3  residue 1c and the product's `ProductFill` (`productFill_of_build_transitions_for_product`);
§4  what is left.
-/
import AutomataBuilder.ComboPreludeSpecs
import AutomataBuilder.CompileTapesCombos
import AutomataBuilder.ResultLaws
import AutomataBuilder.OverlapKeySpecs
import AutomataBuilder.CloneSpecs
import AutomataBuilder.BuildTransitionsLoop2Specs
import AutomataBuilder.GetStatesForTapeSpecs
import AutomataBuilder.BuildRemapStatePathsSpecs
import AutomataBuilder.LoadProductsTotalSpecs
import AutomataBuilder.ComboStepTotalSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.CompileTapesCombos
open AutomataBuilder.ResultLaws
open AutomataBuilder.ComboPreludeSpecs
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.ComboEnumerationAppSpecs (ComboStepFacts)
open AutomataBuilder.CompileTapesComboMatch (ComboTerms)

namespace AutomataBuilder.BuildTransitionsProductSpecs

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev MTSM := automata.tape_overlaps.MultiTapeStatesMap
abbrev MState := automata.terms_multitape.MultiTapeState
abbrev Term := automata.terms.Term
abbrev TermVec := alloc.vec.Vec automata.terms.Term
abbrev ComboVec := alloc.vec.Vec (alloc.vec.Vec Term)
abbrev OffsetMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSM alloc.alloc.Global
abbrev OffsetIter := alloc.collections.btree.map.Iter Std.I64 MTSM
abbrev VMMut := alloc.collections.btree.map.ValuesMut Std.I64 MTSM
abbrev WriteMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global
abbrev RemapC := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev RepIdx := automata.multi_tape_builder.RepresentabilityIndex
abbrev Group := automata.rule_generator.AutomataTransitionsGroup
abbrev ATr := automata.rule_generator.AutomataTransition
abbrev CTErr := automata.multi_tape_builder.CompileTapesError
abbrev Tries := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev PWM := automata.product_writes_map.ProductWritesMap
abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet

/-! ## §1 The small bridges -/

/-- **The `ok_or_else` step of the prelude**: a result of the shape `ok (Ok v)` came from
`some v` (the `none` branch builds an `Err`). -/
theorem ok_or_else_eq_ok {T E F : Type _} (inst : core.ops.function.FnOnce F Unit E)
    (o : Option T) (f : F) (v : T)
    (h : core.option.Option.ok_or_else inst o f = Result.ok (core.result.Result.Ok v)) :
    o = some v := by
  cases o with
  | none =>
    exfalso
    simp only [core.option.Option.ok_or_else] at h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h
    cases h
  | some x =>
    simp only [core.option.Option.ok_or_else, Result.ok.injEq] at h
    cases h
    rfl

/-- **`Vec::into_iter` does not change the vector.**  (`IntoIter T` is a *def* equal to
`Vec T`, so the equation is stated with the coercion: at `implicit` transparency `simp` cannot
see through it, which is why this is a lemma and not a `simp` call.) -/
theorem intoIter_eq {T : Type _} {it : alloc.vec.into_iter.IntoIter T} {v : alloc.vec.Vec T}
    (h : alloc.vec.IntoIteratorVec.into_iter v = Result.ok it) :
    (it : alloc.vec.Vec T) = v := by
  have h2 : Result.ok v = Result.ok it := h
  exact (Result.ok_injective h2).symm

/-- `ExprPosition`'s `Clone` is the identity. -/
theorem exprPosition_clone_id (p : automata.terms.ExprPosition) :
    automata.terms.ExprPosition.Insts.CoreCloneClone.clone p = Result.ok p := by
  simp only [automata.terms.ExprPosition.Insts.CoreCloneClone.clone, lift, Aeneas.Std.bind_ok]

/-- `ExprDebugInfo`'s `Clone` is the identity. -/
theorem exprDebugInfo_clone_id (d : automata.terms.ExprDebugInfo) :
    automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone d = Result.ok d := by
  simp only [automata.terms.ExprDebugInfo.Insts.CoreCloneClone.clone, lift,
    AutomataBuilder.CloneSpecs.option_clone_id automata.terms.ExprPosition.Insts.CoreCloneClone
      exprPosition_clone_id,
    Aeneas.Std.bind_ok]

/-- **`Term`'s `Clone` is the identity** — the `hclone` hypothesis of
`CompileTapesCombos.cartesian_product_eq`, discharged. -/
theorem term_clone_id (t : Term) :
    automata.terms.Term.Insts.CoreCloneClone.clone t = Result.ok t := by
  simp only [automata.terms.Term.Insts.CoreCloneClone.clone, lift,
    exprDebugInfo_clone_id, Aeneas.Std.bind_ok]

/-! ### `ComboStepFacts` without its consistency test

`ComboEnumerationAppSpecs.ComboStepFacts` bundles five things, and the last one — the
consistency test `P.terms.all (fun t => decide (lookupPath tapes (a t.offset) t.tape = t.state))`
— is *not* content: it is the filter of `iteratedPairs`, so a caller that has
`(P, a) ∈ iteratedPairs` gets it from `mem_iteratedPairs`.  The residue below is the bundle
without it. -/

/-- The step's residue without the consistency test (which `iteratedPairs` supplies). -/
def ComboStepFactsOf (r : RemapC) (rep : RepIdx) (pw : WriteMap) (ρ : Remap)
    (tapes : TapeOrder) (P : MProduct) (ts : Slice Term) (a : Pos → StatePath) : Prop :=
  ComboWellFormed r rep ts ∧
    (∃ u : Std.U32,
      (⟨AutomataBuilder.ComboAppSpecs.loopTerms ts, u, ""⟩ : ATr) ∈
          AutomataBuilder.ComboAppSpecs.app r rep pw ts ∧
        revLookup ρ u.val = some (applyWritesToPath tapes (a 0) P.writes)) ∧
      (∀ o ∈ offsetsOf P, revLookup ρ (idOf ρ (a o)) = some (a o))

/-- **The code's own equations at a combo's output path**, in terms of the combo's pair list `ps`:
the pair at offset `0` resolves through the reverse scan (`rev_lookup`), its
`reassign_state_path` remaps (`remap`), is neither `HALT` nor `VOID`, and is the model's write
application at *its own* path.  None of these mention a model assignment: the assignment's path at
offset `0` is identified with `pathOfVec sp` (the path the reverse scan resolves) by
`BuildTransitionsStepFactsSpecs.pathOfVec_eq_mkPath_of_pairs`, which is why this is the form the
step's residue takes (`comboStepFactsOf_of_pairs`).

Each field is a code fact with a named producer: `q0`/`hsp` are `resolvable_of_pairs`,
`href`/`hHout`/`hVout` are `RemapInvariants.href_of_genList_mem` +
`WhitelistContentSpecs.outputPath_build_global_state_path_remap` (the output path is one of the
bindings' whitelist, and the whitelist is closed under the writes), and `hbridge` is
`OutputPathGlue.pathOfVec_reassignedPath_eq_applyWritesToPath` (`WritesBound`). -/
def ComboOutputFacts (r : RemapC) (pw : WriteMap) (tapes : TapeOrder)
    (P : AutomataBuilder.SingleTapeCompilation.MProduct)
    (ps : List (Std.I64 × Std.U32)) : Prop :=
  ∃ (q0 : Std.I64 × Std.U32) (sp : alloc.vec.Vec MState) (u : Std.U32),
    q0 ∈ ps ∧ q0.1.val = 0 ∧
      AutomataBuilder.ComboLeafSpecs.revLookupRes r q0.2 = .Ok (some sp) ∧
      AutomataBuilder.ComboLeafSpecs.remapRes r (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u ∧
      AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = false ∧
      AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref
        (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw)) = false ∧
      AutomataBuilder.RemapAbstraction.pathOfVec
          (AutomataBuilder.ComboAppSpecs.reassignedPath (alloc.vec.Vec.deref sp) pw) =
        applyWritesToPath tapes (AutomataBuilder.RemapAbstraction.pathOfVec sp) P.writes

/-- **`ComboStepFacts` from the reduced residue**, for a pair the compiler iterates. -/
theorem comboStepFacts_of_iteratedPairs {r : RemapC} {rep : RepIdx} {pw : WriteMap}
    {ρ : Remap} {tapes : TapeOrder} {P : MProduct} {products : List MProduct}
    {asg : Assignments} {ts : Slice Term} {a : Pos → StatePath}
    (h : ComboStepFactsOf r rep pw ρ tapes P ts a)
    (hpa : (P, a) ∈ iteratedPairs tapes products asg) :
    ComboStepFacts r rep pw ρ tapes P ts a := by
  obtain ⟨hwf, happ, hres⟩ := h
  exact ⟨hwf, happ, hres, (mem_iteratedPairs.mp hpa).2.2⟩

/-! ## §2 The prelude dspec

The statement follows the `do` block line for line: `m0 = { entries := [] }`
(`BTreeMap::new`), `iter0 = ⟨P._terms.deref, 0#usize⟩` (`Slice::iter`), and `g0` the fresh group
of `spawn_new` are all pinned by the code itself, so they are not existentials.

The conditional clause at the end is `prelude_value_facts` (two value facts, one per input of
`comboEnumerationApp_of_combinations`), `zero_mem_offsetsOf` (offset `0` is a key) and
`cartesian_product_eq` (the combos are the cartesian product).  Its premises only mention the
offset map and the sequence list the *code* produced, so they are discharged by `intro`
(`hvalid`/`hglen` uniformly in the binding `p`, `hprod`/`hlen` as the two `usize` bounds of the
product).

The last conjunct pins the existential `pw`: it is the value `ProductWritesMap::get` returns for
the product (`ok_or_else`'s input, `ok_or_else_eq_ok`), i.e. *the product's own write table* — what
`WriteTableAgreesStateEqMapSpecs.writeTableAgrees_of_state_eq_map` needs to match the agreement
against the table the trie holds. -/

theorem build_transitions_for_product_prelude
    (all_tape_nos : Slice Std.U16) (asts : MTSM)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (rr : RemapC) (pre : Tries)
    (pwm : PWM) (rep : RepIdx) (P : MTP) (writes : List (TapeNo × CellState))
    (ast : MTSSet) (f : alloc.vec.Vec MState → Std.U32) (g : List MState → Std.U32)
    (hf : ∀ sp, f sp = g sp.val)
    (hast : ∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    {tg : Group} {unp : alloc.vec.Vec MTP}
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product
        all_tape_nos asts overlaps rr pre pwm rep P
      = Result.ok (core.result.Result.Ok (tg, unp))) :
    ∃ (pw : WriteMap) (m1 : OffsetMap) (vmut : VMMut) (wmb : VMMut → OffsetMap)
      (vm : VMMut) (back : VMMut → VMMut) (iter2 : OffsetIter) (pvc sc : ComboVec)
      (iter3 : alloc.vec.into_iter.IntoIter TermVec),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
          (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter MTT) { entries := [] }
        = Result.ok m1 ∧
      alloc.collections.btree.map.BTreeMap.values_mut
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone m1 = Result.ok (vmut, wmb) ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop1
          vmut (fun vm1 => vm1) asts = Result.ok (vm, back) ∧
      alloc.collections.btree.map.BTreeMap.contains_key
          alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 core.cmp.OrdI64
          (wmb (back vm)) (0#i64) = Result.ok true ∧
      iter2.entries = (wmb (back vm)).entries ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop2
          iter2 all_tape_nos overlaps rr P._terms P._optimized P._annotation none
          (alloc.vec.Vec.new (alloc.vec.Vec Term)) = Result.ok (none, pvc) ∧
      automata.multi_tape_builder.cartesian_product automata.terms.Term.Insts.CoreCloneClone
          (alloc.vec.Vec.deref pvc) = Result.ok sc ∧
      alloc.vec.IntoIteratorVec.into_iter sc = Result.ok iter3 ∧
      iter3.val = sc.val ∧
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
          iter3 rr pre pwm rep P._terms P._optimized P._annotation
          { num_states := none, transitions_map := { entries := [] },
            transitions := alloc.vec.Vec.new ATr }
          pw (alloc.vec.Vec.new MTP) none = Result.ok (tg, unp, none) ∧
      automata.product_writes_map.ProductWritesMap.get pwm P = Result.ok (some pw) ∧
      ((∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
          sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []) →
          automata.multi_tape_builder.MultiTapeStatePathRemap.remap rr
              (alloc.vec.Vec.deref sp) = Result.ok (core.result.Result.Ok (f sp))) →
       (∀ p ∈ (wmb (back vm)).entries,
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []).length ≤ Std.Usize.max) →
       ((wmb (back vm)).entries.map
          (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g)
        ).length ≤ Std.Usize.max →
       (∀ k, k ≤ (alloc.vec.Vec.deref pvc).val.length →
          (combinations (((alloc.vec.Vec.deref pvc).val.take k).map (fun s => s.val))).length
            ≤ Std.Usize.max) →
       ((alloc.vec.Vec.deref pvc).val.map (fun s => s.val)).length + 1 ≤ Std.Usize.max →
       pvc.val.map (fun x => x.val) =
          (wmb (back vm)).entries.map
            (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g) ∧
       offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) =
          (wmb (back vm)).entries.map (fun p => p.1.val) ∧
       (0 : Pos) ∈ offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) ∧
       sc.val.map (fun ts => ts.val) = combinations (pvc.val.map (fun x => x.val))) := by
  unfold automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product at h
  obtain ⟨ann, hann, h⟩ := bind_eq_ok h
  obtain ⟨g0, hg0, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨orr, horr, h⟩ := bind_eq_ok h
  cases orr with
  | Err e =>
    -- `ok_or_else` failed: the `?` propagates `MissingProduct`, which is not `Ok`
    exfalso
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    have heq : cf = core.ops.control_flow.ControlFlow.Break
        (core.result.Result.Err e : core.result.Result Never
          automata.product_writes_map.ProductWritesError) := by
      have b1 := hcf
      rw [AutomataBuilder.ComboStepSpec.branch_err e] at b1
      simpa using b1.symm
    simp only [heq] at h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h
    cases h
  | Ok pw =>
    -- the read that produced `pw`: `ProductWritesMap::get pwm P = ok (some pw)`
    have hget : automata.product_writes_map.ProductWritesMap.get pwm P = Result.ok (some pw) := by
      have ho' : o = some pw := ok_or_else_eq_ok _ o _ pw horr
      rw [ho'] at ho
      exact ho
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    have heq : cf = core.ops.control_flow.ControlFlow.Continue pw := by
      have b1 := hcf
      rw [AutomataBuilder.ComboStepSpec.branch_ok pw] at b1
      simpa using b1.symm
    simp only [heq] at h
    -- `BTreeMap::new`: empty offset map
    obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
    have hm0e : m0 = { entries := [] } := by
      have h2 : alloc.collections.btree.map.BTreeMapKVGlobal.new Std.I64 MTSM
          = Result.ok m0 := hm0
      rw [show alloc.collections.btree.map.BTreeMapKVGlobal.new Std.I64 MTSM
            = Result.ok ({ entries := [] } : OffsetMap) from rfl] at h2
      simpa using h2.symm
    -- `Slice::iter` over the product's terms
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    have hiter' : iter = (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter MTT) := by
      have h2 : core.slice.Slice.iter (alloc.vec.Vec.deref P._terms) = Result.ok iter := hiter
      rw [show core.slice.Slice.iter (alloc.vec.Vec.deref P._terms)
            = Result.ok (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter MTT) from rfl] at h2
      simpa using h2.symm
    -- the three prelude loops
    obtain ⟨m1, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨vmut, wmb, hvm, h⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h
    obtain ⟨vm, back, hloop1, h⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hg0' : g0 = ({ num_states := none, transitions_map := { entries := [] }, transitions := alloc.vec.Vec.new ATr } : Group) := by
      have h2 : automata.rule_generator.AutomataTransitionsGroup.spawn_new none
          = Result.ok g0 := hg0
      rw [AutomataBuilder.CompileTapesCombos.spawn_new_eq none] at h2
      simpa using h2.symm
    -- the offset-`0` check (the `else` branch is the `Invalid` error, so `b = true`)
    split at h
    · rename_i hbt
      obtain ⟨iter2, hiter2, h⟩ := bind_eq_ok h
      obtain ⟨rf, ppc, hloop2, h⟩ := AutomataBuilder.OverlapKeySpecs.bind_uncurry_eq_ok h
      have hiter2v : iter2.entries = (wmb (back vm)).entries := by
        have h2 : Result.ok ({ entries := (wmb (back vm)).entries } : OffsetIter)
            = Result.ok iter2 := hiter2
        have h3 : iter2 = ({ entries := (wmb (back vm)).entries } : OffsetIter) :=
          (Result.ok_injective h2).symm
        rw [h3]
      cases rf with
      | some e =>
        -- a remap failure: `ok (Err e)`, not `ok (Ok …)`
        exfalso
        have h' : Result.ok (core.result.Result.Err e : core.result.Result
            (Group × alloc.vec.Vec MTP) CTErr)
            = Result.ok (core.result.Result.Ok (tg, unp)) := h
        simp only [Result.ok.injEq] at h'
        cases h'
      | none =>
        -- the cartesian product over `loop2`'s per-offset term lists
        obtain ⟨sc, hcp, h⟩ := bind_eq_ok h
        obtain ⟨iter3, hiter3, h⟩ := bind_eq_ok h
        obtain ⟨p, hp, h⟩ := bind_eq_ok h
        obtain ⟨tg1, unp1, fail⟩ := p
        have hiter3v : iter3.val = sc.val := by
          have h3 : (iter3 : alloc.vec.Vec TermVec) = sc := intoIter_eq hiter3
          rw [h3]
        cases fail with
        | some e =>
          exfalso
          have h' : Result.ok (core.result.Result.Err e : core.result.Result
              (Group × alloc.vec.Vec MTP) CTErr)
              = Result.ok (core.result.Result.Ok (tg, unp)) := h
          simp only [Result.ok.injEq] at h'
          cases h'
        | none =>
          have h' : Result.ok (core.result.Result.Ok (tg1, unp1))
              = Result.ok (core.result.Result.Ok (tg, unp)) := h
          simp only [Result.ok.injEq] at h'
          cases h'
          have hp' : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
              iter3 rr pre pwm rep P._terms
                P._optimized P._annotation
                { num_states := none, transitions_map := { entries := [] },
                  transitions := alloc.vec.Vec.new ATr }
                pw (alloc.vec.Vec.new MTP) none = Result.ok (tg, unp, none) := by
            rw [hg0'] at hp
            exact hp
          have hloop0' : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop0
                (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter MTT) { entries := [] }
              = Result.ok m1 := by
            rw [← hm0e, ← hiter']
            exact hloop0
          have hb' : alloc.collections.btree.map.BTreeMap.contains_key
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 core.cmp.OrdI64
              (wmb (back vm)) (0#i64) = Result.ok true := by
            have h2 : alloc.collections.btree.map.BTreeMap.contains_key
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone
                (core.borrow.Borrow.Blanket Std.I64) core.cmp.OrdI64 core.cmp.OrdI64
                (wmb (back vm)) (0#i64) = Result.ok b := hb
            rw [hbt] at h2
            exact h2
          refine ⟨pw, m1, vmut, wmb, vm, back, iter2, ppc, sc, iter3, hloop0', hvm, hloop1, hb',
            hiter2v, hloop2, hcp, hiter3, hiter3v, hp', hget, ?_⟩
          intro hvalid hglen hlen hprod hlen2
          have hiter0 : AutomataBuilder.LoopSpecs.remaining
              (⟨P._terms.deref, 0#usize⟩ : core.slice.iter.Iter MTT) = P._terms.val := by
            simp [AutomataBuilder.LoopSpecs.remaining,
              AutomataBuilder.CompileTapesCombos.deref_val]
          obtain ⟨hseqs, hkeys⟩ :=
            prelude_value_facts (P := P) (writes := writes) (hm0 := rfl) hiter0
              hloop0' hvm hloop1 (wmb (back vm)) rfl hf iter2 hiter2v rfl hast hvalid hglen
              (by simpa using hlen) hloop2
          refine ⟨hseqs, hkeys, zero_mem_offsetsOf hkeys hb', ?_⟩
          obtain ⟨v, hv, hcont⟩ :=
            cartesian_product_eq automata.terms.Term.Insts.CoreCloneClone term_clone_id
              (alloc.vec.Vec.deref ppc) hprod hlen2
          have hv' : v = sc := by
            have h2 : Result.ok v = Result.ok sc := by
              rw [← hv, hcp]
            exact Result.ok_injective h2
          subst hv'
          simpa only [AutomataBuilder.CompileTapesCombos.deref_val] using
            AutomataBuilder.ComboEnumerationAppSpecs.combos_of_contents hcont
    · -- `contains_key … 0` failed: the `Invalid` error, not `Ok`
      rename_i hbf
      exfalso
      obtain ⟨args, hargs, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h
      cases h

/-! ## §3 Residue 1c, and the product's `ProductFill`

§2 gives the prelude; `ComboEnumerationAppSpecs.comboRulesMatch_of_combinations` turns it into
`ComboRulesMatch` for the list `specific_combos.val` the code computes, and
`CompileTapesCombos.productFill_of_loop3_fresh` then turns *that* into the product's
`ProductFill` (next step §2 of the plan).  Both are compositions of already-proved theorems, so
the statement below only differs from §2 by the residues it takes: the enumeration's
`hsound`/`hcomplete` (what a combo denotes, and what the step produces for it), the per-combo
`RemapTermsBounded`/`WritesOk` and the representability gate (`ComboWellFormed`).
`ComboStep` itself is *proved* (`ComboStepSpec.comboStep`), and so is the step's totality
(`ComboStepTotal`, session 97), so neither is an input.

Everything is inside the conditional clause for the same reason as in §2: the residues are
statements about the values the code produced (`specific_combos`, the offset map), so they can
only be named after `obtain`ing the witnesses. -/

theorem productFill_of_build_transitions_for_product
    (all_tape_nos : Slice Std.U16) (asts : MTSM)
    (overlaps : automata.tape_overlaps.TapeOverlaps) (rr : RemapC) (pre : Tries)
    (pwm : PWM) (rep : RepIdx) (P : MTP) (writes : List (TapeNo × CellState))
    (ast : MTSSet) (f : alloc.vec.Vec MState → Std.U32) (g : List MState → Std.U32)
    (hf : ∀ sp, f sp = g sp.val)
    (hast : ∀ tn : Std.U16, all_tape_nos.val[0]? = some tn →
      automata.tape_overlaps.TapeOverlaps.get_states_for_tape overlaps tn = Result.ok ast)
    (hwr : AutomataBuilder.RemapInvariants.WF rr)
    (ρ : Remap) (tapes : TapeOrder) (products : List MProduct) (asg : Assignments)
    {tg : Group} {unp : alloc.vec.Vec MTP}
    (h : automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product
        all_tape_nos asts overlaps rr pre pwm rep P
      = Result.ok (core.result.Result.Ok (tg, unp))) :
    ∃ (pw : WriteMap) (m1 : OffsetMap) (vmut : VMMut) (wmb : VMMut → OffsetMap)
      (vm : VMMut) (back : VMMut → VMMut) (iter2 : OffsetIter) (pvc sc : ComboVec)
      (iter3 : alloc.vec.into_iter.IntoIter TermVec),
      automata.multi_tape_builder.MultiTapeBuilder.build_transitions_for_product_loop3
          iter3 rr pre pwm rep P._terms P._optimized P._annotation
          { num_states := none, transitions_map := { entries := [] },
            transitions := alloc.vec.Vec.new ATr }
          pw (alloc.vec.Vec.new MTP) none = Result.ok (tg, unp, none) ∧
      ((∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
          sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []) →
          automata.multi_tape_builder.MultiTapeStatePathRemap.remap rr
              (alloc.vec.Vec.deref sp) = Result.ok (core.result.Result.Ok (f sp))) →
       (∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
          sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []) →
          AutomataBuilder.ComboLeafSpecs.HaltB (alloc.vec.Vec.deref sp) = false) →
       (∀ p ∈ (wmb (back vm)).entries, ∀ sp : alloc.vec.Vec MState,
          sp.val ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []) →
          AutomataBuilder.ComboLeafSpecs.VoidB (alloc.vec.Vec.deref sp) = false) →
       (∀ p ∈ (wmb (back vm)).entries,
          (AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val [])).Nodup) →
       (∀ p ∈ (wmb (back vm)).entries, ∀ sp ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []),
          ∀ sp' ∈ AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val []),
            g sp = g sp' → sp = sp') →
       (∀ p ∈ (wmb (back vm)).entries,
          (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
            all_tape_nos.val []).length ≤ Std.Usize.max) →
       ((wmb (back vm)).entries.map
          (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g)
        ).length ≤ Std.Usize.max →
       (∀ k, k ≤ (alloc.vec.Vec.deref pvc).val.length →
          (combinations (((alloc.vec.Vec.deref pvc).val.take k).map (fun s => s.val))).length
            ≤ Std.Usize.max) →
       ((alloc.vec.Vec.deref pvc).val.map (fun s => s.val)).length + 1 ≤ Std.Usize.max →
       (∀ ts ∈ sc.val, ∃ a : Pos → StatePath,
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
              iteratedPairs tapes products asg ∧
            (alloc.vec.Vec.deref ts).val.map
                (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
              (offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes)).map
                (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) ∧
            ComboStepFactsOf rr rep pw ρ tapes
              (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
              (alloc.vec.Vec.deref ts) a) →
       (∀ a : Pos → StatePath,
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
            iteratedPairs tapes products asg →
          ∃ cp : Std.I64 × MTSM → List MState,
            (∀ p ∈ (wmb (back vm)).entries, cp p ∈
              AutomataBuilder.GetStatesForTapeSpecs.insertAll
                AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
                (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
                  all_tape_nos.val [])) ∧
            (∀ p ∈ (wmb (back vm)).entries, (g (cp p)).val = idOf ρ (a p.1.val)) ∧
            (∀ ts ∈ sc.val,
              (alloc.vec.Vec.deref ts).val =
                  ComboTerms ((wmb (back vm)).entries.map (fun p => (p.1, g (cp p)))) →
              ComboStepFactsOf rr rep pw ρ tapes
                (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
                (alloc.vec.Vec.deref ts) a)) →
       (∀ ts ∈ sc.val,
          AutomataBuilder.CompileTapesRefinement.RemapTermsBounded rr
            (alloc.vec.Vec.deref ts)) →
       (∀ ts ∈ sc.val,
          AutomataBuilder.CompileTapesRefinement.WritesOk pre pwm rr pw
            (alloc.vec.Vec.deref ts)) →
       sc.val.length ≤ Std.Usize.max →
       (∀ ts ∈ sc.val, ComboWellFormed rr rep (alloc.vec.Vec.deref ts)) →
       pvc.val.map (fun x => x.val) =
          (wmb (back vm)).entries.map
            (AutomataBuilder.BuildTransitionsLoop2Specs.entryTerms all_tape_nos overlaps ast g) ∧
       offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) =
          (wmb (back vm)).entries.map (fun p => p.1.val) ∧
       (0 : Pos) ∈ offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes) ∧
       sc.val.map (fun ts => ts.val) = combinations (pvc.val.map (fun x => x.val)) ∧
       AutomataBuilder.CompileTapesFold.ProductFill ρ tapes products asg
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes) tg) := by
  obtain ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop0, hvm, hloop1, hb,
    hiter2, hloop2, hcp, hiter3, hiter3v, hloop3, _hget, hcond⟩ :=
    build_transitions_for_product_prelude all_tape_nos asts overlaps rr pre pwm rep P writes ast
      f g hf hast h
  refine ⟨pw, m1, vmut, wmb, vm, back, iter2, pvc, sc, iter3, hloop3, ?_⟩
  intro hvalid hH hV hnd hinj hglen hlen hprod hlen2 hsound hcomplete hrm hrw hcap hwf
  -- the trie's load is total, unconditionally (`LoadProductsTotalSpecs`)
  have htrie : AutomataBuilder.CompileTapesRefinement.LoadProductsTotal pre :=
    AutomataBuilder.LoadProductsTotalSpecs.loadProductsTotal pre
  -- the combo step's totality is a theorem (`ComboStepTotalSpecs`)
  have htot : AutomataBuilder.CompileTapesRefinement.ComboStepTotal rr rep pre pwm
      P._terms P._optimized P._annotation pw :=
    AutomataBuilder.ComboStepTotalSpecs.comboStepTotal rr rep pre pwm
      P._terms P._optimized P._annotation pw
  obtain ⟨hseqs, hkeys, hzero, hcombos⟩ :=
    hcond hvalid hglen hlen hprod hlen2
  have hsound' : ∀ ts ∈ sc.val, ∃ a : Pos → StatePath,
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
          iteratedPairs tapes products asg ∧
        (alloc.vec.Vec.deref ts).val.map
            (fun tm => (tm.position.val, ((0 : TapeNo), tm.state.val))) =
          (offsetsOf (AutomataBuilder.CompileTapesBridge.toMProduct P writes)).map
            (fun o => (o, ((0 : TapeNo), idOf ρ (a o)))) ∧
        ComboStepFacts rr rep pw ρ tapes
          (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
          (alloc.vec.Vec.deref ts) a := by
    intro ts hts
    obtain ⟨a, hpa, hden, hfacts⟩ := hsound ts hts
    exact ⟨a, hpa, hden, comboStepFacts_of_iteratedPairs hfacts hpa⟩
  have hcomplete' : ∀ a : Pos → StatePath,
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes, a) ∈
        iteratedPairs tapes products asg →
      ∃ cp : Std.I64 × MTSM → List MState,
        (∀ p ∈ (wmb (back vm)).entries, cp p ∈
          AutomataBuilder.GetStatesForTapeSpecs.insertAll
            AutomataBuilder.BuildTransitionsLoop2Specs.eqL []
            (AutomataBuilder.BuildRemapStatePathsSpecs.genList p.2 overlaps ast
              all_tape_nos.val [])) ∧
        (∀ p ∈ (wmb (back vm)).entries, (g (cp p)).val = idOf ρ (a p.1.val)) ∧
        (∀ ts ∈ sc.val,
          (alloc.vec.Vec.deref ts).val =
              ComboTerms ((wmb (back vm)).entries.map (fun p => (p.1, g (cp p)))) →
          ComboStepFacts rr rep pw ρ tapes
            (AutomataBuilder.CompileTapesBridge.toMProduct P writes)
            (alloc.vec.Vec.deref ts) a) := by
    intro a hpa
    obtain ⟨cp, h1, h2, h3⟩ := hcomplete a hpa
    exact ⟨cp, h1, h2, fun ts hts hval =>
      comboStepFacts_of_iteratedPairs (h3 ts hts hval) hpa⟩
  have hcombos' : sc.val.map (fun ts => (alloc.vec.Vec.deref ts).val) =
      combinations (pvc.val.map (fun x => x.val)) := by
    simpa only [AutomataBuilder.CompileTapesCombos.deref_val] using hcombos
  have hcorr : AutomataBuilder.CompileTapesCombos.ComboRulesMatch rr rep pw ρ tapes products asg
      (AutomataBuilder.CompileTapesBridge.toMProduct P writes) sc.val :=
    AutomataBuilder.ComboEnumerationAppSpecs.comboRulesMatch_of_combinations hwr hf hvalid hH hV
      hnd hinj hseqs hcombos' hkeys hzero hsound' hcomplete'
  obtain ⟨g', u', f', hloop3', hfill⟩ :=
    AutomataBuilder.CompileTapesCombos.productFill_of_loop3_fresh htrie htot
      (AutomataBuilder.ComboStepSpec.comboStep rr rep pre pwm P._terms P._optimized
        P._annotation pw ρ)
      sc.val iter3 hiter3v hrm hrw hcap hcorr hwf
  have hgu : (tg, unp, none) = (g', u', f') := by
    have h2 : Result.ok (tg, unp, none) = Result.ok (g', u', f') := by
      rw [← hloop3, hloop3']
    exact Result.ok_injective h2
  cases hgu
  exact ⟨hseqs, hkeys, hzero, hcombos, hfill rfl⟩

/-! ## §4 What is left

Nothing structural.  §2 is the whole prelude of `build_transitions_for_product` (the four
`l0`-facts of `comboEnumerationApp_of_combinations`), and §3 is residue 1c plus the product's
`ProductFill`, modulo the residues it names:

* the enumeration's denotation (`hsound`/`hcomplete`) and `ComboStepFactsOf` — the
  representability gate, the two values of the emitted element, and that the model remap stores
  the assignment's paths (the consistency test is *not* among them: `iteratedPairs` supplies it,
  `comboStepFacts_of_iteratedPairs`);
* the per-combo `RemapTermsBounded` and `WritesOk` (the trie residue);
* the representability gate `ComboWellFormed`.

`ComboStep` is not among them: `ComboStepSpec.comboStep` proves it.  Neither are
`ComboStepTotal` (`ComboStepTotalSpecs.comboStepTotal`) and the trie's load
(`LoadProductsTotalSpecs.loadProductsTotal`): session 97 turned them into imports, so this
statement takes neither `htot` nor `htrie` any more (the endpoints had dropped both in session 96).
-/

end AutomataBuilder.BuildTransitionsProductSpecs
