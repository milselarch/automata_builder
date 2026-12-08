/-
Residue 2, the **output** half: `reassign_state_path` against `applyWritesToPath`.

`ComboEnumeration`'s per-combo instance (`CompileTapesComboMatch.emitsRuleOf_of_shape`) carries two
remap-side facts about the *emitted* state path, i.e. about

    reassignedPath (Vec.deref sp) pw = sp.map (reassign_state_path's closure)

for the input path `sp` `rev_lookup` found at the output position and the write map `pw`:

* `href` — the code's `remap` succeeds on that path, and
* `hout` — the id it produces is the model's `idOf ρ (applyWritesToPath tapes (a 0) P.writes)`.

`RemapCodeGlue` §3 does exactly this for the *input* paths (`remapRes` ↔ `remap (absRemap r)`); the
only new content here is the bridge between the code's reassignment and the model's write
application:

* `reassignState pw s` (`ComboLeafSpecs`) replaces the state of `s` by `pw[s.tape_no]`, while
* `applyWritesToPath tapes path writes = tapes.map (fun t => (writeOf writes t).getD (lookupPath
  tapes path t))` writes tape `t` at the position where `t` sits in the tape order.

So the two agree exactly when (a) the path's `tape_no`s are the tape order (`htapes`: for a path
`genList` produced that is `GenListPaths.genList_tape_no_val_eq`, for a *stored* path it is the
insertion invariant `Taped`, §5b) and (b) for each tape of the path the write map holds the state
the model's writes give (`hpw` — the "`pw` is the product's writes" half of the trie residue,
`CompileTapesRefinement.WritesOk`'s `cpw = pw` being the other).

§3 then turns `href` into `hout` (the `idOf` half), and §5–§6 remove the last free-looking
hypothesis of §3: the model path of the `rev_lookup` result.  `revLookupRes r q0 = .Ok (some sp)`
together with `q0 = idOf ρ (a 0)` pins `pathOfVec sp = a 0`, because the reverse container holds
the forward container's entries (`RemapCodeGlue.RemapLinked`) and the model's `remap` is injective
(`SingleTapeCompilationRemap.remap_inj`).  §7 is the assembled capstone.

What is still a hypothesis, and why:

* `hpw` — `pw` is the product's own write table.  `WritesOk`'s `cpw = pw` half says the trie step
  hands back the table it was given; that the table *is* `P.writes`
  (`ProductWritesMap.get` ↔ the product) is part of the trie residue, not a remap fact.
* `href` — `remap` **succeeds** on the reassigned path, i.e. the output path is stored.  This is
  the code-side counterpart of the model's `hresout` (`RemapCovers`): the remap is built from the
  whitelisted paths, and a product's output path has to be one of them.
* `hHg`/`hVg` — the output path is a genuine product path (`remapRes` special-cases `HALT`/`VOID`
  *before* any lookup), the same semantic side condition the input paths carry.
* `Taped`, `RemapLinked`, `Indexed` — the remap's three insertion invariants (§4/§5 of the previous
  session's work and §5b here).
-/
import AutomataBuilder.RemapCodeGlue
import AutomataBuilder.ComboAppSpecs
import AutomataBuilder.GenListPaths

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder
open AutomataBuilder.MapSpecs
open AutomataBuilder.RemapAbstraction
open AutomataBuilder.SingleTapeCompilation
open AutomataBuilder.ComboLeafSpecs (reassignState remapRes revLookupRes HaltB VoidB)
open AutomataBuilder.ComboAppSpecs (reassignedPath)
open AutomataBuilder.RemapCodeGlue (RemapLinked deref_val pathOfVec_val eqU32_true_iff
  remap_absRemap_of_mem exists_id_of_mem ne_halt_of_mem ne_void_of_mem
  remapRes_witness idOf_absRemap_of_remapRes)

namespace AutomataBuilder.OutputPathGlue

abbrev MP := automata.multi_tape_builder.MultiTapeStatePathRemap
abbrev MPV := alloc.vec.Vec automata.terms_multitape.MultiTapeState
abbrev MTState := automata.terms_multitape.MultiTapeState
abbrev PWMap := alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 alloc.alloc.Global

/-! ## §1 What `pathOfVec` sees of a reassigned path

`reassignedPath sp pw` is `Vec.from (sp.val.map (reassignState pw))`, and `pathOfVec` keeps the
cell states — so the model path of the reassigned path is the list of the reassigned states'
cell states, position by position. -/

theorem pathOfVec_reassignedPath (sp : Slice MTState) (pw : PWMap) :
    pathOfVec (reassignedPath sp pw) =
      sp.val.map (fun s => (reassignState pw s).tape_cell_state.val) := by
  simp only [reassignedPath, pathOfVec, alloc.vec.Vec.from_val, List.map_map,
    Function.comp_def]

/-- The reassigned state: the write map's state for the element's tape, and the tape number is
kept. -/
theorem reassignState_some {pw : PWMap} {s : MTState} {v : Std.U32}
    (h : lookupBy eqU16 s.tape_no pw.entries = some v) :
    (reassignState pw s).tape_cell_state = v ∧ (reassignState pw s).tape_no = s.tape_no := by
  simp only [reassignState, h]
  exact ⟨trivial, trivial⟩

/-- An element whose tape is not a key of the write map is left alone. -/
theorem reassignState_none {pw : PWMap} {s : MTState}
    (h : lookupBy eqU16 s.tape_no pw.entries = none) : reassignState pw s = s := by
  simp only [reassignState, h]

/-! ## §2 The bridge: `reassignState` is `applyWritesToPath`

The two side conditions are (a) the path's tape numbers, in order, are the tape order and (b) the
write map assigns to each tape of the path exactly the state the model's writes give — the last one
stated at `U32.val` level, so that no `U32`-modular arithmetic shows up: the model's ids are the
code's `.val`s. -/

theorem pathOfVec_reassignedPath_eq_applyWritesToPath {sp : Slice MTState} {pw : PWMap}
    {tapes : TapeOrder} {writes : List (TapeNo × CellState)} {a0 : StatePath}
    (htapes : sp.val.map (fun s => s.tape_no.val) = tapes)
    (hpw : ∀ s ∈ sp.val, ∃ w : Std.U32, lookupBy eqU16 s.tape_no pw.entries = some w ∧
      w.val = (writeOf writes s.tape_no.val).getD (lookupPath tapes a0 s.tape_no.val)) :
    pathOfVec (reassignedPath sp pw) = applyWritesToPath tapes a0 writes := by
  rw [pathOfVec_reassignedPath, applyWritesToPath]
  have hkey :
      (List.map (fun tape => (writeOf writes tape).getD (lookupPath tapes a0 tape)) tapes) =
        List.map (fun s => (writeOf writes s.tape_no.val).getD
          (lookupPath tapes a0 s.tape_no.val)) sp.val := by
    conv_lhs => enter [2]; rw [← htapes]
    simp only [List.map_map, Function.comp_def]
  rw [hkey]
  refine List.map_congr_left (fun s hs => ?_)
  obtain ⟨w, hw, hwv⟩ := hpw s hs
  rw [(reassignState_some hw).1, hwv]

/-! ## §3 The `hout` half of the output path, from `href`

`RemapCodeGlue.idOf_absRemap_of_remapRes` (§3 there) is the whole argument once the model path of
the reassigned path is known to be the model's output path (§2); the remaining hypotheses are the
same two the input paths need — the path is a genuine product path (`HaltB`/`VoidB` false, since
`remapRes` special-cases `HALT`/`VOID`) and `remap` succeeds on it (`href`). -/

theorem idOf_of_reassignedPath {r : MP} (hidx : Indexed r) {sp : Slice MTState} {pw : PWMap}
    {u : Std.U32} {tapes : TapeOrder} {a0 : StatePath} {writes : List (TapeNo × CellState)}
    (hH : HaltB (alloc.vec.Vec.deref (reassignedPath sp pw)) = false)
    (hV : VoidB (alloc.vec.Vec.deref (reassignedPath sp pw)) = false)
    (href : remapRes r (alloc.vec.Vec.deref (reassignedPath sp pw)) = .Ok u)
    (hbridge : pathOfVec (reassignedPath sp pw) = applyWritesToPath tapes a0 writes) :
    u.val = idOf (absRemap r) (applyWritesToPath tapes a0 writes) := by
  rw [← hbridge]
  exact (idOf_absRemap_of_remapRes hidx hH hV href).symm

/-! ## §4 `remapRes`'s ids are neither `HALT` nor `VOID`

The two exclusions §6 needs for the *input* id: an id the code's `remap` assigned to a genuine path
is a stored id, hence at least `2` (`RemapCodeGlue.exists_id_of_mem`). -/

theorem ne_halt_void_of_remapRes {r : MP} (hidx : Indexed r) {sp : MPV} {i : Std.U32}
    (hH : HaltB (alloc.vec.Vec.deref sp) = false)
    (hV : VoidB (alloc.vec.Vec.deref sp) = false)
    (hremap : remapRes r (alloc.vec.Vec.deref sp) = .Ok i) :
    i ≠ automata.rule_generator.HALT_STATE ∧ i ≠ automata.rule_generator.VOID_STATE := by
  obtain ⟨kv, hkv, -, hid⟩ := remapRes_witness hH hV hremap
  refine ⟨?_, ?_⟩
  · rw [← hid]; exact ne_halt_of_mem hidx hkv
  · rw [← hid]; exact ne_void_of_mem hidx hkv

/-! ## §5 Which entry the code's `rev_lookup` found

`revLookupRes` scans the *reverse* container, whose entries are the forward ones swapped
(`RemapLinked.rev_entries`).  A hit therefore names an entry of the forward map; no distinctness
hypothesis is needed, since `lookupBy` returns the value of the first matching key and that key is
the one we are looking for. -/

/-- A `lookupBy` hit in a swapped entry list is an entry of the original list. -/
theorem lookupBy_map_swap {K V : Type _} (eq : K → K → Bool)
    (heq : ∀ a b : K, eq a b = true ↔ a = b) :
    ∀ {es : List (V × K)} {k : K} {v : V},
      lookupBy eq k (es.map (fun kv => (kv.2, kv.1))) = some v → (v, k) ∈ es := by
  intro es
  induction es with
  | nil => intro k v h; simp [lookupBy] at h
  | cons kv rest ih =>
    intro k v h
    obtain ⟨a, b⟩ := kv
    simp only [List.map_cons, lookupBy] at h
    by_cases hc : eq b k = true
    · rw [ite_eq_left hc] at h
      have hbk : b = k := (heq b k).mp hc
      obtain rfl := Option.some.inj h
      rw [← hbk]
      exact List.mem_cons_self
    · rw [ite_eq_right hc] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The `rev_lookup` hit is a stored entry.** -/
theorem mem_of_revLookupRes {r : MP} (h : RemapLinked r) {tcs : Std.U32} {sp : MPV}
    (hV : tcs ≠ automata.rule_generator.VOID_STATE)
    (hrev : revLookupRes r tcs = .Ok (some sp)) :
    (sp, tcs) ∈ r.tape_state_path_remap.entries := by
  simp only [revLookupRes] at hrev
  by_cases hH : tcs = automata.rule_generator.HALT_STATE
  · rw [ite_eq_left hH] at hrev; cases hrev
  · rw [ite_eq_right hH] at hrev
    by_cases hV0 : tcs = automata.rule_generator.VOID_STATE
    · exact absurd hV0 hV
    · rw [ite_eq_right hV0] at hrev
      rw [h.rev_entries] at hrev
      cases hl : lookupBy eqU32 tcs
          (r.tape_state_path_remap.entries.map (fun kv => (kv.2, kv.1))) with
      | none => rw [hl] at hrev; cases hrev
      | some sp' =>
        rw [hl] at hrev
        have hsp : sp' = sp := by cases hrev; rfl
        subst hsp
        exact lookupBy_map_swap eqU32 eqU32_true_iff hl

/-! ## §5b The tape-order invariant of the stored paths

§2 needs the path's tape numbers to *be* the tape order.  For the paths `genList` produced this is
`GenListPaths.genList_tape_no_val_eq`; for a path the remap stores, it is an invariant of the
insertion path — the third one, next to `Indexed` and `RemapLinked`, and the one that aligns the
code path's positions with the model's `TapeOrder`.  It is stated here as `Taped` (a hypothesis of
§7), not derived: nothing in `RemapSpecs`/`RemapContainerSpecs` describes the insertions yet. -/

/-- Every stored path has the tape numbers `tns` (`Std.U16`, i.e. the code's own tape numbers, so
that `GenListPaths.states_eq_of_componentwise` applies), in order. -/
def Taped (r : MP) (tns : List Std.U16) : Prop :=
  ∀ kv ∈ r.tape_state_path_remap.entries, kv.1.val.map (fun s => s.tape_no) = tns

theorem taped_of_mem {r : MP} {tns : List Std.U16} (h : Taped r tns)
    {kv : MPV × Std.U32} (hkv : kv ∈ r.tape_state_path_remap.entries) :
    kv.1.val.map (fun s => s.tape_no) = tns := h kv hkv

/-! ## §6 The model path of the `rev_lookup` result is the path the id denotes

`revLookupRes r q0 = .Ok (some sp)` says `sp` is the entry stored at `q0`; `RemapCodeGlue` §3's
`remap_absRemap_of_mem` then gives `remap ρ (pathOfVec sp) = some q0.val`, and `q0 = idOf ρ (a 0)`
gives `remap ρ (a 0) = some q0.val` — `remap`'s injectivity pins the path down.  The one inequality
needed to pass from `idOf` to `remap` is `q0 ≠ 0` (`idOf` defaults to `VOID`), which
`RemapCodeGlue.exists_id_of_mem` supplies for a stored id. -/

theorem pathOfVec_eq_of_idOf {r : MP} (hidx : Indexed r) (hlink : RemapLinked r)
    {tcs : Std.U32} {sp : MPV} {a0 : StatePath}
    (hV : tcs ≠ automata.rule_generator.VOID_STATE)
    (hrev : revLookupRes r tcs = .Ok (some sp))
    (hid : tcs.val = idOf (absRemap r) a0) :
    pathOfVec sp = a0 := by
  have hmem : (sp, tcs) ∈ r.tape_state_path_remap.entries := mem_of_revLookupRes hlink hV hrev
  have hremap_sp : remap (absRemap r) (pathOfVec sp) = some tcs.val :=
    remap_absRemap_of_mem hidx hmem
  obtain ⟨j, hj⟩ := exists_id_of_mem hidx hmem
  have hne : tcs.val ≠ 0 := by rw [hj]; omega
  have hremap_a : remap (absRemap r) a0 = some tcs.val := by
    have h2 : idOf (absRemap r) a0 = tcs.val := hid.symm
    simp only [idOf] at h2
    cases hr : remap (absRemap r) a0 with
    | none =>
      rw [hr] at h2
      simp only [Option.getD_none] at h2
      exact absurd h2.symm hne
    | some c =>
      rw [hr] at h2
      simp only [Option.getD_some] at h2
      rw [h2]
  exact AutomataBuilder.SingleTapeCompilation.remap_inj hremap_sp hremap_a

/-! ## §7 The capstone: both output-path facts for `emitsRuleOf_of_shape`

`hidx`/`hlink`/`htaped` are the remap's invariants, `hsp` is the `hsp` of `emitsRuleOf_of_shape`
(the `rev_lookup` of the output-position term), `hid` its `hps` id side at offset `0` (`a0` is
`a 0`), `hpw` is §2's write-map side condition, and `href`/`hHg`/`hVg` are the code's remap of the
reassigned path.  The conclusion is exactly `hout` of `emitsRuleOf_of_shape` — so this takes `href`
as a hypothesis and pins its *value*.

§5 supplies `hV` for the enumeration's own ids (`ne_halt_void_of_remapRes` §4), and §5b's `Taped`
(plus `htape_nos`, that the remap's tape numbers are the automaton's tape order) supplies §2's
tape-order side condition for the path `rev_lookup` returned. -/

theorem hout_of_shape {r : MP} (hidx : Indexed r) (hlink : RemapLinked r)
    {q0 : Std.U32} {sp : MPV} {u : Std.U32} {pw : PWMap}
    {tapes : TapeOrder} {a0 : StatePath} {writes : List (TapeNo × CellState)}
    (hV : q0 ≠ automata.rule_generator.VOID_STATE)
    (hsp : revLookupRes r q0 = .Ok (some sp))
    (hid : q0.val = idOf (absRemap r) a0)
    (htaped : Taped r r.tape_nos.val)
    (htape_nos : r.tape_nos.val.map (fun u => u.val) = tapes)
    (hpw : ∀ s ∈ sp.val, ∃ w : Std.U32, lookupBy eqU16 s.tape_no pw.entries = some w ∧
      w.val = (writeOf writes s.tape_no.val).getD (lookupPath tapes a0 s.tape_no.val))
    (href : remapRes r
      (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = .Ok u)
    (hHg : HaltB (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = false)
    (hVg : VoidB (alloc.vec.Vec.deref (reassignedPath (alloc.vec.Vec.deref sp) pw)) = false) :
    u.val = idOf (absRemap r) (applyWritesToPath tapes a0 writes) := by
  have hpath : pathOfVec sp = a0 := pathOfVec_eq_of_idOf hidx hlink hV hsp hid
  have htn16 : sp.val.map (fun s => s.tape_no) = r.tape_nos.val :=
    taped_of_mem htaped (mem_of_revLookupRes hlink hV hsp)
  have htapes : sp.val.map (fun s => s.tape_no.val) = tapes := by
    have h2 := congrArg (List.map (fun u : Std.U16 => u.val)) htn16
    simpa only [List.map_map, Function.comp_def] using h2.trans htape_nos
  have htapes' : (alloc.vec.Vec.deref sp).val.map (fun s => s.tape_no.val) = tapes := by
    rw [deref_val]; exact htapes
  have hpw' : ∀ s ∈ (alloc.vec.Vec.deref sp).val, ∃ w : Std.U32,
      lookupBy eqU16 s.tape_no pw.entries = some w ∧
        w.val = (writeOf writes s.tape_no.val).getD (lookupPath tapes a0 s.tape_no.val) := by
    intro s hs
    rw [deref_val] at hs
    exact hpw s hs
  exact idOf_of_reassignedPath hidx hHg hVg href
    (pathOfVec_reassignedPath_eq_applyWritesToPath htapes' hpw')

/-! ## §8 The whitelist is closed under the reassignment

`href`'s *other* half (`RemapInvariants` §15 has storage): the output path of a whitelisted path is
itself a `genList` path of the same binding.  `GenListPaths.mem_genList_iff` reduces that to the
front-to-back walk `GenPathFrom`, and a per-state rewrite preserves a walk as soon as it preserves

* the state's tape number (`reassignState_tape_no` — a `MultiTapeState` keeps its `tape_no`),
* the acceptance of its cell state (`WritesWhitelisted`: the write map only writes states of
  `cellStates`), and
* the `allowed` test at the prefix (`AllowedClosed`).

The last one is *not* free: `allowed` on a non-empty prefix is the tape-overlap relation at offset
`0`, so `AllowedClosed` says the overlap analysis is closed under the products' writes — the same
"whitelist is closed under the step" statement `SingleTapeCompilationCoverage.Whitelist.closed`
names on the model side, here for the code's `TapeOverlaps` container.  `WritesWhitelisted` is the
content half: `build_global_state_path_remap`'s `_loop0_loop0` inserts the products' output writes
into `MultiTapeStatesMap`, so a write map taken from the product writes map satisfies it. -/

abbrev MTSSet := AutomataBuilder.BuildRemapStatePathsSpecs.MTSSet

/-- `reassignState` keeps the tape number: the code's reassignment replaces the cell state only. -/
theorem reassignState_tape_no (pw : PWMap) (s : MTState) :
    (reassignState pw s).tape_no = s.tape_no := by
  simp only [reassignState]
  split <;> rfl

/-- **The content half**: the write map assigns only whitelisted cell states (per tape). -/
noncomputable def WritesWhitelisted (mtsm : automata.tape_overlaps.MultiTapeStatesMap)
    (pw : PWMap) : Prop :=
  ∀ (tn : Std.U16) (v : Std.U32),
    lookupBy eqU16 tn pw.entries = some v →
      v ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm tn

/-- **The overlap half**: the `allowed` test is closed under the reassignment (the overlap
relation contains the written states against the states they overlap). -/
noncomputable def AllowedClosed (overlaps : automata.tape_overlaps.TapeOverlaps)
    (ast : MTSSet) (pw : PWMap) : Prop :=
  ∀ (pfx : List MTState) (s : MTState),
    AutomataBuilder.BuildRemapStatePathsSpecs.allowed overlaps ast pfx s = true →
      AutomataBuilder.BuildRemapStatePathsSpecs.allowed overlaps ast
        (pfx.map (reassignState pw)) (reassignState pw s) = true

/-- A whitelisted state stays whitelisted after the reassignment. -/
theorem mem_cellStates_reassignState {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {pw : PWMap} (hw : WritesWhitelisted mtsm pw) (s : MTState) {tn : Std.U16}
    (h1 : s.tape_no = tn)
    (h2 : s.tape_cell_state ∈ AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm tn) :
    (reassignState pw s).tape_cell_state ∈
      AutomataBuilder.BuildRemapStatePathsSpecs.cellStates mtsm tn := by
  unfold reassignState
  split
  · next h => exact h2
  · next v h => exact h1 ▸ hw s.tape_no v h

/-- The walk `GenPathFrom` is preserved by the reassignment. -/
theorem genPathFrom_map_reassignState {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (ha : AllowedClosed overlaps ast pw) :
    ∀ (tns : List Std.U16) (pfx rest : List MTState),
      AutomataBuilder.GenListPaths.GenPathFrom mtsm overlaps ast tns pfx rest →
      AutomataBuilder.GenListPaths.GenPathFrom mtsm overlaps ast tns
        (pfx.map (reassignState pw)) (rest.map (reassignState pw)) := by
  intro tns
  induction tns with
  | nil =>
    intro pfx rest h
    simp only [AutomataBuilder.GenListPaths.GenPathFrom] at h ⊢
    rw [h]; rfl
  | cons tn tns ih =>
    intro pfx rest h
    match rest with
    | [] => exact h
    | s :: rest' =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [reassignState_tape_no, h1]
      · exact mem_cellStates_reassignState hw s h1 h2
      · exact ha pfx s h3
      · have hmap : (pfx ++ [s]).map (reassignState pw) =
            pfx.map (reassignState pw) ++ [reassignState pw s] := by simp
        rw [← hmap]
        exact ih (pfx ++ [s]) rest' h4

/-- **The reassignment of a generated path is generated**: `href`'s whitelist half, as a statement
about the enumeration.  The caller supplies the two halves (`WritesWhitelisted`,
`AllowedClosed`) and `RemapInvariants` §16 turns this into the `href` of §4d′. -/
theorem mem_genList_map_reassignState {mtsm : automata.tape_overlaps.MultiTapeStatesMap}
    {overlaps : automata.tape_overlaps.TapeOverlaps} {ast : MTSSet} {pw : PWMap}
    (hw : WritesWhitelisted mtsm pw) (ha : AllowedClosed overlaps ast pw) :
    ∀ (tns : List Std.U16) {l : List MTState},
      l ∈ AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [] →
      l.map (reassignState pw) ∈
        AutomataBuilder.BuildRemapStatePathsSpecs.genList mtsm overlaps ast tns [] := by
  intro tns l hl
  obtain ⟨rest, hrest, hval⟩ :=
    (AutomataBuilder.GenListPaths.mem_genList_iff mtsm overlaps ast tns []).mp hl
  have hgen := genPathFrom_map_reassignState hw ha tns [] rest hrest
  refine (AutomataBuilder.GenListPaths.mem_genList_iff mtsm overlaps ast tns []).mpr
    ⟨rest.map (reassignState pw), ?_, ?_⟩
  · simpa using hgen
  · rw [hval]; simp


/-! ## §9 The two branches of `allowed`, separately

`AllowedClosed` is a statement about *prefixes*, which is the form the walk of `genList`
(`GenPathFrom`) needs and the form a per-state rewrite preserves.  Its content, however, is about
the `TapeOverlaps` container: `allowed` reads the prefix only through `getLast?`, i.e. through

* the empty prefix (`get_states_for_tape`'s state set, `StatesClosed`), and
* the last state's offset-`0` slot (`overlaps`, `OverlapClosed`).

This section proves that those two, stated about the container's *entries*, imply
`AllowedClosed` — so a proof of the whitelist's closure only has to reason about
`build_overlaps_fsm`/`insert_direct_overlap`'s entries, not about prefixes. -/

abbrev TO := automata.tape_overlaps.TapeOverlaps
abbrev OffMap := alloc.collections.btree.map.BTreeMap Std.I64 MTSSet alloc.alloc.Global

/-- The empty-prefix branch of `allowed` (`TapeOverlaps::get_states_for_tape`'s set) is closed
under the reassignment. -/
noncomputable def StatesClosed (ast : MTSSet) (pw : PWMap) : Prop :=
  ∀ s : MTState,
    AutomataBuilder.BuildRemapStatePathsSpecs.memB s ast.elems = true →
      AutomataBuilder.BuildRemapStatePathsSpecs.memB
        (reassignState pw s) ast.elems = true

/-- The overlap branch of `allowed` is closed under the reassignment: the reassigned state's
offset-`0` slot in the overlap relation contains the reassigned states of the old slot.  This is
the entry-level form of "the overlap analysis is closed under the products' writes"
(`insert_direct_overlap` inserts `(written state, 0) ↦ overlapping states`). -/
noncomputable def OverlapClosed (overlaps : TO) (pw : PWMap) : Prop :=
  ∀ (prev : MTState) (m : OffMap) (os : MTSSet),
    lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq prev overlaps.overlaps.entries = some m →
    lookupBy eqI64 (0#i64) m.entries = some os →
      ∃ (m' : OffMap) (os' : MTSSet),
        lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq (reassignState pw prev)
          overlaps.overlaps.entries = some m' ∧
          lookupBy eqI64 (0#i64) m'.entries = some os' ∧
          ∀ s : MTState,
            AutomataBuilder.BuildRemapStatePathsSpecs.memB s os.elems = true →
              AutomataBuilder.BuildRemapStatePathsSpecs.memB
                (reassignState pw s) os'.elems = true

/-- **`AllowedClosed` from the two container-level halves.** -/
theorem allowedClosed_of_states_overlap {overlaps : TO} {ast : MTSSet} {pw : PWMap}
    (hst : StatesClosed ast pw) (hov : OverlapClosed overlaps pw) :
    AllowedClosed overlaps ast pw := by
  intro pfx s h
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
    rw [AutomataBuilder.BuildRemapStatePathsSpecs.allowed_cons] at h
    cases hm : lookupBy AutomataBuilder.KeyEqSpecs.mtStateBEq prev overlaps.overlaps.entries with
    | none =>
      simp only [hm] at h
      exact absurd h (by simp)
    | some m =>
      cases hos : lookupBy eqI64 (0#i64) m.entries with
      | none =>
        simp only [hm, hos] at h
        exact absurd h (by simp)
      | some os =>
        simp only [hm, hos] at h
        obtain ⟨m', os', hm', hos', hmem⟩ := hov prev m os hm hos
        rw [show (l' ++ [prev]).map (reassignState pw) =
          l'.map (reassignState pw) ++ [reassignState pw prev] from by simp,
          AutomataBuilder.BuildRemapStatePathsSpecs.allowed_cons]
        simp only [hm', hos']
        exact hmem s h


end AutomataBuilder.OutputPathGlue
