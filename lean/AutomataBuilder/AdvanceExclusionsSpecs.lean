/-
**`advance_exclusions` preserves path-reachability** — step (4) of the `ClassDisjoint`
argument (see `summaries/claim2_hv_finding.md`).

§1 the hereditary key-uniqueness invariant `AllKU` (each node's `next_groups` has `KeysUniq`
   keys and every child does too);
§2 `union` preserves `AllKU` (same block induction as `union_reach`);
§3 `insert` preserves `AllKU`;
§4 `merge` preserves `AllKU`;
§5 `_without_nested_offsets` preserves `AllKU`;
§6 the `filter`/`map`/`collect` chain and the two loops of `advance_exclusions`, and the
   reachability theorem `advance_exclusions_reach_ok`.
-/
import AutomataBuilder.TrieOpsSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.AdvanceExclusionsSpecs

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev MTP := automata.terms_multitape.MultiTapeProduct
abbrev OGT := automata.multi_tape_product_trie.OffsetGroupedTerms
abbrev Trie := automata.multi_tape_product_trie.MultiTapeProductTrie
abbrev ArcTrie := alloc.sync.Arc Trie
abbrev IndexSetMTP := indexmap.set.IndexSet MTP std.hash.random.RandomState
abbrev NextGroups := indexmap.map.IndexMap OGT ArcTrie std.hash.random.RandomState
abbrev HashOGT := automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreHashHash
abbrev EqOGT := automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCmpEq
abbrev Hasher := std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
abbrev TrieError := automata.multi_tape_product_trie.TrieError

open AutomataBuilder.LoadProductsContentsSpecs (MemEq sat memEq_of_mem memEq_of_eq_left sat_total)
open AutomataBuilder.InsertProductReachSpecs (ReachEq reacheq_nil reacheq_cons)
open AutomataBuilder.TrieOpsSpecs

/-! ## §1 The hereditary key-uniqueness invariant -/

/-- A trie whose `next_groups` has unique keys and whose children (transitively) do too. -/
inductive AllKU : Trie → Prop where
  | mk (t : Trie) (hkeys : KeysUniq t.next_groups.entries)
      (hchild : ∀ p ∈ t.next_groups.entries, AllKU p.2.val) : AllKU t

def NGKU (ng : NextGroups) : Prop :=
  KeysUniq ng.entries ∧ ∀ p ∈ ng.entries, AllKU p.2.val

theorem allKU_iff {t : Trie} :
    AllKU t ↔ KeysUniq t.next_groups.entries ∧
      ∀ p ∈ t.next_groups.entries, AllKU p.2.val := by
  constructor
  · intro h; cases h with | mk _ hk hc => exact ⟨hk, hc⟩
  · intro ⟨hk, hc⟩; exact AllKU.mk t hk hc

theorem allKU_ng {t : Trie} : AllKU t ↔ NGKU t.next_groups := allKU_iff

theorem allKU_mk_iff (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups) :
    AllKU (⟨off, ep, ng⟩ : Trie) ↔ NGKU ng := by
  rw [allKU_iff]
  rfl

theorem ngku_empty : NGKU { entries := ([] : List (OGT × ArcTrie)) } := by
  refine ⟨?_, ?_⟩
  · simp [KeysUniq]
  · intro p hp; simp at hp

theorem ngku_append {ng : NextGroups} {k : OGT} {v : ArcTrie}
    (hng : NGKU ng) (hno : ∀ p ∈ ng.entries, ¬ KeyEq k p.1)
    (hv : AllKU v.val) :
    NGKU { entries := ng.entries ++ [(k, v)] } := by
  refine ⟨keysUniq_append_singleton hng.1 hno, ?_⟩
  intro p hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · exact hng.2 p hp
  · rw [List.mem_singleton] at hp
    subst hp
    exact hv

theorem ngku_replace {ng : NextGroups} {pre post : List (OGT × ArcTrie)}
    {p0 q : OGT × ArcTrie}
    (hng : NGKU ng) (hng_eq : ng.entries = pre ++ p0 :: post)
    (hqkey : q.1 = p0.1) (hqKU : AllKU q.2.val) :
    NGKU { entries := pre ++ q :: post } := by
  refine ⟨?_, ?_⟩
  · apply keysUniq_congr_keys (l1 := ng.entries) ?_ hng.1
    rw [hng_eq]
    simp [hqkey]
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hng.2 x (by rw [hng_eq]; exact List.mem_append_left _ hx)
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hqKU
      · have hx' : x ∈ pre ++ p0 :: post := by
          rw [List.mem_append]
          exact Or.inr (List.mem_cons_of_mem _ hx)
        have hxold : x ∈ ng.entries := by
          rw [hng_eq]
          exact hx'
        exact hng.2 x hxold

/-! ## §2 `union` preserves `AllKU` -/

abbrev MapIter := indexmap.map.iter.Iter OGT ArcTrie

def KUMapPost (iter : MapIter) (ng : NextGroups)
    (res : core.result.Result Trie TrieError) : Prop :=
  ∀ r, res = core.result.Result.Ok r →
    (∀ p ∈ iter.entries, AllKU p.2.val) →
    NGKU ng →
    AllKU r

theorem union_map_step_ku {A : Type _} (toOpt : A → Option Std.I64)
    (rec : TrieOpsSpecs.MapLoopFn A) (union : Trie → Trie → Result (core.result.Result Trie TrieError))
    (hrec : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      rec iter off ep ng = Result.ok res → KUMapPost iter ng res)
    (hunion : ∀ (t u r : Trie),
      union t u = Result.ok (core.result.Result.Ok r) → AllKU t → AllKU u → AllKU r) :
    ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      TrieOpsSpecs.UnionMapBody toOpt union rec iter off ep ng = Result.ok res →
      KUMapPost iter ng res := by
  intro iter off ep ng res h
  intro r hr hiter hng
  rw [hr] at h
  cases iter with
  | mk entries =>
    cases entries with
    | nil =>
      unfold TrieOpsSpecs.UnionMapBody at h
      have hnext :
          indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            ({ entries := ([] : List (OGT × ArcTrie)) } : MapIter)
          = Result.ok (none, { entries := [] }) := rfl
      rw [hnext] at h
      simp only [Aeneas.Std.bind_ok] at h
      have hrt : r = automata.multi_tape_product_trie.MultiTapeProductTrie.mk
          (toOpt off) ep ng := by
        have h1 := Result.ok_injective h
        injection h1 with h2
        exact h2.symm
      subst hrt
      exact allKU_mk_iff (toOpt off) ep ng |>.mpr hng
    | cons p rest =>
      obtain ⟨group, other_trie⟩ := p
      unfold TrieOpsSpecs.UnionMapBody at h
      have hnext :
          indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
            ({ entries := (group, other_trie) :: rest } : MapIter)
          = Result.ok (some (group, other_trie), { entries := rest }) := rfl
      rw [hnext] at h
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨o1, hget, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hotherKU : AllKU other_trie.val := by
        exact hiter (group, other_trie) List.mem_cons_self
      have hrestKU : ∀ q ∈ rest, AllKU q.2.val := by
        intro q hq; exact hiter q (List.mem_cons_of_mem _ hq)
      cases o1 with
      | none =>
        obtain ⟨merged, hmerged, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmerged' : merged = other_trie := by
          have hc : alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone other_trie
              = Result.ok other_trie := rfl
          rw [hc] at hmerged
          exact (Result.ok_injective hmerged).symm
        obtain ⟨ogt, hogt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hogt' : ogt = group := by
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hogt
          exact (Result.ok_injective hogt).symm
        obtain ⟨ins, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨b0, ng1⟩ := ins
        have hlook_none : lookupKV group ng.entries = none :=
          indexmap_get_ogt_none hget
        have hins' : ng1.entries =
            (AutomataBuilder.IndexMapSpecs.insertEq keyEqB group other_trie ng.entries).2 := by
          rw [hmerged', hogt'] at hins
          rw [indexmap_insert_ogt] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, hng⟩ := hins
          rw [← hng]
        rcases insertEq_keyEqB_spec ng.entries group other_trie with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk0, hlook, hi⟩
        · have hngappend : ng1.entries = ng.entries ++ [(group, other_trie)] := by
            rw [hins', hi]
          have hng1 : NGKU ng1 := by
            rw [show ng1 = { entries := ng.entries ++ [(group, other_trie)] } from
              TrieOpsSpecs.nextGroups_ext hngappend]
            exact ngku_append hng
              (fun p hp => (lookupKV_eq_none_iff group ng.entries).mp hlook_none p hp)
              hotherKU
          have hrecEq : rec { entries := rest } off ep ng1 = Result.ok (core.result.Result.Ok r) := by
            simpa [hmerged', hogt'] using h
          exact hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
            r rfl hrestKU hng1
        · rw [hlook_none] at hlook
          simp at hlook
      | some existing =>
        obtain ⟨mtpt, hmtpt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt' : mtpt = existing.val := by
          have hd : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global existing
              = Result.ok existing.val := rfl
          rw [hd] at hmtpt
          exact (Result.ok_injective hmtpt).symm
        obtain ⟨mtpt1, hmtpt1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt1' : mtpt1 = other_trie.val := by
          have hd : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global other_trie
              = Result.ok other_trie.val := rfl
          rw [hd] at hmtpt1
          exact (Result.ok_injective hmtpt1).symm
        obtain ⟨runion, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        cases runion with
        | Err e =>
          rw [show core.result.Result.Insts.CoreOpsTry.branch
                (core.result.Result.Err e : core.result.Result Trie TrieError) =
                Result.ok (core.ops.control_flow.ControlFlow.Break (.Err e)) from rfl] at h
          simp only [Aeneas.Std.bind_ok] at h
          rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Trie (core.convert.FromSame TrieError)
                (.Err e : core.result.Result Never TrieError) =
                Result.ok (core.result.Result.Err e) from by
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.bind_ok]] at h
          simp at h
        | Ok val =>
          rw [show core.result.Result.Insts.CoreOpsTry.branch
                (core.result.Result.Ok val : core.result.Result Trie TrieError) =
                Result.ok (core.ops.control_flow.ControlFlow.Continue val) from rfl] at h
          simp only [Aeneas.Std.bind_ok] at h
          obtain ⟨merged, hmerged, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hmerged_val : merged.val = val := by
            have hn : alloc.sync.Arc.new val = Result.ok ({ val := val } : ArcTrie) := rfl
            rw [hn] at hmerged
            have hinj := (Result.ok_injective hmerged).symm
            exact congrArg alloc.sync.Arc.val hinj
          obtain ⟨ogt, hogt, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hogt' : ogt = group := by
            rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hogt
            exact (Result.ok_injective hogt).symm
          obtain ⟨ins, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          obtain ⟨b0, ng1⟩ := ins
          obtain ⟨p0, hlook, hk0, hp0_val⟩ := indexmap_get_ogt_some hget
          have hp0mem : p0 ∈ ng.entries := by
            obtain ⟨pre, post, hl, _, _⟩ :=
              (lookupKV_eq_some_iff group ng.entries p0).mp hlook
            rw [hl]; simp
          have hexistingKU : AllKU existing.val := by
            have hh := hng.2 p0 hp0mem
            rw [hp0_val] at hh
            exact hh
          rcases insertEq_keyEqB_spec ng.entries group merged with ⟨hn, _⟩ | ⟨pre, p0', post, hl', hpre, hk0', hlook', hi'⟩
          · rw [hlook] at hn
            simp at hn
          · have hp0eq : p0' = p0 := by
              have : some p0' = some p0 := by rw [← hlook', hlook]
              exact Option.some.inj this
            rw [hp0eq] at hl' hk0' hlook' hi'
            have hactual : indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng group merged
                = Result.ok (b0, ng1) := by simpa [hogt'] using hins
            rw [indexmap_insert_ogt] at hactual
            simp only [Result.ok.injEq, Prod.mk.injEq] at hactual
            obtain ⟨-, hngEq0⟩ := hactual
            have hng1_eq : ng1.entries = pre ++ (p0.1, merged) :: post := by
              rw [← hngEq0]
              simp [hi']
            have hun0 : union existing.val other_trie.val
                = Result.ok (core.result.Result.Ok val) := by
              simpa [hmtpt', hmtpt1'] using hunionEq
            have hvalKU : AllKU val := hunion existing.val other_trie.val val hun0
              hexistingKU hotherKU
            have hmergedKU : AllKU merged.val := by
              rw [hmerged_val]; exact hvalKU
            have hng1 : NGKU ng1 := by
              rw [show ng1 = { entries := pre ++ (p0.1, merged) :: post } from
                TrieOpsSpecs.nextGroups_ext hng1_eq]
              exact ngku_replace hng hl' rfl hmergedKU
            have hrecEq : rec { entries := rest } off ep ng1
                = Result.ok (core.result.Result.Ok r) := by simpa using h
            exact hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
              r rfl hrestKU hng1

/-! ### The branches and block induction for `union`'s `AllKU` -/

theorem union_branch_ku {A : Type _}
    (endLoop : TrieOpsSpecs.SetIter → IndexSetMTP → Result IndexSetMTP)
    (mLoop : TrieOpsSpecs.MapLoopFn A) (self other : Trie) (off : A) (r : Trie)
    (h : TrieOpsSpecs.UnionBranch endLoop mLoop self other off
      = Result.ok (core.result.Result.Ok r))
    (hMap : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      mLoop iter off ep ng = Result.ok res → KUMapPost iter ng res)
    (hself : AllKU self) (hother : AllKU other) : AllKU r := by
  unfold TrieOpsSpecs.UnionBranch at h
  obtain ⟨ep0, hEp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hEp' : ep0 = self.end_products := by
    rw [indexSet_clone_id] at hEp
    exact (Result.ok_injective hEp).symm
  obtain ⟨iter0, hIter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hIter' : iter0 = { elems := other.end_products.elems } := by
    have := (Result.ok_injective hIter).symm
    simpa [indexmap.set.IndexSet.iter] using this
  obtain ⟨ep1, hEndEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hEndEq' : endLoop { elems := other.end_products.elems } self.end_products
      = Result.ok ep1 := by
    rw [← hIter', ← hEp']; exact hEndEq
  obtain ⟨ng0, hNg, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hNg' : ng0 = self.next_groups := by
    rw [indexMap_clone_id] at hNg
    exact (Result.ok_injective hNg).symm
  obtain ⟨iter1, hIter1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hIter1' : iter1 = { entries := other.next_groups.entries } := by
    have := (Result.ok_injective hIter1).symm
    simpa [indexmap.map.IndexMap.iter] using this
  have hloopEq : mLoop { entries := other.next_groups.entries } off ep1 self.next_groups
      = Result.ok (core.result.Result.Ok r) := by
    rw [← hIter1', ← hNg']; exact h
  exact hMap { entries := other.next_groups.entries } off ep1 self.next_groups
    (core.result.Result.Ok r) hloopEq r rfl
    (fun p hp => (allKU_ng.mp hother).2 p hp)
    (allKU_ng.mp hself)

theorem union_body_step_ku (loop1 : TrieOpsSpecs.MapLoopFn (Option Std.I64))
    (loop5 loop3 : TrieOpsSpecs.MapLoopFn Std.I64)
    (h1 : ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop1 iter off ep ng = Result.ok res → KUMapPost iter ng res)
    (h5 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop5 iter off ep ng = Result.ok res → KUMapPost iter ng res)
    (h3 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop3 iter off ep ng = Result.ok res → KUMapPost iter ng res) :
    ∀ (self other : Trie) (v : core.result.Result Trie TrieError),
      TrieOpsSpecs.UnionFullBody loop1 loop5 loop3 self other = Result.ok v →
      ∀ r, v = core.result.Result.Ok r → AllKU self → AllKU other → AllKU r := by
  intro self other v h r hv hself hother
  have h' : TrieOpsSpecs.UnionFullBody loop1 loop5 loop3 self other
      = Result.ok (core.result.Result.Ok r) := by rw [hv] at h; exact h
  unfold TrieOpsSpecs.UnionFullBody at h'
  cases hso : self.offset with
  | none =>
    simp only [hso] at h'
    exact union_branch_ku _ loop1 self other other.offset r h' h1 hself hother
  | some left =>
    simp only [hso] at h'
    cases hoo : other.offset with
    | none =>
      simp only [hoo] at h'
      exact union_branch_ku _ loop3 self other left r h' h3 hself hother
    | some right =>
      simp only [hoo] at h'
      by_cases hne : (left != right) = true
      · simp only [if_pos hne] at h'
        have hEq := Result.ok_injective h'
        cases hEq
      · simp only [if_neg hne] at h'
        exact union_branch_ku _ loop5 self other left r h' h5 hself hother

def MotiveLoopKU1 (fn : TrieOpsSpecs.MapLoopFn (Option Std.I64)) : Prop :=
  ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → KUMapPost iter ng res

def MotiveLoopKUI (fn : TrieOpsSpecs.MapLoopFn Std.I64) : Prop :=
  ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → KUMapPost iter ng res

def MotiveUnionKU (fn : Trie → Trie → Result (core.result.Result Trie TrieError)) : Prop :=
  ∀ (t u : Trie) (v : core.result.Result Trie TrieError),
    fn t u = Result.ok v → ∀ (r : Trie), v = core.result.Result.Ok r →
      AllKU t → AllKU u → AllKU r

theorem admissible_motive_loopKU1 : Lean.Order.admissible MotiveLoopKU1 :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => KUMapPost iter ng res)

theorem admissible_motive_loopKUI : Lean.Order.admissible MotiveLoopKUI :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => KUMapPost iter ng res)

theorem admissible_motive_unionKU : Lean.Order.admissible MotiveUnionKU := by
  apply Lean.Order.admissible_pi
  intro t
  apply Lean.Order.admissible_pi
  intro u
  refine Lean.Order.admissible_apply (P := fun (_ : Trie)
    (g : Trie → Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), g u = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r → AllKU t → AllKU u → AllKU r) t ?_
  refine Lean.Order.admissible_apply (P := fun (_ : Trie)
    (h : Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), h = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r → AllKU t → AllKU u → AllKU r) u ?_
  exact TrieOpsSpecs.admissible_ok_const (fun v => ∀ (r : Trie),
    v = core.result.Result.Ok r → AllKU t → AllKU u → AllKU r)

theorem motiveUnionKU_to_post {fn : Trie → Trie → Result (core.result.Result Trie TrieError)}
    (h : MotiveUnionKU fn) :
    ∀ (t u r : Trie), fn t u = Result.ok (core.result.Result.Ok r) →
      AllKU t → AllKU u → AllKU r := by
  intro t u r hr; exact h t u (core.result.Result.Ok r) hr r rfl

theorem union_ku_motive :
    MotiveUnionKU automata.multi_tape_product_trie.MultiTapeProductTrie.union :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.union.fixpoint_induct
    MotiveLoopKU1 MotiveUnionKU MotiveLoopKUI MotiveLoopKUI
    admissible_motive_loopKU1 admissible_motive_unionKU
    admissible_motive_loopKUI admissible_motive_loopKUI
    (fun loop1 union h1 h2 =>
      union_map_step_ku (A := Option Std.I64) id loop1 union h1
        (motiveUnionKU_to_post h2))
    (fun loop1 loop5 loop3 h1 h5 h3 => union_body_step_ku loop1 loop5 loop3 h1 h5 h3)
    (fun union loop5 h2 h5 =>
      union_map_step_ku (A := Std.I64) some loop5 union h5
        (motiveUnionKU_to_post h2))
    (fun union loop3 h2 h3 =>
      union_map_step_ku (A := Std.I64) some loop3 union h3
        (motiveUnionKU_to_post h2))

theorem union_ku {t u r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.union t u
      = Result.ok (core.result.Result.Ok r))
    (ht : AllKU t) (hu : AllKU u) : AllKU r :=
  union_ku_motive t u (core.result.Result.Ok r) h r rfl ht hu


/-! ## §3 `insert` preserves `AllKU` -/

abbrev IterMutT := indexmap.map.iter.IterMut OGT ArcTrie

theorem insert_loop_ku_spec :
    ∀ (l : List (OGT × ArcTrie)) (pre : List (OGT × ArcTrie))
      (back0 : IterMutT → IterMutT) (excl : ArcTrie) (off : Option Std.I64)
      (fail fail' : Option TrieError) (im' : IterMutT) (back' : IterMutT → IterMutT),
      (∀ im, (back0 im).entries = pre ++ im.entries) →
      AllKU excl.val →
      (∀ p ∈ pre, AllKU p.2.val) →
      (∀ p ∈ l, AllKU p.2.val) →
      automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
        { entries := l } back0 excl off fail = Result.ok (fail', im', back') →
      ∀ p ∈ (back' { entries := [] }).entries, AllKU p.2.val := by
  intro l
  induction l with
  | nil =>
    intro pre back0 excl off fail fail' im' back' hpre hexcl hpreKU hlKU h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop.eq_1] at h
    rw [TrieOpsSpecs.iterMut_next_nil { entries := [] } rfl] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have ht := Result.ok_injective h
    injection ht with h1 h2
    injection h2 with h3 h4
    subst fail'
    subst im'
    have hbeq : back' = fun im => back0 im := h4.symm
    rw [hbeq]
    have he := hpre { entries := [] }
    intro p hp
    apply hpreKU p
    rw [he] at hp
    simpa using hp
  | cons p rest ih =>
    intro pre back0 excl off fail fail' im' back' hpre hexcl hpreKU hlKU h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop.eq_1] at h
    rw [TrieOpsSpecs.iterMut_next_cons { entries := p :: rest } p rest rfl] at h
    obtain ⟨pk, pv⟩ := p
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have hpkKU : AllKU pv.val := hlKU (pk, pv) List.mem_cons_self
    have hrestKU : ∀ q ∈ rest, AllKU q.2.val := by
      intro q hq; exact hlKU q (List.mem_cons_of_mem _ hq)
    have finish : ∀ (q : OGT × ArcTrie), AllKU q.2.val → ∀ (newFail : Option TrieError),
        automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := q :: im.entries }) excl off newFail
            = Result.ok (fail', im', back') →
        ∀ x ∈ (back' { entries := [] }).entries, AllKU x.2.val := by
      intro q hqKU newFail hrec
      have hpre_new : ∀ im : IterMutT,
          ((fun im => back0 { entries := q :: im.entries }) im).entries
            = (pre ++ [q]) ++ im.entries := by
        intro im
        have hh := hpre { entries := q :: im.entries }
        simpa [List.append_assoc] using hh
      have hpreKU_new : ∀ x ∈ pre ++ [q], AllKU x.2.val := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hpreKU x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hqKU
      exact ih (pre ++ [q]) (fun im => back0 { entries := q :: im.entries }) excl off newFail
        fail' im' back' hpre_new hexcl hpreKU_new hrestKU hrec
    cases hfail : fail with
    | some err =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_false] at h
      have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
            (some err) = Result.ok (fail', im', back') := by
        simpa using h
      exact finish (pk, pv) hpkKU (some err) hrec
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_true] at h
      obtain ⟨b1, hb1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases b1 with
      | false =>
        have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
            { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
              none = Result.ok (fail', im', back') := by
          simpa using h
        exact finish (pk, pv) hpkKU none hrec
      | true =>
        obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt : mtpt = pv.val := by
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global pv
              = Result.ok pv.val := rfl
          rw [hdl] at hd
          exact (Result.ok_injective hd).symm
        obtain ⟨mtpt1, hd1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hmtpt1 : mtpt1 = excl.val := by
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global excl
              = Result.ok excl.val := rfl
          rw [hdl] at hd1
          exact (Result.ok_injective hd1).symm
        obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        cases ru with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            Aeneas.Std.bind_ok] at h
          have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
              { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
                (some e) = Result.ok (fail', im', back') := by
            simpa using h
          exact finish (pk, pv) hpkKU (some e) hrec
        | Ok unionv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            Aeneas.Std.bind_ok] at h
          obtain ⟨nt1, hnt1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hnt1' : nt1 = ({ val := unionv } : ArcTrie) := by
            have hn : alloc.sync.Arc.new unionv = Result.ok ({ val := unionv } : ArcTrie) := rfl
            rw [hn] at hnt1
            exact (Result.ok_injective hnt1).symm
          subst nt1
          have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union
              pv.val excl.val
              = Result.ok (core.result.Result.Ok unionv) := by
            simpa [hmtpt, hmtpt1] using hunionEq
          have hunionKU : AllKU unionv := union_ku hunionEq' hpkKU hexcl
          have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
              { entries := rest }
              (fun im => back0 { entries := (pk, ({ val := unionv } : ArcTrie)) :: im.entries })
                excl off none = Result.ok (fail', im', back') := by
            simpa using h
          exact finish (pk, ({ val := unionv } : ArcTrie)) hunionKU none hrec

theorem insert_ku_ok (self : Trie) (og : OGT) (excl : ArcTrie) (self' : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.insert self og excl
      = Result.ok (core.result.Result.Ok (), self'))
    (hself : AllKU self) (hexcl : AllKU excl.val) : AllKU self' := by
  obtain ⟨off, ep, ng⟩ := self
  have hselfng : NGKU ng := by
    have := allKU_ng.mp hself
    simpa using this
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert.eq_1] at h
  cases hoff : og.offset with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone, hoff, ite_true] at h
    have hs := Result.ok_injective h
    have hselfEq : self' = ⟨off, ep, ng⟩ := (congrArg Prod.snd hs).symm
    subst self'
    exact hself
  | some offv =>
    simp only [core.option.Option.is_none, Option.isNone, hoff, Bool.false_eq_true, ite_false] at h
    rw [indexmap.map.IndexMap.iter_mut] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨tri, hloop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    rcases tri with ⟨failure, im, back⟩
    have hloop' : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
        { entries := ng.entries } (fun im : IterMutT => im) excl (some offv) none
          = Result.ok (failure, im, back) := by
      simpa [hoff] using hloop
    have hpre0 : ∀ im : IterMutT,
        ((fun im : IterMutT => im) im).entries = [] ++ im.entries := by
      intro im; simp
    obtain ⟨tl, hpres, himempty, hback⟩ := TrieOpsSpecs.insert_loop_spec ng.entries []
      (fun im : IterMutT => im) excl (some offv) none failure im back hpre0 hloop'
    have hkuBack := insert_loop_ku_spec ng.entries [] (fun im : IterMutT => im) excl
      (some offv) none failure im back hpre0 hexcl (by simp) hselfng.2 hloop'
    have hbi : (back im).entries = tl := by
      have hb0 := hback im
      rw [himempty] at hb0
      simpa using hb0
    have htlKU : ∀ p ∈ tl, AllKU p.2.val := by
      intro p hp
      apply hkuBack p
      have hb0 := hback { entries := [] }
      have hbm : (back { entries := [] }).entries = tl := by simpa using hb0
      rw [hbm]
      exact hp
    have htlKeys : KeysUniq tl :=
      TrieOpsSpecs.entryListPres_keysUniq hpres hselfng.1
    have hTLAll : AllKU (⟨off, ep, { entries := tl }⟩ : Trie) := by
      exact (allKU_mk_iff off ep { entries := tl }).mpr ⟨htlKeys, htlKU⟩
    cases failure with
    | some err =>
      have hp := Result.ok_injective h
      injection hp with hres _
      cases hres
    | none =>
      simp at h
      rw [hbi] at h
      obtain ⟨o, hget, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hget' := hget
      rw [indexmap_get_ogt] at hget'
      cases o with
      | none =>
        cases hlook : lookupKV og tl with
        | none =>
          simp at h
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at h
          simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok,
            uncurry_apply_pair] at h
          obtain ⟨insRes, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          rcases insRes with ⟨old, im3⟩
          simp at h
          have hinsEq : AutomataBuilder.IndexMapSpecs.insertEq keyEqB og excl tl
              = (none, tl ++ [(og, excl)]) := by
            rcases TrieOpsSpecs.insertEq_keyEqB_spec tl og excl with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook2, hi⟩
            · exact hi
            · rw [hlook] at hlook2; simp at hlook2
          rw [indexmap_insert_ogt, hinsEq] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, him3⟩ := hins
          have hselfEq : self' = ⟨off, ep, im3⟩ := h.symm
          subst self'
          rw [← him3]
          apply (allKU_mk_iff off ep { entries := tl ++ [(og, excl)] }).mpr
          exact ngku_append (allKU_mk_iff off ep { entries := tl } |>.mp hTLAll)
            (fun p hp => (lookupKV_eq_none_iff og tl).mp hlook p hp) hexcl
        | some p0 =>
          rw [hlook] at hget'
          simp at hget'
      | some existing =>
        cases hlook : lookupKV og tl with
        | none =>
          rw [hlook] at hget'
          simp at hget'
        | some p0 =>
          rw [hlook] at hget'
          simp only [Option.map_some, Result.ok.injEq, Option.some.injEq] at hget'
          subst existing
          obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hdl1 : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global p0.2
              = Result.ok p0.2.val := rfl
          rw [hdl1] at hd
          have hmtpt : mtpt = p0.2.val := (Result.ok_injective hd).symm
          subst mtpt
          obtain ⟨mtpt1, hd1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          have hdl2 : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global excl
              = Result.ok excl.val := rfl
          rw [hdl2] at hd1
          have hmtpt1 : mtpt1 = excl.val := (Result.ok_injective hd1).symm
          subst mtpt1
          obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
          cases ru with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              Aeneas.Std.bind_ok] at h
            obtain ⟨r1, hres, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            have hpair := Result.ok_injective h
            have hr1 : r1 = core.result.Result.Ok () := congrArg Prod.fst hpair
            rw [hr1] at hres
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hres
          | Ok unionv =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              Aeneas.Std.bind_ok] at h
            obtain ⟨merged, hnew, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            have hnew' : merged = ({ val := unionv } : ArcTrie) := by
              have hn : alloc.sync.Arc.new unionv = Result.ok ({ val := unionv } : ArcTrie) := rfl
              rw [hn] at hnew
              exact (Result.ok_injective hnew).symm
            subst merged
            have hcl2 := AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id og
            rw [hcl2] at h
            simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨insRes, hins, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
            rcases insRes with ⟨old, im3⟩
            simp at h
            have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union
                p0.2.val excl.val
                = Result.ok (core.result.Result.Ok unionv) := by
              simpa using hunionEq
            have hp0mem : p0 ∈ tl := by
              obtain ⟨pre, post, hl, _, _⟩ := (lookupKV_eq_some_iff og tl p0).mp hlook
              rw [hl]; simp
            have hp0KU : AllKU p0.2.val := htlKU p0 hp0mem
            have hunionKU : AllKU unionv := union_ku hunionEq' hp0KU hexcl
            have hinsEq : ∃ pre post,
                tl = pre ++ p0 :: post ∧
                AutomataBuilder.IndexMapSpecs.insertEq keyEqB og ({ val := unionv } : ArcTrie) tl
                  = (some p0.2, pre ++ (p0.1, ({ val := unionv } : ArcTrie)) :: post) := by
              rcases TrieOpsSpecs.insertEq_keyEqB_spec tl og ({ val := unionv } : ArcTrie) with
                ⟨hn, hi⟩ | ⟨pre, p0', post, hl, hpre, hk, hlook2, hi⟩
              · rw [hlook] at hn; simp at hn
              · rw [hlook] at hlook2
                injection hlook2 with hp0
                subst hp0
                exact ⟨pre, post, hl, hi⟩
            obtain ⟨pre, post, htl, hinsEq'⟩ := hinsEq
            rw [indexmap_insert_ogt, hinsEq'] at hins
            simp only [Result.ok.injEq, Prod.mk.injEq] at hins
            obtain ⟨-, him3⟩ := hins
            have hselfEq : self' = ⟨off, ep, im3⟩ := h.symm
            subst self'
            rw [← him3]
            have htlNG : NGKU { entries := tl } :=
              (allKU_mk_iff off ep { entries := tl }).mp hTLAll
            have htlEq : ({ entries := tl } : NextGroups).entries = pre ++ p0 :: post := htl
            exact (allKU_mk_iff off ep
                { entries := pre ++ (p0.1, ({ val := unionv } : ArcTrie)) :: post }).mpr
              (ngku_replace htlNG htlEq rfl hunionKU)

/-! ## §4 `merge` preserves `AllKU` -/

theorem merge_loop_ku :
    ∀ (l : List ArcTrie) (it : core.slice.iter.Iter ArcTrie),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (merged r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop it merged
          = Result.ok (core.result.Result.Ok r) →
        AllKU merged → (∀ a ∈ l, AllKU a.val) → AllKU r := by
  intro l
  induction l with
  | nil =>
    intro it hrem merged r h hmerged hall
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop.eq_1] at h
    rw [TrieOpsSpecs.sliceIter_next_nil' it hrem] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have h1 := Result.ok_injective h
    cases h1
    exact hmerged
  | cons a rest ih =>
    intro it hrem merged r h hmerged hall
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop.eq_1] at h
    rw [TrieOpsSpecs.sliceIter_next_cons' it hrem] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨mtpt, hderef, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmtpt : mtpt = a.val := by
      have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a
          = Result.ok a.val := rfl
      rw [hdl] at hderef
      exact (Result.ok_injective hderef).symm
    obtain ⟨ru, hunionEq, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    cases ru with
    | Err e =>
      rw [show core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Err e : core.result.Result Trie TrieError) =
            Result.ok (core.ops.control_flow.ControlFlow.Break (.Err e)) from rfl] at h
      simp only [Aeneas.Std.bind_ok] at h
      rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Trie (core.convert.FromSame TrieError)
            (.Err e : core.result.Result Never TrieError) =
            Result.ok (core.result.Result.Err e) from by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.bind_ok]] at h
      simp at h
    | Ok val =>
      rw [show core.result.Result.Insts.CoreOpsTry.branch
            (core.result.Result.Ok val : core.result.Result Trie TrieError) =
            Result.ok (core.ops.control_flow.ControlFlow.Continue val) from rfl] at h
      simp only [Aeneas.Std.bind_ok] at h
      have hunionEq' : automata.multi_tape_product_trie.MultiTapeProductTrie.union merged a.val
          = Result.ok (core.result.Result.Ok val) := by
        simpa [hmtpt] using hunionEq
      have hvalKU : AllKU val := union_ku hunionEq' hmerged (hall a List.mem_cons_self)
      have hrem' : AutomataBuilder.LoopSpecs.remaining
          { slice := it.slice, i := it.i + 1 } = rest := by
        rw [AutomataBuilder.LoopSpecs.remaining_succ, hrem]
        rfl
      exact ih { slice := it.slice, i := it.i + 1 } hrem' val r h hvalKU
        (fun b hb => hall b (List.mem_cons_of_mem _ hb))

theorem merge_ku {tries : Slice ArcTrie} {r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.merge tries
      = Result.ok (core.result.Result.Ok r))
    (hall : ∀ a ∈ tries.val, AllKU a.val) : AllKU r := by
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.merge at h
  obtain ⟨b, hb, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hbval : b = decide (tries.val.length = 0) := by
    have hbm : core.slice.Slice.is_empty tries
        = Result.ok (decide (tries.val.length = 0)) := rfl
    rw [hbm] at hb
    exact (Result.ok_injective hb).symm
  obtain ⟨hm, u, h⟩ := TrieOpsSpecs.massert_bind_eq_ok' (b := ¬ (b = true)) h
  have hnb : ¬ (tries.val.length = 0) := by
    intro hlen0
    have hbtrue : b = true := by rw [hbval, hlen0]; rfl
    exact hm hbtrue
  have hne : tries.val ≠ [] := by
    intro hnil
    apply hnb
    rw [hnil]
    rfl
  obtain ⟨a, ha, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  cases hv : tries.val with
  | nil => exact absurd hv hne
  | cons head rest =>
    have ha' : a = head := by
      unfold Slice.index_usize at ha
      simp only [Slice.getElem?_Usize_eq, hv, List.getElem?_cons_zero] at ha
      exact (Result.ok_injective ha).symm
    subst a
    obtain ⟨mtpt, hd, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmtpt : mtpt = head.val := by
      have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global head
          = Result.ok head.val := rfl
      rw [hdl] at hd
      exact (Result.ok_injective hd).symm
    obtain ⟨merged, hcl, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hmerged : merged = mtpt := by
      rw [TrieOpsSpecs.trie_clone_id] at hcl
      exact (Result.ok_injective hcl).symm
    obtain ⟨s, hs, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hsval : s.val = rest := by
      have hdef : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice ArcTrie) tries
          { start := 1#usize } = Result.ok (tries.drop 1#usize) := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        split
        · rfl
        · rename_i hge
          exfalso
          simp [Slice.length, hv] at hge
      rw [hdef] at hs
      have hseq : s = tries.drop 1#usize := (Result.ok_injective hs).symm
      subst s
      simp [Slice.drop, Slice.from_val, hv]
    have hiter' : iter = { slice := s, i := 0 } := by
      have hiterdef : core.slice.Slice.iter s = Result.ok ({ slice := s, i := 0 } : core.slice.iter.Iter ArcTrie) := rfl
      rw [hiterdef] at hiter
      exact (Result.ok_injective hiter).symm
    have hrem : AutomataBuilder.LoopSpecs.remaining iter = rest := by
      rw [hiter']
      simp only [AutomataBuilder.LoopSpecs.remaining]
      rw [hsval]
      rfl
    have hfirstKU : AllKU head.val := hall head (by rw [hv]; exact List.mem_cons_self)
    have hmergedKU : AllKU merged := by
      rw [hmerged, hmtpt]; exact hfirstKU
    exact merge_loop_ku rest iter hrem merged r h hmergedKU
      (fun b hb => hall b (by rw [hv]; exact List.mem_cons_of_mem _ hb))


/-! ## §5 `_without_nested_offsets` preserves `AllKU` -/

def KUWNoLoopPost (iter : MapIter) (ng : NextGroups) (res : Bool × NextGroups) : Prop :=
  NGKU ng →
  KeysUniq (ng.entries ++ iter.entries) →
  (∀ p ∈ iter.entries, AllKU p.2.val) →
  NGKU res.2

def KUWNoLoopMotive (fn : MapIter → Bool → NextGroups → Result (Bool × NextGroups)) : Prop :=
  ∀ iter changed ng res, fn iter changed ng = Result.ok res →
    KUWNoLoopPost iter ng res

def KUWNoMotive (fn : Trie → Result (Option Trie)) : Prop :=
  ∀ self res, fn self = Result.ok res → AllKU self →
    match res with
    | none => True
    | some newt => AllKU newt

theorem admissible_ku_wloop :
    Lean.Order.admissible (KUWNoLoopMotive) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok3
    (fun iter changed ng res => KUWNoLoopPost iter ng res)

theorem admissible_ku_wmain :
    Lean.Order.admissible (KUWNoMotive) := by
  apply Lean.Order.admissible_pi
  intro self
  refine Lean.Order.admissible_apply
    (P := fun (_ : Trie) (h : Result (Option Trie)) =>
      ∀ res, h = Result.ok res → AllKU self →
        match res with
        | none => True
        | some newt => AllKU newt) self ?_
  exact TrieOpsSpecs.admissible_ok_const (fun res =>
    AllKU self →
      match res with
      | none => True
      | some newt => AllKU newt)

theorem without_nested_ku_motive (offsets : SetI64) :
    KUWNoMotive (fun self =>
      automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
        self offsets) := by
  refine automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets.fixpoint_induct
    offsets (KUWNoLoopMotive) (KUWNoMotive)
    admissible_ku_wloop admissible_ku_wmain ?_ ?_
  · intro loop main hloop hmain iter changed ng res hres hng hkeys hiterKU
    simp only [] at hres
    cases hit : iter.entries with
    | nil =>
      rw [TrieOpsSpecs.mapIter_next_nil iter hit] at hres
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
      have hp := Result.ok_injective hres
      subst res
      exact hng
    | cons p rest =>
      rw [TrieOpsSpecs.mapIter_next_cons iter p rest hit] at hres
      rcases p with ⟨offset_group, next_trie⟩
      simp at hres
      have hkeys' : KeysUniq (ng.entries ++ (offset_group, next_trie) :: rest) := by
        simpa [hit] using hkeys
      have hiter_rest : ∀ y ∈ rest, AllKU y.2.val := by
        intro y hy
        exact hiterKU y (by rw [hit]; exact List.mem_cons_of_mem _ hy)
      have hcurKU : AllKU next_trie.val := hiterKU (offset_group, next_trie)
        (by rw [hit]; exact List.mem_cons_self)
      have finish_keep : ∀ (q : OGT × ArcTrie) (changed1 : Bool) (ng1 : NextGroups)
          (old : Option ArcTrie),
          q.1 = offset_group →
          AllKU q.2.val →
          indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng q.1 q.2
            = Result.ok (old, ng1) →
          loop { entries := rest } changed1 ng1 = Result.ok res →
          NGKU res.2 := by
        intro q changed1 ng1 old hqkey hqKU hins hrec
        have hno : ∀ p0 ∈ ng.entries, ¬ KeyEq q.1 p0.1 := by
          intro p0 hp0 hkeq
          have hcross := keysUniq_append_cross hkeys' p0 hp0
            (offset_group, next_trie) List.mem_cons_self
          rw [← hqkey] at hcross
          exact hcross.2 hkeq
        have hlook : lookupKV q.1 ng.entries = none :=
          (lookupKV_eq_none_iff q.1 ng.entries).mpr hno
        have hinsEq : AutomataBuilder.IndexMapSpecs.insertEq keyEqB q.1 q.2 ng.entries
            = (none, ng.entries ++ [(q.1, q.2)]) := by
          rcases TrieOpsSpecs.insertEq_keyEqB_spec ng.entries q.1 q.2 with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook2, hi⟩
          · exact hi
          · rw [hlook] at hlook2; simp at hlook2
        rw [indexmap_insert_ogt, hinsEq] at hins
        simp only [Result.ok.injEq, Prod.mk.injEq] at hins
        obtain ⟨-, hng1⟩ := hins
        have hng1e : ng1.entries = ng.entries ++ [(q.1, q.2)] := by
          rw [← hng1]
        have hkeys_rest : KeysUniq (ng1.entries ++ rest) := by
          have hmap : (ng1.entries ++ rest).map Prod.fst =
              (ng.entries ++ (offset_group, next_trie) :: rest).map Prod.fst := by
            rw [hng1e]
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [hqkey]
            simp [List.append_assoc]
          exact TrieOpsSpecs.keysUniq_congr_keys hmap.symm hkeys'
        have hng1KU : NGKU ng1 := by
          rw [show ng1 = { entries := ng.entries ++ [(q.1, q.2)] } from
            TrieOpsSpecs.nextGroups_ext hng1e]
          exact ngku_append hng hno hqKU
        exact hloop { entries := rest } changed1 ng1 res hrec hng1KU hkeys_rest hiter_rest
      have finish_skip : OffsetStripped offsets offset_group.offset →
          loop { entries := rest } true ng = Result.ok res →
          NGKU res.2 := by
        intro hst hrec
        have hkeys_rest : KeysUniq (ng.entries ++ rest) := by
          apply TrieOpsSpecs.keysUniq_drop_append (p := (offset_group, next_trie))
          exact hkeys'
        exact hloop { entries := rest } true ng res hrec hng hkeys_rest hiter_rest
      have finish_after_main : ∀ (o1 : Option Trie),
          main next_trie.val = Result.ok o1 →
          (match o1 with
            | none => do
              let ogt ← automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone offset_group
              let a ←
                alloc.sync.Arc.Insts.CoreCloneClone.clone alloc.alloc.Global.Insts.CoreAllocAllocatorClone next_trie
              let (_, next_groups1) ←
                indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng ogt a
              loop { entries := rest } changed next_groups1
            | some new_trie => do
              let ogt ← automata.multi_tape_product_trie.OffsetGroupedTerms.Insts.CoreCloneClone.clone offset_group
              let a ← alloc.sync.Arc.new new_trie
              let (_, next_groups1) ←
                indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng ogt a
              loop { entries := rest } true next_groups1) = Result.ok res →
          NGKU res.2 := by
        intro o1 hmainRec hstep
        cases o1 with
        | none =>
          simp at hstep
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok,
            uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          exact finish_keep (offset_group, next_trie) changed ng1 old
            rfl hcurKU hins hrec
        | some new_trie =>
          simp at hstep
          have hmainPost := hmain next_trie.val (some new_trie) hmainRec hcurKU
          have hqKU : AllKU ({ val := new_trie } : ArcTrie).val := hmainPost
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.new, Aeneas.Std.bind_ok, uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          exact finish_keep (offset_group, ({ val := new_trie } : ArcTrie)) true ng1 old
            rfl hqKU hins hrec
      cases hoff : offset_group.offset with
      | none =>
        simp only [hoff] at hres
        obtain ⟨mtpt, hd, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global next_trie
            = Result.ok next_trie.val := rfl
        rw [hdl] at hd
        have hmt : mtpt = next_trie.val := (Result.ok_injective hd).symm
        subst mtpt
        obtain ⟨o1, hmainRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        exact finish_after_main o1 hmainRec hres
      | some offset =>
        simp only [hoff] at hres
        obtain ⟨b, hcontains, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        have hbiff : b = true ↔ offset ∈ offsets.elems :=
          (TrieOpsSpecs.btreeSet_contains_i64 offsets offset b).mp hcontains
        cases b with
        | true =>
          have hmem : offset ∈ offsets.elems := hbiff.mp rfl
          have hst : OffsetStripped offsets offset_group.offset :=
            ⟨offset, hoff, hmem⟩
          simp only [Bool.true_eq_false, ite_false, ite_true] at hres
          exact finish_skip hst (by simpa using hres)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hres
          obtain ⟨mtpt, hd, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
          have hdl : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global next_trie
              = Result.ok next_trie.val := rfl
          rw [hdl] at hd
          have hmt : mtpt = next_trie.val := (Result.ok_injective hd).symm
          subst mtpt
          obtain ⟨o1, hmainRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
          exact finish_after_main o1 hmainRec hres
  · intro loop hloop self res hres hself
    simp only [] at hres
    simp only [indexmap.map.IndexMap.len,
      indexmap.map.IndexMapKVRandomState.with_capacity,
      indexmap.map.IndexMap.iter, Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨lres, hloopRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    rcases lres with ⟨changed, ng1⟩
    simp at hres
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hres
      have hr := Result.ok_injective hres
      subst res
      trivial
    | true =>
      simp only [reduceIte] at hres
      have hselfNG := allKU_ng.mp hself
      have hloopRec' : loop { entries := self.next_groups.entries } false { entries := [] }
          = Result.ok (true, ng1) := by
        simpa using hloopRec
      have hpostLoop := hloop { entries := self.next_groups.entries } false { entries := [] }
        (true, ng1) hloopRec' ngku_empty
        (by simpa using hselfNG.1)
        (fun p hp => hselfNG.2 p hp)
      rw [TrieOpsSpecs.indexSet_clone_id] at hres
      simp only [Aeneas.Std.bind_ok] at hres
      have hr := Result.ok_injective hres
      subst res
      exact (allKU_mk_iff self.offset self.end_products ng1).mpr hpostLoop

theorem without_nested_ku (self : Trie) (offsets : SetI64) (newt : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
      self offsets = Result.ok (some newt))
    (hself : AllKU self) : AllKU newt :=
  without_nested_ku_motive offsets self (some newt) h hself


/-! ## §6 The `filter` / `map` / `collect` chain of `advance_exclusions` -/

abbrev MapIterInst :=
  indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV OGT ArcTrie
abbrev AePredInst :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairShared0OffsetGroupedTermsShared1ArcMultiTapeProductTrieBool
abbrev AeMapClosureInst :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared0OffsetGroupedTermsShared1ArcMultiTapeProductTrieArcMultiTapeProductTrie

abbrev FilterT := core.iter.adapters.filter.Filter MapIter OGT
abbrev MapT := core.iter.adapters.map.Map FilterT Unit

noncomputable abbrev AeFilterInst :=
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
    (I := MapIter) (P := OGT) (Clause0_Item := OGT × ArcTrie) MapIterInst AePredInst

noncomputable abbrev AeMapIteratorInst :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (I := FilterT) (F := Unit) (B := ArcTrie) (Clause0_Item := OGT × ArcTrie)
    AeFilterInst AeMapClosureInst

abbrev AeFilterNext :=
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next MapIterInst AePredInst

abbrev AeMapNext := AeMapIteratorInst.next

theorem ae_pred_call_mut (c : OGT) (p : OGT × ArcTrie) (b : Bool)
    (hb : sat p.1 c = Result.ok b) :
    AePredInst.call_mut c p = Result.ok (b, c) := by
  rcases p with ⟨k, a⟩
  unfold AePredInst
  simp only [sat] at hb
  simp only [automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairShared0OffsetGroupedTermsShared1ArcMultiTapeProductTrieBool.call_mut,
    Aeneas.Std.bind_ok, uncurry_apply_pair, hb]

theorem ae_map_call_mut (p : OGT × ArcTrie) :
    AeMapClosureInst.call_mut () p = Result.ok (p.2, ()) := by
  rcases p with ⟨k, a⟩
  unfold AeMapClosureInst
  simp only [automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared0OffsetGroupedTermsShared1ArcMultiTapeProductTrieArcMultiTapeProductTrie.call_mut,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem ae_Filter_next_nil (c : OGT) :
    AeFilterNext ({ iter := { entries := [] }, pred := c } : FilterT) =
      Result.ok (none, { iter := { entries := [] }, pred := c }) := by
  rw [show AeFilterNext =
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next MapIterInst AePredInst from rfl]
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [MapIterInst, AePredInst, Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [TrieOpsSpecs.mapIter_next_nil { entries := [] } rfl]
  simp

theorem ae_Filter_next_true (c : OGT) (k : OGT) (a : ArcTrie)
    (rest : List (OGT × ArcTrie)) (hb : sat k c = Result.ok true) :
    AeFilterNext ({ iter := { entries := (k, a) :: rest }, pred := c } : FilterT) =
      Result.ok (some (k, a), { iter := { entries := rest }, pred := c }) := by
  rw [show AeFilterNext =
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next MapIterInst AePredInst from rfl]
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [MapIterInst, AePredInst, Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [TrieOpsSpecs.mapIter_next_cons { entries := (k, a) :: rest } (k, a) rest rfl]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  have hpred := ae_pred_call_mut c (k, a) true hb
  simp only [AePredInst] at hpred
  rw [hpred]
  simp

theorem ae_Filter_next_false (c : OGT) (k : OGT) (a : ArcTrie)
    (rest : List (OGT × ArcTrie)) (hb : sat k c = Result.ok false) :
    AeFilterNext ({ iter := { entries := (k, a) :: rest }, pred := c } : FilterT) =
      AeFilterNext ({ iter := { entries := rest }, pred := c } : FilterT) := by
  rw [show AeFilterNext =
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next MapIterInst AePredInst from rfl]
  rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next.eq_1]
  simp only [MapIterInst, AePredInst, Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [TrieOpsSpecs.mapIter_next_cons { entries := (k, a) :: rest } (k, a) rest rfl]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  have hpred := ae_pred_call_mut c (k, a) false hb
  simp only [AePredInst] at hpred
  rw [hpred]
  simp

theorem ae_Filter_next_exists :
    ∀ (l : List (OGT × ArcTrie)) (c : OGT),
      ∃ (o : Option (OGT × ArcTrie)) (l' : List (OGT × ArcTrie)),
        AeFilterNext ({ iter := { entries := l }, pred := c } : FilterT) =
          Result.ok (o, { iter := { entries := l' }, pred := c }) := by
  intro l
  induction l with
  | nil => intro c; exact ⟨none, [], ae_Filter_next_nil c⟩
  | cons x rest ih =>
    intro c
    rcases x with ⟨k, a⟩
    rcases sat_total k c with ⟨b, hb⟩
    cases b with
    | true =>
      exact ⟨some (k, a), rest, ae_Filter_next_true c k a rest hb⟩
    | false =>
      obtain ⟨o, l', h⟩ := ih c
      exact ⟨o, l', by rw [ae_Filter_next_false c k a rest hb]; exact h⟩

theorem ae_Filter_next_drain :
    ∀ (l : List (OGT × ArcTrie)) (c : OGT) (o : Option (OGT × ArcTrie))
      (l' : List (OGT × ArcTrie)),
      AeFilterNext ({ iter := { entries := l }, pred := c } : FilterT) =
          Result.ok (o, { iter := { entries := l' }, pred := c }) →
      (o = none ∧ (∀ x ∈ l, sat x.1 c = Result.ok false) ∧ l' = []) ∨
      (∃ pre y post, l = pre ++ y :: post ∧ o = some y ∧ l' = post ∧
        sat y.1 c = Result.ok true ∧ ∀ z ∈ pre, sat z.1 c = Result.ok false) := by
  intro l
  induction l with
  | nil =>
    intro c o l' h
    rw [ae_Filter_next_nil] at h
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, hst⟩ := h
    have hl' : l' = [] := by
      have := congrArg (fun s : FilterT => s.iter.entries) hst
      simpa using this.symm
    subst hl'
    exact Or.inl ⟨rfl, by simp, rfl⟩
  | cons x rest ih =>
    intro c o l' h
    rcases x with ⟨k, a⟩
    rcases sat_total k c with ⟨b, hb⟩
    cases b with
    | true =>
      rw [ae_Filter_next_true c k a rest hb] at h
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨ho, hst⟩ := h
      have hl'v : l' = rest := by
        have hk := congrArg (fun s : FilterT => s.iter.entries) hst
        simpa using hk.symm
      refine Or.inr ⟨[], (k, a), rest, by simp, ho.symm, ?_, hb, by simp⟩
      rw [hl'v]
    | false =>
      rw [ae_Filter_next_false c k a rest hb] at h
      rcases ih c o l' h with ⟨h1, h2, h3⟩ | ⟨pre, y, post, hl, ho, hl', hy, hpre⟩
      · exact Or.inl ⟨h1, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hb
          · exact h2 z hz, h3⟩
      · exact Or.inr ⟨(k, a) :: pre, y, post, by rw [hl]; simp, ho, hl', hy,
          fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hb
            · exact hpre z hz⟩

noncomputable def aeKeep (c : OGT) (p : OGT × ArcTrie) : Bool :=
  decide (sat p.1 c = Result.ok true)

theorem ae_Map_next_none (c : OGT) (l : List (OGT × ArcTrie)) (l' : List (OGT × ArcTrie))
    (hf : AeFilterNext ({ iter := { entries := l }, pred := c } : FilterT) =
      Result.ok (none, { iter := { entries := l' }, pred := c })) :
    AeMapIteratorInst.next
        ({ iter := { iter := { entries := l }, pred := c }, f := () } : MapT) =
      Result.ok (none, ({ iter := { iter := { entries := l' }, pred := c }, f := () } : MapT)) := by
  change core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      AeFilterInst AeMapClosureInst
      ({ iter := { iter := { entries := l }, pred := c }, f := () } : MapT) = _
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  dsimp only
  simp only [AeFilterNext] at hf
  rw [hf]
  simp

theorem ae_Map_next_some (c : OGT) (k : OGT) (a : ArcTrie)
    (l l' : List (OGT × ArcTrie)) (x : OGT × ArcTrie)
    (hf : AeFilterNext ({ iter := { entries := l }, pred := c } : FilterT) =
      Result.ok (some x, { iter := { entries := l' }, pred := c })) :
    AeMapIteratorInst.next
        ({ iter := { iter := { entries := l }, pred := c }, f := () } : MapT) =
      Result.ok (some x.2,
        ({ iter := { iter := { entries := l' }, pred := c }, f := () } : MapT)) := by
  change core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      AeFilterInst AeMapClosureInst
      ({ iter := { iter := { entries := l }, pred := c }, f := () } : MapT) = _
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  dsimp only
  simp only [AeFilterNext] at hf
  rw [hf]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
  have hcall := ae_map_call_mut x
  simp only [AeMapClosureInst] at hcall
  rw [hcall]
  simp

theorem iterToList_ae_map_filter (c : OGT) :
    ∀ (n : Nat) (l : List (OGT × ArcTrie)), l.length ≤ n →
      ∀ (it : MapIter), it.entries = l →
        ∀ acc : List ArcTrie,
          alloc.vec.FromIteratorVec.iterToList AeMapIteratorInst
              ({ iter := { iter := it, pred := c }, f := () } : MapT) acc
            = Result.ok (acc.reverse ++
                (l.filter (fun p => decide (sat p.1 c = Result.ok true))).map Prod.snd) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hlen it hit acc
    cases l with
    | nil =>
      have hit' : it = { entries := [] } := by cases it; simp_all
      subst hit'
      have hnil := ae_Filter_next_nil c
      have hmap := ae_Map_next_none c [] [] hnil
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hmap]
      simp
    | cons x rest =>
      obtain ⟨k, a⟩ := x
      have hit' : it = { entries := (k, a) :: rest } := by cases it; simp_all
      subst hit'
      obtain ⟨o, l', hf⟩ := ae_Filter_next_exists ((k, a) :: rest) c
      rcases ae_Filter_next_drain ((k, a) :: rest) c o l' hf with
        ⟨ho, hfalse, hl'⟩ | ⟨pre, y, post, hl, ho, hl', hy, hpre⟩
      · rw [ho] at hf
        have hmap := ae_Map_next_none c ((k, a) :: rest) l' hf
        rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hmap]
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        have hnil : (((k, a) :: rest).filter
            (fun p => decide (sat p.1 c = Result.ok true))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro z hz
          have := hfalse z hz
          simp [this]
        rw [hnil]
        simp
      · rw [ho] at hf
        rw [hl'] at hf
        have hmap := ae_Map_next_some c k a ((k, a) :: rest) post y hf
        rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hmap]
        simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]
        have hl_len := congrArg List.length hl
        simp only [List.length_cons, List.length_append] at hl_len
        simp only [List.length_cons] at hlen
        have hpost_lt : post.length < n := by omega
        have hrec := ih post.length hpost_lt post (le_refl _)
          { entries := post } rfl (y.2 :: acc)
        rw [hrec]
        have hpre_nil : pre.filter (fun p => decide (sat p.1 c = Result.ok true)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro z hz
          have := hpre z hz
          simp [this]
        rw [hl, List.filter_append, hpre_nil, List.nil_append, List.filter_cons]
        have hydec : decide (sat y.1 c = Result.ok true) = true := by simp [hy]
        rw [if_pos hydec]
        simp [List.map_cons, List.reverse_cons, List.append_assoc]

theorem ae_collect_val (c : OGT) (l : List (OGT × ArcTrie)) (it : MapIter)
    (hit : it.entries = l) (v : alloc.vec.Vec ArcTrie)
    (h : core.iter.traits.iterator.Iterator.collect.default AeMapIteratorInst
        (core.iter.traits.collect.FromIteratorVec ArcTrie)
        ({ iter := { iter := it, pred := c }, f := () } : MapT) = Result.ok v) :
    v.val = (l.filter (fun p => decide (sat p.1 c = Result.ok true))).map Prod.snd := by
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Aeneas.Std.bind_ok] at h
  rw [iterToList_ae_map_filter c l.length l (le_refl _) it hit []] at h
  simp only [List.reverse_nil, List.nil_append, Aeneas.Std.bind_ok] at h
  by_cases hb : ((l.filter (fun p => decide (sat p.1 c = Result.ok true))).map Prod.snd).length
      ≤ Std.Usize.max
  · rw [dif_pos hb] at h
    have hv := Result.ok_injective h
    subst v
    exact alloc.vec.Vec.from_val _ _
  · rw [dif_neg hb] at h
    simp at h


theorem btreeSet_from_singleton_i64 (o : Std.I64) :
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreConvertFromArray.from
        core.cmp.OrdI64 (Array.make 1#usize [o]) = Result.ok { elems := [o] } := by
  simp [alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreConvertFromArray.from,
    Array.make_val]

def AdvanceLoopBody
    (loop : MapIter → Std.I64 → Trie → Result (core.result.Result Trie TrieError))
    (iter : MapIter) (source_offset : Std.I64) (next_exclusions : Trie) :
    Result (core.result.Result Trie TrieError) := do
  let (o, iter1) ←
    indexmap.map.iter.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next iter
  match o with
  | none =>
    let offsets ←
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreConvertFromArray.from
        core.cmp.OrdI64 (Array.make 1#usize [ source_offset ])
    let o1 ←
      automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
        next_exclusions offsets
    match o1 with
    | none => Result.ok (core.result.Result.Ok next_exclusions)
    | some trie => Result.ok (core.result.Result.Ok trie)
  | some p =>
    let (offset_group, adjacent_exclusions) := p
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqI64
        offset_group.offset (some source_offset)
    if b
    then loop iter1 source_offset next_exclusions
    else
      let (r, next_exclusions1) ←
        automata.multi_tape_product_trie.MultiTapeProductTrie.insert
          next_exclusions offset_group adjacent_exclusions
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        loop iter1 source_offset next_exclusions1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Trie (core.convert.FromSame TrieError) residual

theorem advance_loop0_body (iter : MapIter) (source : Std.I64) (cur : Trie) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop0
      iter source cur = AdvanceLoopBody
        automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop0
        iter source cur := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop0.eq_1]
  rfl

theorem advance_loop1_body (iter : MapIter) (source : Std.I64) (cur : Trie) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop1
      iter source cur = AdvanceLoopBody
        automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop1
        iter source cur := by
  rw [automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop1.eq_1]
  rfl

theorem advance_loop_spec
    (loop : MapIter → Std.I64 → Trie → Result (core.result.Result Trie TrieError))
    (heq : ∀ iter source cur, loop iter source cur = AdvanceLoopBody loop iter source cur) :
    ∀ (l : List (OGT × ArcTrie)) (iter : MapIter) (source : Std.I64) (start : Trie),
      iter.entries = l →
      AllKU start →
      (∀ p ∈ iter.entries, AllKU p.2.val) →
      ∀ (P : List OGT) (q : MTP),
        (∀ g ∈ P, g.offset ≠ some source) →
        ReachEq start P q →
        ∀ newt, loop iter source start = Result.ok (core.result.Result.Ok newt) →
          AllKU newt ∧ ReachEq newt P q := by
  intro l
  induction l with
  | nil =>
    intro iter source start hit hstartKU hiterKU P q hav hreach newt hres
    rw [heq] at hres
    unfold AdvanceLoopBody at hres
    rw [TrieOpsSpecs.mapIter_next_nil iter hit] at hres
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨offsets, hoffs, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    obtain ⟨o1, hwn, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    rw [btreeSet_from_singleton_i64 source] at hoffs
    have hoffsEq := (Result.ok_injective hoffs).symm
    subst hoffsEq
    have havS : ∀ g ∈ P, GroupAvoids { elems := [source] } g := by
      intro g hg hst
      rcases hst with ⟨v, hv, hmem⟩
      simp at hmem
      subst hmem
      exact hav g hg hv
    cases o1 with
    | none =>
      simp at hres
      have hst : start = newt := hres
      rw [← hst]
      exact ⟨hstartKU, hreach⟩
    | some trie =>
      simp at hres
      have hst : trie = newt := hres
      have hKU : AllKU trie := without_nested_ku start { elems := [source] } trie hwn hstartKU
      have hreach' : ReachEq trie P q :=
        TrieOpsSpecs.without_nested_reach_ok start { elems := [source] } trie hwn
          AllKU (fun t ht => allKU_iff.mp ht) hstartKU P q havS hreach
      rw [← hst]
      exact ⟨hKU, hreach'⟩
  | cons x rest ih =>
    intro iter source start hit hstartKU hiterKU P q hav hreach newt hres
    rcases x with ⟨offset_group, adjacent_exclusions⟩
    have hit' : iter = { entries := (offset_group, adjacent_exclusions) :: rest } := by
      cases iter; simp_all
    subst hit'
    rw [heq] at hres
    unfold AdvanceLoopBody at hres
    rw [TrieOpsSpecs.mapIter_next_cons
      { entries := (offset_group, adjacent_exclusions) :: rest }
      (offset_group, adjacent_exclusions) rest rfl] at hres
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨b, hb, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hcurKU : AllKU adjacent_exclusions.val :=
      hiterKU (offset_group, adjacent_exclusions) List.mem_cons_self
    have hrestKU : ∀ p ∈ ({ entries := rest } : MapIter).entries, AllKU p.2.val := by
      intro p hp; exact hiterKU p (List.mem_cons_of_mem _ hp)
    cases b with
    | true =>
      exact ih { entries := rest } source start rfl hstartKU hrestKU P q hav hreach newt hres
    | false =>
      obtain ⟨insRes, hins, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
      rcases insRes with ⟨r, next1⟩
      cases r with
      | Ok u =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hres
        have hins' : automata.multi_tape_product_trie.MultiTapeProductTrie.insert
            start offset_group adjacent_exclusions
            = Result.ok (core.result.Result.Ok (), next1) := by
          simpa using hins
        have hreach1 := TrieOpsSpecs.insert_reach_ok start offset_group
          adjacent_exclusions next1 hins' P q hreach
        have hKU1 := insert_ku_ok start offset_group adjacent_exclusions next1 hins'
          hstartKU hcurKU
        exact ih { entries := rest } source next1 rfl hKU1 hrestKU P q hav hreach1 newt hres
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hres

theorem advance_exclusions_reach_ok
    (self : Trie) (og : OGT) (newt : Trie)
    (hres : automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions
      self og = Result.ok (core.result.Result.Ok newt))
    (hselfKU : AllKU self)
    (hnoend : self.end_products.elems = [])
    (o : Std.I64) (ho : og.offset = some o)
    (P : List OGT) (q : MTP)
    (havoid : ∀ g ∈ P, g.offset ≠ some o)
    (hreach : ReachEq self (og :: P) q) :
    AllKU newt ∧ ReachEq newt P q := by
  cases hreach with
  | here hm =>
    rw [hnoend] at hm
    exact absurd hm AutomataBuilder.LoadProductsContentsSpecs.memEq_nil
  | next hmem hsat hrec =>
    rename_i k a
    have hkoff : k.offset = og.offset := TrieOpsSpecs.sat_true_offset_eq hsat
    have hkoffO : k.offset = some o := by rw [hkoff, ho]
    have hselfNG := allKU_ng.mp hselfKU
    have hkeep : decide (sat k og = Result.ok true) = true := by simp [hsat]
    unfold automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions at hres
    simp only [ho, core.option.Option.expect, Result.ofOption, Aeneas.Std.bind_ok] at hres
    obtain ⟨it, hit0, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hit : it = { entries := self.next_groups.entries } := by
      have := (Result.ok_injective hit0).symm
      simpa [indexmap.map.IndexMap.iter] using this
    obtain ⟨f, hf0, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hf : f = { iter := it, pred := og } := by
      have := (Result.ok_injective hf0).symm
      simpa [core.iter.traits.iterator.Iterator.filter.default] using this
    obtain ⟨m, hm0, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hm : m = { iter := f, f := () } := by
      have := (Result.ok_injective hm0).symm
      simpa [core.iter.traits.iterator.Iterator.map.default] using this
    subst f
    subst m
    obtain ⟨me, hme, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hmeVal : me.val =
        (self.next_groups.entries.filter
          (fun p => decide (sat p.1 og = Result.ok true))).map Prod.snd := by
      apply ae_collect_val og self.next_groups.entries it
      · rw [hit]
      · exact hme
    have haMem : a ∈ me.val := by
      rw [hmeVal]
      apply List.mem_map.mpr
      refine ⟨(k, a), ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨hmem, hkeep⟩
    have hne : me.val ≠ [] := by
      intro hnil; rw [hnil] at haMem; simp at haMem
    obtain ⟨b, hb, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hbval : b = me.val.isEmpty := by
      have := Result.ok_injective hb
      simpa using this.symm
    have hbf : b = false := by
      rw [hbval]
      cases hv : me.val with
      | nil => exact absurd hv hne
      | cons _ _ => rfl
    simp only [hbf, Bool.false_eq_true, ite_false] at hres
    obtain ⟨r, hmerge, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    obtain ⟨cf, hcf, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hres
    | Ok val =>
      have hcf' : cf = core.ops.control_flow.ControlFlow.Continue val :=
        (Result.ok_injective hcf).symm
      subst cf
      simp only [Aeneas.Std.bind_ok] at hres
      have hmerge' : automata.multi_tape_product_trie.MultiTapeProductTrie.merge
          (alloc.vec.Vec.deref me) = Result.ok (core.result.Result.Ok val) := by
        simpa using hmerge
      have hame : a ∈ (alloc.vec.Vec.deref me).val := by
        simpa [alloc.vec.Vec.deref, Slice.from_val] using haMem
      have hreachVal : ReachEq val P q :=
        TrieOpsSpecs.merge_reach hmerge' a hame P q hrec
      have hallKU : ∀ arc ∈ (alloc.vec.Vec.deref me).val, AllKU arc.val := by
        intro arc harc
        have harcMe : arc ∈ me.val := by
          simpa [alloc.vec.Vec.deref, Slice.from_val] using harc
        rw [hmeVal] at harcMe
        obtain ⟨p, hp, hps⟩ := List.mem_map.mp harcMe
        rw [List.mem_filter] at hp
        have : arc = p.2 := hps.symm
        subst this
        exact hselfNG.2 p hp.1
      have hvalKU : AllKU val :=
        merge_ku hmerge' (by
          intro arc harc
          exact hallKU arc (by simpa [alloc.vec.Vec.deref, Slice.from_val] using harc))
      have hiterKU : ∀ p ∈ ({ entries := self.next_groups.entries } : MapIter).entries,
          AllKU p.2.val := fun p hp => hselfNG.2 p hp
      rw [hit] at hres
      have hloop := advance_loop_spec
        automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop1
        advance_loop1_body
        self.next_groups.entries { entries := self.next_groups.entries } o val rfl
        hvalKU hiterKU P q havoid hreachVal newt hres
      exact hloop

end

end AutomataBuilder.AdvanceExclusionsSpecs
