/-
**Offset hygiene of the exclusion trie along a pushed path** — part of ledger step (3).

The same-writes pass consumes the offsets of its pushed groups: `advance_exclusions` removes the
source offset from every nested level (`_without_nested_offsets`).  `NoOffsets S t` records that no
key anywhere in `t` carries an offset from `S`; it is preserved by `union`, `insert`, `merge`,
`_without_nested_offsets` and `advance_exclusions`, and `get_next_offsets` only yields offsets of
keys already present.  Consequently the offsets along any path pushed by
`_build_product_same_writes` are pairwise distinct; this is packaged as `root_offsetTrace`.
-/
import AutomataBuilder.AdvanceExclusionsSpecs
import AutomataBuilder.ExclusionTrieAllKUSpecs
import AutomataBuilder.ClassDisjointSpecs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std automata_builder

namespace AutomataBuilder.ClassDisjointOffsetSpecs

noncomputable section

attribute [local instance] Classical.propDecidable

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
abbrev MapIter := indexmap.map.iter.Iter OGT ArcTrie
abbrev IterMutT := indexmap.map.iter.IterMut OGT ArcTrie
abbrev SetI64 := alloc.collections.btree.set.BTreeSet Std.I64 alloc.alloc.Global

open AutomataBuilder.TrieOpsSpecs
  (KeyEq keyEq_iff keyEq_symm keyEq_trans lookupKV keyEqB indexmap_insert_ogt indexmap_get_ogt
   insertEq_keyEqB_spec lookupKV_eq_none_iff lookupKV_eq_some_iff keysUniq_congr_keys)
open AutomataBuilder.LoadProductsContentsSpecs (MemEq sat)
open AutomataBuilder.InsertProductReachSpecs (ReachEq)

/-! ## §1 The offset-avoidance invariant -/

/-- A group's offset is not in the forbidden list `S`. -/
def KeyAvoids (S : List Std.I64) (g : OGT) : Prop :=
  ∀ o : Std.I64, g.offset = some o → o ∉ S

/-- No key at any depth of the trie has an offset in `S`. -/
inductive NoOffsets (S : List Std.I64) : Trie → Prop where
  | mk (t : Trie) (hkeys : ∀ p ∈ t.next_groups.entries, KeyAvoids S p.1)
      (hchild : ∀ p ∈ t.next_groups.entries, NoOffsets S p.2.val) : NoOffsets S t

def NGAvoids (S : List Std.I64) (ng : NextGroups) : Prop :=
  (∀ p ∈ ng.entries, KeyAvoids S p.1) ∧
  ∀ p ∈ ng.entries, NoOffsets S p.2.val

theorem noOffsets_iff {S : List Std.I64} {t : Trie} :
    NoOffsets S t ↔ NGAvoids S t.next_groups := by
  constructor
  · intro h; cases h with | mk _ hk hc => exact ⟨hk, hc⟩
  · intro ⟨hk, hc⟩; exact NoOffsets.mk t hk hc

theorem noOffsets_mk_iff (o : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (S : List Std.I64) :
    NoOffsets S (⟨o, ep, ng⟩ : Trie) ↔ NGAvoids S ng := by
  rw [noOffsets_iff]; rfl

theorem ngAvoids_append {S : List Std.I64} {ng : NextGroups} {k : OGT} {v : ArcTrie}
    (hng : NGAvoids S ng) (hk : KeyAvoids S k) (hv : NoOffsets S v.val) :
    NGAvoids S { entries := ng.entries ++ [(k, v)] } := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hng.1 p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact hk
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hng.2 p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact hv

theorem ngAvoids_replace {S : List Std.I64} {ng : NextGroups} {pre post : List (OGT × ArcTrie)}
    {p0 q : OGT × ArcTrie}
    (hng : NGAvoids S ng) (hng_eq : ng.entries = pre ++ p0 :: post)
    (hqkey : q.1 = p0.1) (hqkeyAvoid : KeyAvoids S q.1) (hqchild : NoOffsets S q.2.val) :
    NGAvoids S { entries := pre ++ q :: post } := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hng.1 x (by rw [hng_eq]; exact List.mem_append_left _ hx)
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hqkeyAvoid
      · exact hng.1 x (by rw [hng_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hng.2 x (by rw [hng_eq]; exact List.mem_append_left _ hx)
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hqchild
      · exact hng.2 x (by rw [hng_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))

theorem keyAvoids_of_keyEq {S : List Std.I64} {a b : OGT}
    (hav : KeyAvoids S a) (hke : KeyEq a b) : KeyAvoids S b := by
  intro o ho
  apply hav o
  rcases (keyEq_iff a b).mp hke with ⟨-, hoff⟩
  rw [ho] at hoff
  exact hoff

theorem noOffsets_append {S1 S2 : List Std.I64} {t : Trie}
    (h1 : NoOffsets S1 t) (h2 : NoOffsets S2 t) : NoOffsets (S1 ++ S2) t := by
  induction h1 with
  | mk t hk1 hc1 ih =>
    cases h2 with | mk _ hk2 hc2 =>
    refine NoOffsets.mk t ?_ ?_
    · intro p hp o ho
      rw [List.mem_append]
      rintro (hm | hm)
      · exact hk1 p hp o ho hm
      · exact hk2 p hp o ho hm
    · intro p hp
      exact ih p hp (hc2 p hp)

theorem keyAvoids_mono {S1 S2 : List Std.I64} (hsub : ∀ x ∈ S1, x ∈ S2) {g : OGT}
    (h : KeyAvoids S2 g) : KeyAvoids S1 g :=
  fun o ho hm => h o ho (hsub o hm)

theorem noOffsets_mono {S1 S2 : List Std.I64} (hsub : ∀ x ∈ S1, x ∈ S2) :
    ∀ {t : Trie}, NoOffsets S2 t → NoOffsets S1 t
  | _, NoOffsets.mk t hk hc => by
      refine NoOffsets.mk t (fun p hp => keyAvoids_mono hsub (hk p hp)) ?_
      intro p hp
      exact noOffsets_mono hsub (hc p hp)

theorem noOffsets_single_of_mono {o : Std.I64} {S : List Std.I64} {t : Trie}
    (h : NoOffsets (o :: S) t) : NoOffsets [o] t :=
  noOffsets_mono (fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact List.mem_cons_self ..) h

theorem noOffsets_drop_cons {o : Std.I64} {S : List Std.I64} {t : Trie}
    (h : NoOffsets (o :: S) t) : NoOffsets S t :=
  noOffsets_mono (fun x hx => List.mem_cons_of_mem _ hx) h

theorem noOffsets_singleton_keyAvoid {o : Std.I64} {t : Trie}
    (h : NoOffsets [o] t) {p : OGT × ArcTrie} (hp : p ∈ t.next_groups.entries) :
    p.1.offset ≠ some o := by
  cases h with | mk _ hk _ =>
  intro heq
  exact hk p hp o heq List.mem_cons_self


/-! ## §2 `union` preserves `NoOffsets` -/

def MapPostNo (S : List Std.I64) (iter : MapIter) (ng : NextGroups)
    (res : core.result.Result Trie TrieError) : Prop :=
  ∀ r, res = core.result.Result.Ok r →
    (∀ p ∈ iter.entries, KeyAvoids S p.1 ∧ NoOffsets S p.2.val) →
    NGAvoids S ng →
    NoOffsets S r

theorem union_map_step_no (S : List Std.I64) {A : Type _} (toOpt : A → Option Std.I64)
    (rec : TrieOpsSpecs.MapLoopFn A) (union : Trie → Trie → Result (core.result.Result Trie TrieError))
    (hrec : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      rec iter off ep ng = Result.ok res → MapPostNo S iter ng res)
    (hunion : ∀ (t u r : Trie),
      union t u = Result.ok (core.result.Result.Ok r) → NoOffsets S t → NoOffsets S u →
        NoOffsets S r) :
    ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      TrieOpsSpecs.UnionMapBody toOpt union rec iter off ep ng = Result.ok res →
      MapPostNo S iter ng res := by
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
      exact (noOffsets_mk_iff (toOpt off) ep ng S).mpr hng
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
      have hhead := hiter (group, other_trie) List.mem_cons_self
      have hrest : ∀ q ∈ rest, KeyAvoids S q.1 ∧ NoOffsets S q.2.val :=
        fun q hq => hiter q (List.mem_cons_of_mem _ hq)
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
          TrieOpsSpecs.indexmap_get_ogt_none hget
        have hins' : ng1.entries =
            (AutomataBuilder.IndexMapSpecs.insertEq keyEqB group other_trie ng.entries).2 := by
          rw [hmerged', hogt'] at hins
          rw [indexmap_insert_ogt] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, hng⟩ := hins
          rw [← hng]
        rcases insertEq_keyEqB_spec ng.entries group other_trie with
          ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk0, hlook, hi⟩
        · have hngappend : ng1.entries = ng.entries ++ [(group, other_trie)] := by
            rw [hins', hi]
          have hng1 : NGAvoids S ng1 := by
            rw [show ng1 = { entries := ng.entries ++ [(group, other_trie)] } from
              TrieOpsSpecs.nextGroups_ext hngappend]
            exact ngAvoids_append hng hhead.1
              (by simpa [hmerged'] using hhead.2)
          have hrecEq : rec { entries := rest } off ep ng1
              = Result.ok (core.result.Result.Ok r) := by
            simpa [hmerged', hogt'] using h
          exact hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
            r rfl hrest hng1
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
          obtain ⟨p0, hlook, hk0, hp0_val⟩ := TrieOpsSpecs.indexmap_get_ogt_some hget
          have hp0mem : p0 ∈ ng.entries := by
            obtain ⟨pre, post, hl, _, _⟩ :=
              (lookupKV_eq_some_iff group ng.entries p0).mp hlook
            rw [hl]; simp
          have hp0av := hng.1 p0 hp0mem
          have hexistingNo : NoOffsets S existing.val := by
            have hh := hng.2 p0 hp0mem
            rw [hp0_val] at hh
            exact hh
          rcases insertEq_keyEqB_spec ng.entries group merged with
            ⟨hn, _⟩ | ⟨pre, p0', post, hl', hpre, hk0', hlook', hi'⟩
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
            have hvalNo : NoOffsets S val := hunion existing.val other_trie.val val hun0
              hexistingNo (by simpa [hmtpt1'] using hhead.2)
            have hmergedNo : NoOffsets S merged.val := by
              rw [hmerged_val]; exact hvalNo
            have hng1 : NGAvoids S ng1 := by
              rw [show ng1 = { entries := pre ++ (p0.1, merged) :: post } from
                TrieOpsSpecs.nextGroups_ext hng1_eq]
              exact ngAvoids_replace hng hl' rfl hp0av hmergedNo
            have hrecEq : rec { entries := rest } off ep ng1
                = Result.ok (core.result.Result.Ok r) := by simpa using h
            exact hrec { entries := rest } off ep ng1 (core.result.Result.Ok r) hrecEq
              r rfl hrest hng1

theorem union_branch_no (S : List Std.I64) {A : Type _}
    (endLoop : TrieOpsSpecs.SetIter → IndexSetMTP → Result IndexSetMTP)
    (mLoop : TrieOpsSpecs.MapLoopFn A) (self other : Trie) (off : A) (r : Trie)
    (h : TrieOpsSpecs.UnionBranch endLoop mLoop self other off
      = Result.ok (core.result.Result.Ok r))
    (hMap : ∀ (iter : MapIter) (off : A) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      mLoop iter off ep ng = Result.ok res → MapPostNo S iter ng res)
    (hself : NoOffsets S self) (hother : NoOffsets S other) : NoOffsets S r := by
  unfold TrieOpsSpecs.UnionBranch at h
  obtain ⟨ep0, hEp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hEp' : ep0 = self.end_products := by
    rw [TrieOpsSpecs.indexSet_clone_id] at hEp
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
    rw [TrieOpsSpecs.indexMap_clone_id] at hNg
    exact (Result.ok_injective hNg).symm
  obtain ⟨iter1, hIter1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hIter1' : iter1 = { entries := other.next_groups.entries } := by
    have := (Result.ok_injective hIter1).symm
    simpa [indexmap.map.IndexMap.iter] using this
  have hloopEq : mLoop { entries := other.next_groups.entries } off ep1 self.next_groups
      = Result.ok (core.result.Result.Ok r) := by
    rw [← hIter1', ← hNg']; exact h
  have hselfNG := noOffsets_iff.mp hself
  have hotherNG := noOffsets_iff.mp hother
  exact hMap { entries := other.next_groups.entries } off ep1 self.next_groups
    (core.result.Result.Ok r) hloopEq r rfl
    (fun p hp => ⟨hotherNG.1 p hp, hotherNG.2 p hp⟩) hselfNG

theorem union_body_step_no (S : List Std.I64)
    (loop1 : TrieOpsSpecs.MapLoopFn (Option Std.I64))
    (loop5 loop3 : TrieOpsSpecs.MapLoopFn Std.I64)
    (h1 : ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop1 iter off ep ng = Result.ok res → MapPostNo S iter ng res)
    (h5 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop5 iter off ep ng = Result.ok res → MapPostNo S iter ng res)
    (h3 : ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
      (res : core.result.Result Trie TrieError),
      loop3 iter off ep ng = Result.ok res → MapPostNo S iter ng res) :
    ∀ (self other : Trie) (v : core.result.Result Trie TrieError),
      TrieOpsSpecs.UnionFullBody loop1 loop5 loop3 self other = Result.ok v →
      ∀ r, v = core.result.Result.Ok r → NoOffsets S self → NoOffsets S other →
        NoOffsets S r := by
  intro self other v h r hv hself hother
  have h' : TrieOpsSpecs.UnionFullBody loop1 loop5 loop3 self other
      = Result.ok (core.result.Result.Ok r) := by rw [hv] at h; exact h
  unfold TrieOpsSpecs.UnionFullBody at h'
  cases hso : self.offset with
  | none =>
    simp only [hso] at h'
    exact union_branch_no S _ loop1 self other other.offset r h' h1 hself hother
  | some left =>
    simp only [hso] at h'
    cases hoo : other.offset with
    | none =>
      simp only [hoo] at h'
      exact union_branch_no S _ loop3 self other left r h' h3 hself hother
    | some right =>
      simp only [hoo] at h'
      by_cases hne : (left != right) = true
      · simp only [if_pos hne] at h'
        have hEq := Result.ok_injective h'
        cases hEq
      · simp only [if_neg hne] at h'
        exact union_branch_no S _ loop5 self other left r h' h5 hself hother

def MotiveLoopNO1 (S : List Std.I64) (fn : TrieOpsSpecs.MapLoopFn (Option Std.I64)) : Prop :=
  ∀ (iter : MapIter) (off : Option Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → MapPostNo S iter ng res

def MotiveLoopNOI (S : List Std.I64) (fn : TrieOpsSpecs.MapLoopFn Std.I64) : Prop :=
  ∀ (iter : MapIter) (off : Std.I64) (ep : IndexSetMTP) (ng : NextGroups)
    (res : core.result.Result Trie TrieError),
    fn iter off ep ng = Result.ok res → MapPostNo S iter ng res

def MotiveUnionNO (S : List Std.I64)
    (fn : Trie → Trie → Result (core.result.Result Trie TrieError)) : Prop :=
  ∀ (t u : Trie) (v : core.result.Result Trie TrieError),
    fn t u = Result.ok v → ∀ (r : Trie), v = core.result.Result.Ok r →
      NoOffsets S t → NoOffsets S u → NoOffsets S r

theorem admissible_motive_loopNO1 (S : List Std.I64) : Lean.Order.admissible (MotiveLoopNO1 S) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => MapPostNo S iter ng res)

theorem admissible_motive_loopNOI (S : List Std.I64) : Lean.Order.admissible (MotiveLoopNOI S) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun iter off ep ng res => MapPostNo S iter ng res)

theorem admissible_motive_unionNO (S : List Std.I64) : Lean.Order.admissible (MotiveUnionNO S) := by
  apply Lean.Order.admissible_pi
  intro t
  apply Lean.Order.admissible_pi
  intro u
  refine Lean.Order.admissible_apply (P := fun (_ : Trie)
    (g : Trie → Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), g u = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r → NoOffsets S t → NoOffsets S u → NoOffsets S r) t ?_
  refine Lean.Order.admissible_apply (P := fun (_ : Trie)
    (h : Result (core.result.Result Trie TrieError)) =>
    ∀ (v : core.result.Result Trie TrieError), h = Result.ok v → ∀ (r : Trie),
      v = core.result.Result.Ok r → NoOffsets S t → NoOffsets S u → NoOffsets S r) u ?_
  exact TrieOpsSpecs.admissible_ok_const (fun v => ∀ (r : Trie),
    v = core.result.Result.Ok r → NoOffsets S t → NoOffsets S u → NoOffsets S r)

theorem motiveUnionNO_to_post (S : List Std.I64)
    {fn : Trie → Trie → Result (core.result.Result Trie TrieError)}
    (h : MotiveUnionNO S fn) :
    ∀ (t u r : Trie), fn t u = Result.ok (core.result.Result.Ok r) →
      NoOffsets S t → NoOffsets S u → NoOffsets S r := by
  intro t u r hr; exact h t u (core.result.Result.Ok r) hr r rfl

theorem union_no_motive (S : List Std.I64) :
    MotiveUnionNO S automata.multi_tape_product_trie.MultiTapeProductTrie.union :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.union.fixpoint_induct
    (MotiveLoopNO1 S) (MotiveUnionNO S) (MotiveLoopNOI S) (MotiveLoopNOI S)
    (admissible_motive_loopNO1 S) (admissible_motive_unionNO S)
    (admissible_motive_loopNOI S) (admissible_motive_loopNOI S)
    (fun loop1 union h1 h2 =>
      union_map_step_no S (A := Option Std.I64) id loop1 union h1
        (motiveUnionNO_to_post S h2))
    (fun loop1 loop5 loop3 h1 h5 h3 => union_body_step_no S loop1 loop5 loop3 h1 h5 h3)
    (fun union loop5 h2 h5 =>
      union_map_step_no S (A := Std.I64) some loop5 union h5
        (motiveUnionNO_to_post S h2))
    (fun union loop3 h2 h3 =>
      union_map_step_no S (A := Std.I64) some loop3 union h3
        (motiveUnionNO_to_post S h2))

theorem union_no {S : List Std.I64} {t u r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.union t u
      = Result.ok (core.result.Result.Ok r))
    (ht : NoOffsets S t) (hu : NoOffsets S u) : NoOffsets S r :=
  union_no_motive S t u (core.result.Result.Ok r) h r rfl ht hu


/-! ## §3 `insert` preserves `NoOffsets` -/

def EntryNo (S : List Std.I64) (p : OGT × ArcTrie) : Prop :=
  KeyAvoids S p.1 ∧ NoOffsets S p.2.val

theorem insert_loop_no_spec (S : List Std.I64) :
    ∀ (l : List (OGT × ArcTrie)) (pre : List (OGT × ArcTrie))
      (back0 : IterMutT → IterMutT) (excl : ArcTrie) (off : Option Std.I64)
      (fail fail' : Option TrieError) (im' : IterMutT) (back' : IterMutT → IterMutT),
      (∀ im, (back0 im).entries = pre ++ im.entries) →
      NoOffsets S excl.val →
      (∀ p ∈ pre, EntryNo S p) →
      (∀ p ∈ l, EntryNo S p) →
      automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
        { entries := l } back0 excl off fail = Result.ok (fail', im', back') →
      ∀ p ∈ (back' { entries := [] }).entries, EntryNo S p := by
  intro l
  induction l with
  | nil =>
    intro pre back0 excl off fail fail' im' back' hpre hexcl hpreNo hlNo h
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
    intro p hp
    apply hpreNo p
    rw [hpre { entries := [] }] at hp
    simpa using hp
  | cons p rest ih =>
    intro pre back0 excl off fail fail' im' back' hpre hexcl hpreNo hlNo h
    rw [automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop.eq_1] at h
    rw [TrieOpsSpecs.iterMut_next_cons { entries := p :: rest } p rest rfl] at h
    obtain ⟨pk, pv⟩ := p
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have hpNo : EntryNo S (pk, pv) := hlNo (pk, pv) List.mem_cons_self
    have hrestNo : ∀ q ∈ rest, EntryNo S q := by
      intro q hq; exact hlNo q (List.mem_cons_of_mem _ hq)
    have finish : ∀ (q : OGT × ArcTrie), EntryNo S q → ∀ (newFail : Option TrieError),
        automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := q :: im.entries }) excl off newFail
            = Result.ok (fail', im', back') →
        ∀ x ∈ (back' { entries := [] }).entries, EntryNo S x := by
      intro q hqNo newFail hrec
      have hpre_new : ∀ im : IterMutT,
          ((fun im => back0 { entries := q :: im.entries }) im).entries
            = (pre ++ [q]) ++ im.entries := by
        intro im
        have hh := hpre { entries := q :: im.entries }
        simpa [List.append_assoc] using hh
      have hpreNo_new : ∀ x ∈ pre ++ [q], EntryNo S x := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hpreNo x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hqNo
      exact ih (pre ++ [q]) (fun im => back0 { entries := q :: im.entries }) excl off newFail
        fail' im' back' hpre_new hexcl hpreNo_new hrestNo hrec
    cases hfail : fail with
    | some err =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_false] at h
      have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
          { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
            (some err) = Result.ok (fail', im', back') := by
        simpa using h
      exact finish (pk, pv) hpNo (some err) hrec
    | none =>
      simp only [core.option.Option.is_none, Option.isNone, hfail, if_true] at h
      obtain ⟨b1, hb1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases b1 with
      | false =>
        have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
            { entries := rest } (fun im => back0 { entries := (pk, pv) :: im.entries }) excl off
              none = Result.ok (fail', im', back') := by
          simpa using h
        exact finish (pk, pv) hpNo none hrec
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
          exact finish (pk, pv) hpNo (some e) hrec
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
          have hchildNo : NoOffsets S unionv :=
            union_no hunionEq' hpNo.2 hexcl
          have hrec : automata.multi_tape_product_trie.MultiTapeProductTrie.insert_loop
              { entries := rest } (fun im => back0 { entries := (pk, ({ val := unionv } : ArcTrie)) :: im.entries })
                excl off none = Result.ok (fail', im', back') := by
            simpa using h
          exact finish (pk, ({ val := unionv } : ArcTrie)) ⟨hpNo.1, hchildNo⟩ none hrec

theorem insert_no (S : List Std.I64) (self : Trie) (og : OGT) (excl : ArcTrie) (self' : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.insert self og excl
      = Result.ok (core.result.Result.Ok (), self'))
    (hself : NoOffsets S self) (hkey : KeyAvoids S og) (hexcl : NoOffsets S excl.val) :
    NoOffsets S self' := by
  obtain ⟨off, ep, ng⟩ := self
  have hselfng := noOffsets_iff.mp hself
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
    have htlNoBack := insert_loop_no_spec S ng.entries [] (fun im : IterMutT => im) excl
      (some offv) none failure im back hpre0 hexcl (by simp)
      (fun p hp => ⟨hselfng.1 p hp, hselfng.2 p hp⟩) hloop'
    have hbi : (back im).entries = tl := by
      have hb0 := hback im
      rw [himempty] at hb0
      simpa using hb0
    have htlNo : ∀ p ∈ tl, EntryNo S p := by
      intro p hp
      apply htlNoBack p
      have hb0 := hback { entries := [] }
      have hbm : (back { entries := [] }).entries = tl := by simpa using hb0
      rw [hbm]
      exact hp
    have hTLNo : NGAvoids S { entries := tl } := by
      exact ⟨fun p hp => (htlNo p hp).1, fun p hp => (htlNo p hp).2⟩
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
            rcases TrieOpsSpecs.insertEq_keyEqB_spec tl og excl with
              ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk, hlook2, hi⟩
            · exact hi
            · rw [hlook] at hlook2; simp at hlook2
          rw [indexmap_insert_ogt, hinsEq] at hins
          simp only [Result.ok.injEq, Prod.mk.injEq] at hins
          obtain ⟨-, him3⟩ := hins
          have hselfEq : self' = ⟨off, ep, im3⟩ := h.symm
          subst self'
          rw [← him3]
          apply (noOffsets_mk_iff off ep { entries := tl ++ [(og, excl)] } S).mpr
          exact ngAvoids_append hTLNo hkey hexcl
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
            have hp0No := htlNo p0 hp0mem
            have hunionNo : NoOffsets S unionv :=
              union_no hunionEq' hp0No.2 hexcl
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
            have htlEq : ({ entries := tl } : NextGroups).entries = pre ++ p0 :: post := htl
            exact (noOffsets_mk_iff off ep
                { entries := pre ++ (p0.1, ({ val := unionv } : ArcTrie)) :: post } S).mpr
              (ngAvoids_replace hTLNo htlEq rfl hp0No.1 hunionNo)


/-! ## §4 `merge` preserves `NoOffsets` -/

theorem merge_loop_no (S : List Std.I64) :
    ∀ (l : List ArcTrie) (it : core.slice.iter.Iter ArcTrie),
      AutomataBuilder.LoopSpecs.remaining it = l →
      ∀ (merged r : Trie),
        automata.multi_tape_product_trie.MultiTapeProductTrie.merge_loop it merged
          = Result.ok (core.result.Result.Ok r) →
        NoOffsets S merged → (∀ a ∈ l, NoOffsets S a.val) → NoOffsets S r := by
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
      have hvalNo : NoOffsets S val := union_no hunionEq' hmerged (hall a List.mem_cons_self)
      have hrem' : AutomataBuilder.LoopSpecs.remaining
          { slice := it.slice, i := it.i + 1 } = rest := by
        rw [AutomataBuilder.LoopSpecs.remaining_succ, hrem]
        rfl
      exact ih { slice := it.slice, i := it.i + 1 } hrem' val r h hvalNo
        (fun b hb => hall b (List.mem_cons_of_mem _ hb))

theorem merge_no {S : List Std.I64} {tries : Slice ArcTrie} {r : Trie}
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.merge tries
      = Result.ok (core.result.Result.Ok r))
    (hall : ∀ a ∈ tries.val, NoOffsets S a.val) : NoOffsets S r := by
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
    have hfirstNo : NoOffsets S head.val := hall head (by rw [hv]; exact List.mem_cons_self)
    have hmergedNo : NoOffsets S merged := by
      rw [hmerged, hmtpt]; exact hfirstNo
    exact merge_loop_no S rest iter hrem merged r h hmergedNo
      (fun b hb => hall b (by rw [hv]; exact List.mem_cons_of_mem _ hb))


/-! ## §5 `_without_nested_offsets` preserves `NoOffsets` -/

theorem keyAvoids_append {S1 S2 : List Std.I64} {g : OGT}
    (h1 : KeyAvoids S1 g) (h2 : KeyAvoids S2 g) : KeyAvoids (S1 ++ S2) g := by
  intro o ho hm
  rw [List.mem_append] at hm
  rcases hm with hm | hm
  · exact h1 o ho hm
  · exact h2 o ho hm

theorem ngAvoids_insert {S : List Std.I64} {ng ng1 : NextGroups} {k : OGT} {v : ArcTrie}
    {old : Option ArcTrie}
    (hins : indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng k v = Result.ok (old, ng1))
    (hng : NGAvoids S ng) (hk : KeyAvoids S k) (hv : NoOffsets S v.val) :
    NGAvoids S ng1 := by
  rw [indexmap_insert_ogt] at hins
  simp only [Result.ok.injEq, Prod.mk.injEq] at hins
  rw [← hins.2]
  rcases insertEq_keyEqB_spec ng.entries k v with ⟨hn, hi⟩ | ⟨pre, p0, post, hl, hpre, hk0, hlook, hi⟩
  · rw [hi]
    exact ngAvoids_append hng hk hv
  · rw [hi]
    have hp0mem : p0 ∈ ng.entries := by rw [hl]; simp
    have hp0avoid := hng.1 p0 hp0mem
    have hngEq : ng.entries = pre ++ p0 :: post := hl
    have hqAvoid : KeyAvoids S p0.1 := hp0avoid
    have hng' : NGAvoids S { entries := ng.entries } := hng
    refine ngAvoids_replace hng' hngEq rfl hqAvoid hv

def WNoLoopPostNo (offsets : SetI64) (S : List Std.I64)
    (iter : MapIter) (changed : Bool) (ng : NextGroups) (res : Bool × NextGroups) : Prop :=
  (∀ p ∈ iter.entries, EntryNo S p) →
  NGAvoids (offsets.elems ++ S) ng →
  NGAvoids (offsets.elems ++ S) res.2 ∧
  (changed = true → res.1 = true) ∧
  (res.1 = false → ∀ p ∈ iter.entries, EntryNo (offsets.elems ++ S) p)

def WNoLoopMotiveNo (offsets : SetI64) (S : List Std.I64)
    (fn : MapIter → Bool → NextGroups → Result (Bool × NextGroups)) : Prop :=
  ∀ iter changed ng res, fn iter changed ng = Result.ok res →
    WNoLoopPostNo offsets S iter changed ng res

def WNoMotiveNo (offsets : SetI64) (S : List Std.I64)
    (fn : Trie → Result (Option Trie)) : Prop :=
  ∀ self res, fn self = Result.ok res → NoOffsets S self →
    match res with
    | none => NoOffsets offsets.elems self
    | some newt => NoOffsets (offsets.elems ++ S) newt

theorem admissible_wloop_no (offsets : SetI64) (S : List Std.I64) :
    Lean.Order.admissible (WNoLoopMotiveNo offsets S) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok3
    (fun iter changed ng res => WNoLoopPostNo offsets S iter changed ng res)

theorem admissible_wmain_no (offsets : SetI64) (S : List Std.I64) :
    Lean.Order.admissible (WNoMotiveNo offsets S) := by
  apply Lean.Order.admissible_pi
  intro self
  refine Lean.Order.admissible_apply
    (P := fun (_ : Trie) (h : Result (Option Trie)) =>
      ∀ res, h = Result.ok res → NoOffsets S self →
        match res with
        | none => NoOffsets offsets.elems self
        | some newt => NoOffsets (offsets.elems ++ S) newt) self ?_
  exact TrieOpsSpecs.admissible_ok_const (fun res =>
    NoOffsets S self →
      match res with
      | none => NoOffsets offsets.elems self
      | some newt => NoOffsets (offsets.elems ++ S) newt)

theorem without_nested_no_motive (offsets : SetI64) (S : List Std.I64) :
    WNoMotiveNo offsets S (fun self =>
      automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
        self offsets) := by
  refine automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets.fixpoint_induct
    offsets (WNoLoopMotiveNo offsets S) (WNoMotiveNo offsets S)
    (admissible_wloop_no offsets S) (admissible_wmain_no offsets S) ?_ ?_
  · intro loop main hloop hmain iter changed ng res hres
    intro hiter hng
    simp only [] at hres
    cases hit : iter.entries with
    | nil =>
      rw [TrieOpsSpecs.mapIter_next_nil iter hit] at hres
      simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
      have hp := Result.ok_injective hres
      subst res
      refine ⟨hng, ?_, ?_⟩
      · intro hc; exact hc
      · intro hf p hp'; simp at hp'
    | cons p rest =>
      rw [TrieOpsSpecs.mapIter_next_cons iter p rest hit] at hres
      rcases p with ⟨offset_group, next_trie⟩
      simp at hres
      have hiter_rest : ∀ y ∈ rest, EntryNo S y := by
        intro y hy
        exact hiter y (by rw [hit]; exact List.mem_cons_of_mem _ hy)
      have hcurNo : EntryNo S (offset_group, next_trie) :=
        hiter (offset_group, next_trie) (by rw [hit]; exact List.mem_cons_self)
      -- `finish_keep` above is awkward for the `changed` implication; use a tailored version
      -- by case on `changed` at the outer level instead.
      have finish_keep2 : ∀ (q : OGT × ArcTrie) (changed1 : Bool) (ng1 : NextGroups)
          (old : Option ArcTrie) (hct : changed = true → changed1 = true),
          q.1 = offset_group →
          EntryNo (offsets.elems ++ S) q →
          indexmap.map.IndexMap.insert HashOGT EqOGT Hasher ng q.1 q.2
            = Result.ok (old, ng1) →
          loop { entries := rest } changed1 ng1 = Result.ok res →
          (changed1 = false → q = (offset_group, next_trie)) →
          NGAvoids (offsets.elems ++ S) res.2 ∧
          (changed = true → res.1 = true) ∧
          (res.1 = false → ∀ y ∈ (offset_group, next_trie) :: rest,
            EntryNo (offsets.elems ++ S) y) := by
        intro q changed1 ng1 old hct hqkey hqNo hins hrec hqorig
        have hng1 : NGAvoids (offsets.elems ++ S) ng1 :=
          ngAvoids_insert hins hng hqNo.1 hqNo.2
        have hpost := hloop { entries := rest } changed1 ng1 res hrec hiter_rest hng1
        obtain ⟨hresNo, hchanged, hfalse⟩ := hpost
        refine ⟨hresNo, ?_, ?_⟩
        · intro hctrue
          exact hchanged (hct hctrue)
        · intro hresFalse y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · have hqEq : q = (offset_group, next_trie) := by
              cases hcf : changed1 with
              | true => exact absurd (hchanged hcf) (by simp [hresFalse])
              | false => exact hqorig hcf
            rw [← hqEq]
            exact hqNo
          · exact hfalse hresFalse y hy
      have finish_skip : TrieOpsSpecs.OffsetStripped offsets offset_group.offset →
          loop { entries := rest } true ng = Result.ok res →
          NGAvoids (offsets.elems ++ S) res.2 ∧
          (changed = true → res.1 = true) ∧
          (res.1 = false → ∀ y ∈ (offset_group, next_trie) :: rest,
            EntryNo (offsets.elems ++ S) y) := by
        intro hst hrec
        have hpost := hloop { entries := rest } true ng res hrec hiter_rest hng
        obtain ⟨hresNo, hchanged, hfalse⟩ := hpost
        refine ⟨hresNo, ?_, ?_⟩
        · intro hct; exact hchanged rfl
        · intro hresFalse
          -- res.1=false contradicts changed1=true
          exfalso
          have ht := hchanged rfl
          rw [hresFalse] at ht
          exact Bool.noConfusion ht
      have finish_after_main : ∀ (o1 : Option Trie) (hkeyOff : KeyAvoids offsets.elems offset_group),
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
          NGAvoids (offsets.elems ++ S) res.2 ∧
          (changed = true → res.1 = true) ∧
          (res.1 = false → ∀ y ∈ (offset_group, next_trie) :: rest,
            EntryNo (offsets.elems ++ S) y) := by
        intro o1 hkeyOff hmainRec hstep
        cases o1 with
        | none =>
          simp at hstep
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, Aeneas.Std.bind_ok,
            uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          have hmainPost := hmain next_trie.val none hmainRec hcurNo.2
          have hchildNo : NoOffsets (offsets.elems ++ S) next_trie.val :=
            noOffsets_append hmainPost hcurNo.2
          have hqNo : EntryNo (offsets.elems ++ S) (offset_group, next_trie) :=
            ⟨keyAvoids_append hkeyOff hcurNo.1, hchildNo⟩
          exact finish_keep2 (offset_group, next_trie) changed ng1 old (fun h => h)
            rfl hqNo hins hrec (fun _ => rfl)
        | some new_trie =>
          simp at hstep
          have hmainPost := hmain next_trie.val (some new_trie) hmainRec hcurNo.2
          have hqNo : EntryNo (offsets.elems ++ S) (offset_group, ({ val := new_trie } : ArcTrie)) :=
            ⟨keyAvoids_append hkeyOff hcurNo.1, hmainPost⟩
          rw [AutomataBuilder.InsertProductTotalSpecs.ogt_clone_id] at hstep
          simp only [alloc.sync.Arc.new, Aeneas.Std.bind_ok, uncurry_apply_pair] at hstep
          obtain ⟨insRes, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hstep
          rcases insRes with ⟨old, ng1⟩
          simp at hrec
          exact finish_keep2 (offset_group, ({ val := new_trie } : ArcTrie)) true ng1 old
            (fun _ => rfl) rfl hqNo hins hrec (fun h => absurd h (by decide))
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
        have hkeyOff : KeyAvoids offsets.elems offset_group := by
          intro o ho
          rw [hoff] at ho
          simp at ho
        exact finish_after_main o1 hkeyOff hmainRec hres
      | some offset =>
        simp only [hoff] at hres
        obtain ⟨b, hcontains, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
        have hbiff : b = true ↔ offset ∈ offsets.elems :=
          (TrieOpsSpecs.btreeSet_contains_i64 offsets offset b).mp hcontains
        cases b with
        | true =>
          have hmem : offset ∈ offsets.elems := hbiff.mp rfl
          have hst : TrieOpsSpecs.OffsetStripped offsets offset_group.offset :=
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
          have hnotmem : offset ∉ offsets.elems := fun hm => by
            have hbtrue := hbiff.mpr hm
            simp at hbtrue
          have hkeyOff : KeyAvoids offsets.elems offset_group := by
            intro o ho hm
            rw [hoff] at ho
            have hoeq : o = offset := (Option.some.inj ho).symm
            subst hoeq
            exact hnotmem hm
          exact finish_after_main o1 hkeyOff hmainRec hres
  · intro loop hloop self res hres hself
    rcases self with ⟨self_o, self_ep, self_ng⟩
    simp only [] at hres
    simp only [indexmap.map.IndexMap.len,
      indexmap.map.IndexMapKVRandomState.with_capacity,
      indexmap.map.IndexMap.iter, Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨lres, hloopRec, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    rcases lres with ⟨changed, ng1⟩
    simp at hres
    have hselfNG := noOffsets_iff.mp hself
    have hiter : ∀ p ∈ self_ng.entries, EntryNo S p :=
      fun p hp => ⟨hselfNG.1 p hp, hselfNG.2 p hp⟩
    have hngEmpty : NGAvoids (offsets.elems ++ S) { entries := ([] : List (OGT × ArcTrie)) } :=
      ⟨fun p hp => by simp at hp, fun p hp => by simp at hp⟩
    have hpost := hloop { entries := self_ng.entries } false
      { entries := ([] : List (OGT × ArcTrie)) } (changed, ng1) hloopRec hiter hngEmpty
    obtain ⟨hng1No, -, hfalseEntries⟩ := hpost
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hres
      have hr := Result.ok_injective hres
      subst res
      have hallCombined : NoOffsets (offsets.elems ++ S)
          (⟨self_o, self_ep, self_ng⟩ : Trie) :=
        (noOffsets_mk_iff self_o self_ep self_ng (offsets.elems ++ S)).mpr
          ⟨fun p hp => (hfalseEntries rfl p hp).1, fun p hp => (hfalseEntries rfl p hp).2⟩
      exact noOffsets_mono (fun x hx => List.mem_append_left _ hx) hallCombined
    | true =>
      simp only [reduceIte] at hres
      rw [TrieOpsSpecs.indexSet_clone_id] at hres
      simp only [Aeneas.Std.bind_ok] at hres
      have hr := Result.ok_injective hres
      subst res
      exact (noOffsets_mk_iff self_o self_ep ng1
        (offsets.elems ++ S)).mpr hng1No

theorem without_nested_no {S : List Std.I64} (self : Trie) (offsets : SetI64) (newt : Trie)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
      self offsets = Result.ok (some newt))
    (hself : NoOffsets S self) : NoOffsets (offsets.elems ++ S) newt :=
  without_nested_no_motive offsets S self (some newt) h hself

theorem without_nested_unchanged_no {S : List Std.I64} (self : Trie) (offsets : SetI64)
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie._without_nested_offsets
      self offsets = Result.ok none)
    (hself : NoOffsets S self) : NoOffsets offsets.elems self :=
  without_nested_no_motive offsets S self none h hself


/-! ## §6 `advance_exclusions` preserves `NoOffsets` and strips its own offset -/

theorem advance_loop_no (S : List Std.I64)
    (loop : MapIter → Std.I64 → Trie → Result (core.result.Result Trie TrieError))
    (heq : ∀ iter source cur, loop iter source cur =
      AutomataBuilder.AdvanceExclusionsSpecs.AdvanceLoopBody loop iter source cur) :
    ∀ (l : List (OGT × ArcTrie)) (iter : MapIter) (source : Std.I64) (start : Trie),
      iter.entries = l →
      NoOffsets S start →
      (∀ p ∈ l, KeyAvoids S p.1 ∧ NoOffsets S p.2.val) →
      ∀ newt, loop iter source start = Result.ok (core.result.Result.Ok newt) →
        NoOffsets (source :: S) newt := by
  intro l
  induction l with
  | nil =>
    intro iter source start hit hstart hent newt hres
    rw [heq] at hres
    unfold AutomataBuilder.AdvanceExclusionsSpecs.AdvanceLoopBody at hres
    rw [TrieOpsSpecs.mapIter_next_nil iter hit] at hres
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨offsets, hoffs, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    obtain ⟨o1, hwn, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    rw [AutomataBuilder.AdvanceExclusionsSpecs.btreeSet_from_singleton_i64 source] at hoffs
    have hoffsEq := (Result.ok_injective hoffs).symm
    subst hoffsEq
    cases o1 with
    | none =>
      simp at hres
      have hst : start = newt := hres
      rw [← hst]
      have hs : NoOffsets ([source] : List Std.I64) start :=
        without_nested_unchanged_no (S := S) start { elems := [source] } hwn hstart
      exact noOffsets_append hs hstart
    | some trie =>
      simp at hres
      have hst : trie = newt := hres
      have hs : NoOffsets (source :: S) trie :=
        without_nested_no (S := S) start { elems := [source] } trie hwn hstart
      rw [← hst]
      exact hs
  | cons x rest ih =>
    intro iter source start hit hstart hent newt hres
    rcases x with ⟨offset_group, adjacent_exclusions⟩
    have hit' : iter = { entries := (offset_group, adjacent_exclusions) :: rest } := by
      cases iter; simp_all
    subst hit'
    rw [heq] at hres
    unfold AutomataBuilder.AdvanceExclusionsSpecs.AdvanceLoopBody at hres
    rw [TrieOpsSpecs.mapIter_next_cons
      { entries := (offset_group, adjacent_exclusions) :: rest }
      (offset_group, adjacent_exclusions) rest rfl] at hres
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at hres
    obtain ⟨b, hb, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hcur := hent (offset_group, adjacent_exclusions) List.mem_cons_self
    have hrest : ∀ p ∈ rest, KeyAvoids S p.1 ∧ NoOffsets S p.2.val :=
      fun p hp => hent p (List.mem_cons_of_mem _ hp)
    cases b with
    | true =>
      exact ih { entries := rest } source start rfl hstart hrest newt hres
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
        have hnext : NoOffsets S next1 :=
          insert_no S start offset_group adjacent_exclusions next1 hins' hstart hcur.1 hcur.2
        exact ih { entries := rest } source next1 rfl hnext hrest newt hres
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hres

theorem advance_exclusions_no {S : List Std.I64}
    (self : Trie) (og : OGT) (newt : Trie)
    (hres : automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions
      self og = Result.ok (core.result.Result.Ok newt))
    (hself : NoOffsets S self)
    (o : Std.I64) (ho : og.offset = some o) :
    NoOffsets (o :: S) newt := by
  have hselfNG := noOffsets_iff.mp hself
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
    apply AutomataBuilder.AdvanceExclusionsSpecs.ae_collect_val og
      self.next_groups.entries it
    · rw [hit]
    · exact hme
  obtain ⟨b, hb, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
  have hbval : b = me.val.isEmpty := by
    have := Result.ok_injective hb
    simpa using this.symm
  have hentries : ∀ p ∈ self.next_groups.entries, KeyAvoids S p.1 ∧ NoOffsets S p.2.val :=
    fun p hp => ⟨hselfNG.1 p hp, hselfNG.2 p hp⟩
  cases b with
  | true =>
    -- matching_exclusions is empty: start from an empty trie
    simp only [Bool.true_eq_false, ite_true] at hres
    obtain ⟨next_exclusions, hnew, hres⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hres
    have hnewEq : next_exclusions = (⟨none, ⟨[]⟩, ⟨[]⟩⟩ : Trie) := by
      rw [automata.multi_tape_product_trie.MultiTapeProductTrie.new.eq_def] at hnew
      simp [indexmap.set.IndexSetTRandomState.new,
        indexmap.map.IndexMapKVRandomState.new] at hnew
      exact hnew.symm
    subst hnewEq
    have hstart : NoOffsets S (⟨none, ⟨[]⟩, ⟨[]⟩⟩ : Trie) := by
      refine NoOffsets.mk _ ?_ ?_
      · intro p hp; simp at hp
      · intro p hp; simp at hp
    rw [hit] at hres
    exact advance_loop_no S
      automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop0
      AutomataBuilder.AdvanceExclusionsSpecs.advance_loop0_body
      self.next_groups.entries { entries := self.next_groups.entries } o _ rfl
      hstart hentries newt hres
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hres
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
      have hallNo : ∀ arc ∈ (alloc.vec.Vec.deref me).val, NoOffsets S arc.val := by
        intro arc harc
        have harcMe : arc ∈ me.val := by
          simpa [alloc.vec.Vec.deref, Slice.from_val] using harc
        rw [hmeVal] at harcMe
        obtain ⟨p, hp, hps⟩ := List.mem_map.mp harcMe
        rw [List.mem_filter] at hp
        have : arc = p.2 := hps.symm
        subst this
        exact hselfNG.2 p hp.1
      have hvalNo : NoOffsets S val := merge_no hmerge' hallNo
      rw [hit] at hres
      exact advance_loop_no S
        automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions_loop1
        AutomataBuilder.AdvanceExclusionsSpecs.advance_loop1_body
        self.next_groups.entries { entries := self.next_groups.entries } o val rfl
        hvalNo hentries newt hres


/-! ## §7 `get_next_offsets` only yields offsets of present keys -/

theorem btreeInsertGo_mem {T : Type _} (ord : core.cmp.Ord T) (x : T) :
    ∀ (l : List T) (b : Bool) (l' : List T),
      alloc.collections.btree.set.BTreeSet._insertGo ord x l = Result.ok (b, l') →
      (∀ y ∈ l, y ∈ l') ∧ (∀ y ∈ l', y ∈ l ∨ y = x)
  | [], b, l', h => by
      simp only [alloc.collections.btree.set.BTreeSet._insertGo,
        Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun y hy => by simp at hy, fun y hy => by simp at hy; exact Or.inr hy⟩
  | t' :: rest, b, l', h => by
      simp only [alloc.collections.btree.set.BTreeSet._insertGo] at h
      obtain ⟨o, ho, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      cases o with
      | eq =>
        simp only [Aeneas.Std.bind_ok] at h
        have h' := Result.ok_injective h
        injection h' with hb hl
        subst hb; subst hl
        exact ⟨fun y hy => hy, fun y hy => Or.inl hy⟩
      | lt =>
        simp only [if_neg (by decide : Ordering.lt ≠ Ordering.eq)] at h
        obtain ⟨pr, hrec, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨b1, l1⟩ := pr
        have h' := Result.ok_injective h
        injection h' with hb hl
        subst hb; subst hl
        obtain ⟨h1, h2⟩ := btreeInsertGo_mem ord x rest b1 l1 hrec
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h1 y hy)
        · intro y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Or.inl List.mem_cons_self
          · rcases h2 y hy with hmem | rfl
            · exact Or.inl (List.mem_cons_of_mem _ hmem)
            · exact Or.inr rfl
      | gt =>
        simp only [if_neg (by decide : Ordering.gt ≠ Ordering.eq)] at h
        obtain ⟨pr, hrec, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨b1, l1⟩ := pr
        have h' := Result.ok_injective h
        injection h' with hb hl
        subst hb; subst hl
        obtain ⟨h1, h2⟩ := btreeInsertGo_mem ord x rest b1 l1 hrec
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h1 y hy)
        · intro y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Or.inl List.mem_cons_self
          · rcases h2 y hy with hmem | rfl
            · exact Or.inl (List.mem_cons_of_mem _ hmem)
            · exact Or.inr rfl

abbrev OptionSet := alloc.collections.btree.set.BTreeSet (Option Std.I64) alloc.alloc.Global
abbrev GnKeysInst :=
  indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK OGT ArcTrie
abbrev GnClo := automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets.closure
abbrev GnCloInst :=
  automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets.closure.Insts.CoreOpsFunctionFnMutTupleShared0OffsetGroupedTermsOptionI64
abbrev GnMapT := core.iter.adapters.map.Map
  (indexmap.map.iter.Keys OGT ArcTrie) GnClo
abbrev GnMapInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (I := indexmap.map.iter.Keys OGT ArcTrie) (F := GnClo) (B := Option Std.I64)
  (Clause0_Item := OGT) GnKeysInst GnCloInst

theorem gnClo_call_mut (c : GnClo) (x : OGT) :
    automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets.closure.Insts.CoreOpsFunctionFnMutTupleShared0OffsetGroupedTermsOptionI64.call_mut c x
      = Result.ok (x.offset, c) := rfl

theorem GnMap_next_nil :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next GnKeysInst GnCloInst
        ({ iter := { keys := ([] : List OGT) }, f := () } : GnMapT) =
      Result.ok (none, { iter := { keys := [] }, f := () }) := by
  simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
    indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem GnMap_next_cons (x : OGT) (rest : List OGT) :
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next GnKeysInst GnCloInst
        ({ iter := { keys := x :: rest }, f := () } : GnMapT) =
      Result.ok (some x.offset, { iter := { keys := rest }, f := () }) := by
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  simp only [indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    Aeneas.Std.bind_ok, uncurry_apply_pair]
  rw [gnClo_call_mut]
  simp only [Aeneas.Std.bind_ok, uncurry_apply_pair]

theorem fromIterGn_mem :
    ∀ (l : List OGT) (s s' : OptionSet),
      alloc.collections.btree.set.BTreeSet.from_iter_aux
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdI64) GnMapInst
          ({ iter := { keys := l }, f := () } : GnMapT) s = Result.ok s' →
      ∀ y : Option Std.I64, y ∈ s'.elems →
        y ∈ s.elems ∨ ∃ k ∈ l, y = k.offset := by
  intro l
  induction l with
  | nil =>
    intro s s' h y hy
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1,
      show GnMapInst.next ({ iter := { keys := ([] : List OGT) }, f := () } : GnMapT)
        = Result.ok (none, { iter := { keys := [] }, f := () }) from GnMap_next_nil] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have hEq := (Result.ok_injective h).symm
    subst hEq
    exact Or.inl hy
  | cons x rest ih =>
    intro s s' h y hy
    rw [alloc.collections.btree.set.BTreeSet.from_iter_aux.eq_1,
      show GnMapInst.next ({ iter := { keys := x :: rest }, f := () } : GnMapT)
        = Result.ok (some x.offset, { iter := { keys := rest }, f := () })
          from GnMap_next_cons x rest] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨pr, hins, hrec⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨b1, l1⟩ := pr
    obtain ⟨h1, h2⟩ := btreeInsertGo_mem
      (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdI64) x.offset s.elems b1 l1 hins
    have hrec' := ih { elems := l1 } s' hrec y hy
    rcases hrec' with hmem | ⟨k, hk, hky⟩
    · rcases h2 y hmem with hold | hyx
      · exact Or.inl hold
      · exact Or.inr ⟨x, List.mem_cons_self, hyx⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hky⟩

theorem get_next_offsets_mem (self : Trie) (v : alloc.vec.Vec (Option Std.I64))
    (h : automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets self
      = Result.ok v) :
    ∀ o : Std.I64, some o ∈ v.val →
      ∃ (k : OGT) (a : ArcTrie), (k, a) ∈ self.next_groups.entries ∧ k.offset = some o := by
  intro o ho
  unfold automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets at h
  obtain ⟨k, hk, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hkval : k = { keys := self.next_groups.entries.map Prod.fst } := by
    have hkd : indexmap.map.IndexMap.keys self.next_groups
        = Result.ok { keys := self.next_groups.entries.map Prod.fst } := rfl
    rw [hkd] at hk
    exact (Result.ok_injective hk).symm
  subst hkval
  obtain ⟨m, hm, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hmval : m = ({ iter := ({ keys := self.next_groups.entries.map Prod.fst } :
      indexmap.map.iter.Keys OGT ArcTrie), f := () } : GnMapT) := by
    have hmd : core.iter.traits.iterator.Iterator.map.default
        (indexmap.map.iter.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK OGT ArcTrie)
        GnCloInst { keys := self.next_groups.entries.map Prod.fst } ()
        = Result.ok ({ iter := ({ keys := self.next_groups.entries.map Prod.fst } :
            indexmap.map.iter.Keys OGT ArcTrie), f := () } : GnMapT) := rfl
    rw [hmd] at hm
    exact (Result.ok_injective hm).symm
  subst hmval
  obtain ⟨offsets, hoffs, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hoffs' : alloc.collections.btree.set.BTreeSet.from_iter_aux
      (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdI64) GnMapInst
      { iter := { keys := self.next_groups.entries.map Prod.fst }, f := () }
      { elems := ([] : List (Option Std.I64)) } = Result.ok offsets := by
    simpa [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter]
      using hoffs
  obtain ⟨ii, hii, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hiival : ii = ({ elems := offsets.elems } :
      alloc.collections.btree.set.IntoIter (Option Std.I64) alloc.alloc.Global) := by
    have hiid : alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone offsets
        = Result.ok ({ elems := offsets.elems } :
          alloc.collections.btree.set.IntoIter (Option Std.I64) alloc.alloc.Global) := rfl
    rw [hiid] at hii
    exact (Result.ok_injective hii).symm
  subst hiival
  have hvval : v.val = offsets.elems := by
    have hc := TapeStateCombosSpecs.collect_btreeSetIntoIter (bs := offsets) (v := v) ?_
    exact hc
    -- match the collect call
    simpa [core.iter.traits.iterator.Iterator.collect.default,
      core.iter.traits.collect.IntoIterator.Blanket,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter]
      using h
  have hmem := fromIterGn_mem (self.next_groups.entries.map Prod.fst)
    { elems := ([] : List (Option Std.I64)) } offsets hoffs' (some o)
    (by rw [← hvval]; exact ho)
  rcases hmem with hnil | ⟨kk, hkk, hkoff⟩
  · simp at hnil
  · rw [List.mem_map] at hkk
    obtain ⟨p, hp, rfl⟩ := hkk
    exact ⟨p.1, p.2, hp, hkoff.symm⟩


/-! ## §8 Offset hygiene along pushed paths -/

open AutomataBuilder.ClassDisjointSpecs (FlattenTerms OffsetNodup)
open AutomataBuilder.SameWritesRootsSpecs (Res ogp_terms)
open AutomataBuilder.BuildRemapStatePathsSpecs (Vec_push_eq_of_ok)
open AutomataBuilder.CompileTapesCombos (slice_iter_eq deref_val)
open AutomataBuilder.LoopSpecs (remaining remaining_cons remaining_eq_nil_of_ge
  remaining_length_pos)

abbrev MTT := automata.terms_multitape.MultiTapeTerm
abbrev CTE := automata.multi_tape_builder.CompileTapesError

/-- Forward list of the `Some` offsets of a path's groups. -/
def PathOffsets (l : List OGT) : List Std.I64 :=
  l.filterMap (fun g => g.offset)

theorem mem_pathOffsets {l : List OGT} {o : Std.I64} :
    o ∈ PathOffsets l ↔ ∃ g ∈ l, g.offset = some o := by
  unfold PathOffsets
  simp [List.mem_filterMap]

theorem noOffsets_nil : ∀ t : Trie, NoOffsets ([] : List Std.I64) t
  | ⟨o, ep, ng⟩ => by
      refine NoOffsets.mk _ (fun p hp => ?_) (fun p hp => ?_)
      · intro x _ hx; exact List.not_mem_nil hx
      · exact noOffsets_nil p.2.val
termination_by t => sizeOf t
decreasing_by
  simp_wf
  have h1 : sizeOf p < sizeOf ng.entries := List.sizeOf_lt_of_mem hp
  have h2 : sizeOf p.2.val < sizeOf p := by
    show sizeOf p.2.val < 1 + sizeOf p.1 + (1 + sizeOf p.2.val)
    omega
  have h3 : sizeOf ng.entries ≤ sizeOf ng := by
    show _ ≤ 1 + sizeOf ng.entries
    omega
  omega

/-- Every group of a path has a `Some` offset. -/
def AllOffsetsSome (l : List OGT) : Prop :=
  ∀ g ∈ l, ∃ o : Std.I64, g.offset = some o

theorem pathOffsets_append_some (l : List OGT) (g : OGT) (o : Std.I64)
    (hg : g.offset = some o) :
    PathOffsets (l ++ [g]) = PathOffsets l ++ [o] := by
  simp [PathOffsets, hg]

/-- **`OffsetNodup` from the nodup of the forward offset list.** -/
theorem offsetNodup_of_pathOffsets_nodup :
    ∀ {l : List OGT}, AllOffsetsSome l → (PathOffsets l).Nodup → OffsetNodup l
  | [], _, _ => List.Pairwise.nil
  | g :: rest, hsome, hnodup => by
      obtain ⟨og, hog⟩ := hsome g List.mem_cons_self
      have hpath : PathOffsets (g :: rest) = og :: PathOffsets rest := by
        simp [PathOffsets, hog]
      rw [hpath] at hnodup
      obtain ⟨hnot, hrestnod⟩ := List.nodup_cons.mp hnodup
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro h hh
        obtain ⟨oh, hoh⟩ := hsome h (List.mem_cons_of_mem _ hh)
        intro heq
        have hogoh : og = oh := by
          rw [hog, hoh] at heq
          exact Option.some.inj heq
        apply hnot
        rw [mem_pathOffsets]
        exact ⟨h, hh, by rw [hoh, hogoh]⟩
      · exact offsetNodup_of_pathOffsets_nodup
          (fun x hx => hsome x (List.mem_cons_of_mem _ hx)) hrestnod

/-- **The path hygiene invariant**: every path group has a `Some` offset, the offsets are
pairwise distinct, and the exclusion trie avoids all of them. -/
def PathHyg (pre : Trie) (path : alloc.vec.Vec OGT) : Prop :=
  AllOffsetsSome path.val ∧ (PathOffsets path.val).Nodup ∧
    NoOffsets (PathOffsets path.val) pre

theorem pathHyg_push {pre pre' : Trie} {path path' : alloc.vec.Vec OGT}
    {og : OGT} {o : Std.I64}
    (hH : PathHyg pre path) (hog : og.offset = some o)
    (ho : o ∉ PathOffsets path.val)
    (hpush : alloc.vec.Vec.push path og = Result.ok path')
    (hNo : NoOffsets (o :: PathOffsets path.val) pre') :
    PathHyg pre' path' := by
  have hval := Vec_push_eq_of_ok hpush
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [hval, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hH.1 g hg
    · exact ⟨o, hog⟩
  · rw [hval, pathOffsets_append_some _ og o hog]
    rw [List.nodup_append]
    refine ⟨hH.2.1, List.nodup_singleton o, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    intro hEq
    apply ho
    rw [← hEq]
    exact ha
  · rw [hval, pathOffsets_append_some _ og o hog]
    exact noOffsets_mono
      (S1 := PathOffsets path.val ++ [o]) (S2 := o :: PathOffsets path.val)
      (fun x hx => by
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact List.mem_cons_of_mem _ hx
        · rw [List.mem_singleton] at hx
          subst hx
          exact List.mem_cons_self ..) hNo

/-- Every product in the vector was pushed from a path with distinct offsets and has that path's
terms. -/
def OffsetTrace (products : alloc.vec.Vec MTP) : Prop :=
  ∀ p ∈ products.val, ∃ path : List OGT,
    p._terms.val = FlattenTerms path ∧ OffsetNodup path

theorem offsetTrace_push {pre : Trie} {path : alloc.vec.Vec OGT}
    {products products' : alloc.vec.Vec MTP} {mtp : MTP}
    (htr : OffsetTrace products) (hH : PathHyg pre path)
    (hogp : automata.multi_tape_product_trie.offset_group_path_to_product
      (alloc.vec.Vec.deref path) = Result.ok mtp)
    (hpush : alloc.vec.Vec.push products mtp = Result.ok products') :
    OffsetTrace products' := by
  intro p hp
  have hval := Vec_push_eq_of_ok hpush
  rw [hval, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact htr p hp
  · refine ⟨path.val, ?_, offsetNodup_of_pathOffsets_nodup hH.1 hH.2.1⟩
    rw [ogp_terms hogp, deref_val]
    rfl

/-- **`_build_product_same_writes_loop0` only keeps offsets already present in its slice.** -/
theorem loop0_mem :
    ∀ (l : List (Option Std.I64)) (iter : core.slice.iter.Iter (Option Std.I64)),
      remaining iter = l →
      ∀ (acc res : alloc.vec.Vec Std.I64),
        automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_loop0
          iter acc = Result.ok res →
        ∀ x ∈ res.val, x ∈ acc.val ∨ some x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro iter hrem acc res h x hx
    have hnext : core.slice.iter.IteratorSliceIter.next iter
        = Result.ok (none, iter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      split
      · rename_i hlt
        have hp := remaining_length_pos iter hlt
        rw [hrem] at hp
        simp at hp
      · rfl
    rw [automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_loop0.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    have hres := (Result.ok_injective h).symm
    subst hres
    exact Or.inl hx
  | cons o rest ih =>
    intro iter hrem acc res h x hx
    have hlt : iter.i < iter.slice.len := by
      by_contra hge
      have := remaining_eq_nil_of_ge hge
      rw [hrem] at this
      simp at this
    have hcons := remaining_cons iter hlt
    rw [hrem] at hcons
    obtain ⟨hox, hrest⟩ := List.cons.injEq _ _ _ _ |>.mp hcons
    have hnext : core.slice.iter.IteratorSliceIter.next iter
        = Result.ok (some o, { slice := iter.slice, i := iter.i + 1 }) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dif_pos hlt, ← hox]
    have hrem' : remaining ({ slice := iter.slice, i := iter.i + 1 } :
        core.slice.iter.Iter (Option Std.I64)) = rest := by
      rw [← hrest]
    rw [automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_loop0.eq_1,
      hnext] at h
    simp only [Aeneas.Std.bind_ok, uncurry_apply_pair] at h
    cases o with
    | none =>
      have hrec := ih { slice := iter.slice, i := iter.i + 1 } hrem' acc res h x hx
      rcases hrec with hacc | hrestmem
      · exact Or.inl hacc
      · exact Or.inr (List.mem_cons_of_mem _ hrestmem)
    | some off =>
      obtain ⟨acc1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hrec := ih { slice := iter.slice, i := iter.i + 1 } hrem' acc1 res h x hx
      rcases hrec with hacc1 | hrestmem
      · have hv := Vec_push_eq_of_ok hpush
        rw [hv, List.mem_append, List.mem_singleton] at hacc1
        rcases hacc1 with hacc | rfl
        · exact Or.inl hacc
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hrestmem)


/-! ## §9 The same-writes pass preserves path hygiene and pushed offsets -/

abbrev HS1 := core.slice.iter.Iter Std.I64 → alloc.vec.Vec OGT → Trie →
  alloc.vec.Vec MTP → Result Res
abbrev HS2 := Std.I64 → alloc.vec.Vec OGT → Trie →
  alloc.vec.Vec MTP → Result Res
abbrev HS3 := core.slice.iter.Iter (alloc.vec.Vec automata.terms_multitape.MultiTapeState) →
  Std.I64 → alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res
abbrev HS4 := alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res

/-- The result carries a trace of good paths for every product, and whenever the Rust result is
`Ok` the path is unchanged and still hygienic. -/
def PostH (inpath : alloc.vec.Vec OGT) (pre : Trie) (v : Res) : Prop :=
  OffsetTrace v.2.2 ∧
    (match v.1 with
     | core.result.Result.Ok _ =>
         v.2.1.val = inpath.val ∧ PathHyg pre v.2.1
     | core.result.Result.Err _ => True)

def IterSafe (pre : Trie) (S : List Std.I64) (iter : core.slice.iter.Iter Std.I64) : Prop :=
  ∀ o ∈ remaining iter, o ∉ S

def MH1 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (f : HS1) : Prop :=
  ∀ iter path pre products v, f iter path pre products = Result.ok v →
    PathHyg pre path → OffsetTrace products →
    IterSafe pre (PathOffsets path.val) iter → PostH path pre v

def MH2 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (f : HS2) : Prop :=
  ∀ off path pre products v, f off path pre products = Result.ok v →
    PathHyg pre path → OffsetTrace products →
    off ∉ PathOffsets path.val → PostH path pre v

def MH3 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (f : HS3) : Prop :=
  ∀ iter off path pre products v, f iter off path pre products = Result.ok v →
    PathHyg pre path → OffsetTrace products →
    off ∉ PathOffsets path.val → PostH path pre v

def MH4 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (f : HS4) : Prop :=
  ∀ path pre products v, f path pre products = Result.ok v →
    PathHyg pre path → OffsetTrace products → PostH path pre v

theorem PostH_same {pre : Trie} {path : alloc.vec.Vec OGT}
    {products : alloc.vec.Vec MTP}
    {r : core.result.Result Unit CTE}
    (hH : PathHyg pre path) (htr : OffsetTrace products) :
    PostH path pre (r, path, products) := by
  refine ⟨htr, ?_⟩
  cases r with
  | Ok u => exact ⟨rfl, hH⟩
  | Err e => trivial

theorem PathHyg_congr_val {pre : Trie} {p1 p2 : alloc.vec.Vec OGT}
    (h : p1.val = p2.val) : PathHyg pre p1 → PathHyg pre p2 := by
  intro hp
  unfold PathHyg at hp ⊢
  rw [← h]
  exact hp

theorem PostH_congr_path {inpath1 inpath2 : alloc.vec.Vec OGT} {pre : Trie}
    {v : Res} (h : inpath1.val = inpath2.val) :
    PostH inpath1 pre v → PostH inpath2 pre v := by
  rcases v with ⟨r, pv, prods⟩
  cases r with
  | Ok u =>
    intro hp
    dsimp only [PostH] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans h, hp.2.2⟩
  | Err e =>
    intro hp
    dsimp only [PostH] at hp ⊢
    exact ⟨hp.1, trivial⟩

theorem PostH_err {pre : Trie} {inpath : alloc.vec.Vec OGT}
    {path : alloc.vec.Vec OGT} {products : alloc.vec.Vec MTP}
    {e : CTE} (htr : OffsetTrace products) :
    PostH inpath pre (core.result.Result.Err e, path, products) := by
  refine ⟨htr, ?_⟩
  simp

theorem admissible_MH1 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) :
    Lean.Order.admissible (MH1 combos) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun _ path pre products v => PathHyg pre path → OffsetTrace products →
      IterSafe pre (PathOffsets path.val) _ → PostH path pre v)

theorem admissible_MH2 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) :
    Lean.Order.admissible (MH2 combos) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok4
    (fun _ path pre products v => PathHyg pre path → OffsetTrace products →
      _ ∉ PathOffsets path.val → PostH path pre v)

theorem admissible_MH3 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) :
    Lean.Order.admissible (MH3 combos) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok5
    (fun iter _ path pre products v => PathHyg pre path → OffsetTrace products →
      _ ∉ PathOffsets path.val → PostH path pre v)

theorem admissible_MH4 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) :
    Lean.Order.admissible (MH4 combos) :=
  AutomataBuilder.SameWritesRootsSpecs.admissible_ok3
    (fun path pre products v => PathHyg pre path → OffsetTrace products →
      PostH path pre v)

theorem stepLoop1 (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (loop1 : HS1) (for_offset : HS2)
    (h1 : MH1 combos loop1) (h2 : MH2 combos for_offset) :
    MH1 combos (fun iter current_product_path product_exclusions products => do
      let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
      match o with
      | none => Result.ok (core.result.Result.Ok (), current_product_path, products)
      | some next_offset => do
        let (r, current_product_path1, products1) ←
          for_offset next_offset current_product_path product_exclusions products
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          loop1 iter1 current_product_path1 product_exclusions products1
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame CTE) residual
          Result.ok (r1, current_product_path1, products1)) := by
  intro iter path pre products v h hH htr hsafe
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact PostH_same hH htr
  | some next_offset =>
    have hsafeNext : next_offset ∉ PathOffsets path.val := by
      have hcons := AutomataBuilder.SameWritesRootsSpecs.remaining_next_cons hnext
      apply hsafe next_offset
      rw [hcons]
      exact List.mem_cons_self
    obtain ⟨⟨r, path1, products1⟩, hfo, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hpost := h2 next_offset path pre products (r, path1, products1) hfo hH htr hsafeNext
    cases r with
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      dsimp only [PostH] at hpost
      obtain ⟨hpath1eq, hH1⟩ := hpost.2
      have htail : remaining iter1 = (remaining iter).tail := by
        rw [AutomataBuilder.SameWritesRootsSpecs.remaining_next_cons hnext]
        rfl
      have hsafe1 : IterSafe pre (PathOffsets path1.val) iter1 := by
        intro x hx hmem
        rw [hpath1eq] at hmem
        have hx' : x ∈ (remaining iter).tail := by rwa [htail] at hx
        exact hsafe x (List.mem_of_mem_tail hx') hmem
      exact PostH_congr_path hpath1eq
        (h1 iter1 path1 pre products1 v h hH1 hpost.1 hsafe1)
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      obtain ⟨r1, hfrom, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq] at h
      cases r1 with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Aeneas.Std.bind_ok, uncurry_apply_pair] at hfrom
        simp at hfrom
      | Err e1 =>
        rw [← h]
        exact PostH_err hpost.1

theorem slice_iter_eq_of_ok {T : Type _} {s : Slice T}
    {it : core.slice.iter.Iter T}
    (h : core.slice.Slice.iter s = Result.ok it) :
    it = { slice := s, i := 0#usize } := by
  have h0 := slice_iter_eq s
  rw [h] at h0
  exact Result.ok_injective h0

theorem remaining_slice_iter_of_ok {T : Type _} {s : Slice T}
    {it : core.slice.iter.Iter T}
    (h : core.slice.Slice.iter s = Result.ok it) : remaining it = s.val := by
  rw [slice_iter_eq_of_ok h]
  simp [remaining]

theorem stepForOffset (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (fol : HS3) (h3 : MH3 combos fol) :
    MH2 combos (fun next_offset current_product_path product_exclusions products => do
      let iter ← core.slice.Slice.iter combos
      fol iter next_offset current_product_path product_exclusions products) := by
  intro off path pre products v h hH htr hfresh
  obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  exact h3 iter off path pre products v h hH htr hfresh


theorem stepForOffsetLoop
    (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (fol : HS3)
    (B : alloc.vec.Vec OGT → Trie → alloc.vec.Vec MTP → Result Res)
    (h3 : MH3 combos fol) (h4 : MH4 combos B) :
    MH3 combos (fun iter next_offset current_product_path product_exclusions products => do
      let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
      match o with
      | none => Result.ok (core.result.Result.Ok (), current_product_path, products)
      | some combo => do
        let s := alloc.vec.Vec.deref combo
        let offset_group ←
          automata.multi_tape_builder.MultiTapeBuilder.combo_to_group s next_offset
        let r ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.advance_exclusions
            product_exclusions offset_group
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let current_product_path1 ← alloc.vec.Vec.push current_product_path offset_group
          let (r1, current_product_path2, products1) ←
            B current_product_path1 val products
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (_, current_product_path3) ←
              alloc.vec.Vec.pop alloc.alloc.Global current_product_path2
            fol iter1 next_offset current_product_path3 product_exclusions products1
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                (core.convert.FromSame CTE) residual
            Result.ok (r2, current_product_path2, products1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError) residual
          Result.ok (r1, current_product_path, products)) := by
  intro iter off path pre products v h hH htr hfresh
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact PostH_same hH htr
  | some combo =>
    obtain ⟨og, hog, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨r, hadv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hoff : og.offset = some off :=
      AutomataBuilder.SameWritesRootsSpecs.combo_to_group_offset hog
    cases r with
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      have hNoNew : NoOffsets (off :: PathOffsets path.val) val :=
        advance_exclusions_no (S := PathOffsets path.val) pre og val hadv hH.2.2 off hoff
      obtain ⟨path1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hH1 : PathHyg val path1 := pathHyg_push hH hoff hfresh hpush hNoNew
      obtain ⟨⟨r1, path2, products1⟩, hB, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have hpostB := h4 path1 val products (r1, path2, products1) hB hH1 htr
      cases r1 with
      | Ok u1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
          uncurry_apply_pair] at h
        dsimp only [PostH] at hpostB
        obtain ⟨hpath2eq, hH2⟩ := hpostB.2
        obtain ⟨pr, hpop, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨xo, path3⟩ := pr
        have hpath3 : path3.val = path.val := by
          have hvpop := AutomataBuilder.SameWritesRootsSpecs.Vec_pop_val hpop
          have hvpush := Vec_push_eq_of_ok hpush
          rw [hvpop, hpath2eq, hvpush]
          simp
        have hH3 : PathHyg pre path3 :=
          PathHyg_congr_val hpath3.symm hH
        have hfresh3 : off ∉ PathOffsets path3.val := by
          rw [hpath3]
          exact hfresh
        have hres := h3 iter1 off path3 pre products1 v h hH3 hpostB.1 hfresh3
        exact PostH_congr_path hpath3 hres
      | Err e1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
          uncurry_apply_pair] at h
        obtain ⟨r2, hfrom, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        simp only [Result.ok.injEq] at h
        cases r2 with
        | Ok u2 =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, Aeneas.Std.bind_ok, uncurry_apply_pair] at hfrom
          simp at hfrom
        | Err e2 =>
          rw [← h]
          exact PostH_err hpostB.1
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      obtain ⟨r1, hfrom, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq] at h
      cases r1 with
      | Ok u1 =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError] at hfrom
        obtain ⟨v0, -, hv2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok hfrom
        simp only [Result.ok.injEq] at hv2
        cases hv2
      | Err e1 =>
        rw [← h]
        exact PostH_err htr


theorem stepB
    (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState))
    (loop1 : HS1) (h1 : MH1 combos loop1) :
    MH4 combos (fun current_product_path product_exclusions products => do
      let b ←
        automata.multi_tape_product_trie.MultiTapeProductTrie.has_end_product
          product_exclusions
      if b
      then Result.ok (core.result.Result.Ok (), current_product_path, products)
      else
        let b1 ←
          automata.multi_tape_product_trie.MultiTapeProductTrie.has_nested_products
            product_exclusions
        if b1
        then
          let b2 ← alloc.vec.Vec.is_empty alloc.alloc.Global current_product_path
          let next_offsets ←
            if b2
            then
              do
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ some 0#i64 ] : Array
                  (Option Std.I64) 1#usize))
              Result.ok (alloc.slice.Slice.into_vec y)
            else
              automata.multi_tape_product_trie.MultiTapeProductTrie.get_next_offsets
                product_exclusions
          let s := alloc.vec.Vec.deref next_offsets
          let iter ← core.slice.Slice.iter s
          let offsets ←
            automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_loop0
              iter (alloc.vec.Vec.new Std.I64)
          let s1 := alloc.vec.Vec.deref offsets
          let iter1 ← core.slice.Slice.iter s1
          loop1 iter1 current_product_path product_exclusions products
        else
          let s := alloc.vec.Vec.deref current_product_path
          let mtp ←
            automata.multi_tape_product_trie.offset_group_path_to_product s
          let products1 ← alloc.vec.Vec.push products mtp
          Result.ok (core.result.Result.Ok (), current_product_path, products1)) := by
  intro path pre products v h hH htr
  obtain ⟨b, hbend, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have h' : Result.ok (core.result.Result.Ok (), path, products) = Result.ok v := h
    simp only [Result.ok.injEq] at h'
    rw [← h']
    exact PostH_same hH htr
  · rw [if_neg hb] at h
    obtain ⟨b1, hbnest, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    by_cases hb1 : b1 = true
    · rw [if_pos hb1] at h
      obtain ⟨b2, hb2res, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      by_cases hb2 : b2 = true
      · -- empty path: no forbidden offsets
        have hpathNil : path.val = [] := by
          have hb2val : path.val.isEmpty = true := by
            have h0 : alloc.vec.Vec.is_empty alloc.alloc.Global path = Result.ok b2 := hb2res
            have h1' : alloc.vec.Vec.is_empty alloc.alloc.Global path
                = Result.ok path.val.isEmpty := rfl
            rw [h1'] at h0
            have := Result.ok_injective h0
            rw [hb2] at this
            exact this
          simpa using hb2val
        rw [if_pos hb2] at h
        obtain ⟨next_offsets, hnextres, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨offsets, hloop0, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨iter1, hiter1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hsafe1 : IterSafe pre (PathOffsets path.val) iter1 := by
          intro off hmem
          rw [hpathNil]
          simp [PathOffsets]
        exact h1 iter1 path pre products v h hH htr hsafe1
      · -- nonempty path: offsets are derived from `get_next_offsets`
        rw [if_neg hb2] at h
        obtain ⟨next_offsets, hgn, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨iter, hiter, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨offsets, hloop0, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        obtain ⟨iter1, hiter1, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
        have hsafe1 : IterSafe pre (PathOffsets path.val) iter1 := by
          intro off hmem hmemPath
          -- off comes from the offsets vector
          have hrem1 : remaining iter1 = offsets.val := by
            rw [remaining_slice_iter_of_ok hiter1, deref_val]
          have hoffvec : off ∈ offsets.val := by rwa [hrem1] at hmem
          have hremIter : remaining iter = next_offsets.val := by
            rw [remaining_slice_iter_of_ok hiter, deref_val]
          have hloop := loop0_mem next_offsets.val iter hremIter
            (alloc.vec.Vec.new Std.I64) offsets hloop0 off hoffvec
          rcases hloop with hacc | hsome
          · simp [alloc.vec.Vec.new] at hacc
          · obtain ⟨k, a, hk, hkoff⟩ :=
              get_next_offsets_mem pre next_offsets hgn off hsome
            cases hH.2.2 with
            | mk _ hkAvoid _ =>
              exact hkAvoid (k, a) hk off hkoff hmemPath
        exact h1 iter1 path pre products v h hH htr hsafe1
    · rw [if_neg hb1] at h
      obtain ⟨mtp, hogp, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      obtain ⟨products1, hpush, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      have htr1 : OffsetTrace products1 := offsetTrace_push htr hH hogp hpush
      have h' : Result.ok (core.result.Result.Ok (), path, products1) = Result.ok v := h
      simp only [Result.ok.injEq] at h'
      rw [← h']
      exact PostH_same hH htr1


theorem invBuildH
    (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) :
    MH4 combos (automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes combos) :=
  automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes.fixpoint_induct
    combos (MH1 combos) (MH2 combos) (MH3 combos) (MH4 combos)
    (admissible_MH1 combos) (admissible_MH2 combos) (admissible_MH3 combos)
    (admissible_MH4 combos)
    (fun loop1 for_offset h1 h2 => stepLoop1 combos loop1 for_offset h1 h2)
    (fun fol h3 => stepForOffset combos fol h3)
    (fun fol B h3 h4 => stepForOffsetLoop combos fol B h3 h4)
    (fun loop1 h1 => stepB combos loop1 h1)

/-- **Every product `_build_product_same_writes_root` pushes came from a path with pairwise
distinct offsets**, and its terms are that path's flattened terms. -/
theorem root_offsetTrace (combo : Slice automata.terms_multitape.MultiTapeState)
    (combos : Slice (alloc.vec.Vec automata.terms_multitape.MultiTapeState)) (pre : Trie)
    (products : alloc.vec.Vec MTP)
    (h : automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_root
      combo combos pre = Result.ok (core.result.Result.Ok products)) :
    OffsetTrace products := by
  unfold automata.multi_tape_builder.MultiTapeBuilder._build_product_same_writes_root at h
  obtain ⟨og, hog, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  obtain ⟨r, hadv, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
  have hogoff : og.offset = some 0#i64 :=
    AutomataBuilder.SameWritesRootsSpecs.combo_to_group_offset hog
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
      uncurry_apply_pair] at h
    obtain ⟨y, hy, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    obtain ⟨⟨r1, path1, products1⟩, hB, h⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    have hret : (alloc.slice.Slice.into_vec y).val = [og] := by
      have hy' : y = Std.Array.to_slice (Array.make 1#usize [og]) := by
        exact (Result.ok_injective hy).symm
      rw [hy']
      exact AutomataBuilder.SameWritesRootsSpecs.into_vec_singleton og
    have hNo0 : NoOffsets ([0#i64] : List Std.I64) val := by
      have h0 := advance_exclusions_no (S := ([] : List Std.I64)) pre og val hadv
        (noOffsets_nil pre) 0#i64 hogoff
      simpa using h0
    have hHret : PathHyg val (alloc.slice.Slice.into_vec y) := by
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rw [hret] at hg
        rw [List.mem_singleton] at hg
        subst hg
        exact ⟨0#i64, hogoff⟩
      · rw [hret]
        simp [PathOffsets, hogoff]
      · rw [hret]
        simpa [PathOffsets, hogoff] using hNo0
    have htr0 : OffsetTrace (alloc.vec.Vec.new MTP) := by
      intro p hp
      simp [alloc.vec.Vec.new] at hp
    have hpost := invBuildH combos (alloc.slice.Slice.into_vec y) val
      (alloc.vec.Vec.new MTP) (r1, path1, products1) hB hHret htr0
    cases r1 with
    | Ok u1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      simp only [Result.ok.injEq] at h
      have hprodEq : products1 = products := by
        injection h
      rw [← hprodEq]
      exact hpost.1
    | Err e1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
        uncurry_apply_pair] at h
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
      obtain ⟨v0, -, hv2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
      simp only [Result.ok.injEq] at hv2
      cases hv2
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok,
      uncurry_apply_pair] at h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      automata.multi_tape_builder.CompileTapesError.Insts.CoreConvertFromTrieError] at h
    obtain ⟨v0, -, hv2⟩ := AutomataBuilder.ResultLaws.bind_eq_ok h
    simp only [Result.ok.injEq] at hv2
    cases hv2

end

end AutomataBuilder.ClassDisjointOffsetSpecs
