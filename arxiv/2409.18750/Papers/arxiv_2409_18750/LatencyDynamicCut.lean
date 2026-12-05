module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyDynamicDecUpdates

/-!
# Single-Copy Latency Forest Edge Cut (`cut`) (Section 4)

This module implements and verifies `latCopyCut`, the `O(log M)` worst-case single-copy `cut`
procedure on a latency auxiliary forest when an edge `e_u = (u, v)` carries a unique label
`{(ℓ, α)}` (`main.tex:570-586, 604-607`): reading `(ℓ, α)` in `O(1)` via the `depTrees u` cursor,
removing `⟨α, ℓ, u⟩`, and relinking `aMax` and `sPred` (`R = ∅`).

## Main definitions

* `latCopyCut`: single-copy `O(log M)` edge cut on `latCopyLowerSpec V`.

## Main results

* `latCopyCut_spec`: worst-case `≤ 39 * logBound M` `CostHoare` correctness for `latCopyCut`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section LatencyCopyCut

variable {V : Type} [LinearOrder V]

/-- Single-copy `cut` for an edge `e_u = (u, v)` with singleton label `{(ℓ, α)}`: reads `(ℓ, α)`
from `D_u` in `O(1)` via cursor, removes `aOld`, and relinks `aMax` and `sPred` (`R = ∅`,
worst-case `O(log M)`). -/
noncomputable def latCopyCut (u v : V) (gv : Option V) :
    (latCopyLowerSpec V).Client Unit := do
  lcDictD (.cursorReset u)
  let qOpt ← lcDictD .cursorKey
  doOpt qOpt fun q => do
    let aOld : LatNode V := ⟨q.2, q.1, u⟩
    let aMaxOpt ← lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ q.1)))
    let sPredOpt ← lcDictB (.maxPrefix v (fun x => decide (x < aOld)))
    doOpt aMaxOpt fun aMax => latCopyCutAndDelHead u aMax
    doOpt sPredOpt fun sp => latCopyCutAndDelHead v sp
    latCopyCutAndDelHead v aOld
    lcAux (.delSingleton aOld)
    lcDictD (.delete u q.1 q.2)
    lcDictB (.delete v aOld)
    doOpt sPredOpt fun sp => latCopyLinkFromDict sp v gv
    doOpt aMaxOpt fun aMax => latCopyLinkFromDict aMax u none

theorem latCopyCut_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V} {ℓ α : ℤ}
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hlab : S.F.labels u = {(ℓ, α)}) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyCut u v gv)
      (fun _ e' => latCopyInv (S.cut u).F e')
      (fun _ => 39 * logBound S.totalLabels) := by
  unfold latCopyCut
  let F' := (S.cut u).F
  have h1M := one_le_logBound S.totalLabels
  have hne : S.F.forest.parent u ≠ none := by simp [hpu]
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor' : F'.forest = S.F.forest.cut u := S.cut_F_forest_of_ne hne
  have hD' : ∀ x, F'.labels x = if x = u then ∅ else S.F.labels x := S.cut_F_labels_of_ne hne
  have hlab_u' : F'.labels u = ∅ := by simp [hD' u]
  have hlab_back : S.F.labels u = insert (ℓ, α) (F'.labels u) := by rw [hlab, hlab_u']; simp
  let aOld : LatNode V := ⟨α, ℓ, u⟩
  have haOld_F : aOld ∈ latAuxNodes S.F :=
    (mem_latAuxNodes_iff S.F).mpr ⟨hu_v, by simp [hlab, aOld]⟩
  have haOld_not_F' : aOld ∉ latAuxNodes F' := by
    rw [mem_latAuxNodes_iff, hlab_u']; simp [aOld]
  have hB' : ∀ x, latAuxBlock F' x =
      if x = v then (latAuxBlock S.F v).erase aOld else latAuxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_erase, mem_latAuxBlock_iff, hfor', RootedForest.parent_cut,
        hD']
      by_cases hau : a.vertex = u
      · subst hau
        simp only [↓reduceIte, reduceCtorEq, Finset.notMem_empty, and_self, ne_eq, false_iff,
          not_and, hlab, Finset.mem_singleton, aOld, LatNode.ext_iff, and_true]
        intro h _ hpair
        rcases Prod.mk.inj hpair with ⟨h1, h2⟩
        exact h h2 h1
      · simp [hau, show a ≠ aOld from fun h => hau (congrArg LatNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_latAuxBlock_iff, hfor', RootedForest.parent_cut, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hBu_eq : latAuxBlock S.F u = latAuxBlock F' u := by simp [hB' u, huv]
  have hBv_eq : latAuxBlock S.F v = insert aOld (latAuxBlock F' v) := by
    rw [hB' v]; simp only [↓reduceIte]
    exact (Finset.insert_erase ((mem_latAuxBlock_iff S.F).mpr ⟨hpu, by simp [hlab, aOld]⟩)).symm
  have hpar_nodes' : ∀ x ∈ latAuxNodes F',
      F'.forest.parent x.vertex = S.F.forest.parent x.vertex := by
    intro x hxF'
    have hxu : x.vertex ≠ u := fun h => by
      have hm := ((mem_latAuxNodes_iff F').mp hxF').2
      rw [h, hlab_u'] at hm; exact Finset.notMem_empty _ hm
    rw [hfor', RootedForest.parent_cut]; simp [hxu]
  have hM_le : F'.totalLabels ≤ S.totalLabels := by
    rw [DynamicLatencyForestState.totalLabels_eq]
    rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor',
      RootedForest.verts_cut]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hD' x]; split_ifs <;> simp
  have hlog_le : logBound F'.totalLabels ≤ logBound S.totalLabels := logBound_mono hM_le
  have hcut_aff := lat_cut_affected S.F F' hpu hlab hfor' hlab_u' (fun x hx => by simp [hD' x, hx])
  let A := latAffectedBlock F' u ℓ α
  have hA_eq : A = (latAuxBlock F' u).filter (fun x => x.arrival ≤ ℓ) := by
    ext x; rw [mem_latAffectedBlock_iff, Finset.mem_filter, hlab_u', domThreshold_empty]
    simp
  let aMaxVal : Option (LatNode V) := WithBot.recBotCoe none some A.max
  let sPredVal := finsetStrictPred (latAuxBlock F' v) aOld
  have hsp_eq : finsetStrictPred (latAuxBlock S.F v) aOld = sPredVal := by
    dsimp only [sPredVal]
    rw [← max_filter_lt_eq_finsetStrictPred_lat, ← max_filter_lt_eq_finsetStrictPred_lat]
    congr 2; rw [hBv_eq]; ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩,
      fun ⟨hx, hlt⟩ => ⟨Or.inr hx, hlt⟩⟩
  have hR_empty : ∀ x ∈ A, (∃ c ∈ A, x < c) → latSigma F' x = latSigma S.F x := by
    intro x hxA ⟨c₀, hc₀A, hxc₀⟩
    have hxB' : x ∈ latAuxBlock F' u := ((mem_latAffectedBlock_iff F').mp hxA).1
    have hxF' : x ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hxB'
    have hpx' : F'.forest.parent x.vertex = some u := ((mem_latAuxBlock_iff F').mp hxB').1
    have hpu_none' : F'.forest.parent u = none := by rw [hfor', RootedForest.parent_cut]; simp
    obtain ⟨c, hs, hsigS, _⟩ := latAffectedBlock_nonmax_red F' S.F hpu hBu_eq hlab_back
      hxA hc₀A hxc₀
    rw [latSigma_of_parent_root F' hxF' hpx' hpu_none', hs, hsigS]
  -- Read `(ℓ, α)` via `cursorReset u` + `cursorKey` (O(1)).
  have hcur_key : ∀ e : (latCopyLowerSpec V).State, latCopyInv S.F e →
      (avlCursorKey (e.2.1.depTrees u)).map ofLex = some (ℓ, α) := by
    intro e hi_e
    have hel : (e.2.1.depTrees u).elements = {toLex (ℓ, α)} := by
      have himg : (e.2.1.depTrees u).elements.image ofLex = {(ℓ, α)} := by
        rw [← hlab]; exact hi_e.2.1 u
      ext z; simp only [Finset.mem_singleton]
      constructor
      · intro hz
        have : ofLex z ∈ ({(ℓ, α)} : Finset (ℤ × ℤ)) := himg ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩
        exact ofLex.injective (by simpa using this)
      · rintro rfl
        have : (ℓ, α) ∈ (e.2.1.depTrees u).elements.image ofLex := by rw [himg]; simp
        rcases Finset.mem_image.mp this with ⟨w, hw, hweq⟩
        have : w = toLex (ℓ, α) := ofLex.injective (by simpa using hweq)
        exact this ▸ hw
    have hnum : (e.2.1.depTrees u).numNodes = 1 := by
      rw [← card_elements (e.2.1.depValid u).ordered, hel]; simp
    cases ht : e.2.1.depTrees u with
    | nil => rw [ht] at hnum; simp [numNodes] at hnum
    | node k h l r =>
      rw [ht] at hel
      have hk : k ∈ (AVLTree.node k h l r).elements := by simp [elements]
      rw [hel, Finset.mem_singleton] at hk
      subst hk; simp
  have hs_reset : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictD (.cursorReset u))
      (fun _ e => latCopyInv S.F e ∧ e.2.1.cursor = e.2.1.depTrees u) (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e hi_e => ⟨⟨hi_e, rfl⟩, le_rfl⟩
  have hs_key : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e => latCopyInv S.F e ∧ e.2.1.cursor = e.2.1.depTrees u)
      (lcDictD .cursorKey)
      (fun q e => q = some (ℓ, α) ∧ latCopyInv S.F e) (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e ⟨hi_e, hc⟩ =>
      ⟨⟨by rw [latDictStep_cursorKey, hc]; exact hcur_key e hi_e, hi_e⟩, le_rfl⟩
  refine costHoare_seq hs_reset (next := fun _ => 38 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs_key (next := fun _ => 37 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  rw [doOpt_some]
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ ℓ))))
      (fun r e => r = aMaxVal ∧ latCopyInv S.F e) (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]; dsimp only [aMaxVal]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y.arrival ≤ ℓ) = true →
            decide (x.arrival ≤ ℓ) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢
          exact (LatNode.arrival_le_of_le hxy).trans hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid u).ordered, hA_eq]
        have hfilt : (e.2.2.1.trees u).elements.filter (fun x => decide (x.arrival ≤ ℓ) = true) =
            (latAuxBlock F' u).filter (fun x => x.arrival ≤ ℓ) := by
          have := hi_e.2.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
          rw [this, hBu_eq]; ext x; simp
        rw [hfilt]
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 u]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F u))
  have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictB (.maxPrefix v (fun x => decide (x < aOld))))
      (fun r e => r = sPredVal ∧ latCopyInv S.F e) (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y < aOld) = true →
            decide (x < aOld) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid v).ordered]
        have hfilt : (e.2.2.1.trees v).elements.filter (fun x => decide (x < aOld) = true) =
            (latAuxBlock S.F v).filter (fun x => x < aOld) := by
          have := hi_e.2.2.1 v; rw [AVLDictFamilyState.setAt_eq_elements] at this
          rw [this]; ext x; simp
        rw [hfilt]
        exact (max_filter_lt_eq_finsetStrictPred_lat (latAuxBlock S.F v) aOld).trans hsp_eq
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 v]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F v))
  refine costHoare_bind_val hs1 (next := fun _ => 35 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs2 (next := fun _ => 33 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 1: cut `aMaxVal`, `sPredVal`, `aOld`.
  let U0 := aMaxVal.toFinset
  let U1 := U0 ∪ sPredVal.toFinset
  let U2 := insert aOld U1
  have hcut1 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (doOpt aMaxVal fun aMax => latCopyCutAndDelHead u aMax)
      (fun _ e' => latCopySubforestInv S.F U0 e') (fun _ => 4 * logBound S.totalLabels) := by
    dsimp only [aMaxVal, U0]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun e hi =>
        latCopySubforestInv_of_inv S.F hi).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmB : m ∈ latAuxBlock S.F u :=
        hBu_eq.symm ▸ ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hm)).1
      exact (latCopyCutAndDelHead_spec S.F ∅ u m (mem_latAuxNodes_of_mem_latAuxBlock S.F hmB)
        ((mem_latAuxBlock_iff S.F).mp hmB).1).consequence
        (fun e hi => latCopySubforestInv_of_inv S.F hi)
        (fun _ _ h => by simpa using h) (fun _ _ => le_rfl)
  have hcut2 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopySubforestInv S.F U0)
      (doOpt sPredVal fun sp => latCopyCutAndDelHead v sp)
      (fun _ e' => latCopySubforestInv S.F U1 e') (fun _ => 4 * logBound S.totalLabels) := by
    dsimp only [U1]
    cases hsp : sPredVal with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB : sp ∈ latAuxBlock S.F v :=
        hBv_eq ▸ Finset.mem_insert_of_mem (finsetStrictPred_eq_some_iff.mp hsp).1
      have hset : insert sp U0 = U0 ∪ {sp} := by ext x; simp
      exact (latCopyCutAndDelHead_spec S.F U0 v sp (mem_latAuxNodes_of_mem_latAuxBlock S.F hspB)
        ((mem_latAuxBlock_iff S.F).mp hspB).1).consequence
        (fun _ h => h) (fun _ _ h => hset ▸ h) (fun _ _ => le_rfl)
  have hcut3 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopySubforestInv S.F U1)
      (latCopyCutAndDelHead v aOld)
      (fun _ e' => latCopySubforestInv S.F U2 e') (fun _ => 4 * logBound S.totalLabels) :=
    latCopyCutAndDelHead_spec S.F U1 v aOld haOld_F hpu
  refine costHoare_seq hcut1 (next := fun _ => 29 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hcut2 (next := fun _ => 25 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hcut3 (next := fun _ => 21 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 2: remove `aOld` from `auxF`, `D_u`, `ℬ_v`.
  have haOld_not_U1 : aOld ∉ U1 := by
    intro h
    rcases Finset.mem_union.mp h with hm | hsp
    · dsimp only [U0, aMaxVal] at hm; cases hmx : A.max with
      | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
      | coe m =>
        rw [hmx, WithBot.recBotCoe_coe] at hm
        have heq : aOld = m := by simpa using hm
        exact haOld_not_F' (heq ▸ mem_latAuxNodes_of_mem_latAuxBlock F'
          ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hmx)).1)
    · dsimp only [sPredVal] at hsp; cases hsp_eq : finsetStrictPred (latAuxBlock F' v) aOld with
      | none => rw [hsp_eq] at hsp; simp at hsp
      | some sp =>
        rw [hsp_eq] at hsp; have heq : aOld = sp := by simpa using hsp
        exact lt_irrefl aOld (heq ▸ (finsetStrictPred_eq_some_iff.mp hsp_eq).2.1)
  have hsame_sig : ∀ x ∈ latAuxNodes F', x ∉ U1 → latSigma F' x = latSigma S.F x := by
    intro x hxF' hxU1
    have hnot_sp : sPredVal ≠ some x := fun h => hxU1 (Finset.mem_union_right _ (by simp [h]))
    by_cases hxA : x ∈ A
    · by_cases hhas : ∃ c ∈ A, x < c
      · exact hR_empty x hxA hhas
      · obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨x, hxA⟩
        have hxm : x = m := le_antisymm (Finset.le_max_of_eq hxA hm)
          (not_lt.mp fun hlt => hhas ⟨m, Finset.mem_of_max hm, hlt⟩)
        exact (hxU1 (Finset.mem_union_left _
          (by dsimp only [U0, aMaxVal]; rw [hm, WithBot.recBotCoe_coe]; simp [hxm]))).elim
    · exact hcut_aff.2.1 x hxF' hxA hnot_sp
  have hdel_aux : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv S.F U2)
      (lcAux (.delSingleton aOld))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U1 then none else latSigma F' x) ∧
        (∀ x, e'.1.weight x = if x ∈ U1 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e'.2.1.setAt x = S.F.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (fun _ => logBound S.totalLabels) :=
    lcAux_costHoare _ _ _ _ fun e hi_e => by
      obtain ⟨hverts, hpar, hwt, hD, hB, hH⟩ := hi_e
      have ha_v : aOld ∈ e.1.forest.verts := hverts ▸ haOld_F
      have ha_r : e.1.forest.parent aOld = none := by rw [hpar aOld]; simp [U2]
      have ha_leaf : ∀ x, e.1.forest.parent x ≠ some aOld := by
        intro x hx; rw [hpar x] at hx
        by_cases hxU2 : x ∈ U2
        · simp [hxU2] at hx
        · simp only [hxU2, ↓reduceIte] at hx
          rcases lat_delLabel_only_children S.F F' hpu hBu_eq hlab_back hBv_eq hx with hm | hsp
          · exact hxU2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (by dsimp only [U0, aMaxVal]; rw [hm, WithBot.recBotCoe_coe]; simp)))
          · exact hxU2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (by dsimp only [sPredVal]; rw [hsp]; simp)))
      obtain ⟨hdv, hdp, hdw⟩ := e.1.delSingleton_of_leaf ha_leaf
      refine ⟨⟨ha_v, ha_r, ha_leaf⟩, ⟨?_, fun x => ?_, fun x => ?_, hD, hB, hH⟩,
        by rw [dwfCharge_eq_logBound, hverts, latAuxNodes_card]⟩
      · rw [dwfStep_delSingleton]; dsimp only [aOld]; rw [hdv, hverts, hcut_aff.1]
      · rw [dwfStep_delSingleton]; rw [hdp x, hpar x]
        by_cases hxa : x = aOld
        · subst hxa; simp [haOld_not_U1, latSigma_of_notMem F' haOld_not_F']
        · simp only [hxa, ↓reduceIte]
          by_cases hxU1 : x ∈ U1
          · simp [hxU1, U2]
          · have hxU2 : x ∉ U2 := by simp [U2, hxa, hxU1]
            simp only [hxU1, hxU2, ↓reduceIte]
            by_cases hxF' : x ∈ latAuxNodes F'
            · exact (hsame_sig x hxF' hxU1).symm
            · have hxF : x ∉ latAuxNodes S.F := fun h =>
                hxF' (hcut_aff.1 ▸ Finset.mem_erase.mpr ⟨hxa, h⟩)
              rw [latSigma_of_notMem S.F hxF, latSigma_of_notMem F' hxF']
      · rw [dwfStep_delSingleton]; rw [hdw x, hwt x]
        by_cases hxa : x = aOld
        · subst hxa
          have hw0 : (WeightedRootedForest.ofLatAuxForest F').weight aOld = 0 := by
            change (match latSigma F' aOld with | none => 0 | some _ => _) = 0
            rw [latSigma_of_notMem F' haOld_not_F']
          simp only [haOld_not_U1, ↓reduceIte, hw0]
        · simp only [hxa, ↓reduceIte]
          by_cases hxU1 : x ∈ U1
          · simp [hxU1, U2]
          · have hxU2 : x ∉ U2 := by simp [U2, hxa, hxU1]
            simp only [hxU1, hxU2, ↓reduceIte]
            by_cases hxF' : x ∈ latAuxNodes F'
            · exact (ofLatAuxForest_weight_eq_of_sigma_eq F' S.F hxF'
                (fun y hy => (hpar_nodes' y hy).symm) (hsame_sig x hxF' hxU1)).symm
            · have hxF : x ∉ latAuxNodes S.F := fun h =>
                hxF' (hcut_aff.1 ▸ Finset.mem_erase.mpr ⟨hxa, h⟩)
              change (match latSigma S.F x with | none => 0 | some _ => _) =
                (match latSigma F' x with | none => 0 | some _ => _)
              rw [latSigma_of_notMem S.F hxF, latSigma_of_notMem F' hxF']
  have hdel_D : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U1 then none else latSigma F' x) ∧
        (∀ x, e.1.weight x = if x ∈ U1 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e.2.1.setAt x = S.F.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (lcDictD (.delete u ℓ α))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U1 then none else latSigma F' x) ∧
        (∀ x, e'.1.weight x = if x ∈ U1 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e'.2.1.setAt x = F'.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (fun _ => 4 * logBound S.totalLabels) :=
    lcDictD_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, fun x => ?_, h5, h6⟩, ?_⟩
      · rw [latDictStep_delete]
        rw [LatencyDictFamilyState.deletePair_setAt, h4 u, h4 x, hD' x]; by_cases hxu : x = u
        · subst hxu; simp [hlab]
        · simp [hxu]
      · rw [latDictCharge_delete, h4 u]
        exact Nat.mul_le_mul_left 4 (logBound_mono (card_latLabels_le S.F u))
  have hdel_B : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U1 then none else latSigma F' x) ∧
        (∀ x, e.1.weight x = if x ∈ U1 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e.2.1.setAt x = F'.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (lcDictB (.delete v aOld))
      (fun _ e' => latCopySubforestInv F' U1 e') (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, h4, fun x => ?_, fun x => ?_⟩, ?_⟩
      · rw [avlDictStep_delete]
        rw [AVLDictFamilyState.deleteKey_setAt, h5 v, h5 x, hB' x]
        convert rfl
      · rw [h6 x]; ext y; simp only [Finset.mem_filter, mem_latHeads_iff]
        constructor
        · rintro ⟨⟨hyB, hyhead⟩, hyU2⟩
          have hy_ne : y ≠ aOld := fun h => hyU2 (h ▸ Finset.mem_insert_self _ _)
          have hyU1 : y ∉ U1 := fun h => hyU2 (Finset.mem_insert_of_mem h)
          have hyB' : y ∈ latAuxBlock F' x := by
            rw [hB' x]; by_cases hxv : x = v
            · subst hxv; simp only [↓reduceIte]; exact Finset.mem_erase.mpr ⟨hy_ne, hyB⟩
            · simp only [hxv, ↓reduceIte]; exact hyB
          have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
          have hyF : y ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F hyB
          exact ⟨⟨hyB', (latIsHead_iff_of_sigma_eq F' S.F hyF' hyF
            (fun z hz => (hpar_nodes' z hz).symm) (hsame_sig y hyF' hyU1)).mpr hyhead⟩, hyU1⟩
        · rintro ⟨⟨hyB', hyhead'⟩, hyU1⟩
          have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
          have hy_ne : y ≠ aOld := fun h => haOld_not_F' (by rwa [← h])
          have hyU2 : y ∉ U2 := by simp [U2, hy_ne, hyU1]
          have hyB : y ∈ latAuxBlock S.F x := by
            rw [hB' x] at hyB'; by_cases hxv : x = v
            · subst hxv; simp only [↓reduceIte] at hyB'; exact (Finset.mem_erase.mp hyB').2
            · simp only [hxv, ↓reduceIte] at hyB'; exact hyB'
          have hyF : y ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F hyB
          exact ⟨⟨hyB, (latIsHead_iff_of_sigma_eq F' S.F hyF' hyF
            (fun z hz => (hpar_nodes' z hz).symm) (hsame_sig y hyF' hyU1)).mp hyhead'⟩, hyU2⟩
      · rw [avlDictCharge_delete, h5 v]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F v))
  refine costHoare_seq hdel_aux (next := fun _ => 20 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hdel_D (next := fun _ => 16 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hdel_B (next := fun _ => 14 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 3: link `sPredVal` and `aMaxVal`.
  have hsp_not_U0 : ∀ sp, sPredVal = some sp → sp ∉ U0 := by
    intro sp hsp hm
    have hsp_par : F'.forest.parent sp.vertex = some v :=
      ((mem_latAuxBlock_iff F').mp (finsetStrictPred_eq_some_iff.mp hsp).1).1
    dsimp only [U0, aMaxVal] at hm; cases hmx : A.max with
    | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
    | coe m =>
      rw [hmx, WithBot.recBotCoe_coe] at hm
      have heq : sp = m := by simpa using hm
      have hsp_u : F'.forest.parent sp.vertex = some u :=
        ((mem_latAuxBlock_iff F').mp
          ((mem_latAffectedBlock_iff F').mp (heq ▸ Finset.mem_of_max hmx)).1).1
      rw [hsp_par] at hsp_u; exact huv (Option.some.inj hsp_u).symm
  have hgv' : F'.forest.parent v = gv := by
    rw [hfor', RootedForest.parent_cut]; simp [huv.symm, hgv]
  have hpu_none' : F'.forest.parent u = none := by rw [hfor', RootedForest.parent_cut]; simp
  have hl1 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U1)
      (doOpt sPredVal fun sp => latCopyLinkFromDict sp v gv)
      (fun _ e' => latCopySubforestInv F' U0 e') (fun _ => 7 * logBound S.totalLabels) := by
    dsimp only [U1]
    cases hsp : sPredVal with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB' : sp ∈ latAuxBlock F' v := (finsetStrictPred_eq_some_iff.mp hsp).1
      have h := latCopyLinkFromDict_spec F' (U0 ∪ {sp}) sp v gv
        (mem_latAuxNodes_of_mem_latAuxBlock F' hspB') (by simp)
        ((mem_latAuxBlock_iff F').mp hspB').1 hgv'
      have hset : (U0 ∪ {sp}).erase sp = U0 := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h0 | rfl⟩
          · exact h0
          · exact (hne rfl).elim
        · intro hx; exact ⟨fun heq => hsp_not_U0 sp hsp (heq ▸ hx), Or.inl hx⟩
      rw [hset] at h
      exact h.consequence (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  have hl2 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U0)
      (doOpt aMaxVal fun aMax => latCopyLinkFromDict aMax u none)
      (fun _ e' => latCopyInv F' e') (fun _ => 7 * logBound S.totalLabels) := by
    dsimp only [U0, aMaxVal]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ hi =>
        latCopySubforestInv_empty hi).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmB' : m ∈ latAuxBlock F' u :=
        ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hm)).1
      have h := latCopyLinkFromDict_spec F' {m} m u none
        (mem_latAuxNodes_of_mem_latAuxBlock F' hmB') (by simp)
        ((mem_latAuxBlock_iff F').mp hmB').1 hpu_none'
      rw [Finset.erase_singleton] at h
      exact h.consequence (fun _ h => h)
        (fun _ _ hi => latCopySubforestInv_empty hi) (fun _ _ => by omega)
  exact costHoare_seq hl1 hl2 (fun _ _ _ _ => by omega)

end LatencyCopyCut

end Papers.arxiv_2409_18750
