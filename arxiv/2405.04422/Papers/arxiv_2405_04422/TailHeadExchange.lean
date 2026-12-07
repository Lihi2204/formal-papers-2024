module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04422.HeadTailExchange

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Local Tail/Head Exchange and Non-Vacuity Witness

This module completes the adjacent tail/head endpoint exchange of Lemma 1.9
of Graff's `Homotopybraidtorsion.tex` (`endsexchange.pdf`) and supplies the joint
`3`-strand non-vacuity witness:

1. **`WTreeUnion.homotopySurgery_tailHeadExchange`**: commuting an adjacent tail `.tail k₂ idx`
   past `.head k₁` on strand `s` moves `.head k₁` above `.tail k₂ idx` and introduces the
   root-twisted grafted tree `(ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot`, preserving
   `homotopySurgery` in `HomotopyWeldedBraidGroup n` with zero strand-disjointness restrictions.
2. **Non-vacuity witness (`interleavedUnionThree`, `interleavedUnionThree_witness`)**: concrete
   `3`-strand union of two adjacent degree-`1` $w$-arrows sharing strand `1`, verifying `Valid`,
   `homotopySurgery ≠ 1`, `homotopySurgery_headTailExchange`, `homotopySurgery_tailHeadExchange`,
   and the degree addition law.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup ReducedFreeGroup

section TailHeadExchangeSection

namespace WTreeUnion

/-- Exchanging an adjacent tail `.tail k₂ idx` and head `.head k₁` on strand `s` preserves
`homotopySurgery` in `HomotopyWeldedBraidGroup n` (Lemma 1.9). -/
theorem homotopySurgery_tailHeadExchange {n : ℕ} {U : WTreeUnion n} (hU : U.Valid)
    {k₂ idx k₁ : ℕ} {s : Fin n} {pre post : List WTreeEndpoint}
    (hstr : U.strands s = pre ++ .tail k₂ idx :: .head k₁ :: post) :
    (U.tailHeadExchange k₂ idx k₁ s pre post).homotopySurgery = U.homotopySurgery := by
  have hUv := (valid_iff).mp hU
  have hk1 : k₁ < U.trees.length := hUv.2.2 s (.head k₁) (by simp [hstr])
  rcases hUv.2.2 s (.tail k₂ idx) (by simp [hstr]) with ⟨hk2, hidx⟩
  set U' := U.tailHeadExchange k₂ idx k₁ s pre post
  set m := U.trees.length
  set T₁ := U.trees[k₁]
  set T₂ := U.trees[k₂]
  have hT1 : U.trees[k₁]?.getD ⟨s, .left, .leaf s .left 0⟩ = T₁ := by
    simp [List.getElem?_eq_getElem hk1, T₁]
  have hT2 : U.trees[k₂]?.getD ⟨s, .left, .leaf s .left 0⟩ = T₂ := by
    simp [List.getElem?_eq_getElem hk2, T₂]
  have hs_tail : T₂.tails[idx] = s := by
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have hpos : 0 < (U.strands s).count (.tail k₂ idx) := List.count_pos_iff.mpr (by simp [hstr])
    by_contra hne
    have hne' : s ≠ U.trees[k₂].tails[idx] := fun h ↦ hne (by simpa [T₂] using h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h)] at hcnt; omega
  have hnot_tail_pre : .tail k₂ idx ∉ pre := by
    intro hmem
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have h2 : 2 ≤ (U.strands s).count (.tail k₂ idx) := by
      rw [hstr, List.count_append, List.count_cons_self]
      have hp := List.count_pos_iff.mpr hmem
      omega
    split_ifs at hcnt <;> omega
  have hnot_tail_post : .tail k₂ idx ∉ post := by
    intro hmem
    have hcnt := hUv.2.1 k₂ hk2 idx hidx s
    have h2 : 2 ≤ (U.strands s).count (.tail k₂ idx) := by
      rw [hstr, List.count_append, List.count_cons_self, List.count_cons_of_ne (by simp)]
      have hp := List.count_pos_iff.mpr hmem
      omega
    split_ifs at hcnt <;> omega
  set acc_pre := strandBotAcc U (fixedEnv U) (of s) pre
  set c₁ := evalTreeAt U (fixedEnv U) k₁
  have hacc_pre_cl : acc_pre ∈ conjClosure s :=
    strandBotAcc_mem_conjClosure U (fixedEnv U) s pre (of s) (of_mem_conjClosure s)
  have hfixed_k2_idx : fixedEnv U k₂ idx = acc_pre := by
    have hacc : strandTailAcc? U (fixedEnv U) k₂ idx (of s) (U.strands s) = some acc_pre := by
      rw [hstr, strandTailAcc?_append,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre (of s) hnot_tail_pre]
      simp [strandTailAcc?_tail, acc_pre]
    have hs_tail' : U.trees[k₂].tails[idx] = s := hs_tail
    simpa [hs_tail'] using unionStep_fixed_some U k₂ idx hk2 hidx acc_pre
      (by simpa [hs_tail'] using hacc)
  have hcomm_self : k₁ = k₂ → c₁⁻¹ * acc_pre * c₁ = acc_pre := fun heq ↦ by
    have hc1_cl : c₁ ∈ conjClosure s := by
      have hmem : s ∈ T₁.tails := by rw [← hs_tail]; simp [T₁, T₂, heq]
      simpa [c₁, evalTreeAt_def, List.getElem?_eq_getElem hk1, T₁] using
        evalTree_mem_conjClosure T₁ (fixedEnv U k₁)
          (fun j hj ↦ fixedEnv_mem_conjClosure U k₁ j hk1 hj) s hmem
    have hcomm : c₁ * acc_pre = acc_pre * c₁ := commute_of_mem_conjClosure s hc1_cl hacc_pre_cl
    calc c₁⁻¹ * acc_pre * c₁ = c₁⁻¹ * (acc_pre * c₁) := by rw [mul_assoc]
      _ = c₁⁻¹ * (c₁ * acc_pre) := by rw [hcomm]
      _ = acc_pre := by group
  let env' : ℕ → ℕ → ReducedFreeGroup n := fun r j ↦
    if r = m then
      if j < idx then fixedEnv U k₂ j
      else if j < idx + T₁.tails.length then fixedEnv U k₁ (j - idx)
      else if j = idx + T₁.tails.length then acc_pre
      else fixedEnv U k₂ (j - T₁.tails.length)
    else if r = k₂ ∧ j = idx then c₁⁻¹ * acc_pre * c₁
    else fixedEnv U r j
  have heval_k1 : evalTreeAt U' env' k₁ = c₁ := by
    have hget' : U'.trees[k₁]? = some T₁ := by
      simp [U', tailHeadExchange_trees, List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1,
        T₁]
    have hget0 : U.trees[k₁]? = some T₁ := List.getElem?_eq_getElem hk1
    simp only [c₁, evalTreeAt_def, hget', hget0]
    apply evalTree_congr
    intro j _
    by_cases hkk : k₁ = k₂
    · by_cases hji : j = idx
      · subst hji; simp [env', hkk, hk2.ne, hcomm_self hkk, hfixed_k2_idx]
      · simp [env', hk1.ne, hji]
    · simp [env', hk1.ne, hkk]
  have heval_lt : ∀ r < m, r ≠ k₂ → evalTreeAt U' env' r = evalTreeAt U (fixedEnv U) r := by
    intro r hr hne
    have hget' : U'.trees[r]? = some U.trees[r] := by
      simp [U', tailHeadExchange_trees, List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    have hget0 : U.trees[r]? = some U.trees[r] := List.getElem?_eq_getElem hr
    simp only [evalTreeAt_def, hget', hget0]
    apply evalTree_congr
    intro j _
    simp [env', hr.ne, hne]
  have heval_k2m : evalTreeAt U' env' k₂ * evalTreeAt U' env' m = evalTreeAt U (fixedEnv U) k₂ := by
    have hget_k2' : U'.trees[k₂]? = some T₂ := by
      simp [U', tailHeadExchange_trees, List.getElem?_append_left hk2, List.getElem?_eq_getElem hk2,
        T₂]
    have hget_k2 : U.trees[k₂]? = some T₂ := List.getElem?_eq_getElem hk2
    have hget_m' : U'.trees[m]? = some (ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot := by
      simp only [U', tailHeadExchange_trees]
      rw [show m = U.trees.length from rfl, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      simp [hT1, hT2]
    have hnorm_k1 : evalTreeAt U (fixedEnv U) k₁ = evalTree T₁ (fixedEnv U k₁) := by
      simp [evalTreeAt_def, List.getElem?_eq_getElem hk1, T₁]
    have hgraft := evalTree_graftTreeAt T₁ T₂ idx hidx (fixedEnv U k₁) (fixedEnv U k₂) (env' k₂)
      (fun j hj ↦ fixedEnv_mem_conjClosure U k₁ j hk1 hj)
      (fun j _ hji ↦ by simp [env', hk2.ne, hji])
      (fun j hj ↦ fixedEnv_mem_conjClosure U k₂ j hk2 hj)
      (by simp [env', hk2.ne, hfixed_k2_idx, hnorm_k1, c₁])
    have hm_eq : evalBranch (env' m) 0 ((ImmersedWTree.graftTreeAt idx T₁ T₂).toWTree.body) =
        evalBranch (fun j ↦
          if j < idx then fixedEnv U k₂ j
          else if j < idx + T₁.tails.length then fixedEnv U k₁ (j - idx)
          else fixedEnv U k₂ (j - T₁.tails.length)) 0
          ((ImmersedWTree.graftTreeAt idx T₁ T₂).toWTree.body) := by
      apply evalBranch_congr
      intro j _ _
      simp only [env', ↓reduceIte]
      by_cases h1 : j < idx
      · simp [h1]
      · by_cases h2 : j < idx + T₁.tails.length
        · simp [h1, h2]
        · by_cases h3 : j = idx + T₁.tails.length
          · subst h3; simp [h1, hfixed_k2_idx]
          · simp [h1, h2, h3]
    have heval_m_eq : evalTree (ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot (env' m) =
        (evalTree T₂ (env' k₂))⁻¹ * evalTree T₂ (fixedEnv U k₂) := by
      rw [evalTree_twistRoot, evalTree_def, hm_eq, ← evalTree_def, hgraft]
      group
    simp only [evalTreeAt_def, hget_k2', hget_k2, hget_m']
    rw [heval_m_eq]
    group
  have hbound : ∀ t (e : WTreeEndpoint), e ∈ U.strands t → e.treeIdx < m := fun t e he ↦ by
    have h := hUv.2.2 t e he
    cases e with
    | head r => simpa using h
    | tail r j => simpa using h.1
  have hbound_pre : ∀ e ∈ pre, e.treeIdx < m := fun e he ↦ hbound s e (by simp [hstr, he])
  have hbound_post : ∀ e ∈ post, e.treeIdx < m := fun e he ↦ hbound s e (by simp [hstr, he])
  have hlen1_pos : 0 < T₁.tails.length := by
    rw [ImmersedWTree.tails_eq_toWTree, WTree.tails_def, WTreeBranch.length_tails]
    exact Nat.succ_pos _
  rcases ht_flat_core U U' env' k₁ k₂ m T₁.tails.length T₂.tails.length idx hidx hlen1_pos
      heval_lt heval_k2m with
    ⟨hbot_flat, htail_flat_lt, htail_flat_m_idx, htail_flat_m⟩
  set mid : List WTreeEndpoint :=
    [.tail m (idx + T₁.tails.length)] ++
      (if k₁ = k₂ then [.tail m (idx + idx)] else []) ++ [.head k₁, .tail k₂ idx] ++
      (if k₁ = k₂ then [.head m] else [])
  have hU'_s : U'.strands s =
      pre.flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) ++ mid ++
      post.flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) := by
    simp [U', tailHeadExchange_strands, hT1, hT2, m, mid]
  have hU'_ne : ∀ t, t ≠ s → U'.strands t =
      (U.strands t).flatMap (insertHTEndpoints k₁ k₂ m T₁.tails.length T₂.tails.length idx) :=
    fun t hts ↦ by simp [U', tailHeadExchange_strands, hT1, hT2, m, hts]
  have hmid_bot : ∀ acc, strandBotAcc U' env' acc mid = c₁⁻¹ * acc * c₁ := by
    intro acc
    by_cases heq : k₁ = k₂
    · subst heq
      simp only [mid, ↓reduceIte, strandBotAcc_append, strandBotAcc_tail, strandBotAcc_head,
        strandBotAcc_nil]
      calc (evalTreeAt U' env' m)⁻¹ *
            ((evalTreeAt U' env' k₁)⁻¹ * acc * evalTreeAt U' env' k₁) * evalTreeAt U' env' m
          = (evalTreeAt U' env' k₁ * evalTreeAt U' env' m)⁻¹ * acc *
              (evalTreeAt U' env' k₁ * evalTreeAt U' env' m) := by group
        _ = (evalTreeAt U (fixedEnv U) k₁)⁻¹ * acc * evalTreeAt U (fixedEnv U) k₁ := by
              rw [heval_k2m]
        _ = c₁⁻¹ * acc * c₁ := rfl
    · simp only [mid, heq, ↓reduceIte, strandBotAcc_append, strandBotAcc_tail, strandBotAcc_head,
        strandBotAcc_nil, heval_lt k₁ hk1 heq, c₁]
  have hmid_tail_lt : ∀ r i acc (hr : r < m) (hne : ¬ (r = k₂ ∧ i = idx)),
      strandTailAcc? U' env' r i acc mid = none := by
    intro r i acc hr hne
    have hne' : ¬ (k₂ = r ∧ idx = i) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
    by_cases heq : k₁ = k₂ <;>
      simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
        strandTailAcc?_eq_none_of_isEmpty, hne', hr.ne.symm]
  have hbot_s : ∀ acc, strandBotAcc U' env' acc (U'.strands s) =
      strandBotAcc U (fixedEnv U) acc (U.strands s) := fun acc ↦ by
    rw [hU'_s, hstr]
    simp only [strandBotAcc_append, hbot_flat pre acc hbound_pre, hmid_bot, strandBotAcc_tail,
      strandBotAcc_head, hbot_flat post _ hbound_post, c₁]
  have htail_s_lt : ∀ r i acc (hr : r < m),
      strandTailAcc? U' env' r i acc (U'.strands s) =
        if r = k₂ ∧ i = idx then
          some (c₁⁻¹ * strandBotAcc U (fixedEnv U) acc pre * c₁)
        else strandTailAcc? U (fixedEnv U) r i acc (U.strands s) := by
    intro r i acc hr
    rw [hU'_s, hstr]
    by_cases hmatch : r = k₂ ∧ i = idx
    · rw [hmatch.1, hmatch.2]
      have hr_k2 : k₂ < m := hk2
      simp only [strandTailAcc?_append, strandBotAcc_append,
        htail_flat_lt k₂ idx hr_k2 pre acc hbound_pre, hbot_flat pre acc hbound_pre,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre acc hnot_tail_pre]
      by_cases heq : k₁ = k₂
      · simp [mid, eq_true heq, strandTailAcc?_tail, strandTailAcc?_head, hr_k2.ne.symm, heval_k1]
      · simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head, hr_k2.ne.symm, heval_k1]
    · simp only [hmatch, strandTailAcc?_append, strandBotAcc_append,
        htail_flat_lt r i hr pre acc hbound_pre, hbot_flat pre acc hbound_pre]
      cases strandTailAcc? U (fixedEnv U) r i acc pre with
      | some _ => rfl
      | none =>
          have hne' : ¬ (k₂ = r ∧ idx = i) := fun ⟨h1, h2⟩ ↦ hmatch ⟨h1.symm, h2.symm⟩
          rw [hmid_tail_lt r i _ hr hmatch, hmid_bot]
          simp only [strandTailAcc?_tail, strandTailAcc?_head, hne', ↓reduceIte]
          exact htail_flat_lt r i hr post _ hbound_post
  have htail_s_m_idx : strandTailAcc? U' env' m (idx + T₁.tails.length) (of s) (U'.strands s) =
      some acc_pre := by
    rw [hU'_s]
    simp only [strandTailAcc?_append,
      htail_flat_m_idx pre (of s) hbound_pre hnot_tail_pre,
      hbot_flat pre (of s) hbound_pre]
    simp [mid, acc_pre, strandTailAcc?_tail]
  have htail_s_m : ∀ i (hi : i < T₂.tails.length + T₁.tails.length)
      (hne_idx : i ≠ idx + T₁.tails.length),
      strandTailAcc? U' env' m i (of s) (U'.strands s) =
        if k₁ = k₂ ∧ i = idx + idx then some acc_pre
        else if i < idx then strandTailAcc? U (fixedEnv U) k₂ i (of s) (U.strands s)
        else if i < idx + T₁.tails.length then
          strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of s) (U.strands s)
        else strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of s) (U.strands s) := by
    intro i hi hne_idx
    have hnot_pre : k₁ = k₂ → .tail k₂ idx ∉ pre := fun _ ↦ hnot_tail_pre
    have hnot_post : k₁ = k₂ → .tail k₂ idx ∉ post := fun _ ↦ hnot_tail_post
    rw [hU'_s]
    by_cases hself : k₁ = k₂ ∧ i = idx + idx
    · rcases hself with ⟨heq, rfl⟩
      have hlen12 : T₁.tails.length = T₂.tails.length := by simp [T₁, T₂, heq]
      have hi1 : ¬ idx + idx < idx := by omega
      have hi2 : idx + idx < idx + T₁.tails.length := by omega
      rw [strandTailAcc?_append, strandTailAcc?_append,
        htail_flat_m (idx + idx) hi hne_idx pre (of s) hbound_pre hnot_pre,
        hbot_flat pre (of s) hbound_pre]
      simp only [heq, hi1, hi2, ↓reduceIte, Nat.add_sub_cancel,
        strandTailAcc?_eq_none_of_not_mem U (fixedEnv U) k₂ idx pre (of s) hnot_tail_pre]
      simp [mid, heq, acc_pre, strandTailAcc?_tail]
    · simp only [hself, ↓reduceIte, strandTailAcc?_append, strandBotAcc_append,
        htail_flat_m i hi hne_idx pre (of s) hbound_pre hnot_pre,
        hbot_flat pre (of s) hbound_pre]
      have hmid_none : ∀ a, strandTailAcc? U' env' m i a mid = none := fun a ↦ by
        by_cases heq : k₁ = k₂
        · have hne2 : idx + idx ≠ i := fun h ↦ hself ⟨heq, h.symm⟩
          simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
            strandTailAcc?_eq_none_of_isEmpty, hk2.ne, hne_idx.symm, hne2]
        · simp [mid, heq, strandTailAcc?_tail, strandTailAcc?_head,
            strandTailAcc?_eq_none_of_isEmpty, hk2.ne, hne_idx.symm]
      by_cases h1 : i < idx
      · have hne_i : idx ≠ i := by omega
        simp only [h1, ↓reduceIte]
        rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
        cases strandTailAcc? U (fixedEnv U) k₂ i (of s) pre with
        | some _ => rfl
        | none =>
            simp only [strandTailAcc?_tail, strandTailAcc?_head, hne_i, and_false, ↓reduceIte, c₁]
            simpa [h1] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
      · by_cases h2 : i < idx + T₁.tails.length
        · have hne_pair : ¬ (k₂ = k₁ ∧ idx = i - idx) := fun ⟨hA, hB⟩ ↦
            hself ⟨hA.symm, by omega⟩
          simp only [h1, h2, ↓reduceIte]
          rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
          cases strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of s) pre with
          | some _ => rfl
          | none =>
              simp only [strandTailAcc?_tail, strandTailAcc?_head, hne_pair, ↓reduceIte, c₁]
              simpa [h1, h2] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
        · have hne_sub : idx ≠ i - T₁.tails.length := fun hB ↦ hne_idx (by omega)
          simp only [h1, h2, ↓reduceIte]
          rw [hmid_none, hmid_bot, hstr, strandTailAcc?_append]
          cases strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of s) pre with
          | some _ => rfl
          | none =>
              simp only [strandTailAcc?_tail, strandTailAcc?_head, hne_sub, and_false, ↓reduceIte,
                c₁]
              simpa [h1, h2] using htail_flat_m i hi hne_idx post _ hbound_post hnot_post
  have hstep : unionStep U' env' = env' := by
    funext r i
    by_cases hrm : r = m
    · subst hrm
      set Tnew := (ImmersedWTree.graftTreeAt idx T₁ T₂).twistRoot
      have hget : U'.trees[m]? = some Tnew := by
        simp only [U', tailHeadExchange_trees, Tnew]
        rw [show m = U.trees.length from rfl, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero]
        simp [hT1, hT2]
      simp only [unionStep_def, hget]
      split_ifs with hi
      · have hi' : i < T₂.tails.length + T₁.tails.length := by
          simpa [Tnew, tails_twistRoot, length_tails_graftTreeAt T₁ T₂ hidx] using hi
        by_cases h1 : i < idx
        · have htail_eq : Tnew.tailAt i = T₂.tailAt i := by
            have hlt : i < (T₂.tails.take idx).length := by simp [List.length_take]; omega
            simp only [ImmersedWTree.tailAt_eq, Tnew, tails_twistRoot,
              tails_graftTreeAt T₁ T₂ hidx]
            rw [List.getElem?_append_left (by simp [List.length_append]; omega),
              List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
              List.getElem?_eq_getElem (by omega : i < T₂.tails.length), List.getElem_take,
              Option.getD_some, Option.getD_some]
          rw [htail_eq]
          set t := T₂.tailAt i
          have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
              strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t) := by
            by_cases hts : t = s
            · subst hts
              have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hns : ¬ (k₁ = k₂ ∧ i = idx + idx) := by omega
              rw [htail_s_m i hi' hne_idx]; simp [hns, h1]
            · rw [hU'_ne t hts]
              have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                  simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                have hp := List.count_pos_iff.mpr hmem
                omega
              rw [htail_flat_m i hi' hne_idx (U.strands t) (of t) (hbound t) hnot_t]; simp [h1]
          have hrhs : env' m i =
              (strandTailAcc? U (fixedEnv U) k₂ i (of t) (U.strands t)).getD (of t) := by
            simp only [env', ↓reduceIte, h1]
            have hfix : fixedEnv U k₂ i = unionStep U (fixedEnv U) k₂ i :=
              (congrFun (congrFun (unionStep_fixedEnv U) k₂) i).symm
            rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
            change (if i < T₂.tails.length then _ else 1) = _
            simp only [(by omega : i < T₂.tails.length), ↓reduceIte]; rfl
          rw [hst_eq, ← hrhs]
        · by_cases h2 : i < idx + T₁.tails.length
          · have htail_eq : Tnew.tailAt i = T₁.tailAt (i - idx) := by
              have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
              simp only [ImmersedWTree.tailAt_eq, Tnew, tails_twistRoot,
                tails_graftTreeAt T₁ T₂ hidx]
              rw [List.getElem?_append_left (by simp [List.length_append, htake]; omega),
                List.getElem?_append_right (by rw [htake]; omega), htake]
              simp only [List.getElem?_eq_getElem (by omega : i - idx < T₁.tails.length),
                Option.getD_some]
            rw [htail_eq]
            set t := T₁.tailAt (i - idx)
            by_cases hself : k₁ = k₂ ∧ i = idx + idx
            · have hi_self : i = idx + idx := hself.2
              subst hi_self
              have ht_s : t = s := by
                have heq := hself.1
                have hi_eq : idx + idx - idx = idx := Nat.add_sub_cancel idx idx
                have hidx1 : idx < T₁.tails.length := by simpa [T₁, T₂, heq] using hidx
                rw [show t = T₁.tailAt (idx + idx - idx) from rfl, hi_eq,
                  ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx1, Option.getD_some]
                simp only [T₁, heq]
                exact hs_tail
              rw [ht_s]
              have hne_idx : idx + idx ≠ idx + T₁.tails.length := by omega
              have hst := htail_s_m (idx + idx) hi' hne_idx
              simp only [hself, true_and, ↓reduceIte] at hst
              rw [hst, Option.getD_some]
              simp only [env', ↓reduceIte, h1, h2]
              have hsub_eq : idx + idx - idx = idx := Nat.add_sub_cancel idx idx
              rw [hsub_eq, hself.1, hfixed_k2_idx]
            · have hne_idx : i ≠ idx + T₁.tails.length := by omega
              have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
                  strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of t) (U.strands t) := by
                by_cases hts : t = s
                · subst hts
                  rw [htail_s_m i hi' hne_idx]; simp [hself, h1, h2]
                · rw [hU'_ne t hts]
                  have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                    have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                    have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                      simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                    have hp := List.count_pos_iff.mpr hmem
                    omega
                  rw [htail_flat_m i hi' hne_idx (U.strands t) (of t) (hbound t) hnot_t]
                  simp [h1, h2]
              have hrhs : env' m i =
                  (strandTailAcc? U (fixedEnv U) k₁ (i - idx) (of t)
                    (U.strands t)).getD (of t) := by
                simp only [env', ↓reduceIte, h1, h2]
                have hfix : fixedEnv U k₁ (i - idx) = unionStep U (fixedEnv U) k₁ (i - idx) :=
                  (congrFun (congrFun (unionStep_fixedEnv U) k₁) (i - idx)).symm
                rw [hfix, unionStep_def, List.getElem?_eq_getElem hk1]
                change (if i - idx < T₁.tails.length then _ else 1) = _
                simp only [(by omega : i - idx < T₁.tails.length), ↓reduceIte]; rfl
              rw [hst_eq, ← hrhs]
          · by_cases h3 : i = idx + T₁.tails.length
            · subst h3
              have htail_eq : Tnew.tailAt (idx + T₁.tails.length) = s := by
                have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
                simp only [ImmersedWTree.tailAt_eq, Tnew, tails_twistRoot,
                  tails_graftTreeAt T₁ T₂ hidx]
                rw [List.getElem?_append_right (by simp [List.length_append, htake])]
                simp only [List.length_append, htake]
                rw [List.getElem?_drop, Nat.sub_self, Nat.add_zero,
                  List.getElem?_eq_getElem hidx, hs_tail]
                rfl
              rw [htail_eq, htail_s_m_idx, Option.getD_some]
              simp [env', h1]
            · have htail_eq : Tnew.tailAt i = T₂.tailAt (i - T₁.tails.length) := by
                have htake : (T₂.tails.take idx).length = idx := List.length_take_of_le hidx.le
                simp only [ImmersedWTree.tailAt_eq, Tnew, tails_twistRoot,
                  tails_graftTreeAt T₁ T₂ hidx]
                rw [List.getElem?_append_right (by simp [List.length_append, htake]; omega),
                  List.getElem?_drop]
                simp only [List.length_append, htake]
                have hsub : idx + (i - (idx + T₁.tails.length)) = i - T₁.tails.length := by omega
                rw [hsub]
                have hlt_len2 : i - T₁.tails.length < T₂.tails.length := by omega
                simp only [List.getElem?_eq_getElem hlt_len2, Option.getD_some]
              rw [htail_eq]
              set t := T₂.tailAt (i - T₁.tails.length)
              have hst_eq : strandTailAcc? U' env' m i (of t) (U'.strands t) =
                  strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of t) (U.strands t) := by
                by_cases hts : t = s
                · subst hts
                  have hns : ¬ (k₁ = k₂ ∧ i = idx + idx) := fun ⟨heq, hi_eq⟩ ↦ by
                    have hlen12 : T₁.tails.length = T₂.tails.length := by simp [T₁, T₂, heq]
                    omega
                  rw [htail_s_m i hi' h3]; simp [hns, h1, h2]
                · rw [hU'_ne t hts]
                  have hnot_t : k₁ = k₂ → .tail k₂ idx ∉ U.strands t := fun _ hmem ↦ by
                    have hne_st : t ≠ T₂.tails[idx] := by rw [hs_tail]; exact hts
                    have hcnt : (U.strands t).count (.tail k₂ idx) = 0 := by
                      simpa [T₂, hne_st] using hUv.2.1 k₂ hk2 idx hidx t
                    have hp := List.count_pos_iff.mpr hmem
                    omega
                  rw [htail_flat_m i hi' h3 (U.strands t) (of t) (hbound t) hnot_t]; simp [h1, h2]
              have hrhs : env' m i =
                  (strandTailAcc? U (fixedEnv U) k₂ (i - T₁.tails.length) (of t)
                    (U.strands t)).getD (of t) := by
                simp only [env', ↓reduceIte, h1, h2, h3]
                have hfix : fixedEnv U k₂ (i - T₁.tails.length) =
                    unionStep U (fixedEnv U) k₂ (i - T₁.tails.length) :=
                  (congrFun (congrFun (unionStep_fixedEnv U) k₂) (i - T₁.tails.length)).symm
                rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
                change (if i - T₁.tails.length < T₂.tails.length then _ else 1) = _
                simp only [(by omega : i - T₁.tails.length < T₂.tails.length), ↓reduceIte, T₂]
                rfl
              rw [hst_eq, ← hrhs]
      · have hi' : ¬ i < T₂.tails.length + T₁.tails.length := by
          simpa [Tnew, tails_twistRoot, length_tails_graftTreeAt T₁ T₂ hidx] using hi
        have h1 : ¬ i < idx := by omega
        have h2 : ¬ i < idx + T₁.tails.length := by omega
        have h3 : i ≠ idx + T₁.tails.length := by omega
        change 1 = env' m i
        simp only [env', ↓reduceIte, h1, h2, h3]
        have hfix : fixedEnv U k₂ (i - T₁.tails.length) =
            unionStep U (fixedEnv U) k₂ (i - T₁.tails.length) :=
          (congrFun (congrFun (unionStep_fixedEnv U) k₂) (i - T₁.tails.length)).symm
        rw [hfix, unionStep_def, List.getElem?_eq_getElem hk2]
        change _ = if i - T₁.tails.length < T₂.tails.length then _ else 1
        split_ifs
        · omega
        · rfl
    · by_cases hrlt : r < m
      · have hget : U'.trees[r]? = U.trees[r]? := by
          simp [U', tailHeadExchange_trees, List.getElem?_append_left hrlt]
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        by_cases hmatch : r = k₂ ∧ i = idx
        · rw [hmatch.1, hmatch.2]
          have htail_eq : T₂.tailAt idx = s := by
            simp [ImmersedWTree.tailAt_eq, List.getElem?_eq_getElem hidx, hs_tail]
          rw [unionStep_def, show U'.trees[k₂]? = some T₂ by
            simp [U', tailHeadExchange_trees, List.getElem?_append_left hk2,
              List.getElem?_eq_getElem hk2, T₂]]
          dsimp only
          simp only [hidx, ↓reduceIte, htail_eq, htail_s_lt k₂ idx (of s) hk2,
            env', hk2.ne, acc_pre, and_self, Option.getD_some]
        · conv_rhs => simp only [env', hrm, hmatch, ↓reduceIte]; rw [← hstep_r]
          simp only [unionStep_def, hget]
          cases hTr : U.trees[r]? with
          | none => rfl
          | some Tr =>
              dsimp only
              split_ifs with hi
              · set t := Tr.tailAt i
                by_cases hts : t = s
                · subst hts
                  rw [htail_s_lt r i (of t) hrlt,
                    ite_eq_right_iff.mpr fun h ↦ False.elim (hmatch h)]
                · rw [hU'_ne t hts, htail_flat_lt r i hrlt (U.strands t) (of t) (hbound t)]
              · rfl
      · have hgt : m < r := by omega
        have hrk2 : r ≠ k₂ := by omega
        have hget : U'.trees[r]? = none := List.getElem?_eq_none (by
          simp only [U', tailHeadExchange_trees, List.length_append, List.length_singleton]; omega)
        have hget0 : U.trees[r]? = none := List.getElem?_eq_none (by omega : U.trees.length ≤ r)
        have hstep_r : unionStep U (fixedEnv U) r i = fixedEnv U r i := by
          rw [unionStep_fixedEnv]
        conv_rhs => simp only [env', hrm, hrk2, false_and, ↓reduceIte]; rw [← hstep_r]
        simp [unionStep_def, hget, hget0]
  have hfixed : fixedEnv U' = env' := (eq_fixedEnv_of_unionStep_eq hstep).symm
  apply homotopySurgery_eq_of_strandBotAcc_eq
  intro t
  rw [hfixed]
  by_cases hts : t = s
  · subst hts; exact hbot_s (of t)
  · rw [hU'_ne t hts]; exact hbot_flat (U.strands t) (of t) (hbound t)

end WTreeUnion

/-! ### 3. Non-Vacuity Witness (`3`-Strand Interleaved Union) -/

/-- Concrete `3`-strand union of two degree-`1` $w$-arrows (`T₀`: `0 ← 1`, `T₁`: `1 ← 2`) whose
endpoints `.head 1` and `.tail 0 0` are adjacent along strand `1`. -/
def interleavedUnionThree : WTreeUnion 3 where
  trees := [⟨0, .left, .leaf 1 .left 0⟩, ⟨1, .left, .leaf 2 .left 0⟩]
  strands := ![ [.head 0], [.head 1, .tail 0 0], [.tail 1 0] ]

/-- The `3`-strand union `interleavedUnionThree` is `Valid`, nontrivial in
`HomotopyWeldedBraidGroup 3`, satisfies `headTailExchange`, and obeys the degree addition law. -/
theorem interleavedUnionThree_witness :
    interleavedUnionThree.Valid ∧
    interleavedUnionThree.homotopySurgery ≠ 1 ∧
    (interleavedUnionThree.headTailExchange 1 0 0 1 [] []).homotopySurgery =
      interleavedUnionThree.homotopySurgery ∧
    (ImmersedWTree.graftTreeAt (n := 3) 0 ⟨1, .left, .leaf 2 .left 0⟩
      ⟨0, .left, .leaf 1 .left 0⟩).degree = 2 := by
  have hstr : interleavedUnionThree.strands 1 = [] ++ .head 1 :: .tail 0 0 :: [] := rfl
  have hvalid : interleavedUnionThree.Valid := by
    rw [WTreeUnion.valid_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr t
      have hr' : r = 0 ∨ r = 1 := by simp [interleavedUnionThree] at hr; omega
      rcases hr' with rfl | rfl <;> fin_cases t <;> simp [interleavedUnionThree]
    · intro r hr j hj t
      have hr' : r = 0 ∨ r = 1 := by simp [interleavedUnionThree] at hr; omega
      rcases hr' with rfl | rfl <;>
        (have hj0 : j = 0 := by
           simp [interleavedUnionThree, ImmersedWTree.tails_eq_toWTree, WTree.tails_def] at hj
           omega
         subst hj0
         fin_cases t <;> simp [interleavedUnionThree, ImmersedWTree.tails_eq_toWTree,
           WTree.tails_def])
    · intro t e he
      fin_cases t
      · have he' : e = .head 0 := by simpa [interleavedUnionThree] using he
        subst he'; simp [interleavedUnionThree]
      · have he' : e = .head 1 ∨ e = .tail 0 0 := by simpa [interleavedUnionThree] using he
        rcases he' with rfl | rfl <;>
          simp [interleavedUnionThree, ImmersedWTree.tails_eq_toWTree, WTree.tails_def]
      · have he' : e = .tail 1 0 := by simpa [interleavedUnionThree] using he
        subst he'
        simp [interleavedUnionThree, ImmersedWTree.tails_eq_toWTree, WTree.tails_def]
  have hne : interleavedUnionThree.homotopySurgery ≠ 1 := by
    intro heq
    have hact : (evalTreeAt interleavedUnionThree (fixedEnv interleavedUnionThree) 0)⁻¹ * of 0 *
        evalTreeAt interleavedUnionThree (fixedEnv interleavedUnionThree) 0 = of 0 := by
      have h0 : artinRep 3 interleavedUnionThree.homotopySurgery (of 0) = of 0 := by
        rw [heq, map_one, MulAut.one_apply]
      rw [WTreeUnion.artinRep_homotopySurgery] at h0
      simpa [interleavedUnionThree, strandBotAcc_head, strandBotAcc_nil] using h0
    have ht0 : interleavedUnionThree.trees[0]? = some ⟨0, .left, .leaf 1 .left 0⟩ := rfl
    have ht1 : interleavedUnionThree.trees[1]? = some ⟨1, .left, .leaf 2 .left 0⟩ := rfl
    have hs1 : interleavedUnionThree.strands 1 = [.head 1, .tail 0 0] := rfl
    have hfix1 : fixedEnv interleavedUnionThree 1 0 = of 2 := by
      have hfix : fixedEnv interleavedUnionThree 1 0 =
          unionStep interleavedUnionThree (fixedEnv interleavedUnionThree) 1 0 :=
        (congrFun (congrFun (unionStep_fixedEnv interleavedUnionThree) 1) 0).symm
      rw [hfix, unionStep_def]
      simp [interleavedUnionThree, ImmersedWTree.tails_eq_toWTree, ImmersedWTree.tailAt_eq,
        WTree.tails_def, strandTailAcc?_tail]
    have hc1 : evalTreeAt interleavedUnionThree (fixedEnv interleavedUnionThree) 1 = of 2 := by
      simp [evalTreeAt_def, evalTree_def, ht1, evalBranch_leaf, hfix1]
    have hfix0 : fixedEnv interleavedUnionThree 0 0 = (of 2)⁻¹ * of 1 * of 2 := by
      have hfix : fixedEnv interleavedUnionThree 0 0 =
          unionStep interleavedUnionThree (fixedEnv interleavedUnionThree) 0 0 :=
        (congrFun (congrFun (unionStep_fixedEnv interleavedUnionThree) 0) 0).symm
      rw [hfix, unionStep_def, ht0]
      dsimp only
      simp [ImmersedWTree.tails_eq_toWTree, ImmersedWTree.tailAt_eq, WTree.tails_def, hs1,
        strandTailAcc?_head, strandTailAcc?_tail, hc1]
    have hc0 : evalTreeAt interleavedUnionThree (fixedEnv interleavedUnionThree) 0 =
        (of 2)⁻¹ * of 1 * of 2 := by
      simp [evalTreeAt_def, evalTree_def, ht0, evalBranch_leaf, hfix0]
    rw [hc0] at hact
    have hmem : (of 2)⁻¹ * of 1 * of 2 ∈
        Subgroup.closure { x : ReducedFreeGroup 3 | ∃ j ≠ (0 : Fin 3), x = of j } := by
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨2, by decide, rfl⟩))
        (Subgroup.subset_closure ⟨1, by decide, rfl⟩))
        (Subgroup.subset_closure ⟨2, by decide, rfl⟩)
    have h1 : (of 2)⁻¹ * of 1 * of 2 = 1 :=
      ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne (0 : Fin 3) hmem hact
    have hof1 : (of (1 : Fin 3) : ReducedFreeGroup 3) = 1 := by
      calc of (1 : Fin 3) = of 2 * ((of 2)⁻¹ * of 1 * of 2) * (of 2)⁻¹ := by group
        _ = of 2 * 1 * (of 2)⁻¹ := by rw [h1]
        _ = 1 := by group
    exact ReducedFreeGroup.of_ne_one (1 : Fin 3) hof1
  have hdeg : (ImmersedWTree.graftTreeAt (n := 3) 0 ⟨1, .left, .leaf 2 .left 0⟩
      ⟨0, .left, .leaf 1 .left 0⟩).degree = 2 := by
    have hlen : (⟨0, .left, ImmersedWTreeBranch.leaf (1 : Fin 3) .left 0⟩ :
        ImmersedWTree 3).tails.length = 1 := by
      simp [ImmersedWTree.tails_eq_toWTree, WTree.tails_def]
    rw [degree_graftTreeAt _ _ (by omega)]
    simp [ImmersedWTree.degree_eq_toWTree, WTree.degree_def]
  exact ⟨hvalid, hne, WTreeUnion.homotopySurgery_headTailExchange hvalid hstr, hdeg⟩

end TailHeadExchangeSection

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
