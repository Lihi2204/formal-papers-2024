/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10012.Defs

import Papers.arxiv_2402_10012.Convergence
import Papers.arxiv_2402_10012.ExteriorAvoidance
import Papers.arxiv_2402_10012.TowerExtension
import Papers.arxiv_2402_10012.ZerothCase

/-!
# Bounded and Unbounded Inductive Cases (`arXiv:2402.10012`)

Formalization of the bounded and unbounded inductive sequence-extraction theorems for hyperplane
collections of compact connected sets in `ℝ^d` (`d ≥ 1`), together with their tail-collection
generalizations used for the colorful extension.

## Main declarations

- **Bounded inductive theorem**: `tail_infinite_pq_hyperplane_bdd`, `infinite_pq_hyperplane_bdd`.
- **Unbounded inductive theorem**: `tail_infinite_pq_hyperplane_unbdd`,
  `infinite_pq_hyperplane_unbdd`.

## Source correspondence

- `hyperplane_proof.tex`
  (`\label{thm:infinite_pq_hyperplane_bdd}`, lines 125–193):
  `tail_infinite_pq_hyperplane_bdd`, `infinite_pq_hyperplane_bdd`.
- `hyperplane_proof.tex`
  (`\label{thm:infinite_pq_hyperplane_unbdd}`, lines 202–251):
  `tail_infinite_pq_hyperplane_unbdd`, `infinite_pq_hyperplane_unbdd`.

## Formalization Notes

See `README.md#formalization-notes` regarding `definitions.tex` lines 20–25 (`coneDiskLiteral`,
`regionRLiteral`, `regionQLiteral`).
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry
open scoped InnerProductSpace

section InductiveTheorems

private lemma raySet_subset_hyperplane_of_two_le {d : ℕ} (hd2 : 2 ≤ d)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    ∃ H₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      H₀.IsAffineHyperplane ∧ raySet p v ⊆ (H₀ : Set _) := by
  have hdim_orth : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
    have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
    omega
  have hpos_orth : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ : ∃ u₀ ∈ (ℝ ∙ v)ᗮ, u₀ ≠ 0 :=
    (Submodule.ne_bot_iff _).mp fun hbot ↦ by rw [hbot, finrank_bot] at hpos_orth; omega
  have hu₀_v : ⟪u₀, v⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu₀_mem
  let H₀ := AffineSubspace.hyperplaneOfNormal u₀ ⟪u₀, p⟫_ℝ
  refine ⟨H₀, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu₀_ne _, ?_⟩
  intro x hx
  obtain ⟨t, _, rfl⟩ := (mem_raySet_iff).mp hx
  rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu₀_ne, inner_add_right,
    real_inner_smul_right, hu₀_v, mul_zero, add_zero]

private lemma mem_image_of_sub_hyperplane {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (π : E →L[ℝ] F)
    {B : Set E} {H : AffineSubspace ℝ E} {H' : AffineSubspace ℝ F}
    (hH : ∀ x : E, x ∈ H ↔ π x ∈ H') (hpierce : (B ∩ (H : Set E)).Nonempty) :
    ((π '' B) ∩ (H' : Set F)).Nonempty := by
  obtain ⟨x, hxB, hxH⟩ := hpierce
  exact ⟨π x, ⟨x, hxB, rfl⟩, (hH x).mp hxH⟩

private lemma finset_sup_threshold {α : Type*} {P : Finset α → ℕ → Prop}
    (hmono : ∀ J N M, N ≤ M → P J N → P J M)
    (hsingle : ∀ J : Finset α, ∃ N : ℕ, P J N)
    (I : Finset α) (k : ℕ) :
    ∃ N : ℕ, ∀ J ⊆ I, J.card = k → P J N := by
  classical
  let pow := I.powersetCard k
  let N_of : Finset α → ℕ := fun J ↦ (hsingle J).choose
  refine ⟨pow.sup N_of, fun J hJI hJc ↦ ?_⟩
  have hmem : J ∈ pow := Finset.mem_powersetCard.mpr ⟨hJI, hJc⟩
  exact hmono J (N_of J) (pow.sup N_of) (Finset.le_sup hmem) (hsingle J).choose_spec

private lemma threshold_idx_ge {idx_m : ℕ → ℕ} (hidx_m : StrictMono idx_m) (N₀ : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, N₀ ≤ idx_m n + 1 :=
  ⟨N₀, fun n hn ↦ by
    have h1 : n ≤ idx_m n := hidx_m.id_le n
    exact Nat.le_trans hn (Nat.le_trans h1 (Nat.le_succ _))⟩

private lemma proj_center_eq_of_tail_regionR {d : ℕ}
    {ℋ_proj : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hℋ_ne : ∀ m, ∀ C ∈ ℋ_proj m, C.Nonempty)
    {center p' v' : EuclideanSpace ℝ (Fin d)}
    (hℋ_ball : ∀ M m : ℕ, M ≤ m → ∀ C ∈ ℋ_proj m,
      C ⊆ Metric.ball center (1 / ((M + 1 : ℕ) : ℝ)))
    (hcl_R : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {C ∈ ℋ_proj n | C ⊆ regionR p' v' m})) :
    p' = center := by
  by_contra hp'_ne
  let r : ℝ := ‖p' - center‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp'_ne))
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr_pos
  have hball_disj : Disjoint (Metric.ball center (1 / ((M + 1 : ℕ) : ℝ)))
      (Metric.ball p' (1 / ((M + 1 : ℕ) : ℝ))) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    have htri : ‖p' - center‖ ≤ ‖y - center‖ + ‖y - p'‖ := by
      calc
        ‖p' - center‖ = ‖(y - center) - (y - p')‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ ‖y - center‖ + ‖y - p'‖ := norm_sub_le _ _
    have h1M : 1 / ((M + 1 : ℕ) : ℝ) < ‖p' - center‖ / 2 := by
      simpa [r, Nat.cast_add, Nat.cast_one] using hM
    linarith
  obtain ⟨m, hm, C, hCm, hCR⟩ := (hcl_R (M + 1) (Nat.succ_pos M)).exists_mem_ge M
  obtain ⟨x₀, hx₀C⟩ := hℋ_ne m C hCm
  exact Set.disjoint_left.mp hball_disj (hℋ_ball M m hm C hCm hx₀C)
    (mem_regionR_iff.mp (hCR hx₀C)).2

private lemma false_of_tail_regionQ_in_ball {d : ℕ}
    {ℋ_proj : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hℋ_ne : ∀ m, ∀ C ∈ ℋ_proj m, C.Nonempty)
    {center p' v' : EuclideanSpace ℝ (Fin d)}
    (hℋ_ball : ∀ m : ℕ, ∀ C ∈ ℋ_proj m, C ⊆ Metric.ball center 1)
    (hcl_Q : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {C ∈ ℋ_proj n | C ⊆ regionQ p' v' m})) : False := by
  let M : ℕ := Nat.ceil (‖center‖ + ‖p'‖) + 2
  obtain ⟨m, _, C, hCm, hCQ⟩ := (hcl_Q M (by omega)).exists_mem_ge 0
  obtain ⟨x₀, hx₀C⟩ := hℋ_ne m C hCm
  have hx₀_ball : ‖x₀ - center‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hℋ_ball m C hCm hx₀C
  have hx₀_Q : (M : ℝ) ≤ ‖x₀ - p'‖ := by
    simpa [Metric.mem_ball, dist_eq_norm, not_lt] using (mem_regionQ_iff.mp (hCQ hx₀C)).2
  have htri : ‖x₀ - p'‖ ≤ ‖x₀ - center‖ + ‖center‖ + ‖p'‖ := by
    calc
      ‖x₀ - p'‖ = ‖(x₀ - center) + (center - p')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x₀ - center‖ + ‖center - p'‖ := norm_add_le _ _
      _ ≤ ‖x₀ - center‖ + (‖center‖ + ‖p'‖) := by gcongr; exact norm_sub_le _ _
      _ = ‖x₀ - center‖ + ‖center‖ + ‖p'‖ := by ring
  have hceil : ‖center‖ + ‖p'‖ ≤ Nat.ceil (‖center‖ + ‖p'‖) := Nat.le_ceil _
  have hM_real : (M : ℝ) = (Nat.ceil (‖center‖ + ‖p'‖) : ℝ) + 2 := by
    dsimp [M]; push_cast; ring
  linarith

private lemma tail_step_avoid_apex_of_projected {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    {p v : EuclideanSpace ℝ (Fin d)}
    (hproj_dir : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
      v ∈ H.direction → ∃ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))),
        H'.IsAffineHyperplane ∧ ∀ x, x ∈ H ↔ π x ∈ H')
    {idx_m : ℕ → ℕ} (hidx_m : StrictMono idx_m)
    {B' : ℕ → Set (EuclideanSpace ℝ (Fin d))} {C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (hB'_comp : ∀ k, IsCompact (B' k))
    (hB'_R : ∀ k, B' k ⊆ regionR p v (idx_m k + 1))
    (hB'_not_p : ∀ k, p ∉ B' k)
    (hB'_img : ∀ k, π '' B' k = C k)
    (hC_apex : ∀ I : Finset ℕ, I.card = d - 1 →
      ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
        π p ∈ (H' : Set _) → ¬ ∀ i ∈ I, (C i ∩ (H' : Set _)).Nonempty)
    (I : Finset ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ J ⊆ I, J.card = d - 1 →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        p ∈ (H : Set _) → (B' n ∩ (H : Set _)).Nonempty →
        ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty := by
  let P_pred : Finset ℕ → ℕ → Prop := fun J N ↦
    ∀ n ≥ N, J.card = d - 1 →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        p ∈ (H : Set _) → (B' n ∩ (H : Set _)).Nonempty →
        ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty
  have hP_single : ∀ J : Finset ℕ, ∃ N : ℕ, P_pred J N := fun J ↦ by
    by_cases hJc : J.card = d - 1
    · let e : Fin (d - 1) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJc])).symm
      let BJ : Fin (d - 1) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ B' (e i).1
      have hno_proj : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          v ∈ H.direction → p ∈ (H : Set _) → ¬ ∀ i, (BJ i ∩ (H : Set _)).Nonempty :=
        fun H hH hv_dir hpH hpierce ↦ by
          obtain ⟨H', hH', hHH'⟩ := hproj_dir H hH hv_dir
          apply hC_apex J hJc H' hH' ((hHH' p).mp hpH)
          intro j hj
          rw [← hB'_img j]
          have hi : (BJ (e.symm ⟨j, hj⟩) ∩ (H : Set _)).Nonempty := hpierce _
          have hBJ_eq : BJ (e.symm ⟨j, hj⟩) = B' j := by simp [BJ]
          rw [hBJ_eq] at hi
          exact mem_image_of_sub_hyperplane π hHH' hi
      obtain ⟨N₀, _, hN₀⟩ := no_hyperplane_inter_regionR_with_apex BJ
        (fun i ↦ hB'_comp (e i).1) p v hno_proj
      obtain ⟨N, hN_le⟩ := threshold_idx_ge hidx_m N₀
      refine ⟨N, fun n hn _ H hH hpH hBn hpierceJ ↦ ?_⟩
      refine hN₀ (idx_m n + 1) (hN_le n hn) (B' n) (hB'_R n) (hB'_not_p n)
        H hH hpH hBn fun i ↦ hpierceJ (e i).1 (e i).2
    · exact ⟨0, fun _ _ hc ↦ absurd hc hJc⟩
  obtain ⟨N, hN⟩ := finset_sup_threshold
    (fun J N M hNM hN n hn ↦ hN n (hNM.trans hn)) hP_single I (d - 1)
  exact ⟨N, fun n hn J hJI hJc H hH hpH hBn hpierceJ ↦
    hN J hJI hJc n hn hJc H hH hpH hBn hpierceJ⟩

private lemma tail_step_avoid_hyperplane_of_ball_and_apex {d : ℕ} (hd : 0 < d)
    {p v : EuclideanSpace ℝ (Fin d)}
    {idx_m : ℕ → ℕ} (hidx_m : StrictMono idx_m)
    {B' : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB'_comp : ∀ k, IsCompact (B' k))
    (hB'_R : ∀ k, B' k ⊆ regionR p v (idx_m k + 1))
    (I : Finset ℕ)
    (hI_apex : ∀ J ⊆ I, J.card = d → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      H.IsAffineHyperplane → p ∈ (H : Set _) → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ J ⊆ I, J.card = d →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        (B' n ∩ (H : Set _)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty := by
  let P_pred : Finset ℕ → ℕ → Prop := fun J N ↦
    ∀ n ≥ N, J ⊆ I → J.card = d →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        (B' n ∩ (H : Set _)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty
  have hP_single : ∀ J : Finset ℕ, ∃ N : ℕ, P_pred J N := fun J ↦ by
    by_cases hJ : J ⊆ I ∧ J.card = d
    · obtain ⟨hJI, hJc⟩ := hJ
      let e : Fin d ≃ J := (Fintype.equivFinOfCardEq (by simp [hJc])).symm
      let BJ : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ B' (e i).1
      have hno_p : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          (∀ i, (BJ i ∩ (H : Set _)).Nonempty) → p ∉ (H : Set _) :=
        fun H hH hpierce hpH ↦ hI_apex J hJI hJc H hH hpH fun j hj ↦ by
          simpa [BJ] using hpierce (e.symm ⟨j, hj⟩)
      obtain ⟨N₀, _, hN₀⟩ := no_hyperplane_inter_ball_of_not_mem hd BJ
        (fun i ↦ hB'_comp (e i).1) p hno_p
      obtain ⟨N, hN_le⟩ := threshold_idx_ge hidx_m N₀
      refine ⟨N, fun n hn _ _ H hH hBn hpierceJ ↦ ?_⟩
      have hB'_ball : B' n ⊆ Metric.ball p (1 / ((idx_m n + 1 : ℕ) : ℝ)) := fun x hx ↦
        (mem_regionR_iff.mp (hB'_R n hx)).2
      exact hN₀ (idx_m n + 1) (hN_le n hn) (B' n) hB'_ball H hH hBn fun i ↦
        hpierceJ (e i).1 (e i).2
    · exact ⟨0, fun _ _ hJI hJc ↦ absurd ⟨hJI, hJc⟩ hJ⟩
  obtain ⟨N, hN⟩ := finset_sup_threshold
    (fun J N M hNM hN n hn ↦ hN n (hNM.trans hn)) hP_single I d
  exact ⟨N, fun n hn J hJI hJc H hH hBn hpierceJ ↦
    hN J hJI hJc n hn hJI hJc H hH hBn hpierceJ⟩

private lemma tail_projected_case_bdd {d : ℕ} (hd : 1 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hR : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionR p v m}))
    (hIH_R : ∀ {𝒢 : ℕ → Set (Set (EuclideanSpace ℝ (Fin (d - 1))))},
      (∀ m, ∀ C ∈ 𝒢 m, IsCompact C ∧ IsConnected C) →
      ∀ (p' v' : EuclideanSpace ℝ (Fin (d - 1))), ‖v'‖ = 1 →
      (∀ r : ℕ, 0 < r →
        IsTailHyperplaneCollection (fun m ↦ {C ∈ 𝒢 m | C ⊆ regionR p' v' r})) →
      ∃ (idx : ℕ → ℕ) (C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))),
        StrictMono idx ∧ (∀ k, C k ∈ 𝒢 (idx k)) ∧
        (∀ I : Finset ℕ, I.card = d - 1 →
          ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
            p' ∈ (H' : Set _) → ¬ ∀ i ∈ I, (C i ∩ (H' : Set _)).Nonempty) ∧
        IsKIndependentSeq (d - 2) C) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧
      (∀ I : Finset ℕ, I.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ i ∈ I, (B i ∩ (H : Set _)).Nonempty) ∧
      IsKIndependentSeq (d - 1) B := by
  classical
  have hd_pos : 0 < d := by omega
  have hd'_pos : 0 < d - 1 := by omega
  obtain ⟨H₀, hH₀, hray_H₀⟩ := raySet_subset_hyperplane_of_two_le hd p v hv
  have hH₀_mem : (H₀ : Set _) ∈ hyperplanes (EuclideanSpace ℝ (Fin d)) :=
    mem_hyperplanes_iff.mpr ⟨H₀, hH₀, rfl⟩
  let Sub : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))) := fun m n ↦
    {B ∈ ℱ n | B ⊆ regionR p v (m + 1) ∧ Disjoint B (raySet p v)}
  have hSub_sub : ∀ m n, Sub m n ⊆ ℱ n := fun m n B hB ↦ hB.1
  have hSub_tail : ∀ m, IsTailHyperplaneCollection (Sub m) := fun m ↦ by
    refine ((hR (m + 1) (Nat.succ_pos m)).diff_pierced
      (Set.finite_singleton (H₀ : Set _)) (Set.singleton_subset_iff.mpr hH₀_mem)).mono
      fun n B ⟨⟨hBn, hBR⟩, hdisj⟩ ↦ ⟨hBn, hBR, ?_⟩
    rw [Set.disjoint_left]; intro x hxB hxray
    exact hdisj (H₀ : Set _) (Set.mem_singleton _) ⟨x, hxB, hray_H₀ hxray⟩
  obtain ⟨π, hlift, hproj_dir, _, hπ_norm⟩ := exists_orth_proj_equiv hd_pos hv
  obtain ⟨N_at, 𝒮_at, idxOf, hN_strict, h𝒮_prop, hproj_tail⟩ :=
    build_keller_perles_tower hd_pos hcomp Sub hSub_sub hSub_tail π hlift
  let ℋ_proj : ℕ → Set (Set (EuclideanSpace ℝ (Fin (d - 1)))) := fun m ↦
    (fun B ↦ π '' B) '' (𝒮_at m : Set _)
  have hℋ_comp : ∀ m, ∀ C ∈ ℋ_proj m, IsCompact C ∧ IsConnected C := by
    rintro m _ ⟨B, hB, rfl⟩
    have hc := hcomp (idxOf m B) B (h𝒮_prop m B hB).2.2.1
    exact ⟨hc.1.image π.continuous, hc.2.image π π.continuous.continuousOn⟩
  have hℋ_ball : ∀ (M : ℕ) (m : ℕ), M ≤ m → ∀ C ∈ ℋ_proj m,
      C ⊆ Metric.ball (π p) (1 / ((M + 1 : ℕ) : ℝ)) := by
    intro M m hm C ⟨B, hB, hBC⟩ y hy
    obtain ⟨x, hxB, rfl⟩ := hBC ▸ hy
    have hB_sub := (h𝒮_prop m B hB).2.2.2.1 hxB
    rw [mem_regionR_iff, Metric.mem_ball, dist_eq_norm] at hB_sub
    have hinv : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((hπ_norm x p).trans_lt hB_sub.2).trans_le hinv
  obtain ⟨p', v', hv', hcl_R | hcl_Q⟩ := tail_convergence_line hd'_pos hℋ_comp hproj_tail
  · have hp'_eq : p' = π p := proj_center_eq_of_tail_regionR
      (fun m C hCm ↦ (hℋ_comp m C hCm).2.nonempty) hℋ_ball hcl_R
    subst hp'_eq
    obtain ⟨idx_m, C, hidx_m, hC_mem, hC_apex, _⟩ := hIH_R hℋ_comp (π p) v' hv' hcl_R
    obtain ⟨idx_n, B', hidx_n, hB'_mem, hB'_img⟩ :=
      lift_seq_from_keller_perles_tower hN_strict h𝒮_prop π hidx_m hC_mem
    have hB'_F : ∀ k, B' k ∈ ℱ (idx_n k) := fun k ↦ (hB'_mem k).1
    have hB'_comp : ∀ k, IsCompact (B' k) := fun k ↦ (hcomp (idx_n k) (B' k) (hB'_F k)).1
    have hB'_R : ∀ k, B' k ⊆ regionR p v (idx_m k + 1) := fun k ↦ (hB'_mem k).2.1
    have hB'_not_p : ∀ k, p ∉ B' k := fun k hpB ↦
      Set.disjoint_left.mp (hB'_mem k).2.2 hpB ((mem_raySet_iff).mpr ⟨0, le_rfl, by simp⟩)
    obtain ⟨f, hf_strict, hf_apex, hf_ind⟩ := isKIndependentSeq_tail_extend_with_apex hd_pos p
      (tail_step_avoid_apex_of_projected π hproj_dir hidx_m hB'_comp hB'_R hB'_not_p hB'_img
        hC_apex)
      (tail_step_avoid_hyperplane_of_ball_and_apex hd_pos hidx_m hB'_comp hB'_R)
    exact ⟨fun k ↦ idx_n (f k), fun k ↦ B' (f k), hidx_n.comp hf_strict,
      fun k ↦ hB'_F (f k), hf_apex, hf_ind⟩
  · exact False.elim (false_of_tail_regionQ_in_ball (fun m C hCm ↦ (hℋ_comp m C hCm).2.nonempty)
      (fun m C hCm ↦ by simpa using hℋ_ball 0 m (Nat.zero_le m) C hCm) hcl_Q)

private lemma tail_projected_case_unbdd {d : ℕ} (hd : 1 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hQ : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionQ p v m}))
    (hIH_R : ∀ {𝒢 : ℕ → Set (Set (EuclideanSpace ℝ (Fin (d - 1))))},
      (∀ m, ∀ C ∈ 𝒢 m, IsCompact C ∧ IsConnected C) →
      ∀ (p' v' : EuclideanSpace ℝ (Fin (d - 1))), ‖v'‖ = 1 →
      (∀ r : ℕ, 0 < r →
        IsTailHyperplaneCollection (fun m ↦ {C ∈ 𝒢 m | C ⊆ regionR p' v' r})) →
      ∃ (idx : ℕ → ℕ) (C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))),
        StrictMono idx ∧ (∀ k, C k ∈ 𝒢 (idx k)) ∧
        (∀ I : Finset ℕ, I.card = d - 1 →
          ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
            p' ∈ (H' : Set _) → ¬ ∀ i ∈ I, (C i ∩ (H' : Set _)).Nonempty) ∧
        IsKIndependentSeq (d - 2) C)
    (hIH_Q : ∀ {𝒢 : ℕ → Set (Set (EuclideanSpace ℝ (Fin (d - 1))))},
      (∀ m, ∀ C ∈ 𝒢 m, IsCompact C ∧ IsConnected C) →
      ∀ (p' v' : EuclideanSpace ℝ (Fin (d - 1))), ‖v'‖ = 1 →
      (∀ r : ℕ, 0 < r →
        IsTailHyperplaneCollection (fun m ↦ {C ∈ 𝒢 m | C ⊆ regionQ p' v' r})) →
      ∃ (idx : ℕ → ℕ) (C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))),
        StrictMono idx ∧ (∀ k, C k ∈ 𝒢 (idx k)) ∧ IsKIndependentSeq (d - 2) C) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧ IsKIndependentSeq (d - 1) B := by
  classical
  have hd_pos : 0 < d := by omega
  have hd'_pos : 0 < d - 1 := by omega
  let Sub : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))) := fun m n ↦
    {B ∈ ℱ n | B ⊆ regionQ p v (m + 1)}
  have hSub_sub : ∀ m n, Sub m n ⊆ ℱ n := fun m n B hB ↦ hB.1
  have hSub_tail : ∀ m, IsTailHyperplaneCollection (Sub m) := fun m ↦ hQ (m + 1) (Nat.succ_pos m)
  obtain ⟨π, hlift, hproj_dir, _, _⟩ := exists_orth_proj_equiv hd_pos hv
  obtain ⟨N_at, 𝒮_at, idxOf, hN_strict, h𝒮_prop, hproj_tail⟩ :=
    build_keller_perles_tower hd_pos hcomp Sub hSub_sub hSub_tail π hlift
  let ℋ_proj : ℕ → Set (Set (EuclideanSpace ℝ (Fin (d - 1)))) := fun m ↦
    (fun B ↦ π '' B) '' (𝒮_at m : Set _)
  have hℋ_comp : ∀ m, ∀ C ∈ ℋ_proj m, IsCompact C ∧ IsConnected C := by
    rintro m _ ⟨B, hB, rfl⟩
    have hB_F : B ∈ ℱ (idxOf m B) := (h𝒮_prop m B hB).2.2.1
    have hc := hcomp (idxOf m B) B hB_F
    exact ⟨hc.1.image π.continuous, hc.2.image π π.continuous.continuousOn⟩
  have hproj_seq : ∃ (idx_m : ℕ → ℕ) (C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))),
      StrictMono idx_m ∧ (∀ k, C k ∈ ℋ_proj (idx_m k)) ∧ IsKIndependentSeq (d - 2) C := by
    obtain ⟨p', v', hv', hcl_R | hcl_Q⟩ := tail_convergence_line hd'_pos hℋ_comp hproj_tail
    · obtain ⟨idx_m, C, hidx_m, hC_mem, _, hC_ind⟩ := hIH_R hℋ_comp p' v' hv' hcl_R
      exact ⟨idx_m, C, hidx_m, hC_mem, hC_ind⟩
    · exact hIH_Q hℋ_comp p' v' hv' hcl_Q
  obtain ⟨idx_m, C, hidx_m, hC_mem, hC_ind⟩ := hproj_seq
  obtain ⟨idx_n, B', hidx_n, hB'_mem, hB'_img⟩ :=
    lift_seq_from_keller_perles_tower hN_strict h𝒮_prop π hidx_m hC_mem
  have hB'_F : ∀ k, B' k ∈ ℱ (idx_n k) := fun k ↦ (hB'_mem k).1
  have hB'_comp : ∀ k, IsCompact (B' k) := fun k ↦ (hcomp (idx_n k) (B' k) (hB'_F k)).1
  have hB'_Q : ∀ k, B' k ⊆ regionQ p v (idx_m k + 1) := fun k ↦ (hB'_mem k).2
  have hC_ind_hyp : ∀ J : Finset ℕ, J.card = d →
      ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
        ¬ ∀ j ∈ J, (C j ∩ (H' : Set _)).Nonempty := by
    have hd'_fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 :=
      finrank_euclideanSpace_fin
    have hcard_eq : d - 1 + 1 = d := by omega
    intro J hJc H' hH'
    have hC_ind' := (hd'_fr ▸ isKIndependentSeq_iff_hyperplane (hd'_fr ▸ hd'_pos)).mp hC_ind
    exact hC_ind' J (hJc.trans hcard_eq.symm) H' hH'
  have hstep : ∀ I : Finset ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∀ J ⊆ I, J.card = d → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        H.IsAffineHyperplane → (B' n ∩ (H : Set _)).Nonempty →
        ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty := by
    intro I
    let P_pred : Finset ℕ → ℕ → Prop := fun J N ↦
      ∀ n ≥ N, J.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          (B' n ∩ (H : Set _)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty
    have hP_single : ∀ J : Finset ℕ, ∃ N : ℕ, P_pred J N := fun J ↦ by
      by_cases hJc : J.card = d
      · let e : Fin d ≃ J := (Fintype.equivFinOfCardEq (by simp [hJc])).symm
        let BJ : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ B' (e i).1
        have hno_par : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
            (∀ i, (BJ i ∩ (H : Set _)).Nonempty) → v ∉ H.direction :=
          fun H hH hpierce hv_dir ↦ by
            obtain ⟨H', hH', hHH'⟩ := hproj_dir H hH hv_dir
            apply hC_ind_hyp J hJc H' hH'
            intro j hj
            rw [← hB'_img j]
            have hi : (BJ (e.symm ⟨j, hj⟩) ∩ (H : Set _)).Nonempty := hpierce _
            have hBJ_eq : BJ (e.symm ⟨j, hj⟩) = B' j := by simp [BJ]
            rw [hBJ_eq] at hi
            exact mem_image_of_sub_hyperplane π hHH' hi
        obtain ⟨N₀, _, hN₀⟩ := no_hyperplane_inter_regionQ_of_not_parallel BJ
          (fun i ↦ hB'_comp (e i).1) p v hv hno_par
        obtain ⟨N, hN_le⟩ := threshold_idx_ge hidx_m N₀
        refine ⟨N, fun n hn _ H hH hBn hpierceJ ↦ ?_⟩
        refine hN₀ (idx_m n + 1) (hN_le n hn) H hH (fun i ↦ hpierceJ (e i).1 (e i).2) ?_
        obtain ⟨x, hxBn, hxH⟩ := hBn
        exact ⟨x, hB'_Q n hxBn, hxH⟩
      · exact ⟨0, fun _ _ hc ↦ absurd hc hJc⟩
    obtain ⟨N, hN⟩ := finset_sup_threshold
      (fun J N M hNM hN n hn ↦ hN n (hNM.trans hn)) hP_single I d
    exact ⟨N, fun n hn J hJI hJc H hH hBn hpierceJ ↦
      hN J hJI hJc n hn hJc H hH hBn hpierceJ⟩
  have hd_fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨f, hf_strict, hf_ind⟩ := isKIndependentSeq_tail_extend hd_fr hd_pos hstep
  exact ⟨fun k ↦ idx_n (f k), fun k ↦ B' (f k), hidx_n.comp hf_strict,
    fun k ↦ hB'_F (f k), hf_ind⟩

/-- Mutual inductive construction of strictly increasing tail `(d - 1)`-independent sequences in the
bounded (`regionR`) and unbounded (`regionQ`) convergence-ray cases for all `d ≥ 1`. -/
private lemma tail_bdd_and_unbdd_mutual : ∀ d : ℕ, 0 < d →
    (∀ {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))},
      (∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B) →
      ∀ (p v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
      (∀ m : ℕ, 0 < m →
        IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionR p v m})) →
      ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
        StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧
        (∀ I : Finset ℕ, I.card = d →
          ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
            p ∈ (H : Set _) → ¬ ∀ i ∈ I, (B i ∩ (H : Set _)).Nonempty) ∧
        IsKIndependentSeq (d - 1) B) ∧
    (∀ {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))},
      (∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B) →
      ∀ (p v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
      (∀ m : ℕ, 0 < m →
        IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionQ p v m})) →
      ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
        StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧ IsKIndependentSeq (d - 1) B) := by
  intro d
  induction d with
  | zero => intro hd; exact absurd hd (lt_irrefl 0)
  | succ d' ih =>
    intro hd
    rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
    · constructor
      · intro ℱ hcomp p v hv hR
        have htailR := hR 1 Nat.one_pos
        let H₀ : Set (EuclideanSpace ℝ (Fin 1)) :=
          AffineSubspace.hyperplaneOfNormal (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (p 0)
        have hH₀_mem : H₀ ∈ hyperplanes (EuclideanSpace ℝ (Fin 1)) := by
          have hu : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := fun h ↦ by
            have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp at h0
          exact mem_hyperplanes_iff.mpr
            ⟨_, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu _, rfl⟩
        let 𝒢 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1))) := fun n ↦
          {B ∈ ℱ n | B ⊆ regionR p v 1 ∧ p ∉ B}
        have h𝒢_tail : IsTailHyperplaneCollection 𝒢 := by
          refine (htailR.diff_pierced (Set.finite_singleton H₀)
            (Set.singleton_subset_iff.mpr hH₀_mem)).mono fun n B ⟨⟨hBn, hBR⟩, hdisj⟩ ↦ ?_
          refine ⟨hBn, hBR, fun hpB ↦ hdisj H₀ (Set.mem_singleton _) ⟨p, hpB, ?_⟩⟩
          have hu : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := fun h ↦ by
            have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp at h0
          rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu,
            EuclideanSpace.inner_single_left, map_one, one_mul]
        have h𝒢_comp : ∀ n, ∀ B ∈ 𝒢 n, IsCompact B ∧ IsConnected B := fun n B hB ↦ hcomp n B hB.1
        obtain ⟨idx, B, hidx, hBmem, hBind⟩ := tail_zeroth_case h𝒢_comp h𝒢_tail
        refine ⟨idx, B, hidx, fun n ↦ (hBmem n).1, ?_, hBind⟩
        intro I hI H hH hpH hpierce
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hI
        subst hi_eq
        obtain ⟨x, hxB, hxH⟩ := hpierce i (Finset.mem_singleton_self i)
        have hfr1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 :=
          finrank_euclideanSpace_fin
        have hH_flat : H.IsKFlat 0 := by
          simpa [hfr1] using
            (AffineSubspace.isAffineHyperplane_iff_isKFlat_pred (by simp [hfr1])).mp hH
        obtain ⟨q, hHq⟩ := AffineSubspace.isKFlat_zero_iff.mp hH_flat
        have hpq : p = q := by simpa [hHq] using hpH
        have hxq : x = q := by simpa [hHq] using hxH
        exact (hBmem i).2.2 (hpq.trans hxq.symm ▸ hxB)
      · intro ℱ hcomp p v hv hQ
        have htailQ : IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionQ p v 1}) :=
          hQ 1 Nat.one_pos
        let 𝒢 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1))) := fun n ↦
          {B ∈ ℱ n | B ⊆ regionQ p v 1}
        have h𝒢_comp : ∀ n, ∀ B ∈ 𝒢 n, IsCompact B ∧ IsConnected B := fun n B hB ↦ hcomp n B hB.1
        obtain ⟨idx, B, hidx, hBmem, hBind⟩ := tail_zeroth_case h𝒢_comp htailQ
        exact ⟨idx, B, hidx, fun n ↦ (hBmem n).1, hBind⟩
    · have ih_step := ih hd'_pos
      have hd1 : 1 < d' + 1 := by omega
      refine ⟨fun hcomp p v hv hR ↦ ?_, fun hcomp p v hv hQ ↦ ?_⟩
      · exact tail_projected_case_bdd hd1 hcomp p v hv hR ih_step.1
      · exact tail_projected_case_unbdd hd1 hcomp p v hv hQ ih_step.1 ih_step.2

/-- **Tail bounded inductive case**: for `d ≥ 1`, if `ℱ` is a sequence of families of compact
connected sets in `ℝ^d` such that `{B ∈ ℱ n | B ⊆ regionR p v m}` is a tail hyperplane collection
for every `m ≥ 1` (`‖v‖ = 1`), then `ℱ` admits a strictly increasing index sequence `idx` and sets
`B n ∈ ℱ (idx n)` forming a `(d - 1)`-independent sequence whose `d`-tuples avoid hyperplanes
through `p`. -/
theorem tail_infinite_pq_hyperplane_bdd {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hR : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionR p v m})) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧
      (∀ I : Finset ℕ, I.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ i ∈ I, (B i ∩ (H : Set _)).Nonempty) ∧
      IsKIndependentSeq (d - 1) B :=
  (tail_bdd_and_unbdd_mutual d hd).1 hcomp p v hv hR

/-- **Bounded inductive theorem**: for `d ≥ 1`, if `ℱ` is a family of compact connected sets in
`ℝ^d` such that `{B ∈ ℱ | B ⊆ regionR p v m}` is a hyperplane collection for every `m ≥ 1`
(`‖v‖ = 1`), then `ℱ` contains an infinite `(d - 1)`-independent sequence
`B : ℕ → Set (EuclideanSpace ℝ (Fin d))` such that no hyperplane through `p` pierces `d` distinct
terms of `B`. -/
theorem infinite_pq_hyperplane_bdd {d : ℕ} (hd : 0 < d)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hR : ∀ m : ℕ, 0 < m → IsHyperplaneCollection {B ∈ ℱ | B ⊆ regionR p v m}) :
    ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ n, B n ∈ ℱ) ∧
      (∀ I : Finset ℕ, I.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ i ∈ I, (B i ∩ (H : Set _)).Nonempty) ∧
      IsKIndependentSeq (d - 1) B := by
  obtain ⟨_, B, _, hB_mem, hB_apex, hB_ind⟩ := tail_infinite_pq_hyperplane_bdd hd
    (fun _ B hB ↦ hcomp B hB) p v hv
    (fun m hm ↦ isTailHyperplaneCollection_const_iff.mpr (hR m hm))
  exact ⟨B, hB_mem, hB_apex, hB_ind⟩

/-- **Tail unbounded inductive case**: for `d ≥ 1`, if `ℱ` is a sequence of families of compact
connected sets in `ℝ^d` such that `{B ∈ ℱ n | B ⊆ regionQ p v m}` is a tail hyperplane collection
for every `m ≥ 1` (`‖v‖ = 1`), then `ℱ` admits a strictly increasing index sequence `idx` and sets
`B n ∈ ℱ (idx n)` forming a `(d - 1)`-independent sequence. -/
theorem tail_infinite_pq_hyperplane_unbdd {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hQ : ∀ m : ℕ, 0 < m →
      IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionQ p v m})) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧ IsKIndependentSeq (d - 1) B :=
  (tail_bdd_and_unbdd_mutual d hd).2 hcomp p v hv hQ

/-- **Unbounded inductive theorem**: for `d ≥ 1`, if `ℱ` is a family of compact connected sets in
`ℝ^d` such that `{B ∈ ℱ | B ⊆ regionQ p v m}` is a hyperplane collection for every `m ≥ 1`
(`‖v‖ = 1`), then `ℱ` contains an infinite `(d - 1)`-independent sequence
`B : ℕ → Set (EuclideanSpace ℝ (Fin d))`. -/
theorem infinite_pq_hyperplane_unbdd {d : ℕ} (hd : 0 < d)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B)
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hQ : ∀ m : ℕ, 0 < m → IsHyperplaneCollection {B ∈ ℱ | B ⊆ regionQ p v m}) :
    ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ n, B n ∈ ℱ) ∧ IsKIndependentSeq (d - 1) B := by
  obtain ⟨_, B, _, hB_mem, hB_ind⟩ := tail_infinite_pq_hyperplane_unbdd hd
    (fun _ B hB ↦ hcomp B hB) p v hv
    (fun m hm ↦ isTailHyperplaneCollection_const_iff.mpr (hQ m hm))
  exact ⟨B, hB_mem, hB_ind⟩

end InductiveTheorems

end Papers.arxiv_2402_10012
