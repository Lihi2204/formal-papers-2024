module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08284.Algorithms

/-!
# PGROTP Convergence Analysis ($\bar{q} = k$) and Joint Intended-Domain Non-Vacuity Witness

Formalization of the linear-convergence error bound for Partial Gradient Relaxed Optimal
$k$-Thresholding Pursuit (PGROTP, Algorithm 1) in the regime $\bar{q} = k$ (Corollary 3.9)
together with an explicit non-degenerate intended-domain witness demonstrating joint satisfiability
of the hypotheses of Theorem 3.5 (DTAM) and Corollary 3.9 (PGROTP) from Zhong-Feng Sun, Yun-Bin
Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang,
*Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems* (`arXiv:2411.08284`).

## Main declarations

* **PGROTP single-step and multi-step convergence**: `pgrotp_step_norm_sub_le`,
  `IsPGROTPSeq.card_support_le_of_init`, `IsPGROTPSeq.restrict_lsNegGrad_support_eq_zero`,
  `pgrotp_error_bound`, `pgrotp_error_bound_zero_init`, `pgrotp_sparse_noiseless_bound`.
* **Joint intended-domain non-vacuity witness**: `exists_dtam_and_pgrotp_joint_witness`.

## Source correspondence

Anchored to `SZZH_IOP_2024aXr.tex`:
* Corollary 3.9 (`\label{Cor-PG}`, `\label{PG-xuw}`–
  `\label{PG-up-x-CS}`): `pgrotp_step_norm_sub_le`, `pgrotp_error_bound`,
  `pgrotp_error_bound_zero_init`, `pgrotp_sparse_noiseless_bound`.

## Formalization Notes

* Corollary 3.9 (`\label{Cor-PG}`, `SZZH_IOP_2024aXr.tex`, lines 800–816) omits initial-iterate
  hypotheses on $x^0$ even though Algorithm 1 allows an arbitrary input $x^0 \in \mathbb{R}^n$ and
  the proof invokes $|\mathrm{supp}(x^0)| \le k$ and $(\hat{r}^0)_{\mathrm{supp}(x^0)} = 0$
  (Eq. (3.11) `\label{relation-r-x}`); `pgrotp_error_bound` includes these explicit initial-iterate
  hypotheses (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_08284

open _root_.Papers.arxiv_2411_08284.EuclideanSpace
open _root_.Papers.arxiv_2411_08284.Matrix
open _root_.Papers.arxiv_2411_08284.Convex
open _root_.Papers.arxiv_2411_08284.Optimization

/-! ### 1. PGROTP Convergence Analysis ($\bar{q} = k$) -/

section PGROTPConvergence

private lemma restrict_union_disjoint {n : ℕ} {Ω₁ Ω₂ : Finset (Fin n)} (hdisj : Disjoint Ω₁ Ω₂)
    (u : EuclideanSpace ℝ (Fin n)) :
    restrict (Ω₁ ∪ Ω₂) u = restrict Ω₁ u + restrict Ω₂ u := by
  ext i
  simp only [restrict_apply, PiLp.add_apply, Finset.mem_union]
  by_cases h₁ : i ∈ Ω₁
  · have h₂ : i ∉ Ω₂ := Finset.disjoint_left.mp hdisj h₁
    simp [h₁, h₂]
  · by_cases h₂ : i ∈ Ω₂ <;> simp [h₁, h₂]

private lemma restrict_eq_zero_of_disjoint_support {n : ℕ} {Ω : Finset (Fin n)}
    {u : EuclideanSpace ℝ (Fin n)} (hdisj : Disjoint Ω (support u)) :
    restrict Ω u = 0 := by
  rw [restrict_eq_zero_iff]
  intro i hi
  by_contra hne
  exact Finset.disjoint_left.mp hdisj hi (mem_support_iff.mpr hne)

private lemma lsNegGrad_add_sub_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x xCurr : EuclideanSpace ℝ (Fin n)} {y ν : EuclideanSpace ℝ (Fin m)}
    (hy : y = A.toEuclideanLin x + ν) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    xCurr - xS + lsNegGrad A y xCurr =
      (xCurr - xS - A.transpose.toEuclideanLin (A.toEuclideanLin (xCurr - xS))) +
        A.transpose.toEuclideanLin ν' := by
  intro S xS ν'
  have hAx : A.toEuclideanLin x = A.toEuclideanLin xS + A.toEuclideanLin (restrict Sᶜ x) := by
    conv_lhs => rw [← restrict_add_restrict_compl S x]
    exact map_add _ _ _
  have hy_sub : y - A.toEuclideanLin xCurr = ν' - A.toEuclideanLin (xCurr - xS) := by
    dsimp only [ν']
    rw [hy, hAx, map_sub]
    abel
  rw [lsNegGrad_def, hy_sub, map_sub]
  abel

private lemma norm_restrict_lsNegGrad_add_sub_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x xCurr : EuclideanSpace ℝ (Fin n)} {y ν : EuclideanSpace ℝ (Fin m)}
    (hy : y = A.toEuclideanLin x + ν) {W : Finset (Fin n)}
    (hW_card : W.card ≤ 2 * k)
    (hW_supp : (W ∪ support (xCurr - restrict (topMagIndices k x) x)).card ≤ 3 * k) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    ‖restrict W (xCurr - xS + lsNegGrad A y xCurr)‖ ≤
      ric A (3 * k) * ‖xCurr - xS‖ + Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖ := by
  intro S xS ν'
  rw [lsNegGrad_add_sub_eq A hy, restrict_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_restrict_id_sub_gram_le A hW_supp) (norm_restrict_transpose_le A hW_card ν'))

private lemma restrict_sdiff_lsNegGrad_norm_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {xCurr xS : EuclideanSpace ℝ (Fin n)}
    (hxCurr_orth : restrict (support xCurr) (lsNegGrad A y xCurr) = 0)
    (W S : Finset (Fin n)) (hxS : support xS ⊆ S) :
    ‖restrict (W \ S) (lsNegGrad A y xCurr)‖ ≤
      ‖restrict (W \ S) (xCurr - xS + lsNegGrad A y xCurr)‖ := by
  let rHat := lsNegGrad A y xCurr
  have hrHat_supp : restrict (support rHat ∩ (W \ S)) rHat = restrict (W \ S) rHat := by
    rw [← restrict_restrict, restrict_eq_self_of_support_subset]
    rw [support_restrict]
    exact Finset.inter_subset_left
  have hagree : restrict (support rHat ∩ (W \ S)) rHat =
      restrict (support rHat ∩ (W \ S)) (xCurr - xS + rHat) := by
    ext i
    simp only [restrict_apply, Finset.mem_inter, Finset.mem_sdiff, PiLp.add_apply, PiLp.sub_apply]
    split_ifs with hi
    · rcases hi with ⟨hir, _, hiS⟩
      have hxi : xCurr i = 0 := by
        by_contra hne
        exact (mem_support_iff.mp hir)
          (restrict_eq_zero_iff.mp hxCurr_orth i (mem_support_iff.mpr hne))
      have hxSi : xS i = 0 := by
        by_contra hne
        exact hiS (hxS (mem_support_iff.mpr hne))
      simp [hxi, hxSi]
    · rfl
  rw [← hrHat_supp, hagree]
  exact norm_restrict_mono Finset.inter_subset_right _

private lemma pgrotp_proxy_restrict_S_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x xCurr : EuclideanSpace ℝ (Fin n)} {y ν : EuclideanSpace ℝ (Fin m)}
    (hy : y = A.toEuclideanLin x + ν) (hxCurr : (support xCurr).card ≤ k)
    (hxCurr_orth : restrict (support xCurr) (lsNegGrad A y xCurr) = 0) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let u := xCurr + hardThresholdVec k (lsNegGrad A y xCurr)
    ‖restrict S (u - xS)‖ ≤
      Real.sqrt 2 * ric A (3 * k) * ‖xCurr - xS‖ + Real.sqrt (2 * (1 + ric A (2 * k))) * ‖ν'‖ := by
  intro S xS ν' u
  let rHat := lsNegGrad A y xCurr
  let Ωk := topMagIndices k rHat
  have hS_card : S.card ≤ k := card_topMagIndices_le k x
  have hΩk_card : Ωk.card ≤ k := card_topMagIndices_le k rHat
  have hS_supp : support xS ⊆ S := by
    dsimp only [xS]; rw [support_restrict]; exact Finset.inter_subset_right
  have hu_split : restrict S (u - xS) =
      restrict S (xCurr - xS + rHat) - restrict (S \ Ωk) rHat := by
    have hr_decomp : restrict Ωk rHat = rHat - restrict Ωkᶜ rHat :=
      eq_sub_of_add_eq (restrict_add_restrict_compl Ωk rHat)
    have hS_sdiff : restrict S (restrict Ωkᶜ rHat) = restrict (S \ Ωk) rHat := by
      rw [restrict_restrict, sdiff_eq]
    dsimp only [u]
    rw [hardThresholdVec_def, hr_decomp, show xCurr + (rHat - restrict Ωkᶜ rHat) - xS =
      (xCurr - xS + rHat) - restrict Ωkᶜ rHat by abel, restrict_sub, hS_sdiff]
  have hnorm1 : ‖restrict S (u - xS)‖ ≤
      ‖restrict S (xCurr - xS + rHat)‖ + ‖restrict (Ωk \ S) (xCurr - xS + rHat)‖ := by
    rw [hu_split]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_restrict_sdiff_topMagIndices_le hS_card rHat).trans
      (restrict_sdiff_lsNegGrad_norm_le hxCurr_orth Ωk S hS_supp)
  have hunion : S ∪ (Ωk \ S) = Ωk ∪ S := by
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hpyth : ‖restrict S (xCurr - xS + rHat)‖ ^ 2 +
      ‖restrict (Ωk \ S) (xCurr - xS + rHat)‖ ^ 2 =
      ‖restrict (Ωk ∪ S) (xCurr - xS + rHat)‖ ^ 2 := by
    rw [← norm_sq_restrict_union_disjoint disjoint_sdiff_self_right, hunion]
  have hcs : ‖restrict S (xCurr - xS + rHat)‖ + ‖restrict (Ωk \ S) (xCurr - xS + rHat)‖ ≤
      Real.sqrt 2 * ‖restrict (Ωk ∪ S) (xCurr - xS + rHat)‖ := by
    have h := add_mul_le_sqrt_add_sq_mul (1 : ℝ) 1 (norm_nonneg _) hpyth
    norm_num at h
    exact h
  have hW_card : (Ωk ∪ S).card ≤ 2 * k :=
    (Finset.card_union_le Ωk S).trans (by omega)
  have hW_supp : ((Ωk ∪ S) ∪ support (xCurr - xS)).card ≤ 3 * k := by
    have hsub : (Ωk ∪ S) ∪ support (xCurr - xS) ⊆ Ωk ∪ S ∪ support xCurr := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Finset.mem_union_left _ hi1
      · rcases Finset.mem_union.mp (support_sub_subset xCurr xS hi2) with hxc | hxs
        · exact Finset.mem_union_right _ hxc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hS_supp hxs))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right hW_card _).trans (by omega)))
  have hW_bound := norm_restrict_lsNegGrad_add_sub_le A hy hW_card hW_supp
  calc ‖restrict S (u - xS)‖
      ≤ ‖restrict S (xCurr - xS + rHat)‖ + ‖restrict (Ωk \ S) (xCurr - xS + rHat)‖ := hnorm1
    _ ≤ Real.sqrt 2 * ‖restrict (Ωk ∪ S) (xCurr - xS + rHat)‖ := hcs
    _ ≤ Real.sqrt 2 * (ric A (3 * k) * ‖xCurr - xS‖ + Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖) :=
        mul_le_mul_of_nonneg_left hW_bound (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * ric A (3 * k) * ‖xCurr - xS‖ +
          Real.sqrt (2 * (1 + ric A (2 * k))) * ‖ν'‖ := by
        rw [Real.sqrt_mul zero_le_two]
        ring

private lemma pgrotp_proxy_restrict_sdiff_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x xCurr : EuclideanSpace ℝ (Fin n)} {y ν : EuclideanSpace ℝ (Fin m)}
    (hy : y = A.toEuclideanLin x + ν) (hxCurr : (support xCurr).card ≤ k)
    (hxCurr_orth : restrict (support xCurr) (lsNegGrad A y xCurr) = 0) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let rHat := lsNegGrad A y xCurr
    let u := xCurr + hardThresholdVec k rHat
    let V := support xCurr ∪ topMagIndices k rHat
    ‖restrict (V \ S) (u - xS)‖ ≤
      ric A (3 * k) * ‖xCurr - xS‖ + Real.sqrt (1 + ric A (2 * k)) * ‖ν'‖ := by
  intro S xS ν' rHat u V
  let Ωk := topMagIndices k rHat
  have hS_card : S.card ≤ k := card_topMagIndices_le k x
  have hΩk_card : Ωk.card ≤ k := card_topMagIndices_le k rHat
  have hS_supp : support xS ⊆ S := by
    dsimp only [xS]; rw [support_restrict]; exact Finset.inter_subset_right
  have heq : restrict (V \ S) (u - xS) = restrict (V \ S) (xCurr - xS + rHat) := by
    ext i
    simp only [restrict_apply, Finset.mem_sdiff, PiLp.sub_apply, PiLp.add_apply, u,
      hardThresholdVec_apply, V, Finset.mem_union]
    split_ifs with hi hiΩ
    · ring
    · rcases hi with ⟨hxc | hiΩ', _⟩
      · have hr0 : rHat i = 0 := restrict_eq_zero_iff.mp hxCurr_orth i hxc
        simp [hr0]
      · exact absurd hiΩ' hiΩ
    · rfl
  have hV_card : V.card ≤ 2 * k :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add hxCurr (card_topMagIndices_le k rHat)).trans (by omega))
  have hW_card : (V \ S).card ≤ 2 * k := (Finset.card_le_card Finset.sdiff_subset).trans hV_card
  have hW_supp : ((V \ S) ∪ support (xCurr - xS)).card ≤ 3 * k := by
    have hsub : (V \ S) ∪ support (xCurr - xS) ⊆ V ∪ S := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Finset.mem_union_left _ (Finset.sdiff_subset hi1)
      · rcases Finset.mem_union.mp (support_sub_subset xCurr xS hi2) with hxc | hxs
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxc)
        · exact Finset.mem_union_right _ (hS_supp hxs)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le V S).trans (by omega))
  rw [heq]
  exact norm_restrict_lsNegGrad_add_sub_le A hy hW_card hW_supp

private lemma pgrotp_hardThreshold_norm_sub_le {m n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {x xCurr w : EuclideanSpace ℝ (Fin n)}
    {y ν : EuclideanSpace ℝ (Fin m)} (hy : y = A.toEuclideanLin x + ν)
    (hrip : ric A (2 * k) < 1) (hxCurr : (support xCurr).card ≤ k)
    (hw : IsPGROTPWeightMinimizer A y (xCurr + hardThresholdVec k (lsNegGrad A y xCurr)) k w) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let rHat := lsNegGrad A y xCurr
    let u := xCurr + hardThresholdVec k rHat
    let V := support xCurr ∪ topMagIndices k rHat
    ‖xS - hardThresholdVec k (hadamard u w)‖ ≤
      Real.sqrt (2 / (1 - ric A (2 * k))) * ‖restrict (V \ S) (u - xS)‖ +
        Real.sqrt ((1 + ric A k) / (1 - ric A (2 * k))) * ‖restrict S (u - xS)‖ +
        2 / Real.sqrt (1 - ric A (2 * k)) * ‖ν'‖ := by
  intro S xS ν' rHat u V
  let δk := ric A k
  let δ2k := ric A (2 * k)
  let z := hadamard u w
  let SNext := topMagIndices k z
  have hδk0 : 0 ≤ δk := ric_nonneg A k
  have hδ2k0 : 0 ≤ δ2k := ric_nonneg A (2 * k)
  have hδ2k1 : δ2k < 1 := hrip
  have hsub2 : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hS_card : S.card = k := card_topMagIndices_eq_of_le hkn x
  have hS_card_le : S.card ≤ k := hS_card.le
  have hSNext_card_le : SNext.card ≤ k := card_topMagIndices_le k z
  have hV_card : V.card ≤ 2 * k :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add hxCurr (card_topMagIndices_le k rHat)).trans (by omega))
  have hS_supp : support xS ⊆ S := by
    dsimp only [xS]; rw [support_restrict]; exact Finset.inter_subset_right
  have hu_supp : support u ⊆ V :=
    (support_add_subset _ _).trans
      (Finset.union_subset Finset.subset_union_left
        ((support_hardThresholdVec_subset k rHat).trans Finset.subset_union_right))
  have hz_supp : support z ⊆ V := (support_hadamard_subset_left u w).trans hu_supp
  have hy_eq : y = A.toEuclideanLin xS + ν' := by
    have hAx : A.toEuclideanLin x = A.toEuclideanLin xS + A.toEuclideanLin (restrict Sᶜ x) := by
      conv_lhs => rw [← restrict_add_restrict_compl S x]
      exact map_add _ _ _
    dsimp only [ν']
    rw [hy, hAx]
    abel
  have hht : ‖xS - hardThresholdVec k z‖ ≤
      ‖restrict (S ∪ SNext) (xS - z)‖ + ‖restrict (SNext \ S) (xS - z)‖ := by
    have h := norm_sub_hardThresholdVec_le_topMagIndices z hS_supp hS_card_le
    rwa [show z - xS = -(xS - z) by abel, restrict_neg, norm_neg, restrict_neg, norm_neg] at h
  have hsplit_supp : xS - z =
      restrict (S ∪ SNext) (xS - z) + restrict (V \ (S ∪ SNext)) (xS - z) := by
    have hsub : support (xS - z) ⊆ (S ∪ SNext) ∪ (V \ (S ∪ SNext)) := by
      intro i hi
      rcases Finset.mem_union.mp (support_sub_subset xS z hi) with hxs | hzs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hS_supp hxs))
      · by_cases hiU : i ∈ S ∪ SNext
        · exact Finset.mem_union_left _ hiU
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz_supp hzs, hiU⟩)
    rw [← restrict_union_disjoint disjoint_sdiff_self_right,
      restrict_eq_self_of_support_subset hsub]
  have hyz : y - A.toEuclideanLin z =
      A.toEuclideanLin (restrict (S ∪ SNext) (xS - z)) +
        (A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z)) + ν') := by
    rw [hy_eq, show A.toEuclideanLin xS + ν' - A.toEuclideanLin z =
      A.toEuclideanLin (xS - z) + ν' by rw [map_sub]; abel]
    conv_lhs => rw [hsplit_supp]
    rw [map_add, add_assoc]
  have hA_low : Real.sqrt (1 - δ2k) * ‖restrict (S ∪ SNext) (xS - z)‖ ≤
      ‖A.toEuclideanLin (restrict (S ∪ SNext) (xS - z))‖ :=
    sqrt_one_sub_ric_mul_norm_le hδ2k1.le
      ((card_support_restrict_le _ _).trans ((Finset.card_union_le _ _).trans (by omega)))
  have hA_up : ‖A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z))‖ ≤
      Real.sqrt (1 + δ2k) * ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ :=
    norm_toEuclideanLin_le_sqrt_one_add_ric A
      ((card_support_restrict_le _ _).trans
        ((Finset.card_le_card Finset.sdiff_subset).trans hV_card))
  have hA_tri : ‖A.toEuclideanLin (restrict (S ∪ SNext) (xS - z))‖ ≤
      ‖y - A.toEuclideanLin z‖ +
        ‖A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z))‖ + ‖ν'‖ := by
    have h1 : ‖A.toEuclideanLin (restrict (S ∪ SNext) (xS - z))‖ ≤
        ‖y - A.toEuclideanLin z‖ +
          ‖A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z)) + ν'‖ := by
      have heq : A.toEuclideanLin (restrict (S ∪ SNext) (xS - z)) =
          (y - A.toEuclideanLin z) -
            (A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z)) + ν') := by
        rw [hyz]; abel
      rw [heq]; exact norm_sub_le _ _
    linarith [norm_add_le (A.toEuclideanLin (restrict (V \ (S ∪ SNext)) (xS - z))) ν']
  have hSU_bound : ‖restrict (S ∪ SNext) (xS - z)‖ ≤
      Real.sqrt ((1 + δ2k) / (1 - δ2k)) * ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ +
        (1 / Real.sqrt (1 - δ2k)) * (‖y - A.toEuclideanLin z‖ + ‖ν'‖) := by
    have hs_pos : 0 < Real.sqrt (1 - δ2k) := Real.sqrt_pos.mpr hsub2
    have hmul : Real.sqrt (1 - δ2k) * ‖restrict (S ∪ SNext) (xS - z)‖ ≤
        Real.sqrt (1 + δ2k) * ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ +
          (‖y - A.toEuclideanLin z‖ + ‖ν'‖) := by linarith
    have hdiv := (le_div_iff₀' hs_pos).mpr hmul
    calc ‖restrict (S ∪ SNext) (xS - z)‖
        ≤ (Real.sqrt (1 + δ2k) * ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ +
            (‖y - A.toEuclideanLin z‖ + ‖ν'‖)) / Real.sqrt (1 - δ2k) := hdiv
      _ = Real.sqrt ((1 + δ2k) / (1 - δ2k)) * ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ +
            (1 / Real.sqrt (1 - δ2k)) * (‖y - A.toEuclideanLin z‖ + ‖ν'‖) := by
          rw [Real.sqrt_div (by linarith : 0 ≤ 1 + δ2k)]; ring
  have hw_bounds : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1 :=
    (mem_pgrotpSimplex_iff.mp (isPGROTPWeightMinimizer_iff.mp hw).1).2
  have hoff_S : ∀ T : Finset (Fin n), Disjoint T S →
      ‖restrict T (xS - z)‖ ≤ ‖restrict T (u - xS)‖ := by
    intro T hdisj
    have hxST : restrict T xS = 0 :=
      restrict_eq_zero_of_disjoint_support (hdisj.mono_right hS_supp)
    rw [restrict_sub T xS z, hxST, zero_sub, norm_neg, restrict_sub T u xS, hxST, sub_zero]
    exact norm_restrict_hadamard_le_of_unit_bounds T u hw_bounds
  have hoff1 : ‖restrict (V \ (S ∪ SNext)) (xS - z)‖ ≤
      ‖restrict (V \ (S ∪ SNext)) (u - xS)‖ :=
    hoff_S _ (Finset.disjoint_left.mpr fun _ hi hiS ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hiS))
  have hoff2 : ‖restrict (SNext \ S) (xS - z)‖ ≤ ‖restrict (SNext \ S) (u - xS)‖ :=
    hoff_S _ disjoint_sdiff_self_left
  have hwBar_mem : indVec S ∈ pgrotpSimplex n k := indVec_mem_pgrotpSimplex hS_card
  have hyz_opt : ‖y - A.toEuclideanLin z‖ ≤ ‖y - A.toEuclideanLin (hadamard u (indVec S))‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((isPGROTPWeightMinimizer_iff.mp hw).2 (indVec S) hwBar_mem)
  have hyz_bound : ‖y - A.toEuclideanLin z‖ ≤
      Real.sqrt (1 + δk) * ‖restrict S (u - xS)‖ + ‖ν'‖ := by
    have hdiff : y - A.toEuclideanLin (hadamard u (indVec S)) =
        A.toEuclideanLin (restrict S (xS - u)) + ν' := by
      rw [hy_eq, hadamard_indVec, add_sub_right_comm, ← map_sub,
        show xS - restrict S u = restrict S (xS - u) by rw [restrict_sub, restrict_idem]]
    have hsp : (support (restrict S (xS - u))).card ≤ k :=
      (card_support_restrict_le S (xS - u)).trans hS_card_le
    calc ‖y - A.toEuclideanLin z‖
        ≤ ‖y - A.toEuclideanLin (hadamard u (indVec S))‖ := hyz_opt
      _ ≤ ‖A.toEuclideanLin (restrict S (xS - u))‖ + ‖ν'‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ Real.sqrt (1 + δk) * ‖restrict S (xS - u)‖ + ‖ν'‖ :=
          add_le_add (norm_toEuclideanLin_le_sqrt_one_add_ric A hsp) le_rfl
      _ = Real.sqrt (1 + δk) * ‖restrict S (u - xS)‖ + ‖ν'‖ := by
          rw [show restrict S (xS - u) = -restrict S (u - xS) by rw [← restrict_neg, neg_sub],
            norm_neg]
  have hsdiff_eq : restrict (SNext \ S) (u - xS) = restrict ((V ∩ SNext) \ S) (u - xS) := by
    ext i
    simp only [restrict_apply, Finset.mem_sdiff, Finset.mem_inter, PiLp.sub_apply]
    by_cases hi1 : i ∈ SNext ∧ ¬i ∈ S
    · by_cases hi2 : (i ∈ V ∧ i ∈ SNext) ∧ ¬i ∈ S
      · simp [hi1, hi2]
      · have hui : u i = 0 := by
          by_contra hne
          exact hi2 ⟨⟨hu_supp (mem_support_iff.mpr hne), hi1.1⟩, hi1.2⟩
        have hxSi : xS i = 0 := by
          by_contra hne
          exact hi1.2 (hS_supp (mem_support_iff.mpr hne))
        simp [hi1, hui, hxSi]
    · have hi2 : ¬((i ∈ V ∧ i ∈ SNext) ∧ ¬i ∈ S) := fun h ↦ hi1 ⟨h.1.2, h.2⟩
      simp [hi1, hi2]
  have hpart_disj : Disjoint (V \ (S ∪ SNext)) ((V ∩ SNext) \ S) :=
    Finset.disjoint_left.mpr fun _ hi1 hi2 ↦
      (Finset.mem_sdiff.mp hi1).2 (Finset.mem_union_right _ (Finset.mem_inter.mp
        (Finset.mem_sdiff.mp hi2).1).2)
  have hpart_union : (V \ (S ∪ SNext)) ∪ ((V ∩ SNext) \ S) = V \ S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hpyth_V : ‖restrict (V \ (S ∪ SNext)) (u - xS)‖ ^ 2 +
      ‖restrict (SNext \ S) (u - xS)‖ ^ 2 = ‖restrict (V \ S) (u - xS)‖ ^ 2 := by
    rw [hsdiff_eq, ← norm_sq_restrict_union_disjoint hpart_disj, hpart_union]
  have horth_V := pgrotp_orthog_split_le hδ2k0 hδ2k1 (norm_nonneg _) hpyth_V
  have hcomb1 : ‖xS - hardThresholdVec k z‖ ≤
      (Real.sqrt ((1 + δ2k) / (1 - δ2k)) * ‖restrict (V \ (S ∪ SNext)) (u - xS)‖ +
        ‖restrict (SNext \ S) (u - xS)‖) +
      (1 / Real.sqrt (1 - δ2k)) * (Real.sqrt (1 + δk) * ‖restrict S (u - xS)‖ + 2 * ‖ν'‖) := by
    have hmul_nn : 0 ≤ Real.sqrt ((1 + δ2k) / (1 - δ2k)) := Real.sqrt_nonneg _
    have hinv_nn : 0 ≤ 1 / Real.sqrt (1 - δ2k) := by positivity
    linarith [mul_le_mul_of_nonneg_left hoff1 hmul_nn, mul_le_mul_of_nonneg_left hyz_bound hinv_nn]
  have hcoef_S : (1 / Real.sqrt (1 - δ2k)) * Real.sqrt (1 + δk) =
      Real.sqrt ((1 + δk) / (1 - δ2k)) := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div (by linarith : 0 ≤ 1 + δk)]
  have hcoef_ν : (1 / Real.sqrt (1 - δ2k)) * 2 = 2 / Real.sqrt (1 - δ2k) := by ring
  calc ‖xS - hardThresholdVec k z‖
      ≤ (Real.sqrt ((1 + δ2k) / (1 - δ2k)) * ‖restrict (V \ (S ∪ SNext)) (u - xS)‖ +
          ‖restrict (SNext \ S) (u - xS)‖) +
        (1 / Real.sqrt (1 - δ2k)) * (Real.sqrt (1 + δk) * ‖restrict S (u - xS)‖ + 2 * ‖ν'‖) :=
        hcomb1
    _ ≤ Real.sqrt (2 / (1 - δ2k)) * ‖restrict (V \ S) (u - xS)‖ +
          Real.sqrt ((1 + δk) / (1 - δ2k)) * ‖restrict S (u - xS)‖ +
          2 / Real.sqrt (1 - δ2k) * ‖ν'‖ := by
        rw [← hcoef_S, ← hcoef_ν]
        linarith

/-- Single-step error recurrence for PGROTP with $\bar{q} = k$: under $\delta_{3k}(A) < \delta^*$,
$|\mathrm{supp}(x_{\mathrm{curr}})| \le k$, and
$(A^\top (y - A x_{\mathrm{curr}}))_{\mathrm{supp}(x_{\mathrm{curr}})} = 0$,
$\|x_{\mathrm{next}} - x_S\|_2 \le \hat{\varrho}\,\|x_{\mathrm{curr}} - x_S\|_2 +
\hat{C}\,\|\nu'\|_2$. -/
theorem pgrotp_step_norm_sub_le {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {x xCurr xNext : EuclideanSpace ℝ (Fin n)}
    {y ν : EuclideanSpace ℝ (Fin m)} (hy : y = A.toEuclideanLin x + ν)
    (hric : ric A (3 * k) < pgrotpDeltaStar)
    (hstep : IsPGROTPStep A y k k xCurr xNext)
    (hxCurr : (support xCurr).card ≤ k)
    (hxCurr_orth : restrict (support xCurr) (lsNegGrad A y xCurr) = 0) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    ‖xNext - xS‖ ≤
      pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k)) * ‖xCurr - xS‖ +
        pgrotpCHat (ric A k) (ric A (2 * k)) * ‖ν'‖ := by
  intro S xS ν'
  rcases isPGROTPStep_iff.mp hstep with ⟨w, hw, hls⟩
  let δk := ric A k
  let δ2k := ric A (2 * k)
  let δ3k := ric A (3 * k)
  let rHat := lsNegGrad A y xCurr
  let u := xCurr + hardThresholdVec k rHat
  let V := support xCurr ∪ topMagIndices k rHat
  let z := hadamard u w
  let SNext := topMagIndices k z
  have hδk0 : 0 ≤ δk := ric_nonneg A k
  have hδ2k0 : 0 ≤ δ2k := ric_nonneg A (2 * k)
  have hδ3k0 : 0 ≤ δ3k := ric_nonneg A (3 * k)
  have hδ3k1 : δ3k < 1 := hric.trans pgrotpDeltaStar_lt_one
  have hδ23 : δ2k ≤ δ3k := ric_mono A (by omega)
  have hδ2k1 : δ2k < 1 := hδ23.trans_lt hδ3k1
  have hsub2 : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hadd2 : 0 < 1 + δ2k := by linarith
  have hsub2_sq : 0 < 1 - δ2k ^ 2 := by nlinarith
  have hpursuit := hls.norm_sub_restrict_topMagIndices_le hy (card_topMagIndices_le k z) hδ2k1
  have hHT_off : restrict SNextᶜ (hardThresholdVec k z) = 0 :=
    restrict_eq_zero_of_disjoint_support
      (Finset.disjoint_left.mpr fun _ hi hsupp ↦
        (Finset.mem_compl.mp hi) (support_hardThresholdVec_subset k z hsupp))
  have hxS_compl_le : ‖restrict SNextᶜ xS‖ ≤ ‖xS - hardThresholdVec k z‖ := by
    rw [show restrict SNextᶜ xS = restrict SNextᶜ (xS - hardThresholdVec k z) by
      rw [restrict_sub, hHT_off, sub_zero]]
    exact norm_restrict_le SNextᶜ _
  have hp1 : ‖xNext - xS‖ ≤
      1 / Real.sqrt (1 - δ2k ^ 2) * ‖xS - hardThresholdVec k z‖ +
        Real.sqrt (1 + δk) / (1 - δ2k) * ‖ν'‖ := by
    have hnn : 0 ≤ 1 / Real.sqrt (1 - δ2k ^ 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left hxS_compl_le hnn]
  have hht := pgrotp_hardThreshold_norm_sub_le hkn hy hδ2k1 hxCurr hw
  have huS := pgrotp_proxy_restrict_S_le A hy hxCurr hxCurr_orth
  have huV := pgrotp_proxy_restrict_sdiff_le A hy hxCurr hxCurr_orth
  have hht_comb : ‖xS - hardThresholdVec k z‖ ≤
      Real.sqrt (2 / (1 - δ2k)) * (δ3k * ‖xCurr - xS‖ + Real.sqrt (1 + δ2k) * ‖ν'‖) +
        Real.sqrt ((1 + δk) / (1 - δ2k)) *
          (Real.sqrt 2 * δ3k * ‖xCurr - xS‖ + Real.sqrt (2 * (1 + δ2k)) * ‖ν'‖) +
        2 / Real.sqrt (1 - δ2k) * ‖ν'‖ := by
    linarith [mul_le_mul_of_nonneg_left huV (Real.sqrt_nonneg (2 / (1 - δ2k))),
      mul_le_mul_of_nonneg_left huS (Real.sqrt_nonneg ((1 + δk) / (1 - δ2k)))]
  have hs1m2 : Real.sqrt (1 - δ2k ^ 2) = Real.sqrt (1 - δ2k) * Real.sqrt (1 + δ2k) := by
    rw [show 1 - δ2k ^ 2 = (1 - δ2k) * (1 + δ2k) by ring, Real.sqrt_mul hsub2.le]
  have hsq_sub2 : Real.sqrt (1 - δ2k) * Real.sqrt (1 - δ2k) = 1 - δ2k :=
    Real.mul_self_sqrt hsub2.le
  have hne_sub2 : Real.sqrt (1 - δ2k) ≠ 0 := (Real.sqrt_pos.mpr hsub2).ne'
  have hne_add2 : Real.sqrt (1 + δ2k) ≠ 0 := (Real.sqrt_pos.mpr hadd2).ne'
  have hsig_id :
      (1 / Real.sqrt (1 - δ2k ^ 2)) *
          (Real.sqrt (2 / (1 - δ2k)) * δ3k +
            Real.sqrt ((1 + δk) / (1 - δ2k)) * (Real.sqrt 2 * δ3k)) =
        pgrotpRhoHat δk δ2k δ3k := by
    rw [hs1m2, Real.sqrt_div zero_le_two, Real.sqrt_div (by linarith : 0 ≤ 1 + δk),
      pgrotpRhoHat_def]
    calc (1 / (Real.sqrt (1 - δ2k) * Real.sqrt (1 + δ2k))) *
            (Real.sqrt 2 / Real.sqrt (1 - δ2k) * δ3k +
              Real.sqrt (1 + δk) / Real.sqrt (1 - δ2k) * (Real.sqrt 2 * δ3k))
        = Real.sqrt 2 * δ3k / (Real.sqrt (1 - δ2k) * Real.sqrt (1 - δ2k)) *
            ((1 + Real.sqrt (1 + δk)) / Real.sqrt (1 + δ2k)) := by
          field_simp [hne_sub2, hne_add2]
      _ = Real.sqrt 2 * δ3k / (1 - δ2k) * ((1 + Real.sqrt (1 + δk)) / Real.sqrt (1 + δ2k)) := by
          rw [hsq_sub2]
  have hnoise_id :
      (1 / Real.sqrt (1 - δ2k ^ 2)) *
          (Real.sqrt (2 / (1 - δ2k)) * Real.sqrt (1 + δ2k) +
            Real.sqrt ((1 + δk) / (1 - δ2k)) * Real.sqrt (2 * (1 + δ2k)) +
            2 / Real.sqrt (1 - δ2k)) +
        Real.sqrt (1 + δk) / (1 - δ2k) =
      pgrotpCHat δk δ2k := by
    rw [hs1m2, Real.sqrt_div zero_le_two, Real.sqrt_div (by linarith : 0 ≤ 1 + δk),
      Real.sqrt_mul zero_le_two, pgrotpCHat_def]
    calc (1 / (Real.sqrt (1 - δ2k) * Real.sqrt (1 + δ2k))) *
            (Real.sqrt 2 / Real.sqrt (1 - δ2k) * Real.sqrt (1 + δ2k) +
              Real.sqrt (1 + δk) / Real.sqrt (1 - δ2k) * (Real.sqrt 2 * Real.sqrt (1 + δ2k)) +
              2 / Real.sqrt (1 - δ2k)) +
          Real.sqrt (1 + δk) / (1 - δ2k)
        = (1 / (Real.sqrt (1 - δ2k) * Real.sqrt (1 - δ2k))) *
            (Real.sqrt 2 + 2 / Real.sqrt (1 + δ2k) + Real.sqrt 2 * Real.sqrt (1 + δk)) +
          Real.sqrt (1 + δk) / (1 - δ2k) := by
          field_simp [hne_sub2, hne_add2]; ring
      _ = 1 / (1 - δ2k) *
            (Real.sqrt 2 + 2 / Real.sqrt (1 + δ2k) + (Real.sqrt 2 + 1) * Real.sqrt (1 + δk)) := by
          rw [hsq_sub2]; ring
  have hfinal :
      1 / Real.sqrt (1 - δ2k ^ 2) *
          (Real.sqrt (2 / (1 - δ2k)) * (δ3k * ‖xCurr - xS‖ + Real.sqrt (1 + δ2k) * ‖ν'‖) +
            Real.sqrt ((1 + δk) / (1 - δ2k)) *
              (Real.sqrt 2 * δ3k * ‖xCurr - xS‖ + Real.sqrt (2 * (1 + δ2k)) * ‖ν'‖) +
            2 / Real.sqrt (1 - δ2k) * ‖ν'‖) +
        Real.sqrt (1 + δk) / (1 - δ2k) * ‖ν'‖ =
      pgrotpRhoHat δk δ2k δ3k * ‖xCurr - xS‖ + pgrotpCHat δk δ2k * ‖ν'‖ := by
    rw [← hsig_id, ← hnoise_id]
    ring
  calc ‖xNext - xS‖
      ≤ 1 / Real.sqrt (1 - δ2k ^ 2) * ‖xS - hardThresholdVec k z‖ +
          Real.sqrt (1 + δk) / (1 - δ2k) * ‖ν'‖ := hp1
    _ ≤ 1 / Real.sqrt (1 - δ2k ^ 2) *
          (Real.sqrt (2 / (1 - δ2k)) * (δ3k * ‖xCurr - xS‖ + Real.sqrt (1 + δ2k) * ‖ν'‖) +
            Real.sqrt ((1 + δk) / (1 - δ2k)) *
              (Real.sqrt 2 * δ3k * ‖xCurr - xS‖ + Real.sqrt (2 * (1 + δ2k)) * ‖ν'‖) +
            2 / Real.sqrt (1 - δ2k) * ‖ν'‖) +
        Real.sqrt (1 + δk) / (1 - δ2k) * ‖ν'‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left hht_comb (one_div_nonneg.mpr (Real.sqrt_nonneg _))) le_rfl
    _ = pgrotpRhoHat δk δ2k δ3k * ‖xCurr - xS‖ + pgrotpCHat δk δ2k * ‖ν'‖ := hfinal

/-- Every iterate of a PGROTP sequence is $k$-sparse once the initial iterate $x^0$ satisfies
$|\mathrm{supp}(x^0)| \le k$. -/
theorem IsPGROTPSeq.card_support_le_of_init {m n qbar k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsPGROTPSeq A y qbar k xSeq) (hx0 : (support (xSeq 0)).card ≤ k) (p : ℕ) :
    (support (xSeq p)).card ≤ k := by
  cases p with
  | zero => exact hx0
  | succ p => exact (isPGROTPSeq_iff.mp hseq p).card_support_le

/-- Every iterate of a PGROTP sequence satisfies $(A^\top (y - A x^p))_{\mathrm{supp}(x^p)} = 0$
once this orthogonality holds at $p = 0$. -/
theorem IsPGROTPSeq.restrict_lsNegGrad_support_eq_zero {m n qbar k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsPGROTPSeq A y qbar k xSeq)
    (hx0_orth : restrict (support (xSeq 0)) (lsNegGrad A y (xSeq 0)) = 0) (p : ℕ) :
    restrict (support (xSeq p)) (lsNegGrad A y (xSeq p)) = 0 := by
  cases p with
  | zero => exact hx0_orth
  | succ p =>
    rcases isPGROTPStep_iff.mp (isPGROTPSeq_iff.mp hseq p) with ⟨w, _, hls⟩
    have hsub : support (xSeq (p + 1)) ⊆ topMagIndices k _ := (isSupportLSMinimizer_iff.mp hls).1
    have horth := restrict_lsNegGrad_eq_zero_of_isSupportLSMinimizer hls
    rw [← Finset.inter_eq_left.mpr hsub, ← restrict_restrict, horth, restrict_zero]

/-- Linear convergence error bound for PGROTP with $\bar{q} = k$: under
$\delta_{3k}(A) < \delta^*$, $|\mathrm{supp}(x^0)| \le k$, and
$(A^\top (y - A x^0))_{\mathrm{supp}(x^0)} = 0$, every iterate $x^p$ obeys
$\|x^p - x_S\|_2 \le \hat{\varrho}^p \|x^0 - x_S\|_2 +
\frac{\hat{C}}{1 - \hat{\varrho}}\|\nu'\|_2$. -/
theorem pgrotp_error_bound {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y ν : EuclideanSpace ℝ (Fin m)} (hy : y = A.toEuclideanLin x + ν)
    (hric : ric A (3 * k) < pgrotpDeltaStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsPGROTPSeq A y k k xSeq)
    (hx0 : (support (xSeq 0)).card ≤ k)
    (hx0_orth : restrict (support (xSeq 0)) (lsNegGrad A y (xSeq 0)) = 0) (p : ℕ) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let ρHat := pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k))
    let cHat := pgrotpCHat (ric A k) (ric A (2 * k))
    ‖xSeq p - xS‖ ≤ ρHat ^ p * ‖xSeq 0 - xS‖ + cHat / (1 - ρHat) * ‖ν'‖ := by
  intro S xS ν' ρHat cHat
  have hδk0 : 0 ≤ ric A k := ric_nonneg A k
  have hδ2k0 : 0 ≤ ric A (2 * k) := ric_nonneg A (2 * k)
  have hδ12 : ric A k ≤ ric A (2 * k) := ric_mono A (by omega)
  have hδ23 : ric A (2 * k) ≤ ric A (3 * k) := ric_mono A (by omega)
  have hδ3k1 : ric A (3 * k) < 1 := hric.trans pgrotpDeltaStar_lt_one
  have hδ2k1 : ric A (2 * k) < 1 := hδ23.trans_lt hδ3k1
  have hρ_nn : 0 ≤ ρHat := pgrotpRhoHat_nonneg (ric A k) hδ2k1 (ric_nonneg A (3 * k))
  have hρ_lt1 : ρHat < 1 := pgrotpRhoHat_lt_one hδ12 hδ2k0 hδ23 hric
  have hc_pos : 0 < cHat := pgrotpCHat_pos hδk0 hδ2k0 hδ2k1
  have h1ρ_pos : 0 < 1 - ρHat := sub_pos.mpr hρ_lt1
  induction p with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hc_pos.le h1ρ_pos.le) (norm_nonneg _))
  | succ p ih =>
    have hstep := pgrotp_step_norm_sub_le hk hkn hy hric (isPGROTPSeq_iff.mp hseq p)
      (hseq.card_support_le_of_init hx0 p)
      (hseq.restrict_lsNegGrad_support_eq_zero hx0_orth p)
    have hmul := mul_le_mul_of_nonneg_left ih hρ_nn
    have hid : ρHat * (ρHat ^ p * ‖xSeq 0 - xS‖ + cHat / (1 - ρHat) * ‖ν'‖) + cHat * ‖ν'‖ =
        ρHat ^ (p + 1) * ‖xSeq 0 - xS‖ + cHat / (1 - ρHat) * ‖ν'‖ := by
      have hne : 1 - ρHat ≠ 0 := h1ρ_pos.ne'
      calc ρHat * (ρHat ^ p * ‖xSeq 0 - xS‖ + cHat / (1 - ρHat) * ‖ν'‖) + cHat * ‖ν'‖
          = (ρHat * ρHat ^ p) * ‖xSeq 0 - xS‖ +
              (ρHat * (cHat / (1 - ρHat)) + cHat) * ‖ν'‖ := by ring
        _ = ρHat ^ (p + 1) * ‖xSeq 0 - xS‖ + cHat / (1 - ρHat) * ‖ν'‖ := by
              rw [← pow_succ']
              congr 2
              field_simp [hne]
              ring
    linarith

/-- Specialization of the PGROTP convergence bound to zero initialization $x^0 = 0$. -/
theorem pgrotp_error_bound_zero_init {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y ν : EuclideanSpace ℝ (Fin m)} (hy : y = A.toEuclideanLin x + ν)
    (hric : ric A (3 * k) < pgrotpDeltaStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsPGROTPSeq A y k k xSeq)
    (hx0 : xSeq 0 = 0) (p : ℕ) :
    let S := topMagIndices k x
    let xS := restrict S x
    let ν' := ν + A.toEuclideanLin (restrict Sᶜ x)
    let ρHat := pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k))
    let cHat := pgrotpCHat (ric A k) (ric A (2 * k))
    ‖xSeq p - xS‖ ≤ ρHat ^ p * ‖xS‖ + cHat / (1 - ρHat) * ‖ν'‖ := by
  have h := pgrotp_error_bound hk hkn hy hric hseq
    (by simp [hx0]) (by simp [hx0]) p
  simpa [hx0] using h

/-- Exact linear convergence $\|x^p - x\|_2 \le \hat{\varrho}^p \|x^0 - x\|_2$ of PGROTP with
$\bar{q} = k$ in the noiseless $k$-sparse setting ($|\mathrm{supp}(x)| \le k$ and $\nu = 0$). -/
theorem pgrotp_sparse_noiseless_bound {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hy : y = A.toEuclideanLin x)
    (hx : (support x).card ≤ k) (hric : ric A (3 * k) < pgrotpDeltaStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq : IsPGROTPSeq A y k k xSeq)
    (hx0 : (support (xSeq 0)).card ≤ k)
    (hx0_orth : restrict (support (xSeq 0)) (lsNegGrad A y (xSeq 0)) = 0) (p : ℕ) :
    ‖xSeq p - x‖ ≤
      pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k)) ^ p * ‖xSeq 0 - x‖ := by
  have hy0 : y = A.toEuclideanLin x + 0 := by simpa using hy
  have hxS : restrict (topMagIndices k x) x = x :=
    restrict_topMagIndices_eq_self_of_card_support_le hx
  have hcompl : restrict (topMagIndices k x)ᶜ x = 0 := by
    rw [restrict_eq_zero_iff]
    intro i hi
    by_contra hne
    have hi_supp : i ∈ support (restrict (topMagIndices k x) x) := by
      rw [hxS]
      exact mem_support_iff.mpr hne
    rw [support_restrict, Finset.mem_inter] at hi_supp
    exact (Finset.mem_compl.mp hi) hi_supp.2
  have h := pgrotp_error_bound hk hkn hy0 hric hseq hx0 hx0_orth p
  simpa [hxS, hcompl] using h

end PGROTPConvergence

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private noncomputable def witnessGenMean : EuclideanSpace ℝ (Fin 1) → ℝ :=
  centeredGenMean Set.univ (fun _ : Fin 1 ↦ (1 : ℝ)) Real.exp (fun _ ↦ Real.exp)

private lemma witnessGenMean_apply (z : EuclideanSpace ℝ (Fin 1)) :
    witnessGenMean z = z 0 := by
  have h1 : genMean Set.univ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun t ↦ Real.exp (t / 1))
      (fun _ t ↦ Real.exp (t / 1)) z = z 0 := by
    rw [genMean_exp_eq le_rfl zero_lt_one (fun _ ↦ zero_lt_one) z]
    simp [Real.log_exp]
  have h0 : genMean Set.univ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun t ↦ Real.exp (t / 1))
      (fun _ t ↦ Real.exp (t / 1)) 0 = 0 := by
    rw [genMean_exp_eq le_rfl zero_lt_one (fun _ ↦ zero_lt_one) 0]
    simp
  have hfun : (fun t : ℝ ↦ Real.exp (t / 1)) = Real.exp := by ext t; simp
  rw [hfun] at h1 h0
  rw [witnessGenMean, centeredGenMean_def, h1, h0, sub_zero]

private lemma witnessGenMean_hasFDerivAt (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt witnessGenMean (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) z := by
  have heq : witnessGenMean = fun w ↦ innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) w := by
    ext w
    rw [witnessGenMean_apply, innerSL_apply_apply, PiLp.inner_apply]
    simp
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt

private lemma witnessGenMean_selectionRatio :
    dtamSelectionRatio witnessGenMean (1 / 2) = 1 / 2 := by
  have hgrad : EuclideanSpace.coordGrad witnessGenMean 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    rw [EuclideanSpace.coordGrad_apply, (witnessGenMean_hasFDerivAt 0).fderiv,
      innerSL_apply_apply, PiLp.inner_apply]
    simp
  have hmin : minCoordDerivZero witnessGenMean = 1 := by
    classical
    rw [minCoordDerivZero_def, dite_eq_left_of_eq_true (eq_true ⟨0⟩), hgrad]
    simp
  have hgnorm : ‖EuclideanSpace.coordGrad witnessGenMean 0‖ = 1 := by
    rw [hgrad, PiLp.norm_single]
    norm_num
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 1),
      EuclideanSpace.coordHessian witnessGenMean z = 0 := by
    intro z
    ext i j
    fin_cases i; fin_cases j
    have hconst : (fun w ↦ fderiv ℝ witnessGenMean w (EuclideanSpace.single 0 (1 : ℝ))) =
        fun _ ↦ (1 : ℝ) := by
      ext w
      rw [(witnessGenMean_hasFDerivAt w).fderiv, innerSL_apply_apply, PiLp.inner_apply]
      simp
    have h0 : fderiv ℝ (fun w ↦ fderiv ℝ witnessGenMean w (EuclideanSpace.single 0 (1 : ℝ))) z
        (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
      rw [hconst]
      simp
    simpa [EuclideanSpace.coordHessian_apply] using h0
  have hmax0 : Matrix.maxSymmEigenval (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    rcases Matrix.isGreatest_sphere_rayleigh (by omega : 1 ≤ 1) Matrix.isHermitian_zero with
      ⟨⟨u, _, heq⟩, _⟩
    simpa using heq.symm
  have hlam : maxCubeHessianEigenval witnessGenMean = 0 := by
    have himg : ((fun z ↦ Matrix.maxSymmEigenval (EuclideanSpace.coordHessian witnessGenMean z)) ''
        unitCube 1) = {(0 : ℝ)} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, hhess, hmax0]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, zero_mem_unitCube 1, hr.symm⟩⟩
    rw [maxCubeHessianEigenval_def, himg, csSup_singleton]
  rw [dtamSelectionRatio_def, hmin, hgnorm, hlam]
  norm_num

private lemma dtamG_half_one_fiftieth_lt_zero : dtamG (1 / 2) (1 / 50) < 0 := by
  rw [dtamG_def]
  have hs2 : Real.sqrt 2 < 15 / 10 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (2 : ℝ) < (15 / 10) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs5 : Real.sqrt ((5 + (1 / 50 : ℝ)) / (1 + 1 / 50)) < 23 / 10 := by
    have h := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : (5 + (1 / 50 : ℝ)) / (1 + 1 / 50) < (23 / 10) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 87 / 100 := by
    have h := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : 1 - (1 / 2 : ℝ) ^ 2 < (87 / 100 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  nlinarith

private lemma ric_two_unitColAugmented_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < ric (unitColAugmented m) 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let i₀ : Fin m := ⟨0, by omega⟩
  let v : Fin (m + 1) → ℝ := fun j ↦
    if j = i₀.castSucc then 1 else if j = Fin.last m then -1 else 0
  have hv_sp : Matrix.IsSparseVec 2 v := by
    refine Matrix.isSparseVec_iff_card_sparseSupport_le.mpr ?_
    have hsub : Matrix.sparseSupport v ⊆ {i₀.castSucc, Fin.last m} := by
      intro j hj
      rw [Matrix.mem_sparseSupport_iff] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      simp [v, hnot.1, hnot.2] at hj
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hv_norm : PaperLib.Matrix.vecL2NormSq v = 2 := by
    rw [PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_castSucc]
    have hne : ∀ i : Fin m, i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last
    simp only [v, Fin.castSucc_inj, ↓reduceIte, hne, ite_pow, one_pow, zero_pow two_ne_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    norm_num
  have hAv_apply : ∀ i : Fin m,
      Matrix.mulVec (unitColAugmented m) v i = (if i = i₀ then 1 else 0) - (Real.sqrt m)⁻¹ := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hne : ∀ j : Fin m, j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last
    simp only [v, unitColAugmented_castSucc, unitColAugmented_last, Fin.castSucc_inj, hne,
      ↓reduceIte, mul_ite, mul_one, mul_neg, mul_zero]
    rw [Finset.sum_eq_single i₀]
    · by_cases hi : i = i₀ <;> simp [hi, sub_eq_add_neg, (hne i₀).symm]
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hAv_norm :
      PaperLib.Matrix.vecL2NormSq (Matrix.mulVec (unitColAugmented m) v) =
        2 - 2 * (Real.sqrt m)⁻¹ := by
    rw [PaperLib.Matrix.vecL2NormSq_def]
    simp_rw [hAv_apply, show ∀ i : Fin m,
      ((if i = i₀ then (1 : ℝ) else 0) - (Real.sqrt m)⁻¹) ^ 2 =
        (if i = i₀ then 1 else 0) - 2 * (Real.sqrt m)⁻¹ * (if i = i₀ then 1 else 0) +
          ((Real.sqrt m)⁻¹) ^ 2 by
      intro i
      by_cases hi : i = i₀ <;> simp [hi]; ring_nf; simp [inv_pow, Real.sq_sqrt hm_pos.le]]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hlow := (isRestrictedIsometry_ric (unitColAugmented m) 2).lower_bound hv_sp
  rw [hv_norm, hAv_norm] at hlow
  have hinv_pos : 0 < (Real.sqrt m)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  linarith

/-- Joint intended-domain non-vacuity witness showing that the hypotheses of both the DTAM
convergence theorem (Theorem 3.5) and the PGROTP convergence theorem (Corollary 3.9) are
simultaneously satisfied on non-degenerate underdetermined data with nonzero noise, strictly
positive higher-order RICs, a strictly convex log-sum-exp generalized mean, an interior forgetting
factor $0 < \beta < \beta_{\max}$, and valid DTAM and PGROTP iterate trajectories. -/
theorem exists_dtam_and_pgrotp_joint_witness :
    ∃ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (y ν : EuclideanSpace ℝ (Fin m))
      (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ g β : ℝ)
      (xDTAM xPGROTP : ℕ → EuclideanSpace ℝ (Fin n)),
      1 ≤ k ∧ k ≤ n ∧ m < n ∧
      HasUnitCols A ∧ 0 < ric A (2 * k) ∧ 0 < ric A (3 * k) ∧
      x ≠ 0 ∧ (support x).card ≤ k ∧ ν ≠ 0 ∧ y = A.toEuclideanLin x + ν ∧
      0 < g ∧ g ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ SatisfiesSelectionRatioBound (n := n) f γ g ∧
      ric A (3 * k) < dtamDelta g ∧ ric A (3 * k) < pgrotpDeltaStar ∧
      0 < β ∧ β < dtamBetaBound (ric A (2 * k)) (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g) ∧
      0 < dtamRho (ric A (2 * k)) (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g) β ∧
      dtamRho (ric A (2 * k)) (dtamRhoTilde (ric A (2 * k)) (ric A (3 * k)) g) β < 1 ∧
      0 < dtamNoiseConst (ric A k) (ric A (2 * k)) g β ∧
      0 ≤ pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k)) ∧
      pgrotpRhoHat (ric A k) (ric A (2 * k)) (ric A (3 * k)) < 1 ∧
      0 < pgrotpCHat (ric A k) (ric A (2 * k)) ∧
      IsDTAMSeq A y k f γ β xDTAM ∧
      IsPGROTPSeq A y k k xPGROTP ∧
      (support (xPGROTP 0)).card ≤ k ∧
      restrict (support (xPGROTP 0)) (lsNegGrad A y (xPGROTP 0)) = 0 := by
  let m : ℕ := 5001
  let n : ℕ := 5002
  let k : ℕ := 1
  let A : Matrix (Fin m) (Fin n) ℝ := unitColAugmented m
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let ν : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ (1 / 10 : ℝ)
  let y : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x + ν
  let f : EuclideanSpace ℝ (Fin k) → ℝ := witnessGenMean
  let γ : ℝ := 1 / 2
  let g : ℝ := 1 / 2
  let ρTilde := dtamRhoTilde (ric A 2) (ric A 3) g
  let β : ℝ := dtamBetaBound (ric A 2) ρTilde / 2
  have hδ2_pos : 0 < ric A 2 := ric_two_unitColAugmented_pos (by omega)
  have hδ23 : ric A 2 ≤ ric A 3 := ric_mono A (by omega)
  have hδ3_pos : 0 < ric A 3 := hδ2_pos.trans_le hδ23
  have hδ3_lt_50 : ric A 3 < 1 / 50 := by
    have hle := ric_unitColAugmented_le (m := m) (s := 3) (by omega) (by omega)
    have hlt : Real.sqrt (((3 : ℝ) - 1) / (m : ℝ)) < 1 / 50 := by
      have h := Real.sqrt_lt_sqrt (by positivity)
        (by norm_num [m] : ((3 : ℝ) - 1) / (5001 : ℝ) < (1 / 50 : ℝ) ^ 2)
      rwa [Real.sqrt_sq (by positivity)] at h
    exact hle.trans_lt hlt
  have hδ2_lt1 : ric A 2 < 1 := by linarith
  have hδ3_dtam : ric A 3 < dtamDelta g := by
    have h50_dtam : (1 / 50 : ℝ) < dtamDelta g :=
      (dtamG_lt_zero_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
        dtamG_half_one_fiftieth_lt_zero
    exact hδ3_lt_50.trans h50_dtam
  have hδ3_pg : ric A 3 < pgrotpDeltaStar :=
    hδ3_lt_50.trans ((by norm_num : (1 / 50 : ℝ) < 272 / 1000).trans pgrotpDeltaStar_bounds.1)
  have hsel : SatisfiesSelectionRatioBound (n := n) f γ g := by
    have h := satisfiesSelectionRatioBound_centeredGenMean (n := n) le_rfl (by omega)
      isOpen_univ convex_univ (Set.subset_univ _) (fun _ ↦ zero_lt_one)
      (fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr hab) (Real.contDiff_exp.contDiffOn)
      (strictConvexOn_exp.convexOn) (fun _ _ _ _ _ hab ↦ Real.exp_lt_exp.mpr hab)
      (fun _ ↦ Real.contDiff_exp.contDiffOn) (fun _ ↦ strictConvexOn_exp)
      ⟨1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl,
        fun _ t _ ↦ by simp [sq], fun t _ ↦ by simp [sq]⟩
      (fun z _ ↦ ⟨Real.log (∑ i : Fin 1, (1 : ℝ) * Real.exp (z i)), Set.mem_univ _,
        Real.exp_log (Finset.sum_pos (fun _ _ ↦ mul_pos zero_lt_one (Real.exp_pos _))
          ⟨0, Finset.mem_univ _⟩)⟩)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    dsimp only [f, k, γ, g]
    change SatisfiesSelectionRatioBound witnessGenMean (1 / 2)
      (dtamSelectionRatio witnessGenMean (1 / 2)) at h
    rwa [witnessGenMean_selectionRatio] at h
  have hρT_pos : 0 < ρTilde :=
    dtamRhoTilde_pos (by norm_num) hδ2_lt1 hδ3_pos.le (Or.inl hδ3_pos)
  have hbb_pos : 0 < dtamBetaBound (ric A 2) ρTilde :=
    dtamBetaBound_dtamRhoTilde_pos (by norm_num) (by norm_num) hδ2_pos.le hδ23 hδ3_dtam hρT_pos
  have hβ_pos : 0 < β := half_pos hbb_pos
  have hβ_lt : β < dtamBetaBound (ric A 2) ρTilde := half_lt_self hbb_pos
  have hβ_lt1 : β < 1 :=
    lt_one_of_lt_dtamBetaBound hδ2_pos.le hδ2_lt1 hρT_pos.le hβ_pos.le hβ_lt
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
    simp [x] at h
  have hx_supp : (support x).card ≤ k := by
    have hsub : support x ⊆ {⟨0, by omega⟩} := fun j hj ↦ by
      rw [mem_support_iff, PiLp.single_apply] at hj
      simp only [Finset.mem_singleton]
      by_contra hne
      exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    exact (Finset.card_le_card hsub).trans (by simp [k])
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) h0
    simp [ν] at h
  refine ⟨m, n, k, A, x, y, ν, f, γ, g, β,
    dtamIter A y k f γ β, pgrotpIter A y k k 0,
    le_rfl, by omega, by omega, hasUnitCols_unitColAugmented (by omega),
    by simpa [k] using hδ2_pos, by simpa [k] using hδ3_pos,
    hx_ne, hx_supp, hν_ne, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, hsel,
    by simpa [k] using hδ3_dtam, by simpa [k] using hδ3_pg,
    hβ_pos, by simpa [k, ρTilde] using hβ_lt,
    dtamRho_pos hδ2_lt1 hρT_pos.le hβ_pos.le hβ_lt,
    dtamRho_lt_one hδ2_pos.le hδ2_lt1 hρT_pos.le hβ_pos.le hβ_lt,
    dtamNoiseConst_pos g (ric_nonneg A 1) hδ2_pos.le hδ2_lt1 hβ_lt1,
    pgrotpRhoHat_nonneg (ric A 1) hδ2_lt1 hδ3_pos.le,
    pgrotpRhoHat_lt_one (ric_mono A (by omega)) hδ2_pos.le hδ23 hδ3_pg,
    pgrotpCHat_pos (ric_nonneg A 1) hδ2_pos.le hδ2_lt1,
    isDTAMSeq_dtamIter A y k f γ β,
    isPGROTPSeq_pgrotpIter A y k (by omega) 0,
    by simp, by simp⟩

end JointWitness

end Papers.arxiv_2411_08284
