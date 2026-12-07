module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v2), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19125.Defs
public import Papers.arxiv_2410_19125.Identifiability
public import Papers.arxiv_2410_19125.SpectrumPerturbation
public import Papers.arxiv_2410_19125.GaussianMatrixBounds

import Mathlib.Tactic

/-!
# High-Probability Perturbation and Subspace Estimation Bounds

Formalizes Theorem `thm:probabilistic` from `arXiv:2410.19125v2` (`paper_arxiv_R1.tex:276-290`
and `supplement1_technical_details_v0_arxiv_R1.tex:261-321`).

## Main declarations

* `Papers.«arxiv-2410.19125».orthProj_colSubspace_eq_colProj`: `orthProj (colSubspace A) =
  colProj A`.
* `Papers.«arxiv-2410.19125».probabilisticRate`, `probabilisticRate_def`: non-asymptotic rate in
  Theorem `thm:probabilistic`.
* `Papers.«arxiv-2410.19125».thm_probabilistic_epsOne_general`, `_min`, `_of_le`: `epsOne` bounds
  under rank overestimation (`X_k.rank ≤ rhat_k`).
* `Papers.«arxiv-2410.19125».thm_probabilistic_epsTwo_general`, `_min`, `_of_le`: `epsTwo` bounds
  under exact marginal ranks (`rhat_k = X_k.rank`).
* `Papers.«arxiv-2410.19125».thm_probabilistic_subspace_general`, `_min`, `_of_le`: joint and
  individual subspace error bounds under exact marginal and joint ranks.
* `Papers.«arxiv-2410.19125».thm_probabilistic_general`, `thm_probabilistic`: bundled Theorem
  `thm:probabilistic`.

## Source correspondence

* `paper_arxiv_R1.tex` (Section 3.3, Theorem `thm:probabilistic`).
* `supplement1_technical_details_v0_arxiv_R1.tex` (Appendix A.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19125

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal

section DeterministicBounds

/-- Orthogonal projection onto `colSubspace A` equals `colProj A`. -/
@[simp]
theorem orthProj_colSubspace_eq_colProj {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    orthProj (colSubspace A) = colProj A :=
  (colProj_def A).symm

/-- Non-asymptotic probabilistic error rate
`δ_max * (√n + √r_max) / σ_r + δ_max^2 * (√n + √p_max) * (√p_max + √r_max) / σ_r^2`
from Theorem `thm:probabilistic`. -/
def probabilisticRate (n p₁ p₂ r₁ r₂ : ℕ) (δ_max σ_r : ℝ) : ℝ :=
  δ_max * (Real.sqrt n + Real.sqrt (max r₁ r₂)) / σ_r +
    δ_max ^ 2 * (Real.sqrt n + Real.sqrt (max p₁ p₂)) *
      (Real.sqrt (max p₁ p₂) + Real.sqrt (max r₁ r₂)) / σ_r ^ 2

theorem probabilisticRate_def (n p₁ p₂ r₁ r₂ : ℕ) (δ_max σ_r : ℝ) :
    probabilisticRate n p₁ p₂ r₁ r₂ δ_max σ_r =
      δ_max * (Real.sqrt n + Real.sqrt (max r₁ r₂)) / σ_r +
        δ_max ^ 2 * (Real.sqrt n + Real.sqrt (max p₁ p₂)) *
          (Real.sqrt (max p₁ p₂) + Real.sqrt (max r₁ r₂)) / σ_r ^ 2 := by rfl

private lemma probabilisticRate_nonneg {n p₁ p₂ r₁ r₂ : ℕ} {δ_max σ_r : ℝ}
    (hδ : 0 ≤ δ_max) (hσ : 0 ≤ σ_r) :
    0 ≤ probabilisticRate n p₁ p₂ r₁ r₂ δ_max σ_r := by
  rw [probabilisticRate_def]; positivity

private lemma singularValue_min_pos {n p₁ p₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    {δ₁ δ₂ : ℝ} (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48)
    (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48) :
    0 < min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)) := by
  have hr₁ : 1 ≤ X₁.rank := ((signalToNoiseCondition_def X₁ |δ₁| 48).mp hSNR₁).1
  have hr₂ : 1 ≤ X₂.rank := ((signalToNoiseCondition_def X₂ |δ₂| 48).mp hSNR₂).1
  exact lt_min
    (Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr₁ Nat.zero_lt_one))
    (Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr₂ Nat.zero_lt_one))

private lemma viewRate_le_probabilisticRate {n p₁ p₂ r₁ r₂ pk rk : ℕ}
    {δk δ_max σk σ_r : ℝ} (hp : pk ≤ max p₁ p₂) (hr : rk ≤ max r₁ r₂)
    (hδ : |δk| ≤ δ_max) (hσr : 0 < σ_r) (hσk : σ_r ≤ σk) :
    |δk| * (Real.sqrt n + Real.sqrt rk) / σk +
      δk ^ 2 * (Real.sqrt n + Real.sqrt pk) * (Real.sqrt pk + Real.sqrt rk) / σk ^ 2 ≤
      probabilisticRate n p₁ p₂ r₁ r₂ δ_max σ_r := by
  rw [probabilisticRate_def]
  have hr_s : Real.sqrt rk ≤ Real.sqrt (max (r₁ : ℝ) (r₂ : ℝ)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have hp_s : Real.sqrt pk ≤ Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hp)
  have hδm : 0 ≤ δ_max := (abs_nonneg δk).trans hδ
  have hsq : δk ^ 2 ≤ δ_max ^ 2 := by
    rw [← sq_abs δk]; exact pow_le_pow_left₀ (abs_nonneg δk) hδ 2
  have hn₁ : |δk| * (Real.sqrt n + Real.sqrt rk) ≤
      δ_max * (Real.sqrt n + Real.sqrt (max (r₁ : ℝ) (r₂ : ℝ))) :=
    mul_le_mul hδ (add_le_add_right hr_s _) (by positivity) hδm
  have hn₂ : δk ^ 2 * (Real.sqrt n + Real.sqrt pk) * (Real.sqrt pk + Real.sqrt rk) ≤
      δ_max ^ 2 * (Real.sqrt n + Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ))) *
        (Real.sqrt (max (p₁ : ℝ) (p₂ : ℝ)) + Real.sqrt (max (r₁ : ℝ) (r₂ : ℝ))) :=
    mul_le_mul (mul_le_mul hsq (add_le_add_right hp_s _) (by positivity) (sq_nonneg δ_max))
      (add_le_add hp_s hr_s) (by positivity) (by positivity)
  exact add_le_add (div_le_div₀ (by positivity) hn₁ hσr hσk)
    (div_le_div₀ (by positivity) hn₂ (sq_pos_of_pos hσr) (pow_le_pow_left₀ hσr.le hσk 2))

private lemma exp_tail_le_min (n p₁ p₂ : ℕ) :
    2 * Real.exp (-(max n p₁ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₁ : ℝ)) +
      2 * Real.exp (-(max n p₂ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₂ : ℝ)) ≤
      12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) := by
  have hexp (m : ℕ) (hm : min n (min p₁ p₂) ≤ m) :
      Real.exp (-(m : ℝ)) ≤ Real.exp (-(min n (min p₁ p₂) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hm))
  have h1 := hexp (max n p₁) (le_trans (min_le_left _ _) (le_max_left _ _))
  have h2 := hexp n (min_le_left _ _)
  have h3 := hexp p₁ ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hexp (max n p₂) (le_trans (min_le_left _ _) (le_max_left _ _))
  have h5 := hexp p₂ ((min_le_right _ _).trans (min_le_right _ _))
  simp only [Nat.cast_max] at h1 h4
  linarith

private lemma spectralNorm_orthProj_sub_le_one {n : ℕ}
    (S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.spectralNorm (orthProj S - orthProj T) ≤ 1 := by
  rw [spectralNorm_orthProj_sub]; exact S.projectionGap_le_one T

private lemma epsOne_le_of_proj_bounds {n : ℕ}
    (C₁ C₂ C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {M : ℝ}
    (h₁ : Matrix.spectralNorm (orthProj C₁ * (orthProj C₁ - orthProj C₁hat)) ≤ M)
    (h₂ : Matrix.spectralNorm (orthProj C₂ * (orthProj C₂ - orthProj C₂hat)) ≤ M) :
    epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) ≤ 3 * M := by
  let P₁ := orthProj C₁; let P₂ := orthProj C₂
  let Δ₁ := P₁ - orthProj C₁hat; let Δ₂ := P₂ - orthProj C₂hat
  rw [epsOne_def, deltaMat_def, deltaMat_def]
  change Matrix.spectralNorm (P₁ * (Δ₁ + Δ₂ - Δ₁ * Δ₂) * P₂) ≤ 3 * M
  have hid : P₁ * (Δ₁ + Δ₂ - Δ₁ * Δ₂) * P₂ =
      (P₁ * Δ₁) * P₂ + P₁ * (Δ₂ * P₂) - (P₁ * Δ₁) * (Δ₂ * P₂) := by noncomm_ring
  have hP₁ := spectralNorm_orthProj_le_one C₁
  have hP₂ := spectralNorm_orthProj_le_one C₂
  have hP₁Δ₁_1 : Matrix.spectralNorm (P₁ * Δ₁) ≤ 1 :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hP₁ (spectralNorm_orthProj_sub_le_one C₁ C₁hat)
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hΔ₂P₂ : Matrix.spectralNorm (Δ₂ * P₂) ≤ M := by
    have ht : (Δ₂ * P₂)ᵀ = P₂ * Δ₂ := by
      dsimp only [Δ₂, P₂]
      rw [Matrix.transpose_mul, Matrix.transpose_sub, orthProj_transpose, orthProj_transpose]
    rwa [← Matrix.spectralNorm_transpose (Δ₂ * P₂), ht]
  have ht₁ : Matrix.spectralNorm ((P₁ * Δ₁) * P₂) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hP₂ (Matrix.spectralNorm_nonneg _)).trans
        (by simpa only [mul_one] using h₁))
  have ht₂ : Matrix.spectralNorm (P₁ * (Δ₂ * P₂)) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hP₁ (Matrix.spectralNorm_nonneg _)).trans
        (by simpa only [one_mul] using hΔ₂P₂))
  have ht₃ : Matrix.spectralNorm ((P₁ * Δ₁) * (Δ₂ * P₂)) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul hP₁Δ₁_1 hΔ₂P₂ (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul M))
  rw [hid]
  have h1 := Matrix.spectralNorm_sub_le ((P₁ * Δ₁) * P₂ + P₁ * (Δ₂ * P₂)) ((P₁ * Δ₁) * (Δ₂ * P₂))
  have h2 := Matrix.spectralNorm_add_le ((P₁ * Δ₁) * P₂) (P₁ * (Δ₂ * P₂))
  linarith

private lemma epsTwo_le_of_diff_bounds {n : ℕ}
    (C₁ C₂ C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {M : ℝ}
    (h₁ : Matrix.spectralNorm (orthProj C₁ - orthProj C₁hat) ≤ M)
    (h₂ : Matrix.spectralNorm (orthProj C₂ - orthProj C₂hat) ≤ M) :
    epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) ≤ 3 * M := by
  let P₁ := orthProj C₁; let P₂ := orthProj C₂
  let Δ₁ := P₁ - orthProj C₁hat; let Δ₂ := P₂ - orthProj C₂hat
  rw [epsTwo_def, deltaMat_def, deltaMat_def]
  change Matrix.spectralNorm (P₁ * Δ₂ + Δ₁ * P₂ - Δ₁ * Δ₂) ≤ 3 * M
  have ht₁ : Matrix.spectralNorm (P₁ * Δ₂) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right (spectralNorm_orthProj_le_one C₁)
        (Matrix.spectralNorm_nonneg _)).trans (by simpa only [one_mul] using h₂))
  have ht₂ : Matrix.spectralNorm (Δ₁ * P₂) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (spectralNorm_orthProj_le_one C₂)
        (Matrix.spectralNorm_nonneg _)).trans (by simpa only [mul_one] using h₁))
  have ht₃ : Matrix.spectralNorm (Δ₁ * Δ₂) ≤ M :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul (spectralNorm_orthProj_sub_le_one C₁ C₁hat) h₂
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul M))
  have h1 := Matrix.spectralNorm_sub_le (P₁ * Δ₂ + Δ₁ * P₂) (Δ₁ * Δ₂)
  have h2 := Matrix.spectralNorm_add_le (P₁ * Δ₂) (Δ₁ * P₂)
  linarith

private lemma finrank_colSubspace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Module.finrank ℝ (colSubspace X) = X.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ S)
    (colSubspace_def X)

private lemma finrank_colSubspace_truncatedSVD_eq {n p : ℕ}
    (X Z : Matrix (Fin n) (Fin p) ℝ) (hr : 1 ≤ X.rank)
    (hpert : 2 * Matrix.spectralNorm Z ≤ X.singularValue (X.rank - 1)) :
    Module.finrank ℝ (colSubspace (Matrix.truncatedSVD (X + Z) X.rank)) =
      Module.finrank ℝ (colSubspace X) := by
  have hσ_pos : 0 < X.singularValue (X.rank - 1) :=
    Matrix.singularValue_pos_of_lt_rank (Nat.sub_lt hr Nat.zero_lt_one)
  have hY_pos : 0 < (X + Z).singularValue (X.rank - 1) := by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le (X + Z) X (X.rank - 1))).2
    rw [add_sub_cancel_left] at hw; linarith
  have hr_le : X.rank ≤ (X + Z).rank := by
    have hlt := (Matrix.singularValue_pos_iff (X + Z) (X.rank - 1)).mp hY_pos; omega
  obtain ⟨hUhat_orth, -, hRange_Uhat, -⟩ := truncatedSVD_colSubspace_basis (X + Z) X.rank
  rw [← hRange_Uhat, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hUhat_orth.rank_eq_card,
    Fintype.card_fin, finrank_colSubspace, min_eq_left hr_le]

private lemma norm_indivResidual_le {n : ℕ}
    (J C Jhat Chat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj C) (orthProj Jhat) (orthProj Chat)) ≤
      Matrix.spectralNorm (orthProj C - orthProj Chat) +
        2 * Matrix.spectralNorm (orthProj J - orthProj Jhat) := by
  let PJ := orthProj J; let P := orthProj C
  let Δ := P - orthProj Chat; let ΔJ := PJ - orthProj Jhat
  rw [indivResidual_def, deltaMat_def, deltaMat_def]
  change Matrix.spectralNorm ((1 - PJ) * Δ - ΔJ * P + ΔJ * Δ) ≤
    Matrix.spectralNorm Δ + 2 * Matrix.spectralNorm ΔJ
  have hJp : Matrix.spectralNorm (1 - PJ) ≤ 1 := by
    dsimp only [PJ]; rw [← orthProj_orthogonal J]; exact spectralNorm_orthProj_le_one Jᗮ
  have ht₁ : Matrix.spectralNorm ((1 - PJ) * Δ) ≤ Matrix.spectralNorm Δ :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hJp (Matrix.spectralNorm_nonneg _)).trans_eq (one_mul _))
  have ht₂ : Matrix.spectralNorm (ΔJ * P) ≤ Matrix.spectralNorm ΔJ :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (spectralNorm_orthProj_le_one C)
        (Matrix.spectralNorm_nonneg _)).trans_eq (mul_one _))
  have ht₃ : Matrix.spectralNorm (ΔJ * Δ) ≤ Matrix.spectralNorm ΔJ :=
    (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (spectralNorm_orthProj_sub_le_one C Chat)
        (Matrix.spectralNorm_nonneg _)).trans_eq (mul_one _))
  have h1 := Matrix.spectralNorm_add_le ((1 - PJ) * Δ - ΔJ * P) (ΔJ * Δ)
  have h2 := Matrix.spectralNorm_sub_le ((1 - PJ) * Δ) (ΔJ * P)
  linarith

private lemma indiv_err_le_of_bounds {n : ℕ}
    {I Ihat J C Jhat Chat : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {B gap : ℝ} (hB_nn : 0 ≤ B) (hgap_pos : 0 < gap) (hgap_le_one : gap ≤ 1)
    (hI_err : Matrix.spectralNorm (orthProj I - orthProj Ihat) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj C) (orthProj Jhat) (orthProj Chat)))
    (hΔ : Matrix.spectralNorm (orthProj C - orthProj Chat) ≤ 1152 * B)
    (hΔJ : Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤ 6912 * B / gap) :
    Matrix.spectralNorm (orthProj I - orthProj Ihat) ≤ 29952 * B / gap := by
  have hB_le : B ≤ B / gap := (le_div_iff₀ hgap_pos).mpr (by nlinarith)
  have h2 := hI_err.trans (mul_le_mul_of_nonneg_left ((norm_indivResidual_le J C Jhat Chat).trans
    (add_le_add hΔ (mul_le_mul_of_nonneg_left hΔJ zero_le_two))) zero_le_two)
  calc Matrix.spectralNorm (orthProj I - orthProj Ihat)
      ≤ 2 * (1152 * B + 2 * (6912 * B / gap)) := h2
    _ = 2304 * B + 27648 * (B / gap) := by ring
    _ ≤ 2304 * (B / gap) + 27648 * (B / gap) := by linarith
    _ = 29952 * B / gap := by ring

private lemma subspace_error_of_goodEvent {n p₁ p₂ rhat₁ rhat₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    (Z₁ : Matrix (Fin n) (Fin p₁) ℝ) (Z₂ : Matrix (Fin n) (Fin p₂) ℝ)
    {δ₁ δ₂ : ℝ} (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48)
    (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    {J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank)
    {rhatJ : ℕ} {Jhat Ihat₁ Ihat₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrhatJ : rhatJ = Module.finrank ℝ J)
    (hJhat : IsJointSubspaceEst
      (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂) rhat₂))) rhatJ Jhat)
    (hIhat₁ : IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁) rhat₁))
      (orthProj Jhat) rhat₁ rhatJ Ihat₁)
    (hIhat₂ : IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂) rhat₂))
      (orthProj Jhat) rhat₂ rhatJ Ihat₂)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hZ₁ : Matrix.spectralNorm Z₁ ≤ 24 * |δ₁| * (Real.sqrt n + Real.sqrt p₁))
    (hZ₂ : Matrix.spectralNorm Z₂ ≤ 24 * |δ₂| * (Real.sqrt n + Real.sqrt p₂))
    (hD₁ : Matrix.spectralNorm
      (colProj X₁ - colProj (Matrix.truncatedSVD (X₁ + Z₁) rhat₁)) ≤ 1152 * B)
    (hD₂ : Matrix.spectralNorm
      (colProj X₂ - colProj (Matrix.truncatedSVD (X₂ + Z₂) rhat₂)) ≤ 1152 * B) :
    max (Matrix.spectralNorm (orthProj J - orthProj Jhat))
      (max (Matrix.spectralNorm
          (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj Ihat₁))
        (Matrix.spectralNorm
          (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) - orthProj Ihat₂))) ≤
      29952 * B / (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂)) := by
  subst hrhat₁ hrhat₂ hrhatJ
  let C₁ := colSubspace X₁; let C₂ := colSubspace X₂
  let C₁hat := colSubspace (Matrix.truncatedSVD (X₁ + Z₁) X₁.rank)
  let C₂hat := colSubspace (Matrix.truncatedSVD (X₂ + Z₂) X₂.rank)
  let τ_max := Matrix.spectralNorm (orthProj N₁ * orthProj N₂)
  have hτ_nn : 0 ≤ τ_max := Matrix.spectralNorm_nonneg _
  have hgap_pos : 0 < 1 - τ_max := sub_pos.mpr (spectralNorm_orthProj_nonOrthIndiv_lt_one hdec)
  have hgap_le_one : 1 - τ_max ≤ 1 := by linarith
  have hΔ₁ : Matrix.spectralNorm (orthProj C₁ - orthProj C₁hat) ≤ 1152 * B := by
    simpa only [colProj_def] using hD₁
  have hΔ₂ : Matrix.spectralNorm (orthProj C₂ - orthProj C₂hat) ≤ 1152 * B := by
    simpa only [colProj_def] using hD₂
  have hε₂_le : epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) ≤ 3456 * B :=
    (epsTwo_le_of_diff_bounds C₁ C₂ C₁hat C₂hat hΔ₁ hΔ₂).trans_eq (by ring)
  have hε₁_le : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) ≤ 3456 * B :=
    (epsOne_le_epsTwo C₁ C₂ (orthProj C₁hat) (orthProj C₂hat)).trans hε₂_le
  by_cases hsep : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) <
      1 - τ_max - epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)
  · simp only [colProj_def] at hJhat hIhat₁ hIhat₂
    have hJhat' : IsJointSubspaceEst (symmProdProj (orthProj C₁hat) (orthProj C₂hat))
        (estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
          (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))) Jhat := by
      rwa [estJointRank_eq_finrank_joint hdec C₁hat C₂hat hsep]
    obtain ⟨-, hJerr⟩ := joint_subspace_est_error hdec C₁hat C₂hat Jhat hsep hJhat'
    have hRJ_norm : Matrix.spectralNorm
        (jointResidual (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)) ≤
        3456 * B := by rwa [jointResidual_def, ← epsTwo_def]
    have hRJ_sum : Matrix.spectralNorm
        (jointResidual (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) +
          (jointResidual (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))ᵀ) ≤
        6912 * B := by
      have htri := Matrix.spectralNorm_add_le
        (jointResidual (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))
        (jointResidual (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))ᵀ
      rw [Matrix.spectralNorm_transpose] at htri; linarith
    have hΔJ : Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤ 6912 * B / (1 - τ_max) :=
      hJerr.trans (div_le_div_of_nonneg_right hRJ_sum hgap_pos.le)
    have hfin₁ : Module.finrank ℝ C₁hat = Module.finrank ℝ C₁ := by
      rcases (signalToNoiseCondition_def X₁ |δ₁| 48).mp hSNR₁ with ⟨hr₁_pos, hsnr₁⟩
      exact finrank_colSubspace_truncatedSVD_eq X₁ Z₁ hr₁_pos (by linarith)
    have hfin₂ : Module.finrank ℝ C₂hat = Module.finrank ℝ C₂ := by
      rcases (signalToNoiseCondition_def X₂ |δ₂| 48).mp hSNR₂ with ⟨hr₂_pos, hsnr₂⟩
      exact finrank_colSubspace_truncatedSVD_eq X₂ Z₂ hr₂_pos (by linarith)
    have hI₁_err := indiv_subspace_est_error hdec C₁hat Jhat Ihat₁ hfin₁
      (by rwa [hfin₁, finrank_colSubspace])
    have hI₂_err := indiv_subspace_est_error_right hdec C₂hat Jhat Ihat₂ hfin₂
      (by rwa [hfin₂, finrank_colSubspace])
    exact max_le (hΔJ.trans (div_le_div_of_nonneg_right (by linarith) hgap_pos.le))
      (max_le (indiv_err_le_of_bounds hB_nn hgap_pos hgap_le_one hI₁_err hΔ₁ hΔJ)
        (indiv_err_le_of_bounds hB_nn hgap_pos hgap_le_one hI₂_err hΔ₂ hΔJ))
  · have hlarge : 1 - τ_max ≤ 6912 * B := by linarith
    have hone_le : 1 ≤ 29952 * B / (1 - τ_max) := (one_le_div hgap_pos).mpr (by linarith)
    exact max_le ((spectralNorm_orthProj_sub_le_one J Jhat).trans hone_le)
      (max_le ((spectralNorm_orthProj_sub_le_one (indivSubspace C₁ C₂) Ihat₁).trans hone_le)
        ((spectralNorm_orthProj_sub_le_one (indivSubspace C₂ C₁) Ihat₂).trans hone_le))

end DeterministicBounds

section ProbabilisticTheorems

private def GoodPairEvent {Ω : Type*} {n p₁ p₂ rhat₁ rhat₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    (Z₁ : Ω → Matrix (Fin n) (Fin p₁) ℝ) (Z₂ : Ω → Matrix (Fin n) (Fin p₂) ℝ)
    (δ₁ δ₂ : ℝ) (ω : Ω) : Prop :=
  let B := probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
    (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))
  Matrix.spectralNorm (Z₁ ω) ≤ 24 * |δ₁| * (Real.sqrt n + Real.sqrt p₁) ∧
    Matrix.spectralNorm (Z₂ ω) ≤ 24 * |δ₂| * (Real.sqrt n + Real.sqrt p₂) ∧
    Matrix.spectralNorm
      (colProj X₁ * (colProj X₁ - colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))) ≤
      1152 * B ∧
    Matrix.spectralNorm
      (colProj X₂ * (colProj X₂ - colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) ≤
      1152 * B ∧
    (rhat₁ = X₁.rank →
      Matrix.spectralNorm
        (colProj X₁ - colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁)) ≤ 1152 * B) ∧
    (rhat₂ = X₂.rank →
      Matrix.spectralNorm
        (colProj X₂ - colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤ 1152 * B)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n p₁ p₂ : ℕ} (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
variable {Z₁ : Ω → Matrix (Fin n) (Fin p₁) ℝ} {Z₂ : Ω → Matrix (Fin n) (Fin p₂) ℝ} {δ₁ δ₂ : ℝ}

omit [MeasurableSpace Ω] in
private lemma goodPairEvent_of_view_bounds {rhat₁ rhat₂ : ℕ}
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    {ω : Ω}
    (h₁ : let P := colProj X₁; let Phat := colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁)
      Matrix.spectralNorm (Z₁ ω) ≤ 24 * |δ₁| * (Real.sqrt n + Real.sqrt p₁) ∧
        Matrix.spectralNorm (P * (P - Phat)) ≤
          1152 * (|δ₁| * (Real.sqrt n + Real.sqrt X₁.rank) / X₁.singularValue (X₁.rank - 1) +
            δ₁ ^ 2 * (Real.sqrt n + Real.sqrt p₁) * (Real.sqrt p₁ + Real.sqrt X₁.rank) /
              X₁.singularValue (X₁.rank - 1) ^ 2) ∧
        (rhat₁ = X₁.rank → Matrix.spectralNorm (P - Phat) ≤
          1152 * (|δ₁| * (Real.sqrt n + Real.sqrt X₁.rank) / X₁.singularValue (X₁.rank - 1) +
            δ₁ ^ 2 * (Real.sqrt n + Real.sqrt p₁) * (Real.sqrt p₁ + Real.sqrt X₁.rank) /
              X₁.singularValue (X₁.rank - 1) ^ 2)))
    (h₂ : let P := colProj X₂; let Phat := colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)
      Matrix.spectralNorm (Z₂ ω) ≤ 24 * |δ₂| * (Real.sqrt n + Real.sqrt p₂) ∧
        Matrix.spectralNorm (P * (P - Phat)) ≤
          1152 * (|δ₂| * (Real.sqrt n + Real.sqrt X₂.rank) / X₂.singularValue (X₂.rank - 1) +
            δ₂ ^ 2 * (Real.sqrt n + Real.sqrt p₂) * (Real.sqrt p₂ + Real.sqrt X₂.rank) /
              X₂.singularValue (X₂.rank - 1) ^ 2) ∧
        (rhat₂ = X₂.rank → Matrix.spectralNorm (P - Phat) ≤
          1152 * (|δ₂| * (Real.sqrt n + Real.sqrt X₂.rank) / X₂.singularValue (X₂.rank - 1) +
            δ₂ ^ 2 * (Real.sqrt n + Real.sqrt p₂) * (Real.sqrt p₂ + Real.sqrt X₂.rank) /
              X₂.singularValue (X₂.rank - 1) ^ 2))) :
    GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω := by
  have hσr := singularValue_min_pos X₁ X₂ hSNR₁ hSNR₂
  have hB₁ := viewRate_le_probabilisticRate (n := n) (p₁ := p₁) (p₂ := p₂)
    (r₁ := X₁.rank) (r₂ := X₂.rank) (le_max_left p₁ p₂) (le_max_left X₁.rank X₂.rank)
    (le_max_left |δ₁| |δ₂|) hσr (min_le_left _ _)
  have hB₂ := viewRate_le_probabilisticRate (n := n) (p₁ := p₁) (p₂ := p₂)
    (r₁ := X₁.rank) (r₂ := X₂.rank) (le_max_right p₁ p₂) (le_max_right X₁.rank X₂.rank)
    (le_max_right |δ₁| |δ₂|) hσr (min_le_right _ _)
  exact ⟨h₁.1, h₂.1, h₁.2.1.trans (by linarith), h₂.2.1.trans (by linarith),
    fun h ↦ (h₁.2.2 h).trans (by linarith), fun h ↦ (h₂.2.2 h).trans (by linarith)⟩

private lemma exists_goodEvent_pair_general {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : X₁.rank ≤ rhat₁) (hrhat₂ : X₂.rank ≤ rhat₂) :
    ∃ E : Set Ω, NullMeasurableSet E μ ∧
      μ.real Eᶜ < 2 * Real.exp (-(max n p₁ : ℝ)) + 2 * Real.exp (-(n : ℝ)) +
        2 * Real.exp (-(p₁ : ℝ)) + 2 * Real.exp (-(max n p₂ : ℝ)) + 2 * Real.exp (-(n : ℝ)) +
        2 * Real.exp (-(p₂ : ℝ)) ∧
      ∀ ω ∈ E, GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω := by
  obtain ⟨E₁, hE₁, hE₁c, hg₁⟩ := exists_goodEvent_probab X₁ hZ₁ hrhat₁ hSNR₁
  obtain ⟨E₂, hE₂, hE₂c, hg₂⟩ := exists_goodEvent_probab X₂ hZ₂ hrhat₂ hSNR₂
  refine ⟨E₁ ∩ E₂, hE₁.inter hE₂, ?_,
    fun ω ⟨h₁, h₂⟩ ↦ goodPairEvent_of_view_bounds X₁ X₂ hSNR₁ hSNR₂ (hg₁ ω h₁) (hg₂ ω h₂)⟩
  have hu := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ; rw [Set.compl_inter]; linarith

private lemma exists_goodEvent_pair_of_le {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : X₁.rank ≤ rhat₁) (hrhat₂ : X₂.rank ≤ rhat₂) (hp : max p₁ p₂ ≤ n) :
    ∃ E : Set Ω, NullMeasurableSet E μ ∧
      μ.real Eᶜ < 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) ∧
      ∀ ω ∈ E, GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω := by
  have hp₁ : p₁ ≤ n := (le_max_left p₁ p₂).trans hp
  have hp₂ : p₂ ≤ n := (le_max_right p₁ p₂).trans hp
  obtain ⟨E₁, hE₁, hE₁c, hg₁⟩ := exists_goodEvent_probab_of_le X₁ hZ₁ hrhat₁ hSNR₁ hp₁
  obtain ⟨E₂, hE₂, hE₂c, hg₂⟩ := exists_goodEvent_probab_of_le X₂ hZ₂ hrhat₂ hSNR₂ hp₂
  refine ⟨E₁ ∩ E₂, hE₁.inter hE₂, ?_,
    fun ω ⟨h₁, h₂⟩ ↦ goodPairEvent_of_view_bounds X₁ X₂ hSNR₁ hSNR₂ (hg₁ ω h₁) (hg₂ ω h₂)⟩
  have hu := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
  have h1 : max (n : ℝ) (p₁ : ℝ) = n := max_eq_left (Nat.cast_le.mpr hp₁)
  have h2 : max (n : ℝ) (p₂ : ℝ) = n := max_eq_left (Nat.cast_le.mpr hp₂)
  have hm : max (n : ℝ) (min (p₁ : ℝ) (p₂ : ℝ)) = n :=
    max_eq_left (by exact_mod_cast (min_le_left p₁ p₂).trans hp₁)
  rw [Set.compl_inter, hm]; rw [h1] at hE₁c; rw [h2] at hE₂c; linarith

private lemma prob_of_goodPairEvent {rhat₁ rhat₂ : ℕ} {b : ℝ} {G : Set Ω}
    (hex : ∃ E : Set Ω, NullMeasurableSet E μ ∧ μ.real Eᶜ < b ∧
      ∀ ω ∈ E, GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω)
    (hG : ∀ ω, GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω → ω ∈ G) :
    1 - b < μ.real G := by
  obtain ⟨E, hE, hEc, hgood⟩ := hex
  have hadd := measureReal_add_measureReal_compl₀ hE
  rw [probReal_univ] at hadd
  have hmono := measureReal_mono (fun ω hω ↦ hG ω (hgood ω hω)) (measure_ne_top μ G)
  linarith

/-- Part 1 of Theorem `thm:probabilistic` (general aspect ratios, rank overestimation
`X_k.rank ≤ rhat_k`): bounds `epsOne` by `3456 * probabilisticRate` with probability strictly
greater than `1 - ∑_k (2 exp(-max n p_k) + 2 exp(-n) + 2 exp(-p_k))`. -/
theorem thm_probabilistic_epsOne_general {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : X₁.rank ≤ rhat₁) (hrhat₂ : X₂.rank ≤ rhat₂) :
    1 - (2 * Real.exp (-(max n p₁ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₁ : ℝ)) +
        2 * Real.exp (-(max n p₂ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₂ : ℝ))) <
      μ.real {ω | epsOne (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  refine prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁ hrhat₂)
    fun ω ⟨_, _, hP₁, hP₂, _, _⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq, colProj_def] at hP₁ hP₂ ⊢
  exact (epsOne_le_of_proj_bounds _ _ _ _ hP₁ hP₂).trans_eq (by ring)

/-- Part 1 of Theorem `thm:probabilistic` (rank overestimation, simplified `min n (min p₁ p₂)`
probability tail). -/
theorem thm_probabilistic_epsOne_min {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : X₁.rank ≤ rhat₁) (hrhat₂ : X₂.rank ≤ rhat₂) :
    1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
      μ.real {ω | epsOne (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  have h := thm_probabilistic_epsOne_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁ hrhat₂
  linarith [exp_tail_le_min n p₁ p₂]

/-- Part 1 of Theorem `thm:probabilistic` (rank overestimation with `max p₁ p₂ ≤ n`): achieves
the `1 - 8 exp(-max n p_min)` probability bound. -/
theorem thm_probabilistic_epsOne_of_le {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : X₁.rank ≤ rhat₁) (hrhat₂ : X₂.rank ≤ rhat₂) (hp : max p₁ p₂ ≤ n) :
    1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
      μ.real {ω | epsOne (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  refine prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁ hrhat₂ hp)
    fun ω ⟨_, _, hP₁, hP₂, _, _⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq, colProj_def] at hP₁ hP₂ ⊢
  exact (epsOne_le_of_proj_bounds _ _ _ _ hP₁ hP₂).trans_eq (by ring)

/-- Part 2 of Theorem `thm:probabilistic` (general aspect ratios, exact marginal ranks
`rhat_k = X_k.rank`): bounds `epsTwo` by `3456 * probabilisticRate` with probability strictly
greater than `1 - ∑_k (2 exp(-max n p_k) + 2 exp(-n) + 2 exp(-p_k))`. -/
theorem thm_probabilistic_epsTwo_general {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank) :
    1 - (2 * Real.exp (-(max n p₁ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₁ : ℝ)) +
        2 * Real.exp (-(max n p₂ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₂ : ℝ))) <
      μ.real {ω | epsTwo (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  refine prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁.symm.le hrhat₂.symm.le)
    fun ω ⟨_, _, _, _, hD₁, hD₂⟩ ↦ ?_
  have h₁ := hD₁ hrhat₁; have h₂ := hD₂ hrhat₂
  simp only [Set.mem_ofPred_eq, colProj_def] at h₁ h₂ ⊢
  exact (epsTwo_le_of_diff_bounds _ _ _ _ h₁ h₂).trans_eq (by ring)

/-- Part 2 of Theorem `thm:probabilistic` (exact marginal ranks, simplified `min n (min p₁ p₂)`
probability tail). -/
theorem thm_probabilistic_epsTwo_min {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank) :
    1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
      μ.real {ω | epsTwo (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  have h := thm_probabilistic_epsTwo_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁ hrhat₂
  linarith [exp_tail_le_min n p₁ p₂]

/-- Part 2 of Theorem `thm:probabilistic` (exact marginal ranks with `max p₁ p₂ ≤ n`): achieves
the `1 - 8 exp(-max n p_min)` probability bound. -/
theorem thm_probabilistic_epsTwo_of_le {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank) (hp : max p₁ p₂ ≤ n) :
    1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
      μ.real {ω | epsTwo (colProj X₁) (colProj X₂)
        (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤
        3456 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
          (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))} := by
  refine prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁.symm.le hrhat₂.symm.le hp)
    fun ω ⟨_, _, _, _, hD₁, hD₂⟩ ↦ ?_
  have h₁ := hD₁ hrhat₁; have h₂ := hD₂ hrhat₂
  simp only [Set.mem_ofPred_eq, colProj_def] at h₁ h₂ ⊢
  exact (epsTwo_le_of_diff_bounds _ _ _ _ h₁ h₂).trans_eq (by ring)

section SubspaceAndBundled

variable {J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}

omit [MeasurableSpace Ω] in
private lemma subspace_bound_of_goodPairEvent {rhat₁ rhat₂ : ℕ}
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank)
    {rhatJ : Ω → ℕ} {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrhatJ : ∀ ω, rhatJ ω = Module.finrank ℝ J)
    (hJhat : ∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω))
    (hIhat₁ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω))
    (hIhat₂ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
      (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω))
    {ω : Ω} (hgood : GoodPairEvent (rhat₁ := rhat₁) (rhat₂ := rhat₂) X₁ X₂ Z₁ Z₂ δ₁ δ₂ ω) :
    max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
      (max (Matrix.spectralNorm
          (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
        (Matrix.spectralNorm
          (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) - orthProj (Ihat₂ ω)))) ≤
      29952 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
        (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1))) /
        (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂)) := by
  obtain ⟨hZ₁_le, hZ₂_le, -, -, hD₁, hD₂⟩ := hgood
  have hB_nn := probabilisticRate_nonneg (n := n) (p₁ := p₁) (p₂ := p₂)
    (r₁ := X₁.rank) (r₂ := X₂.rank) (δ_max := max |δ₁| |δ₂|)
    (le_max_of_le_left (abs_nonneg δ₁)) (singularValue_min_pos X₁ X₂ hSNR₁ hSNR₂).le
  exact subspace_error_of_goodEvent X₁ X₂ (Z₁ ω) (Z₂ ω) hSNR₁ hSNR₂ hdec hrhat₁ hrhat₂
    (hrhatJ ω) (hJhat ω) (hIhat₁ ω) (hIhat₂ ω) hB_nn hZ₁_le hZ₂_le (hD₁ hrhat₁) (hD₂ hrhat₂)

/-- Part 3 of Theorem `thm:probabilistic` (general aspect ratios, exact marginal and joint ranks):
bounds the maximum of the joint and both individual subspace projection errors by
`29952 * probabilisticRate / (1 - τ_max)` with probability strictly greater than
`1 - ∑_k (2 exp(-max n p_k) + 2 exp(-n) + 2 exp(-p_k))`. -/
theorem thm_probabilistic_subspace_general {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank)
    {rhatJ : Ω → ℕ} {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrhatJ : ∀ ω, rhatJ ω = Module.finrank ℝ J)
    (hJhat : ∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω))
    (hIhat₁ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω))
    (hIhat₂ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
      (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω)) :
    1 - (2 * Real.exp (-(max n p₁ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₁ : ℝ)) +
        2 * Real.exp (-(max n p₂ : ℝ)) + 2 * Real.exp (-(n : ℝ)) + 2 * Real.exp (-(p₂ : ℝ))) <
      μ.real {ω |
        max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
          (max (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
            (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) - orthProj (Ihat₂ ω)))) ≤
          29952 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
            (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1))) /
            (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂))} :=
  prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁.symm.le hrhat₂.symm.le)
    fun _ h ↦ subspace_bound_of_goodPairEvent X₁ X₂ hSNR₁ hSNR₂ hdec hrhat₁ hrhat₂ hrhatJ hJhat
      hIhat₁ hIhat₂ h

/-- Part 3 of Theorem `thm:probabilistic` (exact marginal and joint ranks, simplified
`min n (min p₁ p₂)` probability tail). -/
theorem thm_probabilistic_subspace_min {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank)
    {rhatJ : Ω → ℕ} {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrhatJ : ∀ ω, rhatJ ω = Module.finrank ℝ J)
    (hJhat : ∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω))
    (hIhat₁ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω))
    (hIhat₂ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
      (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω)) :
    1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
      μ.real {ω |
        max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
          (max (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
            (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) - orthProj (Ihat₂ ω)))) ≤
          29952 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
            (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1))) /
            (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂))} := by
  have h := thm_probabilistic_subspace_general X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hdec hrhat₁ hrhat₂
    hrhatJ hJhat hIhat₁ hIhat₂
  linarith [exp_tail_le_min n p₁ p₂]

/-- Part 3 of Theorem `thm:probabilistic` (exact marginal and joint ranks with `max p₁ p₂ ≤ n`):
achieves the `1 - 8 exp(-max n p_min)` probability bound. -/
theorem thm_probabilistic_subspace_of_le {rhat₁ rhat₂ : ℕ}
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hrhat₁ : rhat₁ = X₁.rank) (hrhat₂ : rhat₂ = X₂.rank)
    {rhatJ : Ω → ℕ} {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hrhatJ : ∀ ω, rhatJ ω = Module.finrank ℝ J)
    (hJhat : ∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω))
    (hIhat₁ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
      (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω))
    (hIhat₂ : ∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
      (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω))
    (hp : max p₁ p₂ ≤ n) :
    1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
      μ.real {ω |
        max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
          (max (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
            (Matrix.spectralNorm
              (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) - orthProj (Ihat₂ ω)))) ≤
          29952 * probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
            (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1))) /
            (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂))} :=
  prob_of_goodPairEvent X₁ X₂
    (exists_goodEvent_pair_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hrhat₁.symm.le hrhat₂.symm.le hp)
    fun _ h ↦ subspace_bound_of_goodPairEvent X₁ X₂ hSNR₁ hSNR₂ hdec hrhat₁ hrhat₂ hrhatJ hJhat
      hIhat₁ hIhat₂ h

/-- **Bundled Theorem `thm:probabilistic` (general aspect ratios)**: combines Parts 1–3 with
tail probability `1 - 12 exp(-min n (min p₁ p₂))` for arbitrary dimensions `n, p₁, p₂`. -/
theorem thm_probabilistic_general
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂) :
    let rate := probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
      (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))
    (∀ rhat₁ rhat₂ : ℕ, X₁.rank ≤ rhat₁ → X₂.rank ≤ rhat₂ →
      1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
        μ.real {ω | epsOne (colProj X₁) (colProj X₂)
          (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
          (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤ 3456 * rate}) ∧
    (∀ {rhat₁ rhat₂ : ℕ}, rhat₁ = X₁.rank → rhat₂ = X₂.rank →
      1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
        μ.real {ω | epsTwo (colProj X₁) (colProj X₂)
          (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
          (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤ 3456 * rate}) ∧
    (∀ {rhat₁ rhat₂ : ℕ} {rhatJ : Ω → ℕ}
        {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))},
      rhat₁ = X₁.rank → rhat₂ = X₂.rank → (∀ ω, rhatJ ω = Module.finrank ℝ J) →
      (∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω)) →
      (∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω)) →
      (∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
        (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω)) →
      1 - 12 * Real.exp (-(min n (min p₁ p₂) : ℝ)) <
        μ.real {ω |
          max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
            (max (Matrix.spectralNorm
                (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
              (Matrix.spectralNorm
                (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) -
                  orthProj (Ihat₂ ω)))) ≤
            29952 * rate / (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂))}) :=
  ⟨fun _ _ hr₁ hr₂ ↦ thm_probabilistic_epsOne_min X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hr₁ hr₂,
    fun hr₁ hr₂ ↦ thm_probabilistic_epsTwo_min X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hr₁ hr₂,
    fun hr₁ hr₂ hrJ hJ hI₁ hI₂ ↦
      thm_probabilistic_subspace_min X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hdec hr₁ hr₂ hrJ hJ hI₁ hI₂⟩

/-- **Bundled Theorem `thm:probabilistic` (`max p₁ p₂ ≤ n`)**: combines Parts 1–3 under
`max p₁ p₂ ≤ n` with tail probability `1 - 8 exp(-max n (min p₁ p₂))`. -/
theorem thm_probabilistic
    (hZ₁ : HasIIDGaussianEntries μ Z₁ δ₁) (hZ₂ : HasIIDGaussianEntries μ Z₂ δ₂)
    (hSNR₁ : SignalToNoiseCondition X₁ |δ₁| 48) (hSNR₂ : SignalToNoiseCondition X₂ |δ₂| 48)
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂)
    (hp : max p₁ p₂ ≤ n) :
    let rate := probabilisticRate n p₁ p₂ X₁.rank X₂.rank (max |δ₁| |δ₂|)
      (min (X₁.singularValue (X₁.rank - 1)) (X₂.singularValue (X₂.rank - 1)))
    (∀ rhat₁ rhat₂ : ℕ, X₁.rank ≤ rhat₁ → X₂.rank ≤ rhat₂ →
      1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
        μ.real {ω | epsOne (colProj X₁) (colProj X₂)
          (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
          (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤ 3456 * rate}) ∧
    (∀ {rhat₁ rhat₂ : ℕ}, rhat₁ = X₁.rank → rhat₂ = X₂.rank →
      1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
        μ.real {ω | epsTwo (colProj X₁) (colProj X₂)
          (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
          (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂)) ≤ 3456 * rate}) ∧
    (∀ {rhat₁ rhat₂ : ℕ} {rhatJ : Ω → ℕ}
        {Jhat Ihat₁ Ihat₂ : Ω → Submodule ℝ (EuclideanSpace ℝ (Fin n))},
      rhat₁ = X₁.rank → rhat₂ = X₂.rank → (∀ ω, rhatJ ω = Module.finrank ℝ J) →
      (∀ ω, IsJointSubspaceEst (symmProdProj (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))) (rhatJ ω) (Jhat ω)) →
      (∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₁ + Z₁ ω) rhat₁))
        (orthProj (Jhat ω)) rhat₁ (rhatJ ω) (Ihat₁ ω)) →
      (∀ ω, IsIndivSubspaceEst (colProj (Matrix.truncatedSVD (X₂ + Z₂ ω) rhat₂))
        (orthProj (Jhat ω)) rhat₂ (rhatJ ω) (Ihat₂ ω)) →
      1 - 8 * Real.exp (-(max n (min p₁ p₂) : ℝ)) <
        μ.real {ω |
          max (Matrix.spectralNorm (orthProj J - orthProj (Jhat ω)))
            (max (Matrix.spectralNorm
                (orthProj (indivSubspace (colSubspace X₁) (colSubspace X₂)) - orthProj (Ihat₁ ω)))
              (Matrix.spectralNorm
                (orthProj (indivSubspace (colSubspace X₂) (colSubspace X₁)) -
                  orthProj (Ihat₂ ω)))) ≤
            29952 * rate / (1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂))}) :=
  ⟨fun _ _ hr₁ hr₂ ↦ thm_probabilistic_epsOne_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hr₁ hr₂ hp,
    fun hr₁ hr₂ ↦ thm_probabilistic_epsTwo_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hr₁ hr₂ hp,
    fun hr₁ hr₂ hrJ hJ hI₁ hI₂ ↦
      thm_probabilistic_subspace_of_le X₁ X₂ hZ₁ hZ₂ hSNR₁ hSNR₂ hdec hr₁ hr₂ hrJ hJ hI₁ hI₂ hp⟩

end SubspaceAndBundled

end ProbabilisticTheorems

end Papers.arxiv_2410_19125
