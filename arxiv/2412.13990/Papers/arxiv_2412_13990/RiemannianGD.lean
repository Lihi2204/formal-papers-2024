module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.HessianAndGradientBounds
public import Papers.arxiv_2412_13990.OrthogonalComponents
public import Papers.arxiv_2412_13990.OrthogonalDistanceBounds
public import Papers.arxiv_2412_13990.OrthogonalDistanceFormula
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm
public import Papers.arxiv_2412_13990.ProcrustesConvexity
public import Papers.arxiv_2412_13990.ProcrustesLandscape
public import Papers.arxiv_2412_13990.RiemannianGDLinear
public import Papers.arxiv_2412_13990.Smoothness

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sublinear Convergence of Riemannian Gradient Descent and Non-Vacuity Witnesses

This module formalizes the sublinear $\mathcal{O}(1/t)$ convergence rate of Riemannian gradient
descent without a singular-value gap (`\label{thm:GD_conv_no_gap1}`, Theorem 11) from Section 5
of Alimisis and Vandereycken (`arXiv:2412.13990`), together with concrete `Fin 2` non-vacuity
witnesses confirming joint satisfiability of Theorems 10 and 11.

## Main declarations

* `Papers.arxiv_2412_13990.rgd_algebraic_convergence`: Theorem 11.
* `Papers.arxiv_2412_13990.rgd_linear_convergence_nonvacuous_fin_two`,
  `Papers.arxiv_2412_13990.rgd_algebraic_convergence_nonvacuous_fin_two`: concrete `Fin 2` joint
  non-vacuity checks for Theorems 10 and 11 (including singular nonzero $C = \mathrm{diag}(0,2)$).

## Source correspondence

* `main.tex` Section 5 (`\label{thm:GD_conv_no_gap1}`,
  lines 795–900).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

section RGDAlgebraicConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma rgdIterates_det_mul_eq_one {C : Matrix n n ℝ} (hC : C ≠ 0)
    {X_star X₀ : Matrix.orthogonalGroup n ℝ}
    (D₀ : OrthBlockData n) (P₀ : Matrix.orthogonalGroup n ℝ)
    (hdecomp₀ : ((X₀⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P₀ : Matrix n n ℝ) * D₀.blockDiag * (P₀ : Matrix n n ℝ)ᵀ)
    (heven₀ : Even D₀.n_pi) (hdist₀ : orthDist X₀ X_star < Real.pi)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η ≤ (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C))
    (hdist_le : ∀ s : ℕ, orthDist (rgdIterates C η X₀ s) X_star ≤ orthDist X₀ X_star)
    (s : ℕ) :
    ((rgdIterates C η X₀ s : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).det *
      (X_star : Matrix n n ℝ).det = 1 := by
  have hdet0 := det_mul_eq_neg_one_pow_n_pi X₀ X_star D₀ P₀ hdecomp₀
  have hdet_prod₀ : (X₀ : Matrix n n ℝ).det * (X_star : Matrix n n ℝ).det = 1 := by
    rw [Matrix.det_mul] at hdet0
    rw [hdet0, heven₀.neg_one_pow]
  induction s with
  | zero => exact hdet_prod₀
  | succ s ih =>
    let Xs := rgdIterates C η X₀ s
    obtain ⟨Ds, Ps, hdecomps⟩ := exists_orthBlockData (Xs⁻¹ * X_star)
    have hevens : Even Ds.n_pi := by
      have hd := det_mul_eq_neg_one_pow_n_pi Xs X_star Ds Ps hdecomps
      rw [Matrix.det_mul] at hd
      dsimp only [Xs] at hd
      rw [ih] at hd
      exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hd.symm
    obtain ⟨_, _, hη_as⟩ :=
      rgd_step_data_of_dist_lt_pi hC Ds Ps hdecomps hevens (hdist_le s) hdist₀ hη_le
    have ha_s1 : (1 + Real.cos Ds.maxAngle) / 4 ≤ 1 / 2 := by
      linarith only [Real.cos_le_one Ds.maxAngle]
    have hL_pos : 0 < sigmaMax C :=
      lt_of_le_of_ne (sigmaMax_nonneg C) (Ne.symm (mt (sigmaMax_eq_zero_iff C).mp hC))
    obtain ⟨_, _, heven_step⟩ := orthLog_rgdStep_of_step_le hC Xs hη0
      (hη_as.trans (div_le_div_of_nonneg_right ha_s1 hL_pos.le))
    rw [rgdIterates_succ]
    change ((rgdStep C η Xs : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).det *
      (X_star : Matrix n n ℝ).det = 1
    rw [rgdStep_det_eq_of_even Xs heven_step]
    exact ih

private lemma rgd_init_subopt_le {C : Matrix n n ℝ} (hC : C ≠ 0)
    {X_star X₀ : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (hdet_prod₀ : (X₀ : Matrix n n ℝ).det * (X_star : Matrix n n ℝ).det = 1)
    (hdist₀ : orthDist X₀ X_star < Real.pi)
    {η : ℝ} (hη_le : η ≤ (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)) :
    procrustesObj C X₀ - procrustesMinVal C ≤ (sigmaMax C / 2) * orthDist X₀ X_star ^ 2 := by
  obtain ⟨D_rev, P_rev, hdec_rev⟩ := exists_orthBlockData (X_star⁻¹ * X₀)
  have heven_rev : Even D_rev.n_pi := by
    have hd := det_mul_eq_neg_one_pow_n_pi X_star X₀ D_rev P_rev hdec_rev
    rw [Matrix.det_mul, mul_comm, hdet_prod₀] at hd
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hd.symm
  have hdist_rev : orthDist X_star X₀ < Real.pi := by rwa [orthDist_comm]
  have hη_le_rev : η ≤ (1 + Real.cos (orthDist X_star X₀)) / (4 * sigmaMax C) := by
    rwa [orthDist_comm]
  obtain ⟨hpi_rev, _, _⟩ :=
    rgd_step_data_of_dist_lt_pi hC D_rev P_rev hdec_rev heven_rev le_rfl hdist_rev hη_le_rev
  have hdesc0 := procrustes_descent_inequality C D_rev P_rev hdec_rev hpi_rev
  have hgrad_star : procrustesGrad C X_star = 0 := by
    obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
    have hXT := minimizer_transpose_mul_transpose_eq hσ hsvd hmin
    have hsym : ((X_star : Matrix n n ℝ)ᵀ * Cᵀ).IsSymm := by
      rw [Matrix.IsSymm, hXT, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [procrustesGrad_def, skewPart_of_isSymm hsym, Matrix.mul_zero]
  rw [hgrad_star, Matrix.mul_zero, Matrix.trace_zero, zero_add, hmin, orthDist_comm] at hdesc0
  exact hdesc0

private lemma rgd_algebraic_step {C : Matrix n n ℝ} (hC : C ≠ 0)
    {X_star X₀ : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (hdist₀ : orthDist X₀ X_star < Real.pi)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C))
    (Xs : Matrix.orthogonalGroup n ℝ)
    (hdist_s : orthDist Xs X_star ≤ orthDist X₀ X_star)
    (hdet_s : (Xs : Matrix n n ℝ).det * (X_star : Matrix n n ℝ).det = 1) :
    let C₀ := (1 + Real.cos (orthDist X₀ X_star)) / 4
    let Δs := procrustesObj C Xs - procrustesMinVal C
    let Δsucc := procrustesObj C (rgdStep C η Xs) - procrustesMinVal C
    Δsucc ≤ Δs ∧
      (1 / C₀) * Δsucc - (1 / C₀ - 1) * Δs ≤
        (1 / (4 * C₀ * η)) *
          (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2) := by
  dsimp only
  let L := sigmaMax C
  let C₀ := (1 + Real.cos (orthDist X₀ X_star)) / 4
  let Δs := procrustesObj C Xs - procrustesMinVal C
  let Δsucc := procrustesObj C (rgdStep C η Xs) - procrustesMinVal C
  have hL_pos : 0 < L :=
    lt_of_le_of_ne (sigmaMax_nonneg C) (Ne.symm (mt (sigmaMax_eq_zero_iff C).mp hC))
  have hcos_gt : -1 < Real.cos (orthDist X₀ X_star) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (orthDist_nonneg X₀ X_star) le_rfl hdist₀
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    linarith only [hcos_gt]
  have hC₀_le : C₀ ≤ 1 / 2 := by
    dsimp only [C₀]
    linarith only [Real.cos_le_one (orthDist X₀ X_star)]
  have hη_C₀ : η ≤ C₀ / L := by
    have h1 : (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C) = C₀ / L := by
      dsimp only [C₀, L]; ring
    exact hη_le.trans_eq h1
  obtain ⟨Ds, Ps, hdecomps⟩ := exists_orthBlockData (Xs⁻¹ * X_star)
  have hevens : Even Ds.n_pi := by
    have hd := det_mul_eq_neg_one_pow_n_pi Xs X_star Ds Ps hdecomps
    rw [Matrix.det_mul, hdet_s] at hd
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hd.symm
  obtain ⟨hpis, ha_ge, hη_as⟩ :=
    rgd_step_data_of_dist_lt_pi hC Ds Ps hdecomps hevens hdist_s hdist₀ hη_le
  have ha_s1 : (1 + Real.cos Ds.maxAngle) / 4 ≤ 1 / 2 := by
    linarith only [Real.cos_le_one Ds.maxAngle]
  have hη_half : η ≤ (1 / 2) / sigmaMax C :=
    hη_as.trans (div_le_div_of_nonneg_right ha_s1 hL_pos.le)
  obtain ⟨hlog_step, hdist_step_sq, _⟩ :=
    orthLog_rgdStep_of_step_le hC Xs hη_pos.le hη_half
  obtain ⟨D_step, P_step, hdec_step, hpi_step⟩ :=
    exists_rgdStep_blockData_n_pi_zero hC Xs hη_pos.le
      (hη_half.trans (div_le_div_of_nonneg_right (by norm_num) hL_pos.le))
  have hdesc := procrustes_descent_inequality C D_step P_step hdec_step hpi_step
  have htr_step : Matrix.trace ((orthLog Xs (rgdStep C η Xs))ᵀ * procrustesGrad C Xs) =
      -η * ‖procrustesGrad C Xs‖ ^ 2 := by
    rw [hlog_step, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
      ← frobenius_inner_eq_trace_transpose_mul, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hΔ_diff : Δsucc - Δs ≤ (-η + (L / 2) * η ^ 2) * ‖procrustesGrad C Xs‖ ^ 2 := by
    have hterm_sq : (L / 2) * orthDist Xs (rgdStep C η Xs) ^ 2 ≤
        (L / 2) * (η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdist_step_sq (by positivity)
    calc
      Δsucc - Δs = procrustesObj C (rgdStep C η Xs) - procrustesObj C Xs := by
        dsimp only [Δsucc, Δs]; ring
      _ ≤ Matrix.trace ((orthLog Xs (rgdStep C η Xs))ᵀ * procrustesGrad C Xs) +
            (L / 2) * orthDist Xs (rgdStep C η Xs) ^ 2 := hdesc
      _ ≤ (-η) * ‖procrustesGrad C Xs‖ ^ 2 + (L / 2) * (η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) := by
          rw [htr_step]
          exact add_le_add le_rfl hterm_sq
      _ = (-η + (L / 2) * η ^ 2) * ‖procrustesGrad C Xs‖ ^ 2 := by ring
  have hLη : L * η ≤ 1 / 2 := by
    have h1 : η * L ≤ (C₀ / L) * L := mul_le_mul_of_nonneg_right hη_C₀ hL_pos.le
    rw [div_mul_cancel₀ C₀ hL_pos.ne'] at h1
    linarith only [h1, hC₀_le]
  have hcoeff_neg : -η + (L / 2) * η ^ 2 ≤ 0 := by
    have hfac : -1 + (L * η) / 2 ≤ 0 := by linarith only [hLη]
    have hid : -η + (L / 2) * η ^ 2 = η * (-1 + (L * η) / 2) := by ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hη_pos.le hfac
  have hmono_step : Δsucc ≤ Δs := by
    have hmul : (-η + (L / 2) * η ^ 2) * ‖procrustesGrad C Xs‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_neg (sq_nonneg _)
    linarith only [hΔ_diff, hmul]
  have hwqc := procrustes_geodesic_wqc C hmin Ds Ps hdecomps hpis
  have hwqc_C₀ : 2 * C₀ * Δs ≤ Matrix.trace ((-orthLog Xs X_star)ᵀ * procrustesGrad C Xs) := by
    have hΔ_nonneg : 0 ≤ Δs := by
      have hsm := procrustes_grad_norm_sq_le hC Xs
      have hnn : 0 ≤ (1 / (2 * sigmaMax C)) * ‖procrustesGrad C Xs‖ ^ 2 := by positivity
      exact hnn.trans hsm
    have hc_le : 2 * C₀ ≤ (1 / 2 : ℝ) * (1 + Real.cos Ds.maxAngle) := by
      dsimp only [C₀]; linarith only [ha_ge]
    exact (mul_le_mul_of_nonneg_right hc_le hΔ_nonneg).trans hwqc
  have hloc := orthDist_sq_le_law_of_cosines (rgdStep C η Xs) X_star Xs
    D_step P_step hdec_step hpi_step Ds Ps hdecomps hpis
  have hinner_step : Inner.inner ℝ (orthLog Xs (rgdStep C η Xs)) (orthLog Xs X_star) =
      η * Matrix.trace ((-orthLog Xs X_star)ᵀ * procrustesGrad C Xs) := by
    rw [real_inner_comm, hlog_step, frobenius_inner_eq_trace_transpose_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, smul_eq_mul]
    ring
  have hΔ_bound : Δs ≤
      (1 / (4 * C₀ * η)) * (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2) +
        (η / (4 * C₀)) * ‖procrustesGrad C Xs‖ ^ 2 := by
    have h1 : 4 * C₀ * η * Δs ≤
        orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2 +
          η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2 := by
      have h2 : 4 * C₀ * η * Δs ≤
          2 * Inner.inner ℝ (orthLog Xs (rgdStep C η Xs)) (orthLog Xs X_star) := by
        rw [hinner_step]
        have hmul := mul_le_mul_of_nonneg_left hwqc_C₀ (by positivity : (0 : ℝ) ≤ 2 * η)
        linarith only [hmul]
      linarith only [hloc, hdist_step_sq, h2]
    have hden : 0 < 4 * C₀ * η := by positivity
    have hdiv : Δs ≤
        (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2 +
          η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀ * η) :=
      (le_div_iff₀' hden).mpr h1
    have hsplit : (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2 +
        η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀ * η) =
        (1 / (4 * C₀ * η)) * (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2) +
          (η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀ * η) := by
      rw [add_div, one_div_mul_eq_div]
    have hterm2 : (η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀ * η) =
        (η / (4 * C₀)) * ‖procrustesGrad C Xs‖ ^ 2 := by
      have hη_ne : η ≠ 0 := hη_pos.ne'
      calc
        (η ^ 2 * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀ * η)
          = ((η * ‖procrustesGrad C Xs‖ ^ 2) * η) / ((4 * C₀) * η) := by ring
        _ = (η * ‖procrustesGrad C Xs‖ ^ 2) / (4 * C₀) := mul_div_mul_right _ _ hη_ne
        _ = (η / (4 * C₀)) * ‖procrustesGrad C Xs‖ ^ 2 := (div_mul_eq_mul_div _ _ _).symm
    exact hdiv.trans_eq (by rw [hsplit, hterm2])
  have hcomb_step : (1 / C₀) * Δsucc - (1 / C₀ - 1) * Δs ≤
      (1 / (4 * C₀ * η)) * (orthDist Xs X_star ^ 2 - orthDist (rgdStep C η Xs) X_star ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_diff (by positivity : (0 : ℝ) ≤ 1 / C₀)
    have hgrad_neg : (1 / C₀) * ((-η + (L / 2) * η ^ 2) * ‖procrustesGrad C Xs‖ ^ 2) +
        (η / (4 * C₀)) * ‖procrustesGrad C Xs‖ ^ 2 ≤ 0 := by
      have hfac : (1 / C₀) * (-η + (L / 2) * η ^ 2) + η / (4 * C₀) ≤ 0 := by
        have hid : (1 / C₀) * (-η + (L / 2) * η ^ 2) + η / (4 * C₀) =
            (η / (2 * C₀)) * (L * η - 3 / 2) := by
          field_simp [hC₀_pos.ne']
          ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hLη])
      have hid2 : (1 / C₀) * ((-η + (L / 2) * η ^ 2) * ‖procrustesGrad C Xs‖ ^ 2) +
          (η / (4 * C₀)) * ‖procrustesGrad C Xs‖ ^ 2 =
          ((1 / C₀) * (-η + (L / 2) * η ^ 2) + η / (4 * C₀)) *
            ‖procrustesGrad C Xs‖ ^ 2 := by ring
      rw [hid2]
      exact mul_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg _)
    have hid_lhs : (1 / C₀) * (Δsucc - Δs) + Δs = (1 / C₀) * Δsucc - (1 / C₀ - 1) * Δs := by ring
    have hsum := add_le_add h1 hΔ_bound
    rw [hid_lhs] at hsum
    linarith only [hsum, hgrad_neg]
  exact ⟨hmono_step, hcomb_step⟩

/-- Theorem 11 (`\label{thm:GD_conv_no_gap1}`, Sublinear $\mathcal{O}(1/t)$ convergence of RGD
without a singular-value gap, lines 795–899): for any nonzero square matrix $C \neq 0$ (possibly
singular, $\sigma_{\min}(C) = 0$), global minimizer $X_*$, and initial iterate $X_0$ in the same
connected component of $\mathbb{O}(n)$ (`Even D₀.n_pi`) with $\mathrm{dist}(X_0, X_*) < \pi$,
Riemannian gradient descent with fixed step size
$0 < \eta \leq \frac{1 + \cos(\mathrm{dist}(X_0, X_*))}{4 \sigma_{\max}(C)}$ satisfies
$$f(X_t) - f_* \leq \frac{2 L + \frac{1}{\eta}}{(1 + \cos(\mathrm{dist}(X_0, X_*))) t + 4}
  \mathrm{dist}^2(X_0, X_*)$$
for all $t \in \mathbb{N}$, where $L = \sigma_{\max}(C)$. -/
theorem rgd_algebraic_convergence {C : Matrix n n ℝ} (hC : C ≠ 0)
    {X_star X₀ : Matrix.orthogonalGroup n ℝ}
    (hmin : procrustesObj C X_star = procrustesMinVal C)
    (D₀ : OrthBlockData n) (P₀ : Matrix.orthogonalGroup n ℝ)
    (hdecomp₀ : ((X₀⁻¹ * X_star : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P₀ : Matrix n n ℝ) * D₀.blockDiag * (P₀ : Matrix n n ℝ)ᵀ)
    (heven₀ : Even D₀.n_pi) (hdist₀ : orthDist X₀ X_star < Real.pi)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)) (t : ℕ) :
    procrustesObj C (rgdIterates C η X₀ t) - procrustesMinVal C ≤
      ((2 * sigmaMax C + 1 / η) /
        ((1 + Real.cos (orthDist X₀ X_star)) * (t : ℝ) + 4)) * orthDist X₀ X_star ^ 2 := by
  let L := sigmaMax C
  let C₀ := (1 + Real.cos (orthDist X₀ X_star)) / 4
  let X : ℕ → Matrix.orthogonalGroup n ℝ := rgdIterates C η X₀
  let Δ : ℕ → ℝ := fun s ↦ procrustesObj C (X s) - procrustesMinVal C
  have hcos_gt : -1 < Real.cos (orthDist X₀ X_star) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (orthDist_nonneg X₀ X_star) le_rfl hdist₀
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    linarith only [hcos_gt]
  have hlin : ∀ s : ℕ, orthDist (X s) X_star ≤ orthDist X₀ X_star := fun s ↦
    (rgd_linear_convergence hC hmin D₀ P₀ hdecomp₀ heven₀ hdist₀ hη_pos.le hη_le s).2
  have hdet_s : ∀ s : ℕ,
      ((X s : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).det *
        (X_star : Matrix n n ℝ).det = 1 :=
    rgdIterates_det_mul_eq_one hC D₀ P₀ hdecomp₀ heven₀ hdist₀ hη_pos.le hη_le hlin
  have hstep_rels : ∀ s : ℕ,
      Δ (s + 1) ≤ Δ s ∧
      (1 / C₀) * Δ (s + 1) - (1 / C₀ - 1) * Δ s ≤
        (1 / (4 * C₀ * η)) * (orthDist (X s) X_star ^ 2 - orthDist (X (s + 1)) X_star ^ 2) :=
    fun s ↦ rgd_algebraic_step hC hmin hdist₀ hη_pos hη_le (X s) (hlin s) (hdet_s s)
  have htel : (1 / C₀) * Δ t + ∑ s ∈ Finset.range t, Δ s ≤
      (1 / C₀) * Δ 0 +
        (1 / (4 * C₀ * η)) * (orthDist (X 0) X_star ^ 2 - orthDist (X t) X_star ^ 2) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h2 := (hstep_rels t).2
      linarith only [ih, h2]
  have hΔ_mono : ∀ s ≤ t, Δ t ≤ Δ s := fun s hst ↦
    antitone_nat_of_succ_le (fun k ↦ (hstep_rels k).1) hst
  have hsum_ge : (t : ℝ) * Δ t ≤ ∑ s ∈ Finset.range t, Δ s := by
    calc
      (t : ℝ) * Δ t = ∑ _ ∈ Finset.range t, Δ t := by simp
      _ ≤ ∑ s ∈ Finset.range t, Δ s :=
          Finset.sum_le_sum fun s hs ↦ hΔ_mono s (Finset.mem_range.mp hs).le
  have hΔ0_le : Δ 0 ≤ (L / 2) * orthDist X₀ X_star ^ 2 :=
    rgd_init_subopt_le hC hmin (hdet_s 0) hdist₀ hη_le
  have hdrop : (1 / (4 * C₀ * η)) * (orthDist (X 0) X_star ^ 2 - orthDist (X t) X_star ^ 2) ≤
      (1 / (4 * C₀ * η)) * orthDist X₀ X_star ^ 2 := by
    have hnn : 0 ≤ 1 / (4 * C₀ * η) := by positivity
    have hsub : orthDist (X 0) X_star ^ 2 - orthDist (X t) X_star ^ 2 ≤ orthDist X₀ X_star ^ 2 := by
      have h0 : X 0 = X₀ := rgdIterates_zero C η X₀
      rw [h0]
      linarith only [sq_nonneg (orthDist (X t) X_star)]
    exact mul_le_mul_of_nonneg_left hsub hnn
  have hcomb_final : (1 / C₀ + (t : ℝ)) * Δ t ≤
      ((L / (2 * C₀)) + 1 / (4 * C₀ * η)) * orthDist X₀ X_star ^ 2 := by
    have h1 : (1 / C₀) * Δ 0 ≤ (L / (2 * C₀)) * orthDist X₀ X_star ^ 2 := by
      have : 0 ≤ 1 / C₀ := by positivity
      calc
        (1 / C₀) * Δ 0 ≤ (1 / C₀) * ((L / 2) * orthDist X₀ X_star ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ0_le this
        _ = (L / (2 * C₀)) * orthDist X₀ X_star ^ 2 := by ring
    linarith only [htel, hsum_ge, hdrop, h1]
  have hden_pos : 0 < 1 / C₀ + (t : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb_final hden_pos.le
  have hLHS : (1 / C₀ + (t : ℝ)) * Δ t / (1 / C₀ + (t : ℝ)) = Δ t :=
    mul_div_cancel_left₀ _ hden_pos.ne'
  have hRHS : ((L / (2 * C₀)) + 1 / (4 * C₀ * η)) * orthDist X₀ X_star ^ 2 /
      (1 / C₀ + (t : ℝ)) =
      ((2 * L + 1 / η) / ((1 + Real.cos (orthDist X₀ X_star)) * (t : ℝ) + 4)) *
        orthDist X₀ X_star ^ 2 := by
    have hden1 : 1 + C₀ * (t : ℝ) ≠ 0 := by positivity
    have hstepA : ((L / (2 * C₀)) + 1 / (4 * C₀ * η)) * orthDist X₀ X_star ^ 2 /
        (1 / C₀ + (t : ℝ)) =
        ((2 * L + 1 / η) / (4 * (1 + C₀ * (t : ℝ)))) * orthDist X₀ X_star ^ 2 := by
      field_simp [hC₀_pos.ne', hη_pos.ne', hden1]
      ring
    have hden_eq : 4 * (1 + C₀ * (t : ℝ)) =
        (1 + Real.cos (orthDist X₀ X_star)) * (t : ℝ) + 4 := by
      dsimp only [C₀]; ring
    rw [hstepA, hden_eq]
  rw [hLHS, hRHS] at hdiv
  exact hdiv

private noncomputable def finTwoRotBlockData (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi) :
    OrthBlockData (Fin 2) where
  n₀ := 0
  n_pi := 0
  m := 1
  angles := fun _ ↦ θ
  angles_pos := fun _ ↦ hθ0
  angles_lt_pi := fun _ ↦ hθ1
  equiv :=
    { toFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i₀) => Fin.elim0 i₀
        | Sum.inl (Sum.inr ipi) => Fin.elim0 ipi
        | Sum.inr ⟨_, j⟩ => j
      invFun := fun j ↦ Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, j⟩
      left_inv := fun s ↦ by
        rcases s with (i₀ | ipi) | ⟨⟨k, hk⟩, j⟩
        · exact Fin.elim0 i₀
        · exact Fin.elim0 ipi
        · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
          subst hk0
          rfl
      right_inv := fun _ ↦ rfl }

private lemma finTwoRotBlockData_blockDiag (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi) :
    (finTwoRotBlockData θ hθ0 hθ1).blockDiag = rot2Block θ := by
  ext i j
  rw [(finTwoRotBlockData θ hθ0 hθ1).blockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hs : ∀ x : Fin 2, (finTwoRotBlockData θ hθ0 hθ1).equiv.symm x =
      Sum.inr ⟨⟨0, show 0 < (finTwoRotBlockData θ hθ0 hθ1).m from Nat.zero_lt_one⟩, x⟩ :=
    fun _ ↦ rfl
  rw [hs i, hs j, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
  simp [finTwoRotBlockData]

private lemma finTwo_diag_witness_setup {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 2]
    let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
    let X₀ : Matrix.orthogonalGroup (Fin 2) ℝ :=
      ⟨rot2Block (-(Real.pi / 3)), rot2Block_mem_orthogonalGroup (-(Real.pi / 3))⟩
    let η : ℝ := (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)
    ∃ D₀ : OrthBlockData (Fin 2),
      C ≠ 0 ∧ sigmaMin C = a ∧ sigmaMax C = 2 ∧
      procrustesObj C X_star = procrustesMinVal C ∧
      ((X₀⁻¹ * X_star : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          D₀.blockDiag *
          ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
      D₀.n_pi = 0 ∧ orthDist X₀ X_star < Real.pi ∧ 0 < η := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, 2]
  let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  let X₀ : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨rot2Block (-(Real.pi / 3)), rot2Block_mem_orthogonalGroup (-(Real.pi / 3))⟩
  let η : ℝ := (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)
  have hC : C ≠ 0 := by
    intro h0
    have h11 := congrFun (congrFun h0 1) 1
    simp [C] at h11
  have hsvd : C = ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal ![a, 2] *
      ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [C]
  have hσ : ∀ i : Fin 2, 0 ≤ (![a, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> [exact ha0; norm_num]
  have hmin : procrustesObj C X_star = procrustesMinVal C := by
    rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd]
    simp only [C, X_star, OneMemClass.coe_one, Matrix.mul_one, procrustesObj_def, Matrix.trace,
      Matrix.diag_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hσmin : sigmaMin C = a := by
    rw [sigmaMin_eq_inf_svd hσ hsvd]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i : Fin 2 ↦ (![a, 2] : Fin 2 → ℝ) i)
        (Finset.mem_univ (0 : Fin 2))).trans_eq rfl
    · refine Finset.le_inf' Finset.univ_nonempty (fun i : Fin 2 ↦ (![a, 2] : Fin 2 → ℝ) i)
        fun i _ ↦ ?_
      fin_cases i <;> [exact le_rfl; exact ha2]
  have hσmax : sigmaMax C = 2 := by
    rw [sigmaMax_eq_sup_svd hσ hsvd]
    refine le_antisymm ?_ ?_
    · rw [show (2 : ℝ) = ((2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      fin_cases i
      · exact Real.toNNReal_le_iff_le_coe.mpr ha2
      · simp
    · have h := Finset.le_sup (f := fun i : Fin 2 ↦ Real.toNNReal ((![a, 2] : Fin 2 → ℝ) i))
        (Finset.mem_univ (1 : Fin 2))
      have hc : ((Real.toNNReal ((![a, 2] : Fin 2 → ℝ) 1) : NNReal) : ℝ) ≤
          ((Finset.univ.sup fun i : Fin 2 ↦ Real.toNNReal ((![a, 2] : Fin 2 → ℝ) i) : NNReal) :
            ℝ) := NNReal.coe_le_coe.mpr h
      simpa using hc
  have hθ0 : (0 : ℝ) < Real.pi / 3 := by linarith [Real.pi_pos]
  have hθ1 : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  let D₀ := finTwoRotBlockData (Real.pi / 3) hθ0 hθ1
  have hdecomp₀ : ((X₀⁻¹ * X_star : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        D₀.blockDiag * ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [finTwoRotBlockData_blockDiag]
    change (rot2Block (-(Real.pi / 3)))ᵀ * 1 = 1 * rot2Block (Real.pi / 3) * 1ᵀ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot2Block_apply]
  have hdist_sq : orthDist X₀ X_star ^ 2 = 2 * (Real.pi / 3) ^ 2 := by
    rw [orthDist_eq_norm_signedAngles X₀ X_star D₀ 1 hdecomp₀ Even.zero,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← D₀.equiv.symm.sum_comp (fun i ↦ D₀.signedAngles i ^ 2), Fin.sum_univ_two]
    change (Real.pi / 3) ^ 2 + (-(Real.pi / 3)) ^ 2 = 2 * (Real.pi / 3) ^ 2
    ring
  have hdist₀ : orthDist X₀ X_star < Real.pi := by
    have hsq : orthDist X₀ X_star ^ 2 < Real.pi ^ 2 := by
      rw [hdist_sq]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    nlinarith [orthDist_nonneg X₀ X_star, Real.pi_pos]
  have hcos_gt : -1 < Real.cos (orthDist X₀ X_star) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (orthDist_nonneg X₀ X_star) le_rfl hdist₀
  have hη_pos : 0 < η := by
    dsimp only [η]
    rw [hσmax]
    linarith
  exact ⟨D₀, hC, hσmin, hσmax, hmin, hdecomp₀, rfl, hdist₀, hη_pos⟩

/-- Joint non-vacuity check on `Fin 2` for Theorem 10 (`rgd_linear_convergence`): for the
non-scalar invertible matrix $C = \mathrm{diag}(1, 2)$ ($\sigma_{\min}(C) = 1 > 0$,
$\sigma_{\max}(C) = 2$), global minimizer $X_* = I_2$, initial point
$X_0 = R(-\pi/3) \in \mathbb{SO}(2)$ ($\mathrm{dist}(X_0, X_*) = \sqrt{2}\,\pi/3 < \pi$), and
strictly positive step size $\eta = (1 + \cos(\mathrm{dist}(X_0, X_*))) / 8 > 0$, all hypotheses of
`rgd_linear_convergence` are jointly satisfied with contraction factor $q < 1$. -/
theorem rgd_linear_convergence_nonvacuous_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
    let X₀ : Matrix.orthogonalGroup (Fin 2) ℝ :=
      ⟨rot2Block (-(Real.pi / 3)), rot2Block_mem_orthogonalGroup (-(Real.pi / 3))⟩
    let η : ℝ := (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)
    C ≠ 0 ∧ 0 < sigmaMin C ∧ procrustesObj C X_star = procrustesMinVal C ∧
      orthDist X₀ X_star < Real.pi ∧ 0 < η ∧
      ∀ t : ℕ,
        let q := 1 - (1 / Real.pi ^ 2) * (1 + Real.cos (orthDist X₀ X_star)) * sigmaMin C * η
        q < 1 ∧
          orthDist (rgdIterates C η X₀ t) X_star ^ 2 ≤ q ^ t * orthDist X₀ X_star ^ 2 := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  let X₀ : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨rot2Block (-(Real.pi / 3)), rot2Block_mem_orthogonalGroup (-(Real.pi / 3))⟩
  let η : ℝ := (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)
  obtain ⟨D₀, hC, hσmin, _, hmin, hdecomp₀, hpi0, hdist₀, hη_pos⟩ :=
    finTwo_diag_witness_setup (a := 1) (by norm_num) (by norm_num)
  have heven₀ : Even D₀.n_pi := hpi0 ▸ Even.zero
  have hcos_gt : -1 < Real.cos (orthDist X₀ X_star) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (orthDist_nonneg X₀ X_star) le_rfl hdist₀
  refine ⟨hC, by linarith [hσmin], hmin, hdist₀, hη_pos, fun t ↦ ?_⟩
  refine ⟨?_, (rgd_linear_convergence hC hmin D₀ 1 hdecomp₀ heven₀ hdist₀ hη_pos.le le_rfl t).1⟩
  have h1 : 0 < (1 / Real.pi ^ 2) * (1 + Real.cos (orthDist X₀ X_star)) * sigmaMin C * η := by
    rw [hσmin]
    have hpi : 0 < 1 / Real.pi ^ 2 := by positivity
    have hc : 0 < 1 + Real.cos (orthDist X₀ X_star) := by linarith
    positivity
  linarith

/-- Joint non-vacuity check on `Fin 2` for Theorem 11 (`rgd_algebraic_convergence`) in the
rank-deficient regime: for the singular nonzero matrix $C = \mathrm{diag}(0, 2) \neq 0$
($\sigma_{\min}(C) = 0$, $\sigma_{\max}(C) = 2$), global minimizer $X_* = I_2$, initial point
$X_0 = R(-\pi/3) \in \mathbb{SO}(2)$ ($\mathrm{dist}(X_0, X_*) < \pi$), and step size
$\eta = (1 + \cos(\mathrm{dist}(X_0, X_*))) / 8 > 0$, all hypotheses of
`rgd_algebraic_convergence` hold jointly. -/
theorem rgd_algebraic_convergence_nonvacuous_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
    let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
    let X₀ : Matrix.orthogonalGroup (Fin 2) ℝ :=
      ⟨rot2Block (-(Real.pi / 3)), rot2Block_mem_orthogonalGroup (-(Real.pi / 3))⟩
    let η : ℝ := (1 + Real.cos (orthDist X₀ X_star)) / (4 * sigmaMax C)
    C ≠ 0 ∧ sigmaMin C = 0 ∧ procrustesObj C X_star = procrustesMinVal C ∧
      orthDist X₀ X_star < Real.pi ∧ 0 < η ∧
      ∀ t : ℕ,
        procrustesObj C (rgdIterates C η X₀ t) - procrustesMinVal C ≤
          ((2 * sigmaMax C + 1 / η) /
            ((1 + Real.cos (orthDist X₀ X_star)) * (t : ℝ) + 4)) * orthDist X₀ X_star ^ 2 := by
  dsimp only
  obtain ⟨D₀, hC, hσmin, _, hmin, hdecomp₀, hpi0, hdist₀, hη_pos⟩ :=
    finTwo_diag_witness_setup (a := 0) le_rfl (by norm_num)
  have heven₀ : Even D₀.n_pi := hpi0 ▸ Even.zero
  exact ⟨hC, hσmin, hmin, hdist₀, hη_pos,
    fun t ↦ rgd_algebraic_convergence hC hmin D₀ 1 hdecomp₀ heven₀ hdist₀ hη_pos le_rfl t⟩

end RGDAlgebraicConvergence

end Papers.arxiv_2412_13990
