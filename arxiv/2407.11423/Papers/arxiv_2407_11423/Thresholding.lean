module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia X. He, Matt P. Wand, "The Grouped
   Horseshoe distribution and its statistical properties", arXiv:2407.11423,
   https://arxiv.org/abs/2407.11423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11423.Density

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Thresholding and Generalized Additive Model Selection Rules

This module formalizes Section 4, Result 5, and
Section 10 of Virginia X. He and Matt P. Wand,
*The Grouped Horseshoe distribution and its statistical properties* (`arXiv:2407.11423`).

## Main declarations

- `Papers.arxiv_2407_11423.sideModelMarginalPDFReal`,
  `Papers.arxiv_2407_11423.sideModelLambdaPosteriorPDFReal`, and
  `Papers.arxiv_2407_11423.integral_Ioi_sideModelLambdaPosteriorPDFReal`: marginal density
  $\mathfrak{p}(\mathbf{y})$ and normalized posterior density
  $\mathfrak{p}(\lambda \mid \mathbf{y})$ for the side model.
- `Papers.arxiv_2407_11423.gaussian_product_identity`,
  `Papers.arxiv_2407_11423.sideModelPsiPosteriorPDFReal`, and
  `Papers.arxiv_2407_11423.sideModelPsiPosteriorPDFReal_eq_integral`: Wand & Jones (1993)
  Eq. (A.1) and scale-mixture representation of
  $\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y})$.
- `Papers.arxiv_2407_11423.sideModelPsiPosteriorMean`,
  `Papers.arxiv_2407_11423.sideModelShrinkagePosteriorMean`, and
  `Papers.arxiv_2407_11423.sideModelPsiPosteriorMean_eq`: **Result 5**, proving
  $E(\boldsymbol{\psi} \mid \mathbf{y}) = E(\gamma_{\mathrm{side}} \mid \mathbf{y})\,\mathbf{y}$.
- `Papers.arxiv_2407_11423.ghsShrinkageFactor`, `Papers.arxiv_2407_11423.ghsThresholdZero`,
  `Papers.arxiv_2407_11423.GAMPredictorClass`, and `Papers.arxiv_2407_11423.ghsClassifyGAM`:
  shrinkage factor $\gamma_{\mathrm{GHS}}$, zero-thresholding rule,
  and 3-way GAM selection rule.

## Source correspondence

- `ghspapPreSplit.tex`:
  - Eq., Result 5, Section 10: `sideModelMarginalPDFReal`,
    `sideModelLambdaPosteriorPDFReal`, `gaussian_product_identity`,
    `sideModelPsiPosteriorPDFReal`, `sideModelPsiPosteriorPDFReal_eq_integral`,
    `sideModelPsiPosteriorMean_eq`.
  - Eq.: `ghsShrinkageFactor`, `ghsThresholdZero`.
  - Eq.: `GAMPredictorClass`, `ghsClassifyGAM`,
    `ghsClassifyGAM_eq_zero_iff`, `ghsClassifyGAM_eq_linear_iff`,
    `ghsClassifyGAM_eq_nonLinear_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_11423

/-! ### Wand & Jones (1993) Isotropic Gaussian Product Identity -/

/-- Isotropic specialization of Eq. (A.1) of Wand & Jones (1993) (Section 10):
for $v_1, v_2 > 0$ and $\mathbf{y}, \boldsymbol{\psi} \in \mathbb{R}^d$,
$\phi_{v_1 \mathbf{I}_d}(\boldsymbol{\psi} - \mathbf{y})
\phi_{v_2 \mathbf{I}_d}(\boldsymbol{\psi})
= \phi_{(v_1 + v_2)\mathbf{I}_d}(\mathbf{y})
\phi_{\frac{v_1 v_2}{v_1 + v_2}\mathbf{I}_d}\!\left(
\boldsymbol{\psi} - \frac{v_2}{v_1 + v_2}\mathbf{y}\right)$. -/
theorem gaussian_product_identity (d : ℕ) {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2)
    (y psi : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDFReal d v1 (psi - y) * isotropicGaussianPDFReal d v2 psi =
      isotropicGaussianPDFReal d (v1 + v2) y *
        isotropicGaussianPDFReal d (v1 * v2 / (v1 + v2)) (psi - (v2 / (v1 + v2)) • y) := by
  have hv12 : 0 < v1 + v2 := add_pos hv1 hv2
  have hvpost : 0 < v1 * v2 / (v1 + v2) := div_pos (mul_pos hv1 hv2) hv12
  rw [isotropicGaussianPDFReal_of_pos d hv1, isotropicGaussianPDFReal_of_pos d hv2,
    isotropicGaussianPDFReal_of_pos d hv12, isotropicGaussianPDFReal_of_pos d hvpost]
  have hpref : (2 * Real.pi * v1) ^ (-(d : ℝ) / 2) * (2 * Real.pi * v2) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * (v1 + v2)) ^ (-(d : ℝ) / 2) *
        (2 * Real.pi * (v1 * v2 / (v1 + v2))) ^ (-(d : ℝ) / 2) := by
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity)]
    congr 1; have hv12_ne : v1 + v2 ≠ 0 := hv12.ne'; field_simp
  have hexp_eq : -‖psi - y‖ ^ 2 / (2 * v1) + -‖psi‖ ^ 2 / (2 * v2) =
      -‖y‖ ^ 2 / (2 * (v1 + v2)) +
        -‖psi - (v2 / (v1 + v2)) • y‖ ^ 2 / (2 * (v1 * v2 / (v1 + v2))) := by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hv1_ne : v1 ≠ 0 := hv1.ne'; have hv2_ne : v2 ≠ 0 := hv2.ne'
    have hv12_ne : v1 + v2 ≠ 0 := hv12.ne'; field_simp; ring
  rw [mul_mul_mul_comm, hpref, ← Real.exp_add, hexp_eq, Real.exp_add]
  ring

/-! ### Side Model Marginal and Posterior Densities -/

/-- Marginal density $\mathfrak{p}(\mathbf{y})$ of $\mathbf{y}$ in the side model:
$\mathfrak{p}(\mathbf{y}) = \int_0^\infty (2\pi(\tau_1^2 + \lambda^2 \tau_2^2))^{-d/2}
\exp\!\left(-\frac{\|\mathbf{y}\|^2}{2(\tau_1^2 + \lambda^2 \tau_2^2)}\right)
\frac{2}{\pi(1 + \lambda^2)}\,d\lambda$. -/
@[expose] def sideModelMarginalPDFReal (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ lam in Ioi (0 : ℝ),
    isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam

/-- Definitional unfolding lemma for `sideModelMarginalPDFReal`. -/
theorem sideModelMarginalPDFReal_def (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    sideModelMarginalPDFReal d tau1 tau2 y =
      ∫ lam in Ioi (0 : ℝ),
        isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam :=
  rfl

private lemma measurable_isotropicGaussianPDFReal_var (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun lam : ℝ ↦
      isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y := by
  have heq : (fun lam : ℝ ↦
      isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y) =
      fun lam : ℝ ↦ if 0 < tau1 ^ 2 + lam ^ 2 * tau2 ^ 2 then
        (2 * Real.pi * (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖y‖ ^ 2 / (2 * (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2))) else 0 := rfl
  rw [heq]
  have hv_meas : Measurable fun lam : ℝ ↦ tau1 ^ 2 + lam ^ 2 * tau2 ^ 2 :=
    measurable_const.add ((measurable_id.pow_const 2).mul measurable_const)
  refine Measurable.ite (measurableSet_lt measurable_const hv_meas) ?_ measurable_const
  exact ((measurable_const.mul hv_meas).pow_const _).mul
    (Real.measurable_exp.comp (measurable_const.div (measurable_const.mul hv_meas)))

private lemma integrableOn_Ioi_sideModelMarginal_integrand (d : ℕ) {tau1 tau2 : ℝ}
    (htau1 : 0 < tau1) (htau2 : 0 < tau2) (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun lam : ℝ ↦
        isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam)
      (Ioi (0 : ℝ)) := by
  have hmeas : Measurable fun lam : ℝ ↦
      isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam :=
    (measurable_isotropicGaussianPDFReal_var d tau1 tau2 y).mul measurable_halfCauchyPDFReal
  let C : ℝ := (2 * Real.pi * tau1 ^ 2) ^ (-(d : ℝ) / 2)
  refine (integrableOn_Ioi_halfCauchyPDFReal.const_mul C).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  have hlam_pos : 0 < lam := hlam
  have hv_pos : 0 < tau1 ^ 2 + lam ^ 2 * tau2 ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (isotropicGaussianPDFReal_nonneg _ _ _)
    (halfCauchyPDFReal_nonneg _)), isotropicGaussianPDFReal_of_pos d hv_pos]
  refine mul_le_mul_of_nonneg_right ?_ (halfCauchyPDFReal_nonneg lam)
  have hexp_le : Real.exp (-‖y‖ ^ 2 / (2 * (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hpref_le : (2 * Real.pi * (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) ^ (-(d : ℝ) / 2) ≤ C := by
    dsimp only [C]
    have h2pi : 0 < 2 * Real.pi := by positivity
    refine rpow_le_rpow_of_nonpos (by positivity) ?_
      (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg lam, sq_nonneg tau2]) h2pi.le
  exact (mul_le_mul hpref_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (mul_one C)

/-- For $\tau_1, \tau_2 > 0$, the marginal density $\mathfrak{p}(\mathbf{y})$ is strictly positive
for every $\mathbf{y} \in \mathbb{R}^d$. -/
theorem sideModelMarginalPDFReal_pos (d : ℕ) {tau1 tau2 : ℝ} (htau1 : 0 < tau1)
    (htau2 : 0 < tau2) (y : EuclideanSpace ℝ (Fin d)) :
    0 < sideModelMarginalPDFReal d tau1 tau2 y := by
  rw [sideModelMarginalPDFReal_def]
  have hint := integrableOn_Ioi_sideModelMarginal_integrand d htau1 htau2 y
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun lam _ ↦
      mul_nonneg (isotropicGaussianPDFReal_nonneg _ _ _) (halfCauchyPDFReal_nonneg _)) hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun lam : ℝ ↦
      isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam) ∩
      Ioi (0 : ℝ) := by
    intro lam hlam
    refine ⟨?_, hlam⟩
    rw [Function.mem_support]
    have hlam_pos : 0 < lam := hlam
    have hv_pos : 0 < tau1 ^ 2 + lam ^ 2 * tau2 ^ 2 := by positivity
    rw [isotropicGaussianPDFReal_of_pos d hv_pos, halfCauchyPDFReal_of_pos hlam_pos]
    positivity
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

theorem sideModelMarginalPDFReal_nonneg (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sideModelMarginalPDFReal d tau1 tau2 y := by
  rw [sideModelMarginalPDFReal_def]
  refine setIntegral_nonneg measurableSet_Ioi fun lam _ ↦
    mul_nonneg (isotropicGaussianPDFReal_nonneg _ _ _) (halfCauchyPDFReal_nonneg _)

/-- Posterior density $\mathfrak{p}(\lambda \mid \mathbf{y})$ of the local scale parameter
$\lambda$ given $\mathbf{y}$ in the side model (Section 10 of the paper). -/
@[expose] def sideModelLambdaPosteriorPDFReal (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (lam : ℝ) : ℝ :=
  if 0 < lam then
    halfCauchyPDFReal lam * isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y /
      sideModelMarginalPDFReal d tau1 tau2 y
  else 0

/-- Definitional unfolding lemma for `sideModelLambdaPosteriorPDFReal`. -/
theorem sideModelLambdaPosteriorPDFReal_def (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam =
      if 0 < lam then
        halfCauchyPDFReal lam * isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y /
          sideModelMarginalPDFReal d tau1 tau2 y
      else 0 :=
  rfl

@[simp]
theorem sideModelLambdaPosteriorPDFReal_of_pos (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam =
      halfCauchyPDFReal lam * isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y /
        sideModelMarginalPDFReal d tau1 tau2 y :=
  ite_eq_left_iff.mpr fun h ↦ (h hlam).elim

@[simp]
theorem sideModelLambdaPosteriorPDFReal_of_nonpos (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≤ 0) :
    sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hlam h).elim

theorem sideModelLambdaPosteriorPDFReal_nonneg (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    0 ≤ sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam := by
  rw [sideModelLambdaPosteriorPDFReal_def]
  split_ifs with hlam
  · exact div_nonneg
      (mul_nonneg (halfCauchyPDFReal_nonneg _) (isotropicGaussianPDFReal_nonneg _ _ _))
      (sideModelMarginalPDFReal_nonneg d tau1 tau2 y)
  · exact le_rfl

/-- Integrability of $\lambda \mapsto \mathfrak{p}(\lambda \mid \mathbf{y})$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_sideModelLambdaPosteriorPDFReal (d : ℕ) {tau1 tau2 : ℝ}
    (htau1 : 0 < tau1) (htau2 : 0 < tau2) (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (sideModelLambdaPosteriorPDFReal d tau1 tau2 y) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun lam : ℝ ↦
      isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam /
        sideModelMarginalPDFReal d tau1 tau2 y) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_sideModelMarginal_integrand d htau1 htau2 y).div_const
      (sideModelMarginalPDFReal d tau1 tau2 y)
  refine hint.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sideModelLambdaPosteriorPDFReal_of_pos d tau1 tau2 y hlam, mul_comm]

/-- Normalization of the posterior density of $\lambda$:
$\int_0^\infty \mathfrak{p}(\lambda \mid \mathbf{y})\,d\lambda = 1$ for $\tau_1, \tau_2 > 0$. -/
theorem integral_Ioi_sideModelLambdaPosteriorPDFReal (d : ℕ) {tau1 tau2 : ℝ}
    (htau1 : 0 < tau1) (htau2 : 0 < tau2) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ lam in Ioi (0 : ℝ), sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam = 1 := by
  have hcongr : EqOn (sideModelLambdaPosteriorPDFReal d tau1 tau2 y)
      (fun lam : ℝ ↦
        (isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y * halfCauchyPDFReal lam) /
          sideModelMarginalPDFReal d tau1 tau2 y) (Ioi (0 : ℝ)) := by
    intro lam hlam
    dsimp only
    rw [sideModelLambdaPosteriorPDFReal_of_pos d tau1 tau2 y hlam, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div, ← sideModelMarginalPDFReal_def]
  exact div_self (sideModelMarginalPDFReal_pos d htau1 htau2 y).ne'

/-- Posterior density $\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y})$ of $\boldsymbol{\psi}$
given $\mathbf{y}$ in the side model (Section 10 of the paper). -/
@[expose] def sideModelPsiPosteriorPDFReal (d : ℕ) (tau1 tau2 : ℝ)
    (y psi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  isotropicGaussianPDFReal d (tau1 ^ 2) (psi - y) *
    (∫ lam in Ioi (0 : ℝ),
      isotropicGaussianPDFReal d (lam ^ 2 * tau2 ^ 2) psi * halfCauchyPDFReal lam) /
    sideModelMarginalPDFReal d tau1 tau2 y

/-- Definitional unfolding lemma for `sideModelPsiPosteriorPDFReal`. -/
theorem sideModelPsiPosteriorPDFReal_def (d : ℕ) (tau1 tau2 : ℝ)
    (y psi : EuclideanSpace ℝ (Fin d)) :
    sideModelPsiPosteriorPDFReal d tau1 tau2 y psi =
      isotropicGaussianPDFReal d (tau1 ^ 2) (psi - y) *
        (∫ lam in Ioi (0 : ℝ),
          isotropicGaussianPDFReal d (lam ^ 2 * tau2 ^ 2) psi * halfCauchyPDFReal lam) /
        sideModelMarginalPDFReal d tau1 tau2 y :=
  rfl

/-- Scale-mixture representation of $\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y})$ in terms of
$\mathfrak{p}(\lambda \mid \mathbf{y})$ (Section 10 of the paper):
$\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y}) =
\int_0^\infty \mathfrak{p}(\lambda \mid \mathbf{y})
\phi_{\{\lambda^2 \tau_1^2 \tau_2^2 / (\tau_1^2 + \lambda^2 \tau_2^2)\}\mathbf{I}_d}\!\left(
\boldsymbol{\psi} -
\frac{\lambda^2 \tau_2^2 \mathbf{y}}{\tau_1^2 + \lambda^2 \tau_2^2}\right)\,d\lambda$. -/
theorem sideModelPsiPosteriorPDFReal_eq_integral (d : ℕ) {tau1 tau2 : ℝ} (htau1 : 0 < tau1)
    (htau2 : 0 < tau2) (y psi : EuclideanSpace ℝ (Fin d)) :
    sideModelPsiPosteriorPDFReal d tau1 tau2 y psi =
      ∫ lam in Ioi (0 : ℝ),
        sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
          isotropicGaussianPDFReal d
            (lam ^ 2 * tau1 ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2))
            (psi - (lam ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) • y) := by
  have hfactor :
      sideModelPsiPosteriorPDFReal d tau1 tau2 y psi =
        (isotropicGaussianPDFReal d (tau1 ^ 2) (psi - y) /
          sideModelMarginalPDFReal d tau1 tau2 y) *
          (∫ lam in Ioi (0 : ℝ),
            isotropicGaussianPDFReal d (lam ^ 2 * tau2 ^ 2) psi * halfCauchyPDFReal lam) := by
    rw [sideModelPsiPosteriorPDFReal_def]
    ring
  rw [hfactor, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := hlam
  have hv1 : 0 < tau1 ^ 2 := sq_pos_of_pos htau1
  have hv2 : 0 < lam ^ 2 * tau2 ^ 2 := mul_pos (sq_pos_of_pos hlam_pos) (sq_pos_of_pos htau2)
  rw [sideModelLambdaPosteriorPDFReal_of_pos d tau1 tau2 y hlam_pos]
  have hprod := gaussian_product_identity d hv1 hv2 y psi
  have hvpost : tau1 ^ 2 * (lam ^ 2 * tau2 ^ 2) / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) =
      lam ^ 2 * tau1 ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) := by ring
  rw [hvpost] at hprod
  rw [show (isotropicGaussianPDFReal d (tau1 ^ 2) (psi - y) /
        sideModelMarginalPDFReal d tau1 tau2 y) *
      (isotropicGaussianPDFReal d (lam ^ 2 * tau2 ^ 2) psi * halfCauchyPDFReal lam) =
      (isotropicGaussianPDFReal d (tau1 ^ 2) (psi - y) *
        isotropicGaussianPDFReal d (lam ^ 2 * tau2 ^ 2) psi) *
        halfCauchyPDFReal lam / sideModelMarginalPDFReal d tau1 tau2 y by ring, hprod]
  ring

/-! ### Result 5: Posterior Mean of $\boldsymbol{\psi}$ in the Side Model -/

/-- Posterior mean
$E(\boldsymbol{\psi} \mid \mathbf{y}) =
\int_{\mathbb{R}^d}
\boldsymbol{\psi}\,\mathfrak{p}(\boldsymbol{\psi} \mid \mathbf{y})\,d\boldsymbol{\psi}$
in the side model. -/
@[expose] def sideModelPsiPosteriorMean (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ psi : EuclideanSpace ℝ (Fin d), sideModelPsiPosteriorPDFReal d tau1 tau2 y psi • psi

/-- Definitional unfolding lemma for `sideModelPsiPosteriorMean`. -/
theorem sideModelPsiPosteriorMean_def (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    sideModelPsiPosteriorMean d tau1 tau2 y =
      ∫ psi : EuclideanSpace ℝ (Fin d), sideModelPsiPosteriorPDFReal d tau1 tau2 y psi • psi :=
  rfl

/-- Posterior mean
$E\!\left(\frac{\lambda^2 \tau_2^2}{\tau_1^2 + \lambda^2 \tau_2^2} \,\Big|\, \mathbf{y}\right)$
of the shrinkage factor in the side model. -/
@[expose] def sideModelShrinkagePosteriorMean (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ lam in Ioi (0 : ℝ),
    (lam ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) *
      sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam

/-- Definitional unfolding lemma for `sideModelShrinkagePosteriorMean`. -/
theorem sideModelShrinkagePosteriorMean_def (d : ℕ) (tau1 tau2 : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    sideModelShrinkagePosteriorMean d tau1 tau2 y =
      ∫ lam in Ioi (0 : ℝ),
        (lam ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) *
          sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam :=
  rfl

private lemma integrable_isotropicGaussianPDFReal {d : ℕ} (_hd : 1 ≤ d) {v : ℝ} (hv : 0 < v) :
    Integrable (isotropicGaussianPDFReal d v) := by
  have hposdef : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity hposdef
    (0 : EuclideanSpace ℝ (Fin d))
  have haes : AEStronglyMeasurable (isotropicGaussianPDFReal d v) volume := by
    have heq : isotropicGaussianPDFReal d v = fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v)) := by
      ext x; exact isotropicGaussianPDFReal_of_pos d hv x
    rw [heq]; fun_prop
  refine ⟨haes, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖isotropicGaussianPDFReal d v x‖ₑ) =
      TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin d))
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (isotropicGaussianPDFReal_nonneg d v x),
      TauCeti.Probability.multivariateGaussianPDF_def,
      isotropicGaussianPDFReal_eq_multivariateGaussianPDFReal d hv x]
  rw [hnorm, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmeas]
  exact measure_lt_top _ _

private lemma integrable_isotropicGaussianPDFReal_mul_norm {d : ℕ} (hd : 1 ≤ d) {v : ℝ}
    (hv : 0 < v) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z * ‖z‖) := by
  have h2v : 0 < 2 * v := by positivity
  let C : ℝ := (2 * Real.pi * v) ^ (-(d : ℝ) / 2) /
    (2 * Real.pi * (2 * v)) ^ (-(d : ℝ) / 2) * Real.sqrt (2 * v)
  have haes : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z * ‖z‖) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z * ‖z‖) =
        fun z : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * v)) * ‖z‖ := by
      ext z; rw [isotropicGaussianPDFReal_of_pos d hv]
    rw [heq]; fun_prop
  refine ((integrable_isotropicGaussianPDFReal hd h2v).const_mul C).mono' haes ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (isotropicGaussianPDFReal_nonneg d v z)
    (norm_nonneg z)), isotropicGaussianPDFReal_of_pos d hv, isotropicGaussianPDFReal_of_pos d h2v]
  let s : ℝ := ‖z‖ / Real.sqrt (2 * v)
  have hs_bound : s * Real.exp (-s ^ 2 / 2) ≤ 1 := by
    have hle : s ≤ Real.exp (s ^ 2 / 2) := by
      linarith [show s ≤ 1 + s ^ 2 / 2 by nlinarith [sq_nonneg (s - 1)],
        Real.add_one_le_exp (s ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show s ^ 2 / 2 + -s ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hz_eq : ‖z‖ = Real.sqrt (2 * v) * s := by
    dsimp only [s]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h2v).ne']
  have hexp_split : Real.exp (-‖z‖ ^ 2 / (2 * v)) =
      Real.exp (-s ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; dsimp only [s]
    rw [div_pow, Real.sq_sqrt h2v.le]; field_simp; ring
  have h2pi_ne : (2 * Real.pi * (2 * v)) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [hexp_split, hz_eq]
  have hrew : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
      (Real.exp (-s ^ 2 / 2) * Real.exp (-(Real.sqrt (2 * v) * s) ^ 2 / (2 * (2 * v)))) *
      (Real.sqrt (2 * v) * s) =
      C * ((2 * Real.pi * (2 * v)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(Real.sqrt (2 * v) * s) ^ 2 / (2 * (2 * v)))) *
        (s * Real.exp (-s ^ 2 / 2)) := by
    dsimp only [C]; field_simp
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hs_bound (by positivity)).trans_eq (mul_one _)

private lemma integrable_isotropicGaussianPDFReal_smul {d : ℕ} (hd : 1 ≤ d) {v : ℝ}
    (hv : 0 < v) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z • z) := by
  have haes : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z • z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z • z) =
        fun z : EuclideanSpace ℝ (Fin d) ↦
          ((2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * v))) • z := by
      ext z; rw [isotropicGaussianPDFReal_of_pos d hv]
    rw [heq]; fun_prop
  refine (integrable_isotropicGaussianPDFReal_mul_norm hd hv).mono' haes ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (isotropicGaussianPDFReal_nonneg d v z)]

private lemma integral_isotropicGaussianPDFReal_smul_eq_zero {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v z • z) = 0 := by
  have hcomp := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z • z) (-1 : ℝ)
  have hlhs_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDFReal d v ((-1 : ℝ) • z) • ((-1 : ℝ) • z)) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ -(isotropicGaussianPDFReal d v z • z) := by
    ext z; simp [isotropicGaussianPDFReal_of_pos d hv, norm_neg, smul_neg]
  have hrhs_eq : |((-1 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| = 1 := by
    rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one]
  rw [hlhs_eq, integral_neg, hrhs_eq, one_smul] at hcomp
  have h2 : (2 : ℝ) • ∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v z • z = 0 := by
    rw [two_smul]; nth_rw 1 [← hcomp]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_isotropicGaussianPDFReal_sub_smul {d : ℕ} (hd : 1 ≤ d) {v : ℝ}
    (hv : 0 < v) (m : EuclideanSpace ℝ (Fin d)) :
    (∫ psi : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v (psi - m) • psi) = m := by
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z • (z + m)) m
  have heq_sub : (fun psi : EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDFReal d v (psi - m) • (psi - m + m)) =
      fun psi : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v (psi - m) • psi := by
    ext psi; rw [sub_add_cancel]
  rw [heq_sub] at hshift; rw [hshift]
  have hsplit : (fun z : EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDFReal d v z • (z + m)) =
      fun z : EuclideanSpace ℝ (Fin d) ↦
        isotropicGaussianPDFReal d v z • z + isotropicGaussianPDFReal d v z • m := by
    ext z; rw [smul_add]
  rw [hsplit, integral_add (integrable_isotropicGaussianPDFReal_smul hd hv)
      ((integrable_isotropicGaussianPDFReal hd hv).smul_const m),
    integral_isotropicGaussianPDFReal_smul_eq_zero hv, zero_add, integral_smul_const,
    integral_isotropicGaussianPDFReal_eq_one hd hv, one_smul]

private lemma integral_isotropicGaussianPDFReal_mul_norm_eq {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v z * ‖z‖) =
      Real.sqrt v *
        ∫ w : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d 1 w * ‖w‖ := by
  let c : ℝ := Real.sqrt v
  have hc : 0 < c := Real.sqrt_pos.mpr hv
  have hcomp := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d v z * ‖z‖) c (hR := hc.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hcongr : (fun w : EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDFReal d v (c • w) * ‖c • w‖) =
      fun w : EuclideanSpace ℝ (Fin d) ↦
        ((c ^ d)⁻¹ * Real.sqrt v) * (isotropicGaussianPDFReal d 1 w * ‖w‖) := by
    ext w
    rw [isotropicGaussianPDFReal_of_pos d hv, isotropicGaussianPDFReal_of_pos d zero_lt_one]
    have hexp_eq : -‖c • w‖ ^ 2 / (2 * v) = -‖w‖ ^ 2 / (2 * 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, Real.sq_sqrt hv.le]
      have hvne : v ≠ 0 := hv.ne'; field_simp
    rw [hexp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hpref : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) =
        (c ^ d)⁻¹ * (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
      have hv_eq : v = c ^ (2 : ℝ) := by rw [rpow_two]; exact (Real.sq_sqrt hv.le).symm
      rw [mul_rpow (by positivity) hv.le, mul_rpow (by positivity) zero_le_one, one_rpow, mul_one,
        hv_eq, ← rpow_mul hc.le, show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
        rpow_neg hc.le, rpow_natCast]
      ring
    rw [hpref]; dsimp only [c]; ring
  rw [hcongr, integral_const_mul] at hcomp
  have hcd_ne : c ^ d ≠ 0 := pow_ne_zero d hc.ne'
  calc
    ∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v z * ‖z‖
        = c ^ d * ((c ^ d)⁻¹ *
            ∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d v z * ‖z‖) := by
          field_simp
    _ = c ^ d * (((c ^ d)⁻¹ * Real.sqrt v) *
          ∫ w : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d 1 w * ‖w‖) := by
          rw [← hcomp]
    _ = Real.sqrt v *
          ∫ w : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d 1 w * ‖w‖ := by
          field_simp

private lemma norm_sideModelF_le {d : ℕ} {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v)
    (psi m : EuclideanSpace ℝ (Fin d)) :
    ‖(p * v) • psi‖ ≤ p * (v * ‖psi - m‖ + v * ‖m‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hv), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have htri : ‖psi‖ ≤ ‖psi - m‖ + ‖m‖ := by simpa using norm_add_le (psi - m) m
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left htri hv

/-- **Result 5** (`\label{res:threshSide}`, Section 4 & Section 10 of the paper):
For the Bayesian side model with $\tau_1, \tau_2 > 0$ and $d \ge 1$,
the posterior mean of $\boldsymbol{\psi}$ given $\mathbf{y}$ is
$E(\boldsymbol{\psi} \mid \mathbf{y}) =
E\!\left(\frac{\lambda^2 \tau_2^2}{\tau_1^2 + \lambda^2 \tau_2^2} \,\Big|\, \mathbf{y}\right)
\mathbf{y}$. -/
theorem sideModelPsiPosteriorMean_eq {d : ℕ} (hd : 1 ≤ d) {tau1 tau2 : ℝ} (htau1 : 0 < tau1)
    (htau2 : 0 < tau2) (y : EuclideanSpace ℝ (Fin d)) :
    sideModelPsiPosteriorMean d tau1 tau2 y =
      sideModelShrinkagePosteriorMean d tau1 tau2 y • y := by
  let vpost : ℝ → ℝ := fun lam ↦ lam ^ 2 * tau1 ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)
  let mpost : ℝ → EuclideanSpace ℝ (Fin d) := fun lam ↦
    (lam ^ 2 * tau2 ^ 2 / (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2)) • y
  let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun psi lam ↦
    (sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
      isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam)) • psi
  have hvpost_pos : ∀ {lam : ℝ}, 0 < lam → 0 < vpost lam := fun hlam ↦ by
    dsimp only [vpost]; positivity
  have hvpost_le : ∀ {lam : ℝ}, 0 < lam → vpost lam ≤ tau1 ^ 2 := fun hlam ↦ by
    dsimp only [vpost]; rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos htau1, sq_pos_of_pos hlam, sq_pos_of_pos htau2]
  have hF_meas : Measurable (Function.uncurry F) := by
    have hp_meas : Measurable (sideModelLambdaPosteriorPDFReal d tau1 tau2 y) := by
      have heq : sideModelLambdaPosteriorPDFReal d tau1 tau2 y =
          (Ioi (0 : ℝ)).indicator (fun lam : ℝ ↦
            halfCauchyPDFReal lam *
              isotropicGaussianPDFReal d (tau1 ^ 2 + lam ^ 2 * tau2 ^ 2) y /
              sideModelMarginalPDFReal d tau1 tau2 y) := by
        ext lam; simp [sideModelLambdaPosteriorPDFReal_def, Set.indicator_apply]
      rw [heq]
      exact ((measurable_halfCauchyPDFReal.mul
        (measurable_isotropicGaussianPDFReal_var d tau1 tau2 y)).div_const _).indicator
        measurableSet_Ioi
    have hgauss_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        isotropicGaussianPDFReal d (vpost p.2) (p.1 - mpost p.2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          isotropicGaussianPDFReal d (vpost p.2) (p.1 - mpost p.2)) =
          fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            if 0 < vpost p.2 then
              (2 * Real.pi * vpost p.2) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖p.1 - mpost p.2‖ ^ 2 / (2 * vpost p.2)) else 0 := rfl
      rw [heq]
      have hv_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ vpost p.2 :=
        (((measurable_snd.pow_const 2).mul measurable_const).mul measurable_const).div
          (measurable_const.add ((measurable_snd.pow_const 2).mul measurable_const))
      have hm_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ mpost p.2 :=
        ((((measurable_snd.pow_const 2).mul measurable_const).div
          (measurable_const.add ((measurable_snd.pow_const 2).mul measurable_const))).smul_const y)
      refine Measurable.ite (measurableSet_lt measurable_const hv_meas) ?_ measurable_const
      exact ((measurable_const.mul hv_meas).pow_const _).mul
        (Real.measurable_exp.comp (((measurable_fst.sub hm_meas).norm.pow_const 2).neg.div
          (measurable_const.mul hv_meas)))
    exact ((hp_meas.comp measurable_snd).mul hgauss_meas).smul measurable_fst
  let M0 : ℝ := ∫ w : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d 1 w * ‖w‖
  have hM0_nonneg : 0 ≤ M0 := integral_nonneg fun w ↦
    mul_nonneg (isotropicGaussianPDFReal_nonneg _ _ w) (norm_nonneg w)
  have hF_slice_int : ∀ᵐ lam ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun psi : EuclideanSpace ℝ (Fin d) ↦ F psi lam) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hv := hvpost_pos hlam
    have hp_nonneg := sideModelLambdaPosteriorPDFReal_nonneg d tau1 tau2 y lam
    have hdom : Integrable (fun psi : EuclideanSpace ℝ (Fin d) ↦
        sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
          (isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖psi - mpost lam‖ +
            isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖mpost lam‖)) volume :=
      (((integrable_isotropicGaussianPDFReal_mul_norm hd hv).comp_sub_right (mpost lam)).add
        (((integrable_isotropicGaussianPDFReal hd hv).comp_sub_right (mpost lam)).mul_const
          _)).const_mul _
    refine hdom.mono'
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards with psi
    exact norm_sideModelF_le hp_nonneg (isotropicGaussianPDFReal_nonneg _ _ _) psi (mpost lam)
  have hF_norm_int : Integrable (fun lam : ℝ ↦
      ∫ psi : EuclideanSpace ℝ (Fin d), ‖F psi lam‖) (volume.restrict (Ioi (0 : ℝ))) := by
    have haes : AEStronglyMeasurable (fun lam : ℝ ↦
        ∫ psi : EuclideanSpace ℝ (Fin d), ‖F psi lam‖) (volume.restrict (Ioi (0 : ℝ))) :=
      (hF_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    refine ((integrableOn_Ioi_sideModelLambdaPosteriorPDFReal d htau1 htau2 y).const_mul
      (tau1 * M0 + ‖y‖)).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hv := hvpost_pos hlam
    have hvle := hvpost_le hlam
    have hp_nonneg := sideModelLambdaPosteriorPDFReal_nonneg d tau1 tau2 y lam
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 : Integrable (fun psi : EuclideanSpace ℝ (Fin d) ↦
        isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖psi - mpost lam‖) volume :=
      (integrable_isotropicGaussianPDFReal_mul_norm hd hv).comp_sub_right (mpost lam)
    have h2 : Integrable (fun psi : EuclideanSpace ℝ (Fin d) ↦
        isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖mpost lam‖) volume :=
      ((integrable_isotropicGaussianPDFReal hd hv).comp_sub_right (mpost lam)).mul_const _
    have hint_rhs := (h1.add h2).const_mul (sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam)
    have hint_lhs : Integrable (fun psi : EuclideanSpace ℝ (Fin d) ↦ ‖F psi lam‖) volume :=
      hint_rhs.mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun psi ↦ by
          rw [norm_norm]
          exact norm_sideModelF_le hp_nonneg (isotropicGaussianPDFReal_nonneg _ _ _) psi _)
    have hslice_le : (∫ psi : EuclideanSpace ℝ (Fin d), ‖F psi lam‖) ≤
        sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
          ((∫ z : EuclideanSpace ℝ (Fin d), isotropicGaussianPDFReal d (vpost lam) z * ‖z‖) +
            ‖mpost lam‖) := by
      have hmono := integral_mono hint_lhs hint_rhs fun psi ↦
        norm_sideModelF_le hp_nonneg (isotropicGaussianPDFReal_nonneg _ _ _) psi (mpost lam)
      refine hmono.trans_eq ?_
      rw [integral_const_mul]
      congr 1
      have hadd_eq : (∫ a : EuclideanSpace ℝ (Fin d),
          ((fun psi ↦ isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) *
              ‖psi - mpost lam‖) +
            fun psi ↦ isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) *
              ‖mpost lam‖) a) =
          (∫ psi : EuclideanSpace ℝ (Fin d),
            isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖psi - mpost lam‖) +
          ∫ psi : EuclideanSpace ℝ (Fin d),
            isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) * ‖mpost lam‖ :=
        integral_add h1 h2
      rw [hadd_eq,
        integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (fun z : EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDFReal d (vpost lam) z * ‖z‖)
          (mpost lam),
        integral_mul_const,
        integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (isotropicGaussianPDFReal d (vpost lam)) (mpost lam),
        integral_isotropicGaussianPDFReal_eq_one hd hv, one_mul]
    have hM0_bound : (∫ z : EuclideanSpace ℝ (Fin d),
        isotropicGaussianPDFReal d (vpost lam) z * ‖z‖) ≤ tau1 * M0 := by
      rw [integral_isotropicGaussianPDFReal_mul_norm_eq hv]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt hvle).trans_eq (Real.sqrt_sq htau1.le)) hM0_nonneg
    have hm_bound : ‖mpost lam‖ ≤ ‖y‖ := by
      dsimp only [mpost]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg y)
        ((div_le_one (by positivity)).mpr (by linarith [sq_pos_of_pos htau1]))
    calc
      (∫ psi : EuclideanSpace ℝ (Fin d), ‖F psi lam‖)
          ≤ sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam * (tau1 * M0 + ‖y‖) :=
            hslice_le.trans (mul_le_mul_of_nonneg_left (add_le_add hM0_bound hm_bound) hp_nonneg)
      _ = (tau1 * M0 + ‖y‖) * sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam := mul_comm _ _
  have hF_prod : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    exact ⟨hF_slice_int, hF_norm_int⟩
  have hswap := integral_integral_swap hF_prod
  have hlhs : (∫ psi : EuclideanSpace ℝ (Fin d), ∫ lam in Ioi (0 : ℝ), F psi lam) =
      sideModelPsiPosteriorMean d tau1 tau2 y := by
    rw [sideModelPsiPosteriorMean_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun psi ↦ ?_)
    dsimp only [F]
    rw [integral_smul_const, ← sideModelPsiPosteriorPDFReal_eq_integral d htau1 htau2 y psi]
  have hrhs : (∫ lam in Ioi (0 : ℝ), ∫ psi : EuclideanSpace ℝ (Fin d), F psi lam) =
      sideModelShrinkagePosteriorMean d tau1 tau2 y • y := by
    rw [sideModelShrinkagePosteriorMean_def, ← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hv := hvpost_pos hlam
    dsimp only [F]
    have hpull : (∫ psi : EuclideanSpace ℝ (Fin d),
        (sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
          isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam)) • psi) =
        sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam •
          ∫ psi : EuclideanSpace ℝ (Fin d),
            isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) • psi := by
      have heq : (fun psi : EuclideanSpace ℝ (Fin d) ↦
          (sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam *
            isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam)) • psi) =
          fun psi : EuclideanSpace ℝ (Fin d) ↦
            sideModelLambdaPosteriorPDFReal d tau1 tau2 y lam •
              (isotropicGaussianPDFReal d (vpost lam) (psi - mpost lam) • psi) := by
        ext psi; rw [smul_smul]
      rw [heq, integral_smul]
    rw [hpull, integral_isotropicGaussianPDFReal_sub_smul hd hv (mpost lam)]
    dsimp only [mpost]; rw [smul_smul, mul_comm]
  rw [← hlhs, ← hrhs, hswap]

/-! ### Shrinkage Factor, Zero Thresholding, and GAM Selection Rules -/

/-- The Grouped Horseshoe shrinkage factor
$\gamma_{\mathrm{GHS}} =
\frac{\lambda^2 \sigma_\theta^2}{\sigma_\varepsilon^2 + \lambda^2 \sigma_\theta^2}$
(Section 4). -/
@[expose] def ghsShrinkageFactor (lam sigmaTheta sigmaEps : ℝ) : ℝ :=
  lam ^ 2 * sigmaTheta ^ 2 / (sigmaEps ^ 2 + lam ^ 2 * sigmaTheta ^ 2)

/-- Definitional unfolding lemma for `ghsShrinkageFactor`. -/
theorem ghsShrinkageFactor_def (lam sigmaTheta sigmaEps : ℝ) :
    ghsShrinkageFactor lam sigmaTheta sigmaEps =
      lam ^ 2 * sigmaTheta ^ 2 / (sigmaEps ^ 2 + lam ^ 2 * sigmaTheta ^ 2) := rfl

theorem ghsShrinkageFactor_nonneg (lam sigmaTheta sigmaEps : ℝ) :
    0 ≤ ghsShrinkageFactor lam sigmaTheta sigmaEps := by
  rw [ghsShrinkageFactor_def]; positivity

theorem ghsShrinkageFactor_lt_one (lam sigmaTheta : ℝ) {sigmaEps : ℝ} (hEps : 0 < sigmaEps) :
    ghsShrinkageFactor lam sigmaTheta sigmaEps < 1 := by
  rw [ghsShrinkageFactor_def, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hEps]

theorem ghsShrinkageFactor_pos {lam sigmaTheta : ℝ} (hlam : lam ≠ 0) (hTheta : sigmaTheta ≠ 0)
    (sigmaEps : ℝ) : 0 < ghsShrinkageFactor lam sigmaTheta sigmaEps := by
  rw [ghsShrinkageFactor_def]; positivity

/-- The Grouped Horseshoe zero-thresholding rule:
decide that $\boldsymbol{\theta} = \mathbf{0}$ if and only if
$E(\gamma_{\mathrm{GHS}} \mid \mathbf{y}) < \frac{1}{2}$. -/
@[expose] def ghsThresholdZero (postMeanGamma : ℝ) : Prop := postMeanGamma < 1 / 2

/-- Definitional unfolding lemma for `ghsThresholdZero`. -/
theorem ghsThresholdZero_def (postMeanGamma : ℝ) :
    ghsThresholdZero postMeanGamma = (postMeanGamma < 1 / 2) := rfl

@[simp] theorem ghsThresholdZero_iff (postMeanGamma : ℝ) :
    ghsThresholdZero postMeanGamma ↔ postMeanGamma < 1 / 2 := Iff.rfl

/-- Effect classification outcomes for a candidate predictor in the Bayesian generalized additive
model selection rule. -/
inductive GAMPredictorClass : Type
  | zero | linear | nonLinear
  deriving DecidableEq, Repr

/-- The Grouped Horseshoe generalized additive model classification rule: given posterior means
$E(\gamma_{\beta_j,\mathrm{HS}} \mid \mathbf{y})$
and $E(\gamma_{u_j,\mathrm{GHS}} \mid \mathbf{y})$, classify the predictor's effect as:
- `zero` if
  $\max\{E(\gamma_{\beta_j,\mathrm{HS}} \mid \mathbf{y}),
  E(\gamma_{u_j,\mathrm{GHS}} \mid \mathbf{y})\} \le \frac{1}{2}$,
- `linear` if $E(\gamma_{\beta_j,\mathrm{HS}} \mid \mathbf{y}) > \frac{1}{2}$ and
  $E(\gamma_{u_j,\mathrm{GHS}} \mid \mathbf{y}) \le \frac{1}{2}$,
- `nonLinear` otherwise. -/
@[expose] def ghsClassifyGAM (postMeanGammaBeta postMeanGammaU : ℝ) : GAMPredictorClass :=
  if max postMeanGammaBeta postMeanGammaU ≤ 1 / 2 then .zero
  else if 1 / 2 < postMeanGammaBeta ∧ postMeanGammaU ≤ 1 / 2 then .linear
  else .nonLinear

/-- Definitional unfolding lemma for `ghsClassifyGAM`. -/
theorem ghsClassifyGAM_def (postMeanGammaBeta postMeanGammaU : ℝ) :
    ghsClassifyGAM postMeanGammaBeta postMeanGammaU =
      if max postMeanGammaBeta postMeanGammaU ≤ 1 / 2 then .zero
      else if 1 / 2 < postMeanGammaBeta ∧ postMeanGammaU ≤ 1 / 2 then .linear
      else .nonLinear := rfl

@[simp] theorem ghsClassifyGAM_eq_zero_iff (postMeanGammaBeta postMeanGammaU : ℝ) :
    ghsClassifyGAM postMeanGammaBeta postMeanGammaU = .zero ↔
      max postMeanGammaBeta postMeanGammaU ≤ 1 / 2 := by
  rw [ghsClassifyGAM_def]; split_ifs <;> simp_all

@[simp] theorem ghsClassifyGAM_eq_linear_iff (postMeanGammaBeta postMeanGammaU : ℝ) :
    ghsClassifyGAM postMeanGammaBeta postMeanGammaU = .linear ↔
      1 / 2 < postMeanGammaBeta ∧ postMeanGammaU ≤ 1 / 2 := by
  rw [ghsClassifyGAM_def]
  split_ifs with h1 h2
  · exact ⟨nofun, fun ⟨hgt, _⟩ ↦ by linarith [le_max_left postMeanGammaBeta postMeanGammaU]⟩
  · exact iff_of_true rfl h2
  · exact ⟨nofun, fun h ↦ (h2 h).elim⟩

@[simp] theorem ghsClassifyGAM_eq_nonLinear_iff (postMeanGammaBeta postMeanGammaU : ℝ) :
    ghsClassifyGAM postMeanGammaBeta postMeanGammaU = .nonLinear ↔
      1 / 2 < postMeanGammaU := by
  rw [ghsClassifyGAM_def]
  split_ifs with h1 h2
  · exact ⟨nofun, fun hgt ↦ by linarith [le_max_right postMeanGammaBeta postMeanGammaU]⟩
  · exact ⟨nofun, fun hgt ↦ by linarith [h2.2]⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra hle; push Not at hle
    have hgt : 1 / 2 < postMeanGammaBeta := by
      by_contra hleB; push Not at hleB
      exact h1 (max_le hleB hle)
    exact h2 ⟨hgt, hle⟩

end Papers.arxiv_2407_11423
