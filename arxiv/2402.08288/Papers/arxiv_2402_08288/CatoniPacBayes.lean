module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.Defs

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Catoni Influence Function, 2-Point PAC-Bayes Bound, and Measurable PSD Projection

Fixed-scale 2-point Gaussian-smoothed Catoni PAC-Bayes covariance estimator and measurable
positive semi-definite matrix projection used to prove Theorem `abdalla_nikita_estimator`
in the formalization of `arXiv:2402.08288`.

## Main declarations

* `catoniPsi`: Catoni's odd logarithmic influence function with exponential moment bound
  `integral_exp_catoniPsi_le`.
* `catoniTwoPointEst`: 2-point Gaussian-smoothed Catoni estimator `f̂_{α, β}(u, v)`, jointly
  measurable in `(x, α, β)` and continuous in `u`.
* `catoniTwoPointEst_pacBayes_compl`, `catoniTwoPointEst_pacBayes_bound`: high-probability
  uniform quadratic-form error bound via Donsker–Varadhan and multivariate Gaussian KL divergence.
* `ratPsdMatrix`, `psdMatrixProject`: countable dense enumeration of PSD matrices and measurable
  PSD projection with uniform operator-norm error control `opNorm_psdMatrixProject_sub_le`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2402_08288

/-! ### 1. Catoni Influence Function `catoniPsi` -/

/-- Catoni's odd logarithmic influence function `ψ(x)`: equals `log (1 + x + x² / 2)` for `x ≥ 0`
and `-log (1 - x + x² / 2)` for `x < 0`. -/
@[expose]
noncomputable def catoniPsi (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2)

lemma catoniPsi_def (x : ℝ) :
    catoniPsi x =
      if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2) := rfl

private lemma one_add_add_half_sq_pos (x : ℝ) : 0 < 1 + x + x ^ 2 / 2 := by
  have : 1 + x + x ^ 2 / 2 = (x + 1) ^ 2 / 2 + 1 / 2 := by ring
  linarith [sq_nonneg (x + 1)]

private lemma one_sub_add_half_sq_pos (x : ℝ) : 0 < 1 - x + x ^ 2 / 2 := by
  have : 1 - x + x ^ 2 / 2 = (x - 1) ^ 2 / 2 + 1 / 2 := by ring
  linarith [sq_nonneg (x - 1)]

lemma catoniPsi_neg (x : ℝ) : catoniPsi (-x) = -catoniPsi x := by
  rw [catoniPsi_def, catoniPsi_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : 0 ≤ -x := by linarith
    have h2 : ¬ (0 ≤ x) := not_le.mpr hx
    simp only [h1, h2, ite_true, ite_false, neg_neg]
    congr 1; ring
  · simp
  · have h1 : ¬ (0 ≤ -x) := by linarith
    have h2 : 0 ≤ x := hx.le
    simp only [h1, h2, ite_true, ite_false]
    congr 2; ring

lemma continuous_catoniPsi : Continuous catoniPsi := by
  have hcont_pos : Continuous (fun x : ℝ ↦ Real.log (1 + x + x ^ 2 / 2)) :=
    Real.continuousOn_log.comp_continuous (by fun_prop) fun x ↦ (one_add_add_half_sq_pos x).ne'
  have hcont_neg : Continuous (fun x : ℝ ↦ -Real.log (1 - x + x ^ 2 / 2)) :=
    (Real.continuousOn_log.comp_continuous (by fun_prop)
      fun x ↦ (one_sub_add_half_sq_pos x).ne').neg
  have heq : catoniPsi = fun x ↦
      if x ∈ Set.Ici (0 : ℝ) then Real.log (1 + x + x ^ 2 / 2)
      else -Real.log (1 - x + x ^ 2 / 2) := funext fun x ↦ catoniPsi_def x
  rw [heq]
  refine Continuous.if_le hcont_pos hcont_neg continuous_const continuous_id fun x hx ↦ ?_
  have hx0 : x = 0 := hx.symm
  simp [hx0]

lemma catoniPsi_le_log (x : ℝ) : catoniPsi x ≤ Real.log (1 + x + x ^ 2 / 2) := by
  rw [catoniPsi_def]
  split_ifs with hx
  · exact le_rfl
  · have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by
      have : (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
      linarith [show (0 : ℝ) ≤ x ^ 4 / 4 by positivity]
    have hlog := Real.log_le_log zero_lt_one hprod
    rw [Real.log_one, Real.log_mul (one_add_add_half_sq_pos x).ne'
      (one_sub_add_half_sq_pos x).ne'] at hlog
    linarith

lemma neg_log_le_catoniPsi (x : ℝ) : -Real.log (1 - x + x ^ 2 / 2) ≤ catoniPsi x := by
  have h := catoniPsi_le_log (-x)
  rw [catoniPsi_neg] at h
  have hpoly : 1 + -x + (-x) ^ 2 / 2 = 1 - x + x ^ 2 / 2 := by ring
  rw [hpoly] at h
  linarith

lemma exp_catoniPsi_le (x : ℝ) : Real.exp (catoniPsi x) ≤ 1 + x + x ^ 2 / 2 := by
  calc Real.exp (catoniPsi x) ≤ Real.exp (Real.log (1 + x + x ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (catoniPsi_le_log x)
    _ = 1 + x + x ^ 2 / 2 := Real.exp_log (one_add_add_half_sq_pos x)

lemma abs_catoniPsi_le (x : ℝ) : |catoniPsi x| ≤ |x| + x ^ 2 / 2 := by
  have hupper : catoniPsi x ≤ |x| + x ^ 2 / 2 := by
    have h1 := catoniPsi_le_log x
    have h2 : Real.log (1 + x + x ^ 2 / 2) ≤ x + x ^ 2 / 2 := by
      have := Real.log_le_sub_one_of_pos (one_add_add_half_sq_pos x)
      linarith
    linarith [le_abs_self x]
  have hlower : -catoniPsi x ≤ |x| + x ^ 2 / 2 := by
    have h1 := neg_log_le_catoniPsi x
    have h2 : Real.log (1 - x + x ^ 2 / 2) ≤ -x + x ^ 2 / 2 := by
      have := Real.log_le_sub_one_of_pos (one_sub_add_half_sq_pos x)
      linarith
    linarith [neg_le_abs x]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Exponential moment bound for Catoni's influence function: for any square-integrable random
variable `Y`, `E[exp (catoniPsi Y)] ≤ exp (E[Y] + (1 / 2) E[Y²])`. -/
theorem integral_exp_catoniPsi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ Real.exp (catoniPsi (Y ω))) P ∧
      ∫ ω, Real.exp (catoniPsi (Y ω)) ∂P ≤
        Real.exp ((∫ ω, Y ω ∂P) + (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂P) := by
  have hY1 : Integrable Y P := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hdom : Integrable (fun ω ↦ 1 + Y ω + Y ω ^ 2 / 2) P :=
    ((integrable_const 1).add hY1).add (hY2.div_const 2)
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (catoniPsi (Y ω))) P :=
    (Real.continuous_exp.comp continuous_catoniPsi).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (catoniPsi (Y ω))) P := by
    refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_catoniPsi_le (Y ω)
  refine ⟨hint, ?_⟩
  have hle : ∫ ω, Real.exp (catoniPsi (Y ω)) ∂P ≤ ∫ ω, (1 + Y ω + Y ω ^ 2 / 2) ∂P :=
    integral_mono hint hdom fun ω ↦ exp_catoniPsi_le (Y ω)
  have heval : ∫ ω, (1 + Y ω + Y ω ^ 2 / 2) ∂P =
      1 + (∫ ω, Y ω ∂P) + (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂P := by
    rw [integral_add (f := fun ω ↦ 1 + Y ω) ((integrable_const 1).add hY1) (hY2.div_const 2),
      integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) hY1, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_div]
    ring
  rw [heval] at hle
  have hexp := Real.add_one_le_exp ((∫ ω, Y ω ∂P) + (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂P)
  linarith

/-! ### 2. 2-Point Gaussian-Smoothed Catoni Estimator and PAC-Bayes Bound -/

/-- 2-point Gaussian-smoothed Catoni covariance bilinear-form estimator
`f̂_{α, β}(x; u, v) = (α N)⁻¹ ∑_{i=1}^N E_{g₁, g₂}[catoniPsi (α ⟨x_i, u + β g₁⟩ ⟨x_i, v + β g₂⟩)]`
where `(g₁, g₂) ~ N(0, I_d) ⊗ N(0, I_d)`. -/
@[expose]
noncomputable def catoniTwoPointEst {d N : ℕ} (α β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (α * (N : ℝ))⁻¹ * ∑ i : Fin N,
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      catoniPsi (α * ⟪x i, u + β • p.1⟫ * ⟪x i, v + β • p.2⟫)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))

lemma catoniTwoPointEst_def {d N : ℕ} (α β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    catoniTwoPointEst α β x u v =
      (α * (N : ℝ))⁻¹ * ∑ i : Fin N,
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          catoniPsi (α * ⟪x i, u + β • p.1⟫ * ⟪x i, v + β • p.2⟫)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d)))) := rfl

private lemma integrable_norm_pow_stdGaussian {d : ℕ} (k : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) (k : ℝ≥0∞)
      (ENNReal.natCast_ne_top k)).integrable_norm_pow hk.ne'

private lemma integrable_prod_norm_pow_stdGaussian {d : ℕ} (k l : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ k * ‖p.2‖ ^ l)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_norm_pow_stdGaussian k).mul_prod (integrable_norm_pow_stdGaussian l)

private lemma integrable_catoniPsi_gaussian {d : ℕ} (α β : ℝ)
    (xi u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        catoniPsi (α * ⟪xi, u + β • p.1⟫ * ⟪xi, v + β • p.2⟫))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set C1 : ℝ := ‖xi‖ * ‖u‖
  set C2 : ℝ := ‖xi‖ * |β|
  set D1 : ℝ := ‖xi‖ * ‖v‖
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      catoniPsi (α * ⟪xi, u + β • p.1⟫ * ⟪xi, v + β • p.2⟫)) :=
    continuous_catoniPsi.comp (by fun_prop)
  -- Bound `|α ⟨xi, u + β g₁⟩ ⟨xi, v + β g₂⟩| ≤ K * (1 + ‖g₁‖) * (1 + ‖g₂‖)`.
  set K : ℝ := |α| * (C1 + C2) * (D1 + C2)
  have hK_nn : 0 ≤ K := by positivity
  have hdom_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (K + K ^ 2 / 2) * ((1 + 2 * ‖p.1‖ + ‖p.1‖ ^ 2) * (1 + 2 * ‖p.2‖ + ‖p.2‖ ^ 2)))
      (γ.prod γ) := by
    have hpoly : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ 1 + 2 * ‖g‖ + ‖g‖ ^ 2) γ :=
      ((integrable_const 1).add ((integrable_norm_pow_stdGaussian 1).congr
        (ae_of_all _ fun g ↦ by simp) |>.const_mul 2)).add (integrable_norm_pow_stdGaussian 2)
    exact (hpoly.mul_prod hpoly).const_mul _
  refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have h1 : |⟪xi, u + β • p.1⟫| ≤ (C1 + C2) * (1 + ‖p.1‖) := by
    calc |⟪xi, u + β • p.1⟫| ≤ ‖xi‖ * ‖u + β • p.1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖xi‖ * (‖u‖ + ‖β • p.1‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = C1 + C2 * ‖p.1‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ (C1 + C2) * (1 + ‖p.1‖) := by
          have : 0 ≤ C1 * ‖p.1‖ + C2 := by positivity
          linarith
  have h2 : |⟪xi, v + β • p.2⟫| ≤ (D1 + C2) * (1 + ‖p.2‖) := by
    calc |⟪xi, v + β • p.2⟫| ≤ ‖xi‖ * ‖v + β • p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖xi‖ * (‖v‖ + ‖β • p.2‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = D1 + C2 * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ (D1 + C2) * (1 + ‖p.2‖) := by
          have : 0 ≤ D1 * ‖p.2‖ + C2 := by positivity
          linarith
  set z : ℝ := α * ⟪xi, u + β • p.1⟫ * ⟪xi, v + β • p.2⟫
  have hz : |z| ≤ K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
    calc |z| = |α| * |⟪xi, u + β • p.1⟫| * |⟪xi, v + β • p.2⟫| := by simp [z, abs_mul]
      _ ≤ |α| * ((C1 + C2) * (1 + ‖p.1‖)) * ((D1 + C2) * (1 + ‖p.2‖)) := by
          gcongr
      _ = K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by ring
  have hA1 : 1 ≤ 1 + ‖p.1‖ := by linarith [norm_nonneg p.1]
  have hA2 : 1 ≤ 1 + ‖p.2‖ := by linarith [norm_nonneg p.2]
  have hsq1 : (1 + ‖p.1‖) ^ 2 = 1 + 2 * ‖p.1‖ + ‖p.1‖ ^ 2 := by ring
  have hsq2 : (1 + ‖p.2‖) ^ 2 = 1 + 2 * ‖p.2‖ + ‖p.2‖ ^ 2 := by ring
  have hprod_le : (1 + ‖p.1‖) * (1 + ‖p.2‖) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
    have h12 : 1 ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by nlinarith
    nlinarith
  rw [Real.norm_eq_abs]
  calc |catoniPsi z| ≤ |z| + z ^ 2 / 2 := abs_catoniPsi_le z
    _ = |z| + |z| ^ 2 / 2 := by rw [sq_abs]
    _ ≤ K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) + (K * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 2 / 2 := by
        gcongr
    _ ≤ K * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) +
          K ^ 2 / 2 * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := by
        have hmul : K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) ≤
            K * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hK_nn
        have hsq : (K * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 2 / 2 =
            K ^ 2 / 2 * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := by ring
        linarith
    _ = (K + K ^ 2 / 2) * ((1 + 2 * ‖p.1‖ + ‖p.1‖ ^ 2) * (1 + 2 * ‖p.2‖ + ‖p.2‖ ^ 2)) := by
        rw [hsq1, hsq2]; ring

lemma continuous_catoniTwoPointEst_diag {d N : ℕ} (α β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ catoniTwoPointEst α β x u u) := by
  have heq : (fun u ↦ catoniTwoPointEst α β x u u) = fun u ↦
      (α * (N : ℝ))⁻¹ * ∑ i : Fin N,
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          catoniPsi (α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
    funext fun u ↦ catoniTwoPointEst_def α β x u u
  rw [heq]
  have hterm : ∀ i : Fin N, Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        catoniPsi (α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))) := fun i ↦ by
    rw [continuous_iff_continuousAt]
    intro u₀
    set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    set C1 : ℝ := ‖x i‖ * (‖u₀‖ + 1)
    set C2 : ℝ := ‖x i‖ * |β|
    set K : ℝ := |α| * (C1 + C2) ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hpoly : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ 1 + 2 * ‖g‖ + ‖g‖ ^ 2) γ :=
      ((integrable_const 1).add ((integrable_norm_pow_stdGaussian 1).congr
        (ae_of_all _ fun g ↦ by simp) |>.const_mul 2)).add (integrable_norm_pow_stdGaussian 2)
    refine continuousAt_of_dominated
      (bound := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (K + K ^ 2 / 2) * ((1 + 2 * ‖p.1‖ + ‖p.1‖ ^ 2) * (1 + 2 * ‖p.2‖ + ‖p.2‖ ^ 2)))
      ?_ ?_ ((hpoly.mul_prod hpoly).const_mul _) ?_
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      exact (continuous_catoniPsi.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
      have hun : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have hdist : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        calc ‖u‖ = ‖(u - u₀) + u₀‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
          _ ≤ ‖u₀‖ + 1 := by linarith
      refine ae_of_all _ fun p ↦ ?_
      have hbd : ∀ g : EuclideanSpace ℝ (Fin d), |⟪x i, u + β • g⟫| ≤ (C1 + C2) * (1 + ‖g‖) := by
        intro g
        calc |⟪x i, u + β • g⟫| ≤ ‖x i‖ * ‖u + β • g‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x i‖ * (‖u‖ + ‖β • g‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
          _ ≤ ‖x i‖ * (‖u₀‖ + 1 + |β| * ‖g‖) := by
              rw [norm_smul, Real.norm_eq_abs]; gcongr
          _ = C1 + C2 * ‖g‖ := by ring
          _ ≤ (C1 + C2) * (1 + ‖g‖) := by
              have : 0 ≤ C1 * ‖g‖ + C2 := by positivity
              linarith
      set z : ℝ := α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫
      have hz : |z| ≤ K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
        calc |z| = |α| * |⟪x i, u + β • p.1⟫| * |⟪x i, u + β • p.2⟫| := by simp [z, abs_mul]
          _ ≤ |α| * ((C1 + C2) * (1 + ‖p.1‖)) * ((C1 + C2) * (1 + ‖p.2‖)) := by
              gcongr; exacts [hbd p.1, hbd p.2]
          _ = K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by ring
      have hprod_le : (1 + ‖p.1‖) * (1 + ‖p.2‖) ≤ (1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2 := by
        have h1 : 1 ≤ 1 + ‖p.1‖ := by linarith [norm_nonneg p.1]
        have h2 : 1 ≤ 1 + ‖p.2‖ := by linarith [norm_nonneg p.2]
        have h12 : 1 ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by nlinarith
        nlinarith
      rw [Real.norm_eq_abs]
      calc |catoniPsi z| ≤ |z| + z ^ 2 / 2 := abs_catoniPsi_le z
        _ = |z| + |z| ^ 2 / 2 := by rw [sq_abs]
        _ ≤ K * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) + (K * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 2 / 2 := by
            gcongr
        _ ≤ K * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) +
              K ^ 2 / 2 * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := by
            have hm := mul_le_mul_of_nonneg_left hprod_le hK_nn
            have hs : (K * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 2 / 2 =
                K ^ 2 / 2 * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) := by ring
            linarith
        _ = (K + K ^ 2 / 2) * ((1 + 2 * ‖p.1‖ + ‖p.1‖ ^ 2) * (1 + 2 * ‖p.2‖ + ‖p.2‖ ^ 2)) := by
            ring
    · refine ae_of_all _ fun p ↦ ?_
      exact (continuous_catoniPsi.comp (by fun_prop)).continuousAt
  exact continuous_const.mul (by fun_prop)

/-- Joint Borel measurability of `(x, α, β) ↦ catoniTwoPointEst α β x u v`. -/
lemma measurable_catoniTwoPointEst_uncurry {d N : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × ℝ × ℝ ↦
      catoniTwoPointEst q.2.1 q.2.2 q.1 u v) := by
  have heq : (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × ℝ × ℝ ↦
      catoniTwoPointEst q.2.1 q.2.2 q.1 u v) = fun q ↦
      (q.2.1 * (N : ℝ))⁻¹ * ∑ i : Fin N,
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          catoniPsi (q.2.1 * ⟪q.1 i, u + q.2.2 • p.1⟫ * ⟪q.1 i, v + q.2.2 • p.2⟫)
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
    funext fun q ↦ catoniTwoPointEst_def q.2.1 q.2.2 q.1 u v
  rw [heq]
  refine ((measurable_fst.comp measurable_snd).mul measurable_const).inv.mul
    (Finset.measurable_sum _ fun i _ ↦ ?_)
  have hcont : Continuous
      (fun w : ((Fin N → EuclideanSpace ℝ (Fin d)) × ℝ × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        catoniPsi (w.1.2.1 * ⟪w.1.1 i, u + w.1.2.2 • w.2.1⟫ * ⟪w.1.1 i, v + w.1.2.2 • w.2.2⟫)) :=
    continuous_catoniPsi.comp (by fun_prop)
  exact hcont.stronglyMeasurable.integral_prod_right.measurable

private lemma posDef_sq_smul_one {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one], fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < x ⬝ᵥ x := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.one (n := Fin d) (R := ℝ))).2
      hx
    simpa [star_trivial, Matrix.one_mulVec] using h
  exact mul_pos (sq_pos_of_pos hβ) hpos

private lemma inv_sq_smul_one {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (β ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (sq_pos_of_pos hβ).ne', one_smul]

private lemma toReal_klDiv_gaussian_prod {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (u v : EuclideanSpace ℝ (Fin d)) :
    klDiv ((multivariateGaussian u (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian v (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))))
      ((multivariateGaussian 0 (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian 0 (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))) =
      ENNReal.ofReal ((‖u‖ ^ 2 + ‖v‖ ^ 2) / (2 * β ^ 2)) := by
  set S : Matrix (Fin d) (Fin d) ℝ := β ^ 2 • 1
  have hS : S.PosDef := posDef_sq_smul_one hβ
  have hlin_smul : ∀ (c : ℝ) (w : EuclideanSpace ℝ (Fin d)),
      (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin w = c • w := fun c w ↦ by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_smul, map_one]
    rfl
  have hsingle : ∀ w : EuclideanSpace ℝ (Fin d),
      klDiv (multivariateGaussian w S) (multivariateGaussian 0 S) =
        ENNReal.ofReal (‖w‖ ^ 2 / (2 * β ^ 2)) := fun w ↦ by
    rw [klDiv_multivariateGaussian_same_cov w 0 hS, inv_sq_smul_one hβ]
    congr 1
    simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg, hlin_smul,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [TauCeti.klDiv_prod_prod_eq_add (by simp), measure_univ, measure_univ, one_mul, one_mul,
    hsingle u, hsingle v, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma integral_quad_covMatrix_stdGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (β : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ g, ⟪u + β • g, S.toEuclideanLin (u + β • g)⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      quadForm S u + β ^ 2 * S.trace := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ u + β • g) =
      multivariateGaussian u (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one u β
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, S.toEuclideanLin w⟫) :=
    continuous_id.inner S.toEuclideanLin.continuous_of_finiteDimensional
  have hchg : ∫ g, ⟪u + β • g, S.toEuclideanLin (u + β • g)⟫
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ w, ⟪w, S.toEuclideanLin w⟫
        ∂(multivariateGaussian u (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  rw [hchg]
  have h0 := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian u (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
    IsGaussian.memLp_two_id hS 0
  simp only [sub_zero, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian u
      (Matrix.PosSemidef.one.smul (sq_nonneg β))] at h0
  rw [h0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, quadForm_def]
  ring

private lemma integral_bilin_covMatrix_prod_stdGaussian {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪u + β • p.1, S.toEuclideanLin (v + β • p.2)⟫
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ⟪u, S.toEuclideanLin v⟫ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hScont : Continuous S.toEuclideanLin := S.toEuclideanLin.continuous_of_finiteDimensional
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪u + β • p.1, S.toEuclideanLin (v + β • p.2)⟫) (γ.prod γ) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪u + β • p.1, S.toEuclideanLin (v + β • p.2)⟫) := by fun_prop
    have hdom1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ + |β| * ‖g‖) γ :=
      (integrable_const _).add (((integrable_norm_pow_stdGaussian 1).congr
        (ae_of_all _ fun g ↦ by simp)).const_mul _)
    have hdom2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ + |β| * ‖g‖) γ :=
      (integrable_const _).add (((integrable_norm_pow_stdGaussian 1).congr
        (ae_of_all _ fun g ↦ by simp)).const_mul _)
    refine ((hdom1.mul_prod hdom2).const_mul (opNorm S)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : ‖u + β • p.1‖ ≤ ‖u‖ + |β| * ‖p.1‖ := by
      calc ‖u + β • p.1‖ ≤ ‖u‖ + ‖β • p.1‖ := norm_add_le _ _
        _ = ‖u‖ + |β| * ‖p.1‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖v + β • p.2‖ ≤ ‖v‖ + |β| * ‖p.2‖ := by
      calc ‖v + β • p.2‖ ≤ ‖v‖ + ‖β • p.2‖ := norm_add_le _ _
        _ = ‖v‖ + |β| * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    calc |⟪u + β • p.1, S.toEuclideanLin (v + β • p.2)⟫|
        ≤ opNorm S * ‖u + β • p.1‖ * ‖v + β • p.2‖ := abs_inner_toEuclideanLin_le_opNorm S _ _
      _ ≤ opNorm S * (‖u‖ + |β| * ‖p.1‖) * (‖v‖ + |β| * ‖p.2‖) := by
          have := opNorm_nonneg S
          gcongr
      _ = opNorm S * ((‖u‖ + |β| * ‖p.1‖) * (‖v‖ + |β| * ‖p.2‖)) := by ring
  rw [integral_prod _ hint_prod]
  have hinner : ∀ g₁ : EuclideanSpace ℝ (Fin d),
      ∫ g₂, ⟪u + β • g₁, S.toEuclideanLin (v + β • g₂)⟫ ∂γ =
        ⟪u + β • g₁, S.toEuclideanLin v⟫ := fun g₁ ↦ by
    have hlin : (fun g₂ : EuclideanSpace ℝ (Fin d) ↦ ⟪u + β • g₁, S.toEuclideanLin (v + β • g₂)⟫) =
        fun g₂ ↦ ⟪u + β • g₁, S.toEuclideanLin v⟫ +
          β * ⟪u + β • g₁, S.toEuclideanLin g₂⟫ := by
      ext g₂; simp [map_add, map_smul, inner_add_right, inner_smul_right]
    rw [hlin, integral_add (integrable_const _)]
    · rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      have hL : (fun g₂ : EuclideanSpace ℝ (Fin d) ↦ ⟪u + β • g₁, S.toEuclideanLin g₂⟫) =
          ((innerSL ℝ (u + β • g₁)).comp S.toEuclideanLin.toContinuousLinearMap) := rfl
      rw [hL, integral_strongDual_stdGaussian, mul_zero, add_zero]
    · exact (IsGaussian.integrable_dual γ
        ((innerSL ℝ (u + β • g₁)).comp S.toEuclideanLin.toContinuousLinearMap)).const_mul β
  simp_rw [hinner]
  have hlin1 : (fun g₁ : EuclideanSpace ℝ (Fin d) ↦ ⟪u + β • g₁, S.toEuclideanLin v⟫) =
      fun g₁ ↦ ⟪u, S.toEuclideanLin v⟫ + β * ⟪S.toEuclideanLin v, g₁⟫ := by
    ext g₁; simp [inner_add_left, inner_smul_left, real_inner_comm]
  rw [hlin1, integral_add (integrable_const _)]
  · rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hL : (fun g₁ : EuclideanSpace ℝ (Fin d) ↦ ⟪S.toEuclideanLin v, g₁⟫) =
        innerSL ℝ (S.toEuclideanLin v) := rfl
    rw [hL, integral_strongDual_stdGaussian, mul_zero, add_zero]
  · exact (IsGaussian.integrable_dual γ (innerSL ℝ (S.toEuclideanLin v))).const_mul β

private lemma fourth_cross_moment_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (u' v' : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪y, u'⟫ ^ 2 * ⟪y, v'⟫ ^ 2 ∂μ ≤ κ ^ 4 * marginalVar μ u' * marginalVar μ v' := by
  have : IsProbabilityMeasure μ := hL4.1
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hmem2 : ∀ w : EuclideanSpace ℝ (Fin d),
      MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w⟫ ^ 2) (ENNReal.ofReal 2) μ := fun w ↦ by
    rw [htwo]
    have hlin4 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w⟫) 4 μ := by
      simpa [real_inner_comm] using (innerSL ℝ w).comp_memLp' hL4.2.1
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩
    simpa [sq] using hlin4.fun_mul hlin4
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (hmem2 u') (hmem2 v')
  have hL : ∫ y, ‖⟪y, u'⟫ ^ 2‖ * ‖⟪y, v'⟫ ^ 2‖ ∂μ = ∫ y, ⟪y, u'⟫ ^ 2 * ⟪y, v'⟫ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)])
  have hR : ∀ w : EuclideanSpace ℝ (Fin d),
      (∫ y, ‖⟪y, w⟫ ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ κ ^ 2 * marginalVar μ w := fun w ↦ by
    have hpow : (∫ y, ‖⟪y, w⟫ ^ 2‖ ^ (2 : ℝ) ∂μ) = ∫ y, ⟪y, w⟫ ^ 4 ∂μ :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring)
    rw [hpow, ← Real.sqrt_eq_rpow]
    calc Real.sqrt (∫ y, ⟪y, w⟫ ^ 4 ∂μ)
        ≤ Real.sqrt (κ ^ 4 * (marginalVar μ w) ^ 2) := Real.sqrt_le_sqrt (hL4.fourth_moment_le w)
      _ = Real.sqrt ((κ ^ 2 * marginalVar μ w) ^ 2) := by congr 1; ring
      _ = κ ^ 2 * marginalVar μ w :=
          Real.sqrt_sq (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ w))
  rw [hL] at hcs
  calc ∫ y, ⟪y, u'⟫ ^ 2 * ⟪y, v'⟫ ^ 2 ∂μ
      ≤ (∫ y, ‖⟪y, u'⟫ ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ y, ‖⟪y, v'⟫ ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hcs
    _ ≤ (κ ^ 2 * marginalVar μ u') * (κ ^ 2 * marginalVar μ v') :=
        mul_le_mul (hR u') (hR v') (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
          (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ u'))
    _ = κ ^ 4 * marginalVar μ u' * marginalVar μ v' := by ring

private lemma catoniTwoPointEst_pacBayes_inner_le_one {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {α s : ℝ} (hs : s = 1 ∨ s = -1)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp
        ((∑ i : Fin N, catoniPsi (s * α * ⟪x i, q.1⟫ * ⟪x i, q.2⟫)) -
          (N : ℝ) * (s * α * ⟪q.1, (TauCeti.covMatrix μ).toEuclideanLin q.2⟫ +
            (α ^ 2 / 2) * ∫ y, ⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2 ∂μ)))
      ∂(Measure.pi (fun _ : Fin N ↦ μ)) ≤ 1 := by
  have : IsProbabilityMeasure μ := hL4.1
  have hμ2 : MemLp id 2 μ := hL4.memLp_two
  have hmean : ∫ x, x ∂μ = 0 := hL4.2.2.1
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set Smat := TauCeti.covMatrix μ
  set Vq : ℝ := ∫ y, ⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2 ∂μ
  set Y : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ s * α * ⟪y, q.1⟫ * ⟪y, q.2⟫
  have hY_mem2 : MemLp Y 2 μ := by
    have h1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, q.1⟫) 4 μ := by
      simpa [real_inner_comm] using (innerSL ℝ q.1).comp_memLp' hL4.2.1
    have h2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, q.2⟫) 4 μ := by
      simpa [real_inner_comm] using (innerSL ℝ q.2).comp_memLp' hL4.2.1
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have ha : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ha⟩
    have hmul : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, q.1⟫ * ⟪y, q.2⟫) 2 μ :=
      h1.fun_mul h2
    have hYeq : Y = fun y ↦ (s * α) • (⟪y, q.1⟫ * ⟪y, q.2⟫) := by ext y; simp [Y, mul_assoc]
    rw [hYeq]
    exact hmul.const_smul (s * α)
  have hEY : ∫ y, Y y ∂μ = s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ := by
    have hprod : ∫ y, ⟪y, q.1⟫ * ⟪y, q.2⟫ ∂μ = ⟪q.1, Smat.toEuclideanLin q.2⟫ := by
      rw [← TauCeti.covarianceBilin_eq_covMatrix μ hμ2 q.1 q.2, covarianceBilin_apply hμ2 q.1 q.2]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [id_eq, hmean, sub_zero, real_inner_comm]
    have hYeq : (fun y ↦ Y y) = fun y ↦ (s * α) * (⟪y, q.1⟫ * ⟪y, q.2⟫) := by
      ext y; simp [Y, mul_assoc]
    rw [hYeq, integral_const_mul, hprod]
  have hEY2 : ∫ y, Y y ^ 2 ∂μ = α ^ 2 * Vq := by
    have hY2eq : (fun y ↦ Y y ^ 2) = fun y ↦ α ^ 2 * (⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2) := by
      ext y; simp only [Y]; calc (s * α * ⟪y, q.1⟫ * ⟪y, q.2⟫) ^ 2
          = s ^ 2 * α ^ 2 * (⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2) := by ring
        _ = α ^ 2 * (⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2) := by rw [hs_sq, one_mul]
    rw [hY2eq, integral_const_mul]
  obtain ⟨hcat_int, hcat_le⟩ := integral_exp_catoniPsi_le hY_mem2
  rw [hEY, hEY2] at hcat_le
  set c : ℝ := s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ + (α ^ 2 / 2) * Vq
  have hc_eq : s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ + (1 / 2 : ℝ) * (α ^ 2 * Vq) = c := by ring
  rw [hc_eq] at hcat_le
  have hfactor : ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp ((∑ i : Fin N, catoniPsi (Y (x i))) - (N : ℝ) * c)) =
        ∏ i : Fin N, ENNReal.ofReal (Real.exp (catoniPsi (Y (x i)) - c)) := by
    intro x
    have hexp : Real.exp ((∑ i : Fin N, catoniPsi (Y (x i))) - (N : ℝ) * c) =
        ∏ i : Fin N, Real.exp (catoniPsi (Y (x i)) - c) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hexp, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  change ∫⁻ x : Fin N → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp ((∑ i : Fin N, catoniPsi (Y (x i))) - (N : ℝ) * c))
      ∂(Measure.pi fun _ : Fin N ↦ μ) ≤ 1
  simp_rw [hfactor]
  have hf_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (catoniPsi (Y y) - c))) := by
    have hYc : Continuous Y := by fun_prop
    exact ((Real.continuous_exp.comp ((continuous_catoniPsi.comp hYc).sub continuous_const))
      |>.measurable).ennreal_ofReal
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin N ↦ μ) (fun _ ↦ hf_meas)]
  have h1_le : ∫⁻ y, ENNReal.ofReal (Real.exp (catoniPsi (Y y) - c)) ∂μ ≤ 1 := by
    have hsub_int : Integrable (fun y ↦ Real.exp (catoniPsi (Y y) - c)) μ := by
      have : (fun y ↦ Real.exp (catoniPsi (Y y) - c)) =
          fun y ↦ Real.exp (-c) * Real.exp (catoniPsi (Y y)) := by
        ext y; rw [sub_eq_add_neg, Real.exp_add, mul_comm]
      rw [this]
      exact hcat_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hrew : ∫ y, Real.exp (catoniPsi (Y y) - c) ∂μ =
        Real.exp (-c) * ∫ y, Real.exp (catoniPsi (Y y)) ∂μ := by
      have : (fun y ↦ Real.exp (catoniPsi (Y y) - c)) =
          fun y ↦ Real.exp (-c) * Real.exp (catoniPsi (Y y)) := by
        ext y; rw [sub_eq_add_neg, Real.exp_add, mul_comm]
      rw [this, integral_const_mul]
    rw [hrew]
    calc Real.exp (-c) * ∫ y, Real.exp (catoniPsi (Y y)) ∂μ
        ≤ Real.exp (-c) * Real.exp c := mul_le_mul_of_nonneg_left hcat_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ∏ _i : Fin N, ∫⁻ y, ENNReal.ofReal (Real.exp (catoniPsi (Y y) - c)) ∂μ
      ≤ ∏ _i : Fin N, (1 : ℝ≥0∞) := Finset.prod_le_prod fun _ _ ↦ h1_le
    _ = 1 := by simp

private lemma catoniTwoPointEst_pacBayes_pointwise {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {α β n s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : s = 1 ∨ s = -1)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hZlt : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp
          ((∑ i : Fin N, catoniPsi (s * α * ⟪x i, q.1⟫ * ⟪x i, q.2⟫)) -
            (N : ℝ) * (s * α * ⟪q.1, (TauCeti.covMatrix μ).toEuclideanLin q.2⟫ +
              (α ^ 2 / 2) * ∫ y, ⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2 ∂μ)))
        ∂((multivariateGaussian 0 (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
          (multivariateGaussian 0 (β ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))) <
      ENNReal.ofReal (4 * Real.exp n)) :
    ∀ u ∈ unitSphere d,
      s * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤
        (α / 2) * κ ^ 4 *
            (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
          (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ)) := by
  have : IsProbabilityMeasure μ := hL4.1
  have hμ2 : MemLp id 2 μ := hL4.memLp_two
  have hmean : ∫ x, x ∂μ = 0 := hL4.2.2.1
  set Smat := TauCeti.covMatrix μ
  have hSmat_psd : Smat.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  have hSmat_herm : Smat.IsHermitian := hSmat_psd.isHermitian
  set Sβ : Matrix (Fin d) (Fin d) ℝ := β ^ 2 • 1
  set ρ₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (multivariateGaussian 0 Sβ).prod (multivariateGaussian 0 Sβ)
  set V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ∫ y, ⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2 ∂μ
  have hV_le : ∀ q, V q ≤ κ ^ 4 * quadForm Smat q.1 * quadForm Smat q.2 := fun q ↦ by
    simpa [V, marginalVar_eq_quadForm_covMatrix hμ2 hmean] using fourth_cross_moment_le hL4 q.1 q.2
  have hV_nn : ∀ q, 0 ≤ V q :=
    fun q ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV_meas : Measurable V := by
    have hjoint : Continuous (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ⟪w.2, w.1.1⟫ ^ 2 * ⟪w.2, w.1.2⟫ ^ 2) := by fun_prop
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  set hx_fn : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (∑ i : Fin N, catoniPsi (s * α * ⟪x i, q.1⟫ * ⟪x i, q.2⟫)) -
      (N : ℝ) * (s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ + (α ^ 2 / 2) * V q)
  have hScont : Continuous Smat.toEuclideanLin :=
    Smat.toEuclideanLin.continuous_of_finiteDimensional
  have hhx_meas : Measurable hx_fn := by
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin N, catoniPsi (s * α * ⟪x i, q.1⟫ * ⟪x i, q.2⟫)) :=
      Finset.measurable_sum _ fun i _ ↦ (continuous_catoniPsi.comp (by fun_prop)).measurable
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (N : ℝ) * (s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ + (α ^ 2 / 2) * V q)) :=
      measurable_const.mul ((measurable_const.mul (by fun_prop : Continuous (fun q :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ⟪q.1, Smat.toEuclideanLin q.2⟫)).measurable).add (measurable_const.mul hV_meas))
    exact h1.sub h2
  set thresh : ℝ := 4 * Real.exp n
  have hthresh_pos : 0 < thresh := by positivity
  have hexp_int : Integrable (fun q ↦ Real.exp (hx_fn q)) ρ₀ := by
    refine ⟨hhx_meas.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact hZlt.trans ENNReal.ofReal_lt_top
  have hlogZ : Real.log (∫ q, Real.exp (hx_fn q) ∂ρ₀) ≤ n + Real.log 4 := by
    have hint_le : ∫ q, Real.exp (hx_fn q) ∂ρ₀ ≤ thresh := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hexp_int.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hthresh_pos.le hZlt.le
    calc Real.log (∫ q, Real.exp (hx_fn q) ∂ρ₀)
        ≤ Real.log thresh := Real.log_le_log (integral_exp_pos hexp_int) hint_le
      _ = n + Real.log 4 := by
          simp only [thresh, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos n).ne',
            Real.log_exp]
          ring
  intro u hu
  set ρu : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (multivariateGaussian u Sβ).prod (multivariateGaussian u Sβ)
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set shift : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (u + β • p.1, u + β • p.2)
  have hmap_ρu : (γ.prod γ).map shift = ρu := by
    have h1 : γ.map (fun g ↦ u + β • g) = multivariateGaussian u Sβ := by
      change (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ u + β • g) = _
      rw [← multivariateGaussian_zero_one]
      simpa [Sβ] using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one u β
    have hshift : shift = Prod.map (fun g ↦ u + β • g) (fun g ↦ u + β • g) := rfl
    rw [hshift, ← Measure.map_prod_map γ γ (by fun_prop) (by fun_prop), h1]
  have hshift_meas : Measurable shift := by fun_prop
  have hcat_comp_int : ∀ i : Fin N, Integrable (fun p ↦
      catoniPsi (s * α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫)) (γ.prod γ) := fun i ↦ by
    simpa [mul_assoc] using integrable_catoniPsi_gaussian (s * α) β (x i) u u
  have hbilin_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪u + β • p.1, Smat.toEuclideanLin (u + β • p.2)⟫) (γ.prod γ) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪u + β • p.1, Smat.toEuclideanLin (u + β • p.2)⟫) := by fun_prop
    have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ + |β| * ‖g‖) γ :=
      (integrable_const _).add (((integrable_norm_pow_stdGaussian 1).congr
        (ae_of_all _ fun g ↦ by simp)).const_mul _)
    refine ((hdom.mul_prod hdom).const_mul (opNorm Smat)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : ‖u + β • p.1‖ ≤ ‖u‖ + |β| * ‖p.1‖ := by
      calc ‖u + β • p.1‖ ≤ ‖u‖ + ‖β • p.1‖ := norm_add_le _ _
        _ = ‖u‖ + |β| * ‖p.1‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖u + β • p.2‖ ≤ ‖u‖ + |β| * ‖p.2‖ := by
      calc ‖u + β • p.2‖ ≤ ‖u‖ + ‖β • p.2‖ := norm_add_le _ _
        _ = ‖u‖ + |β| * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    calc |⟪u + β • p.1, Smat.toEuclideanLin (u + β • p.2)⟫|
        ≤ opNorm Smat * ‖u + β • p.1‖ * ‖u + β • p.2‖ := abs_inner_toEuclideanLin_le_opNorm Smat _ _
      _ ≤ opNorm Smat * (‖u‖ + |β| * ‖p.1‖) * (‖u‖ + |β| * ‖p.2‖) := by
          have := opNorm_nonneg Smat; gcongr
      _ = opNorm Smat * ((‖u‖ + |β| * ‖p.1‖) * (‖u‖ + |β| * ‖p.2‖)) := by ring
  have hquad_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      ⟪u + β • g, Smat.toEuclideanLin (u + β • g)⟫) γ := by
    have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦
        ⟪u + β • g, Smat.toEuclideanLin (u + β • g)⟫) := by fun_prop
    have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        2 * opNorm Smat * (‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2)) γ :=
      ((integrable_const _).add ((integrable_norm_pow_stdGaussian 2).const_mul _)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    have hn : ‖u + β • g‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2) := by
      have htr : ‖u + β • g‖ ≤ ‖u‖ + |β| * ‖g‖ := by
        calc ‖u + β • g‖ ≤ ‖u‖ + ‖β • g‖ := norm_add_le _ _
          _ = ‖u‖ + |β| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hsq : (‖u‖ + |β| * ‖g‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2) := by
        have : 0 ≤ (‖u‖ - |β| * ‖g‖) ^ 2 := sq_nonneg _
        nlinarith [sq_abs β]
      exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hsq
    calc |⟪u + β • g, Smat.toEuclideanLin (u + β • g)⟫|
        ≤ opNorm Smat * ‖u + β • g‖ * ‖u + β • g‖ := abs_inner_toEuclideanLin_le_opNorm Smat _ _
      _ = opNorm Smat * ‖u + β • g‖ ^ 2 := by ring
      _ ≤ opNorm Smat * (2 * (‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hn (opNorm_nonneg Smat)
      _ = 2 * opNorm Smat * (‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2) := by ring
  have hV_comp_int : Integrable (fun p ↦ V (shift p)) (γ.prod γ) := by
    refine ((hquad_int.mul_prod hquad_int).const_mul (κ ^ 4)).mono'
      (hV_meas.comp hshift_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn (shift p))]
    simpa [shift, quadForm_def, mul_assoc] using hV_le (shift p)
  have hh_comp_int : Integrable (fun p ↦ hx_fn (shift p)) (γ.prod γ) := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hcat_comp_int i).sub ?_
    exact ((hbilin_int.const_mul (s * α)).add (hV_comp_int.const_mul (α ^ 2 / 2))).const_mul (N : ℝ)
  have hh_ρu_int : Integrable hx_fn ρu := by
    rw [← hmap_ρu]
    exact (integrable_map_measure hhx_meas.aestronglyMeasurable hshift_meas.aemeasurable).mpr
      hh_comp_int
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hh_ρu_int hexp_int
  have hkl := toReal_klDiv_gaussian_prod hβ u u
  rw [mem_unitSphere_iff] at hu
  rw [hu, one_pow, show ((1 : ℝ) + 1) / (2 * β ^ 2) = β⁻¹ ^ 2 by field_simp [hβ.ne']; ring] at hkl
  rw [hkl, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hDV
  have hint_h : ∫ q, hx_fn q ∂ρu = ∫ p, hx_fn (shift p) ∂(γ.prod γ) := by
    rw [← hmap_ρu, integral_map hshift_meas.aemeasurable hhx_meas.aestronglyMeasurable]
  have hcat_sum : (∑ i : Fin N, ∫ p, catoniPsi (s * α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫)
        ∂(γ.prod γ)) = s * (α * (N : ℝ)) * catoniTwoPointEst α β x u u := by
    have hsign : ∀ i : Fin N,
        (∫ p, catoniPsi (s * α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫) ∂(γ.prod γ)) =
          s * ∫ p, catoniPsi (α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫) ∂(γ.prod γ) := by
      intro i
      rcases hs with rfl | rfl
      · simp
      · simp_rw [show ∀ a b : ℝ, (-1 : ℝ) * α * a * b = -(α * a * b) by intros; ring,
          catoniPsi_neg, integral_neg]
        ring
    simp_rw [hsign, ← Finset.mul_sum, catoniTwoPointEst_def]
    have hαN : α * (N : ℝ) ≠ 0 := mul_ne_zero hα.ne' (Nat.cast_ne_zero.mpr hN.ne')
    field_simp [hαN]
    rfl
  have hEV_le : ∫ p, V (shift p) ∂(γ.prod γ) ≤
      κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2 := by
    have h1 : ∫ p, V (shift p) ∂(γ.prod γ) ≤
        κ ^ 4 * ((∫ g, ⟪u + β • g, Smat.toEuclideanLin (u + β • g)⟫ ∂γ) *
          (∫ g, ⟪u + β • g, Smat.toEuclideanLin (u + β • g)⟫ ∂γ)) := by
      rw [← integral_prod_mul (μ := γ) (ν := γ), ← integral_const_mul]
      refine integral_mono hV_comp_int ((hquad_int.mul_prod hquad_int).const_mul (κ ^ 4)) fun p ↦ ?_
      simpa [shift, quadForm_def, mul_assoc] using hV_le (shift p)
    have hq_val := integral_quad_covMatrix_stdGaussian hSmat_herm β u
    have hqu_le : quadForm Smat u ≤ opNorm Smat := by
      have hle := abs_inner_toEuclideanLin_le_opNorm Smat u u
      rw [hu, mul_one, mul_one, ← quadForm_def] at hle
      exact (le_abs_self _).trans hle
    have hq_nn : 0 ≤ quadForm Smat u + β ^ 2 * Smat.trace := by
      have htr : 0 ≤ Smat.trace := by
        rw [← sum_orderedEigenvalue_eq_trace hSmat_herm]
        exact Finset.sum_nonneg fun i _ ↦ orderedEigenvalue_nonneg hSmat_psd _
      exact add_nonneg (quadForm_nonneg_of_posSemidef hSmat_psd u) (mul_nonneg (sq_nonneg β) htr)
    rw [hq_val] at h1
    calc ∫ p, V (shift p) ∂(γ.prod γ)
        ≤ κ ^ 4 * ((quadForm Smat u + β ^ 2 * Smat.trace) *
            (quadForm Smat u + β ^ 2 * Smat.trace)) := h1
      _ = κ ^ 4 * (quadForm Smat u + β ^ 2 * Smat.trace) ^ 2 := by ring
      _ ≤ κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2 := by gcongr
  have hint_expand : ∫ p, hx_fn (shift p) ∂(γ.prod γ) =
      s * (α * (N : ℝ)) * catoniTwoPointEst α β x u u -
        (N : ℝ) * (s * α * quadForm Smat u + (α ^ 2 / 2) * ∫ p, V (shift p) ∂(γ.prod γ)) := by
    have h1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin N, catoniPsi (s * α * ⟪x i, u + β • p.1⟫ * ⟪x i, u + β • p.2⟫)) (γ.prod γ) :=
      integrable_finsetSum Finset.univ fun i _ ↦ hcat_comp_int i
    have h2a_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        s * α * ⟪u + β • p.1, Smat.toEuclideanLin (u + β • p.2)⟫) (γ.prod γ) :=
      hbilin_int.const_mul (s * α)
    have h2b_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (α ^ 2 / 2) * V (u + β • p.1, u + β • p.2)) (γ.prod γ) :=
      hV_comp_int.const_mul (α ^ 2 / 2)
    have h2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (N : ℝ) * (s * α * ⟪u + β • p.1, Smat.toEuclideanLin (u + β • p.2)⟫ +
          (α ^ 2 / 2) * V (u + β • p.1, u + β • p.2))) (γ.prod γ) :=
      (h2a_int.add h2b_int).const_mul (N : ℝ)
    simp only [hx_fn, shift]
    rw [integral_sub h1_int h2_int,
      integral_finsetSum Finset.univ fun i _ ↦ hcat_comp_int i, hcat_sum,
      integral_const_mul, integral_add h2a_int h2b_int,
      integral_const_mul, integral_const_mul,
      integral_bilin_covMatrix_prod_stdGaussian Smat β u u, quadForm_def]
  rw [hint_h, hint_expand] at hDV
  have hαN_pos : 0 < α * (N : ℝ) := mul_pos hα (Nat.cast_pos.mpr hN)
  have hkey : s * (α * (N : ℝ)) * (catoniTwoPointEst α β x u u - quadForm Smat u) ≤
      (N : ℝ) * ((α ^ 2 / 2) * (κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2)) +
        (β⁻¹ ^ 2 + n + Real.log 4) := by
    have hV_mul : (N : ℝ) * ((α ^ 2 / 2) * ∫ p, V (shift p) ∂(γ.prod γ)) ≤
        (N : ℝ) * ((α ^ 2 / 2) * (κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEV_le (by positivity))
        (Nat.cast_nonneg N)
    linarith
  have hdiv := (div_le_iff₀ hαN_pos).mpr (by
    calc s * (catoniTwoPointEst α β x u u - quadForm Smat u) * (α * (N : ℝ))
        = s * (α * (N : ℝ)) * (catoniTwoPointEst α β x u u - quadForm Smat u) := by ring
      _ ≤ (N : ℝ) * ((α ^ 2 / 2) * (κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2)) +
            (β⁻¹ ^ 2 + n + Real.log 4) := hkey
      _ = ((α / 2) * κ ^ 4 * (opNorm Smat + β ^ 2 * Smat.trace) ^ 2 +
            (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))) * (α * (N : ℝ)) := by
          field_simp [hαN_pos.ne'])
  simpa [mul_div_cancel_right₀ _ hαN_pos.ne'] using hdiv

private lemma catoniTwoPointEst_pacBayes_one_sided_compl {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {α β n s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : s = 1 ∨ s = -1) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitSphere d,
          s * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤
            (α / 2) * κ ^ 4 *
                (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
              (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))} ≤
      (1 / 4 : ℝ) * Real.exp (-n) := by
  have : IsProbabilityMeasure μ := hL4.1
  set Smat := TauCeti.covMatrix μ
  set πN := Measure.pi (fun _ : Fin N ↦ μ)
  set Sβ : Matrix (Fin d) (Fin d) ℝ := β ^ 2 • 1
  set ρ₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (multivariateGaussian 0 Sβ).prod (multivariateGaussian 0 Sβ)
  set V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ∫ y, ⟪y, q.1⟫ ^ 2 * ⟪y, q.2⟫ ^ 2 ∂μ
  have hV_meas : Measurable V := by
    have hjoint : Continuous (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ⟪w.2, w.1.1⟫ ^ 2 * ⟪w.2, w.1.2⟫ ^ 2) := by fun_prop
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  set h : (Fin N → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x q ↦
      (∑ i : Fin N, catoniPsi (s * α * ⟪x i, q.1⟫ * ⟪x i, q.2⟫)) -
        (N : ℝ) * (s * α * ⟪q.1, Smat.toEuclideanLin q.2⟫ + (α ^ 2 / 2) * V q)
  have hh_meas : Measurable (Function.uncurry h) := by
    have hScont : Continuous Smat.toEuclideanLin :=
      Smat.toEuclideanLin.continuous_of_finiteDimensional
    have h1 : Measurable (fun w : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∑ i : Fin N, catoniPsi (s * α * ⟪w.1 i, w.2.1⟫ * ⟪w.1 i, w.2.2⟫)) :=
      Finset.measurable_sum _ fun i _ ↦ (continuous_catoniPsi.comp (by fun_prop)).measurable
    have h2 : Measurable (fun w : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (N : ℝ) * (s * α * ⟪w.2.1, Smat.toEuclideanLin w.2.2⟫ + (α ^ 2 / 2) * V w.2)) := by
      refine measurable_const.mul ((measurable_const.mul ?_).add
        (measurable_const.mul (hV_meas.comp measurable_snd)))
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ⟪q.1, Smat.toEuclideanLin q.2⟫) := by fun_prop
      exact hc.measurable.comp measurable_snd
    exact h1.sub h2
  set Z : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun x ↦ ∫⁻ q, ENNReal.ofReal (Real.exp (h x q)) ∂ρ₀
  have hZ_meas : Measurable Z :=
    (hh_meas.exp.ennreal_ofReal).lintegral_prod_right
  have hZ_lint : ∫⁻ x, Z x ∂πN ≤ 1 := by
    calc ∫⁻ x, Z x ∂πN
        = ∫⁻ q, ∫⁻ x, ENNReal.ofReal (Real.exp (h x q)) ∂πN ∂ρ₀ :=
          lintegral_lintegral_swap hh_meas.exp.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂ρ₀ :=
          lintegral_mono fun q ↦ catoniTwoPointEst_pacBayes_inner_le_one hL4 hs q
      _ = 1 := by simp [ρ₀]
  set thresh : ℝ := 4 * Real.exp n
  have hthresh_pos : 0 < thresh := by positivity
  have hmarkov : πN.real {x | ENNReal.ofReal thresh ≤ Z x} ≤ (1 / 4 : ℝ) * Real.exp (-n) := by
    have h1 := meas_ge_le_lintegral_div (μ := πN) hZ_meas.aemeasurable
      (ENNReal.ofReal_pos.mpr hthresh_pos).ne' ENNReal.ofReal_ne_top
    have h2 : πN {x | ENNReal.ofReal thresh ≤ Z x} ≤ (ENNReal.ofReal thresh)⁻¹ := by
      calc πN {x | ENNReal.ofReal thresh ≤ Z x}
          ≤ (∫⁻ x, Z x ∂πN) / ENNReal.ofReal thresh := h1
        _ ≤ 1 / ENNReal.ofReal thresh := ENNReal.div_le_div_right hZ_lint _
        _ = (ENNReal.ofReal thresh)⁻¹ := one_div _
    rw [measureReal_def]
    have hinv : (ENNReal.ofReal thresh)⁻¹ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-n)) := by
      rw [← ENNReal.ofReal_inv_of_pos hthresh_pos]
      congr 1
      simp only [thresh, Real.exp_neg]
      field_simp [(Real.exp_pos n).ne']
    rw [hinv] at h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  refine (measureReal_mono ?_ (measure_ne_top πN _)).trans hmarkov
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hZlt
  push Not at hZlt
  exact hx (catoniTwoPointEst_pacBayes_pointwise hN hL4 hα hβ hs x hZlt)

/-- Two-sided complement PAC-Bayes bound for the fixed-scale 2-point Gaussian-smoothed Catoni
estimator: with failure probability at most `(1 / 2) * exp (-n)`, for every `u ∈ S^{d-1}`,
`|f̂_{α,β}(x; u, u) - quadForm Σ u| ≤ (α/2) κ^4 (‖Σ‖ + β² Tr(Σ))² + (β⁻² + n + log 4) / (α N)`. -/
theorem catoniTwoPointEst_pacBayes_compl {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitSphere d,
          |catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u| ≤
            (α / 2) * κ ^ 4 *
                (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
              (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))} ≤
      (1 / 2 : ℝ) * Real.exp (-n) := by
  have : IsProbabilityMeasure μ := hL4.1
  set πN := Measure.pi (fun _ : Fin N ↦ μ)
  set B : ℝ := (α / 2) * κ ^ 4 *
      (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
    (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))
  have hpos :=
    catoniTwoPointEst_pacBayes_one_sided_compl (n := n) (s := 1) hN hL4 hα hβ (Or.inl rfl)
  have hneg :=
    catoniTwoPointEst_pacBayes_one_sided_compl (n := n) (s := -1) hN hL4 hα hβ (Or.inr rfl)
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ unitSphere d,
          |catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u| ≤ B} ⊆
      {x | ¬ ∀ u ∈ unitSphere d,
        1 * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B} ∪
      {x | ¬ ∀ u ∈ unitSphere d,
        (-1) * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra hboth
    push Not at hboth
    apply hx
    intro u hu
    have h1 := hboth.1 u hu
    have h2 := hboth.2 u hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc πN.real {x | ¬ ∀ u ∈ unitSphere d,
          |catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u| ≤ B}
      ≤ πN.real ({x | ¬ ∀ u ∈ unitSphere d,
            1 * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B} ∪
          {x | ¬ ∀ u ∈ unitSphere d,
            (-1) * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B}) :=
        measureReal_mono hsub (measure_ne_top πN _)
    _ ≤ πN.real {x | ¬ ∀ u ∈ unitSphere d,
            1 * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B} +
          πN.real {x | ¬ ∀ u ∈ unitSphere d,
            (-1) * (catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u) ≤ B} :=
        measureReal_union_le _ _
    _ ≤ (1 / 4 : ℝ) * Real.exp (-n) + (1 / 4 : ℝ) * Real.exp (-n) := add_le_add hpos hneg
    _ = (1 / 2 : ℝ) * Real.exp (-n) := by ring

/-- High-probability 2-point Gaussian-smoothed Catoni PAC-Bayes theorem. -/
theorem catoniTwoPointEst_pacBayes_bound {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 - (1 / 2 : ℝ) * Real.exp (-n) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u| ≤
              (α / 2) * κ ^ 4 *
                  (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
                (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))} := by
  have : IsProbabilityMeasure μ := hL4.1
  set G : Set (Fin N → EuclideanSpace ℝ (Fin d)) := {x |
    ∀ u ∈ unitSphere d,
      |catoniTwoPointEst α β x u u - quadForm (TauCeti.covMatrix μ) u| ≤
        (α / 2) * κ ^ 4 *
            (opNorm (TauCeti.covMatrix μ) + β ^ 2 * (TauCeti.covMatrix μ).trace) ^ 2 +
          (β⁻¹ ^ 2 + n + Real.log 4) / (α * (N : ℝ))}
  have hcompl : (Measure.pi (fun _ : Fin N ↦ μ)).real Gᶜ ≤ (1 / 2 : ℝ) * Real.exp (-n) :=
    catoniTwoPointEst_pacBayes_compl (n := n) hN hL4 hα hβ
  have huniv : (Measure.pi (fun _ : Fin N ↦ μ)).real Set.univ ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real G + (Measure.pi (fun _ : Fin N ↦ μ)).real Gᶜ := by
    rw [← Set.union_compl_self G]
    exact measureReal_union_le G Gᶜ
  rw [probReal_univ] at huniv
  linarith

/-! ### 3. Countable Rational PSD Enumeration and Measurable PSD Matrix Projection -/

/-- Surjective enumeration of `d × d` rational matrices. -/
@[expose]
noncomputable def enumRatMatrix (d : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℚ :=
  have : Countable (Matrix (Fin d) (Fin d) ℚ) := inferInstanceAs (Countable (Fin d → Fin d → ℚ))
  Classical.choose (exists_surjective_nat (Matrix (Fin d) (Fin d) ℚ))

lemma enumRatMatrix_def (d : ℕ) :
    enumRatMatrix d =
      have : Countable (Matrix (Fin d) (Fin d) ℚ) := inferInstanceAs (Countable (Fin d → Fin d → ℚ))
      Classical.choose (exists_surjective_nat (Matrix (Fin d) (Fin d) ℚ)) := rfl

lemma surjective_enumRatMatrix (d : ℕ) : Function.Surjective (enumRatMatrix d) := by
  have : Countable (Matrix (Fin d) (Fin d) ℚ) := inferInstanceAs (Countable (Fin d → Fin d → ℚ))
  exact Classical.choose_spec (exists_surjective_nat (Matrix (Fin d) (Fin d) ℚ))

/-- Countable enumeration of rational Gram positive semi-definite `d × d` real matrices `Aᵀ A`. -/
@[expose]
noncomputable def ratPsdMatrix (d k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  let A : Matrix (Fin d) (Fin d) ℝ := (enumRatMatrix d k).map ((↑) : ℚ → ℝ)
  Aᵀ * A

lemma ratPsdMatrix_def (d k : ℕ) :
    ratPsdMatrix d k =
      ((enumRatMatrix d k).map ((↑) : ℚ → ℝ))ᵀ * ((enumRatMatrix d k).map ((↑) : ℚ → ℝ)) := rfl

lemma posSemidef_ratPsdMatrix (d k : ℕ) : (ratPsdMatrix d k).PosSemidef := by
  rw [ratPsdMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self ((enumRatMatrix d k).map ((↑) : ℚ → ℝ))

lemma exists_ratPsdMatrix_opNorm_sub_lt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, opNorm (ratPsdMatrix d k - S) < ε := by
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hRt : Rᵀ = R := by
    ext i j
    have h := congrFun (congrFun hR_psd.isHermitian i) j
    simpa [Matrix.conjTranspose] using h
  have hRR : Rᵀ * R = S := by
    have h := hS.sqrt_mul_transpose_sqrt
    simpa [R, hRt] using h
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (Mᵀ * M - S)) := by
    simp_rw [opNorm_def]
    let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
        map_add' := map_add _
        map_smul' := map_smul _ }
    have hclm : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) :=
      L.continuous_of_finiteDimensional
    refine continuous_norm.comp (hclm.comp ?_)
    have htrans : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Mᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    exact (htrans.mul continuous_id).sub continuous_const
  have hopen : IsOpen {M : Matrix (Fin d) (Fin d) ℝ | opNorm (Mᵀ * M - S) < ε} :=
    isOpen_lt hcont continuous_const
  have hR_mem : R ∈ {M : Matrix (Fin d) (Fin d) ℝ | opNorm (Mᵀ * M - S) < ε} := by
    simp [hRR, hε]
  -- Rational matrices are dense in `Matrix (Fin d) (Fin d) ℝ`.
  have hdense : DenseRange (fun A : Matrix (Fin d) (Fin d) ℚ ↦ A.map ((↑) : ℚ → ℝ)) := by
    have hd1 : DenseRange (fun v : Fin d → ℚ ↦ fun j : Fin d ↦ (v j : ℝ)) :=
      DenseRange.piMap fun _ ↦ Rat.denseRange_cast
    exact DenseRange.piMap fun _ ↦ hd1
  obtain ⟨A, hA⟩ := hdense.exists_mem_open hopen ⟨R, hR_mem⟩
  obtain ⟨k, hk⟩ := surjective_enumRatMatrix d A
  refine ⟨k, ?_⟩
  rw [ratPsdMatrix_def, hk]
  exact hA

/-- Fixed countable dense subset of the Euclidean unit sphere `unitSphere d`. -/
@[expose]
noncomputable def sphereDense (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Subtype.val '' Classical.choose (TopologicalSpace.exists_countable_dense (unitSphere d))

lemma sphereDense_def (d : ℕ) :
    sphereDense d =
      Subtype.val '' Classical.choose (TopologicalSpace.exists_countable_dense (unitSphere d)) :=
  rfl

lemma sphereDense_subset (d : ℕ) : sphereDense d ⊆ unitSphere d := by
  rintro _ ⟨u, _, rfl⟩
  exact u.2

lemma sphereDense_countable (d : ℕ) : (sphereDense d).Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (unitSphere d))).1.image _

lemma sphereDense_dense (d : ℕ) : unitSphere d ⊆ closure (sphereDense d) := by
  intro u hu
  have hspec := Classical.choose_spec (TopologicalSpace.exists_countable_dense (unitSphere d))
  have hmem : (⟨u, hu⟩ : unitSphere d) ∈
      closure (Classical.choose (TopologicalSpace.exists_countable_dense (unitSphere d))) :=
    hspec.2 ⟨u, hu⟩
  exact (continuous_subtype_val.closure_preimage_subset (sphereDense d))
    ((closure_mono (Set.subset_preimage_image Subtype.val _)) hmem)

/-- Supremum discrepancy between `quadForm M` and `f` over `sphereDense d`. -/
@[expose]
noncomputable def quadFormSupDist {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun u ↦ |quadForm M u - f u|) '' sphereDense d)

lemma quadFormSupDist_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    quadFormSupDist f M = sSup ((fun u ↦ |quadForm M u - f u|) '' sphereDense d) := rfl

/-- Infimum of `quadFormSupDist f` over all rational Gram PSD matrices. -/
@[expose]
noncomputable def infQuadFormSupDist {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨅ k : ℕ, quadFormSupDist f (ratPsdMatrix d k)

lemma infQuadFormSupDist_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    infQuadFormSupDist f = ⨅ k : ℕ, quadFormSupDist f (ratPsdMatrix d k) := rfl

/-- First rational PSD matrix index achieving `quadFormSupDist ≤ infQuadFormSupDist + η`. -/
@[expose]
noncomputable def psdMatrixProjectIdx {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : 0 < η ∧ ∃ k : ℕ, quadFormSupDist f (ratPsdMatrix d k) ≤ infQuadFormSupDist f + η then
    Nat.find h.2
  else 0

lemma psdMatrixProjectIdx_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    psdMatrixProjectIdx f η =
      let _ := Classical.propDecidable
      if h : 0 < η ∧ ∃ k : ℕ, quadFormSupDist f (ratPsdMatrix d k) ≤ infQuadFormSupDist f + η then
        Nat.find h.2
      else 0 := rfl

/-- Measurable positive semi-definite matrix projection of a function `f : ℝ^d → ℝ` with additive
tolerance `η > 0`. -/
@[expose]
noncomputable def psdMatrixProject {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if 0 < η then ratPsdMatrix d (psdMatrixProjectIdx f η) else 0

lemma psdMatrixProject_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    psdMatrixProject f η = if 0 < η then ratPsdMatrix d (psdMatrixProjectIdx f η) else 0 := rfl

lemma posSemidef_psdMatrixProject {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) :
    (psdMatrixProject f η).PosSemidef := by
  rw [psdMatrixProject_def]
  split_ifs
  · exact posSemidef_ratPsdMatrix d _
  · exact Matrix.PosSemidef.zero

lemma measurable_psdMatrixProject {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {η : Ω → ℝ}
    (hF : ∀ u ∈ sphereDense d, Measurable (fun ω ↦ F ω u)) (hη : Measurable η) :
    Measurable (fun ω ↦ psdMatrixProject (F ω) (η ω)) := by
  classical
  have hscore : ∀ k : ℕ, Measurable (fun ω ↦ quadFormSupDist (F ω) (ratPsdMatrix d k)) := fun k ↦ by
    have heq : (fun ω ↦ quadFormSupDist (F ω) (ratPsdMatrix d k)) =
        fun ω ↦ sSup ((fun u ↦ |quadForm (ratPsdMatrix d k) u - F ω u|) '' sphereDense d) :=
      funext fun ω ↦ quadFormSupDist_def _ _
    rw [heq]
    exact Measurable.sSup (sphereDense_countable d) fun u hu ↦
      continuous_abs.measurable.comp (measurable_const.sub (hF u hu))
  have hinf : Measurable (fun ω ↦ infQuadFormSupDist (F ω)) := by
    have heq : (fun ω ↦ infQuadFormSupDist (F ω)) =
        fun ω ↦ ⨅ k : ℕ, quadFormSupDist (F ω) (ratPsdMatrix d k) :=
      funext fun ω ↦ infQuadFormSupDist_def _
    rw [heq]
    exact Measurable.iInf hscore
  have hA : ∀ k : ℕ, MeasurableSet
      {ω | 0 < η ω ∧ quadFormSupDist (F ω) (ratPsdMatrix d k) ≤
        infQuadFormSupDist (F ω) + η ω} := fun k ↦
    (measurableSet_lt measurable_const hη).inter
      (measurableSet_le (hscore k) (hinf.add hη))
  have hidx_meas : Measurable (fun ω ↦ psdMatrixProjectIdx (F ω) (η ω)) := by
    refine measurable_to_countable' fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hset : (fun ω ↦ psdMatrixProjectIdx (F ω) (η ω)) ⁻¹' {0} =
          {ω | 0 < η ω ∧ quadFormSupDist (F ω) (ratPsdMatrix d 0) ≤
              infQuadFormSupDist (F ω) + η ω} ∪
          (⋂ j : ℕ, {ω | 0 < η ω ∧ quadFormSupDist (F ω) (ratPsdMatrix d j) ≤
              infQuadFormSupDist (F ω) + η ω}ᶜ) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
          Set.mem_compl_iff, Set.mem_ofPred_eq, psdMatrixProjectIdx_def]
        split_ifs with h
        · constructor
          · intro h0
            left
            exact ⟨h.1, h0 ▸ Nat.find_spec h.2⟩
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.find_min' h.2 h0.2)
            · obtain ⟨j, hj⟩ := h.2
              exact absurd ⟨h.1, hj⟩ (hall j)
        · constructor
          · intro _
            right
            intro j hj
            exact h ⟨hj.1, ⟨j, hj.2⟩⟩
          · intro _; rfl
      rw [hset]
      exact (hA 0).union (MeasurableSet.iInter fun j ↦ (hA j).compl)
    · have hset : (fun ω ↦ psdMatrixProjectIdx (F ω) (η ω)) ⁻¹' {k} =
          {ω | 0 < η ω ∧ quadFormSupDist (F ω) (ratPsdMatrix d k) ≤
              infQuadFormSupDist (F ω) + η ω} ∩
          ⋂ j ∈ Finset.range k,
            {ω | 0 < η ω ∧ quadFormSupDist (F ω) (ratPsdMatrix d j) ≤
              infQuadFormSupDist (F ω) + η ω}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, psdMatrixProjectIdx_def]
        split_ifs with h
        · constructor
          · intro hfind
            refine ⟨⟨h.1, hfind ▸ Nat.find_spec h.2⟩, fun j hj hAj ↦ ?_⟩
            have hmin := Nat.find_min h.2 (hfind.symm ▸ hj)
            exact hmin hAj.2
          · rintro ⟨hk_mem, hprev⟩
            have hle : Nat.find h.2 ≤ k := Nat.find_min' h.2 hk_mem.2
            refine le_antisymm hle ?_
            by_contra hlt
            push Not at hlt
            exact hprev (Nat.find h.2) hlt ⟨h.1, Nat.find_spec h.2⟩
        · constructor
          · intro h0; omega
          · rintro ⟨hk_mem, _⟩; exact absurd ⟨hk_mem.1, ⟨k, hk_mem.2⟩⟩ h
      rw [hset]
      exact (hA k).inter (Finset.measurableSet_biInter (Finset.range k) fun j _ ↦ (hA j).compl)
  have heq : (fun ω ↦ psdMatrixProject (F ω) (η ω)) =
      fun ω ↦ if 0 < η ω then ratPsdMatrix d (psdMatrixProjectIdx (F ω) (η ω)) else 0 :=
    funext fun ω ↦ psdMatrixProject_def _ _
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const hη)
    ((measurable_of_countable (ratPsdMatrix d)).comp hidx_meas) measurable_const

/-- Operator-norm error bound for `psdMatrixProject`: if `f` is continuous and approximates
`quadForm S` within `ε ≥ 0` on `S^{d-1}` (`S.PosSemidef`), then
`opNorm (psdMatrixProject f η - S) ≤ 2 * ε + η` for every `η > 0`. -/
theorem opNorm_psdMatrixProject_sub_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (happrox : ∀ u ∈ unitSphere d, |f u - quadForm S u| ≤ ε) :
    opNorm (psdMatrixProject f η - S) ≤ 2 * ε + η := by
  classical
  have hherm : (psdMatrixProject f η - S).IsHermitian :=
    (posSemidef_psdMatrixProject f η).isHermitian.sub hS.isHermitian
  refine opNorm_le_of_forall_quadForm hherm (by linarith) fun u hu ↦ ?_
  have hdense_sup : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      ∀ v ∈ unitSphere d, |quadForm M v - f v| ≤ quadFormSupDist f M := by
    intro M v hv
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ |quadForm M w - f w|) := by
      simp_rw [quadForm_def]
      exact ((continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).sub hf).abs
    have hbdd : BddAbove ((fun w ↦ |quadForm M w - f w|) '' sphereDense d) := by
      refine ⟨opNorm M + opNorm S + ε, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hws : w ∈ unitSphere d := sphereDense_subset d hw
      have hw1 : ‖w‖ = 1 := mem_unitSphere_iff.mp hws
      have hM : |quadForm M w| ≤ opNorm M := by
        have h := abs_inner_toEuclideanLin_le_opNorm M w w
        simpa [quadForm_def, hw1] using h
      have hS' : |quadForm S w| ≤ opNorm S := by
        have h := abs_inner_toEuclideanLin_le_opNorm S w w
        simpa [quadForm_def, hw1] using h
      have hf' : |f w - quadForm S w| ≤ ε := happrox w hws
      have htri : |quadForm M w - f w| ≤ |quadForm M w| + |quadForm S w| + |f w - quadForm S w| :=
        by
          calc |quadForm M w - f w|
              = |(quadForm M w - quadForm S w) - (f w - quadForm S w)| := by ring_nf
            _ ≤ |quadForm M w - quadForm S w| + |f w - quadForm S w| := abs_sub _ _
            _ ≤ |quadForm M w| + |quadForm S w| + |f w - quadForm S w| := by
                linarith [abs_sub (quadForm M w) (quadForm S w)]
      linarith
    have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin d) |
        |quadForm M w - f w| ≤ quadFormSupDist f M} :=
      isClosed_le hcont continuous_const
    have hsub : sphereDense d ⊆ {w | |quadForm M w - f w| ≤ quadFormSupDist f M} := fun w hw ↦ by
      rw [quadFormSupDist_def]
      exact le_csSup hbdd ⟨w, hw, rfl⟩
    exact (hclosed.closure_subset_iff.mpr hsub) (sphereDense_dense d hv)
  -- Show `infQuadFormSupDist f ≤ ε` using density of `ratPsdMatrix d`.
  have hscore_nn : ∀ k : ℕ, 0 ≤ quadFormSupDist f (ratPsdMatrix d k) := fun k ↦ by
    rw [quadFormSupDist_def]
    exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  have hinf_le : infQuadFormSupDist f ≤ ε := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_ratPsdMatrix_opNorm_sub_lt hS hδ
    have hk_le : quadFormSupDist f (ratPsdMatrix d k) ≤ ε + δ := by
      rw [quadFormSupDist_def]
      rcases (sphereDense d).eq_empty_or_nonempty with hemp | hne
      · simp [hemp]; linarith
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hws : w ∈ unitSphere d := sphereDense_subset d hw
      have hw1 : ‖w‖ = 1 := mem_unitSphere_iff.mp hws
      have hdiff : |quadForm (ratPsdMatrix d k) w - quadForm S w| ≤
          opNorm (ratPsdMatrix d k - S) := by
        have hlin : quadForm (ratPsdMatrix d k) w - quadForm S w =
            ⟪w, (ratPsdMatrix d k - S).toEuclideanLin w⟫ := by
          simp [quadForm_def, map_sub, inner_sub_right]
        rw [hlin]
        simpa [hw1] using abs_inner_toEuclideanLin_le_opNorm (ratPsdMatrix d k - S) w w
      have htri : |quadForm (ratPsdMatrix d k) w - f w| ≤
          |quadForm (ratPsdMatrix d k) w - quadForm S w| + |f w - quadForm S w| := by
        calc |quadForm (ratPsdMatrix d k) w - f w|
            = |(quadForm (ratPsdMatrix d k) w - quadForm S w) - (f w - quadForm S w)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith [happrox w hws]
    rw [infQuadFormSupDist_def]
    exact (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hscore_nn j⟩ k).trans hk_le
  -- Existence of a rational PSD matrix achieving `≤ infQuadFormSupDist f + η`.
  have hex : ∃ k : ℕ, quadFormSupDist f (ratPsdMatrix d k) ≤ infQuadFormSupDist f + η := by
    have hlt : infQuadFormSupDist f < infQuadFormSupDist f + η := lt_add_of_pos_right _ hη
    rw [infQuadFormSupDist_def] at hlt
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨k, hk.le⟩
  have hproj_score : quadFormSupDist f (psdMatrixProject f η) ≤ ε + η := by
    have hcond : 0 < η ∧ ∃ k : ℕ, quadFormSupDist f (ratPsdMatrix d k) ≤ infQuadFormSupDist f + η :=
      ⟨hη, hex⟩
    rw [psdMatrixProject_def, psdMatrixProjectIdx_def]
    simp only [hη, hcond, ite_true]
    exact (Nat.find_spec hex).trans (by linarith)
  have hq_sub : quadForm (psdMatrixProject f η - S) u =
      quadForm (psdMatrixProject f η) u - quadForm S u := by
    simp [quadForm_def, map_sub, inner_sub_right]
  rw [hq_sub]
  have h1 := hdense_sup (psdMatrixProject f η) u hu
  have h2 := happrox u hu
  calc |quadForm (psdMatrixProject f η) u - quadForm S u|
      = |(quadForm (psdMatrixProject f η) u - f u) + (f u - quadForm S u)| := by ring_nf
    _ ≤ |quadForm (psdMatrixProject f η) u - f u| + |f u - quadForm S u| := abs_add_le _ _
    _ ≤ (ε + η) + ε := add_le_add (h1.trans hproj_score) h2
    _ = 2 * ε + η := by ring

end Papers.arxiv_2402_08288
