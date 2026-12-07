module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Monte Carlo Zero-Order Gradient Estimators

Integral identities, unbiasedness of central-difference and forward-difference Monte Carlo
zero-order gradient estimators for anisotropic Gaussian smoothing, and exact expectation bias
identities for the unscaled forward-difference factor.

## Main declarations

* `Papers.arxiv_2411_11747.gaussianWeight_inv_mul_const_smul_id`,
  `Papers.arxiv_2411_11747.gaussianWeight_inv_mul_add_eq_neg_sub`: reflection and odd-moment
  Gaussian integral identities.
* `Papers.arxiv_2411_11747.zeroOrderCentralDiff`,
  `Papers.arxiv_2411_11747.zeroOrderForwardDiff`,
  `Papers.arxiv_2411_11747.paperForwardDiff`,
  `Papers.arxiv_2411_11747.mcZeroOrderGrad`,
  `Papers.arxiv_2411_11747.mcZeroOrderGradStdNormal`: single-sample difference factors and
  `N`-sample Monte Carlo zero-order gradient estimators.
* `Papers.arxiv_2411_11747.integral_zeroOrderCentralDiff_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_zeroOrderForwardDiff_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_zeroOrderCentralDiff_stdGaussian_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_zeroOrderForwardDiff_stdGaussian_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_mcZeroOrderGrad_central_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_mcZeroOrderGrad_forward_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_mcZeroOrderGradStdNormal_central_eq_gradient`,
  `Papers.arxiv_2411_11747.integral_mcZeroOrderGradStdNormal_forward_eq_gradient`: single-sample
  and `N`-sample unbiasedness under both the Gaussian weight measure and standard normal sampling.
* `Papers.arxiv_2411_11747.integral_paperForwardDiff_eq_quarter_gradient`,
  `Papers.arxiv_2411_11747.integral_paperForwardDiff_stdGaussian_eq_half_gradient`,
  `Papers.arxiv_2411_11747.paperForwardDiff_bias_counterexample`: exact expectation bias
  identities and explicit counterexample for the unscaled forward-difference factor.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 6:

* Odd-moment and reflection integral identities: `gaussianWeight_inv_mul_const_smul_id`,
  `gaussianWeight_inv_mul_add_eq_neg_sub`.
* Central- and forward-difference Monte Carlo zero-order estimators and unbiasedness
  (Eq. (30), `main.tex:695`): `zeroOrderCentralDiff`, `zeroOrderForwardDiff`,
  `mcZeroOrderGrad`, `mcZeroOrderGradStdNormal`, and the single-sample and `N`-sample unbiasedness
  theorems.

## Formalization Notes

* Forward-difference scaling factor: the preprint states `(f (x + S u) - f x) / 2` for the
  forward-difference factor, which integrates to `(1 / 4) • ∇ f_S x` under `gaussianWeightMeasure`
  and `(1 / 2) • ∇ f_{√2 • S} x` under unrescaled `stdGaussian`
  (`integral_paperForwardDiff_eq_quarter_gradient`,
  `integral_paperForwardDiff_stdGaussian_eq_half_gradient`,
  `paperForwardDiff_bias_counterexample`). Multiplying by `2` in `zeroOrderForwardDiff` (and
  rescaling standard normal draws by `(√2)⁻¹`) restores exact unbiasedness.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

/-! ### Monte Carlo Integral Identities and Zero-Order Estimators -/

section MonteCarloEstimators

variable {d : ℕ}

/-- First vector moment weighted by `f x * exp (-‖u‖ ^ 2)` vanishes after applying `S⁻¹`. -/
theorem gaussianWeight_inv_mul_const_smul_id (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    S⁻¹.toEuclideanLin
        (∫ u : EuclideanSpace ℝ (Fin d), (f x * Real.exp (-‖u‖ ^ 2)) • u) = 0 := by
  have hrew : (fun u : EuclideanSpace ℝ (Fin d) ↦ (f x * Real.exp (-‖u‖ ^ 2)) • u) =
      fun u ↦ f x • (Real.exp (-‖u‖ ^ 2) • u) := funext fun u ↦ (smul_smul _ _ _).symm
  rw [hrew, integral_smul, gaussianWeight_integral_smul_id, smul_zero, map_zero]

/-- Reflection identity for the Gaussian-weighted first moment around `x` along `S`:
integrating `(f (x + S u) * exp (-‖u‖ ^ 2)) • u` is the negative of integrating
`(f (x - S u) * exp (-‖u‖ ^ 2)) • u`. -/
theorem gaussianWeight_integral_add_smul_id_eq_neg_sub (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ u : EuclideanSpace ℝ (Fin d),
        (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) =
      -∫ u : EuclideanSpace ℝ (Fin d),
        (f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u := by
  have hsymm := gaussianWeight_integral_neg (d := d)
    (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x - S.toEuclideanLin u) • u)
  have hL : (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • (f (x - S.toEuclideanLin (-u)) • (-u))) =
      fun u ↦ -((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) := by
    ext u
    rw [map_neg, sub_neg_eq_add, smul_neg, smul_neg, smul_smul, mul_comm]
  have hR : (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • (f (x - S.toEuclideanLin u) • u)) =
      fun u ↦ (f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u := by
    ext u
    rw [smul_smul, mul_comm]
  rw [hL, hR, integral_neg] at hsymm
  exact neg_eq_iff_eq_neg.1 hsymm

/-- Reflection identity after applying `S⁻¹`:
`S⁻¹ (∫ u, (f (x + S u) * exp (-‖u‖ ^ 2)) • u) = -S⁻¹ (∫ u, (f (x - S u) * exp (-‖u‖ ^ 2)) • u)`. -/
theorem gaussianWeight_inv_mul_add_eq_neg_sub (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    S⁻¹.toEuclideanLin
        (∫ u : EuclideanSpace ℝ (Fin d),
          (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) =
      -S⁻¹.toEuclideanLin
        (∫ u : EuclideanSpace ℝ (Fin d),
          (f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) := by
  rw [gaussianWeight_integral_add_smul_id_eq_neg_sub, map_neg]

/-- Central-difference scalar factor `f (x + S u) - f (x - S u)` for zero-order smoothed gradient
estimation. -/
def zeroOrderCentralDiff (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + S.toEuclideanLin u) - f (x - S.toEuclideanLin u)

/-- Definitional equation for `zeroOrderCentralDiff`. -/
theorem zeroOrderCentralDiff_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    zeroOrderCentralDiff S f x u =
      f (x + S.toEuclideanLin u) - f (x - S.toEuclideanLin u) := by rfl

/-- Central difference vanishes for the zero smoothing matrix. -/
@[simp]
theorem zeroOrderCentralDiff_zero_matrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    zeroOrderCentralDiff (0 : Matrix (Fin d) (Fin d) ℝ) f x u = 0 := by
  simp [zeroOrderCentralDiff]

/-- Forward-difference scalar factor `2 * (f (x + S u) - f x)` for unbiased zero-order smoothed
gradient estimation. -/
def zeroOrderForwardDiff (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (f (x + S.toEuclideanLin u) - f x)

/-- Definitional equation for `zeroOrderForwardDiff`. -/
theorem zeroOrderForwardDiff_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    zeroOrderForwardDiff S f x u = 2 * (f (x + S.toEuclideanLin u) - f x) := by rfl

/-- Forward difference vanishes for the zero smoothing matrix. -/
@[simp]
theorem zeroOrderForwardDiff_zero_matrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    zeroOrderForwardDiff (0 : Matrix (Fin d) (Fin d) ℝ) f x u = 0 := by
  simp [zeroOrderForwardDiff]

/-- Unscaled forward-difference factor `(f (x + S u) - f x) / 2`. -/
def paperForwardDiff (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f (x + S.toEuclideanLin u) - f x) / 2

/-- Definitional equation for `paperForwardDiff`. -/
theorem paperForwardDiff_def (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    paperForwardDiff S f x u = (f (x + S.toEuclideanLin u) - f x) / 2 := by rfl

/-- Unscaled forward difference vanishes for the zero smoothing matrix. -/
@[simp]
theorem paperForwardDiff_zero_matrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    paperForwardDiff (0 : Matrix (Fin d) (Fin d) ℝ) f x u = 0 := by
  simp [paperForwardDiff]

/-- `paperForwardDiff` equals one-quarter of `zeroOrderForwardDiff`. -/
theorem paperForwardDiff_eq_quarter_zeroOrderForwardDiff (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    paperForwardDiff S f x u = (1 / 4 : ℝ) * zeroOrderForwardDiff S f x u := by
  rw [paperForwardDiff_def, zeroOrderForwardDiff_def]
  ring

/-- `N`-sample Monte Carlo zero-order gradient estimator
`(N : ℝ)⁻¹ • ∑ n : Fin N, δ S f x (u n) • S⁻¹ (u n)`. -/
def mcZeroOrderGrad
    (δ : Matrix (Fin d) (Fin d) ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, δ S f x (u n) • S⁻¹.toEuclideanLin (u n)

/-- Definitional equation for `mcZeroOrderGrad`. -/
theorem mcZeroOrderGrad_def
    (δ : Matrix (Fin d) (Fin d) ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcZeroOrderGrad δ S f x u =
      (N : ℝ)⁻¹ • ∑ n : Fin N, δ S f x (u n) • S⁻¹.toEuclideanLin (u n) := by rfl

/-- Standard-normal rescaled `N`-sample Monte Carlo zero-order gradient estimator using
`u n = (√2)⁻¹ • z n` so that `z n ~ stdGaussian (EuclideanSpace ℝ (Fin d))` corresponds to
`u n ~ gaussianWeightMeasure d`. -/
def mcZeroOrderGradStdNormal
    (δ : Matrix (Fin d) (Fin d) ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  mcZeroOrderGrad δ S f x (fun n ↦ (Real.sqrt 2)⁻¹ • z n)

/-- Definitional equation for `mcZeroOrderGradStdNormal`. -/
theorem mcZeroOrderGradStdNormal_def
    (δ : Matrix (Fin d) (Fin d) ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcZeroOrderGradStdNormal δ S f x z =
      mcZeroOrderGrad δ S f x (fun n ↦ (Real.sqrt 2)⁻¹ • z n) := by rfl

/-- Expanded sum formula for `mcZeroOrderGradStdNormal`. -/
theorem mcZeroOrderGradStdNormal_eq_sum
    (δ : Matrix (Fin d) (Fin d) ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcZeroOrderGradStdNormal δ S f x z =
      (N : ℝ)⁻¹ • ∑ n : Fin N,
        δ S f x ((Real.sqrt 2)⁻¹ • z n) • S⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z n) := by rfl

private lemma integrable_sub_zeroOrder_of_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) volume := by
  have hneg := integrable_gaussianSmooth_zeroOrder_of_bound hf hbound (-S) x
  refine hneg.congr (.of_forall fun u ↦ ?_)
  simp [sub_eq_add_neg]

private lemma integrable_const_zeroOrder_of_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (f x * Real.exp (-‖u‖ ^ 2)) • u) volume := by
  have h0 := integrable_gaussianSmooth_zeroOrder_of_bound hf hbound
    (0 : Matrix (Fin d) (Fin d) ℝ) x
  refine h0.congr (.of_forall fun u ↦ ?_)
  simp

private lemma integrable_gaussianWeight_of_volume_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2) • g u) volume) :
    Integrable g (gaussianWeightMeasure d) := by
  have hg_vol_meas : AEStronglyMeasurable g volume := by
    have hrew : g = fun u : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (‖u‖ ^ 2) • (Real.exp (-‖u‖ ^ 2) • g u) := by
      funext u
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hrew]
    exact (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (‖u‖ ^ 2)).aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (gaussianWeightMeasure d) := by
    rw [gaussianWeightMeasure_def]
    exact hg_vol_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hnorm : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖g u‖)
      (gaussianWeightMeasure d) := by
    rw [gaussianWeightMeasure_def,
      integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hg.norm.const_mul ((Real.pi : ℝ) ^ (-(d : ℝ) / 2))).congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  exact (integrable_norm_iff hg_meas).1 hnorm

private lemma integrable_const_smul' {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {g : α → F} (hg : Integrable g μ) :
    Integrable (fun u ↦ c • g u) μ := by
  refine (integrable_norm_iff (hg.aestronglyMeasurable.const_smul c)).1 ?_
  exact (hg.norm.const_mul ‖c‖).congr (.of_forall fun u ↦ (norm_smul c (g u)).symm)

private lemma integrable_stdGaussian_of_gaussianWeight {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin d) → F}
    (hg_int : Integrable g (gaussianWeightMeasure d))
    (hg_meas : AEStronglyMeasurable g volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ g ((Real.sqrt 2)⁻¹ • z))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmap : gaussianWeightMeasure d =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt 2)⁻¹ • z) := by
    rw [gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d]
  have hwd : gaussianWeightMeasure d ≪ volume := by
    rw [gaussianWeightMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  have hae : AEStronglyMeasurable g
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt 2)⁻¹ • z)) :=
    hmap ▸ hg_meas.mono_ac hwd
  exact (integrable_map_measure hae (by fun_prop)).1 (hmap ▸ hg_int)

private lemma forwardDiff_smul_eq_sub (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      S⁻¹.toEuclideanLin.toContinuousLinearMap
    Real.exp (-‖u‖ ^ 2) • (zeroOrderForwardDiff S f x u • S⁻¹.toEuclideanLin u) =
      (2 : ℝ) • (Linv ((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) -
        Linv ((f x * Real.exp (-‖u‖ ^ 2)) • u)) := by
  intro Linv
  rw [zeroOrderForwardDiff_def, mul_sub, sub_smul, smul_sub, smul_smul, smul_smul]
  simp only [Linv, map_smul, smul_sub]
  rw [smul_smul, smul_smul]
  refine congrArg₂ (· - ·)
    (congrArg (· • S⁻¹.toEuclideanLin u) (by ring))
    (congrArg (· • S⁻¹.toEuclideanLin u) (by ring))

/-- Bochner integrability of the central-difference estimator under `gaussianWeightMeasure d`. -/
theorem integrable_zeroOrderCentralDiff_gaussianWeightMeasure
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderCentralDiff S f x u • S⁻¹.toEuclideanLin u) (gaussianWeightMeasure d) := by
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL1 := Linv.integrable_comp (integrable_gaussianSmooth_zeroOrder_of_bound hf hbound S x)
  have hL2 := Linv.integrable_comp (integrable_sub_zeroOrder_of_bound hf hbound S x)
  refine integrable_gaussianWeight_of_volume_smul ((hL1.sub hL2).congr (.of_forall fun u ↦ ?_))
  dsimp only [Pi.sub_apply]
  rw [zeroOrderCentralDiff_def, sub_smul, smul_sub, smul_smul, smul_smul,
    mul_comm (Real.exp (-‖u‖ ^ 2)), mul_comm (Real.exp (-‖u‖ ^ 2))]
  simp [Linv, map_smul]

/-- Bochner integrability of the forward-difference estimator under `gaussianWeightMeasure d`. -/
theorem integrable_zeroOrderForwardDiff_gaussianWeightMeasure
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderForwardDiff S f x u • S⁻¹.toEuclideanLin u) (gaussianWeightMeasure d) := by
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hL1 := Linv.integrable_comp (integrable_gaussianSmooth_zeroOrder_of_bound hf hbound S x)
  have hL0 := Linv.integrable_comp (integrable_const_zeroOrder_of_bound hf hbound x)
  refine integrable_gaussianWeight_of_volume_smul
    ((integrable_const_smul' (2 : ℝ) (hL1.sub hL0)).congr (.of_forall fun u ↦ ?_))
  exact (forwardDiff_smul_eq_sub S f x u).symm

/-- Bochner integrability of the rescaled central-difference estimator under `stdGaussian`. -/
theorem integrable_zeroOrderCentralDiff_stdGaussian
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderCentralDiff S f x ((Real.sqrt 2)⁻¹ • z) •
        S⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine integrable_stdGaussian_of_gaussianWeight
    (integrable_zeroOrderCentralDiff_gaussianWeightMeasure S hf hbound x) ?_
  exact (((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))).smul
    (by fun_prop)).aestronglyMeasurable

/-- Bochner integrability of the rescaled forward-difference estimator under `stdGaussian`. -/
theorem integrable_zeroOrderForwardDiff_stdGaussian
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderForwardDiff S f x ((Real.sqrt 2)⁻¹ • z) •
        S⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine integrable_stdGaussian_of_gaussianWeight
    (integrable_zeroOrderForwardDiff_gaussianWeightMeasure S hf hbound x) ?_
  exact ((((hf.comp (by fun_prop)).sub measurable_const).const_mul 2).smul
    (by fun_prop)).aestronglyMeasurable

/-- Expectation of the central-difference estimator under `gaussianWeightMeasure d` equals
`gaussianSmoothZeroOrderGrad S f x`. -/
theorem integral_zeroOrderCentralDiff_eq_zeroOrderGrad
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d),
        (zeroOrderCentralDiff S f x u) • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure d) =
      gaussianSmoothZeroOrderGrad S f x := by
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have h1 := integrable_gaussianSmooth_zeroOrder_of_bound hf hbound S x
  have h2 := integrable_sub_zeroOrder_of_bound hf hbound S x
  rw [integral_gaussianWeightMeasure]
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • (zeroOrderCentralDiff S f x u • S⁻¹.toEuclideanLin u)) =
      fun u ↦ Linv ((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) -
        Linv ((f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) := by
    funext u
    rw [zeroOrderCentralDiff_def, sub_smul, smul_sub, smul_smul, smul_smul,
      mul_comm (Real.exp (-‖u‖ ^ 2)), mul_comm (Real.exp (-‖u‖ ^ 2))]
    simp [Linv, map_smul]
  rw [hcongr, integral_sub (Linv.integrable_comp h1) (Linv.integrable_comp h2),
    Linv.integral_comp_comm h1, Linv.integral_comp_comm h2]
  have hrefl : Linv (∫ u : EuclideanSpace ℝ (Fin d),
      (f (x - S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) =
      -Linv (∫ u : EuclideanSpace ℝ (Fin d),
        (f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) := by
    change S⁻¹.toEuclideanLin _ = -S⁻¹.toEuclideanLin _
    exact neg_eq_iff_eq_neg.1 (gaussianWeight_inv_mul_add_eq_neg_sub S f x).symm
  rw [hrefl, sub_neg_eq_add, ← two_smul ℝ, smul_smul, mul_comm _ (2 : ℝ),
    gaussianSmoothZeroOrderGrad_def]
  rfl

/-- Expectation of the forward-difference estimator under `gaussianWeightMeasure d` equals
`gaussianSmoothZeroOrderGrad S f x`. -/
theorem integral_zeroOrderForwardDiff_eq_zeroOrderGrad
    (S : Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d),
        (zeroOrderForwardDiff S f x u) • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure d) =
      gaussianSmoothZeroOrderGrad S f x := by
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have h1 := integrable_gaussianSmooth_zeroOrder_of_bound hf hbound S x
  have h0 := integrable_const_zeroOrder_of_bound hf hbound x
  rw [integral_gaussianWeightMeasure]
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • (zeroOrderForwardDiff S f x u • S⁻¹.toEuclideanLin u)) =
      fun u ↦ (2 : ℝ) • (Linv ((f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) • u) -
        Linv ((f x * Real.exp (-‖u‖ ^ 2)) • u)) :=
    funext fun u ↦ forwardDiff_smul_eq_sub S f x u
  rw [hcongr, integral_smul, integral_sub (Linv.integrable_comp h1) (Linv.integrable_comp h0),
    Linv.integral_comp_comm h1, Linv.integral_comp_comm h0]
  have hconst0 : Linv (∫ u : EuclideanSpace ℝ (Fin d), (f x * Real.exp (-‖u‖ ^ 2)) • u) = 0 :=
    gaussianWeight_inv_mul_const_smul_id S f x
  rw [hconst0, sub_zero, smul_smul, mul_comm _ (2 : ℝ), gaussianSmoothZeroOrderGrad_def]
  rfl

/-- Single-sample unbiasedness of the central-difference estimator under
`gaussianWeightMeasure d`. -/
theorem integral_zeroOrderCentralDiff_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d),
        (zeroOrderCentralDiff S f x u) • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure d) =
      gradient (gaussianSmooth S f) x := by
  rw [integral_zeroOrderCentralDiff_eq_zeroOrderGrad S hf hbound x,
    gradient_gaussianSmooth_eq_zeroOrder hSsymm hSdet hf hbound x]

/-- Single-sample unbiasedness of the forward-difference estimator under
`gaussianWeightMeasure d`. -/
theorem integral_zeroOrderForwardDiff_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d),
        (zeroOrderForwardDiff S f x u) • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure d) =
      gradient (gaussianSmooth S f) x := by
  rw [integral_zeroOrderForwardDiff_eq_zeroOrderGrad S hf hbound x,
    gradient_gaussianSmooth_eq_zeroOrder hSsymm hSdet hf hbound x]

/-- Single-sample unbiasedness of the rescaled central-difference estimator under `stdGaussian`. -/
theorem integral_zeroOrderCentralDiff_stdGaussian_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        zeroOrderCentralDiff S f x ((Real.sqrt 2)⁻¹ • z) •
          S⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x := by
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderCentralDiff S f x u • S⁻¹.toEuclideanLin u) volume :=
    (((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))).smul
      (by fun_prop)).aestronglyMeasurable
  rw [← integral_gaussianWeightMeasure_eq_stdGaussian hmeas]
  exact integral_zeroOrderCentralDiff_eq_gradient hSsymm hSdet hf hbound x

/-- Single-sample unbiasedness of the rescaled forward-difference estimator under `stdGaussian`. -/
theorem integral_zeroOrderForwardDiff_stdGaussian_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        zeroOrderForwardDiff S f x ((Real.sqrt 2)⁻¹ • z) •
          S⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x := by
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      zeroOrderForwardDiff S f x u • S⁻¹.toEuclideanLin u) volume :=
    ((((hf.comp (by fun_prop)).sub measurable_const).const_mul 2).smul
      (by fun_prop)).aestronglyMeasurable
  rw [← integral_gaussianWeightMeasure_eq_stdGaussian hmeas]
  exact integral_zeroOrderForwardDiff_eq_gradient hSsymm hSdet hf hbound x

private lemma integral_pi_avg {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {g : E → F} (hg : Integrable g μ) :
    ∫ u : Fin N → E, ((N : ℝ)⁻¹ • ∑ n : Fin N, g (u n)) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ y : E, g y ∂μ := by
  let ν : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ μ
  have hterm_int : ∀ n : Fin N, Integrable (fun u : Fin N → E ↦ g (u n)) ν := fun n ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) n
    exact (integrable_map_measure (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
      hmp.aemeasurable).1 (hmp.map_eq.symm ▸ hg)
  have hterm_eq : ∀ n : Fin N, (∫ u : Fin N → E, g (u n) ∂ν) = ∫ y : E, g y ∂μ := fun n ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) n
    have hae : AEStronglyMeasurable g (ν.map (Function.eval n)) :=
      hmp.map_eq.symm ▸ hg.aestronglyMeasurable
    calc (∫ u : Fin N → E, g (u n) ∂ν)
        = ∫ u : Fin N → E, g (Function.eval n u) ∂ν := rfl
      _ = ∫ y : E, g y ∂(ν.map (Function.eval n)) :=
          (integral_map hmp.aemeasurable hae).symm
      _ = ∫ y : E, g y ∂μ := by rw [hmp.map_eq]
  rw [integral_smul, integral_finsetSum Finset.univ fun n _ ↦ hterm_int n]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ N]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]

/-- `N`-sample unbiasedness of `mcZeroOrderGrad` with `zeroOrderCentralDiff` under i.i.d. draws
from `gaussianWeightMeasure d`. -/
theorem integral_mcZeroOrderGrad_central_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ u : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGrad zeroOrderCentralDiff S f x u
          ∂(Measure.pi fun _ : Fin N ↦ gaussianWeightMeasure d) =
      gradient (gaussianSmooth S f) x := by
  have hint := integrable_zeroOrderCentralDiff_gaussianWeightMeasure S hf hbound x
  simpa [mcZeroOrderGrad_def] using
    (integral_pi_avg (gaussianWeightMeasure d) hN hint).trans
      (integral_zeroOrderCentralDiff_eq_gradient hSsymm hSdet hf hbound x)

/-- `N`-sample unbiasedness of `mcZeroOrderGrad` with `zeroOrderForwardDiff` under i.i.d. draws
from `gaussianWeightMeasure d`. -/
theorem integral_mcZeroOrderGrad_forward_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ u : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGrad zeroOrderForwardDiff S f x u
          ∂(Measure.pi fun _ : Fin N ↦ gaussianWeightMeasure d) =
      gradient (gaussianSmooth S f) x := by
  have hint := integrable_zeroOrderForwardDiff_gaussianWeightMeasure S hf hbound x
  simpa [mcZeroOrderGrad_def] using
    (integral_pi_avg (gaussianWeightMeasure d) hN hint).trans
      (integral_zeroOrderForwardDiff_eq_gradient hSsymm hSdet hf hbound x)

/-- `N`-sample unbiasedness of `mcZeroOrderGradStdNormal` with `zeroOrderCentralDiff` under i.i.d.
draws from `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integral_mcZeroOrderGradStdNormal_central_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ z : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGradStdNormal zeroOrderCentralDiff S f x z
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x := by
  have hint := integrable_zeroOrderCentralDiff_stdGaussian S hf hbound x
  simpa [mcZeroOrderGradStdNormal_eq_sum] using
    (integral_pi_avg (stdGaussian (EuclideanSpace ℝ (Fin d))) hN hint).trans
      (integral_zeroOrderCentralDiff_stdGaussian_eq_gradient hSsymm hSdet hf hbound x)

/-- `N`-sample unbiasedness of `mcZeroOrderGradStdNormal` with `zeroOrderForwardDiff` under i.i.d.
draws from `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integral_mcZeroOrderGradStdNormal_forward_eq_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ z : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGradStdNormal zeroOrderForwardDiff S f x z
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x := by
  have hint := integrable_zeroOrderForwardDiff_stdGaussian S hf hbound x
  simpa [mcZeroOrderGradStdNormal_eq_sum] using
    (integral_pi_avg (stdGaussian (EuclideanSpace ℝ (Fin d))) hN hint).trans
      (integral_zeroOrderForwardDiff_stdGaussian_eq_gradient hSsymm hSdet hf hbound x)

private lemma quadratic_growth_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (v : EuclideanSpace ℝ (Fin d)) :
    |f v| ≤ |f 0| + ‖gradf 0‖ * ‖v‖ + (L / 2) * ‖v‖ ^ 2 := by
  have hsand := hf.abs_sub_sub_inner_le 0 v
  rw [sub_zero] at hsand
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0),
    abs_sub_abs_le_abs_sub (f v - f 0) ⟪gradf 0, v⟫, abs_real_inner_le_norm (gradf 0) v]

/-- `N`-sample unbiasedness of `mcZeroOrderGradStdNormal` with `zeroOrderCentralDiff` for
`L`-smooth objectives. -/
theorem integral_mcZeroOrderGradStdNormal_central_eq_gradient_of_hasLipschitzGrad
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ z : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGradStdNormal zeroOrderCentralDiff S f x z
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x :=
  integral_mcZeroOrderGradStdNormal_central_eq_gradient hSsymm hSdet hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad hf) x hN

/-- `N`-sample unbiasedness of `mcZeroOrderGradStdNormal` with `zeroOrderForwardDiff` for
`L`-smooth objectives. -/
theorem integral_mcZeroOrderGradStdNormal_forward_eq_gradient_of_hasLipschitzGrad
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ z : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGradStdNormal zeroOrderForwardDiff S f x z
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      gradient (gaussianSmooth S f) x :=
  integral_mcZeroOrderGradStdNormal_forward_eq_gradient hSsymm hSdet hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad hf) x hN

/-- Exact bias identity under `gaussianWeightMeasure d` for the unscaled forward-difference factor
`paperForwardDiff S f x u = (f (x + S u) - f x) / 2`: its expectation equals
`(1 / 4 : ℝ) • gradient (gaussianSmooth S f) x`. -/
theorem integral_paperForwardDiff_eq_quarter_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d),
        paperForwardDiff S f x u • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure d) =
      (1 / 4 : ℝ) • gradient (gaussianSmooth S f) x := by
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
      paperForwardDiff S f x u • S⁻¹.toEuclideanLin u) =
      fun u ↦ (1 / 4 : ℝ) • (zeroOrderForwardDiff S f x u • S⁻¹.toEuclideanLin u) := by
    ext u
    rw [paperForwardDiff_eq_quarter_zeroOrderForwardDiff, smul_smul]
  rw [hcongr, integral_smul, integral_zeroOrderForwardDiff_eq_gradient hSsymm hSdet hf hbound x]

/-- Exact bias identity under `stdGaussian` for the unscaled forward-difference factor
`paperForwardDiff S f x z`: its expectation equals
`(1 / 2 : ℝ) • gradient (gaussianSmooth (Real.sqrt 2 • S) f) x`. -/
theorem integral_paperForwardDiff_stdGaussian_eq_half_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        paperForwardDiff S f x z • S⁻¹.toEuclideanLin z
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (1 / 2 : ℝ) • gradient (gaussianSmooth (Real.sqrt 2 • S) f) x := by
  let S' : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 2 • S
  have hS'symm : S'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hSsymm.eq]
  have hS'det : S'.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (Real.sqrt_ne_zero'.mpr zero_lt_two)) hSdet
  have hS'inv : S'⁻¹ = (Real.sqrt 2)⁻¹ • S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)]
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦
    (1 / 2 : ℝ) • (zeroOrderForwardDiff S' f x u • S'⁻¹.toEuclideanLin u)
  have hg_meas : AEStronglyMeasurable g volume :=
    (((((hf.comp (by fun_prop)).sub measurable_const).const_mul 2).smul
      (by fun_prop)).const_smul (1 / 2 : ℝ)).aestronglyMeasurable
  have hbridge := integral_gaussianWeightMeasure_eq_stdGaussian hg_meas
  have hL : ∫ u : EuclideanSpace ℝ (Fin d), g u ∂(gaussianWeightMeasure d) =
      (1 / 2 : ℝ) • gradient (gaussianSmooth S' f) x := by
    dsimp only [g]
    rw [integral_smul, integral_zeroOrderForwardDiff_eq_gradient hS'symm hS'det hf hbound x]
  have hR : (fun z : EuclideanSpace ℝ (Fin d) ↦ g ((Real.sqrt 2)⁻¹ • z)) =
      fun z ↦ paperForwardDiff S f x z • S⁻¹.toEuclideanLin z := by
    funext z
    dsimp only [g]
    have hS'u : S'.toEuclideanLin ((Real.sqrt 2)⁻¹ • z) = S.toEuclideanLin z := by
      rw [map_smul Matrix.toEuclideanLin (Real.sqrt 2) S, LinearMap.smul_apply, map_smul,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), one_smul]
    have hS'invu : S'⁻¹.toEuclideanLin ((Real.sqrt 2)⁻¹ • z) =
        (1 / 2 : ℝ) • S⁻¹.toEuclideanLin z := by
      rw [hS'inv, map_smul Matrix.toEuclideanLin (Real.sqrt 2)⁻¹ S⁻¹, LinearMap.smul_apply,
        map_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
    rw [zeroOrderForwardDiff_def, hS'u, hS'invu, paperForwardDiff_def, smul_smul, smul_smul]
    refine congrArg (· • S⁻¹.toEuclideanLin z) ?_
    ring
  rw [hL, hR] at hbridge
  exact hbridge.symm

/-- `N`-sample expectation bias of `mcZeroOrderGrad paperForwardDiff` under
`gaussianWeightMeasure d`. -/
theorem integral_mcZeroOrderGrad_paperForward_eq_quarter_gradient
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hSdet : S.det ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N) :
    ∫ u : Fin N → EuclideanSpace ℝ (Fin d),
        mcZeroOrderGrad paperForwardDiff S f x u
          ∂(Measure.pi fun _ : Fin N ↦ gaussianWeightMeasure d) =
      (1 / 4 : ℝ) • gradient (gaussianSmooth S f) x := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      paperForwardDiff S f x u • S⁻¹.toEuclideanLin u) (gaussianWeightMeasure d) := by
    refine (integrable_const_smul' (1 / 4 : ℝ)
      (integrable_zeroOrderForwardDiff_gaussianWeightMeasure S hf hbound x)).congr
      (.of_forall fun u ↦ ?_)
    dsimp only
    rw [paperForwardDiff_eq_quarter_zeroOrderForwardDiff, smul_smul]
  simpa [mcZeroOrderGrad_def] using
    (integral_pi_avg (gaussianWeightMeasure d) hN hint).trans
      (integral_paperForwardDiff_eq_quarter_gradient hSsymm hSdet hf hbound x)

/-- Concrete bias counterexample on `d = 1` with `S = 1` and `f x = x 0` showing that the
unscaled forward-difference estimator `paperForwardDiff` does not integrate to
`gradient (gaussianSmooth 1 f) 0` under `gaussianWeightMeasure 1`. -/
theorem paperForwardDiff_bias_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    S.IsSymm ∧ S.det ≠ 0 ∧ LipschitzWith 1 f ∧
      (∫ u : EuclideanSpace ℝ (Fin 1),
          paperForwardDiff S f 0 u • S⁻¹.toEuclideanLin u ∂(gaussianWeightMeasure 1)) ≠
        gradient (gaussianSmooth S f) 0 := by
  intro S f
  have hSsymm : S.IsSymm := Matrix.isSymm_one
  have hSdet : S.det ≠ 0 := by simp [S]
  have hflip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [f, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
  have hf_meas : Measurable f := hflip.continuous.measurable
  have hbound : ∀ v : EuclideanSpace ℝ (Fin 1), |f v| ≤ 0 + 1 * ‖v‖ + 0 * ‖v‖ ^ 2 := by
    intro v
    simpa [f, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hsmooth_eq : gaussianSmooth S f = f := by
    ext x
    rw [gaussianSmooth_def]
    have hadd : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) =
        fun u ↦ x 0 * Real.exp (-‖u‖ ^ 2) + u 0 * Real.exp (-‖u‖ ^ 2) := by
      ext u
      simp [f, S]
      ring
    have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
        x 0 * Real.exp (-‖u‖ ^ 2)) volume := by
      have h1 := integrable_mul_exp_neg_norm_sq_of_gaussianWeight
        (integrable_const (x 0) (μ := gaussianWeightMeasure 1))
      simpa using h1
    have hint2 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
        u 0 * Real.exp (-‖u‖ ^ 2)) volume := by
      have hu : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) 0) u * Real.exp (-‖u‖ ^ 2)) volume := by
        refine (integrable_mul_exp_neg_norm_sq_of_gaussianWeight
          ((integrable_const (1 : ℝ)).add
            (integrable_norm_sq_gaussianWeightMeasure 1))).mono' (by fun_prop)
          (.of_forall fun u ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
        change |u 0| * Real.exp (-‖u‖ ^ 2) ≤ (1 + ‖u‖ ^ 2) * Real.exp (-‖u‖ ^ 2)
        nlinarith [sq_nonneg (‖u‖ - 1), Real.exp_pos (-‖u‖ ^ 2)]
      simpa using hu
    have hodd : ∫ u : EuclideanSpace ℝ (Fin 1), u 0 * Real.exp (-‖u‖ ^ 2) = 0 := by
      have hsymm := gaussianWeight_integral_mul_neg (d := 1)
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
      simp only [PiLp.neg_apply, neg_mul, integral_neg] at hsymm
      linarith
    rw [hadd, integral_add hint1 hint2, integral_const_mul, gaussianWeight_integral 1, hodd,
      add_zero, ← mul_assoc, mul_comm _ (x 0), mul_assoc, ← Real.rpow_add Real.pi_pos]
    norm_num [f]
  have hgrad : gradient (gaussianSmooth S f) 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [hsmooth_eq]
    have hd : HasFDerivAt f (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient
  refine ⟨hSsymm, hSdet, hflip, ?_⟩
  rw [integral_paperForwardDiff_eq_quarter_gradient hSsymm hSdet hf_meas hbound 0, hgrad]
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp at h0

end MonteCarloEstimators

end Papers.arxiv_2411_11747

end
