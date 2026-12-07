module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v2), https://arxiv.org/abs/2405.15415v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_15415.Covariance

import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Independence.Map

/-!
# Synthetic Mean Estimation and Linear Regression

This module formalizes the synthetic Gaussian data-generating model, scalar mean estimation, and
reduced-feature linear regression from Section VI of Sifaou and Simeone, *Semi-Supervised Learning
via Cross-Prediction-Powered Inference for Wireless Systems* (`arXiv:2405.15415v2`), in Lean under
standard Lean axioms.

## Main declarations

* `meanLoss`, `meanLoss_glm`, `meanLoss_convexOn`, `meanLoss_strictConvexOn`,
  `ermLoss_meanLoss_convexOn`, `ermLoss_meanLoss_strictConvexOn`,
  `tunedCppiLoss_meanLoss_convexOn`, `tunedCppiLoss_meanLoss_strictConvexOn`,
  `isErmMinimizer_meanLoss_iff`: scalar squared-error loss, generalized linear convexity, and
  empirical mean minimizer characterization.
* `linRegLoss`, `linRegLoss_glm`, `linRegLoss_convexOn`, `ermLoss_linRegLoss_convexOn`,
  `tunedCppiLoss_linRegLoss_convexOn`: linear regression squared-error loss and GLM convexity.
* `syntheticBeta`, `syntheticNoiseVar`, `syntheticDataLaw`,
  `isProbabilityMeasure_syntheticDataLaw`, `hasLaw_fst_syntheticDataLaw`,
  `map_fst_syntheticDataLaw`, `memLp_snd_syntheticDataLaw`, `integrable_snd_syntheticDataLaw`,
  `integral_snd_syntheticDataLaw`, `variance_snd_syntheticDataLaw`,
  `variance_snd_syntheticDataLaw_dim_two`, `indepFun_syntheticDataLaw_of_R_eq_zero`,
  `lambdaOptMean_syntheticDataLaw_of_R_eq_zero`, `syntheticDataLaw_eq_map_of_R_eq_one`,
  `ae_eq_syntheticDataLaw_of_R_eq_one`: Gaussian synthetic joint law, moments, independence at
  `R = 0` (with optimal tuning `lambdaOptMean = 0`), and almost-sure determinism at `R = 1`.
* `populationLoss_meanLoss_eq_variance_add_sq`, `isPopulationMinimizer_meanLoss_iff_eq_integral`,
  `isMinOn_populationLoss_meanLoss_iff`, `isPopulationMinimizer_meanLoss_iff`: bias–variance
  decomposition and unique population mean minimizer $\theta^\star = \mu$.
* `redFeatures`, `populationLoss_linReg_red_eq`, `isMinOn_populationLoss_linReg_red_iff`,
  `isPopulationMinimizer_linReg_red_iff`, `synthetic_mean_witness`, `synthetic_linReg_witness`:
  reduced-feature projection $X_{\mathrm{red}} = [X_1, X_2]^T$, exact population risk formula,
  unique population minimizer $\theta^\star = [\beta_1, \beta_2]^T$, and concrete witnesses.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v2`):

* Section VI (`\label{synthetic}`, `\eqref{data_gen_model}`): `meanLoss`, `linRegLoss`,
  `syntheticBeta`, `syntheticNoiseVar`, `syntheticDataLaw`,
  `isProbabilityMeasure_syntheticDataLaw`, `hasLaw_fst_syntheticDataLaw`,
  `integral_snd_syntheticDataLaw`, `variance_snd_syntheticDataLaw`,
  `variance_snd_syntheticDataLaw_dim_two`, `indepFun_syntheticDataLaw_of_R_eq_zero`,
  `lambdaOptMean_syntheticDataLaw_of_R_eq_zero`, `ae_eq_syntheticDataLaw_of_R_eq_one`.
* Section VI-A: `populationLoss_meanLoss_eq_variance_add_sq`,
  `isErmMinimizer_meanLoss_iff`, `isMinOn_populationLoss_meanLoss_iff`,
  `isPopulationMinimizer_meanLoss_iff`, `synthetic_mean_witness`.
* Section VI-B (`\label{LR_est}`, eq. (40), line 972): `redFeatures`,
  `populationLoss_linReg_red_eq`, `isMinOn_populationLoss_linReg_red_iff`,
  `isPopulationMinimizer_linReg_red_iff`, `synthetic_linReg_witness`.

## Formalization notes

None (note that in eq. (39), $\beta = \frac{R\sigma}{\sqrt{2}}[1,\dots,1]^T \in \mathbb{R}^d$ yields
$\mathrm{Var}(Y) = \sigma^2$ at $d = 2$ and $\mathrm{Var}(Y) = \sigma^2(1 + R^2/2)$ at $d = 3$).
-/

public section

namespace Papers.arxiv_2405_15415

open scoped InnerProductSpace Matrix NNReal
open MeasureTheory ProbabilityTheory Set Finset WithLp

/-! ### Private Convexity Helpers -/

section Helpers

private lemma strictConvexOn_sq_univ : StrictConvexOn ℝ Set.univ (fun θ : ℝ ↦ θ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have h1 : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have h2 : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a - a ^ 2) * x ^ 2 + (b - b ^ 2) * y ^ 2 - 2 * a * b * x * y := by ring
      _ = a * b * (x - y) ^ 2 := by rw [h1, h2]; ring
  dsimp only; simp only [smul_eq_mul]; linarith

private lemma convexOn_sq_univ : ConvexOn ℝ Set.univ (fun θ : ℝ ↦ θ ^ 2) :=
  strictConvexOn_sq_univ.convexOn

private lemma convexOn_inner_sq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ ⟪x, θ⟫_ℝ ^ 2) :=
  convexOn_sq_univ.comp_linearMap (innerSL ℝ x).toLinearMap

end Helpers

/-! ### Squared-Error Losses and Convexity -/

section Losses

/-- Squared-error loss $\ell_\theta(x, y) = (y - \theta)^2$ for scalar mean estimation. -/
def meanLoss {𝒳 : Type*} (θ : ℝ) (_x : 𝒳) (y : ℝ) : ℝ := (y - θ) ^ 2

/-- Function-level expansion of `meanLoss`. -/
lemma meanLoss_def {𝒳 : Type*} :
    (meanLoss : ℝ → 𝒳 → ℝ → ℝ) = fun θ _x y ↦ (y - θ) ^ 2 := by rfl

/-- Pointwise evaluation formula for `meanLoss`. -/
@[simp, grind =] lemma meanLoss_apply {𝒳 : Type*} (θ : ℝ) (x : 𝒳) (y : ℝ) :
    meanLoss θ x y = (y - θ) ^ 2 := by rfl

/-- Generalized linear decomposition of `meanLoss` into a quadratic term in `θ`, a `y`-linear
term in `θ`, and a `θ`-independent term. -/
lemma meanLoss_glm {𝒳 : Type*} (θ : ℝ) (x : 𝒳) (y : ℝ) :
    meanLoss θ x y = θ ^ 2 + ((-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) θ + y ^ 2 := by
  simp only [meanLoss_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring

/-- Pointwise convexity of `meanLoss` in `θ`. -/
theorem meanLoss_convexOn {𝒳 : Type*} (x : 𝒳) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ meanLoss θ x y) := by
  have hEq : (fun θ ↦ meanLoss θ x y) =
      fun θ ↦ θ ^ 2 + (((-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) θ + y ^ 2) := by
    ext θ; rw [meanLoss_glm]; ring
  rw [hEq]
  exact convexOn_sq_univ.add
    ((((-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn convex_univ).add_const (y ^ 2))

/-- Pointwise strict convexity of `meanLoss` in `θ`. -/
theorem meanLoss_strictConvexOn {𝒳 : Type*} (x : 𝒳) (y : ℝ) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ meanLoss θ x y) := by
  have hEq : (fun θ ↦ meanLoss θ x y) =
      fun θ ↦ θ ^ 2 + (((-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) θ + y ^ 2) := by
    ext θ; rw [meanLoss_glm]; ring
  rw [hEq]
  exact strictConvexOn_sq_univ.add_convexOn
    ((((-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn convex_univ).add_const (y ^ 2))

/-- Convexity of `ermLoss` for scalar mean estimation. -/
theorem ermLoss_meanLoss_convexOn {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (ermLoss meanLoss X Y) :=
  ermLoss_convexOn meanLoss_convexOn X Y

/-- Strict convexity of `ermLoss` for scalar mean estimation when `0 < n`. -/
theorem ermLoss_meanLoss_strictConvexOn {𝒳 : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (ermLoss meanLoss X Y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [ermLoss_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin n, meanLoss (a * θ₁ + b * θ₂) (X i) (Y i) <
      ∑ i : Fin n, (a * meanLoss θ₁ (X i) (Y i) + b * meanLoss θ₂ (X i) (Y i)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    · exact (meanLoss_convexOn (X i) (Y i)).2 (mem_univ θ₁) (mem_univ θ₂) ha.le hb.le hab
    · exact (meanLoss_strictConvexOn (X ⟨0, hn⟩) (Y ⟨0, hn⟩)).2
        (mem_univ θ₁) (mem_univ θ₂) hne ha hb hab
  have hmul := mul_lt_mul_of_pos_left hsum hn_pos
  simpa only [Finset.mul_sum, mul_add, mul_left_comm] using hmul

/-- Convexity of `tunedCppiLoss` for scalar mean estimation when `lam ∈ [0, 1]`. -/
theorem tunedCppiLoss_meanLoss_convexOn {𝒳 : Type*} {n N K : ℕ} (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (Xtilde : Fin N → 𝒳) (fold : Fin n → Fin K) (f : Fin K → 𝒳 → ℝ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedCppiLoss meanLoss X Y Xtilde fold f lam) :=
  tunedCppiLoss_convexOn_of_glm (fun _ ↦ convexOn_sq_univ)
    (fun _ y ↦ (-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ y ↦ y ^ 2)
    meanLoss_glm X Y Xtilde fold f hlam

/-- Strict convexity of `tunedCppiLoss` for scalar mean estimation when `0 < n`, `0 < N`,
`0 < K`, and `lam ∈ (0, 1)`. -/
theorem tunedCppiLoss_meanLoss_strictConvexOn {𝒳 : Type*} {n N K : ℕ} (hn : 0 < n)
    (hN : 0 < N) (hK : 0 < K) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (Xtilde : Fin N → 𝒳)
    (fold : Fin n → Fin K) (f : Fin K → 𝒳 → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (tunedCppiLoss meanLoss X Y Xtilde fold f lam) :=
  tunedCppiLoss_strictConvexOn_of_glm hn hN hK (fun _ ↦ strictConvexOn_sq_univ)
    (fun _ y ↦ (-2 * y) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ y ↦ y ^ 2)
    meanLoss_glm X Y Xtilde fold f hlam

/-- For `0 < n`, the empirical risk `ermLoss meanLoss X Y` is uniquely minimized by the sample
mean $n^{-1} \sum_{i=1}^n Y_i$. -/
theorem isErmMinimizer_meanLoss_iff {𝒳 : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (θ : ℝ) :
    IsErmMinimizer meanLoss X Y θ ↔ θ = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set ybar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Y i
  have hDecomp : ∀ t : ℝ, ermLoss meanLoss X Y t = ermLoss meanLoss X Y ybar + (ybar - t) ^ 2 :=
    fun t ↦ by
      have hSumY : ∑ i : Fin n, (Y i - ybar) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp [ybar]; field_simp [hn0]; ring
      have hStep : ∑ i : Fin n, (Y i - t) ^ 2 =
          ∑ i : Fin n, (Y i - ybar) ^ 2 + 2 * (ybar - t) * ∑ i : Fin n, (Y i - ybar) +
            (n : ℝ) * (ybar - t) ^ 2 := by
        calc ∑ i : Fin n, (Y i - t) ^ 2
            = ∑ i : Fin n, ((Y i - ybar) ^ 2 + 2 * (ybar - t) * (Y i - ybar) +
                (ybar - t) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin n, (Y i - ybar) ^ 2 + 2 * (ybar - t) * ∑ i : Fin n, (Y i - ybar) +
                (n : ℝ) * (ybar - t) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [ermLoss_apply, meanLoss_apply]
      rw [hStep, hSumY, mul_zero, add_zero, mul_add, inv_mul_cancel_left₀ hn0]
  rw [isErmMinimizer_iff]
  constructor
  · intro hmin
    have hle := hmin ybar
    rw [hDecomp θ] at hle
    have hsq : (ybar - θ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl θ'
    rw [hDecomp θ']
    linarith [sq_nonneg (ybar - θ')]

/-- Squared-error loss $\ell_\theta(x, y) = (y - \langle x, \theta \rangle)^2$ for linear
regression on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linRegLoss {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  (y - ⟪x, θ⟫_ℝ) ^ 2

/-- Function-level expansion of `linRegLoss`. -/
lemma linRegLoss_def {d : ℕ} :
    (linRegLoss (d := d)) = fun θ x y ↦ (y - ⟪x, θ⟫_ℝ) ^ 2 := by rfl

/-- Pointwise evaluation formula for `linRegLoss`. -/
@[simp, grind =] lemma linRegLoss_apply {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    linRegLoss θ x y = (y - ⟪x, θ⟫_ℝ) ^ 2 := by rfl

/-- Generalized linear decomposition of `linRegLoss`. -/
lemma linRegLoss_glm {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    linRegLoss θ x y = ⟪x, θ⟫_ℝ ^ 2 + ((-2 * y) • (innerSL ℝ x).toLinearMap) θ + y ^ 2 := by
  simp only [linRegLoss_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul]; ring

/-- Pointwise convexity of `linRegLoss` in `θ`. -/
theorem linRegLoss_convexOn {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ linRegLoss θ x y) := by
  have hEq : (fun θ ↦ linRegLoss θ x y) =
      fun θ ↦ ⟪x, θ⟫_ℝ ^ 2 + (((-2 * y) • (innerSL ℝ x).toLinearMap) θ + y ^ 2) := by
    ext θ; rw [linRegLoss_glm]; ring
  rw [hEq]
  exact (convexOn_inner_sq_univ x).add
    ((((-2 * y) • (innerSL ℝ x).toLinearMap).convexOn convex_univ).add_const (y ^ 2))

/-- Convexity of `ermLoss` for linear regression. -/
theorem ermLoss_linRegLoss_convexOn {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : ConvexOn ℝ Set.univ (ermLoss linRegLoss X Y) :=
  ermLoss_convexOn linRegLoss_convexOn X Y

/-- Convexity of `tunedCppiLoss` for linear regression when `lam ∈ [0, 1]`. -/
theorem tunedCppiLoss_linRegLoss_convexOn {d n N K : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (Xtilde : Fin N → EuclideanSpace ℝ (Fin d)) (fold : Fin n → Fin K)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (tunedCppiLoss linRegLoss X Y Xtilde fold f lam) :=
  tunedCppiLoss_convexOn_of_glm (fun x ↦ convexOn_inner_sq_univ x)
    (fun x y ↦ (-2 * y) • (innerSL ℝ x).toLinearMap) (fun _ y ↦ y ^ 2)
    linRegLoss_glm X Y Xtilde fold f hlam

end Losses

/-! ### Synthetic Gaussian Data-Generating Model -/

section SyntheticModel

/-- True regression vector $\beta = \frac{R \sigma}{\sqrt{2}} [1, \dots, 1]^T \in \mathbb{R}^d$
in the synthetic Gaussian data-generating model. -/
noncomputable def syntheticBeta (d : ℕ) (σ R : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (R * σ / √2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional expansion of `syntheticBeta`. -/
lemma syntheticBeta_def (d : ℕ) (σ R : ℝ) :
    syntheticBeta d σ R = (R * σ / √2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by rfl

/-- Coordinatewise formula for `syntheticBeta`. -/
@[simp, grind =] lemma syntheticBeta_apply (d : ℕ) (σ R : ℝ) (i : Fin d) :
    syntheticBeta d σ R i = R * σ / √2 := by
  rw [syntheticBeta_def]; simp

/-- At `R = 0`, `syntheticBeta d σ 0` vanishes. -/
@[simp] lemma syntheticBeta_zero (d : ℕ) (σ : ℝ) : syntheticBeta d σ 0 = 0 := by
  rw [syntheticBeta_def]; simp

/-- Noise variance $\sigma^2 (1 - R^2)$ as an `NNReal` (totalized via `.toNNReal` outside
$|R| \le 1$; intended-domain theorems carry `R ∈ Set.Icc (0 : ℝ) 1`). -/
noncomputable def syntheticNoiseVar (σ R : ℝ) : NNReal := (σ ^ 2 * (1 - R ^ 2)).toNNReal

/-- Definitional expansion of `syntheticNoiseVar`. -/
lemma syntheticNoiseVar_def (σ R : ℝ) :
    syntheticNoiseVar σ R = (σ ^ 2 * (1 - R ^ 2)).toNNReal := by rfl

/-- Real coercion of `syntheticNoiseVar` for `R ∈ [0, 1]`. -/
lemma coe_syntheticNoiseVar {σ R : ℝ} (hR : R ∈ Set.Icc (0 : ℝ) 1) :
    (syntheticNoiseVar σ R : ℝ) = σ ^ 2 * (1 - R ^ 2) := by
  rw [syntheticNoiseVar_def]
  exact Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (by nlinarith [hR.1, hR.2])))

/-- At `R = 1`, the additive noise variance `syntheticNoiseVar σ 1` vanishes. -/
@[simp] lemma syntheticNoiseVar_one (σ : ℝ) : syntheticNoiseVar σ 1 = 0 := by
  rw [syntheticNoiseVar_def]; simp

/-- Joint law of $(X, Y)$ under $Y = \mu + X^T \beta + z$ with $X \sim \mathcal{N}(0, I_d)$ and
$z \sim \mathcal{N}(0, \sigma^2(1 - R^2))$ independent of $X$. -/
noncomputable def syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).prod
    (gaussianReal 0 (syntheticNoiseVar σ R))).map
    (fun p ↦ (p.1, μ + ⟪p.1, syntheticBeta d σ R⟫_ℝ + p.2))

/-- Definitional expansion of `syntheticDataLaw`. -/
lemma syntheticDataLaw_def (d : ℕ) (μ σ R : ℝ) :
    syntheticDataLaw d μ σ R =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).prod
        (gaussianReal 0 (syntheticNoiseVar σ R))).map
        (fun p ↦ (p.1, μ + ⟪p.1, syntheticBeta d σ R⟫_ℝ + p.2)) := by rfl

private lemma measurable_syntheticMap (d : ℕ) (μ σ R : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (p.1, μ + ⟪p.1, syntheticBeta d σ R⟫_ℝ + p.2)) := by fun_prop

/-- `syntheticDataLaw` is a probability measure. -/
instance isProbabilityMeasure_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    IsProbabilityMeasure (syntheticDataLaw d μ σ R) := by
  rw [syntheticDataLaw_def]; infer_instance

/-- Under `syntheticDataLaw`, `Prod.fst` has standard multivariate Gaussian law
`multivariateGaussian 0 1`. -/
theorem hasLaw_fst_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    HasLaw Prod.fst (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)
      (syntheticDataLaw d μ σ R) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    rw [syntheticDataLaw_def, Measure.map_map measurable_fst (measurable_syntheticMap d μ σ R)]
    exact measurePreserving_fst.map_eq

/-- The feature marginal of `syntheticDataLaw` equals `multivariateGaussian 0 1`. -/
theorem map_fst_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    (syntheticDataLaw d μ σ R).map Prod.fst =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (hasLaw_fst_syntheticDataLaw d μ σ R).map_eq

/-- Under `syntheticDataLaw`, `Prod.snd` belongs to `L^2`. -/
theorem memLp_snd_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) 2 (syntheticDataLaw d μ σ R) := by
  rw [syntheticDataLaw_def]
  refine (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    (measurable_syntheticMap d μ σ R).aemeasurable).mpr ?_
  have hInner : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, syntheticBeta d σ R⟫_ℝ) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [real_inner_comm] using
      (innerSL ℝ (syntheticBeta d σ R)).comp_memLp' IsGaussian.memLp_two_id
  exact ((memLp_const μ).add (hInner.comp_fst (gaussianReal 0 (syntheticNoiseVar σ R)))).add
    ((memLp_id_gaussianReal' 2 (by simp)).comp_snd _)

/-- Under `syntheticDataLaw`, `Prod.snd` is integrable. -/
theorem integrable_snd_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (syntheticDataLaw d μ σ R) :=
  (memLp_snd_syntheticDataLaw d μ σ R).integrable one_le_two

private lemma innerSL_real_fun {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ) = (innerSL ℝ v : StrongDual ℝ _) := by
  ext x; simp [real_inner_comm]

private lemma integral_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪x, v⟫_ℝ
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 := by
  rw [innerSL_real_fun]
  change ∫ x : EuclideanSpace ℝ (Fin d), (innerSL ℝ v) (id x)
    ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) = 0
  rw [(innerSL ℝ v).integral_comp_comm IsGaussian.integrable_id]
  change (innerSL ℝ v) (∫ x : EuclideanSpace ℝ (Fin d), x
    ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)) = 0
  rw [integral_id_multivariateGaussian, map_zero]

/-- The expected label $\mathbb{E}[Y]$ under `syntheticDataLaw` equals $\mu$. -/
theorem integral_snd_syntheticDataLaw (d : ℕ) (μ σ R : ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 ∂(syntheticDataLaw d μ σ R) = μ := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).prod
      (gaussianReal 0 (syntheticNoiseVar σ R))
  rw [syntheticDataLaw_def, integral_map (measurable_syntheticMap d μ σ R).aemeasurable
    measurable_snd.aestronglyMeasurable]
  have hInner : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, syntheticBeta d σ R⟫_ℝ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [real_inner_comm] using
      (innerSL ℝ (syntheticBeta d σ R)).integrable_comp IsGaussian.integrable_id
  have hZ : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 (syntheticNoiseVar σ R)) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two
  have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      μ + ⟪p.1, syntheticBeta d σ R⟫_ℝ) P₀ :=
    (integrable_const μ).add (hInner.comp_fst (gaussianReal 0 (syntheticNoiseVar σ R)))
  dsimp only
  rw [integral_add h12 (hZ.comp_snd (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)),
    integral_add (integrable_const μ) (hInner.comp_fst (gaussianReal 0 (syntheticNoiseVar σ R))),
    integral_const, integral_fun_fst (fun x ↦ ⟪x, syntheticBeta d σ R⟫_ℝ),
    integral_inner_stdGaussian, integral_fun_snd (fun y : ℝ ↦ y), integral_id_gaussianReal]
  simp

/-- Exact variance of `Y` under `syntheticDataLaw` for `R ∈ [0, 1]`. -/
theorem variance_snd_syntheticDataLaw (d : ℕ) (μ σ : ℝ) {R : ℝ} (hR : R ∈ Set.Icc (0 : ℝ) 1) :
    Var[Prod.snd; syntheticDataLaw d μ σ R] =
      (d : ℝ) * (R * σ / √2) ^ 2 + σ ^ 2 * (1 - R ^ 2) := by
  rw [syntheticDataLaw_def,
    variance_map measurable_snd.aemeasurable (measurable_syntheticMap d μ σ R).aemeasurable]
  have hInnerMem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, syntheticBeta d σ R⟫_ℝ) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [real_inner_comm] using
      (innerSL ℝ (syntheticBeta d σ R)).comp_memLp' IsGaussian.memLp_two_id
  have hZMem : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal 0 (syntheticNoiseVar σ R)) :=
    memLp_id_gaussianReal' 2 (by simp)
  change Var[fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      μ + ⟪p.1, syntheticBeta d σ R⟫_ℝ + p.2; _] = _
  simp_rw [add_assoc]
  rw [variance_const_add (by fun_prop) μ,
    variance_add_prod (X := fun x ↦ ⟪x, syntheticBeta d σ R⟫_ℝ) (Y := fun y : ℝ ↦ y)
      hInnerMem hZMem,
    innerSL_real_fun, multivariateGaussian_zero_one, variance_dual_stdGaussian,
    innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq, variance_fun_id_gaussianReal,
    coe_syntheticNoiseVar hR]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- At dimension `d = 2`, the variance of `Y` under `syntheticDataLaw` equals `σ ^ 2` for every
`R ∈ [0, 1]`. -/
theorem variance_snd_syntheticDataLaw_dim_two (μ σ : ℝ) {R : ℝ} (hR : R ∈ Set.Icc (0 : ℝ) 1) :
    Var[Prod.snd; syntheticDataLaw 2 μ σ R] = σ ^ 2 := by
  rw [variance_snd_syntheticDataLaw 2 μ σ hR]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (2 : ℝ) * (R * σ / √2) ^ 2 + σ ^ 2 * (1 - R ^ 2)
      = 2 * (R ^ 2 * σ ^ 2 / (√2) ^ 2) + σ ^ 2 * (1 - R ^ 2) := by ring
    _ = 2 * (R ^ 2 * σ ^ 2 / 2) + σ ^ 2 * (1 - R ^ 2) := by rw [hsq]
    _ = σ ^ 2 := by ring

/-- When `R = 0`, `X` and `Y` are independent under `syntheticDataLaw`. -/
theorem indepFun_syntheticDataLaw_of_R_eq_zero (d : ℕ) (μ σ : ℝ) :
    IndepFun (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
      Prod.snd (syntheticDataLaw d μ σ 0) := by
  rw [syntheticDataLaw_def, indepFun_map_iff_comp (measurable_syntheticMap d μ σ 0).aemeasurable
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hSnd : (Prod.snd ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (p.1, μ + ⟪p.1, syntheticBeta d σ 0⟫_ℝ + p.2)) = fun p ↦ μ + p.2 := by
    ext p; simp
  rw [show (Prod.fst ∘ fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (p.1, μ + ⟪p.1, syntheticBeta d σ 0⟫_ℝ + p.2)) = Prod.fst from rfl, hSnd]
  exact indepFun_prod (measurable_id : Measurable (id : EuclideanSpace ℝ (Fin d) → _))
    (measurable_const.add measurable_id)

/-- When `R = 0`, the label `Y` is uncorrelated with any `L^2` feature predictor `fbar(X)`, so the
optimal scalar mean-estimation tuning parameter `lambdaOptMean` equals `0` (pure ERM). -/
theorem lambdaOptMean_syntheticDataLaw_of_R_eq_zero (d : ℕ) (μ σ r : ℝ)
    {fbar : EuclideanSpace ℝ (Fin d) → ℝ} (hfbar_meas : Measurable fbar)
    (hfbar : MemLp fbar 2 ((syntheticDataLaw d μ σ 0).map Prod.fst)) :
    lambdaOptMean (syntheticDataLaw d μ σ 0) fbar r = 0 := by
  rw [lambdaOptMean_def]
  have hind : IndepFun (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
      (fun z ↦ fbar z.1) (syntheticDataLaw d μ σ 0) :=
    ((indepFun_syntheticDataLaw_of_R_eq_zero d μ σ).symm).comp measurable_id hfbar_meas
  have hfbar_comp : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ fbar z.1) 2
      (syntheticDataLaw d μ σ 0) :=
    (memLp_map_measure_iff hfbar.aestronglyMeasurable measurable_fst.aemeasurable).mp hfbar
  rw [hind.covariance_eq_zero (memLp_snd_syntheticDataLaw d μ σ 0) hfbar_comp, zero_div]

/-- When `R = 1`, `syntheticDataLaw` is the pushforward of `multivariateGaussian 0 1` by the
deterministic relation $x \mapsto (x, \mu + \langle x, \beta \rangle)$. -/
theorem syntheticDataLaw_eq_map_of_R_eq_one (d : ℕ) (μ σ : ℝ) :
    syntheticDataLaw d μ σ 1 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map
        (fun x ↦ (x, μ + ⟪x, syntheticBeta d σ 1⟫_ℝ)) := by
  rw [syntheticDataLaw_def, syntheticNoiseVar_one, gaussianReal_zero_var, Measure.prod_dirac,
    Measure.map_map (measurable_syntheticMap d μ σ 1) measurable_prodMk_right]
  congr 1; funext x; simp

/-- When `R = 1`, $Y = \mu + \langle X, \beta \rangle$ holds almost surely under
`syntheticDataLaw`. -/
theorem ae_eq_syntheticDataLaw_of_R_eq_one (d : ℕ) (μ σ : ℝ) :
    ∀ᵐ p ∂(syntheticDataLaw d μ σ 1), p.2 = μ + ⟪p.1, syntheticBeta d σ 1⟫_ℝ := by
  rw [syntheticDataLaw_eq_map_of_R_eq_one]
  have hSet : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ |
      p.2 = μ + ⟪p.1, syntheticBeta d σ 1⟫_ℝ} :=
    measurableSet_eq_fun measurable_snd (by fun_prop)
  rw [ae_map_iff (by fun_prop) hSet]
  exact Filter.Eventually.of_forall fun _ ↦ rfl

end SyntheticModel

/-! ### Population Mean Estimation and Reduced-Feature Linear Regression -/

section Estimands

/-- Bias–variance decomposition for `populationLoss meanLoss`:
$\mathbb{E}[(Y - \theta)^2] = \mathrm{Var}(Y) + (\mathbb{E}[Y] - \theta)^2$. -/
theorem populationLoss_meanLoss_eq_variance_add_sq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_XY : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P_XY]
    (hY : MemLp (Prod.snd : 𝒳 × ℝ → ℝ) 2 P_XY) (θ : ℝ) :
    populationLoss meanLoss P_XY θ =
      Var[Prod.snd; P_XY] + (∫ p : 𝒳 × ℝ, p.2 ∂P_XY - θ) ^ 2 := by
  set m : ℝ := ∫ p : 𝒳 × ℝ, p.2 ∂P_XY
  have hInt1 : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - m) ^ 2) P_XY := by
    have hSub : MemLp (fun p : 𝒳 × ℝ ↦ p.2 - m) 2 P_XY := hY.sub (memLp_const m)
    exact (memLp_two_iff_integrable_sq hSub.aestronglyMeasurable).mp hSub
  have hInt2 : Integrable (fun p : 𝒳 × ℝ ↦ 2 * (m - θ) * (p.2 - m)) P_XY :=
    ((hY.integrable one_le_two).sub (integrable_const m)).const_mul (2 * (m - θ))
  rw [populationLoss_apply]
  have hExp : (fun p : 𝒳 × ℝ ↦ meanLoss θ p.1 p.2) =
      fun p ↦ ((p.2 - m) ^ 2 + 2 * (m - θ) * (p.2 - m)) + (m - θ) ^ 2 := by
    ext p; simp only [meanLoss_apply]; ring
  have hSum := integral_add (hInt1.add hInt2) (integrable_const ((m - θ) ^ 2))
  simp only [Pi.add_apply] at hSum
  have h12 := integral_add hInt1 hInt2
  rw [hExp, hSum, h12, ← variance_eq_integral hY.aemeasurable, integral_const]
  have hCross : ∫ p : 𝒳 × ℝ, 2 * (m - θ) * (p.2 - m) ∂P_XY = 0 := by
    rw [integral_const_mul, integral_sub (hY.integrable one_le_two) (integrable_const m),
      integral_const]; simp [m]
  simp [hCross]

/-- For any probability measure `P_XY` with square-integrable labels, the population minimizer of
`meanLoss` is uniquely $\theta^\star = \mathbb{E}[Y]$. -/
theorem isPopulationMinimizer_meanLoss_iff_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_XY : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P_XY]
    (hY : MemLp (Prod.snd : 𝒳 × ℝ → ℝ) 2 P_XY) (θ : ℝ) :
    IsPopulationMinimizer meanLoss P_XY θ ↔ θ = ∫ p : 𝒳 × ℝ, p.2 ∂P_XY := by
  set m : ℝ := ∫ p : 𝒳 × ℝ, p.2 ∂P_XY
  rw [isPopulationMinimizer_iff]
  constructor
  · intro hmin
    have hle := hmin m
    rw [populationLoss_meanLoss_eq_variance_add_sq P_XY hY θ,
      populationLoss_meanLoss_eq_variance_add_sq P_XY hY m] at hle
    have hsq : (m - θ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl θ'
    rw [populationLoss_meanLoss_eq_variance_add_sq P_XY hY m,
      populationLoss_meanLoss_eq_variance_add_sq P_XY hY θ']
    linarith [sq_nonneg (m - θ')]

/-- Global `IsMinOn` characterization for `populationLoss meanLoss` under `syntheticDataLaw`:
$\theta^\star = \mathbb{E}[Y] = \mu$ is the unique global minimizer. -/
theorem isMinOn_populationLoss_meanLoss_iff (d : ℕ) (μ σ R θ : ℝ) :
    IsMinOn (populationLoss meanLoss (syntheticDataLaw d μ σ R)) Set.univ θ ↔ θ = μ := by
  rw [← isPopulationMinimizer_def,
    isPopulationMinimizer_meanLoss_iff_eq_integral (memLp_snd_syntheticDataLaw d μ σ R),
    integral_snd_syntheticDataLaw]

/-- `IsPopulationMinimizer` characterization for `meanLoss` under `syntheticDataLaw`:
$\theta^\star = \mu$ is the unique global population minimizer. -/
theorem isPopulationMinimizer_meanLoss_iff (d : ℕ) (μ σ R θ : ℝ) :
    IsPopulationMinimizer meanLoss (syntheticDataLaw d μ σ R) θ ↔ θ = μ := by
  rw [isPopulationMinimizer_def, isMinOn_populationLoss_meanLoss_iff]

/-- Reduced two-feature projection $X_{\mathrm{red}} = [X_1, X_2]^T$ from $\mathbb{R}^3$ to
$\mathbb{R}^2$. -/
def redFeatures (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ x k.castSucc)

/-- Function-level expansion of `redFeatures`. -/
lemma redFeatures_def :
    redFeatures = fun x ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ x k.castSucc) := by rfl

/-- Coordinatewise evaluation of `redFeatures`. -/
@[simp, grind =] lemma redFeatures_apply (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 2) :
    redFeatures x k = x k.castSucc := by rfl

/-- Exact population risk formula for reduced-feature linear regression under
`syntheticDataLaw 3 0 σ R`. -/
theorem populationLoss_linReg_red_eq (σ R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    populationLoss (fun ϑ x y ↦ linRegLoss ϑ (redFeatures x) y)
      (syntheticDataLaw 3 0 σ R) θ =
      ‖θ - WithLp.toLp 2 ![syntheticBeta 3 σ R 0, syntheticBeta 3 σ R 1]‖ ^ 2 +
        (syntheticBeta 3 σ R 2) ^ 2 + (syntheticNoiseVar σ R : ℝ) := by
  set β := syntheticBeta 3 σ R
  set θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![β 0, β 1]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![β 0 - θ 0, β 1 - θ 1, β 2]
  have hu_inner : ∀ x : EuclideanSpace ℝ (Fin 3),
      (0 + ⟪x, β⟫_ℝ) - ⟪redFeatures x, θ⟫_ℝ = ⟪x, u⟫_ℝ := fun x ↦ by
    simp only [zero_add, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two, redFeatures_apply, u, Fin.castSucc_zero,
      Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hMeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (p.2 - ⟪redFeatures p.1, θ⟫_ℝ) ^ 2) (syntheticDataLaw 3 0 σ R) := by
    rw [redFeatures_def]
    exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  rw [populationLoss_apply]
  simp_rw [linRegLoss_apply]
  rw [syntheticDataLaw_def, integral_map (measurable_syntheticMap 3 0 σ R).aemeasurable hMeas]
  have hIntg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (0 + ⟪p.1, β⟫_ℝ + p.2 - ⟪redFeatures p.1, θ⟫_ℝ) ^ 2) =
      fun p ↦ (⟪p.1, u⟫_ℝ + p.2) ^ 2 := by
    ext p; rw [show 0 + ⟪p.1, β⟫_ℝ + p.2 - ⟪redFeatures p.1, θ⟫_ℝ =
      ((0 + ⟪p.1, β⟫_ℝ) - ⟪redFeatures p.1, θ⟫_ℝ) + p.2 from by ring, hu_inner p.1]
  dsimp only; rw [hIntg]
  have hInnerMem : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, u⟫_ℝ) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id
  have hZMem : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal 0 (syntheticNoiseVar σ R)) :=
    memLp_id_gaussianReal' 2 (by simp)
  have hSumMem : MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ⟪p.1, u⟫_ℝ + p.2) 2
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
        (gaussianReal 0 (syntheticNoiseVar σ R))) :=
    (hInnerMem.comp_fst _).add (hZMem.comp_snd _)
  have hMean : ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (⟪p.1, u⟫_ℝ + p.2)
      ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
        (gaussianReal 0 (syntheticNoiseVar σ R))) = 0 := by
    have hAdd := integral_add (hInnerMem.comp_fst _ |>.integrable one_le_two)
      (hZMem.comp_snd _ |>.integrable one_le_two)
    rw [hAdd, integral_fun_fst (fun x ↦ ⟪x, u⟫_ℝ), integral_inner_stdGaussian,
      integral_fun_snd (fun y : ℝ ↦ y), integral_id_gaussianReal]
    simp
  rw [← variance_of_integral_eq_zero hSumMem.aemeasurable hMean,
    variance_add_prod (X := fun x ↦ ⟪x, u⟫_ℝ) (Y := fun y : ℝ ↦ y) hInnerMem hZMem,
    innerSL_real_fun, multivariateGaussian_zero_one, variance_dual_stdGaussian,
    innerSL_apply_norm, variance_fun_id_gaussianReal]
  have hNorm : ‖u‖ ^ 2 = ‖θ - θstar‖ ^ 2 + (β 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [u, θstar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hNorm, add_assoc]

/-- Unique global `IsMinOn` minimizer characterization for reduced-feature linear regression on
`syntheticDataLaw 3 0 σ R`: $\theta^\star = [\beta_1, \beta_2]^T$. -/
theorem isMinOn_populationLoss_linReg_red_iff (σ R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (populationLoss (fun ϑ x y ↦ linRegLoss ϑ (redFeatures x) y)
      (syntheticDataLaw 3 0 σ R)) Set.univ θ ↔
      θ = WithLp.toLp 2 ![syntheticBeta 3 σ R 0, syntheticBeta 3 σ R 1] := by
  let θstar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![syntheticBeta 3 σ R 0, syntheticBeta 3 σ R 1]
  constructor
  · intro hmin
    have hle := hmin (mem_univ θstar)
    simp only [mem_ofPred_eq, θstar, populationLoss_linReg_red_eq, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith)
      (sq_nonneg _))))
  · rintro rfl ϑ _
    change populationLoss (fun ϑ' x y ↦ linRegLoss ϑ' (redFeatures x) y)
      (syntheticDataLaw 3 0 σ R) θstar ≤
      populationLoss (fun ϑ' x y ↦ linRegLoss ϑ' (redFeatures x) y)
      (syntheticDataLaw 3 0 σ R) ϑ
    rw [populationLoss_linReg_red_eq σ R θstar, populationLoss_linReg_red_eq σ R ϑ]
    simp only [θstar, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    linarith [sq_nonneg ‖ϑ - θstar‖]

/-- `IsPopulationMinimizer` characterization for reduced-feature linear regression on
`syntheticDataLaw 3 0 σ R`: $\theta^\star = [\beta_1, \beta_2]^T$ is the unique global
population minimizer. -/
theorem isPopulationMinimizer_linReg_red_iff (σ R : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    IsPopulationMinimizer (fun ϑ x y ↦ linRegLoss ϑ (redFeatures x) y)
      (syntheticDataLaw 3 0 σ R) θ ↔
      θ = WithLp.toLp 2 ![syntheticBeta 3 σ R 0, syntheticBeta 3 σ R 1] := by
  rw [isPopulationMinimizer_def, isMinOn_populationLoss_linReg_red_iff]

/-- Concrete intended-domain witness (`d = 2, μ = 4, σ = 2, R = 1 / 2`) for synthetic scalar
mean estimation, verifying probability law, exact mean and variance, unique population minimizer,
and strict convexity of `tunedCppiLoss`. -/
theorem synthetic_mean_witness :
    IsProbabilityMeasure (syntheticDataLaw 2 4 2 (1 / 2)) ∧
      (∫ p, p.2 ∂(syntheticDataLaw 2 4 2 (1 / 2)) = 4) ∧
      (Var[Prod.snd; syntheticDataLaw 2 4 2 (1 / 2)] = 4) ∧
      IsPopulationMinimizer meanLoss (syntheticDataLaw 2 4 2 (1 / 2)) 4 ∧
      (∀ θ, IsPopulationMinimizer meanLoss (syntheticDataLaw 2 4 2 (1 / 2)) θ → θ = 4) ∧
      StrictConvexOn ℝ Set.univ (tunedCppiLoss meanLoss
        (fun i : Fin 2 ↦ !₂[(i : ℝ), 0]) ![3, 5] (fun _ : Fin 1 ↦ !₂[0, 0])
        (finProdFold 2 1) (fun _ x ↦ x 0 + 4) (1 / 2)) := by
  refine ⟨inferInstance, integral_snd_syntheticDataLaw 2 4 2 (1 / 2), ?_, ?_, ?_, ?_⟩
  · have hv := variance_snd_syntheticDataLaw_dim_two 4 2
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    norm_num at hv; exact hv
  · exact (isPopulationMinimizer_meanLoss_iff 2 4 2 (1 / 2) 4).mpr rfl
  · exact fun θ hθ ↦ (isPopulationMinimizer_meanLoss_iff 2 4 2 (1 / 2) θ).mp hθ
  · exact tunedCppiLoss_meanLoss_strictConvexOn (by decide) (by decide) (by decide)
      _ _ _ _ _ ⟨by norm_num, by norm_num⟩

/-- Concrete intended-domain witness (`d = 3, μ = 0, σ = 2, R = 1 / 2`) for synthetic
reduced-feature linear regression, verifying unique population minimizer $[1 / \sqrt{2},
1 / \sqrt{2}]^T$. -/
theorem synthetic_linReg_witness :
    IsProbabilityMeasure (syntheticDataLaw 3 0 2 (1 / 2)) ∧
      IsPopulationMinimizer (fun ϑ x y ↦ linRegLoss ϑ (redFeatures x) y)
        (syntheticDataLaw 3 0 2 (1 / 2)) (WithLp.toLp 2 ![1 / √2, 1 / √2]) ∧
      (∀ θ, IsPopulationMinimizer (fun ϑ x y ↦ linRegLoss ϑ (redFeatures x) y)
        (syntheticDataLaw 3 0 2 (1 / 2)) θ →
        θ = WithLp.toLp 2 ![1 / √2, 1 / √2]) := by
  have hβ : WithLp.toLp 2 ![syntheticBeta 3 2 (1 / 2) 0, syntheticBeta 3 2 (1 / 2) 1] =
      WithLp.toLp 2 ![1 / √2, 1 / √2] := by
    ext k; fin_cases k <;> simp [syntheticBeta_apply]
  exact ⟨inferInstance, (isPopulationMinimizer_linReg_red_iff 2 (1 / 2) _).mpr hβ.symm,
    fun θ hθ ↦ ((isPopulationMinimizer_linReg_red_iff 2 (1 / 2) θ).mp hθ).trans hβ⟩

end Estimands

end Papers.arxiv_2405_15415
