module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Symmetric Two-Component Gaussian Mixture Model and Joint ML Estimation

Formalizes the symmetric two-component Gaussian mixture model `1/2 N(-μ, σ^2) + 1/2 N(μ, σ^2)`,
its sample statistics (`gmmAbsMean`, `gmmSecondMoment`, `gmmAbsVariance`), log-likelihood partial
derivatives, and joint maximum-likelihood curve and single-variable reduction in
`arXiv:2412.17646v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.17646».symHalfWeights`,
  `Papers.«arxiv-2412.17646».symGaussianMixture`,
  `Papers.«arxiv-2412.17646».symGaussianMixturePDFReal`: symmetric two-component Gaussian
  mixture measure, density, probability measure instance, second moment, and measurability.
- `Papers.«arxiv-2412.17646».gmmAbsMean`, `Papers.«arxiv-2412.17646».gmmSecondMoment`,
  `Papers.«arxiv-2412.17646».gmmAbsVariance`: sample statistics, nonnegativity, sign invariance,
  measurability, and comparison with `ProbabilityTheory.sampleSumSqDev`.
- `Papers.«arxiv-2412.17646».gmmLogLik`, `Papers.«arxiv-2412.17646».gmmCurveMu`,
  `Papers.«arxiv-2412.17646».gmmCurveSigmaSq`,
  `Papers.«arxiv-2412.17646».gmmLogLik_deriv_eq_zero_iff`: partial derivatives of the GMM
  log-likelihood and joint ML curve equations.
- `Papers.«arxiv-2412.17646».gmmCircleCurve`, `Papers.«arxiv-2412.17646».gmmJointML_alpha_ge`,
  `Papers.«arxiv-2412.17646».gmmJointML_sigmaSq_bounds_sol`: single-variable reduction and
  bounds for exact joint ML solutions.

## Source correspondence

- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - `\eqref{eq:gmmjointml}`, `\eqref{eq:gmmcurve1}`, `\eqref{eq:gmmcircle}`,
    `\label{lem:gmmjointml}`: `symGaussianMixture`, `symGaussianMixturePDFReal`, `gmmAbsMean`,
    `gmmSecondMoment`, `gmmAbsVariance`, `gmmLogLik`, `gmmCurveMu`, `gmmCurveSigmaSq`,
    `hasDerivAt_gmmLogLik_mu`, `hasDerivAt_gmmLogLik_sigma`, `gmmLogLik_deriv_eq_zero_iff`.
  - `\eqref{eq:jointmlsingle}`, `\label{lem:jointmlsolution}`: `gmmCircleCurve`,
    `gmmCurveMu_sq_add_sigmaSq_eq_iff`, `antitoneOn_gmmCurveMu`, `strictAntiOn_gmmCircleCurve`,
    `gmmJointML_alpha_ge`, `gmmJointML_sigmaSq_bounds_no_sol`, `gmmJointML_sigmaSq_bounds_sol`,
    `gmmJointML_sqrt_sigmaSq_bounds_sol`.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_17646

section SymmetricGMM

/-- Equal `(1 / 2, 1 / 2)` simplex weights on `Fin 2`. -/
def symHalfWeights : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.onFinset Finset.univ (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ _ ↦ Finset.mem_univ _)
  nonneg := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp only [Finsupp.onFinset_apply]
    norm_num

/-- Definitional formula for the weights of `symHalfWeights`. -/
theorem symHalfWeights_weights_def :
    symHalfWeights.weights =
      Finsupp.onFinset Finset.univ (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ _ ↦ Finset.mem_univ _) :=
  (rfl)

/-- Each coordinate of `symHalfWeights` equals `1 / 2`. -/
@[simp]
theorem symHalfWeights_weights (i : Fin 2) : symHalfWeights.weights i = 1 / 2 := by
  rw [symHalfWeights_weights_def, Finsupp.onFinset_apply]

/-- Symmetric two-component Gaussian mixture `(1 / 2) N(-μ, σ ^ 2) + (1 / 2) N(μ, σ ^ 2)`. -/
def symGaussianMixture (μ : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  gaussianMixtureMeasure symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2]

/-- Unapplied definitional equality for `symGaussianMixture`. -/
theorem symGaussianMixture_def :
    (symGaussianMixture : ℝ → ℝ≥0 → Measure ℝ) =
      fun μ σ ↦ gaussianMixtureMeasure symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2] :=
  (rfl)

/-- Pointwise evaluation of `symGaussianMixture`. -/
@[simp]
theorem symGaussianMixture_apply (μ : ℝ) (σ : ℝ≥0) :
    symGaussianMixture μ σ = gaussianMixtureMeasure symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2] :=
  (rfl)

/-- Explicit two-term expansion of `symGaussianMixture`. -/
theorem symGaussianMixture_eq_half_add (μ : ℝ) (σ : ℝ≥0) :
    symGaussianMixture μ σ =
      ((1 / 2 : ℝ≥0∞) • gaussianReal (-μ) (σ ^ 2)) +
        ((1 / 2 : ℝ≥0∞) • gaussianReal μ (σ ^ 2)) := by
  rw [symGaussianMixture_apply, gaussianMixtureMeasure_def, Fin.sum_univ_two]
  simp only [symHalfWeights_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [hcoe]

/-- Every symmetric two-component Gaussian mixture is a probability measure. -/
instance isProbabilityMeasure_symGaussianMixture (μ : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (symGaussianMixture μ σ) := by
  rw [symGaussianMixture_apply]
  exact isProbabilityMeasure_gaussianMixtureMeasure _ _ _

/-- `symGaussianMixture` is jointly measurable in `(μ, σ)`. -/
@[fun_prop]
theorem measurable_symGaussianMixture :
    Measurable (fun p : ℝ × ℝ≥0 ↦ symGaussianMixture p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × ℝ≥0 ↦
      (symHalfWeights, (![(-p.1), p.1] : Fin 2 → ℝ), (![p.2 ^ 2, p.2 ^ 2] : Fin 2 → ℝ≥0))) := by
    refine measurable_const.prodMk (Measurable.prodMk ?_ ?_)
    · rw [measurable_pi_iff]
      intro i
      fin_cases i
      · change Measurable (fun p : ℝ × ℝ≥0 ↦ -p.1)
        fun_prop
      · change Measurable (fun p : ℝ × ℝ≥0 ↦ p.1)
        fun_prop
    · rw [measurable_pi_iff]
      intro i
      fin_cases i
      · change Measurable (fun p : ℝ × ℝ≥0 ↦ p.2 ^ 2)
        fun_prop
      · change Measurable (fun p : ℝ × ℝ≥0 ↦ p.2 ^ 2)
        fun_prop
  rw [symGaussianMixture_def]
  exact measurable_gaussianMixtureMeasure.comp hm

/-- Real probability density function of `symGaussianMixture μ σ`. -/
def symGaussianMixturePDFReal (μ : ℝ) (σ : ℝ≥0) (x : ℝ) : ℝ :=
  gaussianMixturePDFReal symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2] x

/-- Unapplied definitional equality for `symGaussianMixturePDFReal`. -/
theorem symGaussianMixturePDFReal_def :
    (symGaussianMixturePDFReal : ℝ → ℝ≥0 → ℝ → ℝ) =
      fun μ σ x ↦ gaussianMixturePDFReal symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2] x :=
  (rfl)

/-- Pointwise evaluation of `symGaussianMixturePDFReal`. -/
@[simp]
theorem symGaussianMixturePDFReal_apply (μ : ℝ) (σ : ℝ≥0) (x : ℝ) :
    symGaussianMixturePDFReal μ σ x =
      gaussianMixturePDFReal symHalfWeights ![(-μ), μ] ![σ ^ 2, σ ^ 2] x :=
  (rfl)

/-- Closed-form expression of `symGaussianMixturePDFReal` for strictly positive `σ`. -/
theorem symGaussianMixturePDFReal_eq (μ : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (x : ℝ) :
    symGaussianMixturePDFReal μ σ x =
      1 / (2 * √(2 * π) * (σ : ℝ)) *
        (Real.exp (-(x + μ) ^ 2 / (2 * (σ : ℝ) ^ 2)) +
          Real.exp (-(x - μ) ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  rw [symGaussianMixturePDFReal_apply, gaussianMixturePDFReal_def, Fin.sum_univ_two]
  simp only [symHalfWeights_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, NNReal.coe_pow]
  have hsqrt : √(2 * π * (σ : ℝ) ^ 2) = √(2 * π) * (σ : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ_pos.le]
  rw [hsqrt]
  have hsub : -(x - -μ) ^ 2 = -(x + μ) ^ 2 := by ring
  rw [hsub]
  ring

/-- Density presentation of `symGaussianMixture μ σ` with respect to Lebesgue measure for
`0 < σ`. -/
theorem symGaussianMixture_eq_withDensity (μ : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) :
    symGaussianMixture μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symGaussianMixturePDFReal μ σ x)) := by
  rw [symGaussianMixture_apply, gaussianMixtureMeasure_eq_withDensity]
  · congr 1
    ext x
    rw [gaussianMixturePDF_eq_ofReal, symGaussianMixturePDFReal_apply]
  · intro i _
    fin_cases i <;> exact pow_ne_zero 2 hσ.ne'

/-- Second moment identity for `symGaussianMixture μ σ`. -/
theorem integral_sq_symGaussianMixture (μ : ℝ) (σ : ℝ≥0) :
    ∫ x, x ^ 2 ∂symGaussianMixture μ σ = μ ^ 2 + (σ : ℝ) ^ 2 := by
  rw [symGaussianMixture_apply, integral_sq_gaussianMixtureMeasure, Fin.sum_univ_two]
  simp only [symHalfWeights_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow]
  ring

end SymmetricGMM

section SampleStatistics

/-- Sample absolute mean `(|x₁| + ... + |xₙ|) / n`. -/
def gmmAbsMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, |x i|) / n

/-- Unapplied definitional equality for `gmmAbsMean`. -/
theorem gmmAbsMean_def {n : ℕ} :
    (gmmAbsMean (n := n)) = fun (x : Fin n → ℝ) ↦ (∑ i : Fin n, |x i|) / (n : ℝ) :=
  (rfl)

/-- Pointwise evaluation of `gmmAbsMean`. -/
@[simp]
theorem gmmAbsMean_apply {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsMean x = (∑ i, |x i|) / n :=
  (rfl)

/-- Sample second moment `(x₁ ^ 2 + ... + xₙ ^ 2) / n`. -/
def gmmSecondMoment {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i ^ 2) / n

/-- Unapplied definitional equality for `gmmSecondMoment`. -/
theorem gmmSecondMoment_def {n : ℕ} :
    (gmmSecondMoment (n := n)) = fun (x : Fin n → ℝ) ↦ (∑ i : Fin n, x i ^ 2) / (n : ℝ) :=
  (rfl)

/-- Pointwise evaluation of `gmmSecondMoment`. -/
@[simp]
theorem gmmSecondMoment_apply {n : ℕ} (x : Fin n → ℝ) :
    gmmSecondMoment x = (∑ i, x i ^ 2) / n :=
  (rfl)

/-- Sample variance of absolute values `gmmSecondMoment x - gmmAbsMean x ^ 2`. -/
def gmmAbsVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  gmmSecondMoment x - gmmAbsMean x ^ 2

/-- Unapplied definitional equality for `gmmAbsVariance`. -/
theorem gmmAbsVariance_def {n : ℕ} :
    (gmmAbsVariance (n := n)) = fun (x : Fin n → ℝ) ↦ gmmSecondMoment x - gmmAbsMean x ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `gmmAbsVariance`. -/
@[simp]
theorem gmmAbsVariance_apply {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsVariance x = gmmSecondMoment x - gmmAbsMean x ^ 2 :=
  (rfl)

/-- `gmmAbsMean x` is nonnegative. -/
theorem gmmAbsMean_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ gmmAbsMean x := by
  rw [gmmAbsMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg n)

/-- `gmmSecondMoment x` is nonnegative. -/
theorem gmmSecondMoment_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ gmmSecondMoment x := by
  rw [gmmSecondMoment_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Cauchy-Schwarz inequality `gmmAbsMean x ^ 2 ≤ gmmSecondMoment x`. -/
theorem gmmAbsMean_sq_le_gmmSecondMoment {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsMean x ^ 2 ≤ gmmSecondMoment x := by
  rw [gmmAbsMean_apply, gmmSecondMoment_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ |x i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
    nlinarith

/-- `gmmAbsVariance x` is nonnegative for every sample vector `x`. -/
theorem gmmAbsVariance_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ gmmAbsVariance x := by
  rw [gmmAbsVariance_apply]
  exact sub_nonneg.mpr (gmmAbsMean_sq_le_gmmSecondMoment x)

/-- `gmmAbsVariance x ≤ gmmSecondMoment x`. -/
theorem gmmAbsVariance_le_gmmSecondMoment {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsVariance x ≤ gmmSecondMoment x := by
  rw [gmmAbsVariance_apply]
  exact sub_le_self _ (sq_nonneg _)

/-- `gmmAbsMean` is invariant under replacing coordinates by their absolute values. -/
theorem gmmAbsMean_abs {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsMean (fun i ↦ |x i|) = gmmAbsMean x := by
  simp [gmmAbsMean_apply]

/-- `gmmSecondMoment` is invariant under replacing coordinates by their absolute values. -/
theorem gmmSecondMoment_abs {n : ℕ} (x : Fin n → ℝ) :
    gmmSecondMoment (fun i ↦ |x i|) = gmmSecondMoment x := by
  simp [gmmSecondMoment_apply]

/-- `gmmAbsVariance` is invariant under replacing coordinates by their absolute values. -/
theorem gmmAbsVariance_abs {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsVariance (fun i ↦ |x i|) = gmmAbsVariance x := by
  rw [gmmAbsVariance_apply, gmmSecondMoment_abs, gmmAbsMean_abs, ← gmmAbsVariance_apply]

/-- Measurability of `gmmAbsMean`. -/
@[fun_prop]
theorem measurable_gmmAbsMean (n : ℕ) : Measurable (gmmAbsMean : (Fin n → ℝ) → ℝ) := by
  rw [gmmAbsMean_def]
  fun_prop

/-- Measurability of `gmmSecondMoment`. -/
@[fun_prop]
theorem measurable_gmmSecondMoment (n : ℕ) : Measurable (gmmSecondMoment : (Fin n → ℝ) → ℝ) := by
  rw [gmmSecondMoment_def]
  fun_prop

/-- Measurability of `gmmAbsVariance`. -/
@[fun_prop]
theorem measurable_gmmAbsVariance (n : ℕ) : Measurable (gmmAbsVariance : (Fin n → ℝ) → ℝ) := by
  rw [gmmAbsVariance_def]
  fun_prop

/-- For `0 < n`, `gmmAbsVariance x` is bounded above by `sampleSumSqDev x / n`. -/
theorem gmmAbsVariance_le_sampleSumSqDev_div {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    gmmAbsVariance x ≤ ProbabilityTheory.sampleSumSqDev x / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean_abs : |ProbabilityTheory.sampleMean x| ≤ gmmAbsMean x := by
    rw [ProbabilityTheory.sampleMean_apply, gmmAbsMean_apply, Fintype.card_fin, abs_div,
      abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
  have hmean_sq : ProbabilityTheory.sampleMean x ^ 2 ≤ gmmAbsMean x ^ 2 := by
    rw [← sq_abs (ProbabilityTheory.sampleMean x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
  have hdecomp := ProbabilityTheory.sum_sq_eq_sumSqDev_add_mul_sampleMean_sq x
  rw [Fintype.card_fin] at hdecomp
  rw [gmmAbsVariance_apply, gmmSecondMoment_apply, hdecomp, add_div,
    mul_div_cancel_left₀ _ hn_pos.ne']
  linarith

/-- For `1 < n`, `gmmAbsVariance x` is bounded above by `sampleSumSqDev x / (n - 1)`. -/
theorem gmmAbsVariance_le_sampleSumSqDev_div_sub_one {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) :
    gmmAbsVariance x ≤ ProbabilityTheory.sampleSumSqDev x / ((n : ℝ) - 1) := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hle : ProbabilityTheory.sampleSumSqDev x / n ≤
      ProbabilityTheory.sampleSumSqDev x / ((n : ℝ) - 1) := by
    exact div_le_div_of_nonneg_left (ProbabilityTheory.sampleSumSqDev_nonneg x) hsub_pos
      (by linarith)
  exact (gmmAbsVariance_le_sampleSumSqDev_div (lt_trans Nat.zero_lt_one hn) x).trans hle

end SampleStatistics

section LogLikelihood

/-- Log-likelihood of `x : Fin n → ℝ` under `symGaussianMixture μ σ`. -/
def gmmLogLik {n : ℕ} (x : Fin n → ℝ) (μ σ : ℝ) : ℝ :=
  ∑ i : Fin n, Real.log
    ((ProbabilityTheory.gaussianPDFReal (-μ) ⟨σ ^ 2, sq_nonneg σ⟩ (x i) +
      ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) / 2)

/-- Unapplied definitional equality for `gmmLogLik`. -/
theorem gmmLogLik_def {n : ℕ} (x : Fin n → ℝ) :
    gmmLogLik x = fun μ σ ↦ ∑ i : Fin n, Real.log
      ((ProbabilityTheory.gaussianPDFReal (-μ) ⟨σ ^ 2, sq_nonneg σ⟩ (x i) +
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) / 2) :=
  (rfl)

/-- Pointwise evaluation of `gmmLogLik`. -/
@[simp]
theorem gmmLogLik_apply {n : ℕ} (x : Fin n → ℝ) (μ σ : ℝ) :
    gmmLogLik x μ σ = ∑ i : Fin n, Real.log
      ((ProbabilityTheory.gaussianPDFReal (-μ) ⟨σ ^ 2, sq_nonneg σ⟩ (x i) +
        ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) / 2) :=
  (rfl)

/-- Mean curve `widehat{μ}_α(x)` parameterized by noise-to-signal ratio `α`. -/
def gmmCurveMu {n : ℕ} (x : Fin n → ℝ) (α : ℝ) : ℝ :=
  (∑ i, x i * Real.tanh (x i / α)) / n

/-- Unapplied definitional equality for `gmmCurveMu`. -/
theorem gmmCurveMu_def {n : ℕ} (x : Fin n → ℝ) :
    gmmCurveMu x = fun α ↦ (∑ i, x i * Real.tanh (x i / α)) / n :=
  (rfl)

/-- Pointwise evaluation of `gmmCurveMu`. -/
@[simp]
theorem gmmCurveMu_apply {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    gmmCurveMu x α = (∑ i, x i * Real.tanh (x i / α)) / n :=
  (rfl)

/-- Variance curve `widehat{σ}_α ^ 2(x) = α * widehat{μ}_α(x)`. -/
def gmmCurveSigmaSq {n : ℕ} (x : Fin n → ℝ) (α : ℝ) : ℝ :=
  α * gmmCurveMu x α

/-- Unapplied definitional equality for `gmmCurveSigmaSq`. -/
theorem gmmCurveSigmaSq_def {n : ℕ} (x : Fin n → ℝ) :
    gmmCurveSigmaSq x = fun α ↦ α * gmmCurveMu x α :=
  (rfl)

/-- Pointwise evaluation of `gmmCurveSigmaSq`. -/
@[simp]
theorem gmmCurveSigmaSq_apply {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    gmmCurveSigmaSq x α = α * gmmCurveMu x α :=
  (rfl)

private theorem mul_tanh_div_abs (y α : ℝ) : |y| * Real.tanh (|y| / α) = y * Real.tanh (y / α) := by
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩
  · rw [hy]
  · rw [hy, neg_div, Real.tanh_neg]
    ring

/-- `gmmCurveMu` is invariant under replacing coordinates by their absolute values. -/
theorem gmmCurveMu_abs {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    gmmCurveMu (fun i ↦ |x i|) α = gmmCurveMu x α := by
  simp only [gmmCurveMu_apply, mul_tanh_div_abs]

/-- `gmmCurveSigmaSq` is invariant under replacing coordinates by their absolute values. -/
theorem gmmCurveSigmaSq_abs {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    gmmCurveSigmaSq (fun i ↦ |x i|) α = gmmCurveSigmaSq x α := by
  rw [gmmCurveSigmaSq_apply, gmmCurveMu_abs, ← gmmCurveSigmaSq_apply]

/-- `gmmCurveMu x α` is nonnegative for `0 ≤ α`. -/
theorem gmmCurveMu_nonneg {n : ℕ} (x : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ gmmCurveMu x α := by
  rw [gmmCurveMu_apply]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n)
  rw [← mul_tanh_div_abs]
  exact mul_nonneg (abs_nonneg _) (Real.tanh_nonneg (div_nonneg (abs_nonneg _) hα))

/-- `gmmCurveSigmaSq x α` is nonnegative for `0 ≤ α`. -/
theorem gmmCurveSigmaSq_nonneg {n : ℕ} (x : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ gmmCurveSigmaSq x α :=
  mul_nonneg hα (gmmCurveMu_nonneg x hα)

/-- Expanded `cosh` representation of `gmmLogLik` for `0 < σ`. -/
theorem gmmLogLik_eq_cosh {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gmmLogLik x μ σ =
      (n : ℝ) * Real.log ((√(2 * π) * σ)⁻¹) - (n : ℝ) * μ ^ 2 / (2 * σ ^ 2) -
        (∑ i, x i ^ 2) / (2 * σ ^ 2) +
          ∑ i, Real.log (Real.cosh (μ * x i / σ ^ 2)) := by
  have hsqrt : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hterm : ∀ i : Fin n,
      Real.log ((ProbabilityTheory.gaussianPDFReal (-μ) v (x i) +
        ProbabilityTheory.gaussianPDFReal μ v (x i)) / 2) =
        Real.log ((√(2 * π) * σ)⁻¹) - (x i ^ 2 + μ ^ 2) / (2 * σ ^ 2) +
          Real.log (Real.cosh (μ * x i / σ ^ 2)) := by
    intro i
    have hnorm_pos : 0 < (√(2 * π) * σ)⁻¹ := by positivity
    have hexp_pos : 0 < Real.exp (-(x i ^ 2 + μ ^ 2) / (2 * σ ^ 2)) := Real.exp_pos _
    have hcosh_pos : 0 < Real.cosh (μ * x i / σ ^ 2) := Real.cosh_pos _
    have hinner :
        (ProbabilityTheory.gaussianPDFReal (-μ) v (x i) +
          ProbabilityTheory.gaussianPDFReal μ v (x i)) / 2 =
          (√(2 * π) * σ)⁻¹ * Real.exp (-(x i ^ 2 + μ ^ 2) / (2 * σ ^ 2)) *
            Real.cosh (μ * x i / σ ^ 2) := by
      simp only [ProbabilityTheory.gaussianPDFReal_def, hv, hsqrt]
      have h1 : -(x i - -μ) ^ 2 / (2 * σ ^ 2) =
          -(x i ^ 2 + μ ^ 2) / (2 * σ ^ 2) + -(μ * x i / σ ^ 2) := by
        field_simp; ring
      have h2 : -(x i - μ) ^ 2 / (2 * σ ^ 2) =
          -(x i ^ 2 + μ ^ 2) / (2 * σ ^ 2) + μ * x i / σ ^ 2 := by
        field_simp; ring
      rw [h1, h2, Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    rw [hinner, Real.log_mul (mul_pos hnorm_pos hexp_pos).ne' hcosh_pos.ne',
      Real.log_mul hnorm_pos.ne' hexp_pos.ne', Real.log_exp]
    ring
  rw [gmmLogLik_apply]
  change ∑ i : Fin n, Real.log ((ProbabilityTheory.gaussianPDFReal (-μ) v (x i) +
      ProbabilityTheory.gaussianPDFReal μ v (x i)) / 2) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_split : (∑ i : Fin n, (x i ^ 2 + μ ^ 2) / (2 * σ ^ 2)) =
      (∑ i : Fin n, x i ^ 2) / (2 * σ ^ 2) + (n : ℝ) * μ ^ 2 / (2 * σ ^ 2) := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    ring
  rw [hsum_split]
  ring

/-- Partial derivative of `gmmLogLik` with respect to `μ` at `0 < σ`. -/
theorem hasDerivAt_gmmLogLik_mu {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun m ↦ gmmLogLik x m σ)
      (-(n : ℝ) * μ / σ ^ 2 + (∑ i, x i * Real.tanh (μ * x i / σ ^ 2)) / σ ^ 2) μ := by
  have heq : (fun m ↦ gmmLogLik x m σ) =
      fun m ↦ (n : ℝ) * Real.log ((√(2 * π) * σ)⁻¹) - (n : ℝ) * m ^ 2 / (2 * σ ^ 2) -
        (∑ i, x i ^ 2) / (2 * σ ^ 2) + ∑ i, Real.log (Real.cosh (m * x i / σ ^ 2)) := by
    ext m
    exact gmmLogLik_eq_cosh x m hσ
  rw [heq]
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (n : ℝ) * Real.log ((√(2 * π) * σ)⁻¹)) 0 μ :=
    hasDerivAt_const μ _
  have hd2 : HasDerivAt (fun m ↦ (n : ℝ) * m ^ 2 / (2 * σ ^ 2)) ((n : ℝ) * μ / σ ^ 2) μ := by
    have hpow : HasDerivAt (fun m : ℝ ↦ m ^ 2) (2 * μ) μ := by
      simpa using hasDerivAt_pow 2 μ
    refine ((hpow.const_mul (n : ℝ)).div_const (2 * σ ^ 2)).congr_deriv ?_
    field_simp
  have hd3 : HasDerivAt (fun _ : ℝ ↦ (∑ i, x i ^ 2) / (2 * σ ^ 2)) 0 μ :=
    hasDerivAt_const μ _
  have hd4 : HasDerivAt (fun m : ℝ ↦ ∑ i : Fin n, Real.log (Real.cosh (m * x i / σ ^ 2)))
      (∑ i : Fin n, Real.tanh (μ * x i / σ ^ 2) * (x i / σ ^ 2)) μ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have harg : HasDerivAt (fun m : ℝ ↦ m * x i / σ ^ 2) (x i / σ ^ 2) μ := by
      have hid : HasDerivAt (fun m : ℝ ↦ m) 1 μ := hasDerivAt_id μ
      simpa [one_mul] using (hid.mul_const (x i)).div_const (σ ^ 2)
    have hcomp := HasDerivAt.comp (x := μ)
      (Real.hasDerivAt_log_cosh (μ * x i / σ ^ 2)) harg
    exact hcomp
  refine (((hd1.sub hd2).sub hd3).add hd4).congr_deriv ?_
  simp only [zero_sub, sub_zero, Finset.sum_div]
  have hsum : (∑ i : Fin n, Real.tanh (μ * x i / σ ^ 2) * (x i / σ ^ 2)) =
      ∑ i : Fin n, x i * Real.tanh (μ * x i / σ ^ 2) / σ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Partial derivative of `gmmLogLik` with respect to `σ` at `0 < σ`. -/
theorem hasDerivAt_gmmLogLik_sigma {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s ↦ gmmLogLik x μ s)
      (-(n : ℝ) / σ + (n : ℝ) * μ ^ 2 / σ ^ 3 + (∑ i, x i ^ 2) / σ ^ 3 -
        2 * μ / σ ^ 3 * ∑ i, x i * Real.tanh (μ * x i / σ ^ 2)) σ := by
  let g : ℝ → ℝ := fun s ↦
    (n : ℝ) * Real.log ((√(2 * π) * s)⁻¹) - (n : ℝ) * μ ^ 2 / (2 * s ^ 2) -
      (∑ i, x i ^ 2) / (2 * s ^ 2) + ∑ i, Real.log (Real.cosh (μ * x i / s ^ 2))
  have hev : (fun s ↦ gmmLogLik x μ s) =ᶠ[nhds σ] g := by
    filter_upwards [Ioi_mem_nhds hσ] with s hs
    exact gmmLogLik_eq_cosh x μ hs
  have hsqrt_pos : (0 : ℝ) < √(2 * π) := by positivity
  have hden_pos : 0 < √(2 * π) * σ := mul_pos hsqrt_pos hσ
  have hinv_pos : 0 < (√(2 * π) * σ)⁻¹ := inv_pos.mpr hden_pos
  have hd1 : HasDerivAt (fun s ↦ (n : ℝ) * Real.log ((√(2 * π) * s)⁻¹)) (-(n : ℝ) / σ) σ := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (√(2 * π) * s)⁻¹)
        (-(√(2 * π) * 1) / (√(2 * π) * σ) ^ 2) σ :=
      ((hasDerivAt_id σ).const_mul √(2 * π)).inv hden_pos.ne'
    have hlog := hmul.log hinv_pos.ne'
    refine (hlog.const_mul (n : ℝ)).congr_deriv ?_
    field_simp
  have hd2 : HasDerivAt (fun s ↦ (n : ℝ) * μ ^ 2 / (2 * s ^ 2))
      (-(n : ℝ) * μ ^ 2 / σ ^ 3) σ := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    have hinv := (hsq.const_mul (2 : ℝ)).inv (mul_pos (by norm_num) (pow_pos hσ 2)).ne'
    have hfun : (fun s : ℝ ↦ (n : ℝ) * μ ^ 2 / (2 * s ^ 2)) =
        fun s : ℝ ↦ (n : ℝ) * μ ^ 2 * (2 * s ^ 2)⁻¹ := by
      ext s; ring
    rw [hfun]
    refine (hinv.const_mul ((n : ℝ) * μ ^ 2)).congr_deriv ?_
    field_simp
  have hd3 : HasDerivAt (fun s ↦ (∑ i, x i ^ 2) / (2 * s ^ 2))
      (-(∑ i, x i ^ 2) / σ ^ 3) σ := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    have hinv := (hsq.const_mul (2 : ℝ)).inv (mul_pos (by norm_num) (pow_pos hσ 2)).ne'
    have hfun : (fun s : ℝ ↦ (∑ i, x i ^ 2) / (2 * s ^ 2)) =
        fun s : ℝ ↦ (∑ i, x i ^ 2) * (2 * s ^ 2)⁻¹ := by
      ext s; ring
    rw [hfun]
    refine (hinv.const_mul (∑ i, x i ^ 2)).congr_deriv ?_
    field_simp
  have hd4 : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, Real.log (Real.cosh (μ * x i / s ^ 2)))
      (∑ i : Fin n, Real.tanh (μ * x i / σ ^ 2) * (-(2 * μ * x i) / σ ^ 3)) σ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    have harg : HasDerivAt (fun s : ℝ ↦ μ * x i / s ^ 2) (-(2 * μ * x i) / σ ^ 3) σ := by
      have hfun : (fun s : ℝ ↦ μ * x i / s ^ 2) = fun s : ℝ ↦ μ * x i * (s ^ 2)⁻¹ := by
        ext s; ring
      rw [hfun]
      refine ((hsq.inv (pow_ne_zero 2 hσ.ne')).const_mul (μ * x i)).congr_deriv ?_
      field_simp
    exact HasDerivAt.comp (x := σ) (Real.hasDerivAt_log_cosh (μ * x i / σ ^ 2)) harg
  have hdg : HasDerivAt g (-(n : ℝ) / σ - -(n : ℝ) * μ ^ 2 / σ ^ 3 -
      -(∑ i, x i ^ 2) / σ ^ 3 +
        ∑ i : Fin n, Real.tanh (μ * x i / σ ^ 2) * (-(2 * μ * x i) / σ ^ 3)) σ :=
    ((hd1.sub hd2).sub hd3).add hd4
  refine (hdg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsum : (∑ i : Fin n, Real.tanh (μ * x i / σ ^ 2) * (-(2 * μ * x i) / σ ^ 3)) =
      -(2 * μ / σ ^ 3 * ∑ i : Fin n, x i * Real.tanh (μ * x i / σ ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Characterization of interior stationary points of `gmmLogLik` via the `(α, μ, σ^2)` curves. -/
theorem gmmLogLik_deriv_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    (deriv (fun m ↦ gmmLogLik x m σ) μ = 0 ∧ deriv (fun s ↦ gmmLogLik x μ s) σ = 0) ↔
      let α := σ ^ 2 / μ
      μ = gmmCurveMu x α ∧ σ ^ 2 = gmmCurveSigmaSq x α ∧ μ ^ 2 + σ ^ 2 = gmmSecondMoment x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdm := (hasDerivAt_gmmLogLik_mu x μ hσ).deriv
  have hds := (hasDerivAt_gmmLogLik_sigma x μ hσ).deriv
  rw [hdm, hds]
  set α := σ ^ 2 / μ
  have hα_arg : ∀ i : Fin n, μ * x i / σ ^ 2 = x i / α := fun i ↦ by
    dsimp [α]
    field_simp
  simp_rw [hα_arg]
  set T : ℝ := ∑ i : Fin n, x i * Real.tanh (x i / α)
  have hT_mu : gmmCurveMu x α = T / n := rfl
  have hT_sig : gmmCurveSigmaSq x α = α * (T / n) := rfl
  constructor
  · rintro ⟨hm0, hs0⟩
    have hT_eq : T = (n : ℝ) * μ := by
      have hm0' : (-(n : ℝ) * μ + T) / σ ^ 2 = 0 := by
        simpa [add_div, neg_mul] using hm0
      rcases div_eq_zero_iff.mp hm0' with hnum | hden
      · linarith
      · exact absurd hden (pow_ne_zero 2 hσ.ne')
    have hmu_eq : μ = gmmCurveMu x α := by
      rw [hT_mu, hT_eq, mul_div_cancel_left₀ _ hn_pos.ne']
    have hsig_eq : σ ^ 2 = gmmCurveSigmaSq x α := by
      rw [hT_sig, ← hT_mu, ← hmu_eq]
      dsimp [α]
      field_simp
    have hsum_eq : μ ^ 2 + σ ^ 2 = gmmSecondMoment x := by
      rw [gmmSecondMoment_apply]
      have hs0' : (-(n : ℝ) * σ ^ 2 + (n : ℝ) * μ ^ 2 + ∑ i, x i ^ 2 - 2 * μ * T) / σ ^ 3 = 0 := by
        convert hs0 using 1
        field_simp
      rcases div_eq_zero_iff.mp hs0' with hnum | hden
      · rw [hT_eq] at hnum
        have hsum_sq : ∑ i : Fin n, x i ^ 2 = (n : ℝ) * (μ ^ 2 + σ ^ 2) := by linarith
        rw [hsum_sq, mul_div_cancel_left₀ _ hn_pos.ne']
      · exact absurd hden (pow_ne_zero 3 hσ.ne')
    exact ⟨hmu_eq, hsig_eq, hsum_eq⟩
  · rintro ⟨hmu_eq, _, hsum_eq⟩
    have hT_eq : T = (n : ℝ) * μ := by
      rw [hmu_eq, hT_mu, mul_div_cancel₀ _ hn_pos.ne']
    have hsum_sq : ∑ i : Fin n, x i ^ 2 = (n : ℝ) * (μ ^ 2 + σ ^ 2) := by
      rw [hsum_eq, gmmSecondMoment_apply, mul_div_cancel₀ _ hn_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [hT_eq]
      field_simp
      ring
    · rw [hT_eq, hsum_sq]
      field_simp
      ring

end LogLikelihood

section JointMLSolution

/-- Circle-intersection curve `√(sinf2 + α ^ 2 / 4) - α / 2` for joint ML estimation. -/
def gmmCircleCurve (sinf2 α : ℝ) : ℝ :=
  Real.sqrt (sinf2 + α ^ 2 / 4) - α / 2

/-- Unapplied definitional equality for `gmmCircleCurve`. -/
theorem gmmCircleCurve_def (sinf2 : ℝ) :
    gmmCircleCurve sinf2 = fun α ↦ Real.sqrt (sinf2 + α ^ 2 / 4) - α / 2 :=
  (rfl)

/-- Pointwise evaluation of `gmmCircleCurve`. -/
@[simp]
theorem gmmCircleCurve_apply (sinf2 α : ℝ) :
    gmmCircleCurve sinf2 α = Real.sqrt (sinf2 + α ^ 2 / 4) - α / 2 :=
  (rfl)

/-- Reduction of the joint ML curve-circle system to `gmmCurveMu x α = gmmCircleCurve ... α`. -/
theorem gmmCurveMu_sq_add_sigmaSq_eq_iff {n : ℕ} (x : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) :
    gmmCurveMu x α ^ 2 + gmmCurveSigmaSq x α = gmmSecondMoment x ↔
      gmmCurveMu x α = gmmCircleCurve (gmmSecondMoment x) α := by
  rw [gmmCurveSigmaSq_apply, gmmCircleCurve_apply]
  have hm : 0 ≤ gmmCurveMu x α := gmmCurveMu_nonneg x hα.le
  have hs : 0 ≤ gmmSecondMoment x := gmmSecondMoment_nonneg x
  have hmα : 0 ≤ gmmCurveMu x α + α / 2 := by linarith
  have hrad : 0 ≤ gmmSecondMoment x + α ^ 2 / 4 := by positivity
  constructor
  · intro h
    have hsq : (gmmCurveMu x α + α / 2) ^ 2 = gmmSecondMoment x + α ^ 2 / 4 := by linarith
    have hsqrt := congr_arg Real.sqrt hsq
    rw [Real.sqrt_sq hmα] at hsqrt
    linarith
  · intro h
    have h1 : gmmCurveMu x α + α / 2 = √(gmmSecondMoment x + α ^ 2 / 4) := by linarith
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h1
    rw [Real.sq_sqrt hrad] at hsq
    linarith

/-- `gmmCurveMu x` is antitone on `(0, ∞)`. -/
theorem antitoneOn_gmmCurveMu {n : ℕ} (x : Fin n → ℝ) :
    AntitoneOn (gmmCurveMu x) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ _ hle
  have h₁ : 0 < α₁ := hα₁
  rw [gmmCurveMu_apply, gmmCurveMu_apply]
  have hterm : ∀ i, x i * Real.tanh (x i / α₂) ≤ x i * Real.tanh (x i / α₁) := fun i ↦ by
    rw [← mul_tanh_div_abs (x i) α₂, ← mul_tanh_div_abs (x i) α₁]
    exact mul_le_mul_of_nonneg_left
      (Real.tanh_strictMono.monotone (div_le_div_of_nonneg_left (abs_nonneg _) h₁ hle))
      (abs_nonneg _)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)

/-- `gmmCircleCurve sinf2` is antitone on `[0, ∞)` when `0 ≤ sinf2`. -/
theorem antitoneOn_gmmCircleCurve {sinf2 : ℝ} (hs : 0 ≤ sinf2) :
    AntitoneOn (gmmCircleCurve sinf2) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ _ hle
  have h₁ : 0 ≤ α₁ := hα₁
  rw [gmmCircleCurve_apply, gmmCircleCurve_apply]
  have hrad1 : 0 ≤ sinf2 + α₁ ^ 2 / 4 := by positivity
  have hbound : α₁ / 2 ≤ √(sinf2 + α₁ ^ 2 / 4) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hdiff : 0 ≤ (α₂ - α₁) / 2 := by linarith
  have hsqrt_le : √(sinf2 + α₂ ^ 2 / 4) ≤ √(sinf2 + α₁ ^ 2 / 4) + (α₂ - α₁) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : √(sinf2 + α₁ ^ 2 / 4) ^ 2 = sinf2 + α₁ ^ 2 / 4 := Real.sq_sqrt hrad1
    nlinarith
  linarith

/-- `gmmCircleCurve sinf2` is strictly antitone on `[0, ∞)` when `0 < sinf2`. -/
theorem strictAntiOn_gmmCircleCurve {sinf2 : ℝ} (hs : 0 < sinf2) :
    StrictAntiOn (gmmCircleCurve sinf2) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ _ hlt
  have h₁ : 0 ≤ α₁ := hα₁
  rw [gmmCircleCurve_apply, gmmCircleCurve_apply]
  have hrad1 : 0 ≤ sinf2 + α₁ ^ 2 / 4 := by positivity
  have hbound : α₁ / 2 < √(sinf2 + α₁ ^ 2 / 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have hdiff : 0 < (α₂ - α₁) / 2 := by linarith
  have hsqrt_lt : √(sinf2 + α₂ ^ 2 / 4) < √(sinf2 + α₁ ^ 2 / 4) + (α₂ - α₁) / 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hsq1 : √(sinf2 + α₁ ^ 2 / 4) ^ 2 = sinf2 + α₁ ^ 2 / 4 := Real.sq_sqrt hrad1
    nlinarith
  linarith

/-- Pointwise upper bound `gmmCurveMu x α ≤ gmmAbsMean x`. -/
theorem gmmCurveMu_le_gmmAbsMean {n : ℕ} (x : Fin n → ℝ) (α : ℝ) :
    gmmCurveMu x α ≤ gmmAbsMean x := by
  rw [gmmCurveMu_apply, gmmAbsMean_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
  rw [← mul_tanh_div_abs]
  calc
    |x i| * Real.tanh (|x i| / α) ≤ |x i| * 1 :=
      mul_le_mul_of_nonneg_left (Real.tanh_lt_one _).le (abs_nonneg _)
    _ = |x i| := mul_one _

/-- At `α_l = gmmAbsVariance x / gmmAbsMean x`, `gmmCircleCurve` equals `gmmAbsMean x`. -/
theorem gmmCircleCurve_alpha_l {n : ℕ} (x : Fin n → ℝ) (hμ₀ : 0 < gmmAbsMean x) :
    gmmCircleCurve (gmmSecondMoment x) (gmmAbsVariance x / gmmAbsMean x) = gmmAbsMean x := by
  rw [gmmCircleCurve_apply, gmmAbsVariance_apply]
  set μ₀ := gmmAbsMean x
  set s₂ := gmmSecondMoment x
  set αl := (s₂ - μ₀ ^ 2) / μ₀
  have hrad : s₂ + αl ^ 2 / 4 = (μ₀ + αl / 2) ^ 2 := by
    dsimp [αl]
    field_simp
    ring
  have hpos : 0 ≤ μ₀ + αl / 2 := by
    have hvar : 0 ≤ s₂ - μ₀ ^ 2 := gmmAbsVariance_nonneg x
    have hαl : 0 ≤ αl := div_nonneg hvar hμ₀.le
    linarith
  rw [hrad, Real.sqrt_sq hpos]
  ring

/-- Lower bound `gmmAbsVariance x / gmmAbsMean x ≤ α` for any finite positive solution `α`. -/
theorem gmmJointML_alpha_ge {n : ℕ} (x : Fin n → ℝ) (hμ₀ : 0 < gmmAbsMean x)
    {α : ℝ} (hα : 0 < α) (hsol : gmmCurveMu x α = gmmCircleCurve (gmmSecondMoment x) α) :
    gmmAbsVariance x / gmmAbsMean x ≤ α := by
  have hs₂ : 0 < gmmSecondMoment x :=
    lt_of_lt_of_le (pow_pos hμ₀ 2) (gmmAbsMean_sq_le_gmmSecondMoment x)
  have hαl_nonneg : 0 ≤ gmmAbsVariance x / gmmAbsMean x :=
    div_nonneg (gmmAbsVariance_nonneg x) hμ₀.le
  have hle : gmmCircleCurve (gmmSecondMoment x) α ≤
      gmmCircleCurve (gmmSecondMoment x) (gmmAbsVariance x / gmmAbsMean x) := by
    rw [← hsol, gmmCircleCurve_alpha_l x hμ₀]
    exact gmmCurveMu_le_gmmAbsMean x α
  by_contra hlt
  push Not at hlt
  have hstrict := strictAntiOn_gmmCircleCurve hs₂ hα.le hαl_nonneg hlt
  linarith

/-- Variance bounds for the degenerate joint ML pair `(0, √(gmmSecondMoment x))`. -/
theorem gmmJointML_sigmaSq_bounds_no_sol {n : ℕ} (x : Fin n → ℝ) :
    gmmAbsVariance x ≤ (Real.sqrt (gmmSecondMoment x)) ^ 2 ∧
      (Real.sqrt (gmmSecondMoment x)) ^ 2 ≤ gmmSecondMoment x := by
  rw [Real.sq_sqrt (gmmSecondMoment_nonneg x)]
  exact ⟨gmmAbsVariance_le_gmmSecondMoment x, le_rfl⟩

/-- Variance bounds for a finite positive joint ML solution `α > 0`. -/
theorem gmmJointML_sigmaSq_bounds_sol {n : ℕ} (x : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (hsol : gmmCurveMu x α = gmmCircleCurve (gmmSecondMoment x) α) :
    gmmAbsVariance x ≤ gmmCurveSigmaSq x α ∧ gmmCurveSigmaSq x α ≤ gmmSecondMoment x := by
  have hsum : gmmCurveMu x α ^ 2 + gmmCurveSigmaSq x α = gmmSecondMoment x :=
    (gmmCurveMu_sq_add_sigmaSq_eq_iff x hα).mpr hsol
  have hmu_le : gmmCurveMu x α ≤ gmmAbsMean x := gmmCurveMu_le_gmmAbsMean x α
  have hmu_sq : gmmCurveMu x α ^ 2 ≤ gmmAbsMean x ^ 2 :=
    pow_le_pow_left₀ (gmmCurveMu_nonneg x hα.le) hmu_le 2
  refine ⟨?_, ?_⟩
  · rw [gmmAbsVariance_apply]
    linarith
  · have hsq_nonneg : 0 ≤ gmmCurveMu x α ^ 2 := sq_nonneg _
    linarith

/-- Square-root variance bounds for a finite positive joint ML solution `α > 0`. -/
theorem gmmJointML_sqrt_sigmaSq_bounds_sol {n : ℕ} (x : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (hsol : gmmCurveMu x α = gmmCircleCurve (gmmSecondMoment x) α) :
    gmmAbsVariance x ≤ (Real.sqrt (gmmCurveSigmaSq x α)) ^ 2 ∧
      (Real.sqrt (gmmCurveSigmaSq x α)) ^ 2 ≤ gmmSecondMoment x := by
  rw [Real.sq_sqrt (gmmCurveSigmaSq_nonneg x hα.le)]
  exact gmmJointML_sigmaSq_bounds_sol x hα hsol

end JointMLSolution

end Papers.arxiv_2412_17646
