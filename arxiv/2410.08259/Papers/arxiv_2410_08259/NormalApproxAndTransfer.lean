module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.ContinuousMapping
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2410_08259.MixtureAndNIG
public import Papers.arxiv_2410_08259.RisingEdgesAndPhases
public import Papers.arxiv_2410_08259.VolatilityRecovery

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Process.HittingTime

/-!
# Normal Approximation and the Jitter Transfer Principle

This module formalizes Section 2.3 (Theorem 2, `thm:normal_approx`), Section 2.4 (Corollary 3,
`cor:transfer`, and Remarks 2–3), and Appendix A.3–A.4 of David Lubicz and Maciej Skorski,
*Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based
TRNGs* (`arXiv:2410.08259v1`):
* Reduced jitter parameters, fourth-order CGF expansion, and uniform standardized CGF error bound.
* Theorem 2 (`thm:normal_approx`): uniform CGF/MGF convergence and Gaussian weak convergence.
* Corollary 3 (`cor:transfer`, Jitter Transfer Principle), Appendix A.3 mean/variance equivalence,
  and Remarks 2–3 (period-jitter and time-jitter transfer).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_08259

open TauCeti.Probability

/-! ### Section 1: Reduced Parameters, CGF Remainder Expansion, and Uniform Error Bound -/

/-- Mean one-cycle phase increment `μ = f₁ / f₀` (`main.tex`, Theorem 2, line 206). -/
def phaseIncrementMean (f₀ f₁ : ℝ) : ℝ := f₁ / f₀
/-- Standard deviation `v = √(σ₁² / f₀ + f₁² σ₀² / f₀³)` (`main.tex`, Theorem 2, line 206). -/
def phaseIncrementStd (f₀ σ₀ f₁ σ₁ : ℝ) : ℝ := √(σ₁ ^ 2 / f₀ + f₁ ^ 2 * σ₀ ^ 2 / f₀ ^ 3)
/-- Reduced oscillator jitter parameter `h_i = σ_i / √f_i` (`main.tex`, Appendix A.4, line 798). -/
def reducedJitter (f σ : ℝ) : ℝ := σ / √f
/-- Quadratic CGF argument `x = μ h₀² (h₁² s² + 2 s)` (`main.tex`, Appendix A.4, line 806). -/
def cgfArgX (f₀ σ₀ f₁ σ₁ s : ℝ) : ℝ :=
  phaseIncrementMean f₀ f₁ * (reducedJitter f₀ σ₀) ^ 2 * ((reducedJitter f₁ σ₁) ^ 2 * s ^ 2 + 2 * s)
/-- Third-order square-root Taylor remainder `r(x) = (1 - √(1 - x) - x / 2 - x² / 8) / x³`
for `x ≠ 0` and `1 / 16` at `x = 0` (`main.tex`, Appendix A.4, line 813). -/
def sqrtRemainderR (x : ℝ) : ℝ :=
  if x = 0 then 1 / 16 else (1 - √(1 - x) - x / 2 - x ^ 2 / 8) / x ^ 3
/-- Law of the standardized one-cycle phase increment `(Z - μ) / v` (`main.tex`, line 212). -/
def standardizedPhaseIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) : Measure ℝ :=
  (phaseIncrementLaw f₀ σ₀ f₁ σ₁).map
    (fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁)
/-- Mean of `Φ₁(T_k)`: `ϕ₁ + (k - ϕ₀) f₁ / f₀` (`main.tex`, Corollary 1 & Appendix A.3). -/
def sampledPhaseMean (ϕ₀ f₀ ϕ₁ f₁ k : ℝ) : ℝ := ϕ₁ + (k - ϕ₀) * (f₁ / f₀)
/-- Standard deviation of `Φ₁(T_k)`: `√((f₁² / f₀³)(k - ϕ₀) σ₀² + (k - ϕ₀) σ₁² / f₀)`. -/
def sampledPhaseStd (ϕ₀ f₀ σ₀ f₁ σ₁ k : ℝ) : ℝ :=
  √((f₁ ^ 2 / f₀ ^ 3) * (k - ϕ₀) * σ₀ ^ 2 + (k - ϕ₀) * (σ₁ ^ 2 / f₀))
/-- Standardized law of the sampled phase `Φ₁(T_k)` (`main.tex`, Appendix A.3, line 794). -/
def standardizedSampledPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) : Measure ℝ :=
  (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k).map
    (fun x ↦ (x - sampledPhaseMean ϕ₀ f₀ ϕ₁ f₁ k) / sampledPhaseStd ϕ₀ f₀ σ₀ f₁ σ₁ k)

theorem phaseIncrementMean_def (f₀ f₁ : ℝ) : phaseIncrementMean f₀ f₁ = f₁ / f₀ := rfl
theorem phaseIncrementStd_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    phaseIncrementStd f₀ σ₀ f₁ σ₁ = √(σ₁ ^ 2 / f₀ + f₁ ^ 2 * σ₀ ^ 2 / f₀ ^ 3) := rfl
theorem reducedJitter_def (f σ : ℝ) : reducedJitter f σ = σ / √f := rfl
theorem cgfArgX_def (f₀ σ₀ f₁ σ₁ s : ℝ) :
    cgfArgX f₀ σ₀ f₁ σ₁ s = phaseIncrementMean f₀ f₁ * (reducedJitter f₀ σ₀) ^ 2 *
      ((reducedJitter f₁ σ₁) ^ 2 * s ^ 2 + 2 * s) := rfl
theorem sqrtRemainderR_def (x : ℝ) :
    sqrtRemainderR x = if x = 0 then 1 / 16 else (1 - √(1 - x) - x / 2 - x ^ 2 / 8) / x ^ 3 := rfl
theorem standardizedPhaseIncrementLaw_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁ = (phaseIncrementLaw f₀ σ₀ f₁ σ₁).map
      (fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁) := rfl
theorem sampledPhaseMean_def (ϕ₀ f₀ ϕ₁ f₁ k : ℝ) :
    sampledPhaseMean ϕ₀ f₀ ϕ₁ f₁ k = ϕ₁ + (k - ϕ₀) * (f₁ / f₀) := rfl
theorem sampledPhaseStd_def (ϕ₀ f₀ σ₀ f₁ σ₁ k : ℝ) :
    sampledPhaseStd ϕ₀ f₀ σ₀ f₁ σ₁ k =
      √((f₁ ^ 2 / f₀ ^ 3) * (k - ϕ₀) * σ₀ ^ 2 + (k - ϕ₀) * (σ₁ ^ 2 / f₀)) := rfl
theorem standardizedSampledPhaseLaw_def (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) :
    standardizedSampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k =
      (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k).map
        (fun x ↦ (x - sampledPhaseMean ϕ₀ f₀ ϕ₁ f₁ k) / sampledPhaseStd ϕ₀ f₀ σ₀ f₁ σ₁ k) := rfl

/-- For `0 < f₀` and `0 < σ₀`, `phaseIncrementLaw f₀ σ₀ f₁ σ₁` is a probability measure. -/
theorem isProbabilityMeasure_phaseIncrementLaw {f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (f₁ σ₁ : ℝ) : IsProbabilityMeasure (phaseIncrementLaw f₀ σ₀ f₁ σ₁) := by
  have := isProbabilityMeasure_inverseGaussianMeasure (one_div_pos.mpr hf₀)
    (one_div_pos.mpr (sq_pos_of_pos hσ₀))
  rw [phaseIncrementLaw_def]; infer_instance
/-- For `0 < f₀`, `0 < σ₀`, and `ϕ₀ < k`, `sampledPhaseLaw` is a probability measure. -/
theorem isProbabilityMeasure_sampledPhaseLaw {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) : IsProbabilityMeasure (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) := by
  have := isProbabilityMeasure_inverseGaussianMeasure (div_pos (sub_pos.mpr hk) hf₀)
    (div_pos (sq_pos_of_pos (sub_pos.mpr hk)) (sq_pos_of_pos hσ₀))
  rw [sampledPhaseLaw_def]; infer_instance
/-- For `0 < f₀` and `0 < σ₀`, `standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁` is a probability
measure. -/
theorem isProbabilityMeasure_standardizedPhaseIncrementLaw {f₀ σ₀ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (f₁ σ₁ : ℝ) :
    IsProbabilityMeasure (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) := by
  have := isProbabilityMeasure_phaseIncrementLaw hf₀ hσ₀ f₁ σ₁
  rw [standardizedPhaseIncrementLaw_def]; infer_instance
/-- For `0 < f₀`, `0 < σ₀`, and `ϕ₀ < k`, `standardizedSampledPhaseLaw` is a probability
measure. -/
theorem isProbabilityMeasure_standardizedSampledPhaseLaw {ϕ₀ f₀ σ₀ k : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) :
    IsProbabilityMeasure (standardizedSampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) := by
  have := isProbabilityMeasure_sampledPhaseLaw hf₀ hσ₀ hk ϕ₁ f₁ σ₁
  rw [standardizedSampledPhaseLaw_def]; infer_instance
/-- Positivity of `phaseIncrementMean` for positive frequencies. -/
theorem phaseIncrementMean_pos {f₀ f₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    0 < phaseIncrementMean f₀ f₁ := div_pos hf₁ hf₀
/-- Nonnegativity of `phaseIncrementStd`. -/
theorem phaseIncrementStd_nonneg (f₀ σ₀ f₁ σ₁ : ℝ) : 0 ≤ phaseIncrementStd f₀ σ₀ f₁ σ₁ :=
  Real.sqrt_nonneg _
/-- Positivity of `phaseIncrementStd` for `0 < f₀` and `0 < σ₁`. -/
theorem phaseIncrementStd_pos {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hσ₁ : 0 < σ₁) :
    0 < phaseIncrementStd f₀ σ₀ f₁ σ₁ := by
  rw [phaseIncrementStd_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hσ₁) hf₀)
    (by positivity))
/-- Square of `phaseIncrementStd` for `0 < f₀`. -/
theorem phaseIncrementStd_sq {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) :
    (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 = σ₁ ^ 2 / f₀ + f₁ ^ 2 * σ₀ ^ 2 / f₀ ^ 3 := by
  rw [phaseIncrementStd_def, Real.sq_sqrt (by positivity)]
/-- Positivity of `reducedJitter` for `0 < f` and `0 < σ`. -/
theorem reducedJitter_pos {f σ : ℝ} (hf : 0 < f) (hσ : 0 < σ) : 0 < reducedJitter f σ :=
  div_pos hσ (Real.sqrt_pos.mpr hf)
/-- Nonnegativity of `reducedJitter` for `0 ≤ σ`. -/
theorem reducedJitter_nonneg {f σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ reducedJitter f σ :=
  div_nonneg hσ (Real.sqrt_nonneg f)
/-- Square of `reducedJitter`: `(σ / √f) ^ 2 = σ ^ 2 / f` for `0 < f`. -/
theorem reducedJitter_sq {f : ℝ} (hf : 0 < f) (σ : ℝ) : (reducedJitter f σ) ^ 2 = σ ^ 2 / f := by
  rw [reducedJitter_def, div_pow, Real.sq_sqrt hf.le]

/-- **Appendix A.4 Variance Factorization** (`main.tex`, Eq. (35), line 817). -/
theorem phaseIncrementStd_sq_eq_reduced {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 = phaseIncrementMean f₀ f₁ *
      ((reducedJitter f₀ σ₀) ^ 2 * phaseIncrementMean f₀ f₁ + (reducedJitter f₁ σ₁) ^ 2) := by
  rw [phaseIncrementStd_sq hf₀, phaseIncrementMean_def, reducedJitter_sq hf₀, reducedJitter_sq hf₁]
  field_simp [hf₀.ne', hf₁.ne']; ring
/-- **Appendix A.4 First Reduced-Jitter Inequality** (`main.tex`, line 819). -/
theorem reducedJitter_zero_sq_le {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    (reducedJitter f₀ σ₀) ^ 2 ≤
      (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 / (phaseIncrementMean f₀ f₁) ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos (phaseIncrementMean_pos hf₀ hf₁)),
    phaseIncrementStd_sq_eq_reduced hf₀ hf₁]
  have : 0 < phaseIncrementMean f₀ f₁ := phaseIncrementMean_pos hf₀ hf₁
  linarith [show 0 ≤ phaseIncrementMean f₀ f₁ * (reducedJitter f₁ σ₁) ^ 2 by positivity]
/-- **Appendix A.4 Second Reduced-Jitter Inequality** (`main.tex`, line 819). -/
theorem reducedJitter_one_sq_le {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    (reducedJitter f₁ σ₁) ^ 2 ≤
      (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 / phaseIncrementMean f₀ f₁ := by
  rw [le_div_iff₀ (phaseIncrementMean_pos hf₀ hf₁), phaseIncrementStd_sq_eq_reduced hf₀ hf₁,
    mul_comm (phaseIncrementMean f₀ f₁)]
  linarith [show 0 ≤ (reducedJitter f₀ σ₀) ^ 2 * (phaseIncrementMean f₀ f₁) ^ 2 by positivity]

private lemma mul_reducedJitter_zero_le_std {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) :
    phaseIncrementMean f₀ f₁ * reducedJitter f₀ σ₀ ≤ phaseIncrementStd f₀ σ₀ f₁ σ₁ := by
  have hμ : 0 < phaseIncrementMean f₀ f₁ := phaseIncrementMean_pos hf₀ hf₁
  have h := (le_div_iff₀ (sq_pos_of_pos hμ)).mp
    (reducedJitter_zero_sq_le (σ₀ := σ₀) (σ₁ := σ₁) hf₀ hf₁)
  have hpos : 0 ≤ phaseIncrementMean f₀ f₁ * reducedJitter f₀ σ₀ :=
    mul_nonneg hμ.le (reducedJitter_pos hf₀ hσ₀).le
  simpa [Real.sqrt_sq hpos, Real.sqrt_sq (phaseIncrementStd_nonneg f₀ σ₀ f₁ σ₁)] using
    Real.sqrt_le_sqrt (by linarith : (phaseIncrementMean f₀ f₁ * reducedJitter f₀ σ₀) ^ 2 ≤
      (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2)
private lemma mul_reducedJitter_one_sq_le_std_sq {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    phaseIncrementMean f₀ f₁ * (reducedJitter f₁ σ₁) ^ 2 ≤ (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 := by
  have h := (le_div_iff₀ (phaseIncrementMean_pos hf₀ hf₁)).mp
    (reducedJitter_one_sq_le (σ₀ := σ₀) (σ₁ := σ₁) hf₀ hf₁)
  linarith

/-- **Appendix A.4 Quadratic CGF Argument Bound** (`main.tex`, line 819). -/
theorem abs_cgfArgX_le {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (s : ℝ) :
    |cgfArgX f₀ σ₀ f₁ σ₁ s| ≤
      (reducedJitter f₀ σ₀) ^ 2 * (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 * s ^ 2 +
        2 * reducedJitter f₀ σ₀ * phaseIncrementStd f₀ σ₀ f₁ σ₁ * |s| := by
  have hμ : 0 < phaseIncrementMean f₀ f₁ := phaseIncrementMean_pos hf₀ hf₁
  have hh₀ : 0 < reducedJitter f₀ σ₀ := reducedJitter_pos hf₀ hσ₀
  have h1 := mul_reducedJitter_one_sq_le_std_sq (σ₀ := σ₀) (σ₁ := σ₁) hf₀ hf₁
  have h2 := mul_reducedJitter_zero_le_std (σ₁ := σ₁) hf₀ hσ₀ hf₁
  rw [show cgfArgX f₀ σ₀ f₁ σ₁ s =
      (reducedJitter f₀ σ₀) ^ 2 * (phaseIncrementMean f₀ f₁ * (reducedJitter f₁ σ₁) ^ 2) * s ^ 2 +
        2 * reducedJitter f₀ σ₀ * (phaseIncrementMean f₀ f₁ * reducedJitter f₀ σ₀) * s by
    rw [cgfArgX_def]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (sq_nonneg s)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg s)

private lemma cgfArgX_eq_expanded {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (s : ℝ) :
    cgfArgX f₀ σ₀ f₁ σ₁ s = (2 * f₁ * s * σ₀ ^ 2 + s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2) / f₀ ^ 2 := by
  rw [cgfArgX_def, phaseIncrementMean_def, reducedJitter_sq hf₀, reducedJitter_sq hf₁]
  field_simp [hf₀.ne', hf₁.ne']; ring
private lemma cgfArgX_le_one_iff {f₀ σ₀ f₁ σ₁ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁)
    (s : ℝ) :
    cgfArgX f₀ σ₀ f₁ σ₁ s ≤ 1 ↔ f₁ * s + σ₁ ^ 2 * s ^ 2 / 2 ≤ f₀ ^ 2 / (2 * σ₀ ^ 2) := by
  rw [cgfArgX_eq_expanded hf₀ hf₁, div_le_one (sq_pos_of_pos hf₀),
    le_div_iff₀ (by positivity : 0 < 2 * σ₀ ^ 2)]
  constructor <;> intro h <;> linarith

/-- **Appendix A.4 Reduced-Variable CGF Formula** (`main.tex`, Eq. (31), line 801). -/
theorem cgf_id_phaseIncrementLaw_eq_reduced {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hs : cgfArgX f₀ σ₀ f₁ σ₁ s ≤ 1) :
    cgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      (1 - √(1 - cgfArgX f₀ σ₀ f₁ σ₁ s)) / (reducedJitter f₀ σ₀) ^ 2 := by
  rw [cgf_id_phaseIncrementLaw hf₀ hσ₀ ((cgfArgX_le_one_iff hf₀ hσ₀ hf₁ s).mp hs),
    reducedJitter_sq hf₀, show 1 - cgfArgX f₀ σ₀ f₁ σ₁ s =
      (f₀ ^ 2 - 2 * f₁ * s * σ₀ ^ 2 - s ^ 2 * σ₀ ^ 2 * σ₁ ^ 2) / f₀ ^ 2 by
      rw [cgfArgX_eq_expanded hf₀ hf₁]; field_simp [hf₀.ne']; ring,
    Real.sqrt_div' _ (sq_nonneg f₀), Real.sqrt_sq hf₀.le]
  field_simp [hf₀.ne', hσ₀.ne']
/-- **Square-Root Taylor Remainder Identity** (`main.tex`, Appendix A.4, line 810). -/
theorem one_sub_sqrt_eq_add_sqrtRemainderR (x : ℝ) :
    1 - √(1 - x) = x / 2 + x ^ 2 / 8 + x ^ 3 * sqrtRemainderR x := by
  rw [sqrtRemainderR_def]; split_ifs with hx
  · subst hx; simp
  · rw [mul_div_cancel₀ _ (pow_ne_zero 3 hx)]; ring
/-- **Appendix A.4 Fourth-Order CGF Expansion** (`main.tex`, Eqs. (33)–(34), lines 810–811). -/
theorem cgf_id_phaseIncrementLaw_expansion {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hs : cgfArgX f₀ σ₀ f₁ σ₁ s ≤ 1) :
    cgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      (reducedJitter f₀ σ₀) ^ 2 * (reducedJitter f₁ σ₁) ^ 4 * (phaseIncrementMean f₀ f₁) ^ 2 *
          s ^ 4 / 8 +
        (reducedJitter f₀ σ₀) ^ 2 * (reducedJitter f₁ σ₁) ^ 2 * (phaseIncrementMean f₀ f₁) ^ 2 *
          s ^ 3 / 2 +
        phaseIncrementMean f₀ f₁ * s +
        s ^ 2 * ((reducedJitter f₀ σ₀) ^ 2 * (phaseIncrementMean f₀ f₁) ^ 2 / 2 +
          (reducedJitter f₁ σ₁) ^ 2 * phaseIncrementMean f₀ f₁ / 2) +
        (cgfArgX f₀ σ₀ f₁ σ₁ s) ^ 3 * sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ s) /
          (reducedJitter f₀ σ₀) ^ 2 := by
  have hh₀ : reducedJitter f₀ σ₀ ≠ 0 := (reducedJitter_pos hf₀ hσ₀).ne'
  rw [cgf_id_phaseIncrementLaw_eq_reduced hf₀ hσ₀ hf₁ hs,
    one_sub_sqrt_eq_add_sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ s)]
  set r := sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ s); set x := cgfArgX f₀ σ₀ f₁ σ₁ s
  rw [show (x / 2 + x ^ 2 / 8 + x ^ 3 * r) / (reducedJitter f₀ σ₀) ^ 2 =
      (x / 2 + x ^ 2 / 8) / (reducedJitter f₀ σ₀) ^ 2 +
        x ^ 3 * r / (reducedJitter f₀ σ₀) ^ 2 by ring]; congr 1
  dsimp only [x]; rw [cgfArgX_def]; field_simp [hh₀]; ring

/-- **Uniform Boundedness of the Square-Root Remainder `r(x)`** (`main.tex`, line 813). -/
theorem abs_sqrtRemainderR_le_half {x : ℝ} (hx : |x| ≤ 7 / 9) : |sqrtRemainderR x| ≤ 1 / 2 := by
  rw [sqrtRemainderR_def]; split_ifs with hx0
  · norm_num
  · obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    have h1x : 0 ≤ 1 - x := by linarith
    have hsq : x ^ 2 ≤ (7 / 9) ^ 2 := by nlinarith
    set A := 1 - x / 2 - x ^ 2 / 8; set D := A + √(1 - x)
    have hD : 1 / 2 ≤ D := by dsimp [D, A]; linarith [Real.sqrt_nonneg (1 - x)]
    have hD_pos : 0 < D := by linarith
    have hident : (A - √(1 - x)) * D = x ^ 3 * (8 + x) / 64 := by
      rw [show (A - √(1 - x)) * D = A ^ 2 - (√(1 - x)) ^ 2 by dsimp [D]; ring, Real.sq_sqrt h1x]
      dsimp [A]; ring
    have hrem : (1 - √(1 - x) - x / 2 - x ^ 2 / 8) / x ^ 3 = (8 + x) / (64 * D) := by
      rw [show 1 - √(1 - x) - x / 2 - x ^ 2 / 8 = A - √(1 - x) by dsimp [A]; ring,
        div_eq_iff (pow_ne_zero 3 hx0), div_mul_eq_mul_div,
        eq_div_iff (by positivity : 64 * D ≠ 0)]
      calc (A - √(1 - x)) * (64 * D) = ((A - √(1 - x)) * D) * 64 := by ring
        _ = (8 + x) * x ^ 3 := by rw [hident]; ring
    rw [hrem, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      div_le_iff₀ (by positivity : 0 < 64 * D)]; linarith

private lemma abs_cgfArgX_div_std_le {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁) (s : ℝ) :
    |cgfArgX f₀ σ₀ f₁ σ₁ (s / phaseIncrementStd f₀ σ₀ f₁ σ₁)| ≤
      reducedJitter f₀ σ₀ * |s| * (reducedJitter f₀ σ₀ * |s| + 2) := by
  have hv : 0 < phaseIncrementStd f₀ σ₀ f₁ σ₁ := phaseIncrementStd_pos hf₀ hσ₁
  have h := abs_cgfArgX_le (σ₁ := σ₁) hf₀ hσ₀ hf₁ (s / phaseIncrementStd f₀ σ₀ f₁ σ₁)
  rw [abs_div, abs_of_pos hv] at h
  have hrhs : (reducedJitter f₀ σ₀) ^ 2 * (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 *
        (s / phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 +
      2 * reducedJitter f₀ σ₀ * phaseIncrementStd f₀ σ₀ f₁ σ₁ *
        (|s| / phaseIncrementStd f₀ σ₀ f₁ σ₁) =
      reducedJitter f₀ σ₀ * |s| * (reducedJitter f₀ σ₀ * |s| + 2) := by
    field_simp [hv.ne']; rw [← sq_abs s]; ring
  rwa [hrhs] at h
private lemma abs_cgfArgX_div_std_le_seven_ninths {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁)
    (hs : |reducedJitter f₀ σ₀ * s| < 1 / 3) :
    |cgfArgX f₀ σ₀ f₁ σ₁ (s / phaseIncrementStd f₀ σ₀ f₁ σ₁)| ≤ 7 / 9 := by
  have hh₀ : 0 < reducedJitter f₀ σ₀ := reducedJitter_pos hf₀ hσ₀
  have hprod : reducedJitter f₀ σ₀ * |s| < 1 / 3 := by rwa [abs_mul, abs_of_pos hh₀] at hs
  have hprod_nonneg : 0 ≤ reducedJitter f₀ σ₀ * |s| := by positivity
  refine (abs_cgfArgX_div_std_le hf₀ hσ₀ hf₁ hσ₁ s).trans ?_; nlinarith

/-- **Exponential Integrability of the Standardized Phase Increment** (`main.tex`, line 824). -/
theorem integrable_exp_mul_standardizedPhaseIncrementLaw {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁)
    (hs : |reducedJitter f₀ σ₀ * s| < 1 / 3) :
    Integrable (fun x ↦ Real.exp (s * x)) (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) := by
  set μ := phaseIncrementMean f₀ f₁; set v := phaseIncrementStd f₀ σ₀ f₁ σ₁
  have hx_le : cgfArgX f₀ σ₀ f₁ σ₁ (s / v) ≤ 1 :=
    (le_abs_self _).trans
      ((abs_cgfArgX_div_std_le_seven_ninths hf₀ hσ₀ hf₁ hσ₁ hs).trans (by norm_num))
  have hdom := (cgfArgX_le_one_iff hf₀ hσ₀ hf₁ (s / v)).mp hx_le
  have hmem_ig : (f₁ * (s / v) + σ₁ ^ 2 * (s / v) ^ 2 / 2) ∈
      integrableExpSet id (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) := by
    rw [integrableExpSet_id_inverseGaussianMeasure (one_div_pos.mpr hf₀)
      (one_div_pos.mpr (sq_pos_of_pos hσ₀)), mem_Iic]
    rwa [show (1 / σ₀ ^ 2) / (2 * (1 / f₀) ^ 2) = f₀ ^ 2 / (2 * σ₀ ^ 2) by
      field_simp [hf₀.ne', hσ₀.ne']]
  have hint_Z : Integrable (fun z ↦ Real.exp ((s / v) * z)) (phaseIncrementLaw f₀ σ₀ f₁ σ₁) := by
    rw [phaseIncrementLaw_def]
    exact (mem_integrableExpSet_id_normalVarianceMeanMixture_iff 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) (s / v)).mpr hmem_ig
  rw [standardizedPhaseIncrementLaw_def, integrable_map_measure (by fun_prop) (by fun_prop),
    show ((fun x ↦ Real.exp (s * x)) ∘ fun z ↦ (z - μ) / v) =
      fun z ↦ Real.exp (-(μ * (s / v))) * Real.exp ((s / v) * z) from funext fun z ↦ by
      simp only [Function.comp_apply, ← Real.exp_add]; congr 1; ring]
  exact hint_Z.const_mul _
/-- MGF of the standardized one-cycle phase increment in terms of `phaseIncrementLaw`. -/
theorem mgf_id_standardizedPhaseIncrementLaw {f₀ σ₀ f₁ σ₁ : ℝ} (s : ℝ) :
    mgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      Real.exp (-(phaseIncrementMean f₀ f₁ * (s / phaseIncrementStd f₀ σ₀ f₁ σ₁))) *
        mgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) (s / phaseIncrementStd f₀ σ₀ f₁ σ₁) := by
  rw [standardizedPhaseIncrementLaw_def, mgf_id_map (by fun_prop), mgf, mgf, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [id_eq, ← Real.exp_add]; congr 1; ring
/-- CGF of the standardized one-cycle phase increment for `|reducedJitter f₀ σ₀ * s| < 1 / 3`. -/
theorem cgf_id_standardizedPhaseIncrementLaw {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁)
    (hs : |reducedJitter f₀ σ₀ * s| < 1 / 3) :
    cgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      -(phaseIncrementMean f₀ f₁ * (s / phaseIncrementStd f₀ σ₀ f₁ σ₁)) +
        cgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) (s / phaseIncrementStd f₀ σ₀ f₁ σ₁) := by
  set v := phaseIncrementStd f₀ σ₀ f₁ σ₁
  have hx_le : cgfArgX f₀ σ₀ f₁ σ₁ (s / v) ≤ 1 :=
    (le_abs_self _).trans
      ((abs_cgfArgX_div_std_le_seven_ninths hf₀ hσ₀ hf₁ hσ₁ hs).trans (by norm_num))
  have hpos : 0 < mgf id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) (s / v) := by
    rw [mgf_id_phaseIncrementLaw hf₀ hσ₀ ((cgfArgX_le_one_iff hf₀ hσ₀ hf₁ (s / v)).mp hx_le)]
    exact Real.exp_pos _
  rw [cgf, mgf_id_standardizedPhaseIncrementLaw,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, cgf]

/-- **Quantitative Uniform Standardized CGF Error Bound** (`main.tex`, Appendix A.4, Eq. (37),
lines 824–827): uniform over all `f₁ > 0, σ₁ > 0` for `|reducedJitter f₀ σ₀ * s| < 1 / 3`. -/
theorem abs_cgf_standardizedPhaseIncrementLaw_sub_le {f₀ σ₀ f₁ σ₁ s : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁)
    (hs : |reducedJitter f₀ σ₀ * s| < 1 / 3) :
    |cgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s - s ^ 2 / 2| ≤
      (1 / 2 : ℝ) * reducedJitter f₀ σ₀ * |s| ^ 3 +
        (1 / 8 : ℝ) * (reducedJitter f₀ σ₀) ^ 2 * s ^ 4 +
        (1 / 2 : ℝ) * reducedJitter f₀ σ₀ * (reducedJitter f₀ σ₀ * |s| + 2) ^ 3 * |s| ^ 3 := by
  set h₀ := reducedJitter f₀ σ₀; set h₁ := reducedJitter f₁ σ₁
  set μ := phaseIncrementMean f₀ f₁; set v := phaseIncrementStd f₀ σ₀ f₁ σ₁
  have hh₀ : 0 < h₀ := reducedJitter_pos hf₀ hσ₀
  have hμ : 0 < μ := phaseIncrementMean_pos hf₀ hf₁
  have hv : 0 < v := phaseIncrementStd_pos hf₀ hσ₁
  have hx_79 : |cgfArgX f₀ σ₀ f₁ σ₁ (s / v)| ≤ 7 / 9 :=
    abs_cgfArgX_div_std_le_seven_ninths hf₀ hσ₀ hf₁ hσ₁ hs
  have hx_le : cgfArgX f₀ σ₀ f₁ σ₁ (s / v) ≤ 1 :=
    (le_abs_self _).trans (hx_79.trans (by norm_num))
  have hv2 : (s / v) ^ 2 * (h₀ ^ 2 * μ ^ 2 / 2 + h₁ ^ 2 * μ / 2) = s ^ 2 / 2 := by
    have hstd2 := phaseIncrementStd_sq_eq_reduced (σ₀ := σ₀) (σ₁ := σ₁) hf₀ hf₁
    rw [show h₀ ^ 2 * μ ^ 2 / 2 + h₁ ^ 2 * μ / 2 = v ^ 2 / 2 by dsimp [h₀, h₁, μ, v]; linarith]
    field_simp [hv.ne']
  have hdiff : cgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s - s ^ 2 / 2 =
      h₀ ^ 2 * h₁ ^ 2 * μ ^ 2 * (s / v) ^ 3 / 2 + h₀ ^ 2 * h₁ ^ 4 * μ ^ 2 * (s / v) ^ 4 / 8 +
        (cgfArgX f₀ σ₀ f₁ σ₁ (s / v)) ^ 3 *
          sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ (s / v)) / h₀ ^ 2 := by
    rw [cgf_id_standardizedPhaseIncrementLaw hf₀ hσ₀ hf₁ hσ₁ hs,
      cgf_id_phaseIncrementLaw_expansion hf₀ hσ₀ hf₁ hx_le]
    dsimp [h₀, h₁, μ, v]; linarith [hv2]
  have hμh₀ : μ * h₀ ≤ v := mul_reducedJitter_zero_le_std hf₀ hσ₀ hf₁
  have hμh₁ : μ * h₁ ^ 2 ≤ v ^ 2 := mul_reducedJitter_one_sq_le_std_sq hf₀ hf₁
  have hterm1 : |h₀ ^ 2 * h₁ ^ 2 * μ ^ 2 * (s / v) ^ 3 / 2| ≤ (1 / 2 : ℝ) * h₀ * |s| ^ 3 := by
    have hprod_le : (μ * h₀) * (μ * h₁ ^ 2) ≤ v * v ^ 2 :=
      mul_le_mul hμh₀ hμh₁ (by positivity) hv.le
    rw [show h₀ ^ 2 * h₁ ^ 2 * μ ^ 2 * (s / v) ^ 3 / 2 =
        ((1 / 2 : ℝ) * h₀ * ((μ * h₀) * (μ * h₁ ^ 2)) / v ^ 3) * s ^ 3 by ring,
      abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (pow_pos hv 3)]; nlinarith
  have hterm2 : |h₀ ^ 2 * h₁ ^ 4 * μ ^ 2 * (s / v) ^ 4 / 8| ≤ (1 / 8 : ℝ) * h₀ ^ 2 * s ^ 4 := by
    have hsq_le : (μ * h₁ ^ 2) ^ 2 ≤ (v ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hμ.le (sq_nonneg _)) hμh₁ 2
    have hs4 : 0 ≤ s ^ 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]; exact sq_nonneg _
    rw [abs_of_nonneg (by positivity),
      show h₀ ^ 2 * h₁ ^ 4 * μ ^ 2 * (s / v) ^ 4 / 8 =
        ((1 / 8 : ℝ) * h₀ ^ 2 * (μ * h₁ ^ 2) ^ 2 / v ^ 4) * s ^ 4 by field_simp [hv.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hs4
    rw [div_le_iff₀ (pow_pos hv 4)]; nlinarith
  have hterm3 : |(cgfArgX f₀ σ₀ f₁ σ₁ (s / v)) ^ 3 *
        sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ (s / v)) / h₀ ^ 2| ≤
      (1 / 2 : ℝ) * h₀ * (h₀ * |s| + 2) ^ 3 * |s| ^ 3 := by
    have hx_pow3 : |cgfArgX f₀ σ₀ f₁ σ₁ (s / v)| ^ 3 ≤ (h₀ * |s| * (h₀ * |s| + 2)) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_cgfArgX_div_std_le hf₀ hσ₀ hf₁ hσ₁ s) 3
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos hh₀),
      div_le_iff₀ (sq_pos_of_pos hh₀)]
    calc |cgfArgX f₀ σ₀ f₁ σ₁ (s / v)| ^ 3 * |sqrtRemainderR (cgfArgX f₀ σ₀ f₁ σ₁ (s / v))|
        ≤ (h₀ * |s| * (h₀ * |s| + 2)) ^ 3 * (1 / 2) :=
          mul_le_mul hx_pow3 (abs_sqrtRemainderR_le_half hx_79) (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * h₀ * (h₀ * |s| + 2) ^ 3 * |s| ^ 3 * h₀ ^ 2 := by ring
  rw [hdiff]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_; linarith

/-! ### Section 2: Section 2.3 Theorem 2 (`thm:normal_approx`, Normal Approximation) -/

/-- Under the small-jitter regime `(σ₀ n) ^ 2 / f₀ n → 0`, `reducedJitter (f₀ n) (σ₀ n) → 0`. -/
theorem tendsto_reducedJitter_zero {f₀ σ₀ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ reducedJitter (f₀ n) (σ₀ n)) atTop (𝓝 0) := by
  have hsqrt := hlim.sqrt; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ by
    rw [← reducedJitter_sq (hf₀ n), Real.sqrt_sq (reducedJitter_pos (hf₀ n) (hσ₀ n)).le]
/-- Eventual exponential integrability of the standardized phase increment as `σ₀² / f₀ → 0`. -/
theorem eventually_integrable_exp_mul_standardizedPhaseIncrementLaw
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) (s : ℝ) :
    ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (s * x))
      (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) := by
  have h0 : Tendsto (fun n ↦ |reducedJitter (f₀ n) (σ₀ n) * s|) atTop (𝓝 0) := by
    simpa using ((tendsto_reducedJitter_zero hf₀ hσ₀ hlim).mul_const s).abs
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn
  exact integrable_exp_mul_standardizedPhaseIncrementLaw (hf₀ n) (hσ₀ n) (hf₁ n) (hσ₁ n) hn

/-- **Pointwise CGF Convergence of the Standardized Phase Increment** (`main.tex`, Appendix A.4,
Eqs. (37)–(38), lines 824–832). -/
theorem tendsto_cgf_standardizedPhaseIncrementLaw
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n ↦ cgf id (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) s)
      atTop (𝓝 (s ^ 2 / 2)) := by
  have hh₀ := tendsto_reducedJitter_zero hf₀ hσ₀ hlim
  have h0 : Tendsto (fun n ↦ |reducedJitter (f₀ n) (σ₀ n) * s|) atTop (𝓝 0) := by
    simpa using (hh₀.mul_const s).abs
  let B : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) * reducedJitter (f₀ n) (σ₀ n) * |s| ^ 3 +
      (1 / 8 : ℝ) * (reducedJitter (f₀ n) (σ₀ n)) ^ 2 * s ^ 4 +
      (1 / 2 : ℝ) * reducedJitter (f₀ n) (σ₀ n) *
        (reducedJitter (f₀ n) (σ₀ n) * |s| + 2) ^ 3 * |s| ^ 3
  have hB : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * reducedJitter (f₀ n) (σ₀ n) * |s| ^ 3)
        atTop (𝓝 0) := by simpa using (hh₀.const_mul (1 / 2 : ℝ)).mul_const (|s| ^ 3)
    have h2 : Tendsto (fun n ↦ (1 / 8 : ℝ) * (reducedJitter (f₀ n) (σ₀ n)) ^ 2 * s ^ 4)
        atTop (𝓝 0) := by simpa using ((hh₀.pow 2).const_mul (1 / 8 : ℝ)).mul_const (s ^ 4)
    have h3 : Tendsto (fun n ↦ (1 / 2 : ℝ) * reducedJitter (f₀ n) (σ₀ n) *
          (reducedJitter (f₀ n) (σ₀ n) * |s| + 2) ^ 3 * |s| ^ 3) atTop (𝓝 0) := by
      simpa using ((hh₀.const_mul (1 / 2 : ℝ)).mul
        (((hh₀.mul_const |s|).add_const 2).pow 3)).mul_const (|s| ^ 3)
    simpa [B] using (h1.add h2).add h3
  have hle : ∀ᶠ n in atTop,
      |cgf id (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) s - s ^ 2 / 2| ≤ B n := by
    filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn
    exact abs_cgf_standardizedPhaseIncrementLaw_sub_le (hf₀ n) (hσ₀ n) (hf₁ n) (hσ₁ n) hn
  have hadd := (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hB)).add_const (s ^ 2 / 2)
  rw [zero_add] at hadd; exact hadd.congr fun _ ↦ sub_add_cancel _ _
/-- **Pointwise MGF Convergence of the Standardized Phase Increment** (`main.tex`, A.4). -/
theorem tendsto_mgf_standardizedPhaseIncrementLaw
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n ↦ mgf id (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) s)
      atTop (𝓝 (Real.exp (s ^ 2 / 2))) := by
  refine ((Real.continuous_exp.tendsto (s ^ 2 / 2)).comp
    (tendsto_cgf_standardizedPhaseIncrementLaw hf₀ hσ₀ hf₁ hσ₁ hlim s)).congr' ?_
  filter_upwards [eventually_integrable_exp_mul_standardizedPhaseIncrementLaw
    hf₀ hσ₀ hf₁ hσ₁ hlim s] with n hn
  have := isProbabilityMeasure_standardizedPhaseIncrementLaw (hf₀ n) (hσ₀ n) (f₁ n) (σ₁ n)
  exact Real.exp_log (mgf_pos' (NeZero.ne _) hn)
private lemma isTightMeasureSet_of_eventually_tight {μ : ℕ → ProbabilityMeasure ℝ} {N : ℕ}
    (htail : IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n ≥ N }) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure ℝ)) := by
  have hfin : ∀ k : ℕ,
      IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n < k } := by
    intro k; induction k with
    | zero =>
      exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
        ⟨∅, isCompact_empty, by rintro _ ⟨n, hn, _⟩; exact absurd hn (Nat.not_lt_zero _)⟩
    | succ k ih =>
      exact (ih.union (isTightMeasureSet_singleton (μ := (μ k : Measure ℝ)))).subset
        fun _ ⟨n, hn, heq⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
          (fun h ↦ Or.inl ⟨n, h, heq⟩) (fun h ↦ Or.inr (h ▸ heq.symm))
  refine ((hfin N).union htail).subset ?_; rintro _ ⟨n, rfl⟩
  exact (lt_or_ge n N).elim (fun h ↦ Or.inl ⟨n, h, rfl⟩) (fun h ↦ Or.inr ⟨n, h, rfl⟩)

private lemma isTightMeasureSet_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    (m : ℝ) (v : ℝ≥0) {r : ℝ} (hr_pos : 0 < r)
    (h_int_pos : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (r * x)) (μ n : Measure ℝ))
    (h_int_neg : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-r * x)) (μ n : Measure ℝ))
    (h_mgf_pos : Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) r) atTop
      (𝓝 (mgf id (gaussianReal m v) r)))
    (h_mgf_neg : Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) (-r)) atTop
      (𝓝 (mgf id (gaussianReal m v) (-r)))) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure ℝ)) := by
  set M₀ : ℝ := max (mgf id (gaussianReal m v) r + mgf id (gaussianReal m v) (-r) + 1) 1
  have h_ev : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (r * x)) (μ n : Measure ℝ) ∧
      Integrable (fun x ↦ Real.exp (-r * x)) (μ n : Measure ℝ) ∧
      mgf id (μ n : Measure ℝ) r + mgf id (μ n : Measure ℝ) (-r) ≤ M₀ := by
    filter_upwards [h_int_pos, h_int_neg, (h_mgf_pos.add h_mgf_neg).eventually
      (gt_mem_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_left _ 1)))] with n h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  refine isTightMeasureSet_of_eventually_tight (N := N) ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  by_cases hε_top : ε = ⊤
  · exact ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, by rintro _ ⟨n, _, rfl⟩; simp [hε_top]⟩
  · let ε₀ : ℝ := min 1 (ε.toReal / 2)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have htend : Tendsto (fun R : ℝ ↦ Real.exp (-r * R) * M₀) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr_pos))).mul_const M₀
    obtain ⟨R, hR_le, _⟩ :=
      ((tendsto_order.mp htend).2 ε₀ hε₀_pos |>.and (eventually_gt_atTop (0 : ℝ))).exists
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨n, hn, rfl⟩; obtain ⟨h1, h2, h3⟩ := hN n hn
    have hsub : (Set.Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ x} ∪ {x : ℝ | x ≤ -R} := fun x hx ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      exact hx.elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl h.le)
    have hup : (μ n : Measure ℝ).real {x : ℝ | R ≤ x} ≤
        Real.exp (-r * R) * mgf id (μ n : Measure ℝ) r :=
      measure_ge_le_exp_mul_mgf (μ := (μ n : Measure ℝ)) (X := id) R hr_pos.le h1
    have hlo : (μ n : Measure ℝ).real {x : ℝ | x ≤ -R} ≤
        Real.exp (-r * R) * mgf id (μ n : Measure ℝ) (-r) := by
      simpa [neg_mul_neg] using measure_le_le_exp_mul_mgf
        (μ := (μ n : Measure ℝ)) (X := id) (-R) (neg_nonpos.mpr hr_pos.le) h2
    have hreal : (μ n : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ ε₀ :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
        nlinarith [Real.exp_pos (-r * R)]))
    rw [← MeasureTheory.ofReal_measureReal, ← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal
      (hreal.trans ((min_le_right _ _).trans (half_le_self ENNReal.toReal_nonneg)))

private lemma mgf_subseq_eq_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    (m : ℝ) (v : ℝ≥0) {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (μ ∘ φ) atTop (𝓝 ν)) (s : ℝ)
    (h_int1 : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (s * x)) (μ n : Measure ℝ))
    (h_int2 : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp ((2 * s) * x)) (μ n : Measure ℝ))
    (h_mgf1 : Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) s) atTop
      (𝓝 (mgf id (gaussianReal m v) s)))
    (h_mgf2 : Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) (2 * s)) atTop
      (𝓝 (mgf id (gaussianReal m v) (2 * s)))) :
    mgf id (gaussianReal m v) s = mgf id (ν : Measure ℝ) s := by
  have hfin := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds
    (atTop : Filter ℕ)).1 hν
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp (s * x), (Real.exp_pos _).le⟩
  have hg_coe (x : ℝ) : (g x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (s * x)) :=
    (ENNReal.ofReal_coe_nnreal (p := g x)).symm
  let C : ℝ≥0 := ⟨mgf id (gaussianReal m v) (2 * s) + 1,
    by linarith [mgf_nonneg (X := id) (μ := gaussianReal m v) (t := 2 * s)]⟩
  have hC_ev : ∀ᶠ k in atTop, ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(μ (φ k) : Measure ℝ) ≤ (C : ℝ≥0∞) := by
    filter_upwards [hφ.tendsto_atTop.eventually h_int2,
      (h_mgf2.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (lt_add_one (mgf id (gaussianReal m v) (2 * s))))] with k hk_int hk_le
    have h_sq (x : ℝ) : (g x : ℝ≥0∞) ^ 2 = ENNReal.ofReal (Real.exp ((2 * s) * x)) := by
      rw [hg_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
    simp_rw [h_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_coe_nnreal (p := C)]
    exact ENNReal.ofReal_le_ofReal hk_le.le
  have h_lint := TauCeti.tendsto_lintegral_of_sq_bound
    (Continuous.subtype_mk (by fun_prop) _) hfin hC_ev
  have h_other : Tendsto (fun k ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(μ (φ k) : Measure ℝ)) atTop
      (𝓝 (ENNReal.ofReal (mgf id (gaussianReal m v) s))) := by
    refine (ENNReal.tendsto_ofReal (h_mgf1.comp hφ.tendsto_atTop)).congr'
      ((hφ.tendsto_atTop.eventually h_int1).mono fun k hk_int ↦ ?_)
    simp_rw [hg_coe]
    exact ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have h_eq_lint : ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure ℝ) =
      ENNReal.ofReal (mgf id (gaussianReal m v) s) := tendsto_nhds_unique h_lint h_other
  have hν_int : Integrable (fun x ↦ Real.exp (s * x)) (ν : Measure ℝ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    change ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂(ν : Measure ℝ) < ⊤
    simp_rw [← hg_coe, h_eq_lint]; exact ENNReal.ofReal_lt_top
  have h_ofReal_eq : ENNReal.ofReal (mgf id (ν : Measure ℝ) s) =
      ENNReal.ofReal (mgf id (gaussianReal m v) s) := by
    rw [← h_eq_lint]; simp_rw [hg_coe]
    exact ofReal_integral_eq_lintegral_ofReal hν_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  exact ((ENNReal.ofReal_eq_ofReal_iff mgf_nonneg mgf_nonneg).mp h_ofReal_eq).symm

private lemma tendsto_gaussianReal_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    (m : ℝ) (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (gaussianReal m v) t))) :
    Tendsto μ atTop (𝓝 ⟨gaussianReal m v, inferInstance⟩) := by
  have hr_pos : 0 < δ / 2 := half_pos hδ
  have hr_mem : δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hnr_mem : -(δ / 2) ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hTight := isTightMeasureSet_of_tendsto_mgf m v hr_pos
    (hμ_int (δ / 2) hr_mem) (hμ_int (-(δ / 2)) hnr_mem)
    (hmgf (δ / 2) hr_mem) (hmgf (-(δ / 2)) hnr_mem)
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight fun φ ν hφ hν ↦ ?_
  have hmem0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal m v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial
  have hnhds : mgf id (gaussianReal m v) =ᶠ[𝓝 0] mgf id (ν : Measure ℝ) := by
    refine Eventually.mono (isOpen_Ioo.mem_nhds
      (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr (half_pos hr_pos), half_pos hr_pos⟩)) fun s hs ↦ ?_
    have hs1 : s ∈ Set.Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs2 : 2 * s ∈ Set.Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mgf_subseq_eq_of_tendsto_mgf m v hφ hν s (hμ_int s hs1) (hμ_int (2 * s) hs2)
      (hmgf s hs1) (hmgf (2 * s) hs2)
  have heq : (ν : Measure ℝ) = gaussianReal m v := (TauCeti.Measure.ext_of_mgf hmem0 hnhds).symm
  exact ProbabilityMeasure.toMeasure_injective heq

/-- **Uniform CGF convergence of the standardized phase increment** in `(f₁, σ₁)` as
`σ₀ ^ 2 / f₀ → 0` (`main.tex`, Theorem 2 `thm:normal_approx` & Appendix A.4, lines 205–215,
824–832). -/
theorem tendstoUniformlyOn_cgf_standardizedPhaseIncrementLaw (s : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ f₀ σ₀ f₁ σ₁ : ℝ,
      0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → σ₀ ^ 2 / f₀ < δ →
        |cgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s - s ^ 2 / 2| < ε := by
  intro ε hε
  let err : ℝ → ℝ := fun h ↦
    (1 / 2 : ℝ) * h * |s| ^ 3 + (1 / 8 : ℝ) * h ^ 2 * s ^ 4 +
      (1 / 2 : ℝ) * h * (h * |s| + 2) ^ 3 * |s| ^ 3
  have herr : Tendsto err (𝓝 0) (𝓝 0) := by
    simpa [err] using (Continuous.tendsto (by fun_prop : Continuous err) 0)
  obtain ⟨η₁, hη₁, hball⟩ := Metric.tendsto_nhds_nhds.mp herr ε hε
  let η : ℝ := min η₁ (1 / (3 * (|s| + 1)))
  have hη : 0 < η := lt_min hη₁ (by positivity)
  refine ⟨η ^ 2, sq_pos_of_pos hη, fun f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt ↦ ?_⟩
  have hh₀ : 0 < reducedJitter f₀ σ₀ := reducedJitter_pos hf₀ hσ₀
  have hh₀_lt : reducedJitter f₀ σ₀ < η := by
    rw [← Real.sqrt_sq hh₀.le, ← Real.sqrt_sq hη.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rwa [reducedJitter_sq hf₀])
  have hs_lt : |reducedJitter f₀ σ₀ * s| < 1 / 3 := by
    rw [abs_mul, abs_of_pos hh₀]
    calc reducedJitter f₀ σ₀ * |s| ≤ reducedJitter f₀ σ₀ * (|s| + 1) := by gcongr; linarith
      _ < η * (|s| + 1) := mul_lt_mul_of_pos_right hh₀_lt (by positivity)
      _ ≤ (1 / (3 * (|s| + 1))) * (|s| + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / 3 := by field_simp
  have herr_lt : err (reducedJitter f₀ σ₀) < ε := by
    have hdist : dist (reducedJitter f₀ σ₀) 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀]; exact hh₀_lt.trans_le (min_le_left _ _)
    have hb := hball hdist
    rw [Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  exact (abs_cgf_standardizedPhaseIncrementLaw_sub_le hf₀ hσ₀ hf₁ hσ₁ hs_lt).trans_lt herr_lt

/-- **Uniform MGF convergence of the standardized phase increment** in `(f₁, σ₁)` as
`σ₀ ^ 2 / f₀ → 0` (`main.tex`, Theorem 2 `thm:normal_approx` & Appendix A.4). -/
theorem tendstoUniformlyOn_mgf_standardizedPhaseIncrementLaw (s : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ f₀ σ₀ f₁ σ₁ : ℝ,
      0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → σ₀ ^ 2 / f₀ < δ →
        |mgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s - Real.exp (s ^ 2 / 2)| < ε := by
  intro ε hε
  obtain ⟨η, hη, hexp⟩ :=
    Metric.tendsto_nhds_nhds.mp (Real.continuous_exp.tendsto (s ^ 2 / 2)) ε hε
  obtain ⟨δ₁, hδ₁, hcgf⟩ := tendstoUniformlyOn_cgf_standardizedPhaseIncrementLaw s η hη
  refine ⟨min δ₁ ((1 / (3 * (|s| + 1))) ^ 2), lt_min hδ₁ (by positivity),
    fun f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt ↦ ?_⟩
  have hh₀ : 0 < reducedJitter f₀ σ₀ := reducedJitter_pos hf₀ hσ₀
  have hh₀_sq : (reducedJitter f₀ σ₀) ^ 2 < (1 / (3 * (|s| + 1))) ^ 2 := by
    rw [reducedJitter_sq hf₀]; exact hlt.trans_le (min_le_right _ _)
  have hh₀_lt : reducedJitter f₀ σ₀ < 1 / (3 * (|s| + 1)) := by
    rw [← Real.sqrt_sq hh₀.le, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (3 * (|s| + 1)))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hh₀_sq
  have hs_lt : |reducedJitter f₀ σ₀ * s| < 1 / 3 := by
    rw [abs_mul, abs_of_pos hh₀]
    calc reducedJitter f₀ σ₀ * |s| ≤ reducedJitter f₀ σ₀ * (|s| + 1) := by gcongr; linarith
      _ < (1 / (3 * (|s| + 1))) * (|s| + 1) := mul_lt_mul_of_pos_right hh₀_lt (by positivity)
      _ = 1 / 3 := by field_simp
  have hint := integrable_exp_mul_standardizedPhaseIncrementLaw hf₀ hσ₀ hf₁ hσ₁ hs_lt
  have := isProbabilityMeasure_standardizedPhaseIncrementLaw hf₀ hσ₀ f₁ σ₁
  have hmgf_eq : mgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s =
      Real.exp (cgf id (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) s) :=
    (Real.exp_log (mgf_pos' (NeZero.ne _) hint)).symm
  rw [hmgf_eq]
  exact hexp (hcgf f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ (hlt.trans_le (min_le_left _ _)))

/-- **Section 2.3 Theorem 2 (`thm:normal_approx`, Weak Convergence in `ProbabilityMeasure ℝ`,
`main.tex`, lines 205–215 & 828–833)**. -/
theorem tendsto_standardizedPhaseIncrementLaw_gaussianReal
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n),
        isProbabilityMeasure_standardizedPhaseIncrementLaw (hf₀ n) (hσ₀ n) (f₁ n) (σ₁ n)⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  tendsto_gaussianReal_of_tendsto_mgf 0 1 zero_lt_one
    (fun t _ ↦ eventually_integrable_exp_mul_standardizedPhaseIncrementLaw hf₀ hσ₀ hf₁ hσ₁ hlim t)
    (fun t _ ↦ by simpa [mgf_id_gaussianReal] using
      tendsto_mgf_standardizedPhaseIncrementLaw hf₀ hσ₀ hf₁ hσ₁ hlim t)

/-- **Section 2.3 Theorem 2 (`thm:normal_approx`, Uniform Convergence in Lévy–Prokhorov Distance,
`main.tex`, lines 205–215)**: convergence holds uniformly over all `f₁ > 0, σ₁ > 0` as
`σ₀² / f₀ → 0`. -/
theorem tendsto_levyProkhorovDist_standardizedPhaseIncrementLaw_uniform :
    ∀ ε > 0, ∃ δ > 0, ∀ f₀ σ₀ f₁ σ₁ : ℝ,
      0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → σ₀ ^ 2 / f₀ < δ →
        levyProkhorovDist (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁) (gaussianReal 0 1) < ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt hle using
    fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ div_nonneg (sq_nonneg _) (hf₀ n).le) (fun n ↦ (hlt n).le)
  have hweak := tendsto_standardizedPhaseIncrementLaw_gaussianReal hf₀ hσ₀ hf₁ hσ₁ hlim
  have hLP := (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).continuous.tendsto
    ⟨gaussianReal 0 1, inferInstance⟩ |>.comp hweak
  rw [tendsto_iff_dist_tendsto_zero] at hLP
  obtain ⟨n, hn⟩ := (hLP.eventually (gt_mem_nhds hε)).exists
  have hdist_eq : dist
      (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph
        ⟨standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n),
          isProbabilityMeasure_standardizedPhaseIncrementLaw (hf₀ n) (hσ₀ n) (f₁ n) (σ₁ n)⟩)
      (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph ⟨gaussianReal 0 1, inferInstance⟩) =
    levyProkhorovDist (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
      (gaussianReal 0 1) := rfl
  linarith [hle n, hdist_eq ▸ hn]

/-- **Section 2.3 Theorem 2 (`thm:normal_approx`, `TendstoInDistribution` for Random Variables,
`main.tex`, Eq. (12), lines 205–215)**. -/
theorem tendstoInDistribution_standardized_phaseIncrement
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) {ΔΦ : (n : ℕ) → Ω n → ℝ}
    (hΔΦ : ∀ n, HasLaw (ΔΦ n) (phaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ (ΔΦ n ω - phaseIncrementMean (f₀ n) (f₁ n)) /
        phaseIncrementStd (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
      atTop id P (gaussianReal 0 1) := by
  refine ⟨fun n ↦ (((hΔΦ n).aemeasurable.sub_const _).div_const _), aemeasurable_id, ?_⟩
  have hmap (n : ℕ) : (P n).map (fun ω ↦ (ΔΦ n ω - phaseIncrementMean (f₀ n) (f₁ n)) /
        phaseIncrementStd (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)) =
      standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n) := by
    let g : ℝ → ℝ := fun z ↦ (z - phaseIncrementMean (f₀ n) (f₁ n)) /
      phaseIncrementStd (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)
    exact ((hasLaw_map (by fun_prop : Measurable g).aemeasurable).fun_comp (hΔΦ n)).map_eq
  rw [show (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 1, inferInstance⟩ from ProbabilityMeasure.toMeasure_injective (by simp),
    show (fun n ↦ (⟨(P n).map (fun ω ↦ (ΔΦ n ω - phaseIncrementMean (f₀ n) (f₁ n)) /
        phaseIncrementStd (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n),
        isProbabilityMeasure_standardizedPhaseIncrementLaw (hf₀ n) (hσ₀ n) (f₁ n) (σ₁ n)⟩ from
      funext fun n ↦ ProbabilityMeasure.toMeasure_injective (hmap n)]
  exact tendsto_standardizedPhaseIncrementLaw_gaussianReal hf₀ hσ₀ hf₁ hσ₁ hlim

/-- **Theorem 1 / Appendix A.3 Shift Identity**: shifting `sampledPhaseLaw` by `-ϕ₁` yields
`phaseIncrementLaw (f₀ / (k - ϕ₀)) (σ₀ / (k - ϕ₀)) f₁ σ₁` (`main.tex`, line 794). -/
theorem sampledPhaseLaw_map_sub_eq_phaseIncrementLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) :
    (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k).map (fun x ↦ x - ϕ₁) =
      phaseIncrementLaw (f₀ / (k - ϕ₀)) (σ₀ / (k - ϕ₀)) f₁ σ₁ := by
  rw [sampledPhaseLaw_def, phaseIncrementLaw_def, normalVarianceMeanMixture_def,
    normalVarianceMeanMixture_def,
    Measure.map_bind (measurable_normalVarianceMeanKernel _ _ _).aemeasurable (by fun_prop)]
  have hig : inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2) =
      inverseGaussianMeasure (1 / (f₀ / (k - ϕ₀))) (1 / (σ₀ / (k - ϕ₀)) ^ 2) := by
    congr 1
    · rw [one_div_div]
    · rw [div_pow, one_div_div]
  rw [hig]
  refine Measure.bind_congr_right (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [normalVarianceMeanKernel_def, normalVarianceMeanKernel_def,
    show (fun x : ℝ ↦ x - ϕ₁) = fun x ↦ x + (-ϕ₁) from rfl, gaussianReal_map_add_const]
  congr 1; ring

/-- Standardized `sampledPhaseLaw` coincides with `standardizedPhaseIncrementLaw` at rescaled
clock parameters `(f₀ / (k - ϕ₀), σ₀ / (k - ϕ₀))` (`main.tex`, Appendix A.3, line 794). -/
theorem standardizedSampledPhaseLaw_eq_standardizedPhaseIncrementLaw
    {ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ} (hk : ϕ₀ < k) :
    standardizedSampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k =
      standardizedPhaseIncrementLaw (f₀ / (k - ϕ₀)) (σ₀ / (k - ϕ₀)) f₁ σ₁ := by
  have hsub : k - ϕ₀ ≠ 0 := (sub_pos.mpr hk).ne'
  have hmean : sampledPhaseMean ϕ₀ f₀ ϕ₁ f₁ k - ϕ₁ =
      phaseIncrementMean (f₀ / (k - ϕ₀)) f₁ := by
    rw [sampledPhaseMean_def, phaseIncrementMean_def]; field_simp [hsub]; ring
  have hstd : sampledPhaseStd ϕ₀ f₀ σ₀ f₁ σ₁ k =
      phaseIncrementStd (f₀ / (k - ϕ₀)) (σ₀ / (k - ϕ₀)) f₁ σ₁ := by
    rw [sampledPhaseStd_def, phaseIncrementStd_def]; congr 1; field_simp [hsub]; ring
  rw [standardizedSampledPhaseLaw_def, standardizedPhaseIncrementLaw_def,
    ← sampledPhaseLaw_map_sub_eq_phaseIncrementLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; simp only [Function.comp_apply, ← hmean, hstd]; ring

/-- **Appendix A.3 Normal Approximation for `Φ₁(T_k)`** (`main.tex`, line 794): as
`σ₀² / ((k - ϕ₀) f₀) → 0`, the standardized sampled phase law converges weakly to `N(0, 1)`. -/
theorem tendsto_standardizedSampledPhaseLaw_gaussianReal
    {ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n) (hk : ∀ n, ϕ₀ n < k n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / ((k n - ϕ₀ n) * f₀ n)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨standardizedSampledPhaseLaw (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (k n),
        isProbabilityMeasure_standardizedSampledPhaseLaw (hf₀ n) (hσ₀ n) (hk n)
          (ϕ₁ n) (f₁ n) (σ₁ n)⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have hf₀' : ∀ n, 0 < f₀ n / (k n - ϕ₀ n) := fun n ↦ div_pos (hf₀ n) (sub_pos.mpr (hk n))
  have hσ₀' : ∀ n, 0 < σ₀ n / (k n - ϕ₀ n) := fun n ↦ div_pos (hσ₀ n) (sub_pos.mpr (hk n))
  have hlim' : Tendsto (fun n ↦ (σ₀ n / (k n - ϕ₀ n)) ^ 2 / (f₀ n / (k n - ϕ₀ n)))
      atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    have hsub : k n - ϕ₀ n ≠ 0 := (sub_pos.mpr (hk n)).ne'
    field_simp [hsub]
  have h := tendsto_standardizedPhaseIncrementLaw_gaussianReal hf₀' hσ₀' hf₁ hσ₁ hlim'
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  exact (standardizedSampledPhaseLaw_eq_standardizedPhaseIncrementLaw (hk n)).symm

/-- **Uniform Lévy–Prokhorov Convergence of Standardized `sampledPhaseLaw`** (`main.tex`,
Appendix A.3, line 794): holds uniformly over `(ϕ₀, ϕ₁, f₁, σ₁, k)` with `ϕ₀ < k, f₁ > 0, σ₁ > 0`
as `σ₀² / ((k - ϕ₀) f₀) → 0`. -/
theorem tendsto_levyProkhorovDist_standardizedSampledPhaseLaw_uniform :
    ∀ ε > 0, ∃ δ > 0, ∀ ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ,
      0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → ϕ₀ < k →
        σ₀ ^ 2 / ((k - ϕ₀) * f₀) < δ →
          levyProkhorovDist (standardizedSampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k)
            (gaussianReal 0 1) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := tendsto_levyProkhorovDist_standardizedPhaseIncrementLaw_uniform ε hε
  refine ⟨δ, hδ, fun ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hf₁ hσ₁ hk hlt ↦ ?_⟩
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  rw [standardizedSampledPhaseLaw_eq_standardizedPhaseIncrementLaw hk]
  refine h (f₀ / (k - ϕ₀)) (σ₀ / (k - ϕ₀)) f₁ σ₁ (div_pos hf₀ hsub) (div_pos hσ₀ hsub) hf₁ hσ₁ ?_
  rwa [show (σ₀ / (k - ϕ₀)) ^ 2 / (f₀ / (k - ϕ₀)) = σ₀ ^ 2 / ((k - ϕ₀) * f₀) by
    field_simp [hsub.ne']]

/-! ### Section 3: Section 2.4 Corollary 3 (Jitter Transfer Principle) & Remarks 2–3 -/

/-- Jitter-free rising-edge time `t_k = (k - ϕ₀) / f₀` (`main.tex`, Appendix A.3, line 785). -/
def jitterFreeRisingEdge (ϕ₀ f₀ k : ℝ) : ℝ := (k - ϕ₀) / f₀
/-- Jitter-transferred Gaussian approximation `N(ϕ₁ + t_k f₁, t_k σ'²)` to `Φ₁(T_k)`
(`main.tex`, Corollary 3 & Appendix A.3, lines 304–313, 785–794). -/
def transferredPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) : Measure ℝ :=
  gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
    (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * (transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2))
/-- Jitter-transferred Gaussian approximation `N(f₁ / f₀, σ'² / f₀)` to `Φ₁(T_{k+1}) - Φ₁(T_k)`
(`main.tex`, Corollary 3, lines 304–313). -/
def transferredIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) : Measure ℝ :=
  gaussianReal (f₁ / f₀) (Real.toNNReal ((transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 / f₀))

theorem jitterFreeRisingEdge_def (ϕ₀ f₀ k : ℝ) :
    jitterFreeRisingEdge ϕ₀ f₀ k = (k - ϕ₀) / f₀ := rfl
theorem transferredPhaseLaw_def (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) :
    transferredPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k =
      gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
        (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * (transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2)) :=
  rfl
theorem transferredIncrementLaw_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    transferredIncrementLaw f₀ σ₀ f₁ σ₁ =
      gaussianReal (f₁ / f₀) (Real.toNNReal ((transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 / f₀)) := rfl
/-- The transferred Gaussian phase law is a probability measure. -/
instance isProbabilityMeasure_transferredPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ) :
    IsProbabilityMeasure (transferredPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) := by
  rw [transferredPhaseLaw_def]; infer_instance
/-- The transferred Gaussian phase-increment law is a probability measure. -/
instance isProbabilityMeasure_transferredIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) :
    IsProbabilityMeasure (transferredIncrementLaw f₀ σ₀ f₁ σ₁) := by
  rw [transferredIncrementLaw_def]; infer_instance

/-- Bridge between `transferredVolatility` (Section 2.4) and `pairwiseTransferredVar`
(Section 3.1): `(transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 = pairwiseTransferredVar f₀ σ₀ f₁ σ₁`. -/
theorem transferredVolatility_sq_eq_pairwiseTransferredVar (f₀ σ₀ f₁ σ₁ : ℝ) :
    (transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 = pairwiseTransferredVar f₀ σ₀ f₁ σ₁ := by
  rw [transferredVolatility_sq, pairwiseTransferredVar_def]
/-- Positivity of `jitterFreeRisingEdge ϕ₀ f₀ k` for `0 < f₀` and `ϕ₀ < k`. -/
theorem jitterFreeRisingEdge_pos {ϕ₀ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ < k) :
    0 < jitterFreeRisingEdge ϕ₀ f₀ k := div_pos (sub_pos.mpr hk) hf₀
/-- **Appendix A.3 Exact Mean of the Sampled Phase `Φ₁(T_k)`** (`main.tex`, Eq. (30), line 788). -/
theorem integral_id_sampledPhaseLaw_eq_jitterFreeRisingEdge {ϕ₀ f₀ σ₀ k : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) :
    ∫ x, x ∂(sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁ := by
  have hμ_ig : 0 < (k - ϕ₀) / f₀ := div_pos (sub_pos.mpr hk) hf₀
  have hlam_ig : 0 < (k - ϕ₀) ^ 2 / σ₀ ^ 2 :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hk)) (sq_pos_of_pos hσ₀)
  have := isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [sampledPhaseLaw_def,
    integral_id_normalVarianceMeanMixture ϕ₁ f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig, jitterFreeRisingEdge_def]; ring
/-- **Corollary 3 Mean Equivalence** (`main.tex`, Appendix A.3, lines 788–793). -/
theorem integral_id_sampledPhaseLaw_eq_transferredPhaseLaw {ϕ₀ f₀ σ₀ k : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) :
    ∫ x, x ∂(sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      ∫ x, x ∂(transferredPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) := by
  rw [integral_id_sampledPhaseLaw_eq_jitterFreeRisingEdge hf₀ hσ₀ hk, transferredPhaseLaw_def,
    integral_id_gaussianReal]
/-- **Appendix A.3 Exact Variance of the Sampled Phase `Φ₁(T_k)`** (`main.tex`, line 789). -/
theorem variance_id_sampledPhaseLaw_eq_transferredVolatility_sq {ϕ₀ f₀ σ₀ k : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) :
    variance id (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      jitterFreeRisingEdge ϕ₀ f₀ k * (transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have hμ_ig : 0 < (k - ϕ₀) / f₀ := div_pos hsub hf₀
  have hlam_ig : 0 < (k - ϕ₀) ^ 2 / σ₀ ^ 2 := div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀)
  have := isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [sampledPhaseLaw_def,
    variance_id_normalVarianceMeanMixture ϕ₁ f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    variance_id_inverseGaussianMeasure hμ_ig hlam_ig,
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig,
    jitterFreeRisingEdge_def, transferredVolatility_sq]
  field_simp [hf₀.ne', hσ₀.ne', hsub.ne']
/-- **Corollary 3 Variance Equivalence** (`main.tex`, Appendix A.3, lines 789–793). -/
theorem variance_id_sampledPhaseLaw_eq_transferredPhaseLaw {ϕ₀ f₀ σ₀ k : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) (ϕ₁ f₁ σ₁ : ℝ) :
    variance id (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      variance id (transferredPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) := by
  rw [variance_id_sampledPhaseLaw_eq_transferredVolatility_sq hf₀ hσ₀ hk, transferredPhaseLaw_def,
    variance_id_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg (jitterFreeRisingEdge_pos hf₀ hk).le (sq_nonneg _))]
/-- Exact mean of the one-cycle phase increment `phaseIncrementLaw`: `E[ΔΦ] = f₁ / f₀`. -/
theorem integral_id_phaseIncrementLaw_eq_mean {f₀ σ₀ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (f₁ σ₁ : ℝ) :
    ∫ x, x ∂(phaseIncrementLaw f₀ σ₀ f₁ σ₁) = phaseIncrementMean f₀ f₁ := by
  have hμ_ig : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam_ig : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have := isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [phaseIncrementLaw_def,
    integral_id_normalVarianceMeanMixture 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig, phaseIncrementMean_def]; ring
/-- Exact variance of the one-cycle phase increment `phaseIncrementLaw`: `Var[ΔΦ] = v ^ 2`. -/
theorem variance_id_phaseIncrementLaw_eq_std_sq {f₀ σ₀ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (f₁ σ₁ : ℝ) :
    variance id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) = (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 := by
  have hμ_ig : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam_ig : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have := isProbabilityMeasure_inverseGaussianMeasure hμ_ig hlam_ig
  rw [phaseIncrementLaw_def,
    variance_id_normalVarianceMeanMixture 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    variance_id_inverseGaussianMeasure hμ_ig hlam_ig,
    integral_id_inverseGaussianMeasure hμ_ig hlam_ig, phaseIncrementStd_sq hf₀]
  field_simp [hf₀.ne', hσ₀.ne']; ring
/-- Relation between `phaseIncrementStd` and `transferredVolatility`. -/
theorem phaseIncrementStd_eq_transferredVolatility_div_sqrt {f₀ : ℝ} (hf₀ : 0 < f₀)
    (σ₀ f₁ σ₁ : ℝ) :
    phaseIncrementStd f₀ σ₀ f₁ σ₁ = transferredVolatility f₀ σ₀ f₁ σ₁ / √f₀ := by
  rw [phaseIncrementStd_def, transferredVolatility_def, ← Real.sqrt_div' _ hf₀.le]
  congr 1; field_simp [hf₀.ne']; ring
/-- Law of the standardized transferred one-cycle phase increment `(Z - μ) / v`. -/
def standardizedTransferredIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) : Measure ℝ :=
  (transferredIncrementLaw f₀ σ₀ f₁ σ₁).map
    (fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁)
theorem standardizedTransferredIncrementLaw_def (f₀ σ₀ f₁ σ₁ : ℝ) :
    standardizedTransferredIncrementLaw f₀ σ₀ f₁ σ₁ =
      (transferredIncrementLaw f₀ σ₀ f₁ σ₁).map
        (fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁) := rfl
/-- The standardized transferred phase-increment law is a probability measure. -/
instance isProbabilityMeasure_standardizedTransferredIncrementLaw (f₀ σ₀ f₁ σ₁ : ℝ) :
    IsProbabilityMeasure (standardizedTransferredIncrementLaw f₀ σ₀ f₁ σ₁) := by
  rw [standardizedTransferredIncrementLaw_def]; infer_instance

/-- Standardizing `transferredIncrementLaw f₀ σ₀ f₁ σ₁` yields `N(0, 1)`. -/
theorem standardizedTransferredIncrementLaw_eq_gaussianReal {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₁ : 0 < σ₁) :
    standardizedTransferredIncrementLaw f₀ σ₀ f₁ σ₁ = gaussianReal 0 1 := by
  have hv2 : (phaseIncrementStd f₀ σ₀ f₁ σ₁) ^ 2 =
      (transferredVolatility f₀ σ₀ f₁ σ₁) ^ 2 / f₀ := by
    rw [phaseIncrementStd_eq_transferredVolatility_div_sqrt hf₀, div_pow, Real.sq_sqrt hf₀.le]
  set μ := phaseIncrementMean f₀ f₁; set v := phaseIncrementStd f₀ σ₀ f₁ σ₁
  have hv : 0 < v := phaseIncrementStd_pos hf₀ hσ₁
  rw [standardizedTransferredIncrementLaw_def, transferredIncrementLaw_def,
    show (fun z : ℝ ↦ (z - μ) / v) = fun z ↦ -(μ / v) + v⁻¹ * z by ext z; ring,
    gaussianReal_map_const_add_const_mul]
  congr 1
  · dsimp [μ]; rw [phaseIncrementMean_def]; field_simp [hv.ne']; ring
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity), ← hv2, inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos hv).ne', NNReal.coe_one]

/-- Standardizing `transferredIncrementLaw f₀ σ₀ f₁ σ₁` yields `N(0, 1)`. -/
theorem map_standardize_transferredIncrementLaw {f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₁ : 0 < σ₁) :
    (transferredIncrementLaw f₀ σ₀ f₁ σ₁).map
        (fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁) =
      gaussianReal 0 1 :=
  standardizedTransferredIncrementLaw_eq_gaussianReal hf₀ hσ₁

/-- **Corollary 3 Asymptotic Equivalence (`cor:transfer`, lines 304–313)**: matching-parameter
Lévy–Prokhorov convergence between `standardizedPhaseIncrementLaw` and
`standardizedTransferredIncrementLaw` as `σ₀² / f₀ → 0`. -/
theorem tendsto_standardizedPhaseIncrementLaw_transferredIncrementLaw
    {f₀ σ₀ f₁ σ₁ : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ levyProkhorovDist
        (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
        (standardizedTransferredIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n)))
      atTop (𝓝 0) := by
  have hweak := tendsto_standardizedPhaseIncrementLaw_gaussianReal hf₀ hσ₀ hf₁ hσ₁ hlim
  have hLP := (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).continuous.tendsto
    ⟨gaussianReal 0 1, inferInstance⟩ |>.comp hweak
  rw [tendsto_iff_dist_tendsto_zero] at hLP
  refine hLP.congr fun n ↦ ?_
  change levyProkhorovDist (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
      (gaussianReal 0 1) =
    levyProkhorovDist (standardizedPhaseIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
      (standardizedTransferredIncrementLaw (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
  rw [standardizedTransferredIncrementLaw_eq_gaussianReal (hf₀ n) (hσ₁ n)]

/-- **Corollary 3 Uniform Equivalence (`cor:transfer`, lines 304–313)**: uniform over all
`f₁ > 0, σ₁ > 0` as `σ₀² / f₀ → 0`. -/
theorem tendsto_levyProkhorovDist_standardized_eq_transferred_uniform :
    ∀ ε > 0, ∃ δ > 0, ∀ f₀ σ₀ f₁ σ₁ : ℝ,
      0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → σ₀ ^ 2 / f₀ < δ →
        levyProkhorovDist (standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁)
          (standardizedTransferredIncrementLaw f₀ σ₀ f₁ σ₁) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := tendsto_levyProkhorovDist_standardizedPhaseIncrementLaw_uniform ε hε
  refine ⟨δ, hδ, fun f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt ↦ ?_⟩
  rw [standardizedTransferredIncrementLaw_eq_gaussianReal hf₀ hσ₁]
  exact h f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt

/-- **Corollary 3 Fixed-Parameter Small-Jitter Convergence of `sampledPhaseLaw`**
(`main.tex`, lines 304–313 & Appendix A.3): as `σ₀ n → 0`, `sampledPhaseLaw` converges weakly
to the jitter-free-clock Gaussian `N(ϕ₁ + t_k f₁, t_k σ₁²)`. -/
theorem tendsto_sampledPhaseLaw_gaussianReal_of_tendsto_zero
    {ϕ₀ f₀ ϕ₁ f₁ σ₁ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ < k)
    {σ₀ : ℕ → ℝ} (hσ₀ : ∀ n, 0 < σ₀ n) (hlim : Tendsto σ₀ atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k,
        isProbabilityMeasure_sampledPhaseLaw hf₀ (hσ₀ n) hk ϕ₁ f₁ σ₁⟩)
      atTop
      (𝓝 ⟨gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
        (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2)), inferInstance⟩) := by
  set tₖ := jitterFreeRisingEdge ϕ₀ f₀ k
  set m := ϕ₁ + tₖ * f₁
  set v := Real.toNNReal (tₖ * σ₁ ^ 2)
  have htₖ : 0 < tₖ := jitterFreeRisingEdge_pos hf₀ hk
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have hσ₀2 : Tendsto (fun n ↦ (σ₀ n) ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
  refine tendsto_gaussianReal_of_tendsto_mgf m v zero_lt_one (fun s _ ↦ ?_) (fun s _ ↦ ?_)
  · let u : ℝ := f₁ * s + σ₁ ^ 2 * s ^ 2 / 2
    have hlim_u : Tendsto (fun n ↦ 2 * (σ₀ n) ^ 2 * u) atTop (𝓝 0) := by
      simpa using (hσ₀2.const_mul 2).mul_const u
    filter_upwards [hlim_u.eventually (gt_mem_nhds (sq_pos_of_pos hf₀))] with n hn
    have hle : u ≤ ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2) / (2 * ((k - ϕ₀) / f₀) ^ 2) := by
      rw [show ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2) / (2 * ((k - ϕ₀) / f₀) ^ 2) =
          f₀ ^ 2 / (2 * (σ₀ n) ^ 2) by field_simp [hf₀.ne', (hσ₀ n).ne', hsub.ne']]
      rw [le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos (hσ₀ n)))]
      linarith
    have hmem : u ∈ integrableExpSet id
        (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2)) := by
      rw [integrableExpSet_id_inverseGaussianMeasure (div_pos hsub hf₀)
        (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos (hσ₀ n))), mem_Iic]
      exact hle
    have h_int : Integrable (fun z ↦ Real.exp (s * z))
        (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) := by
      rw [sampledPhaseLaw_def]
      exact (mem_integrableExpSet_id_normalVarianceMeanMixture_iff ϕ₁ f₁ σ₁
        ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) s).mpr hmem
    exact h_int
  · let u : ℝ := f₁ * s + σ₁ ^ 2 * s ^ 2 / 2
    let x : ℕ → ℝ := fun n ↦ 2 * (σ₀ n) ^ 2 * u / f₀ ^ 2
    have hx_lim : Tendsto x atTop (𝓝 0) := by
      simpa [x] using ((hσ₀2.const_mul 2).mul_const u).div_const (f₀ ^ 2)
    have hden : Tendsto (fun n ↦ 1 + √(1 - x n)) atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim).sqrt)
      rw [sub_zero, Real.sqrt_one, one_add_one_eq_two] at h
      exact h
    have hexp := (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := ϕ₁ * s)).add
      ((tendsto_const_nhds (x := 2 * tₖ * u)).div hden two_ne_zero))
    have hmgf_lim : Tendsto
        (fun n ↦ Real.exp (ϕ₁ * s + (2 * tₖ * u) / (1 + √(1 - x n))))
        atTop (𝓝 (mgf id (gaussianReal m v) s)) := by
      rw [mgf_id_gaussianReal]
      dsimp only
      rw [Real.coe_toNNReal _ (mul_nonneg htₖ.le (sq_nonneg _))]
      have heq : m * s + tₖ * σ₁ ^ 2 * s ^ 2 / 2 = ϕ₁ * s + 2 * tₖ * u / 2 := by
        dsimp [m, u]; ring
      rw [heq]; exact hexp
    refine hmgf_lim.congr' ?_
    filter_upwards [hx_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hx_lt
    have hle : u ≤ ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2) / (2 * ((k - ϕ₀) / f₀) ^ 2) := by
      rw [show ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2) / (2 * ((k - ϕ₀) / f₀) ^ 2) =
          f₀ ^ 2 / (2 * (σ₀ n) ^ 2) by field_simp [hf₀.ne', (hσ₀ n).ne', hsub.ne']]
      rw [le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos (hσ₀ n)))]
      have hf₀_sq : 0 < f₀ ^ 2 := sq_pos_of_pos hf₀
      have hlt_u : 2 * (σ₀ n) ^ 2 * u < 1 / 2 * f₀ ^ 2 := by
        dsimp [x] at hx_lt; rwa [div_lt_iff₀ hf₀_sq] at hx_lt
      nlinarith
    have hmem : u ∈ integrableExpSet id
        (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2)) := by
      rw [integrableExpSet_id_inverseGaussianMeasure (div_pos hsub hf₀)
        (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos (hσ₀ n))), mem_Iic]
      exact hle
    change _ = mgf id (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) s
    rw [sampledPhaseLaw_def,
      mgf_id_normalVarianceMeanMixture ϕ₁ f₁ σ₁
        ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) hmem,
      mgf_id_inverseGaussianMeasure (div_pos hsub hf₀)
        (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos (hσ₀ n))) hle,
      ← Real.exp_add]
    congr 2
    have hrad : 1 - 2 * ((k - ϕ₀) / f₀) ^ 2 * u / ((k - ϕ₀) ^ 2 / (σ₀ n) ^ 2) = 1 - x n := by
      dsimp [x]; congr 1; field_simp [hf₀.ne', (hσ₀ n).ne', hsub.ne']
    have hpos_den : 0 < 1 + √(1 - x n) := by linarith [Real.sqrt_nonneg (1 - x n)]
    have hsqrt_id : 1 - √(1 - x n) = x n / (1 + √(1 - x n)) := by
      rw [eq_div_iff hpos_den.ne']
      calc (1 - √(1 - x n)) * (1 + √(1 - x n)) = 1 - (√(1 - x n)) ^ 2 := by ring
        _ = x n := by rw [Real.sq_sqrt (by linarith)]; ring
    rw [hrad, hsqrt_id]
    dsimp [x, tₖ]; rw [jitterFreeRisingEdge_def]
    field_simp [hf₀.ne', (hσ₀ n).ne', hsub.ne']

/-- **Corollary 3 Fixed-Parameter Small-Jitter Convergence of `transferredPhaseLaw`**:
as `σ₀ n → 0`, `transferredPhaseLaw` converges weakly to the same jitter-free-clock Gaussian
`N(ϕ₁ + t_k f₁, t_k σ₁²)`. -/
theorem tendsto_transferredPhaseLaw_gaussianReal_of_tendsto_zero
    {ϕ₀ f₀ ϕ₁ f₁ σ₁ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ < k)
    {σ₀ : ℕ → ℝ} (hlim : Tendsto σ₀ atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k, inferInstance⟩)
      atTop
      (𝓝 ⟨gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
        (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2)), inferInstance⟩) := by
  set tₖ := jitterFreeRisingEdge ϕ₀ f₀ k
  set m := ϕ₁ + tₖ * f₁
  set v := Real.toNNReal (tₖ * σ₁ ^ 2)
  have htₖ : 0 < tₖ := jitterFreeRisingEdge_pos hf₀ hk
  refine tendsto_gaussianReal_of_tendsto_mgf m v zero_lt_one
    (fun s _ ↦ Eventually.of_forall fun n ↦
      show Integrable (fun x ↦ Real.exp (s * x))
          (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) from by
        rw [transferredPhaseLaw_def]; exact integrable_exp_mul_gaussianReal s)
    (fun s _ ↦ ?_)
  have hv_lim : Tendsto (fun n ↦
      ((Real.toNNReal (tₖ * (transferredVolatility f₀ (σ₀ n) f₁ σ₁) ^ 2) : ℝ≥0) : ℝ))
      atTop (𝓝 ((v : ℝ≥0) : ℝ)) := by
    have hσ₀2 : Tendsto (fun n ↦ (σ₀ n) ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
    have hbase : Tendsto (fun n ↦ tₖ * ((f₁ / f₀) ^ 2 * (σ₀ n) ^ 2 + σ₁ ^ 2))
        atTop (𝓝 (tₖ * σ₁ ^ 2)) := by
      simpa using ((hσ₀2.const_mul ((f₁ / f₀) ^ 2)).add_const (σ₁ ^ 2)).const_mul tₖ
    rw [Real.coe_toNNReal _ (mul_nonneg htₖ.le (sq_nonneg _))]
    refine hbase.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Real.coe_toNNReal _ (mul_nonneg htₖ.le (sq_nonneg _)), transferredVolatility_sq]
  change Tendsto (fun n ↦ mgf id (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) s)
    atTop (𝓝 (mgf id (gaussianReal m v) s))
  simp only [transferredPhaseLaw_def, mgf_id_gaussianReal]
  exact (Real.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := m * s)).add ((hv_lim.mul_const (s ^ 2)).div_const 2))

/-- **Corollary 3 Unstandardized Phase Lévy–Prokhorov Equivalence** (`main.tex`, lines 304–313):
for fixed `0 < f₀` and `ϕ₀ < k`, as `σ₀ n → 0` (`σ₀ n > 0`), the Lévy–Prokhorov distance between
`sampledPhaseLaw` and `transferredPhaseLaw` vanishes. -/
theorem tendsto_levyProkhorovDist_sampledPhaseLaw_transferredPhaseLaw_of_tendsto_zero
    {ϕ₀ f₀ ϕ₁ f₁ σ₁ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ < k)
    {σ₀ : ℕ → ℝ} (hσ₀ : ∀ n, 0 < σ₀ n) (hlim : Tendsto σ₀ atTop (𝓝 0)) :
    Tendsto (fun n ↦ levyProkhorovDist
        (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k)
        (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k))
      atTop (𝓝 0) := by
  let γ := gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
    (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2))
  have h1 :=
    (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).continuous.tendsto
      ⟨γ, inferInstance⟩ |>.comp
        (tendsto_sampledPhaseLaw_gaussianReal_of_tendsto_zero hf₀ hk hσ₀ hlim)
  have h2 :=
    (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).continuous.tendsto
      ⟨γ, inferInstance⟩ |>.comp
        (tendsto_transferredPhaseLaw_gaussianReal_of_tendsto_zero hf₀ hk hlim)
  rw [tendsto_iff_dist_tendsto_zero] at h1 h2
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by simpa using h1.add h2)
  have := isProbabilityMeasure_sampledPhaseLaw hf₀ (hσ₀ n) hk ϕ₁ f₁ σ₁
  have hcomm : levyProkhorovDist γ (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) =
      levyProkhorovDist (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) γ :=
    levyProkhorovDist_comm _ _
  calc levyProkhorovDist (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k)
        (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k)
      ≤ levyProkhorovDist (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) γ +
          levyProkhorovDist γ (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) :=
        levyProkhorovDist_triangle _ _ _
    _ = levyProkhorovDist (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) γ +
          levyProkhorovDist (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) γ := by rw [hcomm]

/-- Borel measurability of the 1-periodic square wave `squareWave α`. -/
@[fun_prop]
theorem measurable_squareWave (α : ℝ) : Measurable (squareWave α) := by
  rw [show squareWave α = fun x ↦ if Int.fract x < α then (1 : ℝ) else 0 from
    funext (squareWave_def α)]
  exact Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

/-- Under any non-degenerate Gaussian `gaussianReal m v` (`v ≠ 0`), `squareWave α` is
continuous almost everywhere (`{x | ¬ ContinuousAt (squareWave α) x}` is contained in the
countable union `ℤ ∪ (ℤ + α)`). -/
theorem ae_continuousAt_squareWave_gaussianReal (α m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ x ∂gaussianReal m v, ContinuousAt (squareWave α) x := by
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  let D : Set ℝ := Set.range (Int.cast : ℤ → ℝ) ∪ Set.range (fun z : ℤ ↦ (z : ℝ) + α)
  have hD_null : gaussianReal m v D = 0 :=
    ((Set.countable_range _).union (Set.countable_range _)).measure_zero _
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hD_null)
  by_contra hx_not
  simp only [D, Set.mem_union, Set.mem_range, not_or, not_exists] at hx_not
  have hx_ne_floor : x ≠ (⌊x⌋ : ℝ) := fun h ↦ hx_not.1 ⌊x⌋ h.symm
  have hcf : ContinuousAt Int.fract x := continuousAt_fract hx_ne_floor
  have hne_alpha : Int.fract x ≠ α := fun h ↦ hx_not.2 ⌊x⌋ (by rw [← h, Int.fract]; ring)
  apply hx
  rcases hne_alpha.lt_or_gt with hlt | hgt
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hcf.preimage_mem_nhds (Iio_mem_nhds hlt)] with y (hy : Int.fract y < α)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hcf.preimage_mem_nhds (Ioi_mem_nhds hgt)] with y (hy : α < Int.fract y)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.le)).symm

/-- **Corollary 3 Bit-Sampling Transfer (`cor:transfer`, lines 304–313)**: for fixed `0 < f₀`,
`0 < σ₁`, `ϕ₀ < k`, and `σ₀ n → 0` (`σ₀ n > 0`), both `(sampledPhaseLaw ...).map (squareWave α)`
and `(transferredPhaseLaw ...).map (squareWave α)` converge weakly to `(gaussianReal ...).map
(squareWave α)`, their Lévy–Prokhorov distance tends to `0`, and their bit-`1` probabilities
converge together. -/
theorem tendsto_sampledPhaseLaw_map_squareWave_and_transferred
    {ϕ₀ f₀ ϕ₁ f₁ σ₁ k : ℝ} (α : ℝ) (hf₀ : 0 < f₀) (hσ₁ : 0 < σ₁) (hk : ϕ₀ < k)
    {σ₀ : ℕ → ℝ} (hσ₀ : ∀ n, 0 < σ₀ n) (hlim : Tendsto σ₀ atTop (𝓝 0)) :
    let γ : Measure ℝ := gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
      (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2))
    let γp : ProbabilityMeasure ℝ := ⟨γ, inferInstance⟩
    (∀ n, IsProbabilityMeasure (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k)) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦ ProbabilityMeasure.map ⟨sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k,
          isProbabilityMeasure_sampledPhaseLaw hf₀ (hσ₀ n) hk ϕ₁ f₁ σ₁⟩ (squareWave α))
        atTop (𝓝 (ProbabilityMeasure.map γp (squareWave α))) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦ ProbabilityMeasure.map
          ⟨transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k, inferInstance⟩ (squareWave α))
        atTop (𝓝 (ProbabilityMeasure.map γp (squareWave α))) ∧
      Tendsto (fun n ↦ levyProkhorovDist
          ((sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α))
          ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |(sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real {x | Int.fract x < α} -
          (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real {x | Int.fract x < α}|)
        atTop (𝓝 0) := by
  intro γ γp
  have hprob : ∀ n, IsProbabilityMeasure (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k) :=
    fun n ↦ isProbabilityMeasure_sampledPhaseLaw hf₀ (hσ₀ n) hk ϕ₁ f₁ σ₁
  have hv_ne : Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (mul_pos (jitterFreeRisingEdge_pos hf₀ hk) (sq_pos_of_pos hσ₁)))
  have hae : ∀ᵐ x ∂γ, ContinuousAt (squareWave α) x :=
    ae_continuousAt_squareWave_gaussianReal α _ hv_ne
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k, hprob n⟩
  let νs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k, inferInstance⟩
  have hmap1 : Tendsto (fun n ↦ (μs n).map (squareWave α)) atTop
      (𝓝 (γp.map (squareWave α))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
      (tendsto_sampledPhaseLaw_gaussianReal_of_tendsto_zero hf₀ hk hσ₀ hlim)
      (measurable_squareWave α) hae
  have hmap2 : Tendsto (fun n ↦ (νs n).map (squareWave α)) atTop
      (𝓝 (γp.map (squareWave α))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
      (tendsto_transferredPhaseLaw_gaussianReal_of_tendsto_zero hf₀ hk hlim)
      (measurable_squareWave α) hae
  have hLP1 := (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω :=
    ℝ)).continuous.tendsto
    (γp.map (squareWave α)) |>.comp hmap1
  have hLP2 := (MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω :=
    ℝ)).continuous.tendsto
    (γp.map (squareWave α)) |>.comp hmap2
  rw [tendsto_iff_dist_tendsto_zero] at hLP1 hLP2
  have hLP : Tendsto (fun n ↦ levyProkhorovDist
      ((sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α))
      ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by simpa using hLP1.add hLP2)
    have htri := levyProkhorovDist_triangle
      ((sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α))
      (γ.map (squareWave α))
      ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α))
    have hcomm : levyProkhorovDist (γ.map (squareWave α))
        ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α)) =
        levyProkhorovDist ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α))
          (γ.map (squareWave α)) := levyProkhorovDist_comm _ _
    rw [hcomm] at htri
    exact htri
  let φ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ max 0 (min y 1), by fun_prop⟩ 1 fun x y ↦ by
      rw [Real.dist_eq]; simp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max 0 (min x 1) := le_max_left _ _
      have hx1 : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have hy0 : 0 ≤ max 0 (min y 1) := le_max_left _ _
      have hy1 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_φ (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      ∫ y, φ y ∂(μ.map (squareWave α)) = μ.real {x : ℝ | Int.fract x < α} := by
    rw [integral_map (measurable_squareWave α).aemeasurable φ.continuous.aestronglyMeasurable]
    have hfun : (fun x ↦ φ (squareWave α x)) =
        {x : ℝ | Int.fract x < α}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; simp only [φ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        squareWave_def]
      split_ifs with hx <;> simp [hx]
    rw [hfun, integral_indicator (measurableSet_lt measurable_fract measurable_const),
      setIntegral_const, smul_eq_mul, mul_one]
  have hprob1 : Tendsto (fun n ↦ (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real
      {x : ℝ | Int.fract x < α}) atTop (𝓝 (γ.real {x : ℝ | Int.fract x < α})) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap1) φ
    simp only [ProbabilityMeasure.toMeasure_map] at ht
    rw [hint_φ] at ht
    exact ht.congr fun n ↦ hint_φ _
  have hprob2 : Tendsto (fun n ↦ (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real
      {x : ℝ | Int.fract x < α}) atTop (𝓝 (γ.real {x : ℝ | Int.fract x < α})) := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap2) φ
    simp only [ProbabilityMeasure.toMeasure_map] at ht
    rw [hint_φ] at ht
    exact ht.congr fun n ↦ hint_φ _
  have hbit : Tendsto (fun n ↦ |(sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real
      {x | Int.fract x < α} -
      (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real {x | Int.fract x < α}|) atTop (𝓝 0) := by
    simpa using (hprob1.sub hprob2).abs
  exact ⟨hprob, hmap1, hmap2, hLP, hbit⟩

/-- **Jitter-Free Clock Rising-Edge Time (`WithTop ℝ≥0`)**: for `σ₀ = 0`, `0 < f₀`, and `ϕ₀ ≤ k`,
the `k`-th rising edge occurs deterministically at `jitterFreeRisingEdge ϕ₀ f₀ k`. -/
theorem risingEdgeTime_jitterFree {Ω : Type*} {ϕ₀ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ ≤ k)
    (W₀ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    risingEdgeTime ϕ₀ f₀ 0 W₀ k ω =
      (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k) : WithTop ℝ≥0) := by
  let t₀ : ℝ≥0 := Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k)
  have ht₀_coe : (t₀ : ℝ) = jitterFreeRisingEdge ϕ₀ f₀ k :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hk) hf₀.le)
  have hphase (t : ℝ≥0) : oscillatorPhase ϕ₀ f₀ 0 W₀ t ω = ϕ₀ + f₀ * (t : ℝ) := by
    simp [oscillatorPhase_apply]
  have hcont : Continuous (fun t : ℝ≥0 ↦ oscillatorPhase ϕ₀ f₀ 0 W₀ t ω) := by
    simp_rw [hphase]; fun_prop
  have hmem : oscillatorPhase ϕ₀ f₀ 0 W₀ t₀ ω ∈ Ici k := by
    rw [mem_Ici, hphase, ht₀_coe, jitterFreeRisingEdge_def]
    have hmul : f₀ * ((k - ϕ₀) / f₀) = k - ϕ₀ := mul_div_cancel₀ _ hf₀.ne'
    linarith
  have hle : risingEdgeTime ϕ₀ f₀ 0 W₀ k ω ≤ (t₀ : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t₀) hmem
  have hge : (t₀ : WithTop ℝ≥0) ≤ risingEdgeTime ϕ₀ f₀ 0 W₀ k ω := by
    by_contra hlt; push Not at hlt
    have hfin : risingEdgeTime ϕ₀ f₀ 0 W₀ k ω ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hcont hfin
    change risingEdgeTime ϕ₀ f₀ 0 W₀ k ω = u at hu_eq
    rw [hu_eq, WithTop.coe_lt_coe] at hlt
    rw [mem_Ici, hphase] at hu_mem
    have hle_u : (t₀ : ℝ) ≤ (u : ℝ) := by
      rw [ht₀_coe, jitterFreeRisingEdge_def, div_le_iff₀ hf₀]; linarith
    exact hlt.not_ge (NNReal.coe_le_coe.mp hle_u)
  exact le_antisymm hle hge

/-- **Jitter-Free Clock Rising-Edge Time (`ℝ`)**: for `σ₀ = 0`, `0 < f₀`, and `ϕ₀ ≤ k`,
`risingEdgeTimeReal ϕ₀ f₀ 0 W₀ k ω = jitterFreeRisingEdge ϕ₀ f₀ k` (`main.tex`, line 785). -/
theorem risingEdgeTimeReal_jitterFree {Ω : Type*} {ϕ₀ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ ≤ k)
    (W₀ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    risingEdgeTimeReal ϕ₀ f₀ 0 W₀ k ω = jitterFreeRisingEdge ϕ₀ f₀ k := by
  rw [risingEdgeTimeReal_def, risingEdgeTime_jitterFree hf₀ hk W₀ ω, WithTop.untopD_coe]
  exact Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hk) hf₀.le)

/-- **Exact Law of Sampled Phase Under a Jitter-Free Clock (`σ₀ = 0`)**: for `0 < f₀`, `ϕ₀ ≤ k`,
and `IsPreBrownianReal W₁ P`, `sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k` has law
`N(ϕ₁ + t_k f₁, t_k σ₁²)`. -/
theorem hasLaw_sampledPhase_jitterFree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ : ℝ≥0 → Ω → ℝ} (hW₁ : IsPreBrownianReal W₁ P) (W₀ : ℝ≥0 → Ω → ℝ)
    {ϕ₀ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ ≤ k) (ϕ₁ f₁ σ₁ : ℝ) :
    HasLaw (sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k)
      (gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
        (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2))) P := by
  let t₀ : ℝ≥0 := Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k)
  have ht₀_coe : (t₀ : ℝ) = jitterFreeRisingEdge ϕ₀ f₀ k :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hk) hf₀.le)
  have hfun : sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k =
      fun ω ↦ (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁) + σ₁ * W₁ t₀ ω := by
    ext ω; rw [sampledPhase_def, risingEdgeTime_jitterFree hf₀ hk W₀ ω, WithTop.untopD_coe,
      oscillatorPhase_apply]
    change ϕ₁ + (f₁ * (t₀ : ℝ) + σ₁ * W₁ t₀ ω) = _
    rw [ht₀_coe]; ring
  rw [hfun]
  have hlaw : HasLaw (fun ω ↦ (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁) + σ₁ * W₁ t₀ ω)
      ((gaussianReal 0 t₀).map
        (fun z ↦ (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁) + σ₁ * z)) P :=
    (hasLaw_map (by fun_prop : Measurable
      (fun z ↦ (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁) + σ₁ * z)).aemeasurable).fun_comp
      (hW₁.hasLaw_eval t₀)
  rwa [gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
    show NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁) * t₀ =
        Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2) by
      apply NNReal.coe_injective
      have hnn : 0 ≤ jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2 :=
        mul_nonneg (by rw [jitterFreeRisingEdge_def]; exact div_nonneg (sub_nonneg.mpr hk) hf₀.le)
          (sq_nonneg _)
      rw [NNReal.coe_mul, NNReal.coe_mk, ht₀_coe, Real.coe_toNNReal _ hnn]
      ring] at hlaw

/-- **Exact Law of Sampled Bit Under a Jitter-Free Clock (`σ₀ = 0`)**: for `0 < f₀`, `ϕ₀ ≤ k`,
and `IsPreBrownianReal W₁ P`, `sampledBit α ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k` has law
`(N(ϕ₁ + t_k f₁, t_k σ₁²)).map (squareWave α)`. -/
theorem hasLaw_sampledBit_jitterFree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ : ℝ≥0 → Ω → ℝ} (hW₁ : IsPreBrownianReal W₁ P) (W₀ : ℝ≥0 → Ω → ℝ)
    {ϕ₀ f₀ k : ℝ} (hf₀ : 0 < f₀) (hk : ϕ₀ ≤ k) (α ϕ₁ f₁ σ₁ : ℝ) :
    HasLaw (sampledBit α ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k)
      ((gaussianReal (ϕ₁ + jitterFreeRisingEdge ϕ₀ f₀ k * f₁)
        (Real.toNNReal (jitterFreeRisingEdge ϕ₀ f₀ k * σ₁ ^ 2))).map (squareWave α)) P := by
  have hfun : sampledBit α ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k =
      squareWave α ∘ sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k :=
    funext (sampledBit_eq_squareWave_sampledPhase α ϕ₀ f₀ 0 ϕ₁ f₁ σ₁ W₀ W₁ k)
  rw [hfun]
  exact (hasLaw_map (measurable_squareWave α).aemeasurable).fun_comp
    (hasLaw_sampledPhase_jitterFree hW₁ W₀ hf₀ hk ϕ₁ f₁ σ₁)

/-- Effective transferred period jitter `σ'_per = √((f₀ / f₁) * σ₀_per ^ 2 + σ₁_per ^ 2)`
(`main.tex`, Remark 2, Eq. (15), line 326). -/
def transferredPeriodJitter (f₀ σ₀_per f₁ σ₁_per : ℝ) : ℝ :=
  √((f₀ / f₁) * σ₀_per ^ 2 + σ₁_per ^ 2)
theorem transferredPeriodJitter_def (f₀ σ₀_per f₁ σ₁_per : ℝ) :
    transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per = √((f₀ / f₁) * σ₀_per ^ 2 + σ₁_per ^ 2) := rfl
/-- **Remark 2 (Period Jitter Transfer, Squared Form, `main.tex`, lines 315–327)**. -/
theorem transferredVolatility_sq_periodJitter {f₀ f₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁)
    (σ₀_per σ₁_per : ℝ) :
    (transferredVolatility f₀ (σ₀_per * √(f₀ ^ 3)) f₁ (σ₁_per * √(f₁ ^ 3))) ^ 2 =
      (transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per) ^ 2 * f₁ ^ 3 := by
  rw [transferredVolatility_sq, transferredPeriodJitter_def, Real.sq_sqrt (by positivity),
    mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hf₀.ne', hf₁.ne']
/-- **Remark 2 (Period Jitter Transfer, Volatility Form, `main.tex`, Eq. (15), lines 315–327)**. -/
theorem transferredVolatility_periodJitter {f₀ f₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁)
    (σ₀_per σ₁_per : ℝ) :
    transferredVolatility f₀ (σ₀_per * √(f₀ ^ 3)) f₁ (σ₁_per * √(f₁ ^ 3)) =
      transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per * √(f₁ ^ 3) := by
  have hnonneg : 0 ≤ transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per * √(f₁ ^ 3) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc transferredVolatility f₀ (σ₀_per * √(f₀ ^ 3)) f₁ (σ₁_per * √(f₁ ^ 3))
      = √((transferredVolatility f₀ (σ₀_per * √(f₀ ^ 3)) f₁ (σ₁_per * √(f₁ ^ 3))) ^ 2) :=
        (Real.sqrt_sq (by rw [transferredVolatility_def]; exact Real.sqrt_nonneg _)).symm
    _ = √((transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per * √(f₁ ^ 3)) ^ 2) := by
        rw [transferredVolatility_sq_periodJitter hf₀ hf₁, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ f₁ ^ 3)]
    _ = transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per * √(f₁ ^ 3) := Real.sqrt_sq hnonneg
/-- Effective transferred time jitter `σ'_time = √(σ₀_time ^ 2 + σ₁_time ^ 2)` (`main.tex`,
Remark 3, line 334). -/
def transferredTimeJitter (σ₀_time σ₁_time : ℝ) : ℝ := √(σ₀_time ^ 2 + σ₁_time ^ 2)
theorem transferredTimeJitter_def (σ₀_time σ₁_time : ℝ) :
    transferredTimeJitter σ₀_time σ₁_time = √(σ₀_time ^ 2 + σ₁_time ^ 2) := rfl
/-- **Remark 3 (Time Jitter Transfer, `main.tex`, lines 330–337)**. -/
theorem transferredVolatility_timeJitter {f₀ f₁ : ℝ} (hf₀ : 0 < f₀) (hf₁ : 0 < f₁)
    (σ₀_time σ₁_time : ℝ) :
    transferredVolatility f₀ (f₀ * σ₀_time) f₁ (f₁ * σ₁_time) =
      f₁ * transferredTimeJitter σ₀_time σ₁_time := by
  calc transferredVolatility f₀ (f₀ * σ₀_time) f₁ (f₁ * σ₁_time)
      = √(f₁ ^ 2 * (σ₀_time ^ 2 + σ₁_time ^ 2)) := by
        rw [transferredVolatility_def]; congr 1; field_simp [hf₀.ne']
    _ = f₁ * transferredTimeJitter σ₀_time σ₁_time := by
        rw [Real.sqrt_mul (sq_nonneg f₁), Real.sqrt_sq hf₁.le, transferredTimeJitter_def]

end Papers.arxiv_2410_08259

end
