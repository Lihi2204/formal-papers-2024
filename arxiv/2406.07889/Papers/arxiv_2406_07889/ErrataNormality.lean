module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_07889.Defs
public import Papers.arxiv_2406_07889.ErrataKernelDeviation

import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
import PaperLib.Probability.StochasticIntegration.BifractionalWiener
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.DenselyOrdered
import Papers.arxiv_2406_07889.AsymptoticNormality
import Papers.arxiv_2406_07889.DeviationBounds
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Bias Scaling, Boundary, and Variance in Asymptotic Normality

Formal counterexamples on canonical bifractional Brownian motion and Duhamel SDE carriers showing
that the asymptotic normality statement for the rescaled kernel product estimator requires:

1. Replacing the two-term mixed-partial covariance integral `∬ G(u) G(v) K_{H,K}(u, v)` with the
   purely singular variance `singularKernelVar H K G` when `0 < K < 1`, even after fixing the sign
   of `β_{H,K}` (`not_tendsto_full_bifbmSecondDerivKernel_variance`).
2. Multiplying the `(k + 1)`-th order asymptotic bias term by `φ_ε ^ (k + 1)` inside the
   `ε ^ (-α)`-rescaled centering (`not_tendsto_unscaled_bias_estimator`).
3. Restricting the evaluation point `t` to the open interior `(0, T)` rather than the boundary
   endpoint `t = 0` (`not_tendsto_kernelEstimator_at_zero`).

## Main declarations

* `Papers.«arxiv-2406.07889».cubicMomentKernel`,
  `Papers.«arxiv-2406.07889».isOrderKernel_two_cubicMomentKernel`, and
  `Papers.«arxiv-2406.07889».integral_pow_three_cubicMomentKernel`: asymmetric compactly supported
  polynomial kernel of order `2` on `[-1, 1]` with nonzero third moment `-8 / 105`.
* `Papers.«arxiv-2406.07889».evenOrderTwoKernel`,
  `Papers.«arxiv-2406.07889».isOrderKernel_two_evenOrderTwoKernel`,
  `Papers.«arxiv-2406.07889».integral_pow_three_evenOrderTwoKernel`, and
  `Papers.«arxiv-2406.07889».integral_Icc_zero_one_evenOrderTwoKernel`: symmetric polynomial kernel
  of order `2` on `[-1, 1]` with vanishing third moment and half-line integral `1 / 2`.
* `Papers.«arxiv-2406.07889».not_tendsto_unscaled_bias_estimator`: divergence in law along
  `𝓝[>] 0` against every probability measure on `ℝ` when `bias` is subtracted without the
  `φ_ε ^ 3` factor at interior point `t = 1`.
* `Papers.«arxiv-2406.07889».not_tendsto_kernelEstimator_at_zero`: divergence in law along
  `𝓝[>] 0` against every probability measure on `ℝ` at boundary point `t = 0` even when `bias₀ = 0`
  so the `φ_ε ^ 3`-scaled and unscaled centerings coincide.
* `Papers.«arxiv-2406.07889».not_tendsto_full_bifbmSecondDerivKernel_variance`: for `H = 3 / 4`
  and `K = 4 / 5` (`0 < K < 1`), refutes convergence of the rescaled estimator to the centered
  Gaussian with the full two-term covariance integral variance for `posStepOrderTwoKernel`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 4 (Theorem 4.3, p. 8)
  and Section 5 (proof of Theorem 4.3, pp. 11–12).

## Formalization notes

* Corresponds to Items 1 and 4 in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### 1. Explicit order-`2` smoothing kernel witnesses -/

private lemma intervalIntegral_poly6 (a b c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ u in a..b,
        (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5 + c₆ * u ^ 6)) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4 + c₄ * b ^ 5 / 5 +
          c₅ * b ^ 6 / 6 + c₆ * b ^ 7 / 7) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4 + c₄ * a ^ 5 / 5 +
          c₅ * a ^ 6 / 6 + c₆ * a ^ 7 / 7) := by
  let F : ℝ → ℝ := fun u ↦
    c₀ * u + c₁ * u ^ 2 / 2 + c₂ * u ^ 3 / 3 + c₃ * u ^ 4 / 4 + c₄ * u ^ 5 / 5 +
      c₅ * u ^ 6 / 6 + c₆ * u ^ 7 / 7
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt F
        (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5 + c₆ * u ^ 6) u := by
    intro u _
    have hpow (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
        HasDerivAt (fun r : ℝ ↦ c * r ^ n / (n : ℝ)) (c * u ^ (n - 1)) u :=
      ((hasDerivAt_pow n u).const_mul c |>.div_const _).congr_deriv (by
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp [hne])
    have h0 : HasDerivAt (fun r : ℝ ↦ c₀ * r) c₀ u :=
      (hasDerivAt_id u).const_mul c₀ |>.congr_deriv (by ring)
    exact ((((((h0.add (by simpa using hpow c₁ 2 (by omega))).add
      (by simpa using hpow c₂ 3 (by omega))).add
      (by simpa using hpow c₃ 4 (by omega))).add
      (by simpa using hpow c₄ 5 (by omega))).add
      (by simpa using hpow c₅ 6 (by omega))).add
      (by simpa using hpow c₆ 7 (by omega)))
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5 + c₆ * u ^ 6)
      volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_indicator_Icc_mul_eq (f g : ℝ → ℝ) :
    (∫ u : ℝ, (Icc (-1 : ℝ) 1).indicator f u * g u) = ∫ u in (-1 : ℝ)..1, f u * g u := by
  have hsupp : ∀ u : ℝ, u ∉ Icc (-1 : ℝ) 1 → (Icc (-1 : ℝ) 1).indicator f u * g u = 0 :=
    fun u hu ↦ by simp [hu]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  simp [hu]

/-- Asymmetric compactly supported polynomial smoothing kernel of order `2` on `[-1, 1]` with
nonzero third moment `-8 / 105`. -/
noncomputable def cubicMomentKernel : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun u ↦ (9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3))

/-- Definitional unfolding of `cubicMomentKernel`. -/
theorem cubicMomentKernel_def :
    cubicMomentKernel =
      (Icc (-1 : ℝ) 1).indicator (fun u ↦ (9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)) := by
  rfl

/-- Evaluation lemma for `cubicMomentKernel`. -/
@[simp, grind =]
theorem cubicMomentKernel_apply (u : ℝ) :
    cubicMomentKernel u =
      (Icc (-1 : ℝ) 1).indicator
        (fun v ↦ (9 / 8 - (15 / 8) * v ^ 2) + (v - (5 / 3) * v ^ 3)) u := by
  rfl

private lemma abs_cubicMomentKernel_le (u : ℝ) : |cubicMomentKernel u| ≤ 6 := by
  rw [cubicMomentKernel_apply]
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hc1 : 0 ≤ 1 + u - u ^ 2 - u ^ 3 := by
      simpa [show (1 - u ^ 2) * (1 + u) = 1 + u - u ^ 2 - u ^ 3 by ring] using
        mul_nonneg (sub_nonneg.mpr hu2) (by linarith [hu.1] : 0 ≤ 1 + u)
    have hc2 : 0 ≤ 1 - u - u ^ 2 + u ^ 3 := by
      simpa [show (1 - u ^ 2) * (1 - u) = 1 - u - u ^ 2 + u ^ 3 by ring] using
        mul_nonneg (sub_nonneg.mpr hu2) (by linarith [hu.2] : 0 ≤ 1 - u)
    exact abs_le.mpr ⟨by linarith [sq_nonneg u, hu.1, hu.2],
      by linarith [sq_nonneg u, hu.1, hu.2]⟩
  · rw [Set.indicator_of_notMem hu, abs_zero]
    norm_num

/-- `cubicMomentKernel` is an order-`2` compactly supported smoothing kernel on `[-1, 1]`. -/
theorem isOrderKernel_two_cubicMomentKernel : IsOrderKernel 2 (-1) 1 cubicMomentKernel := by
  rw [isOrderKernel_iff, isCompactKernel_iff, cubicMomentKernel_def]
  refine ⟨⟨by norm_num, by norm_num,
    ((by fun_prop : Continuous fun u : ℝ ↦
      (9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)).measurable).indicator measurableSet_Icc,
    ⟨6, fun u ↦ by simpa only [cubicMomentKernel_apply] using abs_cubicMomentKernel_le u⟩,
    Set.support_indicator_subset, ?_⟩, fun j hj ↦ ?_⟩
  · have hcongr :
        EqOn ((Icc (-1 : ℝ) 1).indicator
          (fun u ↦ (9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)))
          (fun u : ℝ ↦
            (9 / 8) + 1 * u + (-15 / 8) * u ^ 2 + (-5 / 3) * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 +
              0 * u ^ 6)
          (uIcc (-1) 1) := fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      dsimp only
      rw [Set.indicator_of_mem hu]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]
    norm_num
  · have hj_cases : j = 1 ∨ j = 2 := by
      have hm := Finset.mem_Icc.mp hj
      omega
    have hcomm : (∫ u : ℝ, u ^ j *
          (Icc (-1 : ℝ) 1).indicator
            (fun v ↦ (9 / 8 - (15 / 8) * v ^ 2) + (v - (5 / 3) * v ^ 3)) u) =
        ∫ u : ℝ,
          (Icc (-1 : ℝ) 1).indicator
            (fun v ↦ (9 / 8 - (15 / 8) * v ^ 2) + (v - (5 / 3) * v ^ 3)) u * u ^ j :=
      integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)
    rw [hcomm, integral_indicator_Icc_mul_eq]
    rcases hj_cases with rfl | rfl
    · have hcongr :
          EqOn (fun u : ℝ ↦ ((9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)) * u ^ 1)
            (fun u : ℝ ↦ 0 + (9 / 8) * u + 1 * u ^ 2 + (-15 / 8) * u ^ 3 + (-5 / 3) * u ^ 4 +
              0 * u ^ 5 + 0 * u ^ 6) (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num
    · have hcongr :
          EqOn (fun u : ℝ ↦ ((9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)) * u ^ 2)
            (fun u : ℝ ↦ 0 + 0 * u + (9 / 8) * u ^ 2 + 1 * u ^ 3 + (-15 / 8) * u ^ 4 +
              (-5 / 3) * u ^ 5 + 0 * u ^ 6) (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num

/-- Exact third moment `∫ u : ℝ, cubicMomentKernel u * u ^ 3 = -8 / 105`. -/
theorem integral_pow_three_cubicMomentKernel :
    ∫ u : ℝ, cubicMomentKernel u * u ^ 3 = -(8 / 105 : ℝ) := by
  rw [cubicMomentKernel_def, integral_indicator_Icc_mul_eq]
  have hcongr :
      EqOn (fun u : ℝ ↦ ((9 / 8 - (15 / 8) * u ^ 2) + (u - (5 / 3) * u ^ 3)) * u ^ 3)
        (fun u : ℝ ↦
          0 + 0 * u + 0 * u ^ 2 + (9 / 8) * u ^ 3 + 1 * u ^ 4 + (-15 / 8) * u ^ 5 +
            (-5 / 3) * u ^ 6)
        (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]
  norm_num

/-- Symmetric compactly supported polynomial smoothing kernel of order `2` on `[-1, 1]`. -/
noncomputable def evenOrderTwoKernel : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun u ↦ 9 / 8 - (15 / 8) * u ^ 2)

/-- Definitional unfolding of `evenOrderTwoKernel`. -/
theorem evenOrderTwoKernel_def :
    evenOrderTwoKernel = (Icc (-1 : ℝ) 1).indicator (fun u ↦ 9 / 8 - (15 / 8) * u ^ 2) := by
  rfl

/-- Evaluation lemma for `evenOrderTwoKernel`. -/
@[simp, grind =]
theorem evenOrderTwoKernel_apply (u : ℝ) :
    evenOrderTwoKernel u = (Icc (-1 : ℝ) 1).indicator (fun v ↦ 9 / 8 - (15 / 8) * v ^ 2) u := by
  rfl

private lemma abs_evenOrderTwoKernel_le (u : ℝ) : |evenOrderTwoKernel u| ≤ 2 := by
  rw [evenOrderTwoKernel_apply]
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    exact abs_le.mpr ⟨by linarith [sq_nonneg u], by linarith [sq_nonneg u]⟩
  · simp [hu]

/-- `evenOrderTwoKernel` is an order-`2` compactly supported smoothing kernel on `[-1, 1]`. -/
theorem isOrderKernel_two_evenOrderTwoKernel : IsOrderKernel 2 (-1) 1 evenOrderTwoKernel := by
  rw [isOrderKernel_iff, isCompactKernel_iff, evenOrderTwoKernel_def]
  refine ⟨⟨by norm_num, by norm_num,
    ((by fun_prop : Continuous fun u : ℝ ↦ 9 / 8 - (15 / 8) * u ^ 2).measurable).indicator
      measurableSet_Icc,
    ⟨2, fun u ↦ by simpa only [evenOrderTwoKernel_apply] using abs_evenOrderTwoKernel_le u⟩,
    Set.support_indicator_subset, ?_⟩, fun j hj ↦ ?_⟩
  · have hcongr :
        EqOn ((Icc (-1 : ℝ) 1).indicator (fun u ↦ 9 / 8 - (15 / 8) * u ^ 2))
          (fun u : ℝ ↦
            (9 / 8) + 0 * u + (-15 / 8) * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6)
          (uIcc (-1) 1) := fun u hu ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      rw [Set.indicator_of_mem hu]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num
  · have hj_cases : j = 1 ∨ j = 2 := by have hm := Finset.mem_Icc.mp hj; omega
    have hcomm : (∫ u : ℝ, u ^ j *
          (Icc (-1 : ℝ) 1).indicator (fun v ↦ 9 / 8 - (15 / 8) * v ^ 2) u) =
        ∫ u : ℝ, (Icc (-1 : ℝ) 1).indicator (fun v ↦ 9 / 8 - (15 / 8) * v ^ 2) u * u ^ j :=
      integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)
    rw [hcomm, integral_indicator_Icc_mul_eq]
    rcases hj_cases with rfl | rfl
    · have hcongr :
          EqOn (fun u : ℝ ↦ (9 / 8 - (15 / 8) * u ^ 2) * u ^ 1)
            (fun u : ℝ ↦
              0 + (9 / 8) * u + 0 * u ^ 2 + (-15 / 8) * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6)
            (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num
    · have hcongr :
          EqOn (fun u : ℝ ↦ (9 / 8 - (15 / 8) * u ^ 2) * u ^ 2)
            (fun u : ℝ ↦
              0 + 0 * u + (9 / 8) * u ^ 2 + 0 * u ^ 3 + (-15 / 8) * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6)
            (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num

/-- Exact third moment `∫ u : ℝ, evenOrderTwoKernel u * u ^ 3 = 0`. -/
theorem integral_pow_three_evenOrderTwoKernel :
    ∫ u : ℝ, evenOrderTwoKernel u * u ^ 3 = 0 := by
  rw [evenOrderTwoKernel_def, integral_indicator_Icc_mul_eq]
  have hcongr :
      EqOn (fun u : ℝ ↦ (9 / 8 - (15 / 8) * u ^ 2) * u ^ 3)
        (fun u : ℝ ↦
          0 + 0 * u + 0 * u ^ 2 + (9 / 8) * u ^ 3 + 0 * u ^ 4 + (-15 / 8) * u ^ 5 + 0 * u ^ 6)
        (uIcc (-1) 1) := fun u _ ↦ by dsimp only; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num

/-- Half-interval integral `∫ u in 0..1, evenOrderTwoKernel u = 1 / 2`. -/
theorem integral_Icc_zero_one_evenOrderTwoKernel :
    ∫ u in (0 : ℝ)..1, evenOrderTwoKernel u = 1 / 2 := by
  have hcongr :
      EqOn evenOrderTwoKernel
        (fun u : ℝ ↦
          (9 / 8) + 0 * u + (-15 / 8) * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6)
        (uIcc 0 1) := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hmem : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    rw [evenOrderTwoKernel_apply, Set.indicator_of_mem hmem]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_poly6]; norm_num

/-! ### 2. Divergence in law for `L²`-bounded variables plus a diverging shift -/

private lemma not_tendsto_probabilityMeasure_of_l2_bdd_add_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : ℝ → Ω → ℝ} {s : ℝ → ℝ} {K : ℝ}
    (hZ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEMeasurable (Z ε) P)
    (hZ_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z ε =ᵐ[P] fun ω ↦ Y ε ω + s ε)
    (hY_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun ω ↦ (Y ε ω) ^ 2) P ∧ ∫ ω, (Y ε ω) ^ 2 ∂P ≤ K)
    (hs_tend : Tendsto (fun ε ↦ |s ε|) (𝓝[>] (0 : ℝ)) atTop) :
    ∀ μ : ProbabilityMeasure ℝ,
      ¬ Tendsto (fun ε ↦ (P.map (Z ε)).toProbabilityMeasure) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
  intro μ htend
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      (Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity) 1
      (fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x]))
  have hg_apply (x : ℝ) : g x = (1 + x ^ 2)⁻¹ := rfl
  have hg_pos : 0 < ∫ x, g x ∂(μ : Measure ℝ) := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ by rw [hg_apply]; positivity)
      (g.integrable (μ := (μ : Measure ℝ)))]
    have hsupp : Function.support g = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true, hg_apply]
      exact ne_of_gt (by positivity)
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hpw (y r : ℝ) (hr : r ≠ 0) : (1 + (y + r) ^ 2)⁻¹ ≤ 4 * (y ^ 2 + 1) / r ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hr2]
    have hss : 0 ≤ 4 + 4 * (y * (y + r)) ^ 2 + 2 * (2 * y + r) ^ 2 := by positivity
    linarith [show 4 * (y ^ 2 + 1) * (1 + (y + r) ^ 2) - 1 * r ^ 2 =
      4 + 4 * (y * (y + r)) ^ 2 + 2 * (2 * y + r) ^ 2 + r ^ 2 by ring]
  have hs_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ε ≠ 0 := by
    filter_upwards [hs_tend.eventually (eventually_ge_atTop 1)] with ε hε h0
    simp only [h0, abs_zero] at hε
    linarith
  have h_int_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ x, g x ∂((P.map (Z ε)).toProbabilityMeasure : Measure ℝ) ≤
        4 * (K + 1) / (s ε) ^ 2 := by
    filter_upwards [hZ_meas, hZ_eq, hY_bdd, hs_ne] with ε hZm hZeq ⟨hY_int, hY_le⟩ hs0
    rw [Measure.coe_toProbabilityMeasure, integral_map hZm g.continuous.aestronglyMeasurable]
    have hgZ_int : Integrable (fun ω ↦ g (Z ε ω)) P :=
      (g.integrable (μ := P.map (Z ε))).comp_aemeasurable hZm
    have hgY_ae : (fun ω ↦ g (Z ε ω)) =ᵐ[P] fun ω ↦ (1 + (Y ε ω + s ε) ^ 2)⁻¹ := by
      filter_upwards [hZeq] with ω hω
      simp only [hg_apply, hω]
    have hdom_int : Integrable (fun ω ↦ 4 * ((Y ε ω) ^ 2 + 1) / (s ε) ^ 2) P :=
      ((hY_int.add (integrable_const 1)).const_mul 4).div_const _
    rw [integral_congr_ae hgY_ae]
    calc ∫ ω, (1 + (Y ε ω + s ε) ^ 2)⁻¹ ∂P
        ≤ ∫ ω, 4 * ((Y ε ω) ^ 2 + 1) / (s ε) ^ 2 ∂P :=
          integral_mono (hgZ_int.congr hgY_ae) hdom_int fun ω ↦ hpw (Y ε ω) (s ε) hs0
      _ = (4 / (s ε) ^ 2) * ((∫ ω, (Y ε ω) ^ 2 ∂P) + 1) := by
          have heq : (fun ω ↦ 4 * ((Y ε ω) ^ 2 + 1) / (s ε) ^ 2) =
              fun ω ↦ (4 / (s ε) ^ 2) * ((Y ε ω) ^ 2 + 1) := funext fun _ ↦ by ring
          rw [heq, integral_const_mul, integral_add hY_int (integrable_const 1), integral_const,
            probReal_univ, one_smul]
      _ ≤ (4 / (s ε) ^ 2) * (K + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) (sq_nonneg _))
      _ = 4 * (K + 1) / (s ε) ^ 2 := by ring
  have h_int_nn : ∀ ε : ℝ,
      0 ≤ ∫ x, g x ∂((P.map (Z ε)).toProbabilityMeasure : Measure ℝ) := fun ε ↦
    integral_nonneg fun x ↦ by rw [hg_apply]; positivity
  have hsq_top : Tendsto (fun ε : ℝ ↦ (s ε) ^ 2) (𝓝[>] 0) atTop := by
    have hpow := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_tend
    simpa only [Function.comp_def, sq_abs] using hpow
  have hrhs_zero : Tendsto (fun ε : ℝ ↦ 4 * (K + 1) / (s ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hsq_top).const_mul (4 * (K + 1))
  have h_int_zero :
      Tendsto (fun ε : ℝ ↦ ∫ x, g x ∂((P.map (Z ε)).toProbabilityMeasure : Measure ℝ))
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (.of_forall h_int_nn) h_int_le
  have h_int_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g
  have hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  linarith [tendsto_nhds_unique h_int_lim h_int_zero]

/-! ### 3. Shared smoothness, decomposition, and $L^2$ drift bounds for `θ = 1`, `k = 2` -/

private lemma one_isInThetaClass_three : IsInThetaClass 3 1 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hderiv_pos : ∀ m : ℕ, iteratedDeriv (m + 1) (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    intro m
    induction m with
    | zero =>
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
    | succ m ih =>
      ext x
      rw [iteratedDeriv_succ, ih, deriv_const]
  rw [isInThetaClass_iff]
  refine ⟨fun _ ↦ by norm_num, fun j _ ↦ ?_, fun x y ↦ ?_⟩
  · rcases j with _ | m
    · rw [iteratedDeriv_zero]
      exact differentiable_const 1
    · rw [hderiv_pos m]
      exact differentiable_const 0
  · rw [hderiv_pos 2]
    dsimp only
    rw [sub_self, abs_zero, one_mul]
    exact abs_nonneg _

private lemma multiplierFlux_one_const_one :
    multiplierFlux 1 (fun _ : ℝ ↦ (1 : ℝ)) = Real.exp := by
  ext t
  rw [multiplierFlux_apply, limitingODE_apply, one_mul, one_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

private lemma iteratedDeriv_exp_eq (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul n 1

private lemma orderTwo_exponent_identities {H K ε : ℝ} (hε : 0 < ε) (hHK1 : H * K < 1) :
    let d : ℝ := (2 : ℝ) + 2 - H * K
    let φ : ℝ := ε ^ (1 / d)
    let α : ℝ := ((2 : ℝ) + 1) / d
    0 < d ∧ 0 < φ ∧ 0 < α ∧ 0 < 1 - α ∧
      ε ^ (-α) * ε * φ⁻¹ = φ ^ (-(H * K)) ∧
      ε ^ (-α) * φ ^ 3 = 1 ∧
      ε ^ (-α) * φ ^ 4 = φ ∧
      (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
  intro d φ α
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hφ_pos : 0 < φ := Real.rpow_pos_of_pos hε _
  have hα_pos : 0 < α := div_pos (by norm_num) hd_pos
  have h1α_pos : 0 < 1 - α := by
    dsimp only [α, d]
    rw [one_sub_div hd_pos.ne']
    exact div_pos (by linarith) hd_pos
  have hmain : ε ^ (-α) * ε * φ⁻¹ = φ ^ (-(H * K)) := by
    have h1 : ε ^ (-α) * ε = ε ^ (-α + 1) := by
      calc ε ^ (-α) * ε = ε ^ (-α) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ε ^ (-α + 1) := (Real.rpow_add hε _ _).symm
    have hφ_inv : φ⁻¹ = ε ^ (-(1 / d)) := by
      dsimp only [φ]
      rw [← Real.rpow_neg hε.le]
    have hRHS : φ ^ (-(H * K)) = ε ^ ((1 / d) * (-(H * K))) := by
      dsimp only [φ]
      rw [← Real.rpow_mul hε.le]
    rw [h1, hφ_inv, ← Real.rpow_add hε, hRHS]
    congr 1
    dsimp only [α]
    field_simp [hd_pos.ne']
    ring
  have hbias_pow : ε ^ (-α) * φ ^ 3 = 1 := by
    have hφ3 : φ ^ 3 = ε ^ α := by
      dsimp only [φ, α]
      rw [← Real.rpow_natCast (ε ^ (1 / d)) 3, ← Real.rpow_mul hε.le]
      congr 1
      ring
    rw [hφ3, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have hrem_pow : ε ^ (-α) * φ ^ 4 = φ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ← mul_assoc, hbias_pow, one_mul]
  have hvar_sq : (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
    rw [← Real.rpow_two (φ ^ (-(H * K))), ← Real.rpow_mul hφ_pos.le]
    congr 1
    ring
  exact ⟨hd_pos, hφ_pos, hα_pos, h1α_pos, hmain, hbias_pow, hrem_pow, hvar_sq⟩

private lemma aemeasurable_kernelEstimatorProd_const_one {Ω : Type*} [MeasurableSpace Ω]
    {H K A B : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hG : IsCompactKernel A B G) (hW : IsBifractionalBrownianMotion H K W P) (ε φ t : ℝ) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    AEMeasurable (kernelEstimatorProd hW 2 θ (linearBifbmSDESolution 1 ε θ W) G ε φ t) P := by
  intro θ
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  have hXε : IsLinearBifbmSDESolution 1 ε 2 θ W P (linearBifbmSDESolution 1 ε θ W) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution hT aestronglyMeasurable_const hθ_bdd hW
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ))
      (volume.restrict (Icc 0 2)) :=
    (hG.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
  have hY_meas : ∀ τ ∈ Icc (0 : ℝ) 2,
      AEMeasurable (fun ω ↦ θ τ * linearBifbmSDESolution 1 ε θ W τ ω) P := fun τ hτ ↦
    (hXε.aemeasurable τ hτ).const_mul (θ τ)
  have hY_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun τ ↦ θ τ * linearBifbmSDESolution 1 ε θ W τ ω) (Icc 0 2) := by
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    exact continuousOn_const.mul hXc
  have hint_meas : AEStronglyMeasurable
      (fun ω ↦ ∫ τ in (0 : ℝ)..2,
        G ((τ - t) / φ) * (θ τ * linearBifbmSDESolution 1 ε θ W τ ω)) P :=
    aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas
      (fun τ _ ↦ hMG ((τ - t) / φ)) hY_meas hY_cont
  have hwiener_meas : AEStronglyMeasurable
      (fun ω ↦ hW.wienerIntegralL2 (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ G ((τ - t) / φ))) ω) P :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hfull : AEStronglyMeasurable
      (kernelEstimatorProd hW 2 θ (linearBifbmSDESolution 1 ε θ W) G ε φ t) P := by
    simpa only [kernelEstimatorProd_def, linearSDEStochIntegral_apply, Pi.add_apply] using
      (hint_meas.add (hwiener_meas.const_mul ε)).const_mul φ⁻¹
  exact hfull.aemeasurable

private lemma ae_decomp_kernelEstimatorProd_const_one {Ω : Type*} [MeasurableSpace Ω]
    {H K A B : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hHK1 : H * K < 1) (hG : IsCompactKernel A B G) (hW : IsBifractionalBrownianMotion H K W P)
    {ε : ℝ} (hε : 0 < ε) (t c : ℝ) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let Xε : ℝ → Ω → ℝ := linearBifbmSDESolution 1 ε θ W
    let φ : ℝ := ε ^ (1 / ((2 : ℝ) + 2 - H * K))
    let α : ℝ := ((2 : ℝ) + 1) / ((2 : ℝ) + 2 - H * K)
    (fun ω ↦ ε ^ (-α) * (kernelEstimatorProd hW 2 θ Xε G ε φ t ω - c)) =ᵐ[P]
      fun ω ↦
        (φ ^ (-(H * K)) *
            hW.wienerIntegralL2 (2 : ℝ).toNNReal
              (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ G ((τ - t) / φ))) ω +
          ε ^ (-α) * φ⁻¹ *
            ∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * (θ τ * (Xε τ ω - limitingODE 1 θ τ))) +
        ε ^ (-α) * (φ⁻¹ * (∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * Real.exp τ) - c) := by
  intro θ Xε φ α
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  have hXε : IsLinearBifbmSDESolution 1 ε 2 θ W P Xε :=
    isLinearBifbmSDESolution_linearBifbmSDESolution hT aestronglyMeasurable_const hθ_bdd hW
  have hODE_cont : ContinuousOn (limitingODE 1 θ) (Icc 0 2) :=
    limitingODE_continuousOn hT aestronglyMeasurable_const hθ_bdd
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hg_int : IntervalIntegrable (fun τ : ℝ ↦ G ((τ - t) / φ)) volume 0 2 :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT
      (hG.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
      (fun τ _ ↦ hMG ((τ - t) / φ))
  have hexp_int : IntervalIntegrable (fun τ : ℝ ↦ G ((τ - t) / φ) * Real.exp τ) volume 0 2 :=
    hg_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact Real.continuous_exp.continuousOn)
  have hmain_exp := (orderTwo_exponent_identities hε hHK1).2.2.2.2.1
  have hflux_eq (τ : ℝ) : θ τ * limitingODE 1 θ τ = Real.exp τ := by
    simpa only [multiplierFlux_apply] using congrFun multiplierFlux_one_const_one τ
  filter_upwards [hXε.ae_continuousOn] with ω hXc
  have hdiff_int : IntervalIntegrable
      (fun τ : ℝ ↦ G ((τ - t) / φ) * (θ τ * (Xε τ ω - limitingODE 1 θ τ))) volume 0 2 :=
    hg_int.mul_continuousOn
      (by rw [uIcc_of_le hT]; exact continuousOn_const.mul (hXc.sub hODE_cont))
  have hint_split :
      (∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * (θ τ * Xε τ ω)) =
        (∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * (θ τ * (Xε τ ω - limitingODE 1 θ τ))) +
          ∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * Real.exp τ := by
    rw [← intervalIntegral.integral_add hdiff_int hexp_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← hflux_eq τ]
    ring
  rw [kernelEstimatorProd_apply, linearSDEStochIntegral_apply, hint_split]
  let Wv : ℝ := hW.wienerIntegralL2 (2 : ℝ).toNNReal
    (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ G ((τ - t) / φ))) ω
  let Idiff : ℝ := ∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * (θ τ * (Xε τ ω - limitingODE 1 θ τ))
  let Iexp : ℝ := ∫ τ in (0 : ℝ)..2, G ((τ - t) / φ) * Real.exp τ
  change ε ^ (-α) * (φ⁻¹ * (Idiff + Iexp + ε * Wv) - c) =
    (φ ^ (-(H * K)) * Wv + ε ^ (-α) * φ⁻¹ * Idiff) + ε ^ (-α) * (φ⁻¹ * Iexp - c)
  calc ε ^ (-α) * (φ⁻¹ * (Idiff + Iexp + ε * Wv) - c)
      = (φ ^ (-(H * K)) * Wv + ε ^ (-α) * φ⁻¹ * Idiff) + ε ^ (-α) * (φ⁻¹ * Iexp - c) +
          (ε ^ (-α) * ε * φ⁻¹ - φ ^ (-(H * K))) * Wv := by ring
    _ = _ := by rw [hmain_exp, sub_self, zero_mul, add_zero]

private lemma integral_drift_err_const_one_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K M_G : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (t : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hG : IsCompactKernel (-1) 1 G) (hM_G : ∀ u : ℝ, |G u| ≤ M_G)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := ((2 : ℝ) + 1) / ((2 : ℝ) + 2 - H * K)
    ∃ C_d ≥ 0, ∀ {ε φ : ℝ}, 0 < ε → ε ≤ 1 → 0 < φ →
      let R₁ : Ω → ℝ := fun ω ↦
        ε ^ (-α) * φ⁻¹ *
          ∫ τ in (0 : ℝ)..2,
            G ((τ - t) / φ) * (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ))
      AEStronglyMeasurable R₁ P ∧
        Integrable (fun ω ↦ (R₁ ω) ^ 2) P ∧
        ∫ ω, (R₁ ω) ^ 2 ∂P ≤ C_d := by
  intro θ α
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hHK1 : H * K < 1 := by nlinarith
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  have hM_nn : 0 ≤ M_G := (abs_nonneg _).trans (hM_G 0)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_sSup_sub_limitingODE_sq_le hH0 hK0 hK1 hHK hW
  refine ⟨(2 * M_G) ^ 2 * C₀ * Real.exp 4 * (2 : ℝ) ^ (2 * H * K), by positivity, ?_⟩
  intro ε φ hε hε1 hφ R₁
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  have hXε : IsLinearBifbmSDESolution 1 ε 2 θ W P (linearBifbmSDESolution 1 ε θ W) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution hT aestronglyMeasurable_const hθ_bdd hW
  have hS := hC₀ hT zero_le_one aestronglyMeasurable_const hθ_bdd hXε
  let S : Ω → ℝ := fun ω ↦
    sSup ((fun τ : ℝ ↦ |linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ|) '' Icc 0 2)
  have hODE_cont : ContinuousOn (limitingODE 1 θ) (Icc 0 2) :=
    limitingODE_continuousOn hT aestronglyMeasurable_const hθ_bdd
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ))
      (volume.restrict (Icc 0 2)) :=
    (hG.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
  have hR₁_meas : AEStronglyMeasurable R₁ P :=
    (aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas
      (fun τ _ ↦ hM_G ((τ - t) / φ))
      (fun τ hτ ↦ ((hXε.aemeasurable τ hτ).sub_const _).const_mul (θ τ))
      (by filter_upwards [hXε.ae_continuousOn] with ω hXc;
          exact continuousOn_const.mul (hXc.sub hODE_cont))).const_mul _
  let domK : ℝ → ℝ := (Icc (t - φ) (t + φ)).indicator (fun _ ↦ M_G)
  have hdomK_int : Integrable domK volume :=
    (integrableOn_const (C := M_G) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hdomK_nn (τ : ℝ) : 0 ≤ domK τ := by
    by_cases hm : τ ∈ Icc (t - φ) (t + φ) <;> simp [domK, hm, hM_nn]
  have hG_le_domK (τ : ℝ) : |G ((τ - t) / φ)| ≤ domK τ := by
    by_cases hm : (τ - t) / φ ∈ Icc (-1 : ℝ) 1
    · have hτ_mem : τ ∈ Icc (t - φ) (t + φ) :=
        ⟨by linarith [(le_div_iff₀ hφ).mp hm.1], by linarith [(div_le_iff₀ hφ).mp hm.2]⟩
      rw [show domK τ = M_G by simp [domK, hτ_mem]]
      exact hM_G _
    · rw [hG.eq_zero_of_notMem_Icc hm, abs_zero]
      exact hdomK_nn τ
  have hdomK_int_le : ∫ τ in (0 : ℝ)..2, domK τ ≤ 2 * φ * M_G := by
    rw [intervalIntegral.integral_of_le hT]
    have hle_univ : ∫ τ in Ioc (0 : ℝ) 2, domK τ ≤ ∫ τ : ℝ, domK τ :=
      setIntegral_le_integral hdomK_int (.of_forall hdomK_nn)
    have huniv : ∫ τ : ℝ, domK τ = 2 * φ * M_G := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    exact hle_univ.trans_eq huniv
  have hR₁_ae : ∀ᵐ ω ∂P, (R₁ ω) ^ 2 ≤ (2 * M_G) ^ 2 * ε ^ (-2 * α) * S ω ^ 2 := by
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    have hbdd_S :
        BddAbove ((fun τ : ℝ ↦ |linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ|) ''
          Icc 0 2) :=
      (isCompact_Icc.image_of_continuousOn (hXc.sub hODE_cont).abs).bddAbove
    have hint_prod : IntervalIntegrable
        (fun τ : ℝ ↦
          G ((τ - t) / φ) * (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ)))
        volume 0 2 :=
      (intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas
        (fun τ _ ↦ hM_G ((τ - t) / φ))).mul_continuousOn
        (by rw [uIcc_of_le hT]; exact continuousOn_const.mul (hXc.sub hODE_cont))
    have habs_int :
        |∫ τ in (0 : ℝ)..2,
            G ((τ - t) / φ) * (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ))| ≤
          (2 * φ * M_G) * S ω := by
      have hS_nn : 0 ≤ S ω :=
        (abs_nonneg _).trans (le_csSup hbdd_S ⟨0, left_mem_Icc.mpr hT, rfl⟩)
      calc |∫ τ in (0 : ℝ)..2,
              G ((τ - t) / φ) * (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ))|
          ≤ ∫ τ in (0 : ℝ)..2,
              |G ((τ - t) / φ) *
                (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ))| :=
            intervalIntegral.abs_integral_le_integral_abs hT
        _ ≤ ∫ τ in (0 : ℝ)..2, domK τ * S ω := by
            refine intervalIntegral.integral_mono_on hT hint_prod.abs
              (hdomK_int.intervalIntegrable.mul_const (S ω)) fun τ hτ ↦ ?_
            dsimp only [θ]; rw [one_mul, abs_mul]
            exact mul_le_mul (hG_le_domK τ) (le_csSup hbdd_S ⟨τ, hτ, rfl⟩) (abs_nonneg _)
              (hdomK_nn τ)
        _ = (∫ τ in (0 : ℝ)..2, domK τ) * S ω := intervalIntegral.integral_mul_const _ _
        _ ≤ (2 * φ * M_G) * S ω := mul_le_mul_of_nonneg_right hdomK_int_le hS_nn
    have habs_R₁ : |R₁ ω| ≤ 2 * M_G * ε ^ (-α) * S ω := by
      dsimp only [R₁]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), abs_of_pos (inv_pos.mpr hφ)]
      calc ε ^ (-α) * φ⁻¹ *
            |∫ τ in (0 : ℝ)..2,
              G ((τ - t) / φ) * (θ τ * (linearBifbmSDESolution 1 ε θ W τ ω - limitingODE 1 θ τ))|
          ≤ ε ^ (-α) * φ⁻¹ * ((2 * φ * M_G) * S ω) :=
            mul_le_mul_of_nonneg_left habs_int (by positivity)
        _ = 2 * M_G * ε ^ (-α) * S ω := by field_simp [hφ.ne']
    have hsq : (R₁ ω) ^ 2 ≤ (2 * M_G * ε ^ (-α) * S ω) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_R₁ 2
    refine hsq.trans_eq ?_
    have hεpow : (ε ^ (-α)) ^ 2 = ε ^ (-2 * α) := by
      rw [← Real.rpow_two (ε ^ (-α)), ← Real.rpow_mul hε.le]; congr 1; ring
    rw [mul_pow, mul_pow, hεpow]
  have hdom_int : Integrable (fun ω ↦ (2 * M_G) ^ 2 * ε ^ (-2 * α) * S ω ^ 2) P :=
    hS.2.1.const_mul _
  have hR₁_sq_int : Integrable (fun ω ↦ (R₁ ω) ^ 2) P :=
    hdom_int.mono' (hR₁_meas.pow 2) (hR₁_ae.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨hR₁_meas, hR₁_sq_int, ?_⟩
  have h1α_pos : 0 < 1 - α := (orderTwo_exponent_identities hε hHK1).2.2.2.1
  have hscale_le : ε ^ (-2 * α) * ε ^ 2 ≤ 1 := by
    have heq : ε ^ (-2 * α) * ε ^ 2 = ε ^ (2 * (1 - α)) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 1; ring
    exact heq ▸ Real.rpow_le_one hε.le hε1 (by positivity)
  have hS_bound : ∫ ω, S ω ^ 2 ∂P ≤ C₀ * Real.exp 4 * ε ^ 2 * (2 : ℝ) ^ (2 * H * K) :=
    hS.2.2.trans_eq (by norm_num)
  calc ∫ ω, (R₁ ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * M_G) ^ 2 * ε ^ (-2 * α) * S ω ^ 2 ∂P :=
        integral_mono_ae hR₁_sq_int hdom_int hR₁_ae
    _ = (2 * M_G) ^ 2 * ε ^ (-2 * α) * ∫ ω, S ω ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (2 * M_G) ^ 2 * ε ^ (-2 * α) * (C₀ * Real.exp 4 * ε ^ 2 * (2 : ℝ) ^ (2 * H * K)) :=
        mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = ((2 * M_G) ^ 2 * C₀ * Real.exp 4 * (2 : ℝ) ^ (2 * H * K)) * (ε ^ (-2 * α) * ε ^ 2) := by
        ring
    _ ≤ (2 * M_G) ^ 2 * C₀ * Real.exp 4 * (2 : ℝ) ^ (2 * H * K) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hscale_le
            (by positivity : 0 ≤ (2 * M_G) ^ 2 * C₀ * Real.exp 4 * (2 : ℝ) ^ (2 * H * K))

private lemma integrable_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {C₁ C₂ : ℝ} (hU_meas : AEStronglyMeasurable U P)
    (hV_meas : AEStronglyMeasurable V P) (hU_int : Integrable (fun ω ↦ (U ω) ^ 2) P)
    (hV_int : Integrable (fun ω ↦ (V ω) ^ 2) P) (hU_le : ∫ ω, (U ω) ^ 2 ∂P ≤ C₁)
    (hV_le : ∫ ω, (V ω) ^ 2 ∂P ≤ C₂) :
    Integrable (fun ω ↦ (U ω + V ω) ^ 2) P ∧
      ∫ ω, (U ω + V ω) ^ 2 ∂P ≤ 2 * C₁ + 2 * C₂ := by
  have hdom : Integrable (fun ω ↦ 2 * (U ω) ^ 2 + 2 * (V ω) ^ 2) P :=
    (hU_int.const_mul 2).add (hV_int.const_mul 2)
  have hpw (ω : Ω) : (U ω + V ω) ^ 2 ≤ 2 * (U ω) ^ 2 + 2 * (V ω) ^ 2 := by
    linarith [sq_nonneg (U ω - V ω)]
  have hint : Integrable (fun ω ↦ (U ω + V ω) ^ 2) P :=
    hdom.mono' ((hU_meas.add hV_meas).pow 2)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, (U ω + V ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (U ω) ^ 2 + 2 * (V ω) ^ 2) ∂P := integral_mono hint hdom hpw
    _ = 2 * (∫ ω, (U ω) ^ 2 ∂P) + 2 * ∫ ω, (V ω) ^ 2 ∂P := by
        rw [integral_add (hU_int.const_mul 2) (hV_int.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * C₁ + 2 * C₂ := by linarith

/-! ### 4. Counterexample 1: Missing `φ_ε ^ (k + 1)` bandwidth factor on asymptotic bias -/

private lemma abs_cubicMomentKernel_exp_taylor_le {φ : ℝ} (hφ0 : 0 < φ) (hφ_le : φ ≤ 1 / 2) :
    let bias : ℝ :=
      Real.exp 1 / (Nat.factorial 3 : ℝ) * ∫ u : ℝ, cubicMomentKernel u * u ^ 3
    |φ⁻¹ * (∫ τ in (0 : ℝ)..2, cubicMomentKernel ((τ - 1) / φ) * Real.exp τ) -
        Real.exp 1 - φ ^ 3 * bias| ≤
      12 * Real.exp 2 * φ ^ 4 := by
  intro bias
  have hGc := isOrderKernel_two_cubicMomentKernel.isCompactKernel
  rw [intervalIntegral_kernel_mul_eq (f := Real.exp) hGc hφ0 (by linarith) (by linarith)]
  let P_T : ℝ → ℝ := fun u ↦
    ∑ j ∈ Finset.range 4,
      iteratedDeriv j Real.exp 1 * (φ * u) ^ j / (Nat.factorial j : ℝ)
  have hint_exp : Integrable (fun u : ℝ ↦ cubicMomentKernel u * Real.exp (1 + φ * u)) volume := by
    refine hGc.integrable_mul_of_bdd (M := Real.exp 2)
      (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun u hu ↦ ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have hpoly_eq (u : ℝ) : cubicMomentKernel u * P_T u =
      ∑ j ∈ Finset.range 4,
        (iteratedDeriv j Real.exp 1 * φ ^ j / (Nat.factorial j : ℝ)) *
          (u ^ j * cubicMomentKernel u) := by
    dsimp only [P_T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hpoly_term_int (j : ℕ) :
      Integrable (fun u : ℝ ↦
        (iteratedDeriv j Real.exp 1 * φ ^ j / (Nat.factorial j : ℝ)) *
          (u ^ j * cubicMomentKernel u)) volume :=
    (hGc.integrable_mul_pow j).const_mul _
  have hint_poly : Integrable (fun u : ℝ ↦ cubicMomentKernel u * P_T u) volume := by
    simp_rw [hpoly_eq]
    exact integrable_finsetSum _ fun j _ ↦ hpoly_term_int j
  have hpoly_int : ∫ u : ℝ, cubicMomentKernel u * P_T u = Real.exp 1 + φ ^ 3 * bias := by
    simp_rw [hpoly_eq]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hpoly_term_int j]
    simp_rw [integral_const_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hj0 : iteratedDeriv 0 Real.exp 1 * φ ^ 0 / (Nat.factorial 0 : ℝ) *
        (∫ u : ℝ, u ^ 0 * cubicMomentKernel u) = Real.exp 1 := by
      simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
        one_mul, hGc.integral_eq_one]
    have hj1 : ∫ u : ℝ, u ^ 1 * cubicMomentKernel u = 0 :=
      isOrderKernel_two_cubicMomentKernel.integral_pow_mul_eq_zero le_rfl (by norm_num)
    have hj2 : ∫ u : ℝ, u ^ 2 * cubicMomentKernel u = 0 :=
      isOrderKernel_two_cubicMomentKernel.integral_pow_mul_eq_zero (by norm_num) le_rfl
    have hj3 : iteratedDeriv 3 Real.exp 1 * φ ^ 3 / (Nat.factorial 3 : ℝ) *
        (∫ u : ℝ, u ^ 3 * cubicMomentKernel u) = φ ^ 3 * bias := by
      dsimp only [bias]
      have hcomm : (∫ u : ℝ, u ^ 3 * cubicMomentKernel u) =
          ∫ u : ℝ, cubicMomentKernel u * u ^ 3 :=
        integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)
      rw [iteratedDeriv_exp_eq 3, hcomm]
      ring
    rw [hj0, hj1, hj2, hj3]
    ring
  have hsub_eq :
      (∫ u : ℝ, cubicMomentKernel u * Real.exp (1 + φ * u)) - Real.exp 1 - φ ^ 3 * bias =
        ∫ u : ℝ, cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u) := by
    rw [sub_sub, ← hpoly_int, ← integral_sub hint_exp hint_poly]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hint_diff :
      Integrable (fun u : ℝ ↦ cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u)) volume :=
    (hint_exp.sub hint_poly).congr (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  let dom : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 6 * Real.exp 2 * φ ^ 4)
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (C := 6 * Real.exp 2 * φ ^ 4)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hpw_le (u : ℝ) : ‖cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u)‖ ≤ dom u := by
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · rw [show dom u = 6 * Real.exp 2 * φ ^ 4 by simp [dom, hu], abs_mul]
      have hy_mem : 1 + φ * u ∈ Icc (0 : ℝ) 2 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have htay := abs_sub_taylor_of_contDiff_bound_on (m := 3) (a := 0) (b := 2)
        (M := Real.exp 2) (Real.contDiff_exp)
        (fun z hz ↦ by
          rw [iteratedDeriv_exp_eq 4, abs_of_pos (Real.exp_pos z)]
          exact Real.exp_le_exp.mpr hz.2)
        ⟨zero_le_one, by norm_num⟩ hy_mem
      rw [show 1 + φ * u - 1 = φ * u by ring] at htay
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      have hpt_le : |Real.exp (1 + φ * u) - P_T u| ≤ Real.exp 2 * φ ^ 4 := by
        refine htay.trans ?_
        rw [abs_mul, mul_pow, abs_of_pos hφ0]
        have hu4 : |u| ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu_abs 4
        have hfac : Real.exp 2 / (Nat.factorial 4 : ℝ) ≤ Real.exp 2 := by
          norm_num [Nat.factorial]; linarith [Real.exp_pos 2]
        calc (Real.exp 2 / (Nat.factorial 4 : ℝ)) * (φ ^ 4 * |u| ^ 4)
            ≤ Real.exp 2 * (φ ^ 4 * 1) :=
              mul_le_mul hfac (mul_le_mul_of_nonneg_left hu4 (by positivity))
                (by positivity) (Real.exp_pos 2).le
          _ = Real.exp 2 * φ ^ 4 := by ring
      calc |cubicMomentKernel u| * |Real.exp (1 + φ * u) - P_T u|
          ≤ 6 * (Real.exp 2 * φ ^ 4) :=
            mul_le_mul (abs_cubicMomentKernel_le u) hpt_le (abs_nonneg _) (by norm_num)
        _ = 6 * Real.exp 2 * φ ^ 4 := by ring
    · rw [hGc.eq_zero_of_notMem_Icc hu, zero_mul, abs_zero]
      simp [dom, hu]
  rw [hsub_eq]
  calc |∫ u : ℝ, cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u)|
      = ‖∫ u : ℝ, cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, ‖cubicMomentKernel u * (Real.exp (1 + φ * u) - P_T u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, dom u := integral_mono hint_diff.norm hdom_int hpw_le
    _ = 12 * Real.exp 2 * φ ^ 4 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - (-1))]
        ring

private lemma interior_wiener_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    ∃ C_v ≥ 0, ∀ {φ : ℝ}, 0 < φ → φ ≤ 1 / 2 →
      let W₁ : Ω → ℝ := fun ω ↦
        φ ^ (-(H * K)) *
          hW.wienerIntegralL2 (2 : ℝ).toNNReal
            (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ cubicMomentKernel ((τ - 1) / φ))) ω
      AEStronglyMeasurable W₁ P ∧
        Integrable (fun ω ↦ (W₁ ω) ^ 2) P ∧
        ∫ ω, (W₁ ω) ^ 2 ∂P ≤ C_v := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hHK1 : H * K < 1 := by nlinarith
  obtain ⟨Cvar, hCvar_pos, hCvar⟩ :=
    variance_wienerIntegralL2_kernel_le (T := 2) hH0 hH1 hK0 hK1 hHK
      (by norm_num : (0 : ℝ) < 1 / 2) isOrderKernel_two_cubicMomentKernel.isCompactKernel
  refine ⟨2 * Cvar, by positivity, ?_⟩
  intro φ hφ_pos hφ_half W₁
  let Iε : Lp ℝ 2 P :=
    hW.wienerIntegralL2 (2 : ℝ).toNNReal
      (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ cubicMomentKernel ((τ - 1) / φ)))
  have hI_sq_int : Integrable (fun ω ↦ (Iε ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable Iε).aestronglyMeasurable).mp (Lp.memLp Iε)
  have hW_meas : AEStronglyMeasurable W₁ P :=
    (Lp.stronglyMeasurable Iε).aestronglyMeasurable.const_mul _
  have hW_int : Integrable (fun ω ↦ (W₁ ω) ^ 2) P := by
    rw [show (fun ω ↦ (W₁ ω) ^ 2) = fun ω ↦ (φ ^ (-(H * K))) ^ 2 * (Iε ω) ^ 2 from
      funext fun _ ↦ mul_pow _ _ 2]
    exact hI_sq_int.const_mul _
  refine ⟨hW_meas, hW_int, ?_⟩
  have hvar_eq : ∫ ω, (Iε ω) ^ 2 ∂P = Var[Iε; P] := by
    have hv := variance_eq_sub (Lp.memLp Iε)
    have hm0 : ∫ ω, Iε ω ∂P = 0 := hW.integral_wienerIntegralL2_eq_zero hH0 hK0 hK1 hHK _ _
    simp only [Pi.pow_apply] at hv
    linarith [hv, show (∫ ω, Iε ω ∂P) ^ 2 = 0 by rw [hm0]; norm_num]
  have hvar_le : Var[Iε; P] ≤ Cvar * (φ ^ 2 + φ ^ (2 * H * K)) :=
    hCvar hW hφ_pos (by linarith) (by linarith)
  have hpow_sq : (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
    rw [← Real.rpow_two (φ ^ (-(H * K))), ← Real.rpow_mul hφ_pos.le]; congr 1; ring
  have hscale_sum : φ ^ (-(2 * H * K)) * (φ ^ 2 + φ ^ (2 * H * K)) ≤ 2 := by
    have h1 : φ ^ (-(2 * H * K)) * φ ^ 2 ≤ 1 := by
      rw [← Real.rpow_natCast φ 2, ← Real.rpow_add hφ_pos]
      exact Real.rpow_le_one hφ_pos.le (by linarith) (by push_cast; linarith)
    have h2 : φ ^ (-(2 * H * K)) * φ ^ (2 * H * K) = 1 := by
      rw [← Real.rpow_add hφ_pos, neg_add_cancel, Real.rpow_zero]
    linarith [mul_add (φ ^ (-(2 * H * K))) (φ ^ 2) (φ ^ (2 * H * K))]
  rw [show (fun ω ↦ (W₁ ω) ^ 2) = fun ω ↦ φ ^ (-(2 * H * K)) * (Iε ω) ^ 2 from
    funext fun ω ↦ by dsimp only [W₁]; rw [mul_pow, hpow_sq], integral_const_mul, hvar_eq]
  calc φ ^ (-(2 * H * K)) * Var[Iε; P]
      ≤ φ ^ (-(2 * H * K)) * (Cvar * (φ ^ 2 + φ ^ (2 * H * K))) :=
        mul_le_mul_of_nonneg_left hvar_le (Real.rpow_nonneg hφ_pos.le _)
    _ = Cvar * (φ ^ (-(2 * H * K)) * (φ ^ 2 + φ ^ (2 * H * K))) := by ring
    _ ≤ 2 * Cvar := by nlinarith

/-- Omitting the bandwidth power `φ_ε ^ 3` on the asymptotic bias term destroys weak convergence:
for every valid parameter pair `(H, K)` (`0 < H < 1`, `0 < K ≤ 1`, `1 / 2 < H * K`), at `k = 2`,
`x₀ = 1`, `T = 2`, `t = 1 ∈ (0, 2)`, with `θ = 1 ∈ IsInThetaClass 3 1 1` and order-`2` kernel
`cubicMomentKernel`, the unscaled-bias statistic `Z_unscaled ε` fails to converge in distribution
along `𝓝[>] 0` to any probability measure on `ℝ`. -/
theorem not_tendsto_unscaled_bias_estimator
    {Ω : Type*} [MeasurableSpace Ω] {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let X : ℝ → ℝ → Ω → ℝ := fun ε ↦ linearBifbmSDESolution 1 ε θ W
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((2 : ℝ) + 2 - H * K))
    let α : ℝ := ((2 : ℝ) + 1) / ((2 : ℝ) + 2 - H * K)
    let bias : ℝ := iteratedDeriv 3 (multiplierFlux 1 θ) 1 / (Nat.factorial 3 : ℝ) *
      ∫ u : ℝ, cubicMomentKernel u * u ^ 3
    let Z_unscaled : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) *
      (kernelEstimatorProd hW 2 θ (X ε) cubicMomentKernel ε (φ ε) 1 ω -
        multiplierFlux 1 θ 1 - bias)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    IsInThetaClass 3 1 1 θ ∧
      IsOrderKernel 2 (-1) 1 cubicMomentKernel ∧
      (∀ ε > 0, IsLinearBifbmSDESolution 1 ε 2 θ W P (X ε)) ∧
      (∀ μ : ProbabilityMeasure ℝ,
        ¬ Tendsto (fun ε ↦ (P.map (Z_unscaled ε)).toProbabilityMeasure) (𝓝[>] 0) (𝓝 μ)) := by
  intro θ X φ α bias Z_unscaled
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hGc := isOrderKernel_two_cubicMomentKernel.isCompactKernel
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  refine ⟨one_isInThetaClass_three, isOrderKernel_two_cubicMomentKernel,
    fun ε _ ↦ isLinearBifbmSDESolution_linearBifbmSDESolution (by norm_num)
      aestronglyMeasurable_const hθ_bdd hW, ?_⟩
  have hHK1 : H * K < 1 := by nlinarith
  have hd_pos : 0 < (2 : ℝ) + 2 - H * K := by linarith
  have hα_pos : 0 < α := div_pos (by norm_num) hd_pos
  have hbias_val : bias = -(4 * Real.exp 1 / 315) := by
    dsimp only [bias]
    rw [multiplierFlux_one_const_one, iteratedDeriv_exp_eq 3, integral_pow_three_cubicMomentKernel]
    norm_num [Nat.factorial]
    ring
  have hbias_abs_pos : 0 < |bias| := by
    rw [hbias_val, abs_neg, abs_of_pos (by positivity)]
    positivity
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto φ (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / ((2 : ℝ) + 2 - H * K)))) :=
      (Real.continuous_rpow_const (by positivity)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at hpow
    exact hpow.mono_left nhdsWithin_le_nhds
  obtain ⟨Cv, _, hCv⟩ := interior_wiener_sq_le hH0 hH1 hK0 hK1 hHK hW
  obtain ⟨Cd, _, hCd⟩ :=
    integral_drift_err_const_one_sq_le (t := 1) hH0 hH1 hK0 hK1 hHK hGc
      abs_cubicMomentKernel_le hW
  let W_main : ℝ → Ω → ℝ := fun ε ω ↦
    φ ε ^ (-(H * K)) *
      hW.wienerIntegralL2 (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ cubicMomentKernel ((τ - 1) / φ ε))) ω
  let R₁ : ℝ → Ω → ℝ := fun ε ω ↦
    ε ^ (-α) * (φ ε)⁻¹ *
      ∫ τ in (0 : ℝ)..2,
        cubicMomentKernel ((τ - 1) / φ ε) * (θ τ * (X ε τ ω - limitingODE 1 θ τ))
  let R₂ : ℝ → ℝ := fun ε ↦
    ε ^ (-α) * ((φ ε)⁻¹ *
      (∫ τ in (0 : ℝ)..2, cubicMomentKernel ((τ - 1) / φ ε) * Real.exp τ) -
        Real.exp 1 - φ ε ^ 3 * bias)
  let Y : ℝ → Ω → ℝ := fun ε ω ↦ W_main ε ω + R₁ ε ω
  let s : ℝ → ℝ := fun ε ↦ R₂ ε + (1 - ε ^ (-α)) * bias
  have hev_win : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ 0 < φ ε ∧ φ ε ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hφ_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hφε
    exact ⟨hε.1, hε.2.le, Real.rpow_pos_of_pos hε.1 _, hφε⟩
  have hZ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEMeasurable (Z_unscaled ε) P := by
    refine .of_forall fun ε ↦ ?_
    dsimp only [Z_unscaled]
    exact (((aemeasurable_kernelEstimatorProd_const_one hGc hW ε (φ ε) 1).sub_const _).sub_const
      _).const_mul _
  have hZ_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z_unscaled ε =ᵐ[P] fun ω ↦ Y ε ω + s ε := by
    filter_upwards [hev_win] with ε ⟨hε_pos, _, _, _⟩
    have hdec := ae_decomp_kernelEstimatorProd_const_one hHK1 hGc hW hε_pos 1
      (multiplierFlux 1 θ 1 + bias)
    have hpow3 := (orderTwo_exponent_identities hε_pos hHK1).2.2.2.2.2.1
    have hflux1 : multiplierFlux 1 θ 1 = Real.exp 1 :=
      congrFun multiplierFlux_one_const_one 1
    filter_upwards [hdec] with ω hω
    have hZ_sub : Z_unscaled ε ω =
        ε ^ (-α) * (kernelEstimatorProd hW 2 θ (X ε) cubicMomentKernel ε (φ ε) 1 ω -
          (multiplierFlux 1 θ 1 + bias)) := by dsimp only [Z_unscaled]; ring
    rw [hZ_sub, hω]
    let Iexp : ℝ := ∫ τ in (0 : ℝ)..2, cubicMomentKernel ((τ - 1) / φ ε) * Real.exp τ
    change Y ε ω + ε ^ (-α) * ((φ ε)⁻¹ * Iexp - (multiplierFlux 1 θ 1 + bias)) =
      Y ε ω + (ε ^ (-α) * ((φ ε)⁻¹ * Iexp - Real.exp 1 - φ ε ^ 3 * bias) +
        (1 - ε ^ (-α)) * bias)
    rw [hflux1]
    calc Y ε ω + ε ^ (-α) * ((φ ε)⁻¹ * Iexp - (Real.exp 1 + bias))
        = Y ε ω + (ε ^ (-α) * ((φ ε)⁻¹ * Iexp - Real.exp 1 - φ ε ^ 3 * bias) +
            ((ε ^ (-α) * φ ε ^ 3) - ε ^ (-α)) * bias) := by ring
      _ = _ := by rw [hpow3]
  have hY_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun ω ↦ (Y ε ω) ^ 2) P ∧ ∫ ω, (Y ε ω) ^ 2 ∂P ≤ 2 * Cv + 2 * Cd := by
    filter_upwards [hev_win] with ε ⟨hε_pos, hε1, hφ_pos, hφ_half⟩
    obtain ⟨hW_meas, hW_int, hW_le⟩ := hCv hφ_pos hφ_half
    obtain ⟨hR₁_meas, hR₁_int, hR₁_le⟩ := hCd hε_pos hε1 hφ_pos
    exact integrable_add_sq_le hW_meas hR₁_meas hW_int hR₁_int hW_le hR₁_le
  have hs_tend : Tendsto (fun ε ↦ |s ε|) (𝓝[>] 0) atTop := by
    have hR₂_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |R₂ ε| ≤ 12 * Real.exp 2 := by
      filter_upwards [hev_win] with ε ⟨hε_pos, _, hφ_pos, hφ_half⟩
      have hbias_eq : bias =
          Real.exp 1 / (Nat.factorial 3 : ℝ) * ∫ u : ℝ, cubicMomentKernel u * u ^ 3 := by
        dsimp only [bias]
        rw [multiplierFlux_one_const_one, iteratedDeriv_exp_eq 3]
      have htay := abs_cubicMomentKernel_exp_taylor_le hφ_pos hφ_half
      rw [← hbias_eq] at htay
      have hpow4 := (orderTwo_exponent_identities hε_pos hHK1).2.2.2.2.2.2.1
      dsimp only [R₂]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
      calc ε ^ (-α) *
            |(φ ε)⁻¹ * (∫ τ in (0 : ℝ)..2, cubicMomentKernel ((τ - 1) / φ ε) * Real.exp τ) -
              Real.exp 1 - φ ε ^ 3 * bias|
          ≤ ε ^ (-α) * (12 * Real.exp 2 * φ ε ^ 4) :=
            mul_le_mul_of_nonneg_left htay (Real.rpow_nonneg hε_pos.le _)
        _ = 12 * Real.exp 2 * (ε ^ (-α) * φ ε ^ 4) := by ring
        _ = 12 * Real.exp 2 * φ ε := by rw [hpow4]
        _ ≤ 12 * Real.exp 2 := by nlinarith [Real.exp_pos 2]
    have hpow_top : Tendsto (fun ε : ℝ ↦ ε ^ (-α)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hα_pos)
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hR₂_bdd,
      hpow_top.eventually (eventually_ge_atTop (1 + (max B 0 + 12 * Real.exp 2) / |bias|))]
      with ε hR₂ε hεpow
    have hεge1 : 1 ≤ ε ^ (-α) := by
      have : 0 ≤ (max B 0 + 12 * Real.exp 2) / |bias| :=
        div_nonneg (by positivity) hbias_abs_pos.le
      linarith
    have hshift : max B 0 + 12 * Real.exp 2 ≤ |(1 - ε ^ (-α)) * bias| := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hεge1)]
      exact (div_le_iff₀ hbias_abs_pos).mp (by linarith)
    have htri : |(1 - ε ^ (-α)) * bias| ≤ |s ε| + |R₂ ε| := by
      rw [show (1 - ε ^ (-α)) * bias = s ε + (-R₂ ε) by dsimp only [s]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith [le_max_left B 0]
  exact not_tendsto_probabilityMeasure_of_l2_bdd_add_atTop hZ_meas hZ_eq hY_bdd hs_tend

/-! ### 5. Counterexample 2: Boundary divergence at `t = 0` -/

private lemma bifbmTimeRep_toTimeLp_two_ae_eq {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg : MemLp (fun s : ℝ≥0 ↦ g s) 2 (timeMeasure (2 : ℝ).toNNReal)) :
    (fun u : ℝ ↦
      IsBifractionalBrownianMotion.bifbmTimeRep (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal g) u) =ᵐ[volume.restrict (Ioc (0 : ℝ) 2)] g := by
  have hmap_time :
      (timeMeasure (2 : ℝ).toNNReal).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) 2) := by
    have hsub : Ioc (0 : ℝ) ((2 : ℝ).toNNReal : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub,
      Real.coe_toNNReal 2 (by norm_num)]
  have hm_rep : Measurable
      (IsBifractionalBrownianMotion.bifbmTimeRep (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal g)) :=
    Measurable.ite measurableSet_Ici
      ((Lp.stronglyMeasurable (toTimeLp (2 : ℝ).toNNReal g)).measurable.comp
        continuous_real_toNNReal.measurable)
      measurable_const
  change ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 2),
    IsBifractionalBrownianMotion.bifbmTimeRep (2 : ℝ).toNNReal
      (toTimeLp (2 : ℝ).toNNReal g) u = g u
  rw [← hmap_time, ae_map_iff NNReal.continuous_coe.measurable.aemeasurable
    (measurableSet_eq_fun hm_rep hg_meas)]
  filter_upwards [coeFn_toTimeLp_of_memLp hg] with s hs
  simpa only [Set.mem_ofPred_eq, IsBifractionalBrownianMotion.bifbmTimeRep_coe] using hs

private lemma boundary_wiener_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    ∃ C_w ≥ 0, ∀ {φ : ℝ}, 0 < φ → φ ≤ 1 →
      let W₀ : Ω → ℝ := fun ω ↦
        φ ^ (-(H * K)) *
          hW.wienerIntegralL2 (2 : ℝ).toNNReal
            (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ evenOrderTwoKernel ((τ - 0) / φ))) ω
      AEStronglyMeasurable W₀ P ∧
        Integrable (fun ω ↦ (W₀ ω) ^ 2) P ∧
        ∫ ω, (W₀ ω) ^ 2 ∂P ≤ C_w := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hGc := isOrderKernel_two_evenOrderTwoKernel.isCompactKernel
  let C_w : ℝ :=
    4 * (|bifbmKernelAlpha H K| * (2 : ℝ) ^ (K - 2) + 2 * bifbmKernelBeta H K) / (2 * H * K - 1)
  have hCw_nn : 0 ≤ C_w := by
    have hbeta := (bifbmKernelBeta_pos hH0 hK0 hHK).le
    have hden : 0 < 2 * H * K - 1 := by linarith
    dsimp only [C_w]
    positivity
  refine ⟨C_w, hCw_nn, ?_⟩
  intro φ hφ hφ1 W₀
  let g : ℝ → ℝ := fun τ ↦ evenOrderTwoKernel ((τ - 0) / φ)
  let Iε : Lp ℝ 2 P := hW.wienerIntegralL2 (2 : ℝ).toNNReal (toTimeLp (2 : ℝ).toNNReal g)
  have hI_sq_int : Integrable (fun ω ↦ (Iε ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable Iε).aestronglyMeasurable).mp (Lp.memLp Iε)
  have hW₀_meas : AEStronglyMeasurable W₀ P :=
    (Lp.stronglyMeasurable Iε).aestronglyMeasurable.const_mul _
  have hW₀_int : Integrable (fun ω ↦ (W₀ ω) ^ 2) P := by
    have heq : (fun ω ↦ (W₀ ω) ^ 2) = fun ω ↦ (φ ^ (-(H * K))) ^ 2 * (Iε ω) ^ 2 :=
      funext fun _ ↦ mul_pow _ _ 2
    rw [heq]
    exact hI_sq_int.const_mul _
  refine ⟨hW₀_meas, hW₀_int, ?_⟩
  have hg_meas : Measurable g :=
    hGc.measurable.comp ((measurable_id.sub_const 0).div_const φ)
  have hae_rep := bifbmTimeRep_toTimeLp_two_ae_eq hg_meas (memLp_timeMeasure_kernel hGc)
  have hinner := hW.inner_wienerIntegralL2 hH0 hK0 hK1 hHK (2 : ℝ).toNNReal
    (toTimeLp (2 : ℝ).toNNReal g) (toTimeLp (2 : ℝ).toNNReal g)
  rw [Real.coe_toNNReal 2 (by norm_num)] at hinner
  have hI_sq_eq : ∫ ω, (Iε ω) ^ 2 ∂P = ⟪Iε, Iε⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [sq])
  let μ2 := volume.restrict (Ioc (0 : ℝ) 2)
  have hprod_ae :
      (fun p : ℝ × ℝ ↦
          IsBifractionalBrownianMotion.bifbmTimeRep (2 : ℝ).toNNReal
              (toTimeLp (2 : ℝ).toNNReal g) p.1 *
            IsBifractionalBrownianMotion.bifbmTimeRep (2 : ℝ).toNNReal
              (toTimeLp (2 : ℝ).toNNReal g) p.2 *
            bifbmSecondDerivKernel H K p.1 p.2) =ᵐ[μ2.prod μ2]
        fun p : ℝ × ℝ ↦ g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hae_rep,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hae_rep] with p h1 h2
    dsimp only [Function.comp_def] at h1 h2
    rw [h1, h2]
  have hcompl_φ : ∀ p : ℝ × ℝ, p ∉ (Ioc (0 : ℝ) φ) ×ˢ (Ioc (0 : ℝ) φ) →
      g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 = 0 := fun p hp ↦ by
    rcases le_or_gt p.1 0 with hp1 | hp1
    · rw [bifbmSecondDerivKernel_of_nonpos_left hp1, mul_zero]
    · rcases le_or_gt p.2 0 with hp2 | hp2
      · rw [bifbmSecondDerivKernel_of_nonpos_right _ hp2, mul_zero]
      · by_cases h1 : p.1 ≤ φ
        · have h2 : φ < p.2 := lt_of_not_ge fun hle ↦ hp ⟨⟨hp1, h1⟩, ⟨hp2, hle⟩⟩
          have hg2 : g p.2 = 0 := hGc.eq_zero_of_notMem_Icc fun hm ↦ by
            have := (div_le_iff₀ hφ).mp hm.2
            linarith
          rw [hg2, mul_zero, zero_mul]
        · have hg1 : g p.1 = 0 := hGc.eq_zero_of_notMem_Icc fun hm ↦ by
            have := (div_le_iff₀ hφ).mp hm.2
            linarith [lt_of_not_ge h1]
          rw [hg1, zero_mul, zero_mul]
  have hcompl_2 : ∀ p : ℝ × ℝ, p ∉ (Ioc (0 : ℝ) 2) ×ˢ (Ioc (0 : ℝ) 2) →
      g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 = 0 := fun p hp ↦
    hcompl_φ p fun hm ↦ hp ⟨⟨hm.1.1, hm.1.2.trans (by linarith)⟩,
      ⟨hm.2.1, hm.2.2.trans (by linarith)⟩⟩
  have hset_eq :
      (∫ p in (Ioc (0 : ℝ) 2) ×ˢ (Ioc (0 : ℝ) 2),
          g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2) =
        ∫ p in (Ioc (0 : ℝ) φ) ×ˢ (Ioc (0 : ℝ) φ),
          g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_2,
      setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_φ]
  have hg_mem_φ : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) φ)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) φ)) := ⟨by simp⟩
    exact MemLp.of_bound hg_meas.aestronglyMeasurable 2
      (.of_forall fun τ ↦ by simpa [Real.norm_eq_abs, g] using abs_evenOrderTwoKernel_le _)
  have hbil := abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le hH0 hK0 hK1 hHK hφ.le
    hg_mem_φ hg_mem_φ
  have hg_sq_le : ∫ u in Ioc (0 : ℝ) φ, g u ^ 2 ≤ 4 * φ := by
    have hint_g2 : IntegrableOn (fun u : ℝ ↦ g u ^ 2) (Ioc 0 φ) volume :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mp hg_mem_φ
    have hint_4 : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Ioc 0 φ) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    calc ∫ u in Ioc (0 : ℝ) φ, g u ^ 2
        ≤ ∫ _ in Ioc (0 : ℝ) φ, (4 : ℝ) :=
          setIntegral_mono hint_g2 hint_4 fun u ↦ by
            have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_evenOrderTwoKernel_le ((u - 0) / φ)) 2
            simpa only [g, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hle
      _ = 4 * φ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hφ.le, mul_comm]
  have hI_le : ∫ ω, (Iε ω) ^ 2 ∂P ≤ C_w * φ ^ (2 * H * K) := by
    have hint_eq : ∫ ω, (Iε ω) ^ 2 ∂P =
        ∫ p in (Ioc (0 : ℝ) φ) ×ˢ (Ioc (0 : ℝ) φ),
          g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2 := by
      rw [hI_sq_eq, hinner, ← hset_eq, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact integral_congr_ae hprod_ae
    have hgnn : 0 ≤ ∫ u in Ioc (0 : ℝ) φ, g u ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hsqrt_mul :
        (∫ u in Ioc (0 : ℝ) φ, g u ^ 2) ^ (1 / 2 : ℝ) *
          (∫ v in Ioc (0 : ℝ) φ, g v ^ 2) ^ (1 / 2 : ℝ) =
          ∫ u in Ioc (0 : ℝ) φ, g u ^ 2 := by
      rw [← Real.rpow_add' hgnn (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one]
    have hnorm_mul : bifbmKernelNormBound H K φ * (4 * φ) = C_w * φ ^ (2 * H * K) := by
      rw [bifbmKernelNormBound_def]
      dsimp only [C_w]
      have hpow_φ : φ ^ (2 * H * K - 1) * φ = φ ^ (2 * H * K) := by
        calc φ ^ (2 * H * K - 1) * φ = φ ^ (2 * H * K - 1) * φ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = φ ^ (2 * H * K) := by rw [← Real.rpow_add hφ]; congr 1; ring
      calc (|bifbmKernelAlpha H K| * (2 : ℝ) ^ (K - 2) + 2 * bifbmKernelBeta H K) *
              φ ^ (2 * H * K - 1) / (2 * H * K - 1) * (4 * φ)
          = 4 * (|bifbmKernelAlpha H K| * (2 : ℝ) ^ (K - 2) + 2 * bifbmKernelBeta H K) /
              (2 * H * K - 1) * (φ ^ (2 * H * K - 1) * φ) := by ring
        _ = C_w * φ ^ (2 * H * K) := by rw [hpow_φ]
    rw [hint_eq]
    calc (∫ p in (Ioc (0 : ℝ) φ) ×ˢ (Ioc (0 : ℝ) φ),
            g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2)
        ≤ |∫ p in (Ioc (0 : ℝ) φ) ×ˢ (Ioc (0 : ℝ) φ),
            g p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2| := le_abs_self _
      _ ≤ bifbmKernelNormBound H K φ *
            ((∫ u in Ioc (0 : ℝ) φ, g u ^ 2) ^ (1 / 2 : ℝ) *
              (∫ v in Ioc (0 : ℝ) φ, g v ^ 2) ^ (1 / 2 : ℝ)) := by
          simpa only [mul_assoc] using hbil
      _ = bifbmKernelNormBound H K φ * ∫ u in Ioc (0 : ℝ) φ, g u ^ 2 := by rw [hsqrt_mul]
      _ ≤ bifbmKernelNormBound H K φ * (4 * φ) :=
          mul_le_mul_of_nonneg_left hg_sq_le (bifbmKernelNormBound_nonneg hH0 hK0 hHK hφ.le)
      _ = C_w * φ ^ (2 * H * K) := hnorm_mul
  have hpow_sq : (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
    rw [← Real.rpow_two (φ ^ (-(H * K))), ← Real.rpow_mul hφ.le]
    congr 1
    ring
  have heq_W₀ : (fun ω ↦ (W₀ ω) ^ 2) = fun ω ↦ φ ^ (-(2 * H * K)) * (Iε ω) ^ 2 :=
    funext fun ω ↦ by dsimp only [W₀]; rw [mul_pow, hpow_sq]
  rw [heq_W₀, integral_const_mul]
  calc φ ^ (-(2 * H * K)) * ∫ ω, (Iε ω) ^ 2 ∂P
      ≤ φ ^ (-(2 * H * K)) * (C_w * φ ^ (2 * H * K)) :=
        mul_le_mul_of_nonneg_left hI_le (Real.rpow_nonneg hφ.le _)
    _ = C_w * (φ ^ (-(2 * H * K)) * φ ^ (2 * H * K)) := by ring
    _ = C_w := by rw [← Real.rpow_add hφ, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma boundary_evenOrderTwoKernel_exp_sub_le {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    |(φ⁻¹ * ∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) - 1 / 2| ≤
      2 * Real.exp 1 * φ := by
  have hGc := isOrderKernel_two_evenOrderTwoKernel.isCompactKernel
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  have hint_full :
      IntervalIntegrable (fun τ : ℝ ↦ evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) volume 0 2 :=
    (intervalIntegrable_of_aestronglyMeasurable_bdd hT
      (hGc.measurable.comp ((measurable_id.sub_const 0).div_const φ)).aestronglyMeasurable
      (fun τ _ ↦ abs_evenOrderTwoKernel_le _)).mul_continuousOn
      (by rw [uIcc_of_le hT]; exact Real.continuous_exp.continuousOn)
  have hint_1 :
      IntervalIntegrable (fun τ : ℝ ↦ evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) volume 0 φ :=
    hint_full.mono_set (by
      rw [uIcc_of_le hφ0.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right (by linarith))
  have hint_2 :
      IntervalIntegrable (fun τ : ℝ ↦ evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) volume φ 2 :=
    hint_full.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hT]
      exact Icc_subset_Icc_left hφ0.le)
  have htail_zero : ∫ τ in φ..2, evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ = 0 := by
    have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc φ 2 →
        evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ = 0 := by
      refine .of_forall fun τ hτ ↦ ?_
      rw [uIoc_of_le (by linarith)] at hτ
      have hnot : (τ - 0) / φ ∉ Icc (-1 : ℝ) 1 := fun hm ↦ by
        have := (div_le_iff₀ hφ0).mp hm.2
        linarith [hτ.1]
      rw [hGc.eq_zero_of_notMem_Icc hnot, zero_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hhead_sub :
      φ⁻¹ * (∫ τ in (0 : ℝ)..φ, evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) =
        ∫ u in (0 : ℝ)..1, evenOrderTwoKernel u * Real.exp (φ * u) := by
    have hcongr : (fun τ : ℝ ↦ evenOrderTwoKernel ((τ - 0) / φ) * Real.exp τ) =
        fun τ : ℝ ↦ (fun u : ℝ ↦ evenOrderTwoKernel u * Real.exp (φ * u)) (τ / φ) := by
      ext τ
      dsimp only
      rw [sub_zero, mul_div_cancel₀ _ hφ0.ne']
    rw [hcongr,
      intervalIntegral.integral_comp_div (fun u : ℝ ↦ evenOrderTwoKernel u * Real.exp (φ * u))
        hφ0.ne',
      zero_div, div_self hφ0.ne', smul_eq_mul, inv_mul_cancel_left₀ hφ0.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2, htail_zero, add_zero,
    hhead_sub, ← integral_Icc_zero_one_evenOrderTwoKernel]
  have hint_u1 :
      IntervalIntegrable (fun u : ℝ ↦ evenOrderTwoKernel u * Real.exp (φ * u)) volume 0 1 :=
    (intervalIntegrable_of_aestronglyMeasurable_bdd zero_le_one
      hGc.measurable.aestronglyMeasurable (fun _ _ ↦ abs_evenOrderTwoKernel_le _)).mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (Real.continuous_exp.comp (by fun_prop)).continuousOn)
  have hint_u0 : IntervalIntegrable evenOrderTwoKernel volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bdd zero_le_one
      hGc.measurable.aestronglyMeasurable (fun _ _ ↦ abs_evenOrderTwoKernel_le _)
  rw [← intervalIntegral.integral_sub hint_u1 hint_u0]
  calc |∫ u in (0 : ℝ)..1, (evenOrderTwoKernel u * Real.exp (φ * u) - evenOrderTwoKernel u)|
      ≤ ∫ u in (0 : ℝ)..1, |evenOrderTwoKernel u * Real.exp (φ * u) - evenOrderTwoKernel u| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, 2 * Real.exp 1 * φ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_u1.sub hint_u0).abs
          intervalIntegrable_const fun u hu ↦ ?_
        have hsub : evenOrderTwoKernel u * Real.exp (φ * u) - evenOrderTwoKernel u =
            evenOrderTwoKernel u * (Real.exp (φ * u) - Real.exp 0) := by
          rw [Real.exp_zero]
          ring
        rw [hsub, abs_mul]
        have hφu_mem : φ * u ∈ Icc (-(1 * 1 : ℝ)) (1 * 1) :=
          ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
        have hexp_lip := (lipschitzOnWith_exp_Icc (L := 1) (T := 1)).dist_le_mul
          (φ * u) hφu_mem 0 ⟨by norm_num, by norm_num⟩
        rw [Real.dist_eq, Real.dist_eq, sub_zero, mul_one,
          Real.coe_toNNReal _ (Real.exp_pos 1).le, abs_of_nonneg (mul_nonneg hφ0.le hu.1)]
          at hexp_lip
        have hexp_le : |Real.exp (φ * u) - Real.exp 0| ≤ Real.exp 1 * φ :=
          hexp_lip.trans (mul_le_mul_of_nonneg_left (by nlinarith [hu.2]) (Real.exp_pos 1).le)
        calc |evenOrderTwoKernel u| * |Real.exp (φ * u) - Real.exp 0|
            ≤ 2 * (Real.exp 1 * φ) :=
              mul_le_mul (abs_evenOrderTwoKernel_le u) hexp_le (abs_nonneg _) (by norm_num)
          _ = 2 * Real.exp 1 * φ := by ring
    _ = 2 * Real.exp 1 * φ := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-- At the boundary endpoint `t = 0`, one-sided truncation of the kernel integral causes the
rescaled kernel estimator to diverge in distribution: for every valid parameter pair `(H, K)`
(`0 < H < 1`, `0 < K ≤ 1`, `1 / 2 < H * K`), at `k = 2`, `x₀ = 1`, `T = 2`, `t = 0`, with
`θ = 1 ∈ IsInThetaClass 3 1 1` and symmetric order-`2` kernel `evenOrderTwoKernel`, the third-order
bias vanishes (`bias₀ = 0`) and `Z₀ ε` fails to converge in distribution along `𝓝[>] 0` to any
probability measure on `ℝ`. -/
theorem not_tendsto_kernelEstimator_at_zero
    {Ω : Type*} [MeasurableSpace Ω] {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let X : ℝ → ℝ → Ω → ℝ := fun ε ↦ linearBifbmSDESolution 1 ε θ W
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((2 : ℝ) + 2 - H * K))
    let α : ℝ := ((2 : ℝ) + 1) / ((2 : ℝ) + 2 - H * K)
    let bias₀ : ℝ := iteratedDeriv 3 (multiplierFlux 1 θ) 0 / (Nat.factorial 3 : ℝ) *
      ∫ u : ℝ, evenOrderTwoKernel u * u ^ 3
    let Z₀ : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) *
      (kernelEstimatorProd hW 2 θ (X ε) evenOrderTwoKernel ε (φ ε) 0 ω -
        multiplierFlux 1 θ 0 - φ ε ^ 3 * bias₀)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    IsInThetaClass 3 1 1 θ ∧
      IsOrderKernel 2 (-1) 1 evenOrderTwoKernel ∧
      bias₀ = 0 ∧
      (∀ ε > 0, IsLinearBifbmSDESolution 1 ε 2 θ W P (X ε)) ∧
      (∀ μ : ProbabilityMeasure ℝ,
        ¬ Tendsto (fun ε ↦ (P.map (Z₀ ε)).toProbabilityMeasure) (𝓝[>] 0) (𝓝 μ)) := by
  intro θ X φ α bias₀ Z₀
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hGc := isOrderKernel_two_evenOrderTwoKernel.isCompactKernel
  have hbias0 : bias₀ = 0 := by
    dsimp only [bias₀]
    rw [integral_pow_three_evenOrderTwoKernel, mul_zero]
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  refine ⟨one_isInThetaClass_three, isOrderKernel_two_evenOrderTwoKernel, hbias0,
    fun ε _ ↦ isLinearBifbmSDESolution_linearBifbmSDESolution (by norm_num)
      aestronglyMeasurable_const hθ_bdd hW, ?_⟩
  have hHK1 : H * K < 1 := by nlinarith
  have hd_pos : 0 < (2 : ℝ) + 2 - H * K := by linarith
  have hα_pos : 0 < α := div_pos (by norm_num) hd_pos
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto φ (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / ((2 : ℝ) + 2 - H * K)))) :=
      (Real.continuous_rpow_const (by positivity)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at hpow
    exact hpow.mono_left nhdsWithin_le_nhds
  obtain ⟨Cw, hCw_nn, hCw⟩ := boundary_wiener_sq_le hH0 hK0 hK1 hHK hW
  obtain ⟨Cd, hCd_nn, hCd⟩ :=
    integral_drift_err_const_one_sq_le (t := 0) hH0 hH1 hK0 hK1 hHK hGc
      abs_evenOrderTwoKernel_le hW
  let W_0 : ℝ → Ω → ℝ := fun ε ω ↦
    φ ε ^ (-(H * K)) *
      hW.wienerIntegralL2 (2 : ℝ).toNNReal
        (toTimeLp (2 : ℝ).toNNReal (fun τ ↦ evenOrderTwoKernel ((τ - 0) / φ ε))) ω
  let R₁_0 : ℝ → Ω → ℝ := fun ε ω ↦
    ε ^ (-α) * (φ ε)⁻¹ *
      ∫ τ in (0 : ℝ)..2,
        evenOrderTwoKernel ((τ - 0) / φ ε) * (θ τ * (X ε τ ω - limitingODE 1 θ τ))
  let Y₀ : ℝ → Ω → ℝ := fun ε ω ↦ W_0 ε ω + R₁_0 ε ω
  let s₀ : ℝ → ℝ := fun ε ↦
    ε ^ (-α) * ((φ ε)⁻¹ *
      (∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ ε) * Real.exp τ) - 1)
  have hev_win : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε ≤ 1 ∧ 0 < φ ε ∧ φ ε ≤ 1 ∧ 2 * Real.exp 1 * φ ε ≤ 1 / 4 := by
    have hφ_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ ε ≤ min 1 ((8 * Real.exp 1)⁻¹) :=
      hφ_tend.eventually (ge_mem_nhds (by positivity))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hφ_small] with ε hε hφε
    have hφ1 : φ ε ≤ 1 := hφε.trans (min_le_left _ _)
    have hφ8 : φ ε ≤ (8 * Real.exp 1)⁻¹ := hφε.trans (min_le_right _ _)
    have h2e : 2 * Real.exp 1 * φ ε ≤ 1 / 4 := by
      calc 2 * Real.exp 1 * φ ε
          ≤ 2 * Real.exp 1 * (8 * Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hφ8 (by positivity)
        _ = 1 / 4 := by
            have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp [he_ne]
            norm_num
    exact ⟨hε.1, hε.2.le, Real.rpow_pos_of_pos hε.1 _, hφ1, h2e⟩
  have hZ₀_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEMeasurable (Z₀ ε) P := by
    refine .of_forall fun ε ↦ ?_
    dsimp only [Z₀]
    exact (((aemeasurable_kernelEstimatorProd_const_one hGc hW ε (φ ε) 0).sub_const _).sub_const
      _).const_mul _
  have hZ₀_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z₀ ε =ᵐ[P] fun ω ↦ Y₀ ε ω + s₀ ε := by
    filter_upwards [hev_win] with ε ⟨hε_pos, _, _, _, _⟩
    have hdec := ae_decomp_kernelEstimatorProd_const_one hHK1 hGc hW hε_pos 0 1
    have hflux0 : multiplierFlux 1 θ 0 = 1 := by
      rw [congrFun multiplierFlux_one_const_one 0, Real.exp_zero]
    filter_upwards [hdec] with ω hω
    have hZ₀_simp : Z₀ ε ω =
        ε ^ (-α) * (kernelEstimatorProd hW 2 θ (X ε) evenOrderTwoKernel ε (φ ε) 0 ω - 1) := by
      dsimp only [Z₀]
      rw [hflux0, hbias0, mul_zero, sub_zero]
    rw [hZ₀_simp, hω]
  have hY₀_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun ω ↦ (Y₀ ε ω) ^ 2) P ∧ ∫ ω, (Y₀ ε ω) ^ 2 ∂P ≤ 2 * Cw + 2 * Cd := by
    filter_upwards [hev_win] with ε ⟨hε_pos, hε1, hφ_pos, hφ1, _⟩
    obtain ⟨hW_meas, hW_int, hW_le⟩ := hCw hφ_pos hφ1
    obtain ⟨hR_meas, hR_int, hR_le⟩ := hCd hε_pos hε1 hφ_pos
    exact integrable_add_sq_le hW_meas hR_meas hW_int hR_int hW_le hR_le
  have hs₀_tend : Tendsto (fun ε ↦ |s₀ ε|) (𝓝[>] 0) atTop := by
    have hpow_top : Tendsto (fun ε : ℝ ↦ ε ^ (-α)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hα_pos)
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hev_win, hpow_top.eventually (eventually_ge_atTop (4 * max B 0))]
      with ε ⟨hε_pos, _, hφ_pos, hφ1, h2e⟩ hεpow
    have hdet := boundary_evenOrderTwoKernel_exp_sub_le hφ_pos hφ1
    have hle_neg_quarter :
        (φ ε)⁻¹ * (∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ ε) * Real.exp τ) - 1 ≤
          -(1 / 4 : ℝ) := by
      linarith [(abs_le.mp hdet).2]
    have habs_ge : (1 / 4 : ℝ) ≤
        |(φ ε)⁻¹ * (∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ ε) * Real.exp τ) - 1| := by
      linarith [neg_le_abs
        ((φ ε)⁻¹ * (∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ ε) * Real.exp τ) - 1)]
    dsimp only [s₀]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (4 * max B 0) * (1 / 4 : ℝ) := by ring
      _ ≤ ε ^ (-α) *
          |(φ ε)⁻¹ *
            (∫ τ in (0 : ℝ)..2, evenOrderTwoKernel ((τ - 0) / φ ε) * Real.exp τ) - 1| :=
        mul_le_mul hεpow habs_ge (by norm_num) (Real.rpow_nonneg hε_pos.le _)
  exact not_tendsto_probabilityMeasure_of_l2_bdd_add_atTop hZ₀_meas hZ₀_eq hY₀_bdd hs₀_tend

/-! ### 6. Counterexample 3: Full two-term covariance integral vs singular variance (`0 < K < 1`) -/

/-- Even after fixing the sign of `β_{H,K}` in `bifbmSecondDerivKernel`, for genuinely
bifractional parameters `(H, K) = (3 / 4, 4 / 5)` (`0 < K < 1`) and the order-`2` kernel
`posStepOrderTwoKernel`, the rescaled estimator `Z ε` at `k = 2`, `x₀ = 1`, `T = 2`, `t = 1`,
`θ ≡ 1` does not converge in distribution to the centered normal distribution whose variance is the
full two-term mixed-partial integral `∬ G(u) G(v) bifbmSecondDerivKernel (3 / 4) (4 / 5) u v`. -/
theorem not_tendsto_full_bifbmSecondDerivKernel_variance
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion (3 / 4) (4 / 5) W P) :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let X : ℝ → ℝ → Ω → ℝ := fun ε ↦ linearBifbmSDESolution 1 ε θ W
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((2 : ℝ) + 2 - (3 / 4 : ℝ) * (4 / 5)))
    let α : ℝ := ((2 : ℝ) + 1) / ((2 : ℝ) + 2 - (3 / 4 : ℝ) * (4 / 5))
    let bias : ℝ := iteratedDeriv (2 + 1) (multiplierFlux 1 θ) 1 / (Nat.factorial (2 + 1) : ℝ) *
      ∫ u : ℝ, posStepOrderTwoKernel u * u ^ (2 + 1)
    let Z : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) *
      (kernelEstimatorProd hW 2 θ (X ε) posStepOrderTwoKernel ε (φ ε) 1 ω -
        multiplierFlux 1 θ 1 - φ ε ^ (2 + 1) * bias)
    let σfull2 : ℝ := ∫ p : ℝ × ℝ,
      posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
        bifbmSecondDerivKernel (3 / 4) (4 / 5) p.1 p.2
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    IsInThetaClass 3 1 1 θ ∧
      IsOrderKernel 2 (-1) 1 posStepOrderTwoKernel ∧
      (∀ ε > 0, IsLinearBifbmSDESolution 1 ε 2 θ W P (X ε)) ∧
      σfull2 ≠ singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel ∧
      ¬ Tendsto (fun ε ↦ (P.map (Z ε)).toProbabilityMeasure) (𝓝[>] 0)
          (𝓝 (gaussianReal 0 σfull2.toNNReal).toProbabilityMeasure) := by
  intro θ X φ α bias Z σfull2
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hθ_bdd : ∀ s ∈ Icc (0 : ℝ) 2, |θ s| ≤ 1 := fun _ _ ↦ by dsimp only [θ]; norm_num
  have hne : σfull2 ≠ singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel :=
    integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_ne_singularKernelVar
  obtain ⟨hsing_pos, htend_sing⟩ :=
    linearBifbmSDESolution_kernelEstimator_tendsto_gaussianReal (x₀ := 1) (T := 2) (t := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one one_lt_two
      one_isInThetaClass_three isOrderKernel_two_posStepOrderTwoKernel hW
  refine ⟨one_isInThetaClass_three, isOrderKernel_two_posStepOrderTwoKernel,
    fun ε _ ↦ isLinearBifbmSDESolution_linearBifbmSDESolution (by norm_num)
      aestronglyMeasurable_const hθ_bdd hW, hne, fun htend_full ↦ ?_⟩
  have heq_prob :
      (gaussianReal 0 (singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel).toNNReal
        ).toProbabilityMeasure =
        (gaussianReal 0 σfull2.toNNReal).toProbabilityMeasure :=
    tendsto_nhds_unique htend_sing htend_full
  have hv_eq :
      (singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel).toNNReal = σfull2.toNNReal :=
    (gaussianReal_ext_iff.mp (congrArg ProbabilityMeasure.toMeasure heq_prob)).2
  have hfull_nn : 0 ≤ σfull2 := by
    by_contra! hlt
    rw [Real.toNNReal_of_nonpos hlt.le] at hv_eq
    exact (Real.toNNReal_pos.mpr hsing_pos).ne' hv_eq
  have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hv_eq
  rw [Real.coe_toNNReal _ hsing_pos.le, Real.coe_toNNReal _ hfull_nn] at hcoe
  exact hne hcoe.symm

end Papers.arxiv_2406_07889
