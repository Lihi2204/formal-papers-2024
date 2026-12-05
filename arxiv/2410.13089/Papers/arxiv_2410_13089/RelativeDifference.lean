module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.CircularGaussian
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2410_13089.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular Complex Gaussian Gain Expectations and Relative Channel-Gain Difference

This module formalizes the exact circularly symmetric complex Gaussian expectation formulas of
Section IV-A (Equations (25)–(26)) and the relative channel-gain difference analysis of Section V
(Equations (32)–(33), monotonicity, asymptotic limits, and quantitative `2000%` and `200%`
discrepancy bounds) of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant
Modeling and Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`, under standard Lean
axioms.

## Main declarations

* `integral_norm_circularComplexGaussian_nat`, `integral_norm_sq_circularComplexGaussian_nat`,
  `integral_shifted_norm_sq_circularComplexGaussian_nat`, `expected_physicsGain_eq_pow_single`,
  `expected_physicsGain_circularComplexGaussian`,
  `expected_physicsGain_properComplexGaussianMeasure`: Rayleigh modulus moments, product-moment
  factorization, and closed-form evaluation to `physicsAvgChannelGain`.
* `physicsAvgChannelGain_pos`, `widelyUsedAvgChannelGain_pos`, `relativeGainDiff_avgChannelGain`,
  `theoreticalRelativeDiff_eq_pow_sub_one`, `physicsAvgChannelGain_div_widelyUsed_eq`,
  `theoreticalRelativeDiff_zero_left`, `theoreticalRelativeDiff_one_left`,
  `theoreticalRelativeDiff_pos`: positivity and closed-form identities for the relative
  channel-gain difference `δ`.
* `theoreticalRelativeDiff_strictAnti_elements`, `theoreticalRelativeDiff_strictMono_ris`,
  `tendsto_theoreticalRelativeDiff_elements`, `tendsto_sqrt_mul_theoreticalRelativeDiff`,
  `tendsto_physicsAvgChannelGain_div_widelyUsed`, `tendsto_theoreticalRelativeDiff_ris`:
  monotonicity in `N_I` and `L`, `L * √π / √N_I` asymptotic scaling as `N_I → ∞`, asymptotic gain
  ratio `1`, and divergence as `L → ∞`.
* `theoreticalRelativeDiff_eight_sixteen_gt_twenty`,
  `theoreticalRelativeDiff_eight_sixteen_lt_twentyseven`,
  `theoreticalRelativeDiff_eight_oneHundredTwentyEight_gt_two`,
  `theoreticalRelativeDiff_eight_oneHundredTwentyEight_lt_three`: quantitative lower and upper
  bounds for `(L, N_I) = (8, 16)` (`> 2000%`) and `(L, N_I) = (8, 128)` (`> 200%`).

## Source correspondence

* `main.tex`, Section IV-A, Eqs. (25)–(26) `\label{eq:EG}` (lines 376–383):
  `integral_norm_circularComplexGaussian_nat`, `integral_norm_sq_circularComplexGaussian_nat`,
  `integral_shifted_norm_sq_circularComplexGaussian_nat`, `expected_physicsGain_eq_pow_single`,
  `expected_physicsGain_circularComplexGaussian`,
  `expected_physicsGain_properComplexGaussianMeasure`.
* `main.tex`, Abstract (line 45), Section I (line 87), and Section V, Eqs. (32)–(33)
  `\label{eq:delta1}`, `\label{eq:delta2}` and Observations 1–2 (lines 419–434):
  `relativeGainDiff_avgChannelGain`, `theoreticalRelativeDiff_eq_pow_sub_one`,
  `theoreticalRelativeDiff_strictAnti_elements`, `theoreticalRelativeDiff_strictMono_ris`,
  `tendsto_theoreticalRelativeDiff_elements`, `tendsto_sqrt_mul_theoreticalRelativeDiff`,
  `tendsto_physicsAvgChannelGain_div_widelyUsed`, `tendsto_theoreticalRelativeDiff_ris`,
  `theoreticalRelativeDiff_eight_sixteen_gt_twenty`,
  `theoreticalRelativeDiff_eight_oneHundredTwentyEight_gt_two`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2410_13089

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Exact Circular Complex Gaussian Expectations -/

section CircularGaussianExpectations

/-- First modulus moment `𝔼[‖z‖] = √(π / 4 * N_I)` of a circularly symmetric complex Gaussian
random variable with variance `N_I`. -/
theorem integral_norm_circularComplexGaussian_nat (N_I : ℕ) :
    ∫ z : ℂ, ‖z‖ ∂circularComplexGaussianMeasure (N_I : ℝ) =
      Real.sqrt (Real.pi / 4 * N_I) :=
  integral_norm_circularComplexGaussian (Nat.cast_nonneg N_I)

/-- Second modulus moment `𝔼[‖z‖ ^ 2] = N_I` of a circularly symmetric complex Gaussian random
variable with variance `N_I`. -/
theorem integral_norm_sq_circularComplexGaussian_nat (N_I : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂circularComplexGaussianMeasure (N_I : ℝ) = (N_I : ℝ) :=
  integral_norm_sq_circularComplexGaussian (Nat.cast_nonneg N_I)

/-- Shifted quadratic modulus moment `𝔼[(‖z‖ + N_I) ^ 2] = N_I ^ 2 + √(π * N_I) * N_I + N_I` of a
circularly symmetric complex Gaussian random variable with variance `N_I`. -/
theorem integral_shifted_norm_sq_circularComplexGaussian_nat (N_I : ℕ) :
    ∫ z : ℂ, (‖z‖ + (N_I : ℝ)) ^ 2 ∂circularComplexGaussianMeasure (N_I : ℝ) =
      (N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I :=
  integral_norm_add_var_sq_circularComplexGaussian (Nat.cast_nonneg N_I)

/-- For mutually independent circularly symmetric complex Gaussian hop variables
`c ℓ ~ 𝒞𝒩(0, N_I)`, the expected multi-hop channel gain factors as `Λ ^ 2` times the `L`-th power
of the single-hop shifted quadratic modulus moment. -/
theorem expected_physicsGain_eq_pow_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L N_I : ℕ} (Λ : ℝ) {c : Fin L → Ω → ℂ} (hindep : iIndepFun c P)
    (hc : ∀ ℓ, HasLaw (c ℓ) (circularComplexGaussianMeasure (N_I : ℝ)) P) :
    ∫ ω, Λ ^ 2 * ∏ ℓ : Fin L, (‖c ℓ ω‖ + (N_I : ℝ)) ^ 2 ∂P =
      Λ ^ 2 *
        (∫ z : ℂ, (‖z‖ + (N_I : ℝ)) ^ 2 ∂circularComplexGaussianMeasure (N_I : ℝ)) ^ L := by
  rw [integral_const_mul,
    hindep.integral_prod_norm_add_const_sq_circularComplexGaussian hc
      (fun _ ↦ Nat.cast_nonneg N_I) (fun _ ↦ Nat.cast_nonneg N_I),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    integral_shifted_norm_sq_circularComplexGaussian_nat]
  congr 2
  ring

/-- Closed-form expected channel gain `Λ ^ 2 * (N_I ^ 2 + √(π * N_I) * N_I + N_I) ^ L` for
mutually independent circularly symmetric complex Gaussian hop variables `c ℓ ~ 𝒞𝒩(0, N_I)`. -/
theorem expected_physicsGain_circularComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L N_I : ℕ} (Λ : ℝ) {c : Fin L → Ω → ℂ} (hindep : iIndepFun c P)
    (hc : ∀ ℓ, HasLaw (c ℓ) (circularComplexGaussianMeasure (N_I : ℝ)) P) :
    ∫ ω, Λ ^ 2 * ∏ ℓ : Fin L, (‖c ℓ ω‖ + (N_I : ℝ)) ^ 2 ∂P =
      physicsAvgChannelGain Λ L N_I := by
  rw [expected_physicsGain_eq_pow_single Λ hindep hc,
    integral_shifted_norm_sq_circularComplexGaussian_nat, physicsAvgChannelGain_def]

/-- Canonical realization of the closed-form physics-compliant Gaussian channel-gain expectation on
`Fin L → ℂ` equipped with the centered diagonal proper complex Gaussian measure of covariance
`N_I • I`. -/
theorem expected_physicsGain_properComplexGaussianMeasure (Λ : ℝ) (L N_I : ℕ) :
    ∫ z : Fin L → ℂ, Λ ^ 2 * ∏ ℓ : Fin L, (‖z ℓ‖ + (N_I : ℝ)) ^ 2
        ∂properComplexGaussianMeasure 0 (Matrix.diagonal fun _ : Fin L ↦ (N_I : ℂ)) =
      physicsAvgChannelGain Λ L N_I := by
  have hdiag : (Matrix.diagonal fun _ : Fin L ↦ (N_I : ℂ)) =
      Matrix.diagonal fun _ : Fin L ↦ ((N_I : ℝ) : ℂ) := by
    simp
  rw [hdiag]
  exact expected_physicsGain_circularComplexGaussian Λ
    (iIndepFun_eval_properComplexGaussianMeasure_diagonal fun _ : Fin L ↦ Nat.cast_nonneg N_I)
    (hasLaw_eval_properComplexGaussianMeasure_diagonal fun _ : Fin L ↦ Nat.cast_nonneg N_I)

end CircularGaussianExpectations

/-! ### 2. Closed-Form Relative Difference, Monotonicity, Asymptotics, and Benchmarks -/

section RelativeDifferenceAnalysis

/-- Per-RIS relative structural-scattering increment `√(π / N_I) + N_I⁻¹` appearing in
`theoreticalRelativeDiff L N_I = (1 + √(π / N_I) + N_I⁻¹) ^ L - 1`. -/
private noncomputable def perRisIncrement (N_I : ℕ) : ℝ :=
  Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹

private lemma perRisIncrement_pos {N_I : ℕ} (hN : 0 < N_I) : 0 < perRisIncrement N_I := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  unfold perRisIncrement
  positivity

private lemma one_add_perRisIncrement_mul_natCast {N_I : ℕ} (hN : 0 < N_I) :
    (1 + perRisIncrement N_I) * (N_I : ℝ) =
      (N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1 := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  have hN_ne : (N_I : ℝ) ≠ 0 := hN_pos.ne'
  have hsqrt : Real.sqrt (Real.pi / (N_I : ℝ)) * (N_I : ℝ) = Real.sqrt (Real.pi * N_I) := by
    calc
      Real.sqrt (Real.pi / (N_I : ℝ)) * (N_I : ℝ)
          = Real.sqrt (Real.pi / (N_I : ℝ)) * Real.sqrt ((N_I : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hN_pos.le]
      _ = Real.sqrt (Real.pi / (N_I : ℝ) * (N_I : ℝ) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (Real.pi * N_I) := by
            congr 1
            field_simp [hN_ne]
  unfold perRisIncrement
  calc
    (1 + (Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹)) * (N_I : ℝ)
        = (N_I : ℝ) + Real.sqrt (Real.pi / (N_I : ℝ)) * (N_I : ℝ) +
            (N_I : ℝ)⁻¹ * (N_I : ℝ) := by ring
    _ = (N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1 := by
        rw [hsqrt, inv_mul_cancel₀ hN_ne]

/-- The physics-compliant average channel gain is strictly positive whenever `Λ ≠ 0` and
`0 < N_I`. -/
theorem physicsAvgChannelGain_pos {Λ : ℝ} (hΛ : Λ ≠ 0) (L : ℕ) {N_I : ℕ} (hN : 0 < N_I) :
    0 < physicsAvgChannelGain Λ L N_I := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  rw [physicsAvgChannelGain_def]
  positivity

/-- The widely used average channel gain is strictly positive whenever `Λ ≠ 0` and `0 < N_I`. -/
theorem widelyUsedAvgChannelGain_pos {Λ : ℝ} (hΛ : Λ ≠ 0) (L : ℕ) {N_I : ℕ} (hN : 0 < N_I) :
    0 < widelyUsedAvgChannelGain Λ L N_I := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  rw [widelyUsedAvgChannelGain_def]
  positivity

/-- Substituting the closed-form physics-compliant and widely used scaling-law channel gains into
`relativeGainDiff` yields `theoreticalRelativeDiff L N_I`. -/
theorem relativeGainDiff_avgChannelGain {Λ : ℝ} (hΛ : Λ ≠ 0) (L : ℕ) {N_I : ℕ}
    (hN : 0 < N_I) :
    relativeGainDiff (physicsAvgChannelGain Λ L N_I) (widelyUsedAvgChannelGain Λ L N_I) =
      theoreticalRelativeDiff L N_I := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  have hc_ne : Λ ^ 2 * (N_I : ℝ) ^ L ≠ 0 := by positivity
  have hphys : physicsAvgChannelGain Λ L N_I =
      (Λ ^ 2 * (N_I : ℝ) ^ L) * ((N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1) ^ L := by
    rw [physicsAvgChannelGain_def]
    have hbase : (N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I =
        ((N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1) * (N_I : ℝ) := by ring
    rw [hbase, mul_pow]
    ring
  have hwide : widelyUsedAvgChannelGain Λ L N_I =
      (Λ ^ 2 * (N_I : ℝ) ^ L) * (N_I : ℝ) ^ L := by
    rw [widelyUsedAvgChannelGain_def, two_mul, pow_add]
    ring
  rw [relativeGainDiff_def, theoreticalRelativeDiff_def, hphys, hwide, ← mul_sub,
    mul_div_mul_left _ _ hc_ne]

/-- Normalized binomial-type representation
`theoreticalRelativeDiff L N_I = (1 + √(π / N_I) + N_I⁻¹) ^ L - 1` for `0 < N_I`. -/
theorem theoreticalRelativeDiff_eq_pow_sub_one (L : ℕ) {N_I : ℕ} (hN : 0 < N_I) :
    theoreticalRelativeDiff L N_I =
      (1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L - 1 := by
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  have hpow_ne : (N_I : ℝ) ^ L ≠ 0 := by positivity
  have hnum : ((N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1) ^ L =
      (1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L * (N_I : ℝ) ^ L := by
    rw [← one_add_perRisIncrement_mul_natCast hN, mul_pow]
    unfold perRisIncrement
    ring_nf
  rw [theoreticalRelativeDiff_def, hnum]
  calc
    ((1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L * (N_I : ℝ) ^ L - (N_I : ℝ) ^ L) /
          (N_I : ℝ) ^ L
        = (((1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L - 1) * (N_I : ℝ) ^ L) /
            (N_I : ℝ) ^ L := by ring
    _ = (1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L - 1 :=
        mul_div_cancel_right₀ _ hpow_ne

/-- Ratio identity `physicsAvgChannelGain Λ L N_I / widelyUsedAvgChannelGain Λ L N_I =
1 + theoreticalRelativeDiff L N_I` for `Λ ≠ 0` and `0 < N_I`. -/
theorem physicsAvgChannelGain_div_widelyUsed_eq {Λ : ℝ} (hΛ : Λ ≠ 0) (L : ℕ) {N_I : ℕ}
    (hN : 0 < N_I) :
    physicsAvgChannelGain Λ L N_I / widelyUsedAvgChannelGain Λ L N_I =
      1 + theoreticalRelativeDiff L N_I := by
  have hw_ne : widelyUsedAvgChannelGain Λ L N_I ≠ 0 :=
    (widelyUsedAvgChannelGain_pos hΛ L hN).ne'
  rw [← relativeGainDiff_avgChannelGain hΛ L hN, relativeGainDiff_def, sub_div,
    div_self hw_ne]
  ring

/-- At `L = 0` RISs, the theoretical relative difference vanishes identically. -/
@[simp]
theorem theoreticalRelativeDiff_zero_left (N_I : ℕ) :
    theoreticalRelativeDiff 0 N_I = 0 := by
  rw [theoreticalRelativeDiff_def]
  simp

/-- For a single RIS (`L = 1`) with `0 < N_I` elements, the theoretical relative difference equals
`√(π / N_I) + N_I⁻¹`. -/
theorem theoreticalRelativeDiff_one_left {N_I : ℕ} (hN : 0 < N_I) :
    theoreticalRelativeDiff 1 N_I = Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹ := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one 1 hN]
  ring

/-- For `0 < L` and `0 < N_I`, the physics-compliant average channel gain strictly exceeds the
widely used average channel gain (`0 < theoreticalRelativeDiff L N_I`). -/
theorem theoreticalRelativeDiff_pos {L N_I : ℕ} (hL : 0 < L) (hN : 0 < N_I) :
    0 < theoreticalRelativeDiff L N_I := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one L hN, sub_pos]
  have hinc : 0 < Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹ := perRisIncrement_pos hN
  have hone_lt : 1 < 1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹ := by linarith
  exact one_lt_pow₀ hone_lt hL.ne'

/-- Monotonicity in `N_I`: for `0 < L`, the theoretical relative difference strictly decreases as
the number of RIS elements `N_I` increases (`0 < N₁ < N₂`). -/
theorem theoreticalRelativeDiff_strictAnti_elements {L N₁ N₂ : ℕ} (hL : 0 < L)
    (hN₁ : 0 < N₁) (hN : N₁ < N₂) :
    theoreticalRelativeDiff L N₂ < theoreticalRelativeDiff L N₁ := by
  have hN₂ : 0 < N₂ := lt_trans hN₁ hN
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN_cast : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hN
  rw [theoreticalRelativeDiff_eq_pow_sub_one L hN₂,
    theoreticalRelativeDiff_eq_pow_sub_one L hN₁, sub_lt_sub_iff_right]
  refine pow_lt_pow_left₀ ?_ (by positivity) hL.ne'
  have hdiv : Real.pi / (N₂ : ℝ) < Real.pi / (N₁ : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos hN₁_pos hN_cast
  have hsqrt : Real.sqrt (Real.pi / (N₂ : ℝ)) < Real.sqrt (Real.pi / (N₁ : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) hdiv
  have hinv : (N₂ : ℝ)⁻¹ < (N₁ : ℝ)⁻¹ := inv_strictAnti₀ hN₁_pos hN_cast
  linarith

/-- Monotonicity in `L`: for `0 < N_I`, the theoretical relative difference strictly increases as
the number of cascaded RISs `L` increases (`L₁ < L₂`). -/
theorem theoreticalRelativeDiff_strictMono_ris {L₁ L₂ N_I : ℕ} (hN : 0 < N_I)
    (hL : L₁ < L₂) :
    theoreticalRelativeDiff L₁ N_I < theoreticalRelativeDiff L₂ N_I := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one L₁ hN,
    theoreticalRelativeDiff_eq_pow_sub_one L₂ hN, sub_lt_sub_iff_right]
  have hinc : 0 < Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹ := perRisIncrement_pos hN
  exact pow_lt_pow_right₀ (by linarith) hL

private lemma tendsto_perRisIncrement :
    Filter.Tendsto perRisIncrement Filter.atTop (nhds 0) := by
  unfold perRisIncrement
  have hinv : Filter.Tendsto (fun N_I : ℕ ↦ (N_I : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv : Filter.Tendsto (fun N_I : ℕ ↦ Real.pi / (N_I : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul Real.pi
  have hsqrt :
      Filter.Tendsto (fun N_I : ℕ ↦ Real.sqrt (Real.pi / (N_I : ℝ))) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rwa [Real.sqrt_zero] at h
  simpa using hsqrt.add hinv

/-- As the number of RIS elements `N_I → ∞` for fixed `L`, the theoretical relative difference
converges to `0`. -/
theorem tendsto_theoreticalRelativeDiff_elements (L : ℕ) :
    Filter.Tendsto (fun N_I : ℕ ↦ theoreticalRelativeDiff L N_I) Filter.atTop (nhds 0) := by
  have hev : (fun N_I : ℕ ↦ (1 + perRisIncrement N_I) ^ L - 1) =ᶠ[Filter.atTop]
      fun N_I : ℕ ↦ theoreticalRelativeDiff L N_I := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N_I hN
    rw [theoreticalRelativeDiff_eq_pow_sub_one L hN]
    unfold perRisIncrement
    ring
  refine Filter.Tendsto.congr' hev ?_
  have hbase : Filter.Tendsto (fun N_I : ℕ ↦ 1 + perRisIncrement N_I) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add tendsto_perRisIncrement
  have hpow :
      Filter.Tendsto (fun N_I : ℕ ↦ (1 + perRisIncrement N_I) ^ L) Filter.atTop (nhds 1) := by
    simpa using hbase.pow L
  simpa using hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))

/-- Exact first-order asymptotic scaling `√N_I * theoreticalRelativeDiff L N_I → L * √π` as
`N_I → ∞` for fixed `L`. -/
theorem tendsto_sqrt_mul_theoreticalRelativeDiff (L : ℕ) :
    Filter.Tendsto (fun N_I : ℕ ↦ Real.sqrt (N_I : ℝ) * theoreticalRelativeDiff L N_I)
      Filter.atTop (nhds ((L : ℝ) * Real.sqrt Real.pi)) := by
  let g : ℕ → ℝ := fun N_I ↦
    (Real.sqrt Real.pi + (Real.sqrt (N_I : ℝ))⁻¹) *
      ∑ k ∈ Finset.range L, (1 + perRisIncrement N_I) ^ k
  have hev : g =ᶠ[Filter.atTop]
      fun N_I : ℕ ↦ Real.sqrt (N_I : ℝ) * theoreticalRelativeDiff L N_I := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N_I hN
    have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
    have hN_ne : (N_I : ℝ) ≠ 0 := hN_pos.ne'
    have hsqrt_ne : Real.sqrt (N_I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hgeom : (1 + perRisIncrement N_I) ^ L - 1 =
        perRisIncrement N_I * ∑ k ∈ Finset.range L, (1 + perRisIncrement N_I) ^ k := by
      have h := geom_sum_mul (1 + perRisIncrement N_I) L
      linarith
    have hprod : Real.sqrt (N_I : ℝ) * perRisIncrement N_I =
        Real.sqrt Real.pi + (Real.sqrt (N_I : ℝ))⁻¹ := by
      have h1 : Real.sqrt (N_I : ℝ) * Real.sqrt (Real.pi / (N_I : ℝ)) = Real.sqrt Real.pi := by
        rw [← Real.sqrt_mul hN_pos.le, mul_div_cancel₀ _ hN_ne]
      have h2 : Real.sqrt (N_I : ℝ) * (N_I : ℝ)⁻¹ = (Real.sqrt (N_I : ℝ))⁻¹ := by
        apply mul_right_cancel₀ hsqrt_ne
        rw [inv_mul_cancel₀ hsqrt_ne, mul_right_comm, ← Real.sqrt_mul hN_pos.le,
          Real.sqrt_mul_self hN_pos.le, mul_inv_cancel₀ hN_ne]
      unfold perRisIncrement
      rw [mul_add, h1, h2]
    rw [theoreticalRelativeDiff_eq_pow_sub_one L hN]
    have hrew : (1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) =
        1 + perRisIncrement N_I := by
      unfold perRisIncrement
      ring
    rw [hrew, hgeom, ← mul_assoc, hprod]
  refine Filter.Tendsto.congr' hev ?_
  have hsqrt_inv :
      Filter.Tendsto (fun N_I : ℕ ↦ (Real.sqrt (N_I : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hfac1 : Filter.Tendsto (fun N_I : ℕ ↦ Real.sqrt Real.pi + (Real.sqrt (N_I : ℝ))⁻¹)
      Filter.atTop (nhds (Real.sqrt Real.pi)) := by
    simpa using tendsto_const_nhds.add hsqrt_inv
  have hbase : Filter.Tendsto (fun N_I : ℕ ↦ 1 + perRisIncrement N_I) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add tendsto_perRisIncrement
  have hfac2 : ∀ m : ℕ,
      Filter.Tendsto (fun N_I : ℕ ↦ ∑ k ∈ Finset.range m, (1 + perRisIncrement N_I) ^ k)
        Filter.atTop (nhds (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      exact ih.add (by simpa using hbase.pow k)
  simpa [g, mul_comm] using hfac1.mul (hfac2 L)

/-- As `N_I → ∞` for fixed `L` and `Λ ≠ 0`, the ratio of physics-compliant to widely used average
channel gains converges to `1`. -/
theorem tendsto_physicsAvgChannelGain_div_widelyUsed {Λ : ℝ} (hΛ : Λ ≠ 0) (L : ℕ) :
    Filter.Tendsto
      (fun N_I : ℕ ↦ physicsAvgChannelGain Λ L N_I / widelyUsedAvgChannelGain Λ L N_I)
      Filter.atTop (nhds 1) := by
  have hev : (fun N_I : ℕ ↦ 1 + theoreticalRelativeDiff L N_I) =ᶠ[Filter.atTop]
      fun N_I : ℕ ↦ physicsAvgChannelGain Λ L N_I / widelyUsedAvgChannelGain Λ L N_I := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N_I hN
    exact (physicsAvgChannelGain_div_widelyUsed_eq hΛ L hN).symm
  refine Filter.Tendsto.congr' hev ?_
  simpa using tendsto_const_nhds.add (tendsto_theoreticalRelativeDiff_elements L)

/-- As the number of cascaded RISs `L → ∞` for fixed `0 < N_I`, the theoretical relative
difference grows without bound (`→ +∞`). -/
theorem tendsto_theoreticalRelativeDiff_ris {N_I : ℕ} (hN : 0 < N_I) :
    Filter.Tendsto (fun L : ℕ ↦ theoreticalRelativeDiff L N_I) Filter.atTop Filter.atTop := by
  have heq : (fun L : ℕ ↦ theoreticalRelativeDiff L N_I) =
      fun L : ℕ ↦ (1 + Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹) ^ L + (-1 : ℝ) := by
    ext L
    rw [theoreticalRelativeDiff_eq_pow_sub_one L hN, sub_eq_add_neg]
  rw [heq]
  have hinc : 0 < Real.sqrt (Real.pi / (N_I : ℝ)) + (N_I : ℝ)⁻¹ := perRisIncrement_pos hN
  exact Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith))

/-- Quantitative benchmark for `L = 8` RISs with `N_I = 16` elements each: the relative difference
between the physics-compliant and widely used average channel gains exceeds `20` (`2000%`). -/
theorem theoreticalRelativeDiff_eight_sixteen_gt_twenty :
    20 < theoreticalRelativeDiff 8 16 := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one 8 (by norm_num : 0 < 16)]
  have hpi : (7 / 16 : ℝ) ^ 2 < Real.pi / (16 : ℝ) := by
    linarith [Real.pi_gt_d2]
  have hsqrt : (7 / 16 : ℝ) < Real.sqrt (Real.pi / (16 : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 16)]
    exact Real.sqrt_lt_sqrt (by positivity) hpi
  have hbase : (3 / 2 : ℝ) < 1 + Real.sqrt (Real.pi / (16 : ℝ)) + (16 : ℝ)⁻¹ := by
    linarith
  have hpow : (3 / 2 : ℝ) ^ 8 < (1 + Real.sqrt (Real.pi / (16 : ℝ)) + (16 : ℝ)⁻¹) ^ 8 :=
    pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
  linarith [show (20 : ℝ) < (3 / 2 : ℝ) ^ 8 - 1 by norm_num]

/-- Sharp companion upper bound for `L = 8` RISs with `N_I = 16` elements each:
`theoreticalRelativeDiff 8 16 < 27` (numerically `≈ 25.55`). -/
theorem theoreticalRelativeDiff_eight_sixteen_lt_twentyseven :
    theoreticalRelativeDiff 8 16 < 27 := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one 8 (by norm_num : 0 < 16)]
  have hpi : Real.pi / (16 : ℝ) < (4 / 9 : ℝ) ^ 2 := by
    linarith [Real.pi_lt_d2]
  have hsqrt : Real.sqrt (Real.pi / (16 : ℝ)) < 4 / 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 9)]
    exact Real.sqrt_lt_sqrt (by positivity) hpi
  have hbase : 1 + Real.sqrt (Real.pi / (16 : ℝ)) + (16 : ℝ)⁻¹ < 217 / 144 := by
    linarith
  have hpow : (1 + Real.sqrt (Real.pi / (16 : ℝ)) + (16 : ℝ)⁻¹) ^ 8 < (217 / 144 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
  linarith [show (217 / 144 : ℝ) ^ 8 - 1 < 27 by norm_num]

/-- Quantitative benchmark for `L = 8` RISs with `N_I = 128` elements each: the relative
difference between the physics-compliant and widely used average channel gains exceeds `2`
(`200%`). -/
theorem theoreticalRelativeDiff_eight_oneHundredTwentyEight_gt_two :
    2 < theoreticalRelativeDiff 8 128 := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one 8 (by norm_num : 0 < 128)]
  have hpi : (5 / 32 : ℝ) ^ 2 < Real.pi / (128 : ℝ) := by
    linarith [Real.pi_gt_d2]
  have hsqrt : (5 / 32 : ℝ) < Real.sqrt (Real.pi / (128 : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 32)]
    exact Real.sqrt_lt_sqrt (by positivity) hpi
  have hbase : (149 / 128 : ℝ) < 1 + Real.sqrt (Real.pi / (128 : ℝ)) + (128 : ℝ)⁻¹ := by
    linarith
  have hpow : (149 / 128 : ℝ) ^ 8 < (1 + Real.sqrt (Real.pi / (128 : ℝ)) + (128 : ℝ)⁻¹) ^ 8 :=
    pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
  linarith [show (2 : ℝ) < (149 / 128 : ℝ) ^ 8 - 1 by norm_num]

/-- Sharp companion upper bound for `L = 8` RISs with `N_I = 128` elements each:
`theoreticalRelativeDiff 8 128 < 3` (numerically `≈ 2.38`). -/
theorem theoreticalRelativeDiff_eight_oneHundredTwentyEight_lt_three :
    theoreticalRelativeDiff 8 128 < 3 := by
  rw [theoreticalRelativeDiff_eq_pow_sub_one 8 (by norm_num : 0 < 128)]
  have hpi : Real.pi / (128 : ℝ) < (4 / 25 : ℝ) ^ 2 := by
    linarith [Real.pi_lt_d2]
  have hsqrt : Real.sqrt (Real.pi / (128 : ℝ)) < 4 / 25 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hpi
  have hbase : 1 + Real.sqrt (Real.pi / (128 : ℝ)) + (128 : ℝ)⁻¹ < 3737 / 3200 := by
    linarith
  have hpow : (1 + Real.sqrt (Real.pi / (128 : ℝ)) + (128 : ℝ)⁻¹) ^ 8 < (3737 / 3200 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
  linarith [show (3737 / 3200 : ℝ) ^ 8 - 1 < 3 by norm_num]

end RelativeDifferenceAnalysis

end Papers.arxiv_2410_13089
