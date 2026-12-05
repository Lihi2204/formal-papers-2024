module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2412_13060.Section2LampertiGirsanov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Section 2.2 & Section 3 (Part I): Linear-Boundary Brownian FPT Laws and Example 1 Bounds

This module formalizes the constant and linear moving-boundary first-passage laws of Brownian motion
(Section 2.2) together with the definitions, $C^1$ regularity, nonnegativity, suprema, and
Euler–Maruyama discretization setup for Example 1 in Section 3 of Khurana, Desmettre, and Buckwar
(`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».levyMeasure_sq_ne_self_two`, `integral_exp_neg_mul_linearIG_neg`,
  `movingBoundaryPassageTime_linear_eq_levelPassageTime`,
  `hasLaw_movingBoundaryPassageTime_const_levyMeasure`,
  `prob_movingBoundaryPassageTime_linear_lt_top_of_neg`,
  `hasLaw_movingBoundaryPassageTime_linear_inverseGaussianMeasure`,
  `integral_exp_neg_mul_movingBoundaryPassageTime_linear_of_neg`,
  `probReal_movingBoundaryPassageTime_linear_lt_top_of_pos`,
  `integral_indicator_exp_neg_mul_movingBoundaryPassageTime_linear_of_pos`,
  `movingBoundaryPassageLaw_linear_of_pos`: constant and linear Brownian first-passage laws.
* `Papers.«arxiv-2412.13060».ex1Drift`, `ex1Threshold`, `ex1Gamma1`, `ex1Gamma2`,
  `ex1Gamma1_eq_gamma1`, `ex1Gamma2_eq_gamma2`, `ex1Gamma1_nonneg`, `ex1Gamma2_nonneg`,
  `sSup_ex1Gamma1_Ici_of_nonneg`, `sSup_ex1Gamma1_Ici_of_nonpos`, `ex1Gamma2_le_of_nonneg`,
  `ex1Gamma2_le_of_nonpos`, `sSup_range_ex1Gamma2_lt_of_nonneg`,
  `sSup_range_ex1Gamma2_lt_of_nonpos`, `ex1EulerMaruyamaStep_eq`,
  `stronglyMeasurable_ex1EulerMaruyamaGrid`: Example 1 drift/threshold/potentials and bounds.

## Source correspondence

* `arXiv:2412.13060v1`, Section 2.2 (lines 284–290) and Section 3, Example 1 (lines 372–418).

## Formalization notes

1. Section 2.2 (`main.tex` line 286): for constant `β > 0`, the Brownian FPT law is `β^2 / g^2`
   (`levyMeasure 0 (β ^ 2)`) rather than `β / g^2` (`levyMeasure_sq_ne_self_two`).
2. Section 3, Example 1 (`main.tex` lines 396–401): `((K ± 1)^2 + 1) / 2` upper-bound `ex1Gamma2 K`
   but exceed `sSup (range (ex1Gamma2 K))` by at least `3 / 8`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_13060

/-! ### Part A: Linear-Boundary Brownian First-Passage Time Laws -/

section LinearBoundaryFPT

/-- Scale-parameter distinctness `levyMeasure 0 (2 ^ 2) ≠ levyMeasure 0 2` witnessing the squared
threshold scale in constant-boundary Brownian first-passage laws. -/
theorem levyMeasure_sq_ne_self_two : levyMeasure 0 ((2 : ℝ) ^ 2) ≠ levyMeasure 0 (2 : ℝ) := by
  intro heq
  have hid (c : ℝ) : HasLaw id (levyMeasure 0 c) (levyMeasure 0 c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := mgf_of_hasLaw_levyMeasure (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2) (hid _)
    (by norm_num : (-1 : ℝ) ≤ 0)
  have h2 := mgf_of_hasLaw_levyMeasure (by norm_num : (0 : ℝ) < 2) (hid _)
    (by norm_num : (-1 : ℝ) ≤ 0)
  have hm := congrArg (fun ν ↦ mgf id ν (-1)) heq; rw [h1, h2] at hm
  have hsqrt : √(8 : ℝ) = √(4 : ℝ) := by
    have hinj := Real.exp_injective hm
    rw [show -2 * (2 : ℝ) ^ 2 * (-1) = 8 by norm_num,
      show -2 * (2 : ℝ) * (-1) = 4 by norm_num] at hinj; linarith
  have hsq : (8 : ℝ) = 4 := (Real.sq_sqrt (by norm_num)).symm.trans
    (hsqrt ▸ Real.sq_sqrt (by norm_num))
  norm_num at hsq

/-- **Exact Laplace transform for `τ ~ inverseGaussianMeasure (-b / a) (b ^ 2)`** (`a < 0, b > 0`):
`∫ ω, exp (-κ * τ ω) ∂P = exp (-a * b + a * b * √(1 + 2 * κ / a ^ 2))` for `κ ≥ 0`. -/
theorem integral_exp_neg_mul_linearIG_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {a b κ : ℝ} (ha : a < 0) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hτ : HasLaw τ (inverseGaussianMeasure (-b / a) (b ^ 2)) P) :
    ∫ ω, Real.exp (-κ * τ ω) ∂P = Real.exp (-a * b + a * b * √(1 + 2 * κ / a ^ 2)) := by
  have ht : -κ ≤ b ^ 2 / (2 * (-b / a) ^ 2) := (neg_nonpos.mpr hκ).trans (by positivity)
  have hmgf := mgf_of_hasLaw_inverseGaussianMeasure
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr hb) ha) (sq_pos_of_pos hb) hτ ht
  rw [mgf] at hmgf; rw [hmgf]; congr 1
  rw [show 1 - 2 * (-b / a) ^ 2 * (-κ) / b ^ 2 = 1 + 2 * κ / a ^ 2 by
    field_simp [ha.ne, hb.ne']; ring,
    show b ^ 2 / (-b / a) = -a * b by field_simp [ha.ne, hb.ne']]; ring

variable {Ω : Type*}

/-- **Pathwise identification of linear-boundary and drifted-level first-passage times**:
`movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W` equals
`levelPassageTime (driftedBrownian (-a) 1 W) b`. -/
theorem movingBoundaryPassageTime_linear_eq_levelPassageTime (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W =
      levelPassageTime (driftedBrownian (-a) 1 W) b := by
  ext ω; rw [movingBoundaryPassageTime_def, levelPassageTime_def]; classical
  have hmem (t : ℝ≥0) : (0 + W t ω - (a * (t : ℝ) + b) ∈ Ici (0 : ℝ)) =
      (driftedBrownian (-a) 1 W t ω ∈ Ici b) := propext <| by
    simp only [mem_Ici, driftedBrownian_apply, one_mul]; constructor <;> intro h <;> linarith
  dsimp only [hittingAfter]; simp_rw [hmem]

section FilteredLaws
variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Constant-threshold Brownian FPT law (`a = 0, b > 0`)**: the first-passage time of filtered
Brownian motion starting at `0` to `b > 0` is a.s. finite and has law `levyMeasure 0 (b ^ 2)`. -/
theorem hasLaw_movingBoundaryPassageTime_const_levyMeasure
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {b : ℝ} (hb : 0 < b) :
    P {ω | movingBoundaryPassageTime 0 (fun _ ↦ b) W ω < ⊤} = 1 ∧
      HasLaw (fun ω ↦ (((movingBoundaryPassageTime 0 (fun _ ↦ b) W ω).untopD 0 : ℝ≥0) : ℝ))
        (levyMeasure 0 (b ^ 2)) P := by
  have heq : movingBoundaryPassageTime 0 (fun _ ↦ b) W = levelPassageTime W b := by
    simpa only [zero_mul, zero_add, neg_zero, driftedBrownian_zero_one] using
      movingBoundaryPassageTime_linear_eq_levelPassageTime 0 b W
  rw [heq]; refine ⟨?_, hW.hasLaw_levelPassageTime_levyMeasure hcont h0 hb⟩
  simpa only [driftedBrownian_zero_one] using
    hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) hb
/-- **Almost-sure finiteness for downward-sloping linear boundaries (`a < 0, b > 0`)**. -/
theorem prob_movingBoundaryPassageTime_linear_lt_top_of_neg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    P {ω | movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω < ⊤} = 1 := by
  rw [movingBoundaryPassageTime_linear_eq_levelPassageTime]
  exact hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (neg_pos.mpr ha).le hb
/-- **Inverse Gaussian law for downward-sloping linear boundaries (`a < 0, b > 0`)**:
the finite-part first-passage time follows `inverseGaussianMeasure (-b / a) (b ^ 2)`. -/
theorem hasLaw_movingBoundaryPassageTime_linear_inverseGaussianMeasure
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    HasLaw (fun ω ↦ (((movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω).untopD 0 : ℝ≥0) : ℝ))
      (inverseGaussianMeasure (-b / a) (b ^ 2)) P := by
  rw [movingBoundaryPassageTime_linear_eq_levelPassageTime, show -b / a = b / (-a) by ring]
  exact hW.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hcont h0
    (neg_pos.mpr ha) hb
/-- **Laplace transform for downward-sloping linear boundaries (`a < 0, b > 0`)**. -/
theorem integral_exp_neg_mul_movingBoundaryPassageTime_linear_of_neg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b κ : ℝ} (ha : a < 0) (hb : 0 < b) (hκ : 0 ≤ κ) :
    ∫ ω, Real.exp (-κ *
      (((movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.exp (-a * b + a * b * √(1 + 2 * κ / a ^ 2)) :=
  integral_exp_neg_mul_linearIG_neg ha hb hκ
    (hasLaw_movingBoundaryPassageTime_linear_inverseGaussianMeasure hW hcont h0 ha hb)
/-- **Defective hitting probability for upward-sloping linear boundaries (`a > 0, b > 0`)**. -/
theorem probReal_movingBoundaryPassageTime_linear_lt_top_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω < ⊤} =
      Real.exp (-2 * a * b) := by
  rw [movingBoundaryPassageTime_linear_eq_levelPassageTime,
    hW.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hcont h0 (neg_lt_zero.mpr ha) hb]
  congr 1; ring
/-- **Defective Laplace transform for upward-sloping linear boundaries (`a > 0, b > 0`)**. -/
theorem integral_indicator_exp_neg_mul_movingBoundaryPassageTime_linear_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 ≤ κ) :
    (∫ ω, {ω' | movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-κ *
          (((movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω').untopD 0 : ℝ≥0) : ℝ))) ω ∂P =
        Real.exp (-a * b - a * b * √(1 + 2 * κ / a ^ 2))) ∧
      Real.exp (-a * b - a * b * √(1 + 2 * κ / a ^ 2)) =
        Real.exp (-2 * a * b) * mgf id (inverseGaussianMeasure (b / a) (b ^ 2)) (-κ) := by
  constructor
  · rw [movingBoundaryPassageTime_linear_eq_levelPassageTime,
      hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian hcont h0 (-a) hb hκ]
    congr 1; rw [show (-a) ^ 2 + 2 * κ = a ^ 2 * (1 + 2 * κ / a ^ 2) by field_simp [ha.ne'],
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; ring
  · have ht : -κ ≤ b ^ 2 / (2 * (b / a) ^ 2) := (neg_nonpos.mpr hκ).trans (by positivity)
    rw [mgf_id_inverseGaussianMeasure (div_pos hb ha) (sq_pos_of_pos hb) ht, ← Real.exp_add]
    congr 1; rw [show 1 - 2 * (b / a) ^ 2 * (-κ) / b ^ 2 = 1 + 2 * κ / a ^ 2 by
      field_simp [ha.ne', hb.ne']; ring,
      show b ^ 2 / (b / a) = a * b by field_simp [ha.ne', hb.ne']]; ring

private lemma hasLaw_of_laplace_nnreal {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ≥0}
    (hY : Measurable Y) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam → ∫ ω, Real.exp (-lam * (Y ω : ℝ)) ∂μ = mgf id ν (-lam)) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) ν μ := by
  let ν₀ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmap_ν₀ : ν₀.map (fun x : ℝ≥0 ↦ (x : ℝ)) = ν := by
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    exact (Measure.map_congr (hsupp.mono fun _ hx ↦ by simp [hx])).trans Measure.map_id
  have heq_nnreal : μ.map Y = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    rw [integral_map hY.aemeasurable (by fun_prop), hlap lam hlam, ← hmap_ν₀, mgf,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    simp [id_eq]
  refine ⟨(NNReal.continuous_coe.measurable.comp hY).aemeasurable, ?_⟩
  rw [show (fun ω ↦ (Y ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Y from rfl,
    ← Measure.map_map NNReal.continuous_coe.measurable hY, heq_nnreal, hmap_ν₀]

/-- **Defective inverse Gaussian passage law and conditioned `HasLaw` (`a > 0, b > 0`)**:
for an upward-sloping linear boundary `t ↦ a * t + b`, `movingBoundaryPassageLaw` equals
`ENNReal.ofReal (exp (-2 * a * b)) • inverseGaussianMeasure (b / a) (b ^ 2)`, and conditioned on
`{τ < ⊤}` the finite-part passage time has law `inverseGaussianMeasure (b / a) (b ^ 2)`. -/
theorem movingBoundaryPassageLaw_linear_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    movingBoundaryPassageLaw 0 (fun t ↦ a * t + b) W P =
        ENNReal.ofReal (Real.exp (-2 * a * b)) • inverseGaussianMeasure (b / a) (b ^ 2) ∧
      HasLaw (fun ω ↦ (((movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω).untopD 0 : ℝ≥0) : ℝ))
        (inverseGaussianMeasure (b / a) (b ^ 2))
        (P[|{ω | movingBoundaryPassageTime 0 (fun t ↦ a * t + b) W ω < ⊤}]) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let F : ℝ → ℝ := fun t ↦ a * t + b
  let τ : Ω → WithTop ℝ≥0 := movingBoundaryPassageTime 0 F W
  let S : Set Ω := {ω | τ ω < ⊤}
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont (by fun_prop)
  have hS_meas : MeasurableSet S := hτ_meas measurableSet_Iio
  have hPS_real : P.real S = Real.exp (-2 * a * b) :=
    probReal_movingBoundaryPassageTime_linear_lt_top_of_pos hW hcont h0 ha hb
  have hPS_top : P S ≠ ⊤ := measure_ne_top P S
  have hPS_eq : P S = ENNReal.ofReal (Real.exp (-2 * a * b)) := by
    rw [← hPS_real, Measure.real, ENNReal.ofReal_toReal hPS_top]
  have hPS_ne : P S ≠ 0 := hPS_eq ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure_of_finite hPS_ne hPS_top
  have : IsProbabilityMeasure (inverseGaussianMeasure (b / a) (b ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hb ha) (sq_pos_of_pos hb)
  have hcond_law : HasLaw (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ))
      (inverseGaussianMeasure (b / a) (b ^ 2)) (P[|S]) := by
    refine hasLaw_of_laplace_nnreal (hτ_meas.untopD 0)
      ((ae_pos_inverseGaussianMeasure (b / a) (b ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
    obtain ⟨h1, h2⟩ := integral_indicator_exp_neg_mul_movingBoundaryPassageTime_linear_of_pos
      hW hcont h0 ha hb hlam
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
      smul_eq_mul, ← integral_indicator hS_meas, hPS_real, h1, h2,
      inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  refine ⟨?_, hcond_law⟩
  have hrest : P.restrict S = P S • (P[|S]) := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hPS_ne hPS_top, one_smul]
  have hf_meas : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  ext B hB
  rw [movingBoundaryPassageLaw_def, Measure.map_apply hf_meas hB,
    show movingBoundaryPassageTime 0 F W = τ from rfl, hrest, smul_apply, smul_eq_mul,
    hPS_eq, ← Measure.map_apply hf_meas hB, hcond_law.map_eq, smul_apply, smul_eq_mul]

end FilteredLaws

end LinearBoundaryFPT

/-! ### Part B: Sinusoidal-Drift Thresholds, Novikov Threshold, and Path-Weight Convergence -/

section Example1DefinitionsAndBounds

/-- Sinusoidal drift coefficient `α(x) = K + sin x`. -/
def ex1Drift (K x : ℝ) : ℝ := K + Real.sin x
/-- Linear moving threshold `β(t) = a * t + b`. -/
def ex1Threshold (a b t : ℝ) : ℝ := a * t + b
/-- Boundary drift-rate `γ₁(t) = -a * (K + sin (a * t + b))` for `ex1Drift` and `ex1Threshold`. -/
def ex1Gamma1 (K a b t : ℝ) : ℝ := -a * (K + Real.sin (a * t + b))
/-- Spatial drift-potential `γ₂(x) = ((K + sin x) ^ 2 + cos x) / 2` for `ex1Drift K`. -/
def ex1Gamma2 (K x : ℝ) : ℝ := ((K + Real.sin x) ^ 2 + Real.cos x) / 2

/-- Function-level unfolding of `ex1Drift`. -/
theorem ex1Drift_def (K : ℝ) : ex1Drift K = fun x ↦ K + Real.sin x := rfl
/-- Function-level unfolding of `ex1Threshold`. -/
theorem ex1Threshold_def (a b : ℝ) : ex1Threshold a b = fun t ↦ a * t + b := rfl
/-- Function-level unfolding of `ex1Gamma1`. -/
theorem ex1Gamma1_def (K a b : ℝ) :
    ex1Gamma1 K a b = fun t ↦ -a * (K + Real.sin (a * t + b)) := rfl
/-- Function-level unfolding of `ex1Gamma2`. -/
theorem ex1Gamma2_def (K : ℝ) :
    ex1Gamma2 K = fun x ↦ ((K + Real.sin x) ^ 2 + Real.cos x) / 2 := rfl

@[simp, grind =] theorem ex1Drift_apply (K x : ℝ) : ex1Drift K x = K + Real.sin x := rfl
@[simp, grind =] theorem ex1Threshold_apply (a b t : ℝ) : ex1Threshold a b t = a * t + b := rfl
@[simp, grind =]
theorem ex1Gamma1_apply (K a b t : ℝ) : ex1Gamma1 K a b t = -a * (K + Real.sin (a * t + b)) := rfl
@[simp, grind =]
theorem ex1Gamma2_apply (K x : ℝ) : ex1Gamma2 K x = ((K + Real.sin x) ^ 2 + Real.cos x) / 2 := rfl

/-- The sinusoidal drift `ex1Drift K` is $C^1$ on `ℝ`. -/
theorem contDiff_ex1Drift (K : ℝ) : ContDiff ℝ 1 (ex1Drift K) :=
  contDiff_const.add Real.contDiff_sin
/-- The linear threshold `ex1Threshold a b` is $C^1$ on `ℝ`. -/
theorem contDiff_ex1Threshold (a b : ℝ) : ContDiff ℝ 1 (ex1Threshold a b) :=
  (contDiff_const.mul contDiff_id).add contDiff_const
/-- `ex1Gamma1` matches the Girsanov boundary rate `-(ex1Drift K (ex1Threshold a b t) * β'(t))`. -/
theorem ex1Gamma1_eq_neg_mul_deriv (K a b t : ℝ) :
    ex1Gamma1 K a b t = -(ex1Drift K (ex1Threshold a b t) * deriv (ex1Threshold a b) t) := by
  have hderiv : HasDerivAt (ex1Threshold a b) a t :=
    (((hasDerivAt_id t).const_mul a).add_const b).congr_deriv (mul_one a)
  rw [hderiv.deriv, ex1Gamma1_apply, ex1Drift_apply, ex1Threshold_apply]; ring
/-- Identification of `ex1Gamma1 K a b` with `gamma1 (ex1Drift K) (ex1Threshold a b)`. -/
theorem ex1Gamma1_eq_gamma1 (K a b : ℝ) :
    ex1Gamma1 K a b = gamma1 (ex1Drift K) (ex1Threshold a b) := by
  ext t; rw [gamma1_apply, ex1Gamma1_eq_neg_mul_deriv]
/-- `ex1Gamma2` matches the Girsanov spatial potential `(α'(x) + α(x) ^ 2) / 2`. -/
theorem ex1Gamma2_eq_deriv_add_sq_div_two (K x : ℝ) :
    ex1Gamma2 K x = (deriv (ex1Drift K) x + (ex1Drift K x) ^ 2) / 2 := by
  have hderiv : HasDerivAt (ex1Drift K) (Real.cos x) x := (Real.hasDerivAt_sin x).const_add K
  rw [hderiv.deriv, ex1Gamma2_apply, ex1Drift_apply]; ring
/-- Identification of `ex1Gamma2 K` with `gamma2 (ex1Drift K)`. -/
theorem ex1Gamma2_eq_gamma2 (K : ℝ) : ex1Gamma2 K = gamma2 (ex1Drift K) := by
  ext x; rw [gamma2_apply, ex1Gamma2_eq_deriv_add_sq_div_two]
/-- Nonnegativity of `ex1Gamma1` under `(a ≤ 0 ∧ 1 ≤ K) ∨ (0 ≤ a ∧ K ≤ -1)`. -/
theorem ex1Gamma1_nonneg {K a : ℝ} (h : (a ≤ 0 ∧ 1 ≤ K) ∨ (0 ≤ a ∧ K ≤ -1)) (b t : ℝ) :
    0 ≤ ex1Gamma1 K a b t := by
  rw [ex1Gamma1_apply]
  rcases h with ⟨ha, hK⟩ | ⟨ha, hK⟩ <;>
    nlinarith [Real.neg_one_le_sin (a * t + b), Real.sin_le_one (a * t + b)]

private lemma eight_fifths_sub_pow_four_ge_one_sub_sq (u : ℝ) :
    1 - u ^ 2 ≤ ((8 / 5 : ℝ) - u) ^ 4 := by
  let v : ℝ := u - 17 / 20
  have hid : ((8 / 5 : ℝ) - u) ^ 4 - (1 - u ^ 2) =
      (v ^ 2 - (3 / 2 : ℝ) * v) ^ 2 + 2 * v ^ 2 + (1 / 8 : ℝ) * (v + 1 / 20) ^ 2 + 247 / 6400 := by
    dsimp [v]; ring
  nlinarith [sq_nonneg (v ^ 2 - (3 / 2 : ℝ) * v), sq_nonneg v, sq_nonneg (v + 1 / 20)]

/-- Nonnegativity of `ex1Gamma2 K x` for all `x : ℝ` whenever `K ≤ -(8 / 5)` or `8 / 5 ≤ K`. -/
theorem ex1Gamma2_nonneg {K : ℝ} (hK : K ≤ -(8 / 5 : ℝ) ∨ (8 / 5 : ℝ) ≤ K) (x : ℝ) :
    0 ≤ ex1Gamma2 K x := by
  rw [ex1Gamma2_apply]; refine div_nonneg ?_ zero_le_two
  by_cases hc : 0 ≤ Real.cos x
  · linarith [sq_nonneg (K + Real.sin x)]
  · push Not at hc
    have hpow4 : (-Real.cos x) ^ 2 ≤ ((K + Real.sin x) ^ 2) ^ 2 := by
      rw [show (-Real.cos x) ^ 2 = 1 - (Real.sin x) ^ 2 by linarith [Real.sin_sq_add_cos_sq x],
        ← pow_mul]
      rcases hK with hK | hK
      · calc 1 - (Real.sin x) ^ 2 ≤ ((8 / 5 : ℝ) - Real.sin x) ^ 4 :=
              eight_fifths_sub_pow_four_ge_one_sub_sq (Real.sin x)
          _ ≤ (-(K + Real.sin x)) ^ 4 := pow_le_pow_left₀ (by linarith [Real.sin_le_one x])
              (by linarith) 4
          _ = (K + Real.sin x) ^ 4 := by ring
      · calc 1 - (Real.sin x) ^ 2 = 1 - (-Real.sin x) ^ 2 := by ring
          _ ≤ ((8 / 5 : ℝ) - (-Real.sin x)) ^ 4 :=
              eight_fifths_sub_pow_four_ge_one_sub_sq (-Real.sin x)
          _ ≤ (K + Real.sin x) ^ 4 := pow_le_pow_left₀ (by linarith [Real.neg_one_le_sin x])
              (by linarith) 4
    nlinarith [sq_nonneg ((K + Real.sin x) ^ 2 - (-Real.cos x))]

/-- Upper bound `ex1Gamma1 K a b t ≤ -a * (K - 1)` when `0 ≤ a`. -/
theorem ex1Gamma1_le_of_nonneg (K : ℝ) {a : ℝ} (ha : 0 ≤ a) (b t : ℝ) :
    ex1Gamma1 K a b t ≤ -a * (K - 1) := by
  rw [ex1Gamma1_apply]; nlinarith [Real.neg_one_le_sin (a * t + b)]

/-- Upper bound `ex1Gamma1 K a b t ≤ -a * (K + 1)` when `a ≤ 0`. -/
theorem ex1Gamma1_le_of_nonpos (K : ℝ) {a : ℝ} (ha : a ≤ 0) (b t : ℝ) :
    ex1Gamma1 K a b t ≤ -a * (K + 1) := by
  rw [ex1Gamma1_apply]; nlinarith [Real.sin_le_one (a * t + b)]

private lemma image_ex1Gamma1_zero (K b : ℝ) : ex1Gamma1 K 0 b '' Ici 0 = {0} := by
  ext y; simp only [mem_image, mem_Ici, ex1Gamma1_apply, neg_zero, zero_mul, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, le_rfl, hy.symm⟩⟩

/-- Exact supremum `sSup (ex1Gamma1 K a b '' Ici 0) = -a * (K - 1)` for `0 ≤ a`. -/
theorem sSup_ex1Gamma1_Ici_of_nonneg (K : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    sSup (ex1Gamma1 K a b '' Ici 0) = -a * (K - 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [image_ex1Gamma1_zero, csSup_singleton]; ring
  · have hle : ∀ y ∈ ex1Gamma1 K a b '' Ici 0, y ≤ -a * (K - 1) := by
      rintro _ ⟨t, -, rfl⟩; exact ex1Gamma1_le_of_nonneg K ha.le b t
    refine le_antisymm (csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _) hle) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - 3 * Real.pi / 2) / (2 * Real.pi))
    let t : ℝ := (2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2 - b) / a
    have ht_nonneg : 0 ≤ t :=
      div_nonneg (by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hn]) ha.le
    have hsin : Real.sin (a * t + b) = -1 := by
      rw [show a * t + b = Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi) by
        dsimp [t]; field_simp [ha.ne']; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    exact (show ex1Gamma1 K a b t = -a * (K - 1) by rw [ex1Gamma1_apply, hsin]; ring) ▸
      le_csSup ⟨-a * (K - 1), hle⟩ ⟨t, ht_nonneg, rfl⟩

/-- Exact supremum `sSup (ex1Gamma1 K a b '' Ici 0) = -a * (K + 1)` for `a ≤ 0`. -/
theorem sSup_ex1Gamma1_Ici_of_nonpos (K : ℝ) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    sSup (ex1Gamma1 K a b '' Ici 0) = -a * (K + 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [image_ex1Gamma1_zero, csSup_singleton]; ring
  · have hle : ∀ y ∈ ex1Gamma1 K a b '' Ici 0, y ≤ -a * (K + 1) := by
      rintro _ ⟨t, -, rfl⟩; exact ex1Gamma1_le_of_nonpos K ha.le b t
    refine le_antisymm (csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _) hle) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((Real.pi / 2 - b) / (2 * Real.pi))
    let t : ℝ := (Real.pi / 2 - (n : ℝ) * (2 * Real.pi) - b) / a
    have ht_nonneg : 0 ≤ t := div_nonneg_of_nonpos
      (by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hn]) ha.le
    have hsin : Real.sin (a * t + b) = 1 := by
      rw [show a * t + b = Real.pi / 2 - (n : ℝ) * (2 * Real.pi) by
        dsimp [t]; field_simp [ha.ne]; ring,
        Real.sin_sub_nat_mul_two_pi, Real.sin_pi_div_two]
    exact (show ex1Gamma1 K a b t = -a * (K + 1) by rw [ex1Gamma1_apply, hsin]) ▸
      le_csSup ⟨-a * (K + 1), hle⟩ ⟨t, ht_nonneg, rfl⟩

/-- Upper bound `ex1Gamma2 K x ≤ ((K + 1) ^ 2 + 1) / 2` for `0 ≤ K`. -/
theorem ex1Gamma2_le_of_nonneg {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    ex1Gamma2 K x ≤ ((K + 1) ^ 2 + 1) / 2 := by
  rw [ex1Gamma2_apply]; nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.cos_le_one x]
/-- Upper bound `ex1Gamma2 K x ≤ ((K - 1) ^ 2 + 1) / 2` for `K ≤ 0`. -/
theorem ex1Gamma2_le_of_nonpos {K : ℝ} (hK : K ≤ 0) (x : ℝ) :
    ex1Gamma2 K x ≤ ((K - 1) ^ 2 + 1) / 2 := by
  rw [ex1Gamma2_apply]; nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x, Real.cos_le_one x]
/-- **Strict gap below `((K + 1) ^ 2 + 1) / 2` for `0 ≤ K`**:
`sSup (range (ex1Gamma2 K)) < ((K + 1) ^ 2 + 1) / 2`. -/
theorem sSup_range_ex1Gamma2_lt_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    sSup (Set.range (ex1Gamma2 K)) < ((K + 1) ^ 2 + 1) / 2 := by
  have hsup : sSup (Set.range (ex1Gamma2 K)) ≤ ((K + 1) ^ 2 + 1) / 2 - 3 / 8 :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩; rw [ex1Gamma2_apply]
      nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, sq_nonneg (Real.cos x - 1 / 2)])
  linarith
/-- **Strict gap below `((K - 1) ^ 2 + 1) / 2` for `K ≤ 0`**:
`sSup (range (ex1Gamma2 K)) < ((K - 1) ^ 2 + 1) / 2`. -/
theorem sSup_range_ex1Gamma2_lt_of_nonpos {K : ℝ} (hK : K ≤ 0) :
    sSup (Set.range (ex1Gamma2 K)) < ((K - 1) ^ 2 + 1) / 2 := by
  have hsup : sSup (Set.range (ex1Gamma2 K)) ≤ ((K - 1) ^ 2 + 1) / 2 - 3 / 8 :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨x, rfl⟩; rw [ex1Gamma2_apply]
      nlinarith [Real.sin_sq_add_cos_sq x, Real.neg_one_le_sin x, sq_nonneg (Real.cos x - 1 / 2)])
  linarith
/-- One-step Euler–Maruyama update for unit diffusion and drift `ex1Drift K`. -/
theorem ex1EulerMaruyamaStep_eq (K x dt dw : ℝ) :
    eulerMaruyamaStep (ex1Drift K) (fun _ ↦ 1) x dt dw = x + (K + Real.sin x) * dt + dw := by
  simp [eulerMaruyamaStep_apply]
/-- Adaptedness (`StronglyMeasurable[ℱ (τ n)]`) of the `ex1Drift K` Euler–Maruyama grid. -/
theorem stronglyMeasurable_ex1EulerMaruyamaGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0} {N n : ℕ} {ξ : Ω → ℝ}
    (K : ℝ) (hτ : MonotoneOn τ (Set.Iic N)) (hW : Adapted ℱ W)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n ≤ N) :
    StronglyMeasurable[ℱ (τ n)] (eulerMaruyamaGrid (ex1Drift K) (fun _ ↦ 1) τ W ξ n) :=
  stronglyMeasurable_eulerMaruyamaGrid (contDiff_ex1Drift K).continuous.measurable
    measurable_const hτ hW hξ hn
end Example1DefinitionsAndBounds

end Papers.arxiv_2412_13060

end
