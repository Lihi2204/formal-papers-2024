module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AnalyticContinuation
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_11546.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered
import Papers.arxiv_2410_11546.Preliminaries
import Papers.arxiv_2410_11546.RLKernel

/-!
# Deterministic Hypergeometric TAMSD Integral and Asymptotics (`arXiv:2410.11546`)

Deterministic Gauss hypergeometric representations, closed-form TAMSD integral, two-variable
short-time and long-time ratio filters, third-order Taylor and hypergeometric remainder bounds,
and continuous Cesàro limit bridges for Section III and Appendix A of Woszczek, Wyłomańska, and
Chechkin (`arXiv:2410.11546v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `rlCovFormula`, `rlIncrementVarFormula`, `rlTamsdFormula`,
  `integral_rlIncrementVarFormula_eq_rlTamsdFormula`: deterministic hypergeometric formulas,
  `H = 1 / 2` specializations, kernel $L^2$ bridges, and closed-form TAMSD integral.
* `rlCovShortAsymptotic`, `rlCovLongAsymptotic`, `fbmCovShortAsymptotic`, `fbmCovLongAsymptotic`,
  `shortRatioFilter`, `longRatioFilter`: comparison scales, `NeBot` ratio filters, and eventual
  strict positivity.
* `isBigO_one_add_rpow_two_mul_sub_quadratic`, `isBigO_rlCovFormula_unit_sub_shortAsymptotic`,
  `isEquivalent_rlCovFormula_short`, `isEquivalent_fbmCov_short`, `isEquivalent_fbmCov_long`,
  `isEquivalent_rlIncrementVarFormula_short`, `tendsto_inv_mul_intervalIntegral_atTop`,
  `isEquivalent_rlCov_long_of_tendsto`, `isEquivalent_rlTamsd_long_of_tendsto`: remainder bounds,
  asymptotic equivalences, and Cesàro long-time bridges (`main.tex:210-328, 727-837`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Deterministic Hypergeometric Formulas and Closed-Form TAMSD Integral -/

/-- Deterministic Gauss hypergeometric formula for the RL FBM autocovariance at `(t, τ)`. -/
noncomputable def rlCovFormula (H t τ : ℝ) : ℝ :=
  2 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) / (H + 1 / 2) *
    Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ))
theorem rlCovFormula_def : rlCovFormula = fun H t τ ↦
    2 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) / (H + 1 / 2) *
      Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ)) := by rfl
@[simp] theorem rlCovFormula_apply (H t τ : ℝ) : rlCovFormula H t τ =
    2 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) / (H + 1 / 2) *
      Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ)) := by rfl

/-- Deterministic Gauss hypergeometric formula for the RL FBM increment second moment. -/
noncomputable def rlIncrementVarFormula (H t τ : ℝ) : ℝ :=
  (t + τ) ^ (2 * H) + t ^ (2 * H) - 4 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) /
    (H + 1 / 2) * Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ))
theorem rlIncrementVarFormula_def : rlIncrementVarFormula = fun H t τ ↦
    (t + τ) ^ (2 * H) + t ^ (2 * H) - 4 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) /
      (H + 1 / 2) * Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ)) := by rfl
@[simp] theorem rlIncrementVarFormula_apply (H t τ : ℝ) : rlIncrementVarFormula H t τ =
    (t + τ) ^ (2 * H) + t ^ (2 * H) - 4 * H * (t + τ) ^ (H - 1 / 2) * t ^ (H + 1 / 2) /
      (H + 1 / 2) * Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) (t / (t + τ)) := by rfl

/-- Deterministic closed-form expression for the expected TAMSD of RL FBM on `[0, T - τ]`. -/
noncomputable def rlTamsdFormula (H T τ : ℝ) : ℝ :=
  1 / (2 * H + 1) * ((T ^ (2 * H + 1) - τ ^ (2 * H + 1)) / (T - τ)) +
    1 / (2 * H + 1) * (T - τ) ^ (2 * H) -
    4 * H / ((H + 1 / 2) * (H + 3 / 2)) * ((T - τ) ^ (H + 1 / 2) / τ ^ (1 / 2 - H)) *
      Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (5 / 2 + H) ((τ - T) / τ)
theorem rlTamsdFormula_def : rlTamsdFormula = fun H T τ ↦
    1 / (2 * H + 1) * ((T ^ (2 * H + 1) - τ ^ (2 * H + 1)) / (T - τ)) +
      1 / (2 * H + 1) * (T - τ) ^ (2 * H) -
      4 * H / ((H + 1 / 2) * (H + 3 / 2)) * ((T - τ) ^ (H + 1 / 2) / τ ^ (1 / 2 - H)) *
        Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (5 / 2 + H) ((τ - T) / τ) := by rfl
@[simp] theorem rlTamsdFormula_apply (H T τ : ℝ) : rlTamsdFormula H T τ =
    1 / (2 * H + 1) * ((T ^ (2 * H + 1) - τ ^ (2 * H + 1)) / (T - τ)) +
      1 / (2 * H + 1) * (T - τ) ^ (2 * H) -
      4 * H / ((H + 1 / 2) * (H + 3 / 2)) * ((T - τ) ^ (H + 1 / 2) / τ ^ (1 / 2 - H)) *
        Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (5 / 2 + H) ((τ - T) / τ) := by rfl

/-- Decomposition of `rlIncrementVarFormula` into marginal variances minus `2 * rlCovFormula`. -/
theorem rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula (H t τ : ℝ) :
    rlIncrementVarFormula H t τ = (t + τ) ^ (2 * H) + t ^ (2 * H) - 2 * rlCovFormula H t τ := by
  simp only [rlIncrementVarFormula_apply, rlCovFormula_apply]; ring

/-- Pfaff-transformed representation of `rlCovFormula H t τ` at `-(t / τ)`. -/
theorem rlCovFormula_eq_pfaff_neg {H t τ : ℝ} (hH : 0 < H) (ht : 0 ≤ t) (hτ : 0 < τ) :
    rlCovFormula H t τ = 2 * H * τ ^ (H - 1 / 2) * t ^ (H + 1 / 2) / (H + 1 / 2) *
      Real.hypergeometricAnalytic (1 / 2 - H) (1 / 2 + H) (3 / 2 + H) (-(t / τ)) := by
  have htτ : 0 < t + τ := by linarith
  have hx_div : (t / (t + τ)) / (t / (t + τ) - 1) = -(t / τ) := by
    rw [show t / (t + τ) - 1 = -τ / (t + τ) by field_simp [htτ.ne']; ring]
    field_simp [htτ.ne', hτ.ne']
  rw [rlCovFormula_apply, Real.hypergeometricAnalytic_pfaff_transform (1 / 2 - H) 1
      (fun n ↦ by positivity) ((div_lt_one htτ).mpr (by linarith)),
    show 1 - t / (t + τ) = τ / (t + τ) by field_simp [htτ.ne']; ring, hx_div,
    show (3 / 2 + H : ℝ) - 1 = 1 / 2 + H by ring, show -(1 / 2 - H) = H - 1 / 2 by ring,
    Real.div_rpow hτ.le htτ.le]
  field_simp [(Real.rpow_pos_of_pos htτ (H - 1 / 2)).ne', (show H + 1 / 2 ≠ 0 by positivity)]

/-- Equivalence between `rlIncrementVarFormula H t τ` and `rlIncrementIntegral t τ H`. -/
theorem rlIncrementVarFormula_eq_incrementIntegral {H t τ : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (hτ : 0 < τ) : rlIncrementVarFormula H t τ =
      2 * H * τ ^ (2 * H) * (rlIncrementIntegral t τ H + 1 / (2 * H)) := by
  let t₀ : ℝ≥0 := Real.toNNReal t; let τ₀ : ℝ≥0 := Real.toNNReal τ
  have hτ₀_pos : 0 < (τ₀ : ℝ) := (Real.coe_toNNReal τ hτ.le) ▸ hτ
  have hm_add := memLp_rlFbmKernel hH (t₀ + τ₀); have hm_t := memLp_rlFbmKernel hH t₀
  have hi_add := (memLp_two_iff_integrable_sq hm_add.aestronglyMeasurable).mp hm_add
  have hi_t := (memLp_two_iff_integrable_sq hm_t.aestronglyMeasurable).mp hm_t
  have hm_sub : MemLp (fun s ↦ rlFbmKernel H (t₀ + τ₀) s - rlFbmKernel H t₀ s) 2
      halfLineMeasure := hm_add.sub hm_t
  have hi_sub := (memLp_two_iff_integrable_sq hm_sub.aestronglyMeasurable).mp hm_sub
  have hi_sum : Integrable (fun s ↦ (rlFbmKernel H (t₀ + τ₀) s) ^ 2 + (rlFbmKernel H t₀ s) ^ 2)
      halfLineMeasure := hi_add.add hi_t
  have hlin : 2 * ∫ s, rlFbmKernel H t₀ s * rlFbmKernel H (t₀ + τ₀) s ∂halfLineMeasure =
      (∫ s, (rlFbmKernel H (t₀ + τ₀) s) ^ 2 ∂halfLineMeasure +
        ∫ s, (rlFbmKernel H t₀ s) ^ 2 ∂halfLineMeasure) -
      ∫ s, (rlFbmKernel H (t₀ + τ₀) s - rlFbmKernel H t₀ s) ^ 2 ∂halfLineMeasure := by
    rw [← integral_const_mul, show (fun s ↦ 2 * (rlFbmKernel H t₀ s * rlFbmKernel H (t₀ + τ₀) s)) =
      fun s ↦ ((rlFbmKernel H (t₀ + τ₀) s) ^ 2 + (rlFbmKernel H t₀ s) ^ 2) -
        (rlFbmKernel H (t₀ + τ₀) s - rlFbmKernel H t₀ s) ^ 2 by ext s; ring,
      integral_sub hi_sum hi_sub, integral_add hi_add hi_t]
  rw [integral_rlFbmKernel_mul_hypergeometricAnalytic hH t₀ τ₀ hτ₀_pos,
    integral_rlFbmKernel_sq hH (t₀ + τ₀), integral_rlFbmKernel_sq hH t₀,
    integral_rlFbmKernel_sub_sq_eq_incrementIntegral hH t₀ τ₀ hτ₀_pos, NNReal.coe_add,
    Real.coe_toNNReal t ht, Real.coe_toNNReal τ hτ.le] at hlin
  rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula, rlCovFormula_apply]; linarith

/-- Equivalence between `rlCovFormula H t τ` and the increment-integral covariance formula. -/
theorem rlCovFormula_eq_incrementIntegral {H t τ : ℝ} (hH : 0 < H) (ht : 0 ≤ t) (hτ : 0 < τ) :
    rlCovFormula H t τ = (1 / 2) * (t ^ (2 * H) + (t + τ) ^ (2 * H) -
      2 * H * τ ^ (2 * H) * (rlIncrementIntegral t τ H + 1 / (2 * H))) := by
  have h := rlIncrementVarFormula_eq_incrementIntegral hH ht hτ
  rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula] at h; linarith

/-- At Hurst exponent `H = 1 / 2`, `rlCovFormula (1 / 2) t τ = t` for `0 ≤ t` and `0 < τ`. -/
theorem rlCovFormula_half {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) : rlCovFormula (1 / 2) t τ = t := by
  rw [rlCovFormula_eq_pfaff_neg (by norm_num) ht hτ, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_zero, Real.rpow_one,
    Real.hypergeometricAnalytic_zero_left]; ring

/-- At Hurst exponent `H = 1 / 2`, `rlIncrementVarFormula (1 / 2) t τ = τ` (`0 ≤ t`, `0 < τ`). -/
theorem rlIncrementVarFormula_half {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) :
    rlIncrementVarFormula (1 / 2) t τ = τ := by
  rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula, rlCovFormula_half ht hτ,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring

private lemma intervalIntegrable_rlCovFormula {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) {b : ℝ}
    (hb : 0 ≤ b) : IntervalIntegrable (fun t : ℝ ↦ rlCovFormula H t τ) volume 0 b := by
  have hc32 : ∀ n : ℕ, (3 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hp : ContinuousOn (fun t : ℝ ↦ t ^ (H + 1 / 2)) (Set.Icc 0 b) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
  have hhg : ContinuousOn
      (fun t : ℝ ↦ Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (3 / 2 + H) (-(t / τ)))
      (Set.Icc 0 b) :=
    (Real.continuousOn_hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) hc32).comp
      ((continuous_id.div_const τ).neg.continuousOn) fun t ht ↦
        show -(t / τ) < 1 by linarith [div_nonneg ht.1 hτ.le]
  have hc_mul : ContinuousOn (fun t : ℝ ↦ (2 * H * τ ^ (H - 1 / 2) / (H + 1 / 2)) *
      t ^ (H + 1 / 2) *
      Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (3 / 2 + H) (-(t / τ)))
      (Set.Icc 0 b) := (continuousOn_const.mul hp).mul hhg
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hb]
  exact hc_mul.congr fun t ht ↦ by
    rw [rlCovFormula_eq_pfaff_neg hH ht.1 hτ,
      Real.hypergeometricAnalytic_symm (1 / 2 - H) (1 / 2 + H) hc32
        (by linarith [div_nonneg ht.1 hτ.le])]; ring

/-- Closed-form integration of `rlIncrementVarFormula H t τ` over `[0, T - τ]` (`0 < H`, `0 < τ`,
`τ < T`), proving
`(1 / (T - τ)) * ∫ t in 0..(T - τ), rlIncrementVarFormula H t τ = rlTamsdFormula H T τ`. -/
theorem integral_rlIncrementVarFormula_eq_rlTamsdFormula {H T τ : ℝ} (hH0 : 0 < H)
    (hτ : 0 < τ) (hτT : τ < T) :
    (1 / (T - τ)) * (∫ t in (0 : ℝ)..(T - τ), rlIncrementVarFormula H t τ) =
      rlTamsdFormula H T τ := by
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t + τ) ^ (2 * H)) volume 0 (T - τ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hsub_pos.le]
    exact ((continuous_id.add continuous_const).rpow_const
      fun _ ↦ Or.inr (by positivity)).continuousOn
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * H)) volume 0 (T - τ) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_cov := intervalIntegrable_rlCovFormula hH0 hτ hsub_pos.le
  have hsplit : ∫ t in (0 : ℝ)..(T - τ), rlIncrementVarFormula H t τ =
      (T ^ (2 * H + 1) - τ ^ (2 * H + 1)) / (2 * H + 1) + (T - τ) ^ (2 * H + 1) / (2 * H + 1) -
        2 * ∫ t in (0 : ℝ)..(T - τ), rlCovFormula H t τ := by
    simp_rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula]
    rw [intervalIntegral.integral_sub (hint1.add hint2) (hint_cov.const_mul 2),
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (2 * H)) τ, zero_add,
      sub_add_cancel, integral_rpow (Or.inl (by linarith : -1 < 2 * H)),
      integral_rpow (Or.inl (by linarith : -1 < 2 * H)),
      Real.zero_rpow (by positivity : 2 * H + 1 ≠ 0), sub_zero]
  let prim : ℝ → ℝ := fun t ↦ 2 * H * τ ^ (2 * H + 1) / ((H + 1 / 2) * (H + 3 / 2)) *
    ((t / τ) ^ (3 / 2 + H) *
      Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (5 / 2 + H) (-(t / τ)))
  have hc32 : ∀ n : ℕ, (3 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hc52 : ∀ n : ℕ, (5 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hprim_cont : ContinuousOn prim (Set.Icc 0 (T - τ)) := continuousOn_const.mul
    ((((continuous_id.div_const τ).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn).mul
      ((Real.continuousOn_hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) hc52).comp
        ((continuous_id.div_const τ).neg.continuousOn) fun t ht ↦
          show -(t / τ) < 1 by linarith [div_nonneg ht.1 hτ.le]))
  have hprim_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (T - τ), HasDerivAt prim (rlCovFormula H t τ) t := by
    intro t ht
    have hu : 0 < t / τ := div_pos ht.1 hτ
    have hd_in := Real.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg
      (1 / 2 + H) (1 / 2 - H) (c := 3 / 2 + H) (u := t / τ) (by positivity) hu
    rw [show (3 / 2 + H : ℝ) + 1 = 5 / 2 + H by ring,
      show (3 / 2 + H : ℝ) - 1 = H + 1 / 2 by ring] at hd_in
    have hd_comp : HasDerivAt (fun s : ℝ ↦ (s / τ) ^ (3 / 2 + H) *
        Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (5 / 2 + H) (-(s / τ)))
      ((3 / 2 + H) * (t / τ) ^ (H + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 + H) (1 / 2 - H) (3 / 2 + H) (-(t / τ)) * (1 / τ))
      t := by
      simpa only [Function.comp_def, id_eq, one_div] using
        hd_in.comp t ((hasDerivAt_id t).div_const τ)
    refine (hd_comp.const_mul
      (2 * H * τ ^ (2 * H + 1) / ((H + 1 / 2) * (H + 3 / 2)))).congr_deriv ?_
    rw [rlCovFormula_eq_pfaff_neg hH0 ht.1.le hτ,
      Real.hypergeometricAnalytic_symm (1 / 2 - H) (1 / 2 + H) hc32 (by linarith [hu]),
      Real.div_rpow ht.1.le hτ.le,
      show τ ^ (2 * H + 1) = τ ^ (H - 1 / 2) * τ ^ (H + 1 / 2) * τ by
        rw [← Real.rpow_add hτ, show (H - 1 / 2) + (H + 1 / 2) = 2 * H by ring,
          show (2 * H + 1 : ℝ) = 2 * H + (1 : ℝ) by ring, Real.rpow_add hτ, Real.rpow_one],
      show (3 / 2 + H : ℝ) = H + 3 / 2 by ring]
    field_simp [(show H + 1 / 2 ≠ 0 by positivity), (show H + 3 / 2 ≠ 0 by positivity),
      (Real.rpow_pos_of_pos hτ (H + 1 / 2)).ne', hτ.ne']
  have heval_cov : ∫ t in (0 : ℝ)..(T - τ), rlCovFormula H t τ = prim (T - τ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsub_pos.le hprim_cont
      hprim_deriv hint_cov, show prim 0 = 0 by
        dsimp [prim]; rw [zero_div, Real.zero_rpow (by positivity : (3 / 2 + H : ℝ) ≠ 0)]; ring,
      sub_zero]
  rw [hsplit, heval_cov, rlTamsdFormula_apply]; dsimp [prim]
  rw [show -((T - τ) / τ) = (τ - T) / τ by ring,
    show (T - τ) ^ (2 * H + 1) = (T - τ) ^ (2 * H) * (T - τ) by
      rw [Real.rpow_add hsub_pos, Real.rpow_one],
    show ((T - τ) / τ) ^ (3 / 2 + H) = (T - τ) ^ (H + 1 / 2) * (T - τ) / τ ^ (3 / 2 + H) by
      rw [Real.div_rpow hsub_pos.le hτ.le, show (3 / 2 + H : ℝ) = (H + 1 / 2) + 1 by ring,
        Real.rpow_add hsub_pos, Real.rpow_one],
    show τ ^ (3 / 2 + H) = τ ^ (2 * H + 1) * τ ^ (1 / 2 - H) by
      rw [← Real.rpow_add hτ]; congr 1; ring]
  field_simp [hsub_pos.ne', (show 2 * H + 1 ≠ 0 by positivity), (show H + 1 / 2 ≠ 0 by positivity),
    (show H + 3 / 2 ≠ 0 by positivity), (Real.rpow_pos_of_pos hτ (2 * H + 1)).ne',
    (Real.rpow_pos_of_pos hτ (1 / 2 - H)).ne']; ring

/-- At Hurst exponent `H = 1 / 2`, `rlTamsdFormula (1 / 2) T τ = τ` for `0 < τ` and `τ < T`. -/
theorem rlTamsdFormula_half {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    rlTamsdFormula (1 / 2) T τ = τ := by
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  rw [← integral_rlIncrementVarFormula_eq_rlTamsdFormula (by norm_num) hτ hτT,
    intervalIntegral.integral_congr fun t ht ↦
      rlIncrementVarFormula_half ((Set.uIcc_of_le hsub_pos.le ▸ ht).1) hτ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hsub_pos.ne']

private lemma rlAsymptoticConst_pos_aux {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < rlAsymptoticConst H := by
  rw [rlAsymptoticConst_apply]
  have h1 := Real.Gamma_pos_of_pos (show 0 < H + 1 / 2 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show 0 < 1 + 2 * H by positivity)
  have h3 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH0)
    (mul_lt_of_lt_one_right Real.pi_pos hH1)
  positivity

/-! ### 2. Asymptotic Comparison Scales, Ratio Filters, and Eventual Positivity -/

/-- Three-term short-time (`t / τ → 0⁺`) asymptotic scale for the RL FBM autocovariance. -/
noncomputable def rlCovShortAsymptotic (H t τ : ℝ) : ℝ :=
  τ ^ (2 * H) * (t / τ) ^ (H + 1 / 2) *
    (2 * H / (1 / 2 + H) - 2 * H * (1 / 2 - H) / (3 / 2 + H) * (t / τ) +
      H * (1 / 2 - H) * (3 / 2 - H) / (5 / 2 + H) * (t / τ) ^ 2)
theorem rlCovShortAsymptotic_def : rlCovShortAsymptotic = fun H t τ ↦
    τ ^ (2 * H) * (t / τ) ^ (H + 1 / 2) *
      (2 * H / (1 / 2 + H) - 2 * H * (1 / 2 - H) / (3 / 2 + H) * (t / τ) +
        H * (1 / 2 - H) * (3 / 2 - H) / (5 / 2 + H) * (t / τ) ^ 2) := by rfl
@[simp] theorem rlCovShortAsymptotic_apply (H t τ : ℝ) : rlCovShortAsymptotic H t τ =
    τ ^ (2 * H) * (t / τ) ^ (H + 1 / 2) *
      (2 * H / (1 / 2 + H) - 2 * H * (1 / 2 - H) / (3 / 2 + H) * (t / τ) +
        H * (1 / 2 - H) * (3 / 2 - H) / (5 / 2 + H) * (t / τ) ^ 2) := by rfl

/-- Four-term long-time (`t / τ → +∞`) asymptotic scale for the RL FBM autocovariance. -/
noncomputable def rlCovLongAsymptotic (H t τ : ℝ) : ℝ :=
  (1 / 2) * t ^ (2 * H) *
    (2 + 2 * H * (τ / t) - rlAsymptoticConst H * (τ / t) ^ (2 * H) + H * (2 * H - 1) * (τ / t) ^ 2)
theorem rlCovLongAsymptotic_def : rlCovLongAsymptotic = fun H t τ ↦
    (1 / 2) * t ^ (2 * H) * (2 + 2 * H * (τ / t) - rlAsymptoticConst H * (τ / t) ^ (2 * H) +
      H * (2 * H - 1) * (τ / t) ^ 2) := by rfl
@[simp] theorem rlCovLongAsymptotic_apply (H t τ : ℝ) : rlCovLongAsymptotic H t τ =
    (1 / 2) * t ^ (2 * H) * (2 + 2 * H * (τ / t) - rlAsymptoticConst H * (τ / t) ^ (2 * H) +
      H * (2 * H - 1) * (τ / t) ^ 2) := by rfl

/-- Short-time (`t / τ → 0⁺`) asymptotic scale for the standard FBM autocovariance. -/
noncomputable def fbmCovShortAsymptotic (H t τ : ℝ) : ℝ :=
  (1 / 2) * τ ^ (2 * H) * (2 * H * (t / τ) + (t / τ) ^ (2 * H) + H * (2 * H - 1) * (t / τ) ^ 2)
theorem fbmCovShortAsymptotic_def : fbmCovShortAsymptotic = fun H t τ ↦
    (1 / 2) * τ ^ (2 * H) *
      (2 * H * (t / τ) + (t / τ) ^ (2 * H) + H * (2 * H - 1) * (t / τ) ^ 2) := by rfl
@[simp] theorem fbmCovShortAsymptotic_apply (H t τ : ℝ) : fbmCovShortAsymptotic H t τ =
    (1 / 2) * τ ^ (2 * H) *
      (2 * H * (t / τ) + (t / τ) ^ (2 * H) + H * (2 * H - 1) * (t / τ) ^ 2) := by rfl

/-- Long-time (`t / τ → +∞`) asymptotic scale for the standard FBM autocovariance. -/
noncomputable def fbmCovLongAsymptotic (H t τ : ℝ) : ℝ :=
  (1 / 2) * t ^ (2 * H) * (2 + 2 * H * (τ / t) - (τ / t) ^ (2 * H) + H * (2 * H - 1) * (τ / t) ^ 2)
theorem fbmCovLongAsymptotic_def : fbmCovLongAsymptotic = fun H t τ ↦
    (1 / 2) * t ^ (2 * H) *
      (2 + 2 * H * (τ / t) - (τ / t) ^ (2 * H) + H * (2 * H - 1) * (τ / t) ^ 2) := by rfl
@[simp] theorem fbmCovLongAsymptotic_apply (H t τ : ℝ) : fbmCovLongAsymptotic H t τ =
    (1 / 2) * t ^ (2 * H) *
      (2 + 2 * H * (τ / t) - (τ / t) ^ (2 * H) + H * (2 * H - 1) * (τ / t) ^ 2) := by rfl

/-- Short-time two-variable filter on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}` with `p.1 / p.2 → 0⁺`. -/
noncomputable def shortRatioFilter : Filter (ℝ × ℝ) :=
  Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) (𝓝[>] 0) ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
theorem shortRatioFilter_def : shortRatioFilter =
    Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) (𝓝[>] 0) ⊓
      𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by rfl

/-- Long-time two-variable filter on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}` with `p.1 / p.2 → +∞`. -/
noncomputable def longRatioFilter : Filter (ℝ × ℝ) :=
  Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
theorem longRatioFilter_def : longRatioFilter =
    Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) atTop ⊓
      𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by rfl

private lemma neBot_comap_ratio_inf_pos {l : Filter ℝ} [l.NeBot] (hpos : ∀ᶠ r : ℝ in l, 0 < r) :
    (Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) l ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}).NeBot := by
  have hmap_ne : (Filter.map (fun r : ℝ ↦ (r, (1 : ℝ))) l).NeBot := Filter.map_neBot
  have h1 : Tendsto (fun r : ℝ ↦ (r, (1 : ℝ))) l (Filter.comap (fun p : ℝ × ℝ ↦ p.1 / p.2) l) := by
    rw [Filter.tendsto_comap_iff, show ((fun p : ℝ × ℝ ↦ p.1 / p.2) ∘ fun r : ℝ ↦ (r, (1 : ℝ))) =
      id by ext r; simp]; exact tendsto_id
  exact Filter.neBot_of_le (le_inf h1 (Filter.tendsto_principal.mpr
    (hpos.mono fun _ hr ↦ ⟨hr, zero_lt_one⟩)))

/-- Non-vacuity (`Filter.NeBot`) of `shortRatioFilter`. -/
instance instNeBotShortRatioFilter : shortRatioFilter.NeBot :=
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  neBot_comap_ratio_inf_pos self_mem_nhdsWithin

/-- Non-vacuity (`Filter.NeBot`) of `longRatioFilter`. -/
instance instNeBotLongRatioFilter : longRatioFilter.NeBot :=
  neBot_comap_ratio_inf_pos (eventually_gt_atTop (0 : ℝ))

/-- Both coordinates are eventually strictly positive along `shortRatioFilter`. -/
theorem eventually_pos_shortRatioFilter : ∀ᶠ p : ℝ × ℝ in shortRatioFilter, 0 < p.1 ∧ 0 < p.2 :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- The ratio `p.1 / p.2` tends to `𝓝[>] 0` along `shortRatioFilter`. -/
theorem tendsto_ratio_shortRatioFilter :
    Tendsto (fun p : ℝ × ℝ ↦ p.1 / p.2) shortRatioFilter (𝓝[>] 0) :=
  tendsto_comap.mono_left inf_le_left

/-- Both coordinates are eventually strictly positive along `longRatioFilter`. -/
theorem eventually_pos_longRatioFilter : ∀ᶠ p : ℝ × ℝ in longRatioFilter, 0 < p.1 ∧ 0 < p.2 :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- The ratio `p.1 / p.2` tends to `atTop` along `longRatioFilter`. -/
theorem tendsto_ratio_longRatioFilter :
    Tendsto (fun p : ℝ × ℝ ↦ p.1 / p.2) longRatioFilter atTop :=
  tendsto_comap.mono_left inf_le_left

/-- The reciprocal ratio `p.2 / p.1` tends to `𝓝[>] 0` along `longRatioFilter`. -/
theorem tendsto_inv_ratio_longRatioFilter :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / p.1) longRatioFilter (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(tendsto_inv_atTop_zero.comp tendsto_ratio_longRatioFilter).congr' ?_, ?_⟩
  · filter_upwards [eventually_pos_longRatioFilter] with p _; simp [inv_div]
  · filter_upwards [eventually_pos_longRatioFilter] with p hp; exact div_pos hp.2 hp.1

private lemma tendsto_longBracket {H : ℝ} (hH0 : 0 < H) (c : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
      2 + 2 * H * (p.2 / p.1) - c * (p.2 / p.1) ^ (2 * H) + H * (2 * H - 1) * (p.2 / p.1) ^ 2)
      longRatioFilter (𝓝 2) := by
  let φ : ℝ → ℝ := fun y ↦ 2 + 2 * H * y - c * y ^ (2 * H) + H * (2 * H - 1) * y ^ 2
  have hcont : Continuous φ :=
    (((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))).add
        (continuous_const.mul (continuous_pow 2)))
  have hφ0 : φ 0 = 2 := by dsimp [φ]; rw [Real.zero_rpow (by positivity : 2 * H ≠ 0)]; ring
  simpa only [Function.comp_def, hφ0] using (hcont.tendsto 0).comp
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_inv_ratio_longRatioFilter)

private lemma fbmShortBracket_ge_linear_add_rpow {H x : ℝ} (hH0 : 0 < H) (hx0 : 0 < x)
    (hx1 : x < 1) :
    H * x + x ^ (2 * H) ≤ 2 * H * x + x ^ (2 * H) + H * (2 * H - 1) * x ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  linarith [show 0 < H * x * ((1 - x) + 2 * H * x) by positivity,
    show (2 * H * x + x ^ (2 * H) + H * (2 * H - 1) * x ^ 2) - (H * x + x ^ (2 * H)) =
      H * x * ((1 - x) + 2 * H * x) by ring]

/-- Eventual strict positivity of `rlCovShortAsymptotic H` along `shortRatioFilter` (`0 < H`). -/
theorem eventually_pos_rlCovShortAsymptotic {H : ℝ} (hH0 : 0 < H) :
    ∀ᶠ p : ℝ × ℝ in shortRatioFilter, 0 < rlCovShortAsymptotic H p.1 p.2 := by
  let poly : ℝ → ℝ := fun x ↦ 2 * H / (1 / 2 + H) - 2 * H * (1 / 2 - H) / (3 / 2 + H) * x +
    H * (1 / 2 - H) * (3 / 2 - H) / (5 / 2 + H) * x ^ 2
  have hpoly0 : 0 < poly 0 := by dsimp [poly]; norm_num; positivity
  have hcont : Continuous poly := by fun_prop
  filter_upwards [eventually_pos_shortRatioFilter, ((hcont.tendsto 0).comp
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter)).eventually
    (lt_mem_nhds hpoly0)] with p hp hpoly_pos
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hp.2 _)
    (Real.rpow_pos_of_pos (div_pos hp.1 hp.2) _)) hpoly_pos

/-- Eventual strict positivity of `rlCovLongAsymptotic H` along `longRatioFilter` (`0 < H`). -/
theorem eventually_pos_rlCovLongAsymptotic {H : ℝ} (hH0 : 0 < H) :
    ∀ᶠ p : ℝ × ℝ in longRatioFilter, 0 < rlCovLongAsymptotic H p.1 p.2 := by
  filter_upwards [eventually_pos_longRatioFilter,
      (tendsto_longBracket hH0 (rlAsymptoticConst H)).eventually
        (lt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with p hp hpos
  rw [rlCovLongAsymptotic_apply]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp.1 _)) hpos

/-- Eventual strict positivity of `fbmCovShortAsymptotic H` along `shortRatioFilter` (`0 < H`). -/
theorem eventually_pos_fbmCovShortAsymptotic {H : ℝ} (hH0 : 0 < H) :
    ∀ᶠ p : ℝ × ℝ in shortRatioFilter, 0 < fbmCovShortAsymptotic H p.1 p.2 := by
  filter_upwards [eventually_pos_shortRatioFilter,
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter).eventually
        (gt_mem_nhds zero_lt_one)] with p hp hlt1
  have hx0 : 0 < p.1 / p.2 := div_pos hp.1 hp.2
  rw [fbmCovShortAsymptotic_apply]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp.2 _))
    (lt_of_lt_of_le (add_pos (mul_pos hH0 hx0) (Real.rpow_pos_of_pos hx0 _))
      (fbmShortBracket_ge_linear_add_rpow hH0 hx0 hlt1))

/-- Eventual strict positivity of `fbmCovLongAsymptotic H` along `longRatioFilter` (`0 < H`). -/
theorem eventually_pos_fbmCovLongAsymptotic {H : ℝ} (hH0 : 0 < H) :
    ∀ᶠ p : ℝ × ℝ in longRatioFilter, 0 < fbmCovLongAsymptotic H p.1 p.2 := by
  filter_upwards [eventually_pos_longRatioFilter,
      (tendsto_longBracket hH0 1).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
    with p hp hpos
  rw [fbmCovLongAsymptotic_apply]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp.1 _)) (by simpa using hpos)

/-! ### 3. Taylor and Hypergeometric Remainder Bounds and Asymptotic Equivalences -/

private lemma rpow_eq_mul_div_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (r : ℝ) :
    a ^ r = b ^ r * (a / b) ^ r := by
  rw [Real.div_rpow ha hb.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb r).ne']

private lemma add_rpow_eq_mul_one_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (a + b) ^ r = b ^ r * (1 + a / b) ^ r := by
  have hdiv : 0 < a / b := div_pos ha hb
  rw [show a + b = b * (1 + a / b) by field_simp [hb.ne']; ring, Real.mul_rpow hb.le (by linarith)]

private lemma isBigO_nhdsGT_sub_quadratic {g g₁ g₂ g₃ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd₀ : ∀ x ∈ Set.Icc 0 r, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ∈ Set.Icc 0 r, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x ∈ Set.Icc 0 r, HasDerivAt g₂ (g₃ x) x)
    (hcont₃ : ContinuousOn g₃ (Set.Icc 0 r)) :
    (fun x : ℝ ↦ g x - (g 0 + g₁ 0 * x + g₂ 0 / 2 * x ^ 2)) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ 3) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₃
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hbd : ∀ y ∈ Set.Icc 0 r, ‖g₃ y‖ ≤ M := fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 0)
  rw [Asymptotics.isBigO_iff]; refine ⟨M, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr] with x hx
  have hx0 : 0 ≤ x := hx.1.le; have hxr : Set.Icc 0 x ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right hx.2
  let R₂ : ℝ → ℝ := fun y ↦ g₂ y - g₂ 0
  let R₁ : ℝ → ℝ := fun y ↦ g₁ y - (g₁ 0 + g₂ 0 * y)
  let R₀ : ℝ → ℝ := fun y ↦ g y - (g 0 + g₁ 0 * y + g₂ 0 / 2 * y ^ 2)
  have hR₂ : ∀ y ∈ Set.Icc 0 x, ‖R₂ y‖ ≤ M * x := fun y hy ↦ by
    have hsub : Set.Icc 0 y ⊆ Set.Icc 0 r := (Set.Icc_subset_Icc_right hy.2).trans hxr
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := R₂) (f' := g₃)
      (s := Set.Icc 0 y) (fun z hz ↦ ((hd₂ z (hsub hz)).sub_const (g₂ 0)).hasDerivWithinAt)
      (fun z hz ↦ hbd z (hsub hz)) (convex_Icc 0 y) (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
    rw [show R₂ 0 = 0 from sub_self _, sub_zero, sub_zero, Real.norm_of_nonneg hy.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hy.2 hM)
  have hR₁ : ∀ y ∈ Set.Icc 0 x, ‖R₁ y‖ ≤ M * x ^ 2 := fun y hy ↦ by
    have hsub : Set.Icc 0 y ⊆ Set.Icc 0 x := Set.Icc_subset_Icc_right hy.2
    have hd_R₁ : ∀ z ∈ Set.Icc 0 y, HasDerivWithinAt R₁ (R₂ z) (Set.Icc 0 y) z := fun z hz ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ g₁ 0 + g₂ 0 * u) (g₂ 0) z := by
        simpa using ((hasDerivAt_id z).const_mul (g₂ 0)).const_add (g₁ 0)
      exact ((hd₁ z (hxr (hsub hz))).sub hlin).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_R₁
      (fun z hz ↦ hR₂ z (hsub hz)) (convex_Icc 0 y) (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
    rw [show R₁ 0 = 0 by simp [R₁], sub_zero, sub_zero, Real.norm_of_nonneg hy.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hM hx0)).trans_eq (by ring))
  have hd_R₀ : ∀ z ∈ Set.Icc 0 x, HasDerivWithinAt R₀ (R₁ z) (Set.Icc 0 x) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ g 0 + g₁ 0 * u) (g₁ 0) z := by
      simpa using ((hasDerivAt_id z).const_mul (g₁ 0)).const_add (g 0)
    have h2 : HasDerivAt (fun u : ℝ ↦ g₂ 0 / 2 * u ^ 2) (g₂ 0 * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul (g₂ 0 / 2) using 1; ring
    exact ((hd₀ z (hxr hz)).sub (h1.add h2)).hasDerivWithinAt
  have hmvt₀ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_R₀ hR₁ (convex_Icc 0 x)
    (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0)
  rw [show R₀ 0 = 0 by simp [R₀], sub_zero, sub_zero, Real.norm_of_nonneg hx0] at hmvt₀
  simpa [R₀, Real.norm_eq_abs, abs_pow, abs_of_nonneg hx0] using hmvt₀.trans_eq (by ring)

/-- Right-sided third-order binomial Taylor remainder for `(1 + x) ^ (2 * H)` as `x → 0⁺`. -/
theorem isBigO_one_add_rpow_two_mul_sub_quadratic (H : ℝ) :
    (fun x : ℝ ↦ (1 + x) ^ (2 * H) - (1 + 2 * H * x + H * (2 * H - 1) * x ^ 2))
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ 3) := by
  let α : ℝ := 2 * H
  have h1x_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + x ≠ 0 := fun x hx ↦ by linarith [hx.1]
  have hd_rpow : ∀ (β x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun y : ℝ ↦ (1 + y) ^ β) (β * (1 + x) ^ (β - 1)) x := fun β x hx ↦ by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (Real.hasDerivAt_rpow_const (p := β) (Or.inl (h1x_ne x hx))).comp x
        ((hasDerivAt_id x).const_add 1)
  refine (isBigO_nhdsGT_sub_quadratic
    (g := fun x ↦ (1 + x) ^ α) (g₁ := fun x ↦ α * (1 + x) ^ (α - 1))
    (g₂ := fun x ↦ α * (α - 1) * (1 + x) ^ (α - 2))
    (g₃ := fun x ↦ α * (α - 1) * (α - 2) * (1 + x) ^ (α - 3)) zero_lt_one
    (fun x hx ↦ hd_rpow α x hx)
    (fun x hx ↦ by simpa only [mul_assoc, show α - 1 - 1 = α - 2 by ring] using
      (hd_rpow (α - 1) x hx).const_mul α)
    (fun x hx ↦ by simpa only [mul_assoc, show α - 2 - 1 = α - 3 by ring] using
      (hd_rpow (α - 2) x hx).const_mul (α * (α - 1)))
    (fun x hx ↦ (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
      continuousAt_const (Or.inl (h1x_ne x hx)))).continuousWithinAt)).congr_left fun x ↦ ?_
  dsimp [α]; simp only [add_zero, Real.one_rpow, mul_one]; ring

private lemma isBigO_hypergeometricAnalytic_neg_sub_quadratic {a b c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ Real.hypergeometricAnalytic a b c (-x) -
      (1 - a * b / c * x + a * b * (a + 1) * (b + 1) / (2 * c * (c + 1)) * x ^ 2))
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ 3) := by
  have hcn : ∀ (d : ℝ), 0 ≤ d → ∀ n : ℕ, (c + d) + (n : ℝ) ≠ 0 := fun d hd n ↦ by positivity
  let k₁ : ℝ := -(a * b / c); let k₂ : ℝ := k₁ * -((a + 1) * (b + 1) / (c + 1))
  let k₃ : ℝ := k₂ * -((a + 2) * (b + 2) / (c + 2))
  have hlt1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, -x < 1 := fun x hx ↦ by linarith [hx.1]
  refine (isBigO_nhdsGT_sub_quadratic
    (g := fun x ↦ Real.hypergeometricAnalytic a b c (-x))
    (g₁ := fun x ↦ k₁ * Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 1) (-x))
    (g₂ := fun x ↦ k₂ * Real.hypergeometricAnalytic (a + 2) (b + 2) (c + 2) (-x))
    (g₃ := fun x ↦ k₃ * Real.hypergeometricAnalytic (a + 3) (b + 3) (c + 3) (-x)) zero_lt_one
    (fun x hx ↦ ((Real.hasDerivAt_hypergeometricAnalytic a b
      (by simpa using hcn 0 le_rfl) (hlt1 x hx)).comp x (hasDerivAt_neg x)).congr_deriv
      (by dsimp [k₁]; ring))
    (fun x hx ↦ (((Real.hasDerivAt_hypergeometricAnalytic (a + 1) (b + 1) (hcn 1 zero_le_one)
      (hlt1 x hx)).comp x (hasDerivAt_neg x)).const_mul k₁).congr_deriv (by
        dsimp [k₂]; rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
          show c + 1 + 1 = c + 2 by ring]; ring))
    (fun x hx ↦ (((Real.hasDerivAt_hypergeometricAnalytic (a + 2) (b + 2) (hcn 2 (by norm_num))
      (hlt1 x hx)).comp x (hasDerivAt_neg x)).const_mul k₂).congr_deriv (by
        dsimp [k₃]; rw [show a + 2 + 1 = a + 3 by ring, show b + 2 + 1 = b + 3 by ring,
          show c + 2 + 1 = c + 3 by ring]; ring))
    (continuousOn_const.mul ((Real.continuousOn_hypergeometricAnalytic (a + 3) (b + 3)
      (hcn 3 (by norm_num))).comp continuous_neg.continuousOn fun x hx ↦
        hlt1 x hx))).congr_left fun x ↦ ?_
  dsimp [k₁, k₂]; rw [neg_zero, Real.hypergeometricAnalytic_zero, Real.hypergeometricAnalytic_zero,
    Real.hypergeometricAnalytic_zero]
  field_simp [hc.ne', (show c + 1 ≠ 0 by positivity)]; ring

/-- One-variable 3-term short-time remainder bound (`x → 0⁺`) for `rlCovFormula H x 1`. -/
theorem isBigO_rlCovFormula_unit_sub_shortAsymptotic {H : ℝ} (hH0 : 0 < H) :
    (fun x : ℝ ↦ rlCovFormula H x 1 - rlCovShortAsymptotic H x 1)
      =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (H + 7 / 2)) := by
  refine (((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (H + 1 / 2)) (𝓝[>] 0)).const_mul_left
    (2 * H / (H + 1 / 2))).mul (isBigO_hypergeometricAnalytic_neg_sub_quadratic
      (a := 1 / 2 - H) (b := 1 / 2 + H) (c := 3 / 2 + H) (by positivity))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx0 : 0 < x)
    rw [rlCovFormula_eq_pfaff_neg hH0 hx0.le zero_lt_one, rlCovShortAsymptotic_apply,
      Real.one_rpow, Real.one_rpow, div_one, show (3 / 2 + H : ℝ) + 1 = 5 / 2 + H by ring]
    field_simp [(show (1 / 2 + H : ℝ) ≠ 0 by positivity), (show (H + 1 / 2 : ℝ) ≠ 0 by positivity),
      (show (3 / 2 + H : ℝ) ≠ 0 by positivity), (show (5 / 2 + H : ℝ) ≠ 0 by positivity)]; ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx0 : 0 < x)
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0]; congr 1; push_cast; ring

/-- Two-variable 3-term short-time remainder bound along `shortRatioFilter`. -/
theorem isBigO_rlCovFormula_sub_shortAsymptotic {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ rlCovFormula H p.1 p.2 - rlCovShortAsymptotic H p.1 p.2)
      =O[shortRatioFilter] (fun p ↦ p.2 ^ (2 * H) * (p.1 / p.2) ^ (H + 7 / 2)) := by
  refine ((Asymptotics.isBigO_refl (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H)) _).mul
    ((isBigO_rlCovFormula_unit_sub_shortAsymptotic hH0).comp_tendsto
      tendsto_ratio_shortRatioFilter)).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_pos_shortRatioFilter] with p hp
  dsimp only [Function.comp_def]
  rw [rlCovFormula_eq_pfaff_neg hH0 hp.1.le hp.2,
    rlCovFormula_eq_pfaff_neg hH0 (div_pos hp.1 hp.2).le zero_lt_one,
    rlCovShortAsymptotic_apply, rlCovShortAsymptotic_apply, Real.one_rpow, Real.one_rpow, div_one,
    rpow_eq_mul_div_rpow hp.1.le hp.2 (H + 1 / 2),
    show p.2 ^ (2 * H) = p.2 ^ (H - 1 / 2) * p.2 ^ (H + 1 / 2) by
      rw [← Real.rpow_add hp.2]; congr 1; ring]; ring

/-- Short-time asymptotic equivalence of `rlCovFormula H` and `rlCovShortAsymptotic H` (`0 < H`). -/
theorem isEquivalent_rlCovFormula_short {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ rlCovFormula H p.1 p.2) ~[shortRatioFilter]
      (fun p ↦ rlCovShortAsymptotic H p.1 p.2) := by
  refine (isBigO_rlCovFormula_sub_shortAsymptotic hH0).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto']
  · let poly : ℝ → ℝ := fun x ↦ 2 * H / (1 / 2 + H) - 2 * H * (1 / 2 - H) / (3 / 2 + H) * x +
      H * (1 / 2 - H) * (3 / 2 - H) / (5 / 2 + H) * x ^ 2
    have hpoly0 : poly 0 ≠ 0 := by
      rw [show poly 0 = 2 * H / (1 / 2 + H) by dsimp [poly]; ring]
      exact div_ne_zero (by positivity) (by positivity)
    have hcont : Continuous poly := by fun_prop
    have hnum : Tendsto (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ 3) shortRatioFilter (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 3 ≠ 0)] using
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter).pow 3
    have hq := hnum.div ((hcont.tendsto 0).comp
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter)) hpoly0
    rw [zero_div] at hq; refine hq.congr' ?_
    filter_upwards [eventually_pos_shortRatioFilter] with p hp
    have hx : 0 < p.1 / p.2 := div_pos hp.1 hp.2
    rw [rlCovShortAsymptotic_apply, show (p.1 / p.2) ^ (H + 7 / 2) =
      (p.1 / p.2) ^ (H + 1 / 2) * (p.1 / p.2) ^ 3 by
        rw [← Real.rpow_natCast (p.1 / p.2) 3, ← Real.rpow_add hx]; congr 1; push_cast; ring]
    change (p.1 / p.2) ^ 3 / poly (p.1 / p.2) =
      p.2 ^ (2 * H) * ((p.1 / p.2) ^ (H + 1 / 2) * (p.1 / p.2) ^ 3) /
        (p.2 ^ (2 * H) * (p.1 / p.2) ^ (H + 1 / 2) * poly (p.1 / p.2))
    field_simp [(Real.rpow_pos_of_pos hp.2 (2 * H)).ne', (Real.rpow_pos_of_pos hx (H + 1 / 2)).ne']
  · filter_upwards [eventually_pos_rlCovShortAsymptotic hH0] with p hp h0; exact absurd h0 hp.ne'

/-- Short-time asymptotic equivalence of `ProbabilityTheory.fbmCov` with
`fbmCovShortAsymptotic H`. -/
theorem isEquivalent_fbmCov_short {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ ProbabilityTheory.fbmCov H (Real.toNNReal p.1) (Real.toNNReal (p.1 + p.2)))
      ~[shortRatioFilter] (fun p ↦ fbmCovShortAsymptotic H p.1 p.2) := by
  have hrem : (fun p : ℝ × ℝ ↦
      ProbabilityTheory.fbmCov H (Real.toNNReal p.1) (Real.toNNReal (p.1 + p.2)) -
        fbmCovShortAsymptotic H p.1 p.2)
      =O[shortRatioFilter] (fun p ↦ p.2 ^ (2 * H) * (p.1 / p.2) ^ 3) := by
    refine (((Asymptotics.isBigO_refl (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H)) _).const_mul_left
      (1 / 2)).mul ((isBigO_one_add_rpow_two_mul_sub_quadratic H).comp_tendsto
        tendsto_ratio_shortRatioFilter)).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_pos_shortRatioFilter] with p hp
    dsimp only [Function.comp_def]
    rw [ProbabilityTheory.fbmCov_apply, Real.coe_toNNReal p.1 hp.1.le,
      Real.coe_toNNReal (p.1 + p.2) (add_pos hp.1 hp.2).le, show p.1 + p.2 - p.1 = p.2 by ring,
      abs_of_pos hp.2, fbmCovShortAsymptotic_apply, rpow_eq_mul_div_rpow hp.1.le hp.2 (2 * H),
      add_rpow_eq_mul_one_add_div hp.1 hp.2 (2 * H)]; ring
  have hdom : (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H) * (p.1 / p.2))
      =O[shortRatioFilter] (fun p ↦ fbmCovShortAsymptotic H p.1 p.2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨2 / H, ?_⟩
    filter_upwards [eventually_pos_shortRatioFilter,
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter).eventually
          (gt_mem_nhds zero_lt_one), eventually_pos_fbmCovShortAsymptotic hH0] with p hp hlt1 hpos
    have hx0 : 0 < p.1 / p.2 := div_pos hp.1 hp.2
    have hτ_pos : 0 < p.2 ^ (2 * H) := Real.rpow_pos_of_pos hp.2 _
    rw [Real.norm_of_nonneg (mul_nonneg hτ_pos.le hx0.le), Real.norm_of_nonneg hpos.le,
      fbmCovShortAsymptotic_apply]
    have hlin : H * (p.1 / p.2) ≤ 2 * H * (p.1 / p.2) + (p.1 / p.2) ^ (2 * H) +
        H * (2 * H - 1) * (p.1 / p.2) ^ 2 := by
      linarith [fbmShortBracket_ge_linear_add_rpow hH0 hx0 hlt1, Real.rpow_nonneg hx0.le (2 * H)]
    calc p.2 ^ (2 * H) * (p.1 / p.2)
        = (2 / H) * ((1 / 2) * p.2 ^ (2 * H)) * (H * (p.1 / p.2)) := by field_simp [hH0.ne']
      _ ≤ (2 / H) * ((1 / 2) * p.2 ^ (2 * H)) *
            (2 * H * (p.1 / p.2) + (p.1 / p.2) ^ (2 * H) + H * (2 * H - 1) * (p.1 / p.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = _ := by ring
  have hsq : (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H) * (p.1 / p.2) ^ 3)
      =o[shortRatioFilter] (fun p ↦ p.2 ^ (2 * H) * (p.1 / p.2)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine ((by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter).pow 2 :
          Tendsto (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ 2) shortRatioFilter (𝓝 0))).congr' ?_
      filter_upwards [eventually_pos_shortRatioFilter] with p hp
      field_simp [(Real.rpow_pos_of_pos hp.2 (2 * H)).ne', (div_pos hp.1 hp.2).ne']
    · filter_upwards [eventually_pos_shortRatioFilter] with p hp h0
      exact absurd h0 (mul_pos (Real.rpow_pos_of_pos hp.2 _) (div_pos hp.1 hp.2)).ne'
  exact hrem.trans_isLittleO (hsq.trans_isBigO hdom)

/-- Long-time asymptotic equivalence of `ProbabilityTheory.fbmCov` with
`fbmCovLongAsymptotic H`. -/
theorem isEquivalent_fbmCov_long {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ ProbabilityTheory.fbmCov H (Real.toNNReal p.1) (Real.toNNReal (p.1 + p.2)))
      ~[longRatioFilter] (fun p ↦ fbmCovLongAsymptotic H p.1 p.2) := by
  have hrem : (fun p : ℝ × ℝ ↦
      ProbabilityTheory.fbmCov H (Real.toNNReal p.1) (Real.toNNReal (p.1 + p.2)) -
        fbmCovLongAsymptotic H p.1 p.2)
      =O[longRatioFilter] (fun p ↦ p.1 ^ (2 * H) * (p.2 / p.1) ^ 3) := by
    refine (((Asymptotics.isBigO_refl (fun p : ℝ × ℝ ↦ p.1 ^ (2 * H)) _).const_mul_left
      (1 / 2)).mul ((isBigO_one_add_rpow_two_mul_sub_quadratic H).comp_tendsto
        tendsto_inv_ratio_longRatioFilter)).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_pos_longRatioFilter] with p hp
    dsimp only [Function.comp_def]
    rw [ProbabilityTheory.fbmCov_apply, Real.coe_toNNReal p.1 hp.1.le,
      Real.coe_toNNReal (p.1 + p.2) (add_pos hp.1 hp.2).le, show p.1 + p.2 - p.1 = p.2 by ring,
      abs_of_pos hp.2, fbmCovLongAsymptotic_apply, rpow_eq_mul_div_rpow hp.2.le hp.1 (2 * H),
      add_comm p.1 p.2, add_rpow_eq_mul_one_add_div hp.2 hp.1 (2 * H)]; ring
  refine hrem.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hnum : Tendsto (fun p : ℝ × ℝ ↦ (p.2 / p.1) ^ 3) longRatioFilter (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 3 ≠ 0)] using
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_inv_ratio_longRatioFilter).pow 3
    have hden : Tendsto (fun p : ℝ × ℝ ↦ (1 / 2) * (2 + 2 * H * (p.2 / p.1) -
        (p.2 / p.1) ^ (2 * H) + H * (2 * H - 1) * (p.2 / p.1) ^ 2)) longRatioFilter (𝓝 1) := by
      simpa using (tendsto_longBracket hH0 1).const_mul (1 / 2 : ℝ)
    have hq := hnum.div hden one_ne_zero; rw [zero_div] at hq
    refine hq.congr' ?_; filter_upwards [eventually_pos_longRatioFilter] with p hp
    dsimp only [Pi.div_apply]; rw [fbmCovLongAsymptotic_apply]
    field_simp [(Real.rpow_pos_of_pos hp.1 (2 * H)).ne']
  · filter_upwards [eventually_pos_fbmCovLongAsymptotic hH0] with p hp h0; exact absurd h0 hp.ne'

/-- Short-time asymptotic equivalence `rlIncrementVarFormula H p.1 p.2 ~ p.2 ^ (2 * H)`. -/
theorem isEquivalent_rlIncrementVarFormula_short {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ rlIncrementVarFormula H p.1 p.2) ~[shortRatioFilter]
      (fun p ↦ p.2 ^ (2 * H)) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hc32 : ∀ n : ℕ, (3 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
    let ψ : ℝ → ℝ := fun x ↦ (1 + x) ^ (2 * H) + x ^ (2 * H) - 4 * H / (H + 1 / 2) *
      x ^ (H + 1 / 2) * Real.hypergeometricAnalytic (1 / 2 - H) (1 / 2 + H) (3 / 2 + H) (-x)
    have h1 : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ (2 * H)) 0 :=
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * H)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have h3 : ContinuousAt (fun x : ℝ ↦ 4 * H / (H + 1 / 2) * x ^ (H + 1 / 2)) 0 :=
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).continuousAt
    have h4 : ContinuousAt
        (fun x : ℝ ↦ Real.hypergeometricAnalytic (1 / 2 - H) (1 / 2 + H) (3 / 2 + H) (-x)) 0 :=
      ((Real.analyticAt_hypergeometricAnalytic (1 / 2 - H) (1 / 2 + H) hc32
        (by norm_num : -(0 : ℝ) < 1)).continuousAt).comp continuous_neg.continuousAt
    have hψ0 : ψ 0 = 1 := by
      dsimp [ψ]; rw [add_zero, Real.one_rpow, Real.zero_rpow (by positivity : 2 * H ≠ 0),
        Real.zero_rpow (by positivity : H + 1 / 2 ≠ 0), neg_zero,
        Real.hypergeometricAnalytic_zero]; ring
    have htend : Tendsto (fun p : ℝ × ℝ ↦ ψ (p.1 / p.2)) shortRatioFilter (𝓝 1) :=
      hψ0 ▸ ((h1.add h2).sub (h3.mul h4)).tendsto.comp
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_ratio_shortRatioFilter)
    refine htend.congr' ?_
    filter_upwards [eventually_pos_shortRatioFilter] with p hp
    rw [rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula,
      rlCovFormula_eq_pfaff_neg hH0 hp.1.le hp.2, add_rpow_eq_mul_one_add_div hp.1 hp.2 (2 * H),
      rpow_eq_mul_div_rpow hp.1.le hp.2 (2 * H), rpow_eq_mul_div_rpow hp.1.le hp.2 (H + 1 / 2)]
    dsimp [ψ]
    rw [show 2 * H * p.2 ^ (H - 1 / 2) * (p.2 ^ (H + 1 / 2) * (p.1 / p.2) ^ (H + 1 / 2)) =
      2 * H * p.2 ^ (2 * H) * (p.1 / p.2) ^ (H + 1 / 2) by
        rw [show p.2 ^ (2 * H) = p.2 ^ (H - 1 / 2) * p.2 ^ (H + 1 / 2) by
          rw [← Real.rpow_add hp.2]; congr 1; ring]; ring]
    field_simp [(Real.rpow_pos_of_pos hp.2 (2 * H)).ne', (show H + 1 / 2 ≠ 0 by positivity)]; ring
  · filter_upwards [eventually_pos_shortRatioFilter] with p hp
    exact (Real.rpow_pos_of_pos hp.2 _).ne'

/-- Short-time asymptotic equivalence of the increment-integral variance expression. -/
theorem isEquivalent_rlIncrementIntegral_short {H : ℝ} (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ 2 * H * p.2 ^ (2 * H) * (rlIncrementIntegral p.1 p.2 H + 1 / (2 * H)))
      ~[shortRatioFilter] (fun p ↦ p.2 ^ (2 * H)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_rlIncrementVarFormula_short hH0)
  filter_upwards [eventually_pos_shortRatioFilter] with p hp
  exact (rlIncrementVarFormula_eq_incrementIntegral hH0 hp.1.le hp.2).symm

/-! ### 4. Continuous Cesàro Average and Long-Time Covariance / TAMSD Bridges -/

/-- Continuous Cesàro mean theorem: if `g : ℝ → ℝ` is locally interval-integrable on `[0, R]` for
all `R ≥ 0` and converges to `L` at `+∞`, then `R⁻¹ * ∫ r in 0..R, g r → L` as `R → +∞`. -/
theorem tendsto_inv_mul_intervalIntegral_atTop {g : ℝ → ℝ} {L : ℝ}
    (hint : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable g volume 0 R)
    (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * ∫ r in (0 : ℝ)..R, g r) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  let I₀ : ℝ := ‖∫ r in (0 : ℝ)..M, (g r - L)‖
  refine ⟨max (M + 1) (2 * I₀ / ε + 1), fun R hR ↦ ?_⟩
  have hMR : M < R := by linarith [le_max_left (M + 1) (2 * I₀ / ε + 1)]
  have hR_pos : 0 < R := lt_of_le_of_lt hM_nn hMR
  have hR_gt_I₀ : 2 * I₀ / ε < R := by linarith [le_max_right (M + 1) (2 * I₀ / ε + 1)]
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ g r - L) volume 0 R :=
    (hint R hR_pos.le).sub intervalIntegrable_const
  have hmem_M : M ∈ Set.uIcc (0 : ℝ) R := Set.uIcc_of_le hR_pos.le ▸ ⟨hM_nn, hMR.le⟩
  have hdiff : R⁻¹ * (∫ r in (0 : ℝ)..R, g r) - L =
      R⁻¹ * ((∫ r in (0 : ℝ)..M, (g r - L)) + (∫ r in M..R, (g r - L))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hint_sub.mono_set (Set.uIcc_subset_uIcc_left hmem_M))
        (hint_sub.mono_set (Set.uIcc_subset_uIcc_right hmem_M)),
      intervalIntegral.integral_sub (hint R hR_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hR_pos.ne']
  rw [dist_eq_norm, hdiff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
  have htail_bd : ‖∫ r in M..R, (g r - L)‖ ≤ (ε / 2) * (R - M) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
      rw [Set.uIoc_of_le hMR.le] at hr
      exact dist_eq_norm (g r) L ▸ (hM₀ r (le_trans (le_max_left M₀ 0) hr.1.le)).le).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hMR)])
  have hterm1 : R⁻¹ * I₀ < ε / 2 := by
    have hmul : 2 * I₀ < R * ε := (div_lt_iff₀ hε).mp hR_gt_I₀
    simpa only [div_eq_inv_mul] using
      (show I₀ / R < ε / 2 from (div_lt_iff₀ hR_pos).mpr (by linarith))
  have hterm2 : R⁻¹ * ‖∫ r in M..R, (g r - L)‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (htail_bd.trans (mul_le_mul_of_nonneg_left (sub_le_self R hM_nn)
      (half_pos hε).le)) (inv_nonneg.mpr hR_pos.le)).trans_eq (by field_simp [hR_pos.ne'])
  calc R⁻¹ * ‖(∫ r in (0 : ℝ)..M, (g r - L)) + (∫ r in M..R, (g r - L))‖
      ≤ R⁻¹ * (I₀ + ‖∫ r in M..R, (g r - L)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hR_pos.le)
    _ = R⁻¹ * I₀ + R⁻¹ * ‖∫ r in M..R, (g r - L)‖ := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε := add_halves ε

/-- Long-time asymptotic equivalence of the RL FBM increment-integral covariance formula with
`rlCovLongAsymptotic H` along `longRatioFilter`, given the limit of `rlIncrementIntegral`. -/
theorem isEquivalent_rlCov_long_of_tendsto {H : ℝ} (hH0 : 0 < H)
    (hlim : Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H))) :
    (fun p : ℝ × ℝ ↦ (1 / 2) * (p.1 ^ (2 * H) + (p.1 + p.2) ^ (2 * H) -
      2 * H * p.2 ^ (2 * H) * (rlIncrementIntegral p.1 p.2 H + 1 / (2 * H))))
      ~[longRatioFilter] (fun p ↦ rlCovLongAsymptotic H p.1 p.2) := by
  rw [isEquivalent_iff_tendsto_one]
  · let g : ℝ → ℝ := fun r ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H))
    have hy_zero := tendsto_nhds_of_tendsto_nhdsWithin tendsto_inv_ratio_longRatioFilter
    have hc1 : ContinuousAt (fun y : ℝ ↦ (1 + y) ^ (2 * H)) 0 :=
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have h1y : Tendsto (fun p : ℝ × ℝ ↦ (1 + p.2 / p.1) ^ (2 * H)) longRatioFilter (𝓝 1) := by
      simpa only [Function.comp_def, add_zero, Real.one_rpow] using hc1.tendsto.comp hy_zero
    have hcy : ContinuousAt (fun y : ℝ ↦ y ^ (2 * H)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have hy_rpow : Tendsto (fun p : ℝ × ℝ ↦ (p.2 / p.1) ^ (2 * H)) longRatioFilter (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by positivity : 2 * H ≠ 0)] using
        hcy.tendsto.comp hy_zero
    have hg_tend : Tendsto (fun p : ℝ × ℝ ↦ g (p.1 / p.2)) longRatioFilter
        (𝓝 (rlAsymptoticConst H)) := hlim.comp tendsto_ratio_longRatioFilter
    have hnum : Tendsto (fun p : ℝ × ℝ ↦
        (1 / 2) * (1 + (1 + p.2 / p.1) ^ (2 * H) - g (p.1 / p.2) * (p.2 / p.1) ^ (2 * H)))
        longRatioFilter (𝓝 1) := by
      simpa only [mul_zero, sub_zero, show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add h1y).sub (hg_tend.mul hy_rpow)).const_mul
          (1 / 2 : ℝ)
    have hden : Tendsto (fun p : ℝ × ℝ ↦
        (1 / 2) * (2 + 2 * H * (p.2 / p.1) - rlAsymptoticConst H * (p.2 / p.1) ^ (2 * H) +
          H * (2 * H - 1) * (p.2 / p.1) ^ 2)) longRatioFilter (𝓝 1) := by
      simpa using (tendsto_longBracket hH0 (rlAsymptoticConst H)).const_mul (1 / 2 : ℝ)
    have hq := hnum.div hden one_ne_zero; rw [div_one] at hq; refine hq.congr' ?_
    filter_upwards [eventually_pos_longRatioFilter] with p hp
    dsimp only [Pi.div_apply, g]
    rw [rlCovLongAsymptotic_apply,
      show rlIncrementIntegral p.1 p.2 H = rlIncrementIntegral (p.1 / p.2) 1 H by
        rw [rlIncrementIntegral_apply, rlIncrementIntegral_apply, div_one],
      add_comm p.1 p.2, add_rpow_eq_mul_one_add_div hp.2 hp.1 (2 * H),
      rpow_eq_mul_div_rpow hp.2.le hp.1 (2 * H)]
    field_simp [(Real.rpow_pos_of_pos hp.1 (2 * H)).ne']
  · filter_upwards [eventually_pos_rlCovLongAsymptotic hH0] with p hp; exact hp.ne'

/-- Long-time asymptotic equivalence `rlCovFormula H p.1 p.2 ~ rlCovLongAsymptotic H p.1 p.2`. -/
theorem isEquivalent_rlCovFormula_long_of_tendsto {H : ℝ} (hH0 : 0 < H)
    (hlim : Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H))) :
    (fun p : ℝ × ℝ ↦ rlCovFormula H p.1 p.2) ~[longRatioFilter]
      (fun p ↦ rlCovLongAsymptotic H p.1 p.2) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_rlCov_long_of_tendsto hH0 hlim)
  filter_upwards [eventually_pos_longRatioFilter] with p hp
  exact rlCovFormula_eq_incrementIntegral hH0 hp.1.le hp.2

/-- Long-time asymptotic equivalence (`T / τ → +∞`) for the TAMSD increment-integral average
with `rlAsymptoticConst H * τ ^ (2 * H)` (`0 < H < 1`), given the limit of
`rlIncrementIntegral`. -/
theorem isEquivalent_rlTamsd_long_of_tendsto {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlim : Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H))) :
    (fun p : ℝ × ℝ ↦ (1 / (p.1 - p.2)) *
      ∫ t in (0 : ℝ)..(p.1 - p.2),
        2 * H * p.2 ^ (2 * H) * (rlIncrementIntegral t p.2 H + 1 / (2 * H)))
      ~[longRatioFilter] (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) := by
  have hc_pos : 0 < rlAsymptoticConst H := rlAsymptoticConst_pos_aux hH0 hH1
  let g : ℝ → ℝ := fun r ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H))
  have hint_g : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable g volume 0 R := fun R hR ↦ by
    have h1 : IntervalIntegrable (fun r : ℝ ↦ (r + 1) ^ (2 * H)) volume 0 R := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hR]
      exact ((continuous_id.add continuous_const).rpow_const
        fun _ ↦ Or.inr (by positivity)).continuousOn
    have h2 : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * H)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine ((h1.add h2).sub
      ((intervalIntegrable_rlCovFormula hH0 zero_lt_one hR).const_mul 2)).congr fun r hr ↦ ?_
    rw [Set.uIoc_of_le hR] at hr
    have hvar := rlIncrementVarFormula_eq_incrementIntegral hH0 hr.1.le zero_lt_one
    rw [Real.one_rpow, mul_one, rlIncrementVarFormula_eq_sub_two_mul_rlCovFormula] at hvar
    exact hvar
  have hR_atTop : Tendsto (fun p : ℝ × ℝ ↦ p.1 / p.2 - 1) longRatioFilter atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right longRatioFilter (-1 : ℝ) tendsto_ratio_longRatioFilter
  rw [isEquivalent_iff_tendsto_one]
  · have htend := ((tendsto_inv_mul_intervalIntegral_atTop hint_g hlim).comp hR_atTop).div_const
      (rlAsymptoticConst H)
    rw [div_self hc_pos.ne'] at htend; refine htend.congr' ?_
    filter_upwards [eventually_pos_longRatioFilter,
        tendsto_ratio_longRatioFilter.eventually (eventually_gt_atTop 1)] with p hp hrat1
    have hsub_pos : 0 < p.1 - p.2 := sub_pos.mpr ((one_lt_div hp.2).mp hrat1)
    dsimp only [Function.comp_def]
    have hpull : ∫ t in (0 : ℝ)..(p.1 - p.2),
        2 * H * p.2 ^ (2 * H) * (rlIncrementIntegral t p.2 H + 1 / (2 * H)) =
        p.2 ^ (2 * H) * ∫ t in (0 : ℝ)..(p.1 - p.2), g (t / p.2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g]; rw [rlIncrementIntegral_apply, rlIncrementIntegral_apply, div_one]; ring
    have hsubst := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := (p.1 - p.2) / p.2) (c := p.2) (fun u ↦ g (u / p.2)) hp.2.ne'
    rw [mul_zero, mul_div_cancel₀ _ hp.2.ne', show (fun x : ℝ ↦ g (p.2 * x / p.2)) = g by
      ext x; rw [mul_div_cancel_left₀ x hp.2.ne'], smul_eq_mul] at hsubst
    have hI_eq : ∫ t in (0 : ℝ)..(p.1 - p.2), g (t / p.2) =
        p.2 * ∫ r in (0 : ℝ)..((p.1 - p.2) / p.2), g r := by
      calc ∫ t in (0 : ℝ)..(p.1 - p.2), g (t / p.2)
          = p.2 * (p.2⁻¹ * ∫ t in (0 : ℝ)..(p.1 - p.2), g (t / p.2)) := by field_simp [hp.2.ne']
        _ = p.2 * ∫ r in (0 : ℝ)..((p.1 - p.2) / p.2), g r := by rw [← hsubst]
    rw [hpull, hI_eq, show p.1 / p.2 - 1 = (p.1 - p.2) / p.2 by field_simp [hp.2.ne']]
    field_simp [hp.2.ne', hsub_pos.ne', (Real.rpow_pos_of_pos hp.2 (2 * H)).ne', hc_pos.ne']
  · filter_upwards [eventually_pos_longRatioFilter] with p hp
    exact (mul_pos hc_pos (Real.rpow_pos_of_pos hp.2 _)).ne'

/-- Long-time asymptotic equivalence
`rlTamsdFormula H p.1 p.2 ~ rlAsymptoticConst H * p.2 ^ (2 * H)` (`0 < H < 1`). -/
theorem isEquivalent_rlTamsdFormula_long_of_tendsto {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hlim : Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H))) :
    (fun p : ℝ × ℝ ↦ rlTamsdFormula H p.1 p.2) ~[longRatioFilter]
      (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_rlTamsd_long_of_tendsto hH0 hH1 hlim)
  filter_upwards [eventually_pos_longRatioFilter,
      tendsto_ratio_longRatioFilter.eventually (eventually_gt_atTop 1)] with p hp hrat1
  have hτT : p.2 < p.1 := (one_lt_div hp.2).mp hrat1
  rw [← integral_rlIncrementVarFormula_eq_rlTamsdFormula hH0 hp.2 hτT]
  congr 1; exact intervalIntegral.integral_congr fun t ht ↦
    rlIncrementVarFormula_eq_incrementIntegral hH0
      ((Set.uIcc_of_le (sub_pos.mpr hτT).le ▸ ht).1) hp.2

end Papers.arxiv_2410_11546
