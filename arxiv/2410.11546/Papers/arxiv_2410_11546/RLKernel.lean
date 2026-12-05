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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2410_11546.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riemann–Liouville Volterra Kernel $L^2$ Identities and `[0, 1]` Bounds (`arXiv:2410.11546`)

This module establishes the integration bridge between `halfLineMeasure` on `ℝ≥0` and Lebesgue
measure on `(0, ∞)` together with the deterministic $L^2$ norm, Euler–Gauss hypergeometric inner
product, increment $L^2$ representation, and uniform `[0, 1]` Hölder increment bound for the
Riemann–Liouville fractional Brownian motion Volterra kernel `rlFbmKernel` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_11546.integral_halfLineMeasure_eq_integral_Ioi`,
  `Papers.arxiv_2410_11546.integrable_halfLineMeasure_iff`,
  `Papers.arxiv_2410_11546.memLp_halfLineMeasure_iff`: integration and $L^p$ bridges between
  `halfLineMeasure` on `ℝ≥0` and Lebesgue measure on `(0, ∞)`.
* `Papers.arxiv_2410_11546.measurable_rlFbmKernel`,
  `Papers.arxiv_2410_11546.memLp_rlFbmKernel`,
  `Papers.arxiv_2410_11546.integral_rlFbmKernel_sq`,
  `Papers.arxiv_2410_11546.integral_rlFbmKernel_mul_hypergeometricAnalytic`,
  `Papers.arxiv_2410_11546.integral_rlFbmKernel_mul`,
  `Papers.arxiv_2410_11546.integral_rlFbmKernel_sub_sq_eq_incrementIntegral`: measurability,
  $L^2$ membership, second moment, Euler–Gauss hypergeometric inner product, and increment $L^2$
  identity for `rlFbmKernel`.
* `Papers.arxiv_2410_11546.intervalIntegrable_mandelbrot_integrand`,
  `Papers.arxiv_2410_11546.rlIncrementIntegral_nonneg`,
  `Papers.arxiv_2410_11546.rlIncrementIntegral_pos_of_ne_half`,
  `Papers.arxiv_2410_11546.sq_one_add_rpow_sub_rpow_le`,
  `Papers.arxiv_2410_11546.exists_rlFbmKernel_sub_sq_le_on_unit`: integrability, positivity,
  pointwise tail decay, and uniform `[0, 1]` increment bound for `rlFbmKernel`.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Proposition III.1 (`\label{varfbmii}`, `main.tex:193-198`): `integral_rlFbmKernel_sq`.
  - Proposition III.2 (`\label{acvffbmii}`, `main.tex:210-221`): `integral_rlFbmKernel_mul`,
    `integral_rlFbmKernel_mul_hypergeometricAnalytic`.
  - Proposition III.7 (`\label{incvarfbmii}`, `main.tex:293-299`):
    `integral_rlFbmKernel_sub_sq_eq_incrementIntegral`.
  - Remark IV.1 (`main.tex:527-529`): `rlIncrementIntegral_pos_of_ne_half`.
  - Theorem IV.3 (`main.tex:531-536`): `exists_rlFbmKernel_sub_sq_le_on_unit`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Integration Bridge for `halfLineMeasure` -/

private lemma map_coe_halfLineMeasure :
    Measure.map ((↑) : ℝ≥0 → ℝ) halfLineMeasure = volume.restrict (Set.Ici (0 : ℝ)) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [halfLineMeasure_def, hemb.map_comap, NNReal.range_coe]

/-- Pushing `halfLineMeasure` forward along `(↑) : ℝ≥0 → ℝ` recovers Lebesgue measure restricted
to `(0, ∞)`. -/
theorem map_coe_halfLineMeasure_eq_restrict_Ioi :
    Measure.map ((↑) : ℝ≥0 → ℝ) halfLineMeasure = volume.restrict (Set.Ioi (0 : ℝ)) := by
  rw [map_coe_halfLineMeasure, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Lower Lebesgue integration against `halfLineMeasure` agrees with lower Lebesgue integration on
`(0, ∞)` via `Real.toNNReal`. -/
theorem lintegral_halfLineMeasure_eq_lintegral_Ioi (f : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ s, f s ∂halfLineMeasure = ∫⁻ x in Set.Ioi (0 : ℝ), f (Real.toNNReal x) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← map_coe_halfLineMeasure_eq_restrict_Ioi,
    hemb.lintegral_map (f := fun x : ℝ ↦ f (Real.toNNReal x))]
  simp [Real.toNNReal_coe]

/-- Bochner integration against `halfLineMeasure` agrees with integration over `[0, ∞)` via
`Real.toNNReal`. -/
theorem integral_halfLineMeasure_eq_integral_Ici (f : ℝ≥0 → ℝ) :
    ∫ s, f s ∂halfLineMeasure = ∫ x in Set.Ici (0 : ℝ), f (Real.toNNReal x) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← map_coe_halfLineMeasure, hemb.integral_map (fun x : ℝ ↦ f (Real.toNNReal x))]
  simp [Real.toNNReal_coe]

/-- Bochner integration against `halfLineMeasure` agrees with integration over `(0, ∞)` via
`Real.toNNReal`. -/
theorem integral_halfLineMeasure_eq_integral_Ioi (f : ℝ≥0 → ℝ) :
    ∫ s, f s ∂halfLineMeasure = ∫ x in Set.Ioi (0 : ℝ), f (Real.toNNReal x) := by
  rw [integral_halfLineMeasure_eq_integral_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm]

/-- Integrability with respect to `halfLineMeasure` is equivalent to `IntegrableOn` on `(0, ∞)` via
`Real.toNNReal`. -/
theorem integrable_halfLineMeasure_iff {f : ℝ≥0 → ℝ} :
    Integrable f halfLineMeasure ↔
      IntegrableOn (fun x : ℝ ↦ f (Real.toNNReal x)) (Set.Ioi (0 : ℝ)) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [IntegrableOn, ← map_coe_halfLineMeasure_eq_restrict_Ioi, hemb.integrable_map_iff]
  simp [Function.comp_def, Real.toNNReal_coe]

/-- `MemLp` membership with respect to `halfLineMeasure` is equivalent to `MemLp` on `(0, ∞)` via
`Real.toNNReal`. -/
theorem memLp_halfLineMeasure_iff {f : ℝ≥0 → ℝ} {p : ℝ≥0∞} :
    MemLp f p halfLineMeasure ↔
      MemLp (fun x : ℝ ↦ f (Real.toNNReal x)) p (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← map_coe_halfLineMeasure_eq_restrict_Ioi, hemb.memLp_map_measure_iff]
  simp [Function.comp_def, Real.toNNReal_coe]

/-! ### 2. Riemann–Liouville Kernel $L^2$ Identities and Uniform `[0, 1]` Bound -/

/-- Borel measurability of `rlFbmKernel H t` on `ℝ≥0`. -/
theorem measurable_rlFbmKernel (H : ℝ) (t : ℝ≥0) : Measurable (rlFbmKernel H t) := by
  rw [rlFbmKernel_def]
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  exact Measurable.ite (measurableSet_lt hcoe measurable_const)
    (measurable_const.mul ((measurable_const.sub hcoe).pow_const (H - 1 / 2)))
    measurable_const

private lemma rlFbmKernel_sq_toNNReal_eq_indicator {H : ℝ} (hH : 0 < H) (t : ℝ≥0) {x : ℝ}
    (hx : 0 < x) :
    (rlFbmKernel H t (Real.toNNReal x)) ^ 2 =
      (Set.Ioo (0 : ℝ) (t : ℝ)).indicator
        (fun y ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1)) x := by
  rw [rlFbmKernel_apply, Real.coe_toNNReal x hx.le]
  split_ifs with hxt
  · have hmem : x ∈ Set.Ioo (0 : ℝ) (t : ℝ) := ⟨hx, hxt⟩
    rw [indicator_of_mem hmem, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (((t : ℝ) - x) ^ (H - 1 / 2)) 2,
      ← Real.rpow_mul (sub_nonneg.mpr hxt.le)]
    ring_nf
  · have hnot : x ∉ Set.Ioo (0 : ℝ) (t : ℝ) := fun h ↦ hxt h.2
    rw [indicator_of_notMem hnot]
    ring

/-- For `0 < H`, the Riemann–Liouville Volterra kernel `rlFbmKernel H t` belongs to
`L^2(halfLineMeasure)` at every time `t : ℝ≥0`. -/
theorem memLp_rlFbmKernel {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    MemLp (rlFbmKernel H t) 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_rlFbmKernel H t).aestronglyMeasurable,
    integrable_halfLineMeasure_iff]
  have hint_ivl : IntervalIntegrable (fun y : ℝ ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1))
      volume 0 (t : ℝ) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (t : ℝ))
      (by linarith : -1 < 2 * H - 1)).comp_sub_left (t : ℝ)
    simpa [sub_zero, sub_self] using h1.symm.const_mul (2 * H)
  have hint_Ioo : IntegrableOn (fun y : ℝ ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1))
      (Set.Ioo (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (NNReal.coe_nonneg t)).mp hint_ivl
  have hind : IntegrableOn
      ((Set.Ioo (0 : ℝ) (t : ℝ)).indicator (fun y ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1)))
      (Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.Ioo_inter_Ioi,
      sup_eq_left.mpr (le_rfl : (0 : ℝ) ≤ 0)]
    exact hint_Ioo
  refine hind.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  exact (rlFbmKernel_sq_toNNReal_eq_indicator hH t hx).symm

/-- The squared $L^2$ norm of `rlFbmKernel H t` under `halfLineMeasure` equals `t ^ (2 * H)` for
`0 < H`. -/
theorem integral_rlFbmKernel_sq {H : ℝ} (hH : 0 < H) (t : ℝ≥0) :
    ∫ s, (rlFbmKernel H t s) ^ 2 ∂halfLineMeasure = (t : ℝ) ^ (2 * H) := by
  rw [integral_halfLineMeasure_eq_integral_Ioi]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (rlFbmKernel H t (Real.toNNReal x)) ^ 2 =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) (t : ℝ)).indicator
        (fun y ↦ 2 * H * ((t : ℝ) - y) ^ (2 * H - 1)) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      rlFbmKernel_sq_toNNReal_eq_indicator hH t hx
  rw [hcongr, setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, sup_eq_left.mpr le_rfl,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun y ↦ y ^ (2 * H - 1)) (t : ℝ), sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith : -1 < 2 * H - 1))]
  have h2H : (2 * H : ℝ) ≠ 0 := by positivity
  have h0 : (0 : ℝ) ^ (2 * H) = 0 := Real.zero_rpow h2H
  have hexp : 2 * H - 1 + 1 = 2 * H := by ring
  rw [hexp, h0, sub_zero]
  field_simp [h2H]

/-- The $L^2$ inner product of `rlFbmKernel H t` and `rlFbmKernel H (t + τ)` for `0 < H` and
`0 < τ` expressed via `Real.hypergeometricAnalytic`. -/
theorem integral_rlFbmKernel_mul_hypergeometricAnalytic {H : ℝ} (hH : 0 < H) (t τ : ℝ≥0)
    (hτ : 0 < (τ : ℝ)) :
    ∫ s, rlFbmKernel H t s * rlFbmKernel H (t + τ) s ∂halfLineMeasure =
      2 * H * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) * (t : ℝ) ^ (H + 1 / 2) / (H + 1 / 2) *
        Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H)
          ((t : ℝ) / ((t : ℝ) + (τ : ℝ))) := by
  by_cases ht0 : (t : ℝ) = 0
  · have ht_eq : t = 0 := NNReal.coe_eq_zero.mp ht0
    subst ht_eq
    have hker : ∀ s : ℝ≥0, rlFbmKernel H 0 s = 0 := fun s ↦ by
      rw [rlFbmKernel_apply, NNReal.coe_zero,
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr (NNReal.coe_nonneg s)))]
    have h0pow : (0 : ℝ) ^ (H + 1 / 2) = 0 := Real.zero_rpow (by positivity)
    have hint0 :
        ∫ s, rlFbmKernel H 0 s * rlFbmKernel H (0 + τ) s ∂halfLineMeasure = 0 := by
      simp_rw [hker, zero_mul, integral_zero]
    rw [hint0, NNReal.coe_zero, h0pow]
    ring
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg t) (Ne.symm ht0)
    have htτ : 0 < (t : ℝ) + (τ : ℝ) := by positivity
    set z : ℝ := (t : ℝ) / ((t : ℝ) + (τ : ℝ))
    have hz_lt : z < 1 := (div_lt_one htτ).mpr (by linarith)
    rw [integral_halfLineMeasure_eq_integral_Ioi]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        rlFbmKernel H t (Real.toNNReal x) * rlFbmKernel H (t + τ) (Real.toNNReal x) =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) (t : ℝ)).indicator
          (fun y ↦ 2 * H * (((t : ℝ) - y) ^ (H - 1 / 2) *
            ((t : ℝ) + (τ : ℝ) - y) ^ (H - 1 / 2))) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [rlFbmKernel_apply, rlFbmKernel_apply, Real.coe_toNNReal x hx.le, NNReal.coe_add]
      by_cases hxt : x < (t : ℝ)
      · have hxtτ : x < (t : ℝ) + (τ : ℝ) := by linarith
        have hmem_x : x ∈ Set.Ioo (0 : ℝ) (t : ℝ) := ⟨hx, hxt⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hxt), ite_eq_left_of_eq_true _ _ (eq_true hxtτ),
          indicator_of_mem hmem_x]
        calc
          Real.sqrt (2 * H) * ((t : ℝ) - x) ^ (H - 1 / 2) *
              (Real.sqrt (2 * H) * ((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2))
            = (Real.sqrt (2 * H)) ^ 2 *
                (((t : ℝ) - x) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2)) := by ring
          _ = 2 * H * (((t : ℝ) - x) ^ (H - 1 / 2) *
                ((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2)) := by
              rw [Real.sq_sqrt (by positivity)]
      · have hnot_x : x ∉ Set.Ioo (0 : ℝ) (t : ℝ) := fun h ↦ hxt h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hxt), zero_mul, indicator_of_notMem hnot_x]
    rw [hcongr, setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, sup_eq_left.mpr le_rfl,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (c := (t : ℝ))
      (fun y ↦ ((t : ℝ) - y) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ) - y) ^ (H - 1 / 2)) ht.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hsub' : ∫ y in (0 : ℝ)..(t : ℝ),
        ((t : ℝ) - y) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ) - y) ^ (H - 1 / 2) =
        (t : ℝ) * ∫ v in (0 : ℝ)..1,
          ((t : ℝ) - (t : ℝ) * v) ^ (H - 1 / 2) *
            ((t : ℝ) + (τ : ℝ) - (t : ℝ) * v) ^ (H - 1 / 2) := by
      calc
        _ = (t : ℝ) * ((t : ℝ)⁻¹ * ∫ y in (0 : ℝ)..(t : ℝ),
              ((t : ℝ) - y) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ) - y) ^ (H - 1 / 2)) := by
            field_simp [ht.ne']
        _ = _ := by rw [← hsub]
    rw [hsub']
    have heuler_int : ∫ v in (0 : ℝ)..1,
        ((t : ℝ) - (t : ℝ) * v) ^ (H - 1 / 2) *
          ((t : ℝ) + (τ : ℝ) - (t : ℝ) * v) ^ (H - 1 / 2) =
        (t : ℝ) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) *
          ∫ v in (0 : ℝ)..1,
            v ^ ((1 : ℝ) - 1) * (1 - v) ^ (H + 1 / 2 - 1) *
              (1 - z * v) ^ (-(1 / 2 - H)) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
      have hzv : 0 < 1 - z * v := by
        have : 1 - z * v = (1 - v) + (1 - z) * v := by ring
        rw [this]
        have hz1 : 0 < 1 - z := sub_pos.mpr hz_lt
        positivity
      have hf1 : (t : ℝ) - (t : ℝ) * v = (t : ℝ) * (1 - v) := by ring
      have hf2 : (t : ℝ) + (τ : ℝ) - (t : ℝ) * v = ((t : ℝ) + (τ : ℝ)) * (1 - z * v) := by
        dsimp [z]
        field_simp [htτ.ne']
      rw [hf1, hf2, Real.mul_rpow ht.le hv1.le, Real.mul_rpow htτ.le hzv.le]
      have hexp1 : (1 : ℝ) - 1 = 0 := by ring
      have hexp2 : H + 1 / 2 - 1 = H - 1 / 2 := by ring
      have hexp3 : -(1 / 2 - H) = H - 1 / 2 := by ring
      rw [hexp1, Real.rpow_zero, one_mul, hexp2, hexp3]
      ring
    rw [heuler_int]
    have hc_ne : ∀ n : ℕ, (3 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
    have heuler := Real.hypergeometricAnalytic_eq_euler_integral (a := 1) (1 / 2 - H)
      (c := 3 / 2 + H) (x := z) zero_lt_one (by linarith) hz_lt
    have hgamma_num : Real.Gamma (3 / 2 + H) = (H + 1 / 2) * Real.Gamma (H + 1 / 2) := by
      have : (3 / 2 + H : ℝ) = (H + 1 / 2) + 1 := by ring
      rw [this, Real.Gamma_add_one (by positivity)]
    have hca : (3 / 2 + H : ℝ) - 1 = H + 1 / 2 := by ring
    rw [hgamma_num, Real.Gamma_one, one_mul, hca] at heuler
    have hgamma_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hratio : (H + 1 / 2) * Real.Gamma (H + 1 / 2) / Real.Gamma (H + 1 / 2) = H + 1 / 2 :=
      mul_div_cancel_right₀ (H + 1 / 2) hgamma_ne
    rw [hratio] at heuler
    have hsymm := Real.hypergeometricAnalytic_symm 1 (1 / 2 - H) hc_ne hz_lt
    have ht_pow : (t : ℝ) * (t : ℝ) ^ (H - 1 / 2) = (t : ℝ) ^ (H + 1 / 2) := by
      have : H + 1 / 2 = 1 + (H - 1 / 2) := by ring
      rw [this, Real.rpow_add ht, Real.rpow_one]
    have hH12 : H + 1 / 2 ≠ 0 := by positivity
    have hint_eq : ∫ v in (0 : ℝ)..1,
        v ^ ((1 : ℝ) - 1) * (1 - v) ^ (H + 1 / 2 - 1) * (1 - z * v) ^ (-(1 / 2 - H)) =
        Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) z / (H + 1 / 2) := by
      rw [← hsymm, heuler, mul_div_cancel_left₀ _ hH12]
    rw [hint_eq]
    calc
      2 * H * ((t : ℝ) * ((t : ℝ) ^ (H - 1 / 2) * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) *
          (Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) z / (H + 1 / 2))))
        = 2 * H * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) * ((t : ℝ) * (t : ℝ) ^ (H - 1 / 2)) /
            (H + 1 / 2) * Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) z := by ring
      _ = 2 * H * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) * (t : ℝ) ^ (H + 1 / 2) / (H + 1 / 2) *
            Real.hypergeometricAnalytic (1 / 2 - H) 1 (3 / 2 + H) z := by rw [ht_pow]

/-- The $L^2$ inner product of `rlFbmKernel H t` and `rlFbmKernel H (t + τ)` for `0 < H` and
`0 < τ` expressed via Gauss's power series `ordinaryHypergeometric`. -/
theorem integral_rlFbmKernel_mul {H : ℝ} (hH : 0 < H) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ s, rlFbmKernel H t s * rlFbmKernel H (t + τ) s ∂halfLineMeasure =
      2 * H * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) * (t : ℝ) ^ (H + 1 / 2) / (H + 1 / 2) *
        ordinaryHypergeometric (1 / 2 - H) 1 (3 / 2 + H) ((t : ℝ) / ((t : ℝ) + (τ : ℝ))) := by
  rw [integral_rlFbmKernel_mul_hypergeometricAnalytic hH t τ hτ]
  have ht : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  have htτ : 0 < (t : ℝ) + (τ : ℝ) := by positivity
  have hz_abs : |(t : ℝ) / ((t : ℝ) + (τ : ℝ))| < 1 := by
    rw [abs_of_nonneg (div_nonneg ht htτ.le), div_lt_one htτ]
    linarith
  have hc_ne : ∀ n : ℕ, (3 / 2 + H) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  rw [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric (1 / 2 - H) 1 hc_ne hz_abs]

/-- The squared $L^2$ norm of the kernel increment `rlFbmKernel H (t + τ) - rlFbmKernel H t`
equals `2 * H * τ ^ (2 * H) * (rlIncrementIntegral t τ H + 1 / (2 * H))` for `0 < H` and
`0 < τ`. -/
theorem integral_rlFbmKernel_sub_sq_eq_incrementIntegral {H : ℝ} (hH : 0 < H) (t τ : ℝ≥0)
    (hτ : 0 < (τ : ℝ)) :
    ∫ s, (rlFbmKernel H (t + τ) s - rlFbmKernel H t s) ^ 2 ∂halfLineMeasure =
      2 * H * (τ : ℝ) ^ (2 * H) * (rlIncrementIntegral (t : ℝ) (τ : ℝ) H + 1 / (2 * H)) := by
  have hmem : MemLp (fun s ↦ rlFbmKernel H (t + τ) s - rlFbmKernel H t s) 2 halfLineMeasure :=
    (memLp_rlFbmKernel hH (t + τ)).sub (memLp_rlFbmKernel hH t)
  have hint_half :
      Integrable (fun s ↦ (rlFbmKernel H (t + τ) s - rlFbmKernel H t s) ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hint_Ioi : IntegrableOn
      (fun x : ℝ ↦ (rlFbmKernel H (t + τ) (Real.toNNReal x) -
        rlFbmKernel H t (Real.toNNReal x)) ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrable_halfLineMeasure_iff.mp hint_half
  set g : ℝ → ℝ := fun x ↦
    (rlFbmKernel H (t + τ) (Real.toNNReal x) - rlFbmKernel H t (Real.toNNReal x)) ^ 2
  have ht : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  have htτ : (t : ℝ) ≤ (t : ℝ) + (τ : ℝ) := by linarith
  have hsupp : ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x in (0 : ℝ)..((t : ℝ) + (τ : ℝ)), g x := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), g x =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) ((t : ℝ) + (τ : ℝ))).indicator g x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      by_cases hxle : x ≤ (t : ℝ) + (τ : ℝ)
      · have hmem_x : x ∈ Set.Ioc (0 : ℝ) ((t : ℝ) + (τ : ℝ)) := ⟨hx, hxle⟩
        exact (indicator_of_mem hmem_x g).symm
      · have hnot_x : x ∉ Set.Ioc (0 : ℝ) ((t : ℝ) + (τ : ℝ)) := fun h ↦ hxle h.2
        rw [indicator_of_notMem hnot_x]
        have h1 : ¬ x < (t : ℝ) + (τ : ℝ) := by linarith
        have h2 : ¬ x < (t : ℝ) := by linarith
        simp [g, rlFbmKernel_apply, NNReal.coe_add, h1, h2]
    have hinter :
        Set.Ioc (0 : ℝ) ((t : ℝ) + (τ : ℝ)) ∩ Set.Ioi (0 : ℝ) =
          Set.Ioc (0 : ℝ) ((t : ℝ) + (τ : ℝ)) :=
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, Set.inter_comm, hinter,
      ← intervalIntegral.integral_of_le (by positivity)]
  rw [integral_halfLineMeasure_eq_integral_Ioi, hsupp]
  have hint1 : IntervalIntegrable g volume 0 (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    exact hint_Ioi.mono_set (fun x hx ↦ hx.1)
  have hint2 : IntervalIntegrable g volume (t : ℝ) ((t : ℝ) + (τ : ℝ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le htτ]
    exact hint_Ioi.mono_set (fun x hx ↦ lt_of_le_of_lt ht hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart2 : ∫ x in (t : ℝ)..((t : ℝ) + (τ : ℝ)), g x = (τ : ℝ) ^ (2 * H) := by
    have heq : ∫ x in (t : ℝ)..((t : ℝ) + (τ : ℝ)), g x =
        ∫ x in (t : ℝ)..((t : ℝ) + (τ : ℝ)), 2 * H * ((t : ℝ) + (τ : ℝ) - x) ^ (2 * H - 1) := by
      rw [intervalIntegral.integral_of_le htτ, intervalIntegral.integral_of_le htτ,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_trans ht hx.1.le
      have hnot : ¬ x < (t : ℝ) := not_lt.mpr hx.1.le
      simp only [g, rlFbmKernel_apply, Real.coe_toNNReal x hx0, NNReal.coe_add,
        ite_eq_left_of_eq_true _ _ (eq_true hx.2),
        ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2)) 2,
        ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
      ring_nf
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ (2 * H - 1)) ((t : ℝ) + (τ : ℝ))]
    have hsub1 : (t : ℝ) + (τ : ℝ) - ((t : ℝ) + (τ : ℝ)) = 0 := by ring
    have hsub2 : (t : ℝ) + (τ : ℝ) - (t : ℝ) = (τ : ℝ) := by ring
    have h2H : (2 * H : ℝ) ≠ 0 := by positivity
    have hexp : 2 * H - 1 + 1 = 2 * H := by ring
    rw [hsub1, hsub2, integral_rpow (Or.inl (by linarith : -1 < 2 * H - 1)), hexp,
      Real.zero_rpow h2H, sub_zero]
    field_simp [h2H]
  have hpart1 : ∫ x in (0 : ℝ)..(t : ℝ), g x =
      2 * H * (τ : ℝ) ^ (2 * H) * rlIncrementIntegral (t : ℝ) (τ : ℝ) H := by
    by_cases ht_zero : (t : ℝ) = 0
    · simp [ht_zero, rlIncrementIntegral_apply]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht (Ne.symm ht_zero)
      have heq : ∫ x in (0 : ℝ)..(t : ℝ), g x =
          ∫ x in (0 : ℝ)..(t : ℝ),
            2 * H * (((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2) - ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hxτ : x < (t : ℝ) + (τ : ℝ) := by linarith [hx.2]
        simp only [g, rlFbmKernel_apply, Real.coe_toNNReal x hx.1.le, NNReal.coe_add,
          ite_eq_left_of_eq_true _ _ (eq_true hx.2), ite_eq_left_of_eq_true _ _ (eq_true hxτ)]
        calc
          (Real.sqrt (2 * H) * ((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2) -
              Real.sqrt (2 * H) * ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2
            = (Real.sqrt (2 * H)) ^ 2 *
                (((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2) - ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 := by
              ring
          _ = 2 * H *
                (((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2) - ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]
      rw [heq, intervalIntegral.integral_const_mul]
      have hcomp1 : ∫ x in (0 : ℝ)..(t : ℝ),
          (((t : ℝ) + (τ : ℝ) - x) ^ (H - 1 / 2) - ((t : ℝ) - x) ^ (H - 1 / 2)) ^ 2 =
          ∫ y in (0 : ℝ)..(t : ℝ),
            (((τ : ℝ) + y) ^ (H - 1 / 2) - y ^ (H - 1 / 2)) ^ 2 := by
        have h := intervalIntegral.integral_comp_sub_left
          (a := (0 : ℝ)) (b := (t : ℝ))
          (fun y ↦ (((τ : ℝ) + y) ^ (H - 1 / 2) - y ^ (H - 1 / 2)) ^ 2) (t : ℝ)
        rw [sub_self, sub_zero] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have : (t : ℝ) + (τ : ℝ) - x = (τ : ℝ) + ((t : ℝ) - x) := by ring
        rw [this]
      rw [hcomp1]
      have hcomp2 := intervalIntegral.integral_comp_mul_left
        (a := (0 : ℝ)) (b := (t : ℝ) / (τ : ℝ)) (c := (τ : ℝ))
        (fun y ↦ (((τ : ℝ) + y) ^ (H - 1 / 2) - y ^ (H - 1 / 2)) ^ 2) hτ.ne'
      have hmul_div : (τ : ℝ) * ((t : ℝ) / (τ : ℝ)) = (t : ℝ) := mul_div_cancel₀ (t : ℝ) hτ.ne'
      rw [mul_zero, hmul_div, smul_eq_mul] at hcomp2
      have hscale : ∫ y in (0 : ℝ)..(t : ℝ),
          (((τ : ℝ) + y) ^ (H - 1 / 2) - y ^ (H - 1 / 2)) ^ 2 =
          (τ : ℝ) * ∫ u in (0 : ℝ)..((t : ℝ) / (τ : ℝ)),
            (((τ : ℝ) + (τ : ℝ) * u) ^ (H - 1 / 2) - ((τ : ℝ) * u) ^ (H - 1 / 2)) ^ 2 := by
        calc
          _ = (τ : ℝ) * ((τ : ℝ)⁻¹ * ∫ y in (0 : ℝ)..(t : ℝ),
                (((τ : ℝ) + y) ^ (H - 1 / 2) - y ^ (H - 1 / 2)) ^ 2) := by field_simp [hτ.ne']
          _ = _ := by rw [← hcomp2]
      rw [hscale]
      have hdiv_nonneg : 0 ≤ (t : ℝ) / (τ : ℝ) := div_nonneg ht hτ.le
      have hpull : ∫ u in (0 : ℝ)..((t : ℝ) / (τ : ℝ)),
          (((τ : ℝ) + (τ : ℝ) * u) ^ (H - 1 / 2) - ((τ : ℝ) * u) ^ (H - 1 / 2)) ^ 2 =
          (τ : ℝ) ^ (2 * H - 1) * rlIncrementIntegral (t : ℝ) (τ : ℝ) H := by
        rw [rlIncrementIntegral_apply, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hdiv_nonneg, intervalIntegral.integral_of_le hdiv_nonneg,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : 0 ≤ 1 + u := by linarith
        have hf : (τ : ℝ) + (τ : ℝ) * u = (τ : ℝ) * (1 + u) := by ring
        rw [hf, Real.mul_rpow hτ.le hu1, Real.mul_rpow hτ.le hu0]
        calc
          ((τ : ℝ) ^ (H - 1 / 2) * (1 + u) ^ (H - 1 / 2) -
              (τ : ℝ) ^ (H - 1 / 2) * u ^ (H - 1 / 2)) ^ 2
            = ((τ : ℝ) ^ (H - 1 / 2)) ^ 2 *
                ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by ring
          _ = (τ : ℝ) ^ (2 * H - 1) *
                ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by
              rw [← Real.rpow_natCast ((τ : ℝ) ^ (H - 1 / 2)) 2, ← Real.rpow_mul hτ.le]
              ring_nf
      rw [hpull]
      have hτ_pow : (τ : ℝ) * (τ : ℝ) ^ (2 * H - 1) = (τ : ℝ) ^ (2 * H) := by
        conv_rhs =>
          rw [show (2 * H : ℝ) = 1 + (2 * H - 1) by ring, Real.rpow_add hτ, Real.rpow_one]
      calc
        2 * H * ((τ : ℝ) * ((τ : ℝ) ^ (2 * H - 1) * rlIncrementIntegral (t : ℝ) (τ : ℝ) H))
          = 2 * H * ((τ : ℝ) * (τ : ℝ) ^ (2 * H - 1)) * rlIncrementIntegral (t : ℝ) (τ : ℝ) H := by
            ring
        _ = 2 * H * (τ : ℝ) ^ (2 * H) * rlIncrementIntegral (t : ℝ) (τ : ℝ) H := by rw [hτ_pow]
  rw [hpart1, hpart2]
  have h2H : (2 * H : ℝ) ≠ 0 := by positivity
  field_simp [h2H]

/-- Nonnegativity of `rlIncrementIntegral t τ H` for `0 ≤ t` and `0 < τ`. -/
theorem rlIncrementIntegral_nonneg {t τ H : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) :
    0 ≤ rlIncrementIntegral t τ H := by
  rw [rlIncrementIntegral_apply]
  exact intervalIntegral.integral_nonneg (div_nonneg ht hτ.le) fun u _ ↦ sq_nonneg _

/-- Interval integrability of `u ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2` on `[0, r]` for
`0 < H` and `0 ≤ r`. -/
theorem intervalIntegrable_mandelbrot_integrand {H : ℝ} (hH : 0 < H) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) volume 0 r := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 + u) ^ (2 * H - 1)) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr]
    intro u hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    exact ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
      (Or.inl hu1)).continuousWithinAt
  have h2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * H - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hsum : IntegrableOn (fun u : ℝ ↦ 2 * ((1 + u) ^ (2 * H - 1) + u ^ (2 * H - 1)))
      (Set.Ioo 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mp ((h1.add h2).const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
      (volume.restrict (Set.Ioo 0 r)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (((measurable_const.add measurable_id).pow_const (H - 1 / 2)).sub
      (measurable_id.pow_const (H - 1 / 2))).pow_const 2
  refine hsum.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 ≤ u := hu.1.le
  have hu1 : 0 ≤ 1 + u := by linarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
      2 * (((1 + u) ^ (H - 1 / 2)) ^ 2 + (u ^ (H - 1 / 2)) ^ 2) := by
    nlinarith [sq_nonneg ((1 + u) ^ (H - 1 / 2) + u ^ (H - 1 / 2))]
  have hp1 : ((1 + u) ^ (H - 1 / 2)) ^ 2 = (1 + u) ^ (2 * H - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu1]
    ring_nf
  have hp2 : (u ^ (H - 1 / 2)) ^ 2 = u ^ (2 * H - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu0]
    ring_nf
  linarith

/-- Strict positivity of `rlIncrementIntegral t τ H` for `0 < H`, `H ≠ 1 / 2`, `0 < t`, and
`0 < τ`. -/
theorem rlIncrementIntegral_pos_of_ne_half {t τ H : ℝ} (hH0 : 0 < H) (ht : 0 < t) (hτ : 0 < τ)
    (hH : H ≠ 1 / 2) :
    0 < rlIncrementIntegral t τ H := by
  rw [rlIncrementIntegral_apply]
  set r : ℝ := t / τ
  have hr : 0 < r := div_pos ht hτ
  have hint := intervalIntegrable_mandelbrot_integrand hH0 hr.le
  have hmem_half : r / 2 ∈ Set.uIcc (0 : ℝ) r := by
    rw [Set.uIcc_of_le hr.le]
    exact ⟨by linarith, by linarith⟩
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) volume 0 (r / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc_left hmem_half)
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) volume (r / 2) r :=
    hint.mono_set (Set.uIcc_subset_uIcc_right hmem_half)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg1 : 0 ≤ ∫ u in (0 : ℝ)..(r / 2), ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ sq_nonneg _
  have hcont : ContinuousOn (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
      (Set.Icc (r / 2) r) := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hu1_pos : (1 : ℝ) + u ≠ 0 := by linarith
    exact ((((continuousAt_const.add continuousAt_id).rpow continuousAt_const
      (Or.inl hu1_pos)).sub (continuousAt_id.rpow continuousAt_const
      (Or.inl hu_pos.ne'))).pow 2).continuousWithinAt
  have hpos2 : 0 < ∫ u in (r / 2)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 := by
    refine intervalIntegral.integral_pos (by linarith) hcont (fun u _ ↦ sq_nonneg _)
      ⟨r, right_mem_Icc.mpr (by linarith), sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
    rcases lt_or_gt_of_ne hH with hlt | hgt
    · exact (Real.rpow_lt_rpow_of_neg hr (by linarith) (by linarith)).ne
    · exact (Real.rpow_lt_rpow hr.le (by linarith) (by linarith)).ne'
  linarith

private lemma abs_one_add_rpow_sub_rpow_le {H u : ℝ} (hH1 : H < 1) (hu : 0 < u) :
    |(1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)| ≤ |H - 1 / 2| * u ^ (H - 3 / 2) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (H - 1 / 2)) (Set.Icc u (u + 1)) := fun x hx ↦ by
    have hx_ne : x ≠ 0 := by linarith [hx.1]
    exact (continuousAt_id.rpow continuousAt_const (Or.inl hx_ne)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo u (u + 1),
      HasDerivAt (fun y : ℝ ↦ y ^ (H - 1 / 2)) ((H - 1 / 2) * x ^ (H - 3 / 2)) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := by linarith [hx.1]
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := H - 1 / 2) (Or.inl hx_ne)
    have hexp : H - 1 / 2 - 1 = H - 3 / 2 := by ring
    rwa [hexp] at hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (H - 1 / 2))
    (fun y : ℝ ↦ (H - 1 / 2) * y ^ (H - 3 / 2)) (by linarith : u < u + 1) hcont hderiv
  have hdiff : (1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2) = (H - 1 / 2) * c ^ (H - 3 / 2) := by
    have hsub : u + 1 - u = 1 := by ring
    have h1u : u + 1 = 1 + u := by ring
    rw [hsub, div_one, h1u] at hslope
    exact hslope.symm
  rw [hdiff, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hc.1]) _)]
  have hc_pow : c ^ (H - 3 / 2) ≤ u ^ (H - 3 / 2) :=
    Real.rpow_le_rpow_of_nonpos hu hc.1.le (by linarith : H - 3 / 2 ≤ 0)
  exact mul_le_mul_of_nonneg_left hc_pow (abs_nonneg _)

/-- Pointwise mean-value bound `((1 + u)^(H - 1/2) - u^(H - 1/2))^2 ≤ (H - 1/2)^2 * u^(2H - 3)`
for `H < 1` and `0 < u`. -/
theorem sq_one_add_rpow_sub_rpow_le {H u : ℝ} (hH1 : H < 1) (hu : 0 < u) :
    ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤ (H - 1 / 2) ^ 2 * u ^ (2 * H - 3) := by
  have habs := abs_one_add_rpow_sub_rpow_le hH1 hu
  have hsq : |(1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)| ^ 2 ≤
      (|H - 1 / 2| * u ^ (H - 3 / 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, sq_abs, ← Real.rpow_natCast (u ^ (H - 3 / 2)) 2,
    ← Real.rpow_mul hu.le] at hsq
  have hexp : (H - 3 / 2) * (2 : ℕ) = 2 * H - 3 := by push_cast; ring
  rwa [hexp] at hsq

/-- Uniform Hölder increment bound on `[0, 1]` for `rlFbmKernel`: for every `H₁ ∈ (0, 1)`, there
exists `C > 0` such that `∫ (rlFbmKernel H t - rlFbmKernel H s)^2 ≤ C * |t - s|^(2 H₁)` uniformly
for all `H ∈ (H₁, 1)` and `s, t ≤ 1`. -/
theorem exists_rlFbmKernel_sub_sq_le_on_unit {H₁ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) :
    ∃ C > 0, ∀ {H : ℝ}, H₁ < H → H < 1 → ∀ {s t : ℝ≥0}, s ≤ 1 → t ≤ 1 →
      ∫ u, (rlFbmKernel H t u - rlFbmKernel H s u) ^ 2 ∂halfLineMeasure ≤
        C * |(t : ℝ) - (s : ℝ)| ^ (2 * H₁) := by
  refine ⟨2 * (4 + 1 / H₁) + 1 / (2 * (1 - H₁)) + 1, by
      have : 0 < 1 - H₁ := sub_pos.mpr hH₁1
      positivity, ?_⟩
  intro H hH₁ hH1 s t hs1 ht1
  have hH0 : 0 < H := lt_trans hH₁0 hH₁
  have hwlog : ∀ {a b : ℝ≥0}, a < b → b ≤ 1 →
      ∫ u, (rlFbmKernel H b u - rlFbmKernel H a u) ^ 2 ∂halfLineMeasure ≤
        (2 * (4 + 1 / H₁) + 1 / (2 * (1 - H₁)) + 1) * |(b : ℝ) - (a : ℝ)| ^ (2 * H₁) := by
    intro a b hab hb1
    set τ : ℝ≥0 := b - a
    have haτ : a + τ = b := add_tsub_cancel_of_le hab.le
    have hτ_coe : (τ : ℝ) = (b : ℝ) - (a : ℝ) := NNReal.coe_sub hab.le
    have hτ_pos : 0 < (τ : ℝ) := by
      rw [hτ_coe]
      exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
    have hτ_le1 : (τ : ℝ) ≤ 1 := by
      have hb_coe : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
      have ha_nonneg : 0 ≤ (a : ℝ) := NNReal.coe_nonneg a
      linarith
    have habs_eq : |(b : ℝ) - (a : ℝ)| = (τ : ℝ) := by
      rw [← hτ_coe, abs_of_pos hτ_pos]
    have hkey := integral_rlFbmKernel_sub_sq_eq_incrementIntegral hH0 a τ hτ_pos
    rw [haτ] at hkey
    rw [hkey, habs_eq]
    have h2H_ne : (2 * H : ℝ) ≠ 0 := by positivity
    have hexpand :
        2 * H * (τ : ℝ) ^ (2 * H) * (rlIncrementIntegral (a : ℝ) (τ : ℝ) H + 1 / (2 * H)) =
          2 * H * (τ : ℝ) ^ (2 * H) * rlIncrementIntegral (a : ℝ) (τ : ℝ) H +
            (τ : ℝ) ^ (2 * H) := by
      field_simp [h2H_ne]
    rw [hexpand]
    have hτ_pow_le : (τ : ℝ) ^ (2 * H) ≤ (τ : ℝ) ^ (2 * H₁) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
    set r : ℝ := (a : ℝ) / (τ : ℝ)
    have hr0 : 0 ≤ r := div_nonneg (NNReal.coe_nonneg a) hτ_pos.le
    have hlow_bound : ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∫ u in (0 : ℝ)..m, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤ 4 + 1 / H₁ := by
      intro m hm0 hm1
      have hdom : IntervalIntegrable (fun u : ℝ ↦ 2 * (2 + u ^ (2 * H₁ - 1))) volume 0 1 :=
        (intervalIntegrable_const.add
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul 2
      have hdom_m : IntervalIntegrable (fun u : ℝ ↦ 2 * (2 + u ^ (2 * H₁ - 1))) volume 0 m :=
        hdom.mono_set (Set.uIcc_subset_uIcc_left
          (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hm0, hm1⟩))
      have step1 : ∫ u in (0 : ℝ)..m, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
          ∫ u in (0 : ℝ)..m, 2 * (2 + u ^ (2 * H₁ - 1)) := by
        rw [intervalIntegral.integral_of_le hm0, intervalIntegral.integral_of_le hm0,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm0).mp
            (intervalIntegrable_mandelbrot_integrand hH0 hm0))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hm0).mp hdom_m)
          measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 < u := hu.1
        have hu1 : u ≤ 1 := le_trans hu.2.le hm1
        have h1u : 1 ≤ 1 + u := by linarith
        have hsq : ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
            2 * (((1 + u) ^ (H - 1 / 2)) ^ 2 + (u ^ (H - 1 / 2)) ^ 2) := by
          nlinarith [sq_nonneg ((1 + u) ^ (H - 1 / 2) + u ^ (H - 1 / 2))]
        have hp1 : ((1 + u) ^ (H - 1 / 2)) ^ 2 ≤ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          calc
            (1 + u) ^ ((H - 1 / 2) * 2) ≤ (1 + u) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1u (by linarith)
            _ = 1 + u := Real.rpow_one (1 + u)
            _ ≤ 2 := by linarith
        have hp2 : (u ^ (H - 1 / 2)) ^ 2 ≤ u ^ (2 * H₁ - 1) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu0.le]
          exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
        linarith
      have step2 : ∫ u in (0 : ℝ)..m, 2 * (2 + u ^ (2 * H₁ - 1)) ≤
          ∫ u in (0 : ℝ)..1, 2 * (2 + u ^ (2 * H₁ - 1)) := by
        have hdom_m1 : IntervalIntegrable (fun u : ℝ ↦ 2 * (2 + u ^ (2 * H₁ - 1))) volume m 1 :=
          hdom.mono_set (Set.uIcc_subset_uIcc_right
            (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hm0, hm1⟩))
        rw [← intervalIntegral.integral_add_adjacent_intervals hdom_m hdom_m1]
        have hrem : 0 ≤ ∫ u in m..1, 2 * (2 + u ^ (2 * H₁ - 1)) := by
          rw [intervalIntegral.integral_of_le hm1]
          refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
          have : 0 ≤ u ^ (2 * H₁ - 1) := Real.rpow_nonneg (le_trans hm0 hu.1.le) _
          linarith
        linarith
      have step3 : ∫ u in (0 : ℝ)..1, 2 * (2 + u ^ (2 * H₁ - 1)) = 4 + 1 / H₁ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
          integral_rpow (Or.inl (by linarith : -1 < 2 * H₁ - 1))]
        have hexp : 2 * H₁ - 1 + 1 = 2 * H₁ := by ring
        have h2H1 : (2 * H₁ : ℝ) ≠ 0 := by positivity
        rw [hexp, Real.one_rpow, Real.zero_rpow h2H1, sub_zero]
        field_simp [hH₁0.ne']
        ring
      linarith
    rw [rlIncrementIntegral_apply]
    by_cases hr1 : r ≤ 1
    · have hI := hlow_bound r hr0 hr1
      have hterm1 : 2 * H * (τ : ℝ) ^ (2 * H) *
          ∫ u in (0 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
          2 * (4 + 1 / H₁) * (τ : ℝ) ^ (2 * H₁) := by
        have hI_nonneg := rlIncrementIntegral_nonneg (H := H) (NNReal.coe_nonneg a) hτ_pos
        rw [rlIncrementIntegral_apply] at hI_nonneg
        calc
          2 * H * (τ : ℝ) ^ (2 * H) *
              ∫ u in (0 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2
            ≤ 2 * 1 * (τ : ℝ) ^ (2 * H₁) * (4 + 1 / H₁) := by
              have h2H_le : 2 * H * (τ : ℝ) ^ (2 * H) ≤ 2 * 1 * (τ : ℝ) ^ (2 * H₁) :=
                mul_le_mul (by linarith) hτ_pow_le (by positivity) (by positivity)
              exact mul_le_mul h2H_le hI hI_nonneg (by positivity)
          _ = 2 * (4 + 1 / H₁) * (τ : ℝ) ^ (2 * H₁) := by ring
      have hmid_nonneg : 0 ≤ 1 / (2 * (1 - H₁)) * (τ : ℝ) ^ (2 * H₁) := by
        have : 0 < 1 - H₁ := sub_pos.mpr hH₁1
        positivity
      linarith
    · push Not at hr1
      have hint_all := intervalIntegrable_mandelbrot_integrand hH0 hr0
      have hint_01 := intervalIntegrable_mandelbrot_integrand hH0 zero_le_one
      have hint_1r : IntervalIntegrable
          (fun u : ℝ ↦ ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) volume 1 r :=
        hint_all.mono_set (Set.uIcc_subset_uIcc_right
          (by rw [Set.uIcc_of_le hr0]; exact ⟨zero_le_one, hr1.le⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1r, mul_add]
      have hI01 := hlow_bound 1 zero_le_one le_rfl
      have hI01_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ sq_nonneg _
      have hterm01 : 2 * H * (τ : ℝ) ^ (2 * H) *
          ∫ u in (0 : ℝ)..1, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
          2 * (4 + 1 / H₁) * (τ : ℝ) ^ (2 * H₁) := by
        have h2H_le : 2 * H * (τ : ℝ) ^ (2 * H) ≤ 2 * (τ : ℝ) ^ (2 * H₁) := by
          calc
            2 * H * (τ : ℝ) ^ (2 * H) ≤ 2 * 1 * (τ : ℝ) ^ (2 * H₁) :=
              mul_le_mul (by linarith) hτ_pow_le (by positivity) (by positivity)
            _ = 2 * (τ : ℝ) ^ (2 * H₁) := by ring
        calc
          2 * H * (τ : ℝ) ^ (2 * H) *
              ∫ u in (0 : ℝ)..1, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2
            ≤ 2 * (τ : ℝ) ^ (2 * H₁) * (4 + 1 / H₁) :=
              mul_le_mul h2H_le hI01 hI01_nonneg (by positivity)
          _ = 2 * (4 + 1 / H₁) * (τ : ℝ) ^ (2 * H₁) := by ring
      have hptwise_tail : ∀ u ∈ Set.Ioo 1 r,
          (τ : ℝ) ^ (2 * H) * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
            (1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2) := by
        intro u hu
        have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
        have hsq := sq_one_add_rpow_sub_rpow_le hH1 hu_pos
        have hH_quarter : (H - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
        have hsq' : ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
            (1 / 4 : ℝ) * u ^ (2 * H - 3) :=
          le_trans hsq (mul_le_mul_of_nonneg_right hH_quarter (Real.rpow_nonneg hu_pos.le _))
        have hscale_u : (τ : ℝ) ^ (2 * H) * u ^ (2 * H - 3) ≤
            (τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2) := by
          by_cases hH_mid : H ≤ (1 + H₁) / 2
          · exact mul_le_mul hτ_pow_le
              (Real.rpow_le_rpow_of_exponent_le hu.1.le (by linarith))
              (Real.rpow_nonneg hu_pos.le _) (by positivity)
          · push Not at hH_mid
            have hτu_pos : 0 < (τ : ℝ) * u := mul_pos hτ_pos hu_pos
            have hτu_le1 : (τ : ℝ) * u ≤ 1 := by
              have hur : (τ : ℝ) * u ≤ (a : ℝ) := by
                have := (lt_div_iff₀ hτ_pos).mp hu.2
                linarith
              have ha_le1 : (a : ℝ) ≤ 1 := by exact_mod_cast (le_trans hab.le hb1)
              linarith
            have hprod := Real.rpow_le_rpow_of_exponent_ge hτu_pos hτu_le1
              (by linarith : H₁ - 2 ≤ 2 * H - 3)
            rw [Real.mul_rpow hτ_pos.le hu_pos.le, Real.mul_rpow hτ_pos.le hu_pos.le] at hprod
            have hmul3 := mul_le_mul_of_nonneg_left hprod
              (Real.rpow_nonneg hτ_pos.le (3 : ℝ))
            have hexpL : (τ : ℝ) ^ (3 : ℝ) * ((τ : ℝ) ^ (2 * H - 3) * u ^ (2 * H - 3)) =
                (τ : ℝ) ^ (2 * H) * u ^ (2 * H - 3) := by
              rw [← mul_assoc, ← Real.rpow_add hτ_pos]
              ring_nf
            have hexpR : (τ : ℝ) ^ (3 : ℝ) * ((τ : ℝ) ^ (H₁ - 2) * u ^ (H₁ - 2)) =
                (τ : ℝ) ^ (1 + H₁) * u ^ (H₁ - 2) := by
              rw [← mul_assoc, ← Real.rpow_add hτ_pos]
              ring_nf
            rw [hexpL, hexpR] at hmul3
            refine le_trans hmul3 (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu_pos.le _))
            exact Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
        calc
          (τ : ℝ) ^ (2 * H) * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2
            ≤ (τ : ℝ) ^ (2 * H) * ((1 / 4 : ℝ) * u ^ (2 * H - 3)) :=
              mul_le_mul_of_nonneg_left hsq' (by positivity)
          _ = (1 / 4 : ℝ) * ((τ : ℝ) ^ (2 * H) * u ^ (2 * H - 3)) := by ring
          _ ≤ (1 / 4 : ℝ) * ((τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2)) :=
              mul_le_mul_of_nonneg_left hscale_u (by positivity)
          _ = (1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2) := by ring
      have hdom_1r : IntervalIntegrable
          (fun u : ℝ ↦ (1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2)) volume 1 r := by
        refine (intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)).const_mul _
        rw [Set.uIcc_of_le hr1.le]
        intro h0
        linarith [h0.1]
      have htail_int : (τ : ℝ) ^ (2 * H) *
          (∫ u in (1 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) ≤
          (1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * (1 / (1 - H₁)) := by
        have hmono_ivl :
            ∫ u in (1 : ℝ)..r,
                (τ : ℝ) ^ (2 * H) * ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 ≤
              ∫ u in (1 : ℝ)..r, (1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * u ^ (H₁ - 2) := by
          rw [intervalIntegral.integral_of_le hr1.le, intervalIntegral.integral_of_le hr1.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr1.le).mp (hint_1r.const_mul _))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr1.le).mp hdom_1r)
            measurableSet_Ioo hptwise_tail
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono_ivl
        refine le_trans hmono_ivl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [integral_rpow (Or.inr ⟨by linarith, by
          rw [Set.uIcc_of_le hr1.le]
          exact fun h0 ↦ by linarith [h0.1]⟩)]
        have hexp : H₁ - 2 + 1 = H₁ - 1 := by ring
        rw [hexp, Real.one_rpow]
        have h1H1 : 0 < 1 - H₁ := sub_pos.mpr hH₁1
        have hr_pos : 0 ≤ r ^ (H₁ - 1) := Real.rpow_nonneg hr0 _
        have hdiv_eq : (r ^ (H₁ - 1) - 1) / (H₁ - 1) = (1 - r ^ (H₁ - 1)) / (1 - H₁) := by
          field_simp [h1H1.ne', (show H₁ - 1 ≠ 0 by linarith)]
          ring
        rw [hdiv_eq]
        exact div_le_div_of_nonneg_right (by linarith) h1H1.le
      have hterm1r : 2 * H * (τ : ℝ) ^ (2 * H) *
          (∫ u in (1 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) ≤
          1 / (2 * (1 - H₁)) * (τ : ℝ) ^ (2 * H₁) := by
        have h1H1 : (1 - H₁ : ℝ) ≠ 0 := (sub_pos.mpr hH₁1).ne'
        have hnonneg_1r : 0 ≤ (τ : ℝ) ^ (2 * H) *
            ∫ u in (1 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2 :=
          mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg hr1.le fun u _ ↦ sq_nonneg _)
        calc
          2 * H * (τ : ℝ) ^ (2 * H) *
              (∫ u in (1 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2)
            = 2 * H * ((τ : ℝ) ^ (2 * H) *
                ∫ u in (1 : ℝ)..r, ((1 + u) ^ (H - 1 / 2) - u ^ (H - 1 / 2)) ^ 2) := by ring
          _ ≤ 2 * 1 * ((1 / 4 : ℝ) * (τ : ℝ) ^ (2 * H₁) * (1 / (1 - H₁))) :=
              mul_le_mul (by linarith) htail_int hnonneg_1r (by positivity)
          _ = 1 / (2 * (1 - H₁)) * (τ : ℝ) ^ (2 * H₁) := by
              field_simp [h1H1]
              ring
      linarith
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hwlog hst ht1
  · simp [Real.zero_rpow (by positivity : (2 * H₁ : ℝ) ≠ 0)]
  · have hsymm : ∫ u, (rlFbmKernel H t u - rlFbmKernel H s u) ^ 2 ∂halfLineMeasure =
        ∫ u, (rlFbmKernel H s u - rlFbmKernel H t u) ^ 2 ∂halfLineMeasure := by
      congr 1 with u
      ring
    rw [hsymm, abs_sub_comm]
    exact hwlog hts hs1

end Papers.arxiv_2410_11546
