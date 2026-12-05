module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.HeatKernelTransform
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.BesselI
import Papers.arxiv_2405_05056.ChebyshevBesselIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Quartic Massless One-Cut Heat Kernel

This module formalizes the equilibrium density, `I_1, I_2` Laplace transform `k_H(t)`, Wick
rotation `I_n(i z) = i^n J_n(z)`, `J_1, J_2` integral representation of `k_{D^2}(t)` (`t > 0`),
and a rational non-vacuity witness for the quartic massless one-cut phase in Section 4.1 of
Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`), under standard Lean axioms.

## Main definitions and results

* `quarticOneCutSecondMoment`, `quarticOneCutDensity`, `quarticOneCutMeasure`: second moment,
  equilibrium spectral density, and finite spectral measure in the quartic one-cut phase.
* `complex_besselI_mul_I_eq_besselJ`: Wick rotation `I_n(i z) = i^n J_n(z)` for `n : ℕ`, `z : ℂ`.
* `quartic_oneCut_heatKernelH_general_eq_besselI`, `quartic_oneCut_heatKernelH_eq_besselI`:
  `I_1, I_2` closed form for `k_H(t)`.
* `quartic_oneCut_heatKernelDSq_general_eq_besselJ`, `quartic_oneCut_heatKernelDSq_eq_besselJ`:
  `J_1, J_2` integral representation for `k_{D^2}(t)` (`t > 0`).
* `quartic_oneCut_nonvacuous_witness`: concrete rational witness at `g_4 = 1/3`, `g_2 = -1/12`,
  `a = 1` proving non-vacuity of the one-cut assumptions.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal

/-! ## Quartic Massless One-Cut Heat Kernel -/

/-- Second moment `μ_2 = (2 g_4 a^6 + g_2 a^4) / (β_sum - 6 g_4 a^4)` in the massless quartic
one-cut phase. -/
def quarticOneCutSecondMoment (β_sum g4 g2 a : ℝ) : ℝ :=
  (2 * g4 * a ^ 6 + g2 * a ^ 4) / (β_sum - 6 * g4 * a ^ 4)

/-- Unapplied definitional equation for `quarticOneCutSecondMoment`. -/
theorem quarticOneCutSecondMoment_def :
    quarticOneCutSecondMoment = fun (β_sum g4 g2 a : ℝ) ↦
      (2 * g4 * a ^ 6 + g2 * a ^ 4) / (β_sum - 6 * g4 * a ^ 4) := by
  rfl

@[simp]
theorem quarticOneCutSecondMoment_apply (β_sum g4 g2 a : ℝ) :
    quarticOneCutSecondMoment β_sum g4 g2 a =
      (2 * g4 * a ^ 6 + g2 * a ^ 4) / (β_sum - 6 * g4 * a ^ 4) := by
  rfl

/-- One-cut equilibrium spectral density of `H` in the massless quartic `(0, 1)`-fuzzy model:
`ρ_H(x) = (2 / (β_sum π)) (8 g_4 x^2 + 4 g_4 a^2 + 24 g_4 μ_2 + 4 g_2) √(a^2 - x^2)`. -/
def quarticOneCutDensity (β_sum g4 g2 a x : ℝ) : ℝ :=
  (2 / (β_sum * Real.pi)) *
    (8 * g4 * x ^ 2 + 4 * g4 * a ^ 2 +
      24 * g4 * quarticOneCutSecondMoment β_sum g4 g2 a + 4 * g2) *
    Real.sqrt (a ^ 2 - x ^ 2)

/-- Unapplied definitional equation for `quarticOneCutDensity`. -/
theorem quarticOneCutDensity_def :
    quarticOneCutDensity = fun (β_sum g4 g2 a x : ℝ) ↦
      (2 / (β_sum * Real.pi)) *
        (8 * g4 * x ^ 2 + 4 * g4 * a ^ 2 +
          24 * g4 * quarticOneCutSecondMoment β_sum g4 g2 a + 4 * g2) *
        Real.sqrt (a ^ 2 - x ^ 2) := by
  rfl

@[simp]
theorem quarticOneCutDensity_apply (β_sum g4 g2 a x : ℝ) :
    quarticOneCutDensity β_sum g4 g2 a x =
      (2 / (β_sum * Real.pi)) *
        (8 * g4 * x ^ 2 + 4 * g4 * a ^ 2 +
          24 * g4 * quarticOneCutSecondMoment β_sum g4 g2 a + 4 * g2) *
        Real.sqrt (a ^ 2 - x ^ 2) := by
  rfl

theorem quarticOneCutDensity_neg (β_sum g4 g2 a x : ℝ) :
    quarticOneCutDensity β_sum g4 g2 a (-x) = quarticOneCutDensity β_sum g4 g2 a x := by
  simp [quarticOneCutDensity_apply]

theorem continuous_quarticOneCutDensity (β_sum g4 g2 a : ℝ) :
    Continuous (quarticOneCutDensity β_sum g4 g2 a) := by
  simp only [quarticOneCutDensity_def]
  fun_prop

/-- Equilibrium spectral measure `ρ_H(x) dx` in the massless quartic one-cut phase. -/
def quarticOneCutMeasure (β_sum g4 g2 a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x))

/-- Unapplied definitional equation for `quarticOneCutMeasure`. -/
theorem quarticOneCutMeasure_def :
    quarticOneCutMeasure = fun (β_sum g4 g2 a : ℝ) ↦
      volume.withDensity (fun x ↦ ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x)) := by
  rfl

@[simp]
theorem quarticOneCutMeasure_apply (β_sum g4 g2 a : ℝ) :
    quarticOneCutMeasure β_sum g4 g2 a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x)) := by
  rfl

theorem map_neg_quarticOneCutMeasure (β_sum g4 g2 a : ℝ) :
    (quarticOneCutMeasure β_sum g4 g2 a).map Neg.neg = quarticOneCutMeasure β_sum g4 g2 a := by
  rw [quarticOneCutMeasure_apply]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs), ← lintegral_indicator (measurable_neg hs),
    ← lintegral_indicator hs]
  have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self volume
  have hm : Measurable (s.indicator fun y : ℝ ↦
      ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a y)) :=
    ((continuous_quarticOneCutDensity β_sum g4 g2 a).measurable.ennreal_ofReal).indicator hs
  conv_rhs => rw [← hmap]
  rw [lintegral_map hm measurable_neg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : -x ∈ s <;> simp [Set.indicator, hx]

theorem isFiniteMeasure_quarticOneCutMeasure (β_sum g4 g2 a : ℝ) :
    IsFiniteMeasure (quarticOneCutMeasure β_sum g4 g2 a) := by
  rw [quarticOneCutMeasure_apply]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let B : ℝ := |a|
  have hzero : ∀ x ∉ Icc (-B) B,
      ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x) = 0 := fun x hx ↦ by
    have habs : |a| < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
    have hsq : a ^ 2 < x ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg a, habs]) habs
    rw [quarticOneCutDensity_apply, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero,
      ENNReal.ofReal_zero]
  have hle_set : (∫⁻ x : ℝ, ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x)) =
      ∫⁻ x in Icc (-B) B, ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x) := by
    rw [← lintegral_indicator isClosed_Icc.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Icc (-B) B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  rw [hle_set]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_quarticOneCutDensity β_sum g4 g2 a).continuousOn
  have hle : (∫⁻ x in Icc (-B) B, ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x)) ≤
      ∫⁻ _ in Icc (-B) B, ENNReal.ofReal C :=
    setLIntegral_mono' isClosed_Icc.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.measure_lt_top)

/-- Exact connection between `Complex.besselI` on the imaginary axis and `Complex.besselJ`:
`I_n(i z) = i^n J_n(z)` for every `n : ℕ` and `z : ℂ`. -/
theorem complex_besselI_mul_I_eq_besselJ (n : ℕ) (z : ℂ) :
    Complex.besselI (n : ℂ) (Complex.I * z) = Complex.I ^ n * Complex.besselJ (n : ℂ) z := by
  have hI := Complex.hasSum_besselI_natCast n (Complex.I * z)
  have hJ := (Complex.hasSum_besselJ_natCast n z).mul_left (Complex.I ^ n)
  refine hI.unique (hJ.congr_fun fun j ↦ ?_)
  have hpow : (Complex.I * z / 2) ^ (2 * j + n) =
      Complex.I ^ n * (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + n) := by
    rw [show Complex.I * z / 2 = Complex.I * (z / 2) by ring, mul_pow, pow_add, pow_mul,
      Complex.I_sq]
    ring
  rw [hpow]
  ring

/-- Normalized heat kernel `k_H(t)` in the quartic massless one-cut phase for general
`β_sum = β + β_2 ≠ 0` (`a ≥ 0`, `t ≠ 0`, `6 g_4 a^4 ≠ β_sum`):
`∫ e^{-x t} ρ_H(x) dx = (8 a / (β_sum t^2)) * (((6 g_4^2 a^6 - 3 β_sum g_4 a^2 -
β_sum g_2) t / (6 g_4 a^4 - β_sum)) I_1(a t) - 6 a g_4 I_2(a t))`. -/
theorem quartic_oneCut_heatKernelH_general_eq_besselI {β_sum g4 g2 a t : ℝ}
    (hβ : β_sum ≠ 0) (ha : 0 ≤ a) (ht : t ≠ 0) (hden : 6 * g4 * a ^ 4 - β_sum ≠ 0) :
    (∫ x : ℝ, Real.exp (-(x * t)) * quarticOneCutDensity β_sum g4 g2 a x) =
      (8 * a / (β_sum * t ^ 2)) *
        (((3 * g4 * a ^ 2 * (2 * g4 * a ^ 4 - β_sum) - β_sum * g2) * t /
            (6 * g4 * a ^ 4 - β_sum)) * Real.besselI 1 (a * t) -
          6 * a * g4 * Real.besselI 2 (a * t)) := by
  let c0 : ℝ := (2 / (β_sum * Real.pi)) *
    (4 * g4 * a ^ 2 + 24 * g4 * quarticOneCutSecondMoment β_sum g4 g2 a + 4 * g2)
  let c2 : ℝ := (2 / (β_sum * Real.pi)) * (8 * g4)
  have hsplit : (fun x : ℝ ↦ Real.exp (-(x * t)) * quarticOneCutDensity β_sum g4 g2 a x) =
      fun x : ℝ ↦ c2 * (x ^ 2 * Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2)) +
        c0 * (Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2)) := by
    ext x
    rw [quarticOneCutDensity_apply]
    dsimp [c0, c2]; ring
  have hint_fn : ∀ h : ℝ → ℝ, Continuous h →
      Integrable (fun x : ℝ ↦ h x * Real.sqrt (a ^ 2 - x ^ 2)) := fun h hh ↦ by
    have hcs : HasCompactSupport (fun x : ℝ ↦ h x * Real.sqrt (a ^ 2 - x ^ 2)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|a|) (b := |a|))
        fun x hx ↦ ?_
      by_contra hnot
      have habs : |a| < |x| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
      have hsq : a ^ 2 < x ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg a, habs]) habs
      exact hx (by dsimp only; rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero])
    exact (by fun_prop : Continuous fun x : ℝ ↦
      h x * Real.sqrt (a ^ 2 - x ^ 2)).integrable_of_hasCompactSupport hcs
  have hint1 : Integrable (fun x : ℝ ↦
      c2 * (x ^ 2 * Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2))) :=
    (hint_fn (fun x ↦ x ^ 2 * Real.exp (-(x * t))) (by fun_prop)).const_mul c2
  have hint2 : Integrable (fun x : ℝ ↦
      c0 * (Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2))) :=
    (hint_fn (fun x ↦ Real.exp (-(x * t))) (by fun_prop)).const_mul c0
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_sq_mul_exp_mul_sqrt_sub_sq ha ht, integral_exp_mul_sqrt_sub_sq ha ht]
  dsimp [c0, c2]
  rw [quarticOneCutSecondMoment_apply,
    show β_sum - 6 * g4 * a ^ 4 = -(6 * g4 * a ^ 4 - β_sum) by ring]
  have hden' : a ^ 4 * g4 * 6 - β_sum ≠ 0 := by convert hden using 1; ring
  field_simp [hβ, Real.pi_pos.ne', ht, hden]
  field_simp [hden']
  ring

/-- Normalized heat kernel `k_H(t)` in the quartic massless one-cut phase specialized to
`β + β_2 = 4` (`a ≥ 0`, `t ≠ 0`, `3 a^4 g_4 ≠ 2`):
`∫ e^{-x t} ρ_H(x) dx = (2 a / t^2) * (((3 a^2 g_4 (a^4 g_4 - 2) - 2 g_2) t /
(3 a^4 g_4 - 2)) I_1(a t) - 6 a g_4 I_2(a t))`. -/
theorem quartic_oneCut_heatKernelH_eq_besselI {g4 g2 a t : ℝ} (ha : 0 ≤ a) (ht : t ≠ 0)
    (hden : 3 * a ^ 4 * g4 - 2 ≠ 0) :
    (∫ x : ℝ, Real.exp (-(x * t)) * quarticOneCutDensity 4 g4 g2 a x) =
      (2 * a / t ^ 2) *
        (((3 * a ^ 2 * g4 * (a ^ 4 * g4 - 2) - 2 * g2) * t / (3 * a ^ 4 * g4 - 2)) *
            Real.besselI 1 (a * t) -
          6 * a * g4 * Real.besselI 2 (a * t)) := by
  have hden4 : 6 * g4 * a ^ 4 - 4 ≠ 0 := by
    have : 6 * g4 * a ^ 4 - 4 = 2 * (3 * a ^ 4 * g4 - 2) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hden
  rw [quartic_oneCut_heatKernelH_general_eq_besselI (by norm_num : (4 : ℝ) ≠ 0) ha ht hden4,
    show 6 * g4 * a ^ 4 - 4 = 2 * (3 * a ^ 4 * g4 - 2) by ring]
  field_simp [ht, hden]
  ring

private theorem quartic_oneCut_cos_transform_general {β_sum g4 g2 a ξ : ℝ}
    (hβ : β_sum ≠ 0) (ha : 0 ≤ a) (hξ : ξ ≠ 0) (hden : 6 * g4 * a ^ 4 - β_sum ≠ 0) :
    (∫ x : ℝ, Real.cos (ξ * x) * quarticOneCutDensity β_sum g4 g2 a x) =
      (8 * a / (β_sum * ξ ^ 2)) *
        (((3 * g4 * a ^ 2 * (2 * g4 * a ^ 4 - β_sum) - β_sum * g2) * ξ /
            (6 * g4 * a ^ 4 - β_sum)) * Real.besselJ 1 (a * ξ) -
          6 * a * g4 * Real.besselJ 2 (a * ξ)) := by
  let c0 : ℝ := (2 / (β_sum * Real.pi)) *
    (4 * g4 * a ^ 2 + 24 * g4 * quarticOneCutSecondMoment β_sum g4 g2 a + 4 * g2)
  let c2 : ℝ := (2 / (β_sum * Real.pi)) * (8 * g4)
  have hsplit : (fun x : ℝ ↦ Real.cos (ξ * x) * quarticOneCutDensity β_sum g4 g2 a x) =
      fun x : ℝ ↦ c2 * (x ^ 2 * Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2)) +
        c0 * (Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2)) := by
    ext x
    rw [quarticOneCutDensity_apply]
    dsimp [c0, c2]; ring
  have hint_fn : ∀ h : ℝ → ℝ, Continuous h →
      Integrable (fun x : ℝ ↦ h x * Real.sqrt (a ^ 2 - x ^ 2)) := fun h hh ↦ by
    have hcs : HasCompactSupport (fun x : ℝ ↦ h x * Real.sqrt (a ^ 2 - x ^ 2)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|a|) (b := |a|))
        fun x hx ↦ ?_
      by_contra hnot
      have habs : |a| < |x| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
      have hsq : a ^ 2 < x ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg a, habs]) habs
      exact hx (by dsimp only; rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero])
    exact (by fun_prop : Continuous fun x : ℝ ↦
      h x * Real.sqrt (a ^ 2 - x ^ 2)).integrable_of_hasCompactSupport hcs
  have hint1 : Integrable (fun x : ℝ ↦
      c2 * (x ^ 2 * Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2))) :=
    (hint_fn (fun x ↦ x ^ 2 * Real.cos (ξ * x)) (by fun_prop)).const_mul c2
  have hint2 : Integrable (fun x : ℝ ↦
      c0 * (Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2))) :=
    (hint_fn (fun x ↦ Real.cos (ξ * x)) (by fun_prop)).const_mul c0
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_sq_mul_cos_mul_sqrt_sub_sq ha hξ, integral_cos_mul_sqrt_sub_sq ha hξ]
  dsimp [c0, c2]
  rw [quarticOneCutSecondMoment_apply,
    show β_sum - 6 * g4 * a ^ 4 = -(6 * g4 * a ^ 4 - β_sum) by ring]
  have hden' : a ^ 4 * g4 * 6 - β_sum ≠ 0 := by convert hden using 1; ring
  field_simp [hβ, Real.pi_pos.ne', hξ, hden]
  field_simp [hden']
  ring

/-- Normalized heat kernel `k_{D^2}(t)` (`t > 0`) in the quartic massless one-cut phase for
general `β_sum ≠ 0`, `a ≥ 0`, `6 g_4 a^4 ≠ β_sum`, and non-negative density `ρ_H ≥ 0`. -/
theorem quartic_oneCut_heatKernelDSq_general_eq_besselJ {β_sum g4 g2 a t : ℝ}
    (hβ : β_sum ≠ 0) (ha : 0 ≤ a) (ht : 0 < t) (hden : 6 * g4 * a ^ 4 - β_sum ≠ 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity β_sum g4 g2 a x) :
    measureHeatKernelDSq (quarticOneCutMeasure β_sum g4 g2 a) t =
      ∫ s in Ioi (0 : ℝ),
        (32 * a ^ 2 * Real.exp (-(s ^ 2) / 2) /
          (β_sum ^ 2 * Real.sqrt (2 * Real.pi) * t ^ 2 * s ^ 4)) *
          (-(Real.sqrt (2 * t) * s *
              (3 * g4 * a ^ 2 * (2 * g4 * a ^ 4 - β_sum) - β_sum * g2) *
              Real.besselJ 1 (Real.sqrt 2 * a * s * Real.sqrt t) /
              (6 * g4 * a ^ 4 - β_sum)) +
            6 * a * g4 * Real.besselJ 2 (Real.sqrt 2 * a * s * Real.sqrt t)) ^ 2 := by
  have : IsFiniteMeasure (quarticOneCutMeasure β_sum g4 g2 a) :=
    isFiniteMeasure_quarticOneCutMeasure β_sum g4 g2 a
  rw [measureHeatKernelDSq_eq_integral_cos_sq_of_symmetric
    (quarticOneCutMeasure β_sum g4 g2 a) (map_neg_quarticOneCutMeasure β_sum g4 g2 a) ht.le,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hξ : Real.sqrt (2 * t) * s ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hs_pos.ne'
  have hm : Measurable fun x ↦ ENNReal.ofReal (quarticOneCutDensity β_sum g4 g2 a x) :=
    (continuous_quarticOneCutDensity β_sum g4 g2 a).measurable.ennreal_ofReal
  have hint_cos : (∫ x, Real.cos (Real.sqrt (2 * t) * s * x)
        ∂quarticOneCutMeasure β_sum g4 g2 a) =
      ∫ x, Real.cos (Real.sqrt (2 * t) * s * x) * quarticOneCutDensity β_sum g4 g2 a x := by
    rw [quarticOneCutMeasure_apply, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hnonneg x), mul_comm]
  rw [hint_cos, quartic_oneCut_cos_transform_general hβ ha hξ hden]
  have harg : a * (Real.sqrt (2 * t) * s) = Real.sqrt 2 * a * s * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [harg]
  have hsq2t : (Real.sqrt (2 * t) * s) ^ 2 = 2 * t * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hneg_sq : ∀ A B : ℝ, (A - B) ^ 2 = (-A + B) ^ 2 := fun A B ↦ by ring
  rw [mul_pow, hneg_sq]
  have hdiv_sq : (8 * a / (β_sum * (Real.sqrt (2 * t) * s) ^ 2)) ^ 2 =
      16 * a ^ 2 / (β_sum ^ 2 * t ^ 2 * s ^ 4) := by
    rw [hsq2t]
    field_simp [hβ, ht.ne', hs_pos.ne']
    ring
  rw [hdiv_sq]
  field_simp [hβ, hpi, ht.ne', hs_pos.ne', hden]
  ring

/-- Normalized heat kernel `k_{D^2}(t)` (`t > 0`) in the quartic massless one-cut phase
specialized to `β + β_2 = 4`, matching the exact `J_1, J_2` integral display in Section 4.1:
`k_{D^2}(t) = ∫_0^∞ (2 a^2 e^{-s^2 / 2} / (√(2π) t^2 s^4)) *
(-√(2t) s (3 a^2 g_4 (a^4 g_4 - 2) - 2 g_2) J_1(√2 a s √t) / (3 a^4 g_4 - 2) +
6 a g_4 J_2(√2 a s √t))^2 ds`. -/
theorem quartic_oneCut_heatKernelDSq_eq_besselJ {g4 g2 a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hden : 3 * a ^ 4 * g4 - 2 ≠ 0) (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity 4 g4 g2 a x) :
    measureHeatKernelDSq (quarticOneCutMeasure 4 g4 g2 a) t =
      ∫ s in Ioi (0 : ℝ),
        (2 * a ^ 2 * Real.exp (-(s ^ 2) / 2) /
          (Real.sqrt (2 * Real.pi) * t ^ 2 * s ^ 4)) *
          (-(Real.sqrt (2 * t) * s *
              (3 * a ^ 2 * g4 * (a ^ 4 * g4 - 2) - 2 * g2) *
              Real.besselJ 1 (Real.sqrt 2 * a * s * Real.sqrt t) /
              (3 * a ^ 4 * g4 - 2)) +
            6 * a * g4 * Real.besselJ 2 (Real.sqrt 2 * a * s * Real.sqrt t)) ^ 2 := by
  have hden4 : 6 * g4 * a ^ 4 - 4 ≠ 0 := by
    have : 6 * g4 * a ^ 4 - 4 = 2 * (3 * a ^ 4 * g4 - 2) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hden
  rw [quartic_oneCut_heatKernelDSq_general_eq_besselJ (by norm_num : (4 : ℝ) ≠ 0)
    ha ht hden4 hnonneg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show 6 * g4 * a ^ 4 - 4 = 2 * (3 * a ^ 4 * g4 - 2) by ring]
  field_simp [hpi, ht.ne', hs_pos.ne', hden]
  ring

/-- Non-vacuity witness in the quartic massless one-cut phase at `β + β_2 = 4`, `g_4 = 1/3`,
`g_2 = -1/12`, `a = 1`: `12 g_4^2 a^8 + 48 g_4 a^4 + 16 g_2 a^2 - 16 = 0`,
`3 a^4 g_4 - 2 = -1 ≠ 0`, and `quarticOneCutDensity 4 (1/3) (-1/12) 1 x ≥ 0` for all `x`. -/
theorem quartic_oneCut_nonvacuous_witness :
    let g4 : ℝ := 1 / 3
    let g2 : ℝ := -1 / 12
    let a : ℝ := 1
    12 * g4 ^ 2 * a ^ 8 + 12 * 4 * g4 * a ^ 4 + 4 * 4 * g2 * a ^ 2 - 4 ^ 2 = 0 ∧
      3 * a ^ 4 * g4 - 2 ≠ 0 ∧
      (∀ x : ℝ, 0 ≤ quarticOneCutDensity 4 g4 g2 a x) := by
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [quarticOneCutDensity_apply, quarticOneCutSecondMoment_apply]
  have hpoly : (0 : ℝ) ≤ 8 * (1 / 3 : ℝ) * x ^ 2 + 4 * (1 / 3 : ℝ) * 1 ^ 2 +
      24 * (1 / 3 : ℝ) * ((2 * (1 / 3 : ℝ) * 1 ^ 6 + (-1 / 12 : ℝ) * 1 ^ 4) /
        (4 - 6 * (1 / 3 : ℝ) * 1 ^ 4)) + 4 * (-1 / 12 : ℝ) := by
    nlinarith [sq_nonneg x]
  have hpre : (0 : ℝ) ≤ 2 / (4 * Real.pi) := by positivity
  exact mul_nonneg (mul_nonneg hpre hpoly) (Real.sqrt_nonneg _)

end Papers.arxiv_2405_05056
