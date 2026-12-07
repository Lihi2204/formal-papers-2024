module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Sluchak, "Estimations of Fourier
   Coefficients For Controlled Distortion of a Periodic Function", arXiv:2412.10376 (v1),
   https://arxiv.org/abs/2412.10376v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Trigonometric Fourier Coefficient Bounds via Total Variation and Oscillation

This module formalizes the integral mean value decomposition and total-variation, piecewise-monotone
increment, and oscillation bounds for the real trigonometric Fourier coefficients `a_j(f)` and
`b_j(f)` on `[0, 2π]`.

## Main declarations

- `Papers.arxiv_2412_10376.oscillationOn`: oscillation `sup_{Icc a b} f - inf_{Icc a b} f`.
- `Papers.arxiv_2412_10376.integral_mul_eq_mul_integral_of_nonneg`: first mean value theorem for
  definite integrals against a nonnegative weight on `[a, b]`.
- `Papers.arxiv_2412_10376.realFourierCosCoeff_two_pi_eq_sum_quarter`: quarter-period integral
  decomposition of `a_j(f)` into `4j` subintervals `[π k / (2j), π (k + 1) / (2j)]`.
- `Papers.arxiv_2412_10376.exists_realFourierCosCoeff_eq_sum_sign`: alternating-sign sample
  representation of `a_j(f)` over `4j` quarter-period nodes.
- `Papers.arxiv_2412_10376.exists_realFourierCosCoeff_eq_sum_diff`: paired-difference
  representation of `a_j(f)` over `2j` half-period intervals `[π m / j, π (m + 1) / j]`.
- `Papers.arxiv_2412_10376.exists_abs_realFourierCosCoeff_le_sum_abs_diff`: triangle-inequality
  bound on `|a_j(f)|` by `2j` non-overlapping sample increments.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_eVariationOn_div`: total variation bound
  `|a_j(f)| ≤ V_0^{2π}(f) / (π j)`.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_integral_abs_deriv_div`: derivative-norm
  corollary `|a_j(f)| ≤ (∫_0^{2π} |f'(x)| dx) / (π j)`.
- `Papers.arxiv_2412_10376.IsPeriodicExtremumSubdivision`: `N ≥ 1` periodic extrema on `[0, 2π)`
  subdividing the circle into monotone/antitone arcs.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_sum_periodicExtrema_diffs`,
  `Papers.arxiv_2412_10376.abs_realFourierSinCoeff_le_sum_periodicExtrema_diffs`: periodic-extremum
  increment bounds `|a_j(f)|, |b_j(f)| ≤ (∑ Δ_k) / (π j)` with `N` periodic extrema on `[0, 2π)`
  (achieving `N = 2` on `Real.sin` via `sin_isPeriodicExtremumSubdivision_two`).
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_sum_lap_diffs`: non-periodic interval
  lap-subdivision variant `|a_j(f)| ≤ (∑ Δ_k) / (π j)` on `[0, 2π]`.
- `Papers.arxiv_2412_10376.abs_realFourierCosCoeff_le_two_div_pi_mul_oscillation`: oscillation
  bound `|a_j(f)| ≤ (2 / π) Δ(f)`.
- `Papers.arxiv_2412_10376.abs_realFourierSinCoeff_le_two_div_pi_mul_oscillation`,
  `Papers.arxiv_2412_10376.abs_realFourierSinCoeff_le_eVariationOn_div`,
  `Papers.arxiv_2412_10376.abs_realFourierSinCoeff_le_sum_lap_diffs`: analogous oscillation,
  total-variation, and interval lap-subdivision bounds for the sine Fourier coefficients `b_j(f)`.

## Source correspondence

Formalizes equations `(1)`--`(8)` and the corresponding sine coefficient assertions from
`FourierEstimate0.tex` (`arXiv:2412.10376v1`, lines 46--147).

## Formalization Notes

- For `2π`-periodic functions, Eq. `(7)` is formalized directly with `N` counting periodic extrema
  on `[0, 2π)` via `IsPeriodicExtremumSubdivision`
  (`abs_realFourierCosCoeff_le_sum_periodicExtrema_diffs` and
  `abs_realFourierSinCoeff_le_sum_periodicExtrema_diffs`), yielding the sharp count `N = 2` even
  when `0` is not an extremum (as witnessed by `sin_isPeriodicExtremumSubdivision_two`). The
  interval lap-subdivision bounds `abs_realFourierCosCoeff_le_sum_lap_diffs` and
  `abs_realFourierSinCoeff_le_sum_lap_diffs` via `Dynamics.IsLapSubdivision` on `[0, 2π]` are
  also retained (without requiring periodicity for cosine).
- In accordance with the paper's standing assumption of continuous `2π`-periodic functions of
  bounded variation, `abs_realFourierSinCoeff_le_eVariationOn_div`,
  `abs_realFourierSinCoeff_le_sum_periodicExtrema_diffs`, and
  `abs_realFourierSinCoeff_le_sum_lap_diffs` include `Function.Periodic f (2 * Real.pi)` and
  `Continuous f` (as non-periodic functions such as `f(x) = cos(x / 2)` on `[0, 2π]`, which has
  `V_0^{2π}(f) = 2` and `|b_1(f)| = 8 / (3π) > 2 / π = V_0^{2π}(f) / π`, violate the sine
  variation bound at `j = 1`), whereas the cosine and oscillation bounds hold under `ContinuousOn`
  alone.
- `toReal_eVariationOn_le_integral_abs_deriv` states the inequality `V_a^b(f) ≤ ∫_a^b |f'|` used
  for `abs_realFourierCosCoeff_le_integral_abs_deriv_div` under `HasDerivAt` and
  `IntervalIntegrable f'`.
-/

public section

namespace Papers.arxiv_2412_10376

open MeasureTheory Set Filter
open scoped Interval

/-- The oscillation `sup_{x ∈ [a, b]} f(x) - inf_{x ∈ [a, b]} f(x)` of a real-valued function on
the closed interval `[a, b]`. -/
@[expose] noncomputable def oscillationOn (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (f '' Icc a b) - sInf (f '' Icc a b)

lemma oscillationOn_def (f : ℝ → ℝ) (a b : ℝ) :
    oscillationOn f a b = sSup (f '' Icc a b) - sInf (f '' Icc a b) := rfl

/-- On `[a, b]` with `a ≤ b`, any two values of a continuous function differ by at most its
oscillation `oscillationOn f a b`. -/
theorem abs_sub_le_oscillationOn {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ oscillationOn f a b := by
  have hne : (f '' Icc a b).Nonempty := ⟨f x, mem_image_of_mem f hx⟩
  have hcomp : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hbdd_above : BddAbove (f '' Icc a b) := hcomp.bddAbove
  have hbdd_below : BddBelow (f '' Icc a b) := hcomp.bddBelow
  have hx_le : f x ≤ sSup (f '' Icc a b) := le_csSup hbdd_above (mem_image_of_mem f hx)
  have hx_ge : sInf (f '' Icc a b) ≤ f x := csInf_le hbdd_below (mem_image_of_mem f hx)
  have hy_le : f y ≤ sSup (f '' Icc a b) := le_csSup hbdd_above (mem_image_of_mem f hy)
  have hy_ge : sInf (f '' Icc a b) ≤ f y := csInf_le hbdd_below (mem_image_of_mem f hy)
  rw [oscillationOn_def, abs_le]
  constructor <;> linarith

/-- Oscillation on `[a, b]` is bounded above by `2 * M` whenever `|f x| ≤ M` on `[a, b]`. -/
theorem oscillationOn_le_two_mul_of_abs_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : ∀ x ∈ Icc a b, |f x| ≤ M) :
    oscillationOn f a b ≤ 2 * M := by
  have hne : (f '' Icc a b).Nonempty := ⟨f a, mem_image_of_mem f (left_mem_Icc.mpr hab)⟩
  have hsup : sSup (f '' Icc a b) ≤ M := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).2
  have hinf : -M ≤ sInf (f '' Icc a b) := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).1
  rw [oscillationOn_def]
  linarith

/-- First mean value theorem for definite integrals with a nonnegative weight: if `f` is continuous
on `[a, b]` (`a ≤ b`) and `g` is interval-integrable and nonnegative on `[a, b]`, then there exists
`c ∈ [a, b]` such that `∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x`. -/
theorem integral_mul_eq_mul_integral_of_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg_int : IntervalIntegrable g volume a b) (hg_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ c ∈ Icc a b, ∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x := by
  have hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    hg_int.continuousOn_mul (by rwa [uIcc_of_le hab])
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hf
  obtain ⟨xmax, hxmax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf
  have hIg_nonneg : 0 ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_nonneg hab hg_nonneg
  have h_lower : f xmin * ∫ x in a..b, g x ≤ ∫ x in a..b, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hg_int.const_mul _) hfg_int fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (hmin hx) (hg_nonneg x hx)
  have h_upper : ∫ x in a..b, f x * g x ≤ f xmax * ∫ x in a..b, g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hfg_int (hg_int.const_mul _) fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (hmax hx) (hg_nonneg x hx)
  rcases eq_or_lt_of_le hIg_nonneg with hIg0 | hIg_pos
  · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
    rw [← hIg0, mul_zero] at h_lower h_upper ⊢
    exact le_antisymm h_upper h_lower
  · set q := (∫ x in a..b, f x * g x) / ∫ x in a..b, g x
    have hq_mem : q ∈ Icc (f xmin) (f xmax) := by
      rw [mem_Icc]
      exact ⟨(le_div_iff₀ hIg_pos).mpr h_lower, (div_le_iff₀ hIg_pos).mpr h_upper⟩
    have hivt : Icc (f xmin) (f xmax) ⊆ f '' Icc a b :=
      Icc_subset_uIcc.trans
        ((intermediate_value_uIcc (hf.mono (uIcc_subset_Icc hxmin hxmax))).trans
          (image_mono (uIcc_subset_Icc hxmin hxmax)))
    obtain ⟨c, hc, hfc⟩ := hivt hq_mem
    refine ⟨c, hc, ?_⟩
    rw [hfc, div_mul_cancel₀ _ hIg_pos.ne']

/-- First mean value theorem for definite integrals with a nonpositive weight: if `f` is continuous
on `[a, b]` (`a ≤ b`) and `g` is interval-integrable and nonpositive on `[a, b]`, then there exists
`c ∈ [a, b]` such that `∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x`. -/
theorem integral_mul_eq_mul_integral_of_nonpos {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg_int : IntervalIntegrable g volume a b) (hg_nonpos : ∀ x ∈ Icc a b, g x ≤ 0) :
    ∃ c ∈ Icc a b, ∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x := by
  obtain ⟨c, hc, hceq⟩ := integral_mul_eq_mul_integral_of_nonneg hab hf hg_int.neg
    fun x hx ↦ neg_nonneg.mpr (hg_nonpos x hx)
  refine ⟨c, hc, ?_⟩
  have h1 : (∫ x in a..b, f x * (-g) x) = -(∫ x in a..b, f x * g x) := by
    simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]
  have h2 : (∫ x in a..b, (-g) x) = -(∫ x in a..b, g x) := by
    simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  rw [h1, h2, mul_neg] at hceq
  exact neg_inj.mp hceq

/-- First mean value theorem for definite integrals when the weight `g` has constant sign on
`[a, b]`. -/
theorem integral_mul_eq_mul_integral_of_const_sign {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg_int : IntervalIntegrable g volume a b)
    (hg_sign : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) :
    ∃ c ∈ Icc a b, ∫ x in a..b, f x * g x = f c * ∫ x in a..b, g x := by
  rcases hg_sign with hpos | hneg
  · exact integral_mul_eq_mul_integral_of_nonneg hab hf hg_int hpos
  · exact integral_mul_eq_mul_integral_of_nonpos hab hf hg_int hneg

private noncomputable def quarterNode (j k : ℕ) : ℝ :=
  Real.pi * (k : ℝ) / (2 * (j : ℝ))

private lemma quarterNode_zero (j : ℕ) : quarterNode j 0 = 0 := by
  simp [quarterNode]

private lemma quarterNode_four_mul {j : ℕ} (hj : j ≠ 0) :
    quarterNode j (4 * j) = 2 * Real.pi := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  simp only [quarterNode, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private lemma quarterNode_le_succ (j k : ℕ) :
    quarterNode j k ≤ quarterNode j (k + 1) := by
  unfold quarterNode
  gcongr
  exact Nat.cast_le.mpr (Nat.le_succ k)

private lemma quarterNode_mem_Icc_two_pi {j : ℕ} (hj : j ≠ 0) {k : ℕ} (hk : k ≤ 4 * j) :
    quarterNode j k ∈ Icc (0 : ℝ) (2 * Real.pi) := by
  constructor
  · unfold quarterNode; positivity
  · rw [← quarterNode_four_mul hj]
    unfold quarterNode
    gcongr

private lemma cos_mul_quarterNode_const_sign {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∀ x ∈ Icc (quarterNode j k) (quarterNode j (k + 1)), 0 ≤ Real.cos ((j : ℝ) * x)) ∨
    (∀ x ∈ Icc (quarterNode j k) (quarterNode j (k + 1)), Real.cos ((j : ℝ) * x) ≤ 0) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_arg : ∀ x ∈ Icc (quarterNode j k) (quarterNode j (k + 1)),
      (j : ℝ) * x ∈ Icc ((k : ℝ) * (Real.pi / 2)) (((k : ℝ) + 1) * (Real.pi / 2)) := by
    intro x hx
    unfold quarterNode at hx
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hx.1 hj_pos.le
      have h2 : (j : ℝ) * (Real.pi * (k : ℝ) / (2 * (j : ℝ))) = (k : ℝ) * (Real.pi / 2) := by
        field_simp
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hx.2 hj_pos.le
      have h2 : (j : ℝ) * (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (j : ℝ))) =
          ((k : ℝ) + 1) * (Real.pi / 2) := by
        push_cast; field_simp
      linarith
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · left
    intro x hx
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hy := h_arg x hx
    have hlo : ((4 * m : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * x) = Real.cos ((j : ℝ) * x - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo, Real.pi_pos], by linarith [hy.2, hhi]⟩
  · right
    intro x hx
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
    have hy := h_arg x hx
    have hlo : ((4 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * x) = Real.cos ((j : ℝ) * x - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [hy.1, hlo]) (by linarith [hy.2, hhi, Real.pi_pos])
  · right
    intro x hx
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
    have hy := h_arg x hx
    have hlo : ((4 * m + 2 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 2 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        3 * Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * x) = Real.cos ((j : ℝ) * x - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    have hcos_neg : Real.cos ((j : ℝ) * x - (m : ℝ) * (2 * Real.pi)) =
        -Real.cos ((j : ℝ) * x - (m : ℝ) * (2 * Real.pi) - Real.pi) := by
      rw [Real.cos_sub_pi, neg_neg]
    rw [hcos_neg, Right.neg_nonpos_iff]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo, Real.pi_pos], by linarith [hy.2, hhi]⟩
  · left
    intro x hx
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := ⟨k / 4, by omega⟩
    have hy := h_arg x hx
    have hlo : ((4 * m + 3 : ℕ) : ℝ) * (Real.pi / 2) =
        -(Real.pi / 2) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 3 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * x) =
        Real.cos ((j : ℝ) * x - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      have h := Real.cos_add_int_mul_two_pi
        ((j : ℝ) * x - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) (m + 1)
      push_cast at h
      simpa using h
    rw [hper]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo], by linarith [hy.2, hhi, Real.pi_pos]⟩

private lemma sin_int_mul_two_pi' (m : ℤ) : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
  simpa using Real.sin_add_int_mul_two_pi 0 m

private lemma sin_nat_mul_pi_div_two (k : ℕ) :
    Real.sin ((k : ℝ) * (Real.pi / 2)) =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hm : (4 * m) % 4 = 0 := by omega
    simp only [hm]
    norm_num
    have harg : (4 * (m : ℝ)) * (Real.pi / 2) = ((m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, sin_int_mul_two_pi']
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
    have hm : (4 * m + 1) % 4 = 1 := by omega
    simp only [hm, ↓reduceIte]
    have harg : ((4 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, ← Int.cast_natCast, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
    have hm : (4 * m + 2) % 4 = 2 := by omega
    simp only [hm]
    norm_num
    have harg : (4 * (m : ℝ) + 2) * (Real.pi / 2) =
        Real.pi + ((m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := ⟨k / 4, by omega⟩
    have hm : (4 * m + 3) % 4 = 3 := by omega
    simp only [hm, OfNat.ofNat_ne_one, ↓reduceIte]
    have harg : ((4 * m + 3 : ℕ) : ℝ) * (Real.pi / 2) =
        -(Real.pi / 2) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, ← Int.cast_natCast, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

private lemma sin_succ_sub_sin_quarter (k : ℕ) :
    Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) - Real.sin ((k : ℝ) * (Real.pi / 2)) =
      (-1 : ℝ) ^ ((k + 1) / 2) := by
  rw [sin_nat_mul_pi_div_two (k + 1), sin_nat_mul_pi_div_two k]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hm1 : (4 * m + 1) % 4 = 1 := by omega
    have hm0 : (4 * m) % 4 = 0 := by omega
    have hpow : (4 * m + 1) / 2 = 2 * m := by omega
    simp [hm1, hm0, hpow, pow_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
    have hm2 : (4 * m + 1 + 1) % 4 = 2 := by omega
    have hm1 : (4 * m + 1) % 4 = 1 := by omega
    have hpow : (4 * m + 1 + 1) / 2 = 2 * m + 1 := by omega
    simp [hm2, hm1, hpow, pow_add, pow_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
    have hm3 : (4 * m + 2 + 1) % 4 = 3 := by omega
    have hm2 : (4 * m + 2) % 4 = 2 := by omega
    have hpow : (4 * m + 2 + 1) / 2 = 2 * m + 1 := by omega
    simp [hm3, hm2, hpow, pow_add, pow_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := ⟨k / 4, by omega⟩
    have hm4 : (4 * m + 3 + 1) % 4 = 0 := by omega
    have hm3 : (4 * m + 3) % 4 = 3 := by omega
    have hpow : (4 * m + 3 + 1) / 2 = 2 * (m + 1) := by omega
    simp [hm4, hm3, hpow, pow_mul]

private lemma integral_cos_quarter {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∫ x in quarterNode j k..quarterNode j (k + 1), Real.cos ((j : ℝ) * x) =
      (-1 : ℝ) ^ ((k + 1) / 2) / (j : ℝ) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ x ∈ uIcc (quarterNode j k) (quarterNode j (k + 1)),
      HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t) / (j : ℝ)) (Real.cos ((j : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (j : ℝ) * t) (j : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (j : ℝ)
    have h2 : HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t))
        (Real.cos ((j : ℝ) * x) * (j : ℝ)) x :=
      Real.hasDerivAt_sin ((j : ℝ) * x) |>.comp x h1
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hjr] using h2.div_const (j : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h_upper : (j : ℝ) * quarterNode j (k + 1) = ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
    unfold quarterNode; field_simp
  have h_lower : (j : ℝ) * quarterNode j k = (k : ℝ) * (Real.pi / 2) := by
    unfold quarterNode; field_simp
  rw [h_upper, h_lower, ← sub_div, sin_succ_sub_sin_quarter]

private lemma sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), g k = ∑ i ∈ Finset.range m, (g (2 * i) + g (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma fourierFreq_two_pi (j : ℕ) :
    FourierSeries.fourierFreq (2 * Real.pi) j = (j : ℝ) := by
  rw [FourierSeries.fourierFreq_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma realFourierCosCoeff_two_pi_eq (f : ℝ → ℝ) (j : ℕ) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi) f j =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos ((j : ℝ) * x) := by
  rw [FourierSeries.realFourierCosCoeff_def, fourierFreq_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1
  field_simp

private lemma realFourierSinCoeff_two_pi_eq (f : ℝ → ℝ) (j : ℕ) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi) f j =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin ((j : ℝ) * x) := by
  rw [FourierSeries.realFourierSinCoeff_def, fourierFreq_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1
  field_simp

/-- Quarter-period decomposition of the `j`-th cosine Fourier coefficient on `[0, 2π]` into `4j`
subintervals `[π k / (2j), π (k + 1) / (2j)]`. -/
theorem realFourierCosCoeff_two_pi_eq_sum_quarter {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    FourierSeries.realFourierCosCoeff (2 * Real.pi) f j =
      (1 / Real.pi) * ∑ k ∈ Finset.range (4 * j),
        ∫ x in (Real.pi * (k : ℝ) / (2 * (j : ℝ)))..
          (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (j : ℝ))),
          f x * Real.cos ((j : ℝ) * x) := by
  rw [realFourierCosCoeff_two_pi_eq]
  congr 1
  have h_int : IntervalIntegrable (fun x ↦ f x * Real.cos ((j : ℝ) * x))
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact hf.mul (Continuous.continuousOn (by fun_prop))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ f x * Real.cos ((j : ℝ) * x)) (a := quarterNode j) (n := 4 * j)
    (fun k hk ↦ by
      refine h_int.mono_set ?_
      rw [uIcc_of_le (quarterNode_le_succ j k), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
        (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2)
  rw [quarterNode_zero, quarterNode_four_mul (by omega)] at hsum
  exact hsum.symm

/-- Alternating-sign sample representation of `a_j(f)` over `4j` quarter-period nodes
`x_k ∈ [π k / (2j), π (k + 1) / (2j)]`. -/
theorem exists_realFourierCosCoeff_eq_sum_sign {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ x : ℕ → ℝ,
      (∀ k < 4 * j, x k ∈ Icc (Real.pi * (k : ℝ) / (2 * (j : ℝ)))
        (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (j : ℝ)))) ∧
      FourierSeries.realFourierCosCoeff (2 * Real.pi) f j =
        (1 / (Real.pi * (j : ℝ))) * ∑ k ∈ Finset.range (4 * j),
          (-1 : ℝ) ^ ((k + 1) / 2) * f (x k) := by
  have hstep : ∀ k < 4 * j, ∃ xk ∈ Icc (quarterNode j k) (quarterNode j (k + 1)),
      ∫ t in quarterNode j k..quarterNode j (k + 1), f t * Real.cos ((j : ℝ) * t) =
        (-1 : ℝ) ^ ((k + 1) / 2) * f xk / (j : ℝ) := by
    intro k hk
    have hsub : Icc (quarterNode j k) (quarterNode j (k + 1)) ⊆ Icc (0 : ℝ) (2 * Real.pi) :=
      Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
        (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2
    obtain ⟨xk, hxk, hmv⟩ := integral_mul_eq_mul_integral_of_const_sign
      (quarterNode_le_succ j k) (hf.mono hsub)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (cos_mul_quarterNode_const_sign hj k)
    refine ⟨xk, hxk, ?_⟩
    rw [hmv, integral_cos_quarter hj k]
    ring
  choose x hx_mem hx_eq using fun k (hk : k < 4 * j) ↦ hstep k hk
  refine ⟨fun k ↦ if hk : k < 4 * j then x k hk else 0, ?_, ?_⟩
  · intro k hk
    simpa [hk, quarterNode] using hx_mem k hk
  · rw [realFourierCosCoeff_two_pi_eq_sum_quarter hf hj]
    have hsum : ∑ k ∈ Finset.range (4 * j),
        ∫ t in quarterNode j k..quarterNode j (k + 1), f t * Real.cos ((j : ℝ) * t) =
        (∑ k ∈ Finset.range (4 * j),
          (-1 : ℝ) ^ ((k + 1) / 2) * f (if hk : k < 4 * j then x k hk else 0)) / (j : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < 4 * j := Finset.mem_range.mp hk
      simp only [hk', ↓reduceDIte]
      exact hx_eq k hk'
    change (1 / Real.pi) * ∑ k ∈ Finset.range (4 * j),
      ∫ t in quarterNode j k..quarterNode j (k + 1), f t * Real.cos ((j : ℝ) * t) = _
    rw [hsum]
    ring

/-- Paired-difference representation of `a_j(f)` over `2j` half-period intervals
`[π m / j, π (m + 1) / j]` with ordered sample nodes `x_{2m} ≤ x_{2m+1}`. -/
theorem exists_realFourierCosCoeff_eq_sum_diff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ x : ℕ → ℝ,
      (∀ k < 4 * j, x k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      MonotoneOn x {k | k < 4 * j} ∧
      (∀ m < 2 * j,
        x (2 * m) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
        x (2 * m + 1) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ))) ∧
      FourierSeries.realFourierCosCoeff (2 * Real.pi) f j =
        (1 / (Real.pi * (j : ℝ))) * ∑ m ∈ Finset.range (2 * j),
          (-1 : ℝ) ^ m * (f (x (2 * m)) - f (x (2 * m + 1))) := by
  obtain ⟨x, hx_mem, hcoeff⟩ := exists_realFourierCosCoeff_eq_sum_sign hf hj
  have hx_mem' : ∀ k < 4 * j, x k ∈ Icc (quarterNode j k) (quarterNode j (k + 1)) := hx_mem
  have hx_mono : MonotoneOn x {k | k < 4 * j} := by
    intro a ha b hb hab
    have hstep_le : ∀ n, n + 1 < 4 * j → x n ≤ x (n + 1) := by
      intro n hn
      exact (hx_mem' n (by omega)).2.trans (hx_mem' (n + 1) hn).1
    have hb' : b < 4 * j := hb
    clear ha hb
    induction hab with
    | refl => exact le_rfl
    | @step d hle ih =>
      exact (ih (by omega)).trans (hstep_le d hb')
  refine ⟨x, ?_, hx_mono, ?_, ?_⟩
  · intro k hk
    exact Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
      (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2 (hx_mem' k hk)
  · intro m hm
    have hjr : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow : Real.pi * (m : ℝ) / (j : ℝ) = quarterNode j (2 * m) := by
      unfold quarterNode; push_cast; field_simp
    have hhigh : Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ) = quarterNode j (2 * m + 1 + 1) := by
      unfold quarterNode; push_cast; field_simp; ring
    rw [hlow, hhigh]
    exact ⟨⟨(hx_mem' (2 * m) (by omega)).1,
        (hx_mem' (2 * m) (by omega)).2.trans (quarterNode_le_succ j (2 * m + 1))⟩,
      ⟨(quarterNode_le_succ j (2 * m)).trans (hx_mem' (2 * m + 1) (by omega)).1,
        (hx_mem' (2 * m + 1) (by omega)).2⟩⟩
  · rw [hcoeff]
    congr 1
    have h4j : 4 * j = 2 * (2 * j) := by ring
    rw [h4j, sum_range_two_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hev : (2 * m + 1) / 2 = m := by omega
    have hodd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hev, hodd, pow_succ]
    ring

/-- Triangle-inequality bound on `|a_j(f)|` by the sum of `2j` non-overlapping sample increments
with paired nodes localized to `[π m / j, π (m + 1) / j]`. -/
theorem exists_abs_realFourierCosCoeff_le_sum_abs_diff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ x : ℕ → ℝ,
      (∀ k < 4 * j, x k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      MonotoneOn x {k | k < 4 * j} ∧
      (∀ m < 2 * j,
        x (2 * m) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
        x (2 * m + 1) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ))) ∧
      |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
        (1 / (Real.pi * (j : ℝ))) * ∑ m ∈ Finset.range (2 * j),
          |f (x (2 * m)) - f (x (2 * m + 1))| := by
  obtain ⟨x, hx_mem, hx_mono, hx_sub, hcoeff⟩ := exists_realFourierCosCoeff_eq_sum_diff hf hj
  refine ⟨x, hx_mem, hx_mono, hx_sub, ?_⟩
  rw [hcoeff, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Total variation bound for the `j`-th cosine Fourier coefficient on `[0, 2π]`:
`|a_j(f)| ≤ V_0^{2π}(f) / (π j)`. -/
theorem abs_realFourierCosCoeff_le_eVariationOn_div {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (hbv : BoundedVariationOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (eVariationOn f (Icc (0 : ℝ) (2 * Real.pi))).toReal / (Real.pi * (j : ℝ)) := by
  obtain ⟨x, hx_mem, hx_mono, _, hbound⟩ := exists_abs_realFourierCosCoeff_le_sum_abs_diff hf hj
  refine hbound.trans ?_
  rw [one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsum_edist : (∑ m ∈ Finset.range (2 * j),
      edist (f (x (2 * m + 1))) (f (x (2 * m)))) ≤
      eVariationOn f (Icc (0 : ℝ) (2 * Real.pi)) := by
    have hfull := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := Icc (0 : ℝ) (2 * Real.pi))
      (n := 4 * j - 1) (u := x)
      (fun a ha b hb hab ↦ hx_mono (by rw [mem_Iic] at ha; change a < 4 * j; omega)
        (by rw [mem_Iic] at hb; change b < 4 * j; omega) hab)
      (fun i hi ↦ hx_mem i (by omega))
    have hsub_sum : (∑ m ∈ Finset.range (2 * j), edist (f (x (2 * m + 1))) (f (x (2 * m)))) ≤
        ∑ i ∈ Finset.range (4 * j - 1), edist (f (x (i + 1))) (f (x i)) := by
      have h_inj : ∀ m ∈ Finset.range (2 * j), 2 * m ∈ Finset.range (4 * j - 1) := by
        intro m hm
        rw [Finset.mem_range] at hm ⊢
        omega
      calc
        ∑ m ∈ Finset.range (2 * j), edist (f (x (2 * m + 1))) (f (x (2 * m))) =
            ∑ i ∈ (Finset.range (2 * j)).image (fun m ↦ 2 * m),
              edist (f (x (i + 1))) (f (x i)) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
        _ ≤ ∑ i ∈ Finset.range (4 * j - 1), edist (f (x (i + 1))) (f (x i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ bot_le
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
          exact h_inj m hm
    exact hsub_sum.trans hfull
  have hreal := ENNReal.toReal_mono hbv hsum_edist
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hreal
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm]
    using hreal

private lemma eVariationOn_le_ofReal_integral_abs_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ x in a..b, |f' x|) := by
  have hf'_abs : IntervalIntegrable (fun x ↦ |f' x|) volume a b := hf'.abs
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hu_le : ∀ i < n, u i ≤ u (i + 1) := fun i hi ↦
    (hu_mono hi.le hi (Nat.lt_succ_self i)).le
  have hstep : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (∫ x in u i..u (i + 1), |f' x|) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hui : u i ∈ Icc a b := hu_mem i (by simp; omega)
    have hui1 : u (i + 1) ∈ Icc a b := hu_mem (i + 1) (by simp; omega)
    have hsub : uIcc (u i) (u (i + 1)) ⊆ Icc a b := by
      rw [uIcc_of_le (hu_le i (by omega))]
      exact Icc_subset_Icc hui.1 hui1.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hf x (hsub hx))
      (hf'.mono_set (by rwa [uIcc_of_le hab]))
    rw [edist_dist, Real.dist_eq, ← hftc]
    refine ENNReal.ofReal_le_ofReal ?_
    exact intervalIntegral.abs_integral_le_integral_abs (hu_le i (by omega))
  have hsum_le : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
      ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ x in u i..u (i + 1), |f' x|) :=
    Finset.sum_le_sum hstep
  refine hsum_le.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ intervalIntegral.integral_nonneg
    (hu_le i (by rw [Finset.mem_range] at hi; omega)) (fun _ _ ↦ abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ |f' x|) (a := u) (n := n) fun k hk ↦ by
      refine hf'_abs.mono_set ?_
      rw [uIcc_of_le (hu_le k (by omega)), uIcc_of_le hab]
      exact Icc_subset_Icc (hu_mem k (by simp; omega)).1 (hu_mem (k + 1) (by simp; omega)).2
  rw [hadj]
  cases n with
  | zero =>
    simp only [intervalIntegral.integral_same]
    exact intervalIntegral.integral_nonneg hab (fun _ _ ↦ abs_nonneg _)
  | succ m =>
    have hu0 : a ≤ u 0 := (hu_mem 0 (by simp)).1
    have hum : u (m + 1) ≤ b := (hu_mem (m + 1) (by simp)).2
    have hu0m : u 0 ≤ u (m + 1) := (hu_mono (by simp) (by simp) (Nat.zero_lt_succ m)).le
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hf'_abs.mono_set
        (by rw [uIcc_of_le hu0, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (hu0m.trans hum)))
      (hf'_abs.mono_set
        (by rw [uIcc_of_le hu0m, uIcc_of_le hab]; exact Icc_subset_Icc hu0 hum))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hf'_abs.mono_set
        (by rw [uIcc_of_le (hu0.trans hu0m), uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hum))
      (hf'_abs.mono_set
        (by rw [uIcc_of_le hum, uIcc_of_le hab]; exact Icc_subset_Icc (hu0.trans hu0m) le_rfl))
    have hn1 : 0 ≤ ∫ x in a..u 0, |f' x| :=
      intervalIntegral.integral_nonneg hu0 (fun _ _ ↦ abs_nonneg _)
    have hn2 : 0 ≤ ∫ x in u (m + 1)..b, |f' x| :=
      intervalIntegral.integral_nonneg hum (fun _ _ ↦ abs_nonneg _)
    linarith

/-- Upper bound on total variation over `[a, b]` by the `L¹` integral of the derivative `|f'|`. -/
theorem toReal_eVariationOn_le_integral_abs_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    (eVariationOn f (Icc a b)).toReal ≤ ∫ x in a..b, |f' x| :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eVariationOn_le_ofReal_integral_abs_deriv hab hf hf')).trans_eq
    (ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab (fun _ _ ↦ abs_nonneg _)))

/-- Derivative-norm corollary for the `j`-th cosine Fourier coefficient: if `f` is differentiable on
`[0, 2π]` with interval-integrable derivative `f'`, then
`|a_j(f)| ≤ (∫_0^{2π} |f'(x)| dx) / (π j)`. -/
theorem abs_realFourierCosCoeff_le_integral_abs_deriv_div {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume 0 (2 * Real.pi)) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), |f' x|) / (Real.pi * (j : ℝ)) := by
  have hcont : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hbv : BoundedVariationOn f (Icc (0 : ℝ) (2 * Real.pi)) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eVariationOn_le_ofReal_integral_abs_deriv (by positivity) hf hf')
  refine (abs_realFourierCosCoeff_le_eVariationOn_div hcont hbv hj).trans ?_
  exact div_le_div_of_nonneg_right
    (toReal_eVariationOn_le_integral_abs_deriv (by positivity) hf hf') (by positivity)

/-- Extremal-increment bound for the `j`-th cosine Fourier coefficient: if `s : Fin (N + 1) → ℝ`
is a lap subdivision of `[0, 2π]` for a continuous function `f`, then
`|a_j(f)| ≤ (∑ i : Fin N, |f (s i.succ) - f (s i.castSucc)|) / (π j)`. -/
theorem abs_realFourierCosCoeff_le_sum_lap_diffs {N : ℕ} {f : ℝ → ℝ} {s : Fin (N + 1) → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (hs : Dynamics.IsLapSubdivision f 0 (2 * Real.pi) s) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (∑ i : Fin N, |f (s i.succ) - f (s i.castSucc)|) / (Real.pi * (j : ℝ)) := by
  refine (abs_realFourierCosCoeff_le_eVariationOn_div hf hs.boundedVariationOn hj).trans ?_
  rw [Dynamics.eVariationOn_eq_sum_of_isLapSubdivision hs,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), le_rfl]

/-- Oscillation bound for the `j`-th cosine Fourier coefficient on `[0, 2π]`:
`|a_j(f)| ≤ (2 / π) * oscillationOn f 0 (2 * π)`. -/
theorem abs_realFourierCosCoeff_le_two_div_pi_mul_oscillation {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (2 / Real.pi) * oscillationOn f 0 (2 * Real.pi) := by
  obtain ⟨x, hx_mem, _, _, hbound⟩ := exists_abs_realFourierCosCoeff_le_sum_abs_diff hf hj
  refine hbound.trans ?_
  have hsum : ∑ m ∈ Finset.range (2 * j), |f (x (2 * m)) - f (x (2 * m + 1))| ≤
      (2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi) := by
    calc
      ∑ m ∈ Finset.range (2 * j), |f (x (2 * m)) - f (x (2 * m + 1))| ≤
          ∑ _m ∈ Finset.range (2 * j), oscillationOn f 0 (2 * Real.pi) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        exact abs_sub_le_oscillationOn hf (hx_mem (2 * m) (by omega))
          (hx_mem (2 * m + 1) (by omega))
      _ = (2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi) := by
        simp [Nat.cast_mul, Nat.cast_ofNat]
  calc
    (1 / (Real.pi * (j : ℝ))) * ∑ m ∈ Finset.range (2 * j), |f (x (2 * m)) - f (x (2 * m + 1))| ≤
        (1 / (Real.pi * (j : ℝ))) * ((2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 / Real.pi) * oscillationOn f 0 (2 * Real.pi) := by
      have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

private lemma sin_mul_eq_cos_mul_sub {j : ℕ} (hj : j ≠ 0) (x : ℝ) :
    Real.sin ((j : ℝ) * x) = Real.cos ((j : ℝ) * (x - Real.pi / (2 * (j : ℝ)))) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  have harg : (j : ℝ) * (x - Real.pi / (2 * (j : ℝ))) = (j : ℝ) * x - Real.pi / 2 := by
    field_simp
  rw [harg, Real.cos_sub_pi_div_two]

private lemma sin_mul_quarterNode_const_sign {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∀ x ∈ Icc (quarterNode j k) (quarterNode j (k + 1)), 0 ≤ Real.sin ((j : ℝ) * x)) ∨
    (∀ x ∈ Icc (quarterNode j k) (quarterNode j (k + 1)), Real.sin ((j : ℝ) * x) ≤ 0) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases k with _ | k'
  · left
    intro x hx
    rw [quarterNode_zero] at hx
    have h1 : 0 ≤ (j : ℝ) * x := mul_nonneg (Nat.cast_nonneg j) hx.1
    have h2 : (j : ℝ) * x ≤ Real.pi := by
      have hmul := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg j)
      have heq : (j : ℝ) * quarterNode j 1 = Real.pi / 2 := by
        unfold quarterNode; push_cast; field_simp
      linarith [Real.pi_pos]
    exact Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩
  · have hshift_mem : ∀ x ∈ Icc (quarterNode j (k' + 1)) (quarterNode j (k' + 1 + 1)),
        x - Real.pi / (2 * (j : ℝ)) ∈ Icc (quarterNode j k') (quarterNode j (k' + 1)) := by
      intro x hx
      unfold quarterNode at hx ⊢
      have h0 : Real.pi * ((k' + 1 : ℕ) : ℝ) / (2 * (j : ℝ)) - Real.pi / (2 * (j : ℝ)) =
          Real.pi * (k' : ℝ) / (2 * (j : ℝ)) := by push_cast; field_simp; ring
      have h1 : Real.pi * ((k' + 1 + 1 : ℕ) : ℝ) / (2 * (j : ℝ)) - Real.pi / (2 * (j : ℝ)) =
          Real.pi * ((k' + 1 : ℕ) : ℝ) / (2 * (j : ℝ)) := by push_cast; field_simp; ring
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases cos_mul_quarterNode_const_sign hj k' with hpos | hneg
    · left
      intro x hx
      rw [sin_mul_eq_cos_mul_sub (by omega)]
      exact hpos _ (hshift_mem x hx)
    · right
      intro x hx
      rw [sin_mul_eq_cos_mul_sub (by omega)]
      exact hneg _ (hshift_mem x hx)

private lemma integral_sin_quarter {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∫ x in quarterNode j k..quarterNode j (k + 1), Real.sin ((j : ℝ) * x) =
      (-1 : ℝ) ^ (k / 2) / (j : ℝ) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [sin_mul_eq_cos_mul_sub (by omega : j ≠ 0)]
  rw [intervalIntegral.integral_comp_sub_right
    (fun u ↦ Real.cos ((j : ℝ) * u)) (Real.pi / (2 * (j : ℝ)))]
  rcases k with _ | k'
  · have h0 : quarterNode j 0 - Real.pi / (2 * (j : ℝ)) = -(Real.pi / (2 * (j : ℝ))) := by
      simp [quarterNode]
    have h1 : quarterNode j 1 - Real.pi / (2 * (j : ℝ)) = 0 := by
      simp [quarterNode]
    rw [h0, h1]
    have hderiv : ∀ u ∈ uIcc (-(Real.pi / (2 * (j : ℝ)))) 0,
        HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t) / (j : ℝ)) (Real.cos ((j : ℝ) * u)) u := by
      intro u _
      have h1' : HasDerivAt (fun t ↦ (j : ℝ) * t) (j : ℝ) u := by
        simpa using (hasDerivAt_id u).const_mul (j : ℝ)
      have h2' : HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t))
          (Real.cos ((j : ℝ) * u) * (j : ℝ)) u :=
        Real.hasDerivAt_sin ((j : ℝ) * u) |>.comp u h1'
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hjr] using h2'.div_const (j : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have harg : (j : ℝ) * -(Real.pi / (2 * (j : ℝ))) = -(Real.pi / 2) := by field_simp
    rw [mul_zero, Real.sin_zero, zero_div, harg, Real.sin_neg, Real.sin_pi_div_two]
    simp only [Nat.zero_div, pow_zero]
    ring
  · have h0 : quarterNode j (k' + 1) - Real.pi / (2 * (j : ℝ)) = quarterNode j k' := by
      unfold quarterNode; push_cast; field_simp; ring
    have h1 : quarterNode j (k' + 1 + 1) - Real.pi / (2 * (j : ℝ)) = quarterNode j (k' + 1) := by
      unfold quarterNode; push_cast; field_simp; ring
    rw [h0, h1, integral_cos_quarter hj k']

private lemma sum_range_four_mul (g : ℕ → ℝ) (j : ℕ) :
    ∑ k ∈ Finset.range (4 * j), g k =
      ∑ m ∈ Finset.range j, (g (4 * m) + g (4 * m + 1) + g (4 * m + 2) + g (4 * m + 3)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- Oscillation bound for the `j`-th sine Fourier coefficient on `[0, 2π]`:
`|b_j(f)| ≤ (2 / π) * oscillationOn f 0 (2 * π)`. -/
theorem abs_realFourierSinCoeff_le_two_div_pi_mul_oscillation {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierSinCoeff (2 * Real.pi) f j| ≤
      (2 / Real.pi) * oscillationOn f 0 (2 * Real.pi) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h_int : IntervalIntegrable (fun x ↦ f x * Real.sin ((j : ℝ) * x))
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    exact hf.mul (Continuous.continuousOn (by fun_prop))
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ f x * Real.sin ((j : ℝ) * x)) (a := quarterNode j) (n := 4 * j)
    (fun k hk ↦ by
      refine h_int.mono_set ?_
      rw [uIcc_of_le (quarterNode_le_succ j k), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
        (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2)
  rw [quarterNode_zero, quarterNode_four_mul (by omega)] at hsplit
  have hstep : ∀ k < 4 * j, ∃ yk ∈ Icc (quarterNode j k) (quarterNode j (k + 1)),
      ∫ t in quarterNode j k..quarterNode j (k + 1), f t * Real.sin ((j : ℝ) * t) =
        (-1 : ℝ) ^ (k / 2) * f yk / (j : ℝ) := by
    intro k hk
    have hsub : Icc (quarterNode j k) (quarterNode j (k + 1)) ⊆ Icc (0 : ℝ) (2 * Real.pi) :=
      Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
        (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2
    obtain ⟨yk, hyk, hmv⟩ := integral_mul_eq_mul_integral_of_const_sign
      (quarterNode_le_succ j k) (hf.mono hsub)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (sin_mul_quarterNode_const_sign hj k)
    refine ⟨yk, hyk, ?_⟩
    rw [hmv, integral_sin_quarter hj k]
    ring
  choose y hy_mem hy_eq using fun k (hk : k < 4 * j) ↦ hstep k hk
  let z : ℕ → ℝ := fun k ↦ if hk : k < 4 * j then y k hk else 0
  have hz_mem : ∀ k < 4 * j, z k ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    intro k hk
    dsimp [z]
    simp only [hk, ↓reduceDIte]
    exact Icc_subset_Icc (quarterNode_mem_Icc_two_pi (by omega) (by omega)).1
      (quarterNode_mem_Icc_two_pi (by omega) (by omega)).2 (hy_mem k hk)
  rw [realFourierSinCoeff_two_pi_eq, ← hsplit, abs_mul, abs_of_pos (by positivity)]
  have hsum : ∑ k ∈ Finset.range (4 * j),
      ∫ t in quarterNode j k..quarterNode j (k + 1), f t * Real.sin ((j : ℝ) * t) =
      (1 / (j : ℝ)) * ∑ m ∈ Finset.range j,
        ((f (z (4 * m)) - f (z (4 * m + 2))) + (f (z (4 * m + 1)) - f (z (4 * m + 3)))) := by
    rw [sum_range_four_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < j := Finset.mem_range.mp hm
    have hk0 : 4 * m < 4 * j := by omega
    have hk1 : 4 * m + 1 < 4 * j := by omega
    have hk2 : 4 * m + 2 < 4 * j := by omega
    have hk3 : 4 * m + 3 < 4 * j := by omega
    rw [hy_eq (4 * m) hk0, hy_eq (4 * m + 1) hk1, hy_eq (4 * m + 2) hk2, hy_eq (4 * m + 3) hk3]
    have hp0 : (4 * m) / 2 = 2 * m := by omega
    have hp1 : (4 * m + 1) / 2 = 2 * m := by omega
    have hp2 : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    have hp3 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    dsimp [z]
    simp only [hk0, hk1, hk2, hk3, ↓reduceDIte, hp0, hp1, hp2, hp3, pow_add, pow_mul]
    ring
  rw [hsum, abs_mul, abs_of_pos (by positivity)]
  have h_abs_sum : |∑ m ∈ Finset.range j,
      ((f (z (4 * m)) - f (z (4 * m + 2))) + (f (z (4 * m + 1)) - f (z (4 * m + 3))))| ≤
      (2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ m ∈ Finset.range j,
          |(f (z (4 * m)) - f (z (4 * m + 2))) + (f (z (4 * m + 1)) - f (z (4 * m + 3)))| ≤
          ∑ _m ∈ Finset.range j, (2 * oscillationOn f 0 (2 * Real.pi)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm' : m < j := Finset.mem_range.mp hm
        refine (abs_add_le _ _).trans ?_
        have h1 := abs_sub_le_oscillationOn hf (hz_mem (4 * m) (by omega))
          (hz_mem (4 * m + 2) (by omega))
        have h2 := abs_sub_le_oscillationOn hf (hz_mem (4 * m + 1) (by omega))
          (hz_mem (4 * m + 3) (by omega))
        linarith
      _ = (2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi) := by
        simp
        ring
  calc
    1 / Real.pi * ((1 / (j : ℝ)) * |∑ m ∈ Finset.range j,
        ((f (z (4 * m)) - f (z (4 * m + 2))) + (f (z (4 * m + 1)) - f (z (4 * m + 3))))|) ≤
        1 / Real.pi * ((1 / (j : ℝ)) * ((2 * (j : ℝ)) * oscillationOn f 0 (2 * Real.pi))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_abs_sum (by positivity))
        (by positivity)
    _ = (2 / Real.pi) * oscillationOn f 0 (2 * Real.pi) := by
      field_simp

private lemma realFourierSinCoeff_eq_cosCoeff_shift {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) {j : ℕ} (hj : 1 ≤ j) :
    FourierSeries.realFourierSinCoeff (2 * Real.pi) f j =
      FourierSeries.realFourierCosCoeff (2 * Real.pi)
        (fun u ↦ f (u + Real.pi / (2 * (j : ℝ)))) j := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [realFourierSinCoeff_two_pi_eq, realFourierCosCoeff_two_pi_eq]
  congr 1
  set δ := Real.pi / (2 * (j : ℝ))
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x ↦ f x * Real.sin ((j : ℝ) * x)) δ (a := 0) (b := 2 * Real.pi)
  rw [zero_add] at hshift
  have hper_integrand : Function.Periodic (fun x ↦ f x * Real.sin ((j : ℝ) * x)) (2 * Real.pi) := by
    intro x
    dsimp only
    have hsin : Real.sin ((j : ℝ) * (x + 2 * Real.pi)) = Real.sin ((j : ℝ) * x) := by
      have harg : (j : ℝ) * (x + 2 * Real.pi) = (j : ℝ) * x + (j : ℤ) * (2 * Real.pi) := by
        simp [mul_add]
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hper x, hsin]
  have hper_shift := hper_integrand.intervalIntegral_add_eq δ (2 * Real.pi)
  have hper_0 := hper_integrand.intervalIntegral_add_eq 0 (2 * Real.pi)
  rw [zero_add] at hper_0
  rw [add_comm (2 * Real.pi) δ] at hshift
  rw [hper_0, ← hper_shift, ← hshift]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have harg : (j : ℝ) * (u + δ) = (j : ℝ) * u + Real.pi / 2 := by
    dsimp [δ]; field_simp
  rw [harg, Real.sin_add_pi_div_two]

private lemma eVariationOn_shift_Icc (f : ℝ → ℝ) (a b c : ℝ) :
    eVariationOn (fun u ↦ f (u + c)) (Icc a b) = eVariationOn f (Icc (a + c) (b + c)) := by
  refine le_antisymm ?_ ?_
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hv_mono : StrictMonoOn (fun i ↦ u i + c) (Iic n) :=
      fun p hp q hq hpq ↦ by dsimp only; linarith [hu_mono hp hq hpq]
    have hv_mem : ∀ i ∈ Iic n, u i + c ∈ Icc (a + c) (b + c) := fun i hi ↦
      ⟨by linarith [(hu_mem i hi).1], by linarith [(hu_mem i hi).2]⟩
    exact eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := Icc (a + c) (b + c))
      (n := n) (u := fun i ↦ u i + c) hv_mono.monotoneOn hv_mem
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, v, hv_mono, hv_mem⟩ ↦ ?_
    have hu_mono : StrictMonoOn (fun i ↦ v i - c) (Iic n) :=
      fun p hp q hq hpq ↦ by dsimp only; linarith [hv_mono hp hq hpq]
    have hu_mem : ∀ i ∈ Iic n, v i - c ∈ Icc a b := fun i hi ↦
      ⟨by linarith [(hv_mem i hi).1], by linarith [(hv_mem i hi).2]⟩
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := fun u ↦ f (u + c)) (s := Icc a b)
      (n := n) (u := fun i ↦ v i - c) hu_mono.monotoneOn hu_mem
    simpa only [sub_add_cancel] using hsum

private lemma eVariationOn_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) :
    eVariationOn f (Icc a b) = eVariationOn g (Icc a b) := by
  have h1 : ∀ {u v : ℝ → ℝ}, (∀ x ∈ Icc a b, u x = v x) →
      eVariationOn u (Icc a b) ≤ eVariationOn v (Icc a b) := by
    intro u v huv
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun p ↦ ?_
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := v) (s := Icc a b)
      (n := p.1) (u := p.2.1) p.2.2.1.monotoneOn p.2.2.2
    refine le_trans ?_ hsum
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [huv (p.2.1 (i + 1)) (p.2.2.2 (i + 1) (by simp; omega)),
      huv (p.2.1 i) (p.2.2.2 i (by simp; omega))]
  exact le_antisymm (h1 h) (h1 fun x hx ↦ (h x hx).symm)

private lemma eVariationOn_shift_two_pi {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    eVariationOn (fun u ↦ f (u + c)) (Icc (0 : ℝ) (2 * Real.pi)) =
      eVariationOn f (Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [eVariationOn_shift_Icc, zero_add]
  have h_shift_two_pi : ∀ d : ℝ,
      eVariationOn f (Icc (d + 2 * Real.pi) (d + 2 * Real.pi + 2 * Real.pi)) =
        eVariationOn f (Icc d (d + 2 * Real.pi)) := by
    intro d
    rw [← eVariationOn_shift_Icc]
    exact eVariationOn_congr_Icc fun x _ ↦ hper x
  have h_shift_nat : ∀ d : ℝ, ∀ k : ℕ,
      eVariationOn f (Icc (d + (k : ℝ) * (2 * Real.pi))
        (d + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi)) =
        eVariationOn f (Icc d (d + 2 * Real.pi)) := by
    intro d k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq1 : d + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (d + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      have heq2 : d + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          (d + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi + 2 * Real.pi := by push_cast; ring
      rw [heq2, heq1, h_shift_two_pi, ih]
  have h_shift_int : ∀ m : ℤ,
      eVariationOn f (Icc (c + (m : ℝ) * (2 * Real.pi))
        (c + (m : ℝ) * (2 * Real.pi) + 2 * Real.pi)) =
        eVariationOn f (Icc c (c + 2 * Real.pi)) := by
    intro m
    cases m with
    | ofNat k =>
      simpa using h_shift_nat c k
    | negSucc k =>
      have hs := h_shift_nat (c + (Int.negSucc k : ℝ) * (2 * Real.pi)) (k + 1)
      have heq1 : c + (Int.negSucc k : ℝ) * (2 * Real.pi) +
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = c := by push_cast; ring
      have heq2 : c + (Int.negSucc k : ℝ) * (2 * Real.pi) +
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = c + 2 * Real.pi := by
        push_cast; ring
      rw [heq2, heq1] at hs
      exact hs.symm
  set m : ℤ := -⌊c / (2 * Real.pi)⌋
  set c' := c + (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc'_nonneg : 0 ≤ c' := by
    dsimp [c', m]
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (c / (2 * Real.pi))) h2pi_pos.le
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hfl
    push_cast
    linarith
  have hc'_le : c' ≤ 2 * Real.pi := by
    dsimp [c', m]
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (c / (2 * Real.pi))) h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hfl
    push_cast
    linarith
  have h_m := h_shift_int m
  dsimp only [c', m] at hc'_nonneg hc'_le
  conv_lhs => rw [add_comm (2 * Real.pi) c]
  rw [← h_m]
  have h_add1 := eVariationOn.Icc_add_Icc f (s := univ) hc'_nonneg hc'_le (mem_univ c')
  have h_add2 := eVariationOn.Icc_add_Icc f (s := univ) hc'_le
    (by linarith : 2 * Real.pi ≤ c' + 2 * Real.pi) (mem_univ (2 * Real.pi))
  simp only [univ_inter] at h_add1 h_add2
  have h_end : eVariationOn f (Icc (2 * Real.pi) (2 * Real.pi + c')) =
      eVariationOn f (Icc (0 : ℝ) c') := by
    have hsh := eVariationOn_shift_Icc f 0 c' (2 * Real.pi)
    rw [zero_add] at hsh
    rw [add_comm (2 * Real.pi) c', ← hsh]
    exact eVariationOn_congr_Icc fun x _ ↦ hper x
  rw [← h_add2, add_comm c' (2 * Real.pi), h_end, add_comm, h_add1]

/-- Total variation bound for the `j`-th sine Fourier coefficient of a `2π`-periodic continuous
function of bounded variation: `|b_j(f)| ≤ V_0^{2π}(f) / (π j)`. -/
theorem abs_realFourierSinCoeff_le_eVariationOn_div {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Continuous f)
    (hbv : BoundedVariationOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierSinCoeff (2 * Real.pi) f j| ≤
      (eVariationOn f (Icc (0 : ℝ) (2 * Real.pi))).toReal / (Real.pi * (j : ℝ)) := by
  rw [realFourierSinCoeff_eq_cosCoeff_shift hper hj]
  have hbv_shift : BoundedVariationOn (fun u ↦ f (u + Real.pi / (2 * (j : ℝ))))
      (Icc (0 : ℝ) (2 * Real.pi)) := by
    rw [BoundedVariationOn, eVariationOn_shift_two_pi hper]
    exact hbv
  have hcont_shift : ContinuousOn (fun u ↦ f (u + Real.pi / (2 * (j : ℝ))))
      (Icc (0 : ℝ) (2 * Real.pi)) :=
    (hf.comp (continuous_add_const _)).continuousOn
  have hbound := abs_realFourierCosCoeff_le_eVariationOn_div hcont_shift hbv_shift hj
  rwa [eVariationOn_shift_two_pi hper] at hbound

/-- Extremal-increment bound for the `j`-th sine Fourier coefficient of a `2π`-periodic continuous
piecewise monotone function:
`|b_j(f)| ≤ (∑ i : Fin N, |f (s i.succ) - f (s i.castSucc)|) / (π j)`. -/
theorem abs_realFourierSinCoeff_le_sum_lap_diffs {N : ℕ} {f : ℝ → ℝ} {s : Fin (N + 1) → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Continuous f)
    (hs : Dynamics.IsLapSubdivision f 0 (2 * Real.pi) s) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierSinCoeff (2 * Real.pi) f j| ≤
      (∑ i : Fin N, |f (s i.succ) - f (s i.castSucc)|) / (Real.pi * (j : ℝ)) := by
  refine (abs_realFourierSinCoeff_le_eVariationOn_div hper hf hs.boundedVariationOn hj).trans ?_
  rw [Dynamics.eVariationOn_eq_sum_of_isLapSubdivision hs,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), le_rfl]

/-- A sequence `e : Fin N → ℝ` (`1 ≤ N`) is a periodic extremum subdivision of `[0, 2π)` for
`f : ℝ → ℝ` if `e` is strictly increasing inside `[0, 2π)` and `f` is monotone or antitone on each
periodic arc `[e i, e (i + 1)]` (with the wrap-around arc `[e (N - 1), e 0 + 2π]`). -/
@[expose] def IsPeriodicExtremumSubdivision {N : ℕ} (f : ℝ → ℝ) (e : Fin N → ℝ) : Prop :=
  ∃ hN : 1 ≤ N,
    (∀ i : Fin N, e i ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
    StrictMono e ∧
    (∀ (i : Fin N) (h : i.val + 1 < N),
      Dynamics.IsMonotoneOnSet f (Icc (e i) (e ⟨i.val + 1, h⟩))) ∧
    Dynamics.IsMonotoneOnSet f
      (Icc (e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (e ⟨0, hN⟩ + 2 * Real.pi))

lemma isPeriodicExtremumSubdivision_def {N : ℕ} (f : ℝ → ℝ) (e : Fin N → ℝ) :
    IsPeriodicExtremumSubdivision f e =
      (∃ hN : 1 ≤ N,
        (∀ i : Fin N, e i ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
        StrictMono e ∧
        (∀ (i : Fin N) (h : i.val + 1 < N),
          Dynamics.IsMonotoneOnSet f (Icc (e i) (e ⟨i.val + 1, h⟩))) ∧
        Dynamics.IsMonotoneOnSet f
          (Icc (e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) (e ⟨0, hN⟩ + 2 * Real.pi))) := rfl

theorem IsPeriodicExtremumSubdivision.one_le {N : ℕ} {f : ℝ → ℝ} {e : Fin N → ℝ}
    (he : IsPeriodicExtremumSubdivision f e) : 1 ≤ N :=
  he.1

theorem IsPeriodicExtremumSubdivision.mem_Ico {N : ℕ} {f : ℝ → ℝ} {e : Fin N → ℝ}
    (he : IsPeriodicExtremumSubdivision f e) (i : Fin N) :
    e i ∈ Ico (0 : ℝ) (2 * Real.pi) :=
  he.2.1 i

theorem IsPeriodicExtremumSubdivision.strictMono {N : ℕ} {f : ℝ → ℝ} {e : Fin N → ℝ}
    (he : IsPeriodicExtremumSubdivision f e) : StrictMono e :=
  he.2.2.1

private noncomputable def periodicLapNodes {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℝ) :
    Fin (N + 1) → ℝ :=
  fun i ↦ if h : i.val < N then e ⟨i.val, h⟩ else e ⟨0, hN⟩ + 2 * Real.pi

private lemma periodicLapNodes_zero {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℝ) :
    periodicLapNodes hN e 0 = e ⟨0, hN⟩ := by
  have h0 : 0 < N := hN
  simp [periodicLapNodes, h0]

private lemma periodicLapNodes_last {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℝ) :
    periodicLapNodes hN e (Fin.last N) = e ⟨0, hN⟩ + 2 * Real.pi := by
  simp [periodicLapNodes]

private lemma isLapSubdivision_periodicLapNodes {N : ℕ} {f : ℝ → ℝ} {e : Fin N → ℝ}
    (he : IsPeriodicExtremumSubdivision f e) :
    Dynamics.IsLapSubdivision f (e ⟨0, he.one_le⟩) (e ⟨0, he.one_le⟩ + 2 * Real.pi)
      (periodicLapNodes he.one_le e) := by
  obtain ⟨hN, hmem, hmono, harc, hwrap⟩ := he
  refine Dynamics.isLapSubdivision_iff.mpr
    ⟨Order.isIntervalSubdivision_iff.mpr
      ⟨?_, periodicLapNodes_zero hN e, periodicLapNodes_last hN e⟩, ?_⟩
  · intro i j hij
    have hi_le : i.val ≤ j.val := hij
    by_cases hj : j.val < N
    · have hi : i.val < N := lt_of_le_of_lt hi_le hj
      have h1 : periodicLapNodes hN e i = e ⟨i.val, hi⟩ := by
        simp [periodicLapNodes, hi]
      have h2 : periodicLapNodes hN e j = e ⟨j.val, hj⟩ := by
        simp [periodicLapNodes, hj]
      rw [h1, h2]
      exact hmono.monotone (Fin.mk_le_mk.mpr hi_le)
    · by_cases hi : i.val < N
      · have hlt : e ⟨i.val, hi⟩ < 2 * Real.pi := (hmem ⟨i.val, hi⟩).2
        have h0 : 0 ≤ e ⟨0, hN⟩ := (hmem ⟨0, hN⟩).1
        have h1 : periodicLapNodes hN e i = e ⟨i.val, hi⟩ := by
          simp [periodicLapNodes, hi]
        have h2 : periodicLapNodes hN e j = e ⟨0, hN⟩ + 2 * Real.pi := by
          simp [periodicLapNodes, hj]
        rw [h1, h2]
        linarith
      · have h1 : periodicLapNodes hN e i = e ⟨0, hN⟩ + 2 * Real.pi := by
          simp [periodicLapNodes, hi]
        have h2 : periodicLapNodes hN e j = e ⟨0, hN⟩ + 2 * Real.pi := by
          simp [periodicLapNodes, hj]
        rw [h1, h2]
  · intro i
    have hcast : periodicLapNodes hN e i.castSucc = e i := by
      simp [periodicLapNodes, i.isLt]
    rw [hcast]
    by_cases hsucc : i.val + 1 < N
    · have hsucc_eq : periodicLapNodes hN e i.succ = e ⟨i.val + 1, hsucc⟩ := by
        simp [periodicLapNodes, Fin.val_succ, hsucc]
      rw [hsucc_eq]
      exact harc i hsucc
    · have hsucc_eq : periodicLapNodes hN e i.succ = e ⟨0, hN⟩ + 2 * Real.pi := by
        simp [periodicLapNodes, Fin.val_succ, hsucc]
      have hi_eq : i.val = N - 1 := by omega
      have hmk : e i = e ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := congrArg e (Fin.ext hi_eq)
      rw [hsucc_eq, hmk]
      exact hwrap

private lemma eVariationOn_Icc_shift_two_pi {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    eVariationOn f (Icc c (c + 2 * Real.pi)) = eVariationOn f (Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [← eVariationOn_shift_two_pi hper c, eVariationOn_shift_Icc, zero_add,
    add_comm (2 * Real.pi) c]

/-- Total variation invariance on `[0, 2π]` for a `2π`-periodic function admitting a periodic
extremum subdivision `e : Fin N → ℝ` on `[0, 2π)`. -/
theorem IsPeriodicExtremumSubdivision.boundedVariationOn {N : ℕ} {f : ℝ → ℝ} {e : Fin N → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (he : IsPeriodicExtremumSubdivision f e) :
    BoundedVariationOn f (Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [BoundedVariationOn, ← eVariationOn_Icc_shift_two_pi hper (e ⟨0, he.one_le⟩)]
  exact (isLapSubdivision_periodicLapNodes he).boundedVariationOn

/-- For a `2π`-periodic function with periodic extremum subdivision `e : Fin N → ℝ` on `[0, 2π)`,
the total variation `V_0^{2π}(f)` equals the sum of the `N` cyclic extremal increments
`∑ i : Fin N, |f (e (i + 1)) - f (e i)|`. -/
theorem toReal_eVariationOn_eq_sum_periodicExtrema_diffs {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {e : Fin N → ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (he : IsPeriodicExtremumSubdivision f e) :
    (eVariationOn f (Icc (0 : ℝ) (2 * Real.pi))).toReal =
      ∑ i : Fin N, |f (e (i + 1)) - f (e i)| := by
  rw [← eVariationOn_Icc_shift_two_pi hper (e ⟨0, he.one_le⟩),
    Dynamics.eVariationOn_eq_sum_of_isLapSubdivision (isLapSubdivision_periodicLapNodes he),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  have hcast : periodicLapNodes he.one_le e i.castSucc = e i := by
    simp [periodicLapNodes, i.isLt]
  have hsucc : f (periodicLapNodes he.one_le e i.succ) = f (e (i + 1)) := by
    by_cases h : i.val + 1 < N
    · have hmod : (i + 1 : Fin N) = ⟨i.val + 1, h⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt h]
      simp [periodicLapNodes, h, hmod]
    · have hlast : i.val + 1 = N := by omega
      have hmod : (i + 1 : Fin N) = (0 : Fin N) := by
        ext
        simp [Fin.val_add, hlast]
      have h0 : (⟨0, he.one_le⟩ : Fin N) = 0 := Fin.ext rfl
      simp [periodicLapNodes, h, hmod, h0, hper (e 0)]
  rw [hcast, hsucc]

/-- Periodic-extremum increment bound (`Eq. (7)`) for the `j`-th cosine Fourier coefficient: if `f`
is `2π`-periodic and continuous with `N` periodic extrema `e : Fin N → ℝ` on `[0, 2π)`, then
`|a_j(f)| ≤ (∑ i : Fin N, |f (e (i + 1)) - f (e i)|) / (π j)`. -/
theorem abs_realFourierCosCoeff_le_sum_periodicExtrema_diffs {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {e : Fin N → ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (he : IsPeriodicExtremumSubdivision f e) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (∑ i : Fin N, |f (e (i + 1)) - f (e i)|) / (Real.pi * (j : ℝ)) := by
  refine (abs_realFourierCosCoeff_le_eVariationOn_div hf (he.boundedVariationOn hper) hj).trans ?_
  rw [toReal_eVariationOn_eq_sum_periodicExtrema_diffs hper he]

/-- Periodic-extremum increment bound (`Eq. (7)`) for the `j`-th sine Fourier coefficient: if `f`
is `2π`-periodic and continuous with `N` periodic extrema `e : Fin N → ℝ` on `[0, 2π)`, then
`|b_j(f)| ≤ (∑ i : Fin N, |f (e (i + 1)) - f (e i)|) / (π j)`. -/
theorem abs_realFourierSinCoeff_le_sum_periodicExtrema_diffs {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {e : Fin N → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Continuous f)
    (he : IsPeriodicExtremumSubdivision f e) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierSinCoeff (2 * Real.pi) f j| ≤
      (∑ i : Fin N, |f (e (i + 1)) - f (e i)|) / (Real.pi * (j : ℝ)) := by
  refine (abs_realFourierSinCoeff_le_eVariationOn_div hper hf
    (he.boundedVariationOn hper) hj).trans ?_
  rw [toReal_eVariationOn_eq_sum_periodicExtrema_diffs hper he]

/-- Sharpness witness for periodic extrema on `[0, 2π)`: `Real.sin` admits a `2`-extremum
periodic subdivision `e = (π / 2, 3π / 2)` on `[0, 2π)` with cyclic variation sum `4` (even though
`0` is not an extremum of `Real.sin` and `[0, 2π]` requires `3` monotone laps). -/
theorem sin_isPeriodicExtremumSubdivision_two :
    ∃ e : Fin 2 → ℝ,
      IsPeriodicExtremumSubdivision Real.sin e ∧
      (∑ i : Fin 2, |Real.sin (e (i + 1)) - Real.sin (e i)|) = 4 := by
  let e : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else 3 * Real.pi / 2
  refine ⟨e, ⟨by decide, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> dsimp [e] <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e]
    linarith [Real.pi_pos]
  · intro i hi
    fin_cases i
    · refine Or.inr ?_
      intro x hx y hy hxy
      dsimp [e] at hx hy
      have hx' : Real.sin x = Real.cos (x - Real.pi / 2) := by
        rw [← Real.sin_add_pi_div_two (x - Real.pi / 2), sub_add_cancel]
      have hy' : Real.sin y = Real.cos (y - Real.pi / 2) := by
        rw [← Real.sin_add_pi_div_two (y - Real.pi / 2), sub_add_cancel]
      rw [hx', hy']
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2])
        (by linarith)
    · simp at hi
  · refine Or.inl ?_
    intro x hx y hy hxy
    dsimp [e] at hx hy
    have hx' : Real.sin x = Real.cos (5 * Real.pi / 2 - x) := by
      have h1 : 5 * Real.pi / 2 - x = (Real.pi / 2 - x) + 2 * Real.pi := by ring
      rw [h1, Real.cos_add_two_pi, Real.cos_pi_div_two_sub]
    have hy' : Real.sin y = Real.cos (5 * Real.pi / 2 - y) := by
      have h1 : 5 * Real.pi / 2 - y = (Real.pi / 2 - y) + 2 * Real.pi := by ring
      rw [h1, Real.cos_add_two_pi, Real.cos_pi_div_two_sub]
    rw [hx', hy']
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hx.1])
      (by linarith)
  · have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [Fin.sum_univ_two]
    have h01 : (0 : Fin 2) + 1 = 1 := rfl
    have h11 : (1 : Fin 2) + 1 = 0 := rfl
    rw [h01, h11]
    have he0 : e 0 = Real.pi / 2 := rfl
    have he1 : e 1 = 3 * Real.pi / 2 := rfl
    rw [he0, he1, Real.sin_pi_div_two, h3]
    norm_num

end Papers.arxiv_2412_10376

