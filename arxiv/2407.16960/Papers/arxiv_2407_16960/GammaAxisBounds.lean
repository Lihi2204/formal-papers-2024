module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16960.MKNBlackHole

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Gamma-Function Axis Bounds and Area-Distance Inequality for MKN Black Holes

This module proves the Gamma-function inequalities and axis integral bounds used in Section 2.2
of `arXiv:2407.16960v1` to establish Proposition 1 (`\label{P1}`), showing that for every Myers /
Korotkin--Nicolai static periodic black hole with period $L > 2m > 0$, horizon area $A$, and
pole-to-pole axis distance $D$,
$$\frac{D^2}{A} \ge \frac{1}{130}\left(\frac{L}{2m} - 1\right).$$

## Main declarations

- `Papers.«arxiv-2407.16960».Gamma_ge_one_of_mem_Ioc`: $\Gamma(x) \ge 1$ for $x \in (0, 1]$.
- `Papers.«arxiv-2407.16960».Gamma_le_Gamma_of_mem_Icc_one`: $\Gamma(x) \le \Gamma(a)$ for
  $0 < a \le x \le 1$.
- `Papers.«arxiv-2407.16960».three_fourths_le_Gamma`: $\Gamma(x) \ge 3/4$ for all $x > 0$.
- `Papers.«arxiv-2407.16960».Gamma_one_sub_le_inv`: $\Gamma(1 - u) \le (1 - u)^{-1}$ for
  $u \in (0, 1)$.
- `Papers.«arxiv-2407.16960».integral_inv_sqrt_axis_weights`: evaluation of the axis weight
  integral $\int_m^{L/2} ((z - m)/L \cdot (1 - (z + m)/L))^{-1/2}\,dz = \pi L / 2$.
- `Papers.«arxiv-2407.16960».MKNBlackHole.poleAxisDistance_sq_div_horizonArea_ge`:
  Proposition 1 (`\label{P1}`), proving $D^2 / A \ge \frac{1}{130}(L / (2m) - 1)$.

## Source correspondence

- `\label{P1}`, `\label{RATIOB}` (Section 1.3 and Section 2.2, eqs. (32)--(36)):
  `MKNBlackHole.axisExpPotential_neg_half_eq`,
  `MKNBlackHole.poleAxisDistance_sq_div_horizonArea_ge_sharp`,
  `MKNBlackHole.poleAxisDistance_sq_div_horizonArea_ge`.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2407_16960

private lemma hasDerivAt_Gamma_one' : HasDerivAt Gamma (-eulerMascheroniConstant) 1 := by
  have hd : HasDerivAt Gamma (deriv Gamma 1) 1 :=
    (hasDerivAt_Gamma_of_pos zero_lt_one).differentiableAt.hasDerivAt
  have hval : deriv Gamma 1 = -eulerMascheroniConstant := by
    linarith [eulerMascheroniConstant_eq_neg_deriv]
  rwa [hval] at hd

/-- For $x \in (0, 1]$, convexity of $\Gamma$ and $\Gamma'(1) = -\gamma < 0$ imply
$\Gamma(x) \ge 1$. -/
theorem Gamma_ge_one_of_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 1 ≤ Gamma x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp
  · have hslope := convexOn_Gamma.slope_le_of_hasDerivAt hx0 zero_lt_one hlt hasDerivAt_Gamma_one'
    rw [slope_def_field, Gamma_one] at hslope
    have hpos : 0 < 1 - x := sub_pos.mpr hlt
    have h1 : 1 - Gamma x ≤ -eulerMascheroniConstant * (1 - x) := (div_le_iff₀ hpos).mp hslope
    have hgamma : 0 < eulerMascheroniConstant :=
      lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant
    nlinarith

/-- For $x \in [1, 2]$, convexity of $\Gamma$ and $\Gamma(1) = \Gamma(2) = 1$ imply
$\Gamma(x) \le 1$. -/
theorem Gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : Gamma x ≤ 1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt1
  · simp
  · rcases eq_or_lt_of_le hx2 with rfl | hlt2
    · simp
    · have hadj := convexOn_Gamma.slope_mono_adjacent zero_lt_one zero_lt_two hgt1 hlt2
      have hG2 : Gamma 2 = 1 := by simp
      rw [Gamma_one, hG2] at hadj
      rw [div_le_div_iff₀ (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)] at hadj
      nlinarith

/-- For $0 < a \le x \le 1$, convexity of $\Gamma$ and $\Gamma(a) \ge 1 = \Gamma(1)$ imply
$\Gamma(x) \le \Gamma(a)$. -/
theorem Gamma_le_Gamma_of_mem_Icc_one {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hx1 : x ≤ 1) :
    Gamma x ≤ Gamma a := by
  rcases eq_or_lt_of_le hax with rfl | hlt1
  · exact le_rfl
  · rcases eq_or_lt_of_le hx1 with rfl | hlt2
    · rw [Gamma_one]
      exact Gamma_ge_one_of_mem_Ioc ha (le_of_lt hlt1)
    · have hadj := convexOn_Gamma.slope_mono_adjacent ha zero_lt_one hlt1 hlt2
      rw [Gamma_one] at hadj
      have ha_ge : 1 ≤ Gamma a := Gamma_ge_one_of_mem_Ioc ha (le_of_lt (lt_trans hlt1 hlt2))
      have h1 : (Gamma x - Gamma a) * (1 - x) ≤ (1 - Gamma x) * (x - a) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)] at hadj
        exact hadj
      nlinarith

private lemma Gamma_le_Gamma_one_half_of_mem_Icc {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Gamma x ≤ Gamma (1 / 2) :=
  Gamma_le_Gamma_of_mem_Icc_one (by norm_num) hx0 hx1

/-- Global lower bound $\Gamma(x) \ge 3/4$ for all $x > 0$ (Section 2.2, item (iii)). -/
theorem three_fourths_le_Gamma {x : ℝ} (hx : 0 < x) : (3 / 4 : ℝ) ≤ Gamma x := by
  by_cases hx1 : x ≤ 1
  · linarith [Gamma_ge_one_of_mem_Ioc hx hx1]
  · push Not at hx1
    by_cases hx2 : 2 ≤ x
    · rcases eq_or_lt_of_le hx2 with rfl | hgt2
      · norm_num
      · have hadj := convexOn_Gamma.slope_mono_adjacent zero_lt_one (lt_trans zero_lt_two hgt2)
          one_lt_two hgt2
        have hG2 : Gamma 2 = 1 := by simp
        rw [Gamma_one, hG2, sub_self, zero_div] at hadj
        have hpos : 0 < x - 2 := sub_pos.mpr hgt2
        have hnum : 0 ≤ Gamma x - 1 := (div_nonneg_iff.mp hadj).resolve_right
          (fun h ↦ not_lt.mpr h.2 hpos) |>.1
        linarith
    · push Not at hx2
      by_cases hx11 : x ≤ 11 / 8
      · have hslope := convexOn_Gamma.le_slope_of_hasDerivAt zero_lt_one (lt_trans zero_lt_one hx1)
          hx1 hasDerivAt_Gamma_one'
        rw [slope_def_field, Gamma_one] at hslope
        have hpos : 0 < x - 1 := sub_pos.mpr hx1
        have h1 : -eulerMascheroniConstant * (x - 1) ≤ Gamma x - 1 := (le_div_iff₀ hpos).mp hslope
        have hgamma : eulerMascheroniConstant < 2 / 3 := eulerMascheroniConstant_lt_two_thirds
        nlinarith
      · push Not at hx11
        have hpi_gt : (7 / 4 : ℝ) < Real.sqrt Real.pi := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith [Real.pi_gt_d2]
        have hG32 : Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
          have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
          rw [this, Gamma_add_one (by norm_num), Gamma_one_half_eq]
          ring
        by_cases hx32 : x ≤ 3 / 2
        · rcases eq_or_lt_of_le hx32 with rfl | hlt32
          · rw [hG32]; linarith
          · have hadj := convexOn_Gamma.slope_mono_adjacent (lt_trans zero_lt_one hx1) zero_lt_two
              hlt32 (by norm_num : (3 / 2 : ℝ) < 2)
            have hG2 : Gamma 2 = 1 := by simp
            rw [hG32, hG2] at hadj
            have h1 : (Real.sqrt Real.pi / 2 - Gamma x) * (2 - 3 / 2) ≤
                (1 - Real.sqrt Real.pi / 2) * (3 / 2 - x) := by
              rw [div_le_div_iff₀ (sub_pos.mpr hlt32) (by norm_num)] at hadj
              exact hadj
            have hprod : (1 - Real.sqrt Real.pi / 2) * (3 / 2 - x) ≤ (1 / 4 : ℝ) * (1 / 8) := by
              nlinarith [hpi_gt, hx11, hlt32]
            linarith
        · push Not at hx32
          have hadj := convexOn_Gamma.slope_mono_adjacent zero_lt_one (lt_trans zero_lt_one hx1)
            (by norm_num : (1 : ℝ) < 3 / 2) hx32
          rw [Gamma_one, hG32] at hadj
          have h1 : (Real.sqrt Real.pi / 2 - 1) * (x - 3 / 2) ≤
              (Gamma x - Real.sqrt Real.pi / 2) * (3 / 2 - 1) := by
            rw [div_le_div_iff₀ (by norm_num) (sub_pos.mpr hx32)] at hadj
            exact hadj
          have hprod : (-1 / 8 : ℝ) * (1 / 2) ≤ (Real.sqrt Real.pi / 2 - 1) * (x - 3 / 2) := by
            nlinarith [hpi_gt, hx32, hx2]
          linarith

/-- For $u \in (0, 1)$, $\Gamma(1 - u) \le (1 - u)^{-1}$ (Section 2.2, line 593). -/
theorem Gamma_one_sub_le_inv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Gamma (1 - u) ≤ (1 - u)⁻¹ := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hrec : Gamma (2 - u) = (1 - u) * Gamma (1 - u) := by
    have : 2 - u = (1 - u) + 1 := by ring
    rw [this, Gamma_add_one h1u.ne']
  have hle1 : Gamma (2 - u) ≤ 1 := Gamma_le_one_of_mem_Icc (by linarith) (by linarith)
  rw [← one_div, le_div_iff₀' h1u]
  linarith

/-- Interval integrability of the axis weight function
$((z - m)/L \cdot (1 - (z + m)/L))^{-1/2}$ on $[m, L/2]$ for $0 < 2m < L$. -/
theorem intervalIntegrable_inv_sqrt_axis_weights {L m : ℝ} (hm : 0 < m) (h2m : 2 * m < L) :
    IntervalIntegrable
      (fun z ↦ (((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ))) volume m (L / 2) := by
  have hL : 0 < L := lt_trans (mul_pos zero_lt_two hm) h2m
  have hLm : 0 < L - 2 * m := sub_pos.mpr h2m
  have hle : m ≤ L / 2 := by linarith
  set F : ℝ → ℝ := fun z ↦ L * Real.arcsin ((2 * z - L) / (L - 2 * m))
  have hF_cont : ContinuousOn F (uIcc m (L / 2)) := by
    rw [uIcc_of_le hle]
    fun_prop (disch := exact hLm.ne')
  have hF_deriv : ∀ z ∈ Ioo m (L / 2),
      HasDerivAt F ((((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ))) z := by
    intro z hz
    have hy_gt : -1 < (2 * z - L) / (L - 2 * m) := by
      rw [lt_div_iff₀ hLm]; linarith [hz.1]
    have hy_lt : (2 * z - L) / (L - 2 * m) < 1 := by
      rw [div_lt_iff₀ hLm]; linarith [hz.2]
    have hy_deriv : HasDerivAt (fun t ↦ (2 * t - L) / (L - 2 * m)) (2 / (L - 2 * m)) z := by
      have : HasDerivAt (fun t ↦ 2 * t - L) (2 * 1) z :=
        ((hasDerivAt_id z).const_mul 2).sub_const L
      convert this.div_const (L - 2 * m) using 1
      ring
    have hasin := (Real.hasDerivAt_arcsin hy_gt.ne' hy_lt.ne).comp z hy_deriv
    have hF_raw := hasin.const_mul L
    have hw_pos : 0 < ((z - m) / L) * (1 - (z + m) / L) := by
      have h1 : 0 < (z - m) / L := div_pos (sub_pos.mpr hz.1) hL
      have h2 : 0 < 1 - (z + m) / L := by
        rw [sub_pos, div_lt_iff₀ hL]; linarith [hz.2]
      exact mul_pos h1 h2
    have hsq_id : 1 - ((2 * z - L) / (L - 2 * m)) ^ 2 =
        (2 * L / (L - 2 * m)) ^ 2 * (((z - m) / L) * (1 - (z + m) / L)) := by
      field_simp [hLm.ne', hL.ne']
      ring
    have hsqrt : Real.sqrt (1 - ((2 * z - L) / (L - 2 * m)) ^ 2) =
        (2 * L / (L - 2 * m)) * Real.sqrt (((z - m) / L) * (1 - (z + m) / L)) := by
      rw [hsq_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hrpow : (((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (((z - m) / L) * (1 - (z + m) / L)))⁻¹ := by
      rw [Real.rpow_neg hw_pos.le, Real.sqrt_eq_rpow]
    convert hF_raw using 1
    · rfl
    · rw [hrpow, hsqrt]
      set S : ℝ := Real.sqrt (((z - m) / L) * (1 - (z + m) / L))
      have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      calc S⁻¹ = (L / L) * ((L - 2 * m) / (L - 2 * m)) * (2 / 2) * S⁻¹ := by
            rw [div_self hL.ne', div_self hLm.ne', div_self two_ne_zero]; ring
        _ = L * (1 / (2 * L / (L - 2 * m) * S) * (2 / (L - 2 * m))) := by
            field_simp [hLm.ne', hL.ne', hS_ne]
  refine intervalIntegrable_deriv_of_nonneg hF_cont
    (fun z hz ↦ by rw [min_eq_left hle, max_eq_right hle] at hz; exact hF_deriv z hz) ?_
  intro z hz
  rw [min_eq_left hle, max_eq_right hle] at hz
  exact rpow_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hz.1.le) hL.le)
    (sub_nonneg.mpr ((div_le_one hL).mpr (by linarith [hz.2])))) _

/-- Evaluation of the axis weight integral $\int_m^{L/2} ((z - m)/L \cdot (1 - (z + m)/L))^{-1/2}
\,dz = \pi L / 2$ for $0 < 2m < L$ via the antiderivative $L \arcsin((2z - L)/(L - 2m))$. -/
theorem integral_inv_sqrt_axis_weights {L m : ℝ} (hm : 0 < m) (h2m : 2 * m < L) :
    (∫ z in m..(L / 2),
      (((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ))) = Real.pi * L / 2 := by
  have hL : 0 < L := lt_trans (mul_pos zero_lt_two hm) h2m
  have hLm : 0 < L - 2 * m := sub_pos.mpr h2m
  have hle : m ≤ L / 2 := by linarith
  set F : ℝ → ℝ := fun z ↦ L * Real.arcsin ((2 * z - L) / (L - 2 * m))
  have hF_cont : ContinuousOn F (Icc m (L / 2)) := by
    fun_prop (disch := exact hLm.ne')
  have hF_deriv : ∀ z ∈ Ioo m (L / 2),
      HasDerivAt F ((((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ))) z := by
    intro z hz
    have hy_gt : -1 < (2 * z - L) / (L - 2 * m) := by
      rw [lt_div_iff₀ hLm]; linarith [hz.1]
    have hy_lt : (2 * z - L) / (L - 2 * m) < 1 := by
      rw [div_lt_iff₀ hLm]; linarith [hz.2]
    have hy_deriv : HasDerivAt (fun t ↦ (2 * t - L) / (L - 2 * m)) (2 / (L - 2 * m)) z := by
      have : HasDerivAt (fun t ↦ 2 * t - L) (2 * 1) z :=
        ((hasDerivAt_id z).const_mul 2).sub_const L
      convert this.div_const (L - 2 * m) using 1
      ring
    have hasin := (Real.hasDerivAt_arcsin hy_gt.ne' hy_lt.ne).comp z hy_deriv
    have hF_raw := hasin.const_mul L
    have hw_pos : 0 < ((z - m) / L) * (1 - (z + m) / L) := by
      have h1 : 0 < (z - m) / L := div_pos (sub_pos.mpr hz.1) hL
      have h2 : 0 < 1 - (z + m) / L := by
        rw [sub_pos, div_lt_iff₀ hL]; linarith [hz.2]
      exact mul_pos h1 h2
    have hsq_id : 1 - ((2 * z - L) / (L - 2 * m)) ^ 2 =
        (2 * L / (L - 2 * m)) ^ 2 * (((z - m) / L) * (1 - (z + m) / L)) := by
      field_simp [hLm.ne', hL.ne']
      ring
    have hsqrt : Real.sqrt (1 - ((2 * z - L) / (L - 2 * m)) ^ 2) =
        (2 * L / (L - 2 * m)) * Real.sqrt (((z - m) / L) * (1 - (z + m) / L)) := by
      rw [hsq_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hrpow : (((z - m) / L) * (1 - (z + m) / L)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (((z - m) / L) * (1 - (z + m) / L)))⁻¹ := by
      rw [Real.rpow_neg hw_pos.le, Real.sqrt_eq_rpow]
    convert hF_raw using 1
    · rfl
    · rw [hrpow, hsqrt]
      set S : ℝ := Real.sqrt (((z - m) / L) * (1 - (z + m) / L))
      have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      calc S⁻¹ = (L / L) * ((L - 2 * m) / (L - 2 * m)) * (2 / 2) * S⁻¹ := by
            rw [div_self hL.ne', div_self hLm.ne', div_self two_ne_zero]; ring
        _ = L * (1 / (2 * L / (L - 2 * m) * S) * (2 / (L - 2 * m))) := by
            field_simp [hLm.ne', hL.ne', hS_ne]
  rw [integral_eq_sub_of_hasDerivAt_of_le hle hF_cont hF_deriv
    (intervalIntegrable_inv_sqrt_axis_weights hm h2m)]
  have h1 : (2 * (L / 2) - L) / (L - 2 * m) = 0 := by
    have : 2 * (L / 2) - L = 0 := by ring
    rw [this, zero_div]
  have h2 : (2 * m - L) / (L - 2 * m) = -1 := by
    have : 2 * m - L = -(L - 2 * m) := by ring
    rw [this, neg_div, div_self hLm.ne']
  simp only [F, h1, h2, Real.arcsin_zero, Real.arcsin_neg, Real.arcsin_one, mul_zero]
  ring

namespace MKNBlackHole

variable (bh : MKNBlackHole)

/-- Rewriting the axis integrand $e^{-\omega_{\mathrm{MKN}}(z, 0)/2}$ for $z \in (m, L/2]$ via
$\Gamma(1 + x) = x \Gamma(x)$ (Section 2.2, eq. (33)). -/
theorem axisExpPotential_neg_half_eq {z : ℝ} (hz1 : bh.horizonHalfLength < z)
    (hz2 : z ≤ bh.halfPeriod) :
    (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ)) =
      exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        ((Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
            Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
          (Gamma ((z + bh.horizonHalfLength) / bh.period) *
            Gamma (1 - (z - bh.horizonHalfLength) / bh.period))) ^ (1 / 2 : ℝ) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) := by
  have hL : 0 < bh.period := bh.period_pos
  have hz2' : z ≤ bh.period / 2 := hz2
  have hx1 : 0 < (z - bh.horizonHalfLength) / bh.period :=
    div_pos (sub_pos.mpr hz1) hL
  have hx2 : 0 < 1 - (z + bh.horizonHalfLength) / bh.period := by
    rw [sub_pos, div_lt_iff₀ hL]
    linarith [bh.horizonHalfLength_lt_halfPeriod]
  have hrec1 : Gamma (1 + (z - bh.horizonHalfLength) / bh.period) =
      ((z - bh.horizonHalfLength) / bh.period) *
        Gamma ((z - bh.horizonHalfLength) / bh.period) := by
    rw [add_comm]
    exact Gamma_add_one hx1.ne'
  have hrec2 : Gamma (2 - (z + bh.horizonHalfLength) / bh.period) =
      (1 - (z + bh.horizonHalfLength) / bh.period) *
        Gamma (1 - (z + bh.horizonHalfLength) / bh.period) := by
    have : 2 - (z + bh.horizonHalfLength) / bh.period =
        (1 - (z + bh.horizonHalfLength) / bh.period) + 1 := by ring
    rw [this]
    exact Gamma_add_one hx2.ne'
  have hG1 : 0 < Gamma ((z + bh.horizonHalfLength) / bh.period) :=
    Gamma_pos_of_pos (div_pos (by linarith [bh.horizonHalfLength_pos]) hL)
  have hG2 : 0 < Gamma (1 - (z - bh.horizonHalfLength) / bh.period) := by
    refine Gamma_pos_of_pos ?_
    rw [sub_pos, div_lt_iff₀ hL]
    linarith [bh.horizonHalfLength_pos]
  have hG3 : 0 < Gamma ((z - bh.horizonHalfLength) / bh.period) := Gamma_pos_of_pos hx1
  have hG4 : 0 < Gamma (1 - (z + bh.horizonHalfLength) / bh.period) := Gamma_pos_of_pos hx2
  have hexp_eq :
      (exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)) ^ (-(1 / 2 : ℝ)) =
        exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) := by
    rw [← exp_mul]
    congr 1
    ring
  have hquot_pos : 0 < (Gamma ((z + bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) /
      (Gamma ((z - bh.horizonHalfLength) / bh.period) *
        Gamma (1 - (z + bh.horizonHalfLength) / bh.period)) := by positivity
  rw [bh.axisExpPotential_def, mul_div_assoc, mul_rpow (exp_pos _).le hquot_pos.le, hexp_eq]
  have hinv_rpow :
      ((Gamma ((z + bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) /
        (Gamma ((z - bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z + bh.horizonHalfLength) / bh.period))) ^ (-(1 / 2 : ℝ)) =
      ((Gamma ((z - bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z + bh.horizonHalfLength) / bh.period)) /
        (Gamma ((z + bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z - bh.horizonHalfLength) / bh.period))) ^ (1 / 2 : ℝ) := by
    rw [rpow_neg hquot_pos.le, ← inv_rpow hquot_pos.le, inv_div]
  rw [hinv_rpow, hrec1, hrec2]
  have hmul :
      (((z - bh.horizonHalfLength) / bh.period) *
          Gamma ((z - bh.horizonHalfLength) / bh.period) *
          ((1 - (z + bh.horizonHalfLength) / bh.period) *
            Gamma (1 - (z + bh.horizonHalfLength) / bh.period))) /
        (Gamma ((z + bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) =
      ((Gamma ((z - bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z + bh.horizonHalfLength) / bh.period)) /
        (Gamma ((z + bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z - bh.horizonHalfLength) / bh.period))) *
        (((z - bh.horizonHalfLength) / bh.period) *
          (1 - (z + bh.horizonHalfLength) / bh.period)) := by ring
  rw [hmul, mul_rpow (by positivity) (mul_pos hx1 hx2).le]
  have hsq : (((z - bh.horizonHalfLength) / bh.period) *
      (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (1 / 2 : ℝ) *
      ((((z - bh.horizonHalfLength) / bh.period) *
          (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← rpow_add (mul_pos hx1 hx2)]
    norm_num
  simp only [mul_assoc, hsq, mul_one]

/-- Pointwise two-sided bounds on the axis integrand $e^{-\omega_{\mathrm{MKN}}(z, 0)/2}$ for
$z \in (m, L/2]$ (Section 2.2, eq. (34)). -/
theorem axisExpPotential_neg_half_bounds {z : ℝ} (hz1 : bh.horizonHalfLength < z)
    (hz2 : z ≤ bh.halfPeriod) :
    exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) ≤
      (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ)) ∧
    (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ)) ≤
      exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (4 / 3 : ℝ) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) := by
  rw [bh.axisExpPotential_neg_half_eq hz1 hz2]
  have hL : 0 < bh.period := bh.period_pos
  have hz2' : z ≤ bh.period / 2 := hz2
  have hnum1_low : (3 / 4 : ℝ) ≤ Gamma (1 + (z - bh.horizonHalfLength) / bh.period) :=
    three_fourths_le_Gamma (by positivity)
  have hnum2_low : (3 / 4 : ℝ) ≤ Gamma (2 - (z + bh.horizonHalfLength) / bh.period) := by
    refine three_fourths_le_Gamma ?_
    rw [sub_pos, div_lt_iff₀ hL]
    linarith [bh.horizonHalfLength_pos]
  have hnum1_high : Gamma (1 + (z - bh.horizonHalfLength) / bh.period) ≤ 1 := by
    refine Gamma_le_one_of_mem_Icc (by linarith [div_nonneg (sub_nonneg.mpr hz1.le) hL.le]) ?_
    have : (z - bh.horizonHalfLength) / bh.period ≤ 1 := by
      rw [div_le_one hL]; linarith [bh.horizonHalfLength_pos]
    linarith
  have hnum2_high : Gamma (2 - (z + bh.horizonHalfLength) / bh.period) ≤ 1 := by
    refine Gamma_le_one_of_mem_Icc ?_ ?_
    · rw [le_sub_comm]; norm_num; exact (div_le_one hL).mpr (by linarith)
    · have : 0 ≤ (z + bh.horizonHalfLength) / bh.period :=
        div_nonneg (by linarith [bh.horizonHalfLength_pos]) hL.le
      linarith
  have hden1_low : (3 / 4 : ℝ) ≤ Gamma ((z + bh.horizonHalfLength) / bh.period) :=
    three_fourths_le_Gamma (div_pos (by linarith [bh.horizonHalfLength_pos]) hL)
  have hden2_low : (3 / 4 : ℝ) ≤ Gamma (1 - (z - bh.horizonHalfLength) / bh.period) := by
    refine three_fourths_le_Gamma ?_
    rw [sub_pos, div_lt_iff₀ hL]; linarith [bh.horizonHalfLength_pos]
  have hden1_high : Gamma ((z + bh.horizonHalfLength) / bh.period) ≤ Gamma bh.horizonRatio := by
    refine Gamma_le_Gamma_of_mem_Icc_one bh.horizonRatio_pos ?_ ?_
    · rw [bh.horizonRatio_def]; exact div_le_div_of_nonneg_right (by linarith) hL.le
    · rw [div_le_one hL]; linarith
  have hden2_high : Gamma (1 - (z - bh.horizonHalfLength) / bh.period) ≤ Gamma (1 / 2) := by
    refine Gamma_le_Gamma_one_half_of_mem_Icc ?_ ?_
    · rw [le_sub_comm]
      have : (z - bh.horizonHalfLength) / bh.period ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL zero_lt_two]; linarith [bh.horizonHalfLength_pos]
      linarith
    · rw [sub_le_self_iff]; exact div_nonneg (sub_nonneg.mpr hz1.le) hL.le
  have hG_num_pos : 0 < Gamma ((z + bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z - bh.horizonHalfLength) / bh.period) :=
    mul_pos (by linarith) (by linarith)
  have hG_den_pos : 0 < Gamma bh.horizonRatio * Gamma (1 / 2) :=
    mul_pos (Gamma_pos_of_pos bh.horizonRatio_pos) (Gamma_pos_of_pos (by norm_num))
  have hw_nonneg : 0 ≤ (((z - bh.horizonHalfLength) / bh.period) *
      (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ)) :=
    rpow_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hz1.le) hL.le)
      (sub_nonneg.mpr ((div_le_one hL).mpr (by linarith)))) _
  refine ⟨?_, ?_⟩
  · have hquot_ge :
        (9 / 16 : ℝ) ^ 2 * (Gamma bh.horizonRatio * Gamma (1 / 2))⁻¹ ≤
          (Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
              Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
            (Gamma ((z + bh.horizonHalfLength) / bh.period) *
              Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) := by
      calc (9 / 16 : ℝ) ^ 2 * (Gamma bh.horizonRatio * Gamma (1 / 2))⁻¹
          = ((3 / 4) * (3 / 4)) ^ 2 / (Gamma bh.horizonRatio * Gamma (1 / 2)) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ ((3 / 4) * (3 / 4)) / (Gamma bh.horizonRatio * Gamma (1 / 2)) := by
            gcongr; norm_num
        _ ≤ _ := div_le_div₀ (by positivity)
            (mul_le_mul hnum1_low hnum2_low (by norm_num) (by positivity))
            hG_num_pos (mul_le_mul hden1_high hden2_high (by linarith)
              (Gamma_pos_of_pos bh.horizonRatio_pos).le)
    have hrpow_ge :
        (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) ≤
          ((Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
              Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
            (Gamma ((z + bh.horizonHalfLength) / bh.period) *
              Gamma (1 - (z - bh.horizonHalfLength) / bh.period))) ^ (1 / 2 : ℝ) := by
      have h1 := rpow_le_rpow (by positivity) hquot_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [mul_rpow (sq_nonneg _) (inv_nonneg.mpr hG_den_pos.le), ← rpow_natCast (9 / 16 : ℝ) 2,
        ← rpow_mul (by norm_num), inv_rpow hG_den_pos.le, ← rpow_neg hG_den_pos.le] at h1
      norm_num at h1
      exact h1
    have hexp_p : 0 ≤ exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) :=
      (exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_ge hexp_p) hw_nonneg
    linarith [show exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) =
      exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        ((9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ))) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) by ring]
  · have hquot_le :
        (Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
            Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
          (Gamma ((z + bh.horizonHalfLength) / bh.period) *
            Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) ≤ (4 / 3 : ℝ) ^ 2 := by
      calc (Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
              Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
            (Gamma ((z + bh.horizonHalfLength) / bh.period) *
              Gamma (1 - (z - bh.horizonHalfLength) / bh.period))
          ≤ (1 * 1) / ((3 / 4) * (3 / 4)) := div_le_div₀ (by positivity)
              (mul_le_mul hnum1_high hnum2_high (by positivity) zero_le_one)
              (by norm_num) (mul_le_mul hden1_low hden2_low (by norm_num) (by linarith))
        _ = (4 / 3 : ℝ) ^ 2 := by norm_num
    have hrpow_le :
        ((Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
            Gamma (2 - (z + bh.horizonHalfLength) / bh.period)) /
          (Gamma ((z + bh.horizonHalfLength) / bh.period) *
            Gamma (1 - (z - bh.horizonHalfLength) / bh.period))) ^ (1 / 2 : ℝ) ≤ 4 / 3 := by
      have h1 := rpow_le_rpow (by positivity) hquot_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← rpow_natCast (4 / 3 : ℝ) 2, ← rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hexp_p : 0 ≤ exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) :=
      (exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le hexp_p) hw_nonneg
    linarith [show exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (4 / 3 : ℝ) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) =
      exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) * (4 / 3 : ℝ) *
        ((((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) by ring]

/-- Lower bound on the pole-to-pole axis distance $D$ (Section 2.2, eq. (34)). -/
theorem poleAxisDistance_ge :
    exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
      (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
      (Real.pi * bh.period / 2) ≤ bh.poleAxisDistance := by
  have hle : bh.horizonHalfLength ≤ bh.halfPeriod := bh.horizonHalfLength_lt_halfPeriod.le
  have hL : 0 < bh.period := bh.period_pos
  have hint_weight : IntervalIntegrable
      (fun z ↦ (((z - bh.horizonHalfLength) / bh.period) *
        (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ)))
      volume bh.horizonHalfLength bh.halfPeriod :=
    intervalIntegrable_inv_sqrt_axis_weights bh.horizonHalfLength_pos
      bh.two_mul_horizonHalfLength_lt_period
  have hint_low := hint_weight.const_mul
    (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
      (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)))
  have hint_high := hint_weight.const_mul
    (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) * (4 / 3 : ℝ))
  have hint_pot : IntervalIntegrable (fun z ↦ (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ)))
      volume bh.horizonHalfLength bh.halfPeriod := by
    refine hint_high.mono_fun' ?_ ?_
    · rw [uIoc_of_le hle]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro z hz
      have hz2 : z ≤ bh.period / 2 := hz.2
      have hL_ne : bh.period ≠ 0 := hL.ne'
      have h1 : 0 < (z + bh.horizonHalfLength) / bh.period :=
        div_pos (by linarith [bh.horizonHalfLength_pos, hz.1]) hL
      have h2 : 0 < 1 - (z - bh.horizonHalfLength) / bh.period := by
        rw [sub_pos, div_lt_iff₀ hL]; linarith [bh.horizonHalfLength_pos]
      have h3 : 0 < (z - bh.horizonHalfLength) / bh.period := div_pos (sub_pos.mpr hz.1) hL
      have h4 : 0 < 1 - (z + bh.horizonHalfLength) / bh.period := by
        rw [sub_pos, div_lt_iff₀ hL]; linarith [bh.two_mul_horizonHalfLength_lt_period]
      have hden_ne : Gamma ((z - bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z + bh.horizonHalfLength) / bh.period) ≠ 0 :=
        (mul_pos (Gamma_pos_of_pos h3) (Gamma_pos_of_pos h4)).ne'
      have hpot_ne : bh.axisExpPotential z ≠ 0 := by
        rw [bh.axisExpPotential_def]
        exact div_ne_zero (mul_ne_zero (exp_pos _).ne'
          (mul_pos (Gamma_pos_of_pos h1) (Gamma_pos_of_pos h2)).ne') hden_ne
      have hcont_pot : ContinuousAt bh.axisExpPotential z := by
        have heq_pot : bh.axisExpPotential = fun t ↦
            exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
              (Gamma ((t + bh.horizonHalfLength) / bh.period) *
                Gamma (1 - (t - bh.horizonHalfLength) / bh.period)) /
              (Gamma ((t - bh.horizonHalfLength) / bh.period) *
                Gamma (1 - (t + bh.horizonHalfLength) / bh.period)) :=
          funext fun t ↦ bh.axisExpPotential_def t
        rw [heq_pot]
        have hc1 : ContinuousAt (fun t ↦ Gamma ((t + bh.horizonHalfLength) / bh.period)) z :=
          ContinuousAt.comp (g := Gamma) (hasDerivAt_Gamma_of_pos h1).continuousAt (by fun_prop)
        have hc2 : ContinuousAt (fun t ↦ Gamma (1 - (t - bh.horizonHalfLength) / bh.period)) z :=
          ContinuousAt.comp (g := Gamma) (hasDerivAt_Gamma_of_pos h2).continuousAt (by fun_prop)
        have hc3 : ContinuousAt (fun t ↦ Gamma ((t - bh.horizonHalfLength) / bh.period)) z :=
          ContinuousAt.comp (g := Gamma) (hasDerivAt_Gamma_of_pos h3).continuousAt (by fun_prop)
        have hc4 : ContinuousAt (fun t ↦ Gamma (1 - (t + bh.horizonHalfLength) / bh.period)) z :=
          ContinuousAt.comp (g := Gamma) (hasDerivAt_Gamma_of_pos h4).continuousAt (by fun_prop)
        exact ((continuousAt_const.mul (hc1.mul hc2)).div (hc3.mul hc4) hden_ne)
      exact (hcont_pot.rpow_const (Or.inl hpot_ne)).continuousWithinAt
    · rw [uIoc_of_le hle, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun z hz ↦ ?_
      have hbounds := bh.axisExpPotential_neg_half_bounds hz.1 hz.2
      have hnonneg : 0 ≤ (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ)) := by
        refine le_trans ?_ hbounds.1
        have hz2 : z ≤ bh.period / 2 := hz.2
        have hw_nn : 0 ≤ (((z - bh.horizonHalfLength) / bh.period) *
            (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ)) :=
          rpow_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hz.1.le) hL.le)
            (sub_nonneg.mpr ((div_le_one hL).mpr
              (by linarith [bh.two_mul_horizonHalfLength_lt_period])))) _
        have hG1 : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
        have hG2 : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hbounds.2
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hle hint_low hint_pot
    (fun z hz ↦ (bh.axisExpPotential_neg_half_bounds hz.1 hz.2.le).1)
  rw [intervalIntegral.integral_const_mul] at hmono
  have heval : (∫ z in bh.horizonHalfLength..bh.halfPeriod,
      (((z - bh.horizonHalfLength) / bh.period) *
        (1 - (z + bh.horizonHalfLength) / bh.period)) ^ (-(1 / 2 : ℝ))) =
      Real.pi * bh.period / 2 :=
    integral_inv_sqrt_axis_weights bh.horizonHalfLength_pos bh.two_mul_horizonHalfLength_lt_period
  rw [heval] at hmono
  exact hmono

theorem poleAxisDistance_pos : 0 < bh.poleAxisDistance := by
  refine lt_of_lt_of_le ?_ bh.poleAxisDistance_ge
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : 0 < bh.period := bh.period_pos
  have hG1 : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
  have hG2 : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  positivity

/-- Sharp lower bound $D^2 / A \ge \frac{81\pi}{8192}\left(\frac{L}{2m} - 1\right)$ for any
MKN black hole (Section 2.2, eqs. (35)--(36)). -/
theorem poleAxisDistance_sq_div_horizonArea_ge_sharp :
    (81 * Real.pi / 8192) * (bh.period / (2 * bh.horizonHalfLength) - 1) ≤
      bh.poleAxisDistance ^ 2 / bh.horizonArea := by
  have hD_low := bh.poleAxisDistance_ge
  have hD_low_pos : 0 < exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
      (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
      (Real.pi * bh.period / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hL : 0 < bh.period := bh.period_pos
    have hG1 : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
    have hG2 : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
    positivity
  have hD2_ge :
      (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
        (Real.pi * bh.period / 2)) ^ 2 ≤ bh.poleAxisDistance ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hD_low_pos, abs_of_pos bh.poleAxisDistance_pos]; exact hD_low)
  have hG_half_le : Gamma (1 / 2) ≤ 2 := by
    rw [Gamma_one_half_eq, Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_four]
  have hG_half_pos : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  have hG_u_pos : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
  have hexp_sq :
      (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)) ^ 2 =
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) := by
    rw [← exp_nsmul]
    congr 1
    ring
  have hrpow_sq :
      ((Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ))) ^ 2 =
        (Gamma bh.horizonRatio * Gamma (1 / 2))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul (mul_pos hG_u_pos hG_half_pos).le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, rpow_neg_one]
  have hD2_simp :
      exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (81 * Real.pi ^ 2 * bh.period ^ 2 / 2048) * (Gamma bh.horizonRatio)⁻¹ ≤
        bh.poleAxisDistance ^ 2 := by
    have hrew :
        (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
          (9 / 16 : ℝ) * (Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ)) *
          (Real.pi * bh.period / 2)) ^ 2 =
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
          (81 * Real.pi ^ 2 * bh.period ^ 2 / 1024) * (Gamma bh.horizonRatio)⁻¹ *
          (Gamma (1 / 2))⁻¹ := by
      calc _ = (exp (-2 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)) ^ 2 *
              ((Gamma bh.horizonRatio * Gamma (1 / 2)) ^ (-(1 / 2 : ℝ))) ^ 2 *
              (81 * Real.pi ^ 2 * bh.period ^ 2 / 1024) := by ring
        _ = exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
              (Gamma bh.horizonRatio * Gamma (1 / 2))⁻¹ *
              (81 * Real.pi ^ 2 * bh.period ^ 2 / 1024) := by rw [hexp_sq, hrpow_sq]
        _ = _ := by rw [mul_inv]; ring
    have hinv_half : (1 / 2 : ℝ) ≤ (Gamma (1 / 2))⁻¹ := by
      simpa only [one_div] using inv_anti₀ hG_half_pos hG_half_le
    calc exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
          (81 * Real.pi ^ 2 * bh.period ^ 2 / 2048) * (Gamma bh.horizonRatio)⁻¹
        = exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
            (81 * Real.pi ^ 2 * bh.period ^ 2 / 1024) * (Gamma bh.horizonRatio)⁻¹ * (1 / 2) := by
          ring
      _ ≤ exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
            (81 * Real.pi ^ 2 * bh.period ^ 2 / 1024) * (Gamma bh.horizonRatio)⁻¹ *
            (Gamma (1 / 2))⁻¹ := by gcongr
      _ ≤ bh.poleAxisDistance ^ 2 := by linarith [hD2_ge, hrew]
  have hG_one_sub : Gamma (1 - bh.horizonRatio) ≤ (1 - bh.horizonRatio)⁻¹ :=
    Gamma_one_sub_le_inv bh.horizonRatio_pos bh.horizonRatio_lt_one
  have hA_le :
      bh.horizonArea ≤
        8 * Real.pi * bh.horizonHalfLength * bh.period *
          ((1 - bh.horizonRatio)⁻¹ * (Gamma bh.horizonRatio)⁻¹) *
          exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) := by
    rw [bh.horizonArea_def, div_eq_mul_inv]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hm : 0 ≤ bh.horizonHalfLength := bh.horizonHalfLength_pos.le
    have hL : 0 ≤ bh.period := bh.period_pos.le
    gcongr
  have hA_bound_pos :
      0 < 8 * Real.pi * bh.horizonHalfLength * bh.period *
        ((1 - bh.horizonRatio)⁻¹ * (Gamma bh.horizonRatio)⁻¹) *
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm : 0 < bh.horizonHalfLength := bh.horizonHalfLength_pos
    have hL : 0 < bh.period := bh.period_pos
    have h1u : 0 < 1 - bh.horizonRatio := bh.one_sub_horizonRatio_pos
    positivity
  have hdiv := div_le_div₀ (sq_nonneg _) hD2_simp bh.horizonArea_pos hA_le
  have h_alg :
      (exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (81 * Real.pi ^ 2 * bh.period ^ 2 / 2048) * (Gamma bh.horizonRatio)⁻¹) /
      (8 * Real.pi * bh.horizonHalfLength * bh.period *
        ((1 - bh.horizonRatio)⁻¹ * (Gamma bh.horizonRatio)⁻¹) *
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)) =
      (81 * Real.pi / 8192) * (bh.period / (2 * bh.horizonHalfLength) - 1) := by
    have hexp_ne : exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) ≠ 0 :=
      (exp_pos _).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hm_ne : bh.horizonHalfLength ≠ 0 := bh.horizonHalfLength_pos.ne'
    have hL_ne : bh.period ≠ 0 := bh.period_pos.ne'
    have hGu_ne : (Gamma bh.horizonRatio)⁻¹ ≠ 0 := inv_ne_zero hG_u_pos.ne'
    have h1u_ne : 1 - bh.horizonRatio ≠ 0 := bh.one_sub_horizonRatio_pos.ne'
    rw [bh.horizonRatio_def] at hGu_ne h1u_ne ⊢
    have hG_inv : Gamma (bh.horizonHalfLength * bh.period⁻¹ * 2) *
        (Gamma (bh.horizonHalfLength * bh.period⁻¹ * 2))⁻¹ = 1 := by
      refine mul_inv_cancel₀ ?_
      have heq_arg : bh.horizonHalfLength * bh.period⁻¹ * 2 = bh.horizonRatio := by
        rw [bh.horizonRatio_def]; ring
      rw [heq_arg]
      exact hG_u_pos.ne'
    have heq_gamma : Gamma (bh.horizonHalfLength * 2 / bh.period) =
        Gamma (bh.horizonHalfLength * bh.period⁻¹ * 2) := by
      congr 1; ring
    field_simp [hexp_ne, hpi_ne, hm_ne, hL_ne, hGu_ne, h1u_ne]
    rw [heq_gamma]
    linear_combination (-(bh.horizonHalfLength * 32768) + bh.period * 16384) * hG_inv
  linarith

/-- **Proposition 1 (`\label{P1}`, `\label{RATIOB}`)**: For any Myers / Korotkin--Nicolai
static periodic black hole, the pole-to-pole axis distance $D$ and horizon area $A$ satisfy
$$\frac{D^2}{A} \ge \frac{1}{130}\left(\frac{L}{2m} - 1\right).$$ -/
theorem poleAxisDistance_sq_div_horizonArea_ge :
    (1 / 130 : ℝ) * (bh.period / (2 * bh.horizonHalfLength) - 1) ≤
      bh.poleAxisDistance ^ 2 / bh.horizonArea := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hcoeff : (1 / 130 : ℝ) ≤ 81 * Real.pi / 8192 := by linarith
  have hratio_nonneg : 0 ≤ bh.period / (2 * bh.horizonHalfLength) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (mul_pos zero_lt_two bh.horizonHalfLength_pos)]
    linarith [bh.two_mul_horizonHalfLength_lt_period]
  exact le_trans (mul_le_mul_of_nonneg_right hcoeff hratio_nonneg)
    bh.poleAxisDistance_sq_div_horizonArea_ge_sharp

/-- Consequence of Proposition 1 (`\label{P1}`) used in Theorem 3 (`\label{MAIN3}`): if
$D / \sqrt{A} < 1 / 12$, then $L / m < 4$. -/
theorem periodMassRatio_lt_four_of_distance_ratio_lt
    (hD : bh.poleAxisDistance / Real.sqrt bh.horizonArea < 1 / 12) :
    bh.periodMassRatio < 4 := by
  by_contra hge
  push Not at hge
  have hLm : 4 * bh.horizonHalfLength ≤ bh.period :=
    (le_div_iff₀ bh.horizonHalfLength_pos).mp hge
  have hratio1 : 1 ≤ bh.period / (2 * bh.horizonHalfLength) - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two,
      le_div_iff₀ (mul_pos zero_lt_two bh.horizonHalfLength_pos)]
    linarith
  have hP1 := bh.poleAxisDistance_sq_div_horizonArea_ge
  have hsq_lt : bh.poleAxisDistance ^ 2 / bh.horizonArea < (1 / 12 : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ bh.poleAxisDistance / Real.sqrt bh.horizonArea :=
      div_nonneg bh.poleAxisDistance_pos.le (Real.sqrt_nonneg _)
    have hsq : (bh.poleAxisDistance / Real.sqrt bh.horizonArea) ^ 2 < (1 / 12 : ℝ) ^ 2 := by
      nlinarith
    rwa [div_pow, Real.sq_sqrt bh.horizonArea_pos.le] at hsq
  linarith

end MKNBlackHole

end Papers.arxiv_2407_16960
