module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11084.ContourSetup
public import Papers.arxiv_2405_11084.DyadicConvolutionBound

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2405_11084.ConreyGhoshGonek
import Papers.arxiv_2405_11084.DirichletCoeffs
import Papers.arxiv_2405_11084.OscillatorySeriesBound

/-!
# Reflected Contour Integral Estimate `contourJ1_bound`

This module formalizes the conditional upper bound (`\eqref{eq:J1bound}`) for the reflected
logarithmic-derivative integral $J_1$ from Section 3.3 of W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`) under
standard Lean axioms (assuming `RiemannHypothesis` explicitly as a hypothesis):

$$
J_1 \ll \frac{\Delta \log \mathbf{T}}{\log \log \mathbf{T}} +
  \mathbf{T} \mathscr{L}^{-\Theta / 4}.
$$

## Main declarations

* `Papers.arxiv_2405_11084.contourJ1_bound`: conditional bound on `contourJ1 y p T₁ T₂`
  for primes `p` in `[primeScaleLower Tbf Theta, primeScaleUpper y Tbf Theta]` when
  `Tbf ≥ T₀(y)`.

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 3.3):
  - `\eqref{eq:J1bound}`: `contourJ1_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11084

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped LSeries.notation

private lemma contourJ1_eq (y x T₁ T₂ : ℝ) :
    contourJ1 y x T₁ T₂ =
      ((x : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂, logDeriv riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) *
          riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          PaperLib.RiemannZeta.chiFactor
            (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) :=
  rfl

private lemma subExpScale_eq (Tbf : ℝ) :
    subExpScale Tbf = Real.exp (Real.log Tbf / Real.log (Real.log Tbf)) :=
  rfl

private lemma deltaSpan_eq (T₁ T₂ : ℝ) : deltaSpan T₁ T₂ = T₂ - T₁ :=
  rfl

private lemma rightAbscissa_eq (x : ℝ) : rightAbscissa x = 1 + 1 / Real.log x :=
  rfl

private lemma primeScaleLower_eq (Tbf Theta : ℝ) :
    primeScaleLower Tbf Theta = Tbf * (subExpScale Tbf) ^ (-Theta) :=
  rfl

private lemma primeScaleUpper_eq (y Tbf Theta : ℝ) :
    primeScaleUpper y Tbf Theta = Real.exp (Real.pi / |y|) * primeScaleLower Tbf Theta :=
  rfl

private lemma cggFactor_zero_eq (s : ℂ) : cggFactor 0 s = 1 :=
  rfl

private lemma cggMainFactor_zero_eq (v : ℝ) : cggMainFactor 0 v = 1 :=
  rfl

private lemma log_sq_le_subExpScale_quarter {Tbf : ℝ} (hT : Real.exp 16384 ≤ Tbf) :
    (Real.log Tbf) ^ 2 ≤ (subExpScale Tbf) ^ (1 / 4 : ℝ) := by
  have hT_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hT
  set u : ℝ := Real.log Tbf
  have hu : 16384 ≤ u := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hu_pos : 0 < u := by linarith only [hu]
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu])
  have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hlog_q : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hq_pos]
  rw [Real.log_rpow hu_pos] at hlog_q
  have hlog_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by linarith only [hlog_q]
  have hlog_nn : 0 ≤ Real.log u := hlog_u_pos.le
  have hsq1 : (Real.log u) ^ 2 ≤ 16 * (u ^ (1 / 4 : ℝ)) ^ 2 := by
    nlinarith only [hlog_le, hlog_nn]
  have hq2 : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  have h128 : (128 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
    have h1 : (128 : ℝ) = (16384 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hu (by norm_num)
  have hrt2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu_pos]; norm_num
  have h8sq : 8 * (Real.log u) ^ 2 ≤ u := by
    rw [hq2] at hsq1
    have hq_nn : 0 ≤ u ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu_pos.le _
    nlinarith only [hsq1, h128, hrt2, hq_nn]
  have h8log : 8 * Real.log u ≤ u / Real.log u := by
    rw [le_div_iff₀ hlog_u_pos]
    nlinarith only [h8sq]
  have hu8_le : u ^ 8 ≤ subExpScale Tbf := by
    rw [subExpScale_eq]
    calc u ^ 8 = Real.exp (8 * Real.log u) := by
          rw [mul_comm (8 : ℝ), Real.exp_mul, Real.exp_log hu_pos]
          exact (Real.rpow_natCast u 8).symm
      _ ≤ Real.exp (u / Real.log u) := Real.exp_le_exp.mpr h8log
  have hrpow := Real.rpow_le_rpow (by positivity) hu8_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hu2 : (u ^ 8) ^ (1 / 4 : ℝ) = u ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
  rwa [hu2] at hrpow

private lemma subExpScale_pow_Theta_le_self {Tbf Theta : ℝ}
    (hTbf : Real.exp (Real.exp 7) ≤ Tbf) (hTheta : 2 ≤ Theta)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf)) :
    (subExpScale Tbf) ^ Theta ≤ Tbf := by
  obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hTheta_sq : Theta ≤ Theta ^ 2 := by nlinarith only [hTheta]
  have hdiv1 : Theta / Real.log (Real.log Tbf) ≤ 1 :=
    (div_le_one (by linarith only [hll7])).mpr (hTheta_sq.trans hll_Theta)
  have hexp_le : Real.log Tbf / Real.log (Real.log Tbf) * Theta ≤ Real.log Tbf := by
    calc Real.log Tbf / Real.log (Real.log Tbf) * Theta
        = (Theta / Real.log (Real.log Tbf)) * Real.log Tbf := by ring
      _ ≤ 1 * Real.log Tbf := mul_le_mul_of_nonneg_right hdiv1 (by linarith only [hlog1096])
      _ = Real.log Tbf := one_mul _
  calc (subExpScale Tbf) ^ Theta
      = Real.exp ((Real.log Tbf / Real.log (Real.log Tbf)) * Theta) := by
        rw [subExpScale_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    _ ≤ Real.exp (Real.log Tbf) := Real.exp_le_exp.mpr hexp_le
    _ = Tbf := Real.exp_log hTbf_pos

private lemma rpow_half_mul_log_sq_le {Tbf Theta : ℝ}
    (hTbf : Real.exp (Real.exp 7) ≤ Tbf) (h16384 : Real.exp 16384 ≤ Tbf)
    (hTheta : 2 ≤ Theta) (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf)) :
    Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2 ≤ Tbf * (subExpScale Tbf) ^ (-Theta / 4) := by
  set L_scale := subExpScale Tbf
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hL_gt1 : 1 < L_scale := (subExpScale_bounds hTbf).1
  have hL_pos : 0 < L_scale := by linarith only [hL_gt1]
  have hlog2_le_L4 : (Real.log Tbf) ^ 2 ≤ L_scale ^ (1 / 4 : ℝ) :=
    log_sq_le_subExpScale_quarter h16384
  have hL_Theta : L_scale ^ Theta ≤ Tbf := subExpScale_pow_Theta_le_self hTbf hTheta hll_Theta
  have h1 : L_scale ^ (Theta / 4) ≤ Tbf ^ (1 / 4 : ℝ) := by
    rw [show Theta / 4 = Theta * (1 / 4 : ℝ) by ring, Real.rpow_mul hL_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hL_Theta (by norm_num)
  have h2 : (Real.log Tbf) ^ 2 ≤ Tbf ^ (1 / 4 : ℝ) := by
    have hle : L_scale ^ (1 / 4 : ℝ) ≤ L_scale ^ (Theta / 4) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta])
    exact (hlog2_le_L4.trans hle).trans h1
  have hq : L_scale ^ (Theta / 4) * (Real.log Tbf) ^ 2 ≤ Tbf ^ (1 / 2 : ℝ) := by
    calc L_scale ^ (Theta / 4) * (Real.log Tbf) ^ 2
        ≤ Tbf ^ (1 / 4 : ℝ) * Tbf ^ (1 / 4 : ℝ) :=
          mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hTbf_pos.le _)
      _ = Tbf ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hTbf_pos]; norm_num
  have hmul : L_scale ^ (-Theta / 4) * L_scale ^ (Theta / 4) = 1 := by
    rw [← Real.rpow_add hL_pos, show -Theta / 4 + Theta / 4 = 0 by ring, Real.rpow_zero]
  calc Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2
      = (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 4)) *
          (L_scale ^ (Theta / 4) * (Real.log Tbf) ^ 2) := by
        calc Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2
            = Tbf ^ (1 / 2 : ℝ) * 1 * (Real.log Tbf) ^ 2 := by ring
          _ = Tbf ^ (1 / 2 : ℝ) * (L_scale ^ (-Theta / 4) * L_scale ^ (Theta / 4)) *
                (Real.log Tbf) ^ 2 := by rw [hmul]
          _ = _ := by ring
    _ ≤ (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 4)) * Tbf ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (Tbf ^ (1 / 2 : ℝ) * Tbf ^ (1 / 2 : ℝ)) * L_scale ^ (-Theta / 4) := by ring
    _ = Tbf * L_scale ^ (-Theta / 4) := by
        rw [← Real.rpow_add hTbf_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.rpow_one]

private lemma prime_range_t_bounds {y Theta T₁ T₂ : ℝ} {p : ℕ}
    (hTheta : 2 ≤ Theta) (hTbf_exp : Real.exp (Real.exp 7) ≤ midHeight T₁ T₂)
    (hT₀ : Real.exp (max 16384 (200 * Real.exp (Real.pi / |y| + 1))) ≤ midHeight T₁ T₂)
    (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)))
    (hll_y : |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)))
    (hp : p.Prime)
    (hx_lo : primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ))
    (hx_hi : (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta) :
    let Tbf := midHeight T₁ T₂
    let L_scale := subExpScale Tbf
    let xp : ℝ := (p : ℝ)
    let t' : ℝ := (T₁ + y) / (2 * Real.pi * xp)
    let t : ℝ := (T₂ + y) / (2 * Real.pi * xp)
    let κ : ℝ := L_scale ^ (Theta / 4)
    10 ≤ xp ∧ 10 * xp ≤ T₁ + y ∧
      L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|)) ≤ t' ∧
      10 ≤ t' ∧ Real.exp 1 ≤ κ ∧ κ ≤ t / Real.exp 1 ∧ t ≤ L_scale ^ Theta := by
  set Tbf := midHeight T₁ T₂
  set L_scale := subExpScale Tbf
  set xp : ℝ := (p : ℝ)
  set t' : ℝ := (T₁ + y) / (2 * Real.pi * xp)
  set t : ℝ := (T₂ + y) / (2 * Real.pi * xp)
  set κ : ℝ := L_scale ^ (Theta / 4)
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp
  have hxp_pos : 0 < xp := Nat.cast_pos.mpr hp.pos
  have h2pix_pos : 0 < 2 * Real.pi * xp := by positivity
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf_exp
  have hL_pos : 0 < L_scale := by linarith only [hL_gt1]
  obtain ⟨_, _, _, _, _, hT₁y_lo, hT₂y_hi⟩ := midHeight_comparability hT₁ h12 h21
  obtain ⟨_, hlogx_lo, _, _, _, _⟩ :=
    log_prime_approx hTheta hTbf_exp hll_Theta hll_y hx_lo hx_hi
  have h200 : 200 * Real.exp (Real.pi / |y| + 1) ≤ Real.log Tbf :=
    (Real.le_log_iff_exp_le hTbf_pos).mpr ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hT₀)
  have hL_200 : 200 * Real.exp (Real.pi / |y| + 1) ≤ L_scale := h200.trans hlog_le_L
  have hxp_ge10 : 10 ≤ xp := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he2 : (7.29 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith only [he1]
    have he3 : (10 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3, pow_succ]
      nlinarith only [he1, he2]
    have hlog10 : Real.log 10 < Real.log xp := by
      calc Real.log 10 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) he3
        _ = 3 := Real.log_exp 3
        _ ≤ Real.log xp := by linarith only [hlog1096, hlogx_lo]
    exact le_of_lt ((Real.log_lt_log_iff (by norm_num) hxp_pos).mp hlog10)
  have hx_hi' : xp ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
    simpa only [primeScaleUpper_eq, primeScaleLower_eq] using hx_hi
  have ht'_lo : L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|)) ≤ t' := by
    have hden : 2 * Real.pi * xp ≤
        2 * Real.pi * (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) := by gcongr
    have hdiv : ((1 / 2 : ℝ) * Tbf) /
          (2 * Real.pi * (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)))) ≤ t' :=
      div_le_div₀ (by positivity) hT₁y_lo h2pix_pos hden
    have heq : ((1 / 2 : ℝ) * Tbf) /
          (2 * Real.pi * (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)))) =
        L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|)) := by
      have hinv : (L_scale ^ (-Theta))⁻¹ = L_scale ^ Theta := by
        rw [Real.rpow_neg hL_pos.le, inv_inv]
      have hpow_ne : L_scale ^ (-Theta) ≠ 0 := (Real.rpow_pos_of_pos hL_pos (-Theta)).ne'
      field_simp [hTbf_pos.ne', Real.pi_ne_zero, (Real.exp_pos (Real.pi / |y|)).ne', hpow_ne]
      rw [← hinv]
      field_simp [hpow_ne]
      norm_num
    linarith only [hdiv, heq]
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hL_le_Theta : L_scale ≤ L_scale ^ Theta := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta] : (1 : ℝ) ≤ Theta)
  have hL_le_34 : L_scale ≤ L_scale ^ (3 * Theta / 4) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le
        (by linarith only [hTheta] : (1 : ℝ) ≤ 3 * Theta / 4)
  have h40pi : 40 * Real.pi * Real.exp (Real.pi / |y|) ≤ L_scale ^ Theta := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hpos_e : 0 < Real.exp (Real.pi / |y|) := Real.exp_pos _
    have h2 : 40 * Real.pi * Real.exp (Real.pi / |y|) ≤
        200 * (Real.exp (Real.pi / |y|) * Real.exp 1) := by
      calc 40 * Real.pi * Real.exp (Real.pi / |y|)
          ≤ 40 * 4 * Real.exp (Real.pi / |y|) := by gcongr
        _ ≤ 200 * (Real.exp (Real.pi / |y|) * 1) := by nlinarith only [hpos_e]
        _ ≤ 200 * (Real.exp (Real.pi / |y|) * Real.exp 1) := by gcongr
    rw [← Real.exp_add] at h2
    exact h2.trans (hL_200.trans hL_le_Theta)
  have ht'_ge10 : 10 ≤ t' := by
    have h2 : 10 ≤ L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h40pi]
    exact h2.trans ht'_lo
  have h10xp : 10 * xp ≤ T₁ + y := by
    have h1 : 10 * (2 * Real.pi * xp) ≤ T₁ + y := by
      dsimp [t'] at ht'_ge10
      rwa [le_div_iff₀ h2pix_pos] at ht'_ge10
    have h2pi : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
    nlinarith only [h1, h2pi, hxp_pos]
  have hκ_ge_e : Real.exp 1 ≤ κ := by
    have hexp2_lt : Real.exp 2 ≤ Real.log Tbf := by
      have hexp2 : Real.exp 2 ≤ (4 / 3 : ℝ) ^ 8 := by
        rw [show (2 : ℝ) = (8 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_quarter_le 8
      linarith only [hexp2, hlog1096, show ((4 / 3 : ℝ) ^ 8 : ℝ) < 10 by norm_num]
    have h1 : Real.exp 1 ≤ L_scale ^ (1 / 2 : ℝ) := by
      rw [show Real.exp 1 = (Real.exp 2) ^ (1 / 2 : ℝ) by rw [← Real.exp_mul]; norm_num]
      exact Real.rpow_le_rpow (Real.exp_pos 2).le (hexp2_lt.trans hlog_le_L) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta]))
  have ht'_t : t' < t := div_lt_div_of_pos_right (by linarith only [h12]) h2pix_pos
  have hκ_hi : κ ≤ t / Real.exp 1 := by
    have hpos_ee : 0 < Real.exp (Real.pi / |y|) * Real.exp 1 := by positivity
    have h1 : 4 * Real.pi * Real.exp (Real.pi / |y|) * Real.exp 1 ≤
        L_scale ^ (3 * Theta / 4) := by
      have h2 : 4 * Real.pi * Real.exp (Real.pi / |y|) * Real.exp 1 ≤
          200 * (Real.exp (Real.pi / |y|) * Real.exp 1) := by
        calc 4 * Real.pi * Real.exp (Real.pi / |y|) * Real.exp 1
            ≤ 4 * 4 * Real.exp (Real.pi / |y|) * Real.exp 1 := by gcongr
          _ = 16 * (Real.exp (Real.pi / |y|) * Real.exp 1) := by ring
          _ ≤ 200 * (Real.exp (Real.pi / |y|) * Real.exp 1) := by nlinarith only [hpos_ee]
      rw [← Real.exp_add] at h2
      exact h2.trans (hL_200.trans hL_le_34)
    have h2 : L_scale ^ (Theta / 4) * (4 * Real.pi * Real.exp (Real.pi / |y|) * Real.exp 1) ≤
        L_scale ^ Theta := by
      calc L_scale ^ (Theta / 4) * (4 * Real.pi * Real.exp (Real.pi / |y|) * Real.exp 1)
          ≤ L_scale ^ (Theta / 4) * L_scale ^ (3 * Theta / 4) := by gcongr
        _ = L_scale ^ Theta := by rw [← Real.rpow_add hL_pos]; congr 1; ring
    have h3 : κ ≤ (L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|))) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), le_div_iff₀ (by positivity)]
      linarith only [h2]
    exact h3.trans (div_le_div_of_nonneg_right (ht'_lo.trans ht'_t.le) (Real.exp_pos 1).le)
  have ht_le : t ≤ L_scale ^ Theta := by
    have hden : 2 * Real.pi * (Tbf * L_scale ^ (-Theta)) ≤ 2 * Real.pi * xp := by
      have hx_lo' : Tbf * L_scale ^ (-Theta) ≤ xp := by
        simpa only [primeScaleLower_eq] using hx_lo
      gcongr
    have hdiv : t ≤ (3 * Tbf) / (2 * Real.pi * (Tbf * L_scale ^ (-Theta))) :=
      div_le_div₀ (by positivity) hT₂y_hi (by positivity) hden
    have heq : (3 * Tbf) / (2 * Real.pi * (Tbf * L_scale ^ (-Theta))) =
        (3 / (2 * Real.pi)) * L_scale ^ Theta := by
      have hinv : (L_scale ^ (-Theta))⁻¹ = L_scale ^ Theta := by
        rw [Real.rpow_neg hL_pos.le, inv_inv]
      have hpow_ne : L_scale ^ (-Theta) ≠ 0 := (Real.rpow_pos_of_pos hL_pos (-Theta)).ne'
      field_simp [hTbf_pos.ne', Real.pi_ne_zero, hpow_ne]
      rw [← hinv]
      field_simp [hpow_ne]
    have h3pi : 3 / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith only [Real.two_le_pi])
    calc t ≤ (3 / (2 * Real.pi)) * L_scale ^ Theta := hdiv.trans_eq heq
      _ ≤ 1 * L_scale ^ Theta := by gcongr
      _ = L_scale ^ Theta := one_mul _
  exact ⟨hxp_ge10, h10xp, ht'_lo, ht'_ge10, hκ_ge_e, hκ_hi, ht_le⟩

private lemma chiKer_continuous (y c : ℝ) (hc : 1 < c) :
    Continuous (fun t : ℝ ↦
      PaperLib.RiemannZeta.chiFactor
        (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hz_re : (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I).re < 1 := by
    simp only [sub_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, ofReal_re, ofReal_im,
      sub_self, sub_zero, add_re, add_zero]
    linarith
  have hopen_re : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hχ_at : ContinuousAt PaperLib.RiemannZeta.chiFactor
      ((fun u : ℝ ↦ 1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I) t) :=
    PaperLib.RiemannZeta.differentiableOn_chiFactor.continuousOn.continuousAt
      (hopen_re.mem_nhds hz_re)
  have hs_cont : ContinuousAt
      (fun u : ℝ ↦ 1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I) t := by
    fun_prop
  exact ContinuousAt.comp (g := PaperLib.RiemannZeta.chiFactor) hχ_at hs_cont

private lemma contourJ1_finite_approx {y T₁ T₂ : ℝ} {p : ℕ} (hp : p.Prime)
    (h12 : T₁ < T₂) (hc_gt1 : 1 < rightAbscissa (p : ℝ)) (hc_le2 : rightAbscissa (p : ℝ) ≤ 2)
    (N_min : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ N : ℕ, N_min ≤ N ∧
      ‖contourJ1 y (p : ℝ) T₁ T₂ -
        ∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) *
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ∫ t in T₂..T₁,
              PaperLib.RiemannZeta.chiFactor
                (1 - ((rightAbscissa (p : ℝ) : ℂ) - (t : ℂ) * Complex.I) +
                  (y : ℂ) * Complex.I) *
                cggFactor 0 ((rightAbscissa (p : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
                (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^
                  (-((rightAbscissa (p : ℝ) : ℂ) - (t : ℂ) * Complex.I)) *
                (-Complex.I))‖ ≤ eps := by
  set xp : ℝ := (p : ℝ)
  set c : ℝ := rightAbscissa xp
  have hp_pos : (0 : ℝ) < xp := Nat.cast_pos.mpr hp.pos
  have hxp_ne : xp ≠ 0 := hp_pos.ne'
  have hc_eq : c = 1 + 1 / Real.log xp := rightAbscissa_eq xp
  have heps_c0 : 0 < 1 / Real.log xp := by linarith only [hc_gt1, hc_eq]
  have heps_c1 : 1 / Real.log xp ≤ 1 := by linarith only [hc_le2, hc_eq]
  obtain ⟨hsumm_base, _⟩ := log_div_rpow_summable_and_bound heps_c0 heps_c1
  let f_maj : ℕ → ℝ := fun n ↦ Real.log n / (n : ℝ) ^ c
  have hsumm_f : Summable f_maj := by simpa only [f_maj, hc_eq] using hsumm_base
  let chiKer : ℝ → ℂ := fun t ↦
    PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I)
  have hchi_cont : Continuous chiKer := chiKer_continuous y c hc_gt1
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := T₁) (b := T₂)).bddAbove_image
    hchi_cont.norm.continuousOn
  let M_χ : ℝ := max 1 M0
  have hM_pos : 0 < M_χ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M0)
  have hchi_bd : ∀ t ∈ Icc T₁ T₂, ‖chiKer t‖ ≤ M_χ := fun t ht ↦
    (hM0 (mem_image_of_mem _ ht)).trans (le_max_right 1 M0)
  let Delta : ℝ := T₂ - T₁
  have hDelta_pos : 0 < Delta := by dsimp [Delta]; linarith only [h12]
  let xpc : ℝ := xp ^ (-c)
  have hxpc_pos : 0 < xpc := Real.rpow_pos_of_pos hp_pos _
  have hdiff_tend : Tendsto (fun k : ℕ ↦
      (∑' n : ℕ, f_maj n) - ∑ n ∈ Finset.range k, f_maj n) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' n : ℕ, f_maj n)).sub
      hsumm_f.hasSum.tendsto_sum_nat
    simpa only [sub_self] using h1
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdiff_tend)
    (eps / (Delta * xp * M_χ * xpc)) (by positivity)
  refine ⟨max N₀ N_min, le_max_right _ _, ?_⟩
  set N : ℕ := max N₀ N_min
  have hsumm_shift : Summable (fun i : ℕ ↦ f_maj (i + (N + 1))) :=
    hsumm_f.comp_injective fun _ _ h ↦ by omega
  have htail_lt :
      (∑' i : ℕ, f_maj (i + (N + 1))) < eps / (Delta * xp * M_χ * xpc) := by
    have h1 := hN₀ (N + 1) (by omega)
    have hsp := hsumm_f.sum_add_tsum_nat_add (N + 1)
    have heq_sub : (∑' i : ℕ, f_maj (i + (N + 1))) =
        (∑' n : ℕ, f_maj n) - ∑ n ∈ Finset.range (N + 1), f_maj n :=
      eq_sub_of_add_eq' hsp
    rw [Real.dist_eq, sub_zero, ← heq_sub, abs_of_nonneg (tsum_nonneg fun i ↦
      div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) c))] at h1
    exact h1
  let term : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (fun k ↦ star (shiftDirichletCoeff y k)) ((c : ℂ) - (t : ℂ) * Complex.I) n *
      chiKer t * (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))
  have hL_term_norm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term (fun k ↦ star (shiftDirichletCoeff y k))
        ((c : ℂ) - (t : ℂ) * Complex.I) n‖ ≤ f_maj n := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f_maj]
    · rw [LSeries.norm_term_eq, ite_eq_right hn0, norm_star]
      have hre : ((c : ℂ) - (t : ℂ) * Complex.I).re = c := by simp
      rw [hre]
      exact div_le_div_of_nonneg_right
        (norm_shiftDirichletCoeff_le y (Nat.pos_of_ne_zero hn0))
        (Real.rpow_nonneg (Nat.cast_nonneg n) c)
  have hL_summ : ∀ t : ℝ,
      LSeriesSummable (fun k ↦ star (shiftDirichletCoeff y k))
        ((c : ℂ) - (t : ℂ) * Complex.I) := fun t ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hL_term_norm n t) hsumm_f)
  have hterm_norm_Icc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc T₁ T₂ →
      ‖term n t‖ ≤ M_χ * xpc * f_maj n := by
    intro n t ht
    dsimp [term]
    have hxp_norm : ‖(xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))‖ = xpc := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp [xpc]
    rw [norm_mul, norm_mul, hxp_norm]
    have hf_nn : 0 ≤ f_maj n :=
      div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
    calc ‖LSeries.term (fun k ↦ star (shiftDirichletCoeff y k))
            ((c : ℂ) - (t : ℂ) * Complex.I) n‖ * ‖chiKer t‖ * xpc
        ≤ f_maj n * M_χ * xpc := mul_le_mul (mul_le_mul (hL_term_norm n t) (hchi_bd t ht)
            (norm_nonneg _) hf_nn) le_rfl hxpc_pos.le (by positivity)
      _ = M_χ * xpc * f_maj n := by ring
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := by
    intro n
    dsimp [term]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [continuous_const]
    · simp only [LSeries.term_of_ne_zero hn0]
      have h1 : Continuous (fun t : ℝ ↦ ((n : ℂ) ^ ((c : ℂ) - (t : ℂ) * Complex.I))⁻¹) :=
        (Continuous.const_cpow (by fun_prop)
          (Or.inl (Nat.cast_ne_zero.mpr hn0))).inv₀ fun t ↦
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn0))
      have h2 : Continuous (fun t : ℝ ↦ (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hxp_ne))
      exact ((continuous_const.mul h1).mul hchi_cont).mul h2
  have hcont_sum : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦ ∑ n ∈ s, term n t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s has ih =>
      have hstep : (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
          fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t := by
        ext t; exact Finset.sum_insert has
      rw [hstep]; exact (hterm_cont a).add ih
  have hint_sum : ∀ s : Finset ℕ,
      (∫ t in T₁..T₂, ∑ n ∈ s, term n t) = ∑ n ∈ s, ∫ t in T₁..T₂, term n t := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have hstep : (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
          fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t := by
        ext t; exact Finset.sum_insert has
      rw [hstep, intervalIntegral.integral_add ((hterm_cont a).intervalIntegrable T₁ T₂)
        ((hcont_sum s).intervalIntegrable T₁ T₂), ih, Finset.sum_insert has]
  have hsplit_int :
      (∫ t in T₁..T₂, logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I) *
          riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          chiKer t * (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) =
        (∑ n ∈ Finset.Icc 1 N, ∫ t in T₁..T₂, term n t) +
          ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t := by
    have h_eq : ∀ t : ℝ,
        logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I) *
            riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
            chiKer t * (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) =
          (∑ n ∈ Finset.Icc 1 N, term n t) + ∑' i : ℕ, term (i + (N + 1)) t := by
      intro t
      have hre_c : 1 < ((c : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hc_gt1
      rw [← LSeries_star_shiftDirichletCoeff_eq y hre_c, LSeries]
      have hterm_tsum :
          (∑' n : ℕ, LSeries.term (fun k ↦ star (shiftDirichletCoeff y k))
              ((c : ℂ) - (t : ℂ) * Complex.I) n) *
              chiKer t * (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) =
            ∑' n : ℕ, term n t := by
        rw [← tsum_mul_right, ← tsum_mul_right]
      have hsumm_t : Summable (fun n : ℕ ↦ term n t) :=
        ((hL_summ t).mul_right _).mul_right _
      rw [hterm_tsum, ← hsumm_t.sum_add_tsum_nat_add (N + 1)]
      congr 1
      have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange_eq, Finset.sum_insert (by simp)]
      simp [term]
    simp_rw [h_eq]
    have h_int1 : IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Icc 1 N, term n t) volume T₁ T₂ :=
      (hcont_sum (Finset.Icc 1 N)).intervalIntegrable T₁ T₂
    have h_tail_cont :
        ContinuousOn (fun t : ℝ ↦ ∑' i : ℕ, term (i + (N + 1)) t) (Icc T₁ T₂) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_tsum
        (fun i ↦ (hterm_cont (i + (N + 1))).comp continuous_subtype_val)
        (hsumm_shift.mul_left (M_χ * xpc))
        (fun i t ↦ hterm_norm_Icc (i + (N + 1)) t.1 t.2)
    rw [intervalIntegral.integral_add h_int1 (h_tail_cont.intervalIntegrable_of_Icc h12.le),
      hint_sum (Finset.Icc 1 N)]
  have hterm_rewrite : ∀ n ∈ Finset.Icc 1 N,
      ((xp : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) =
        (xp : ℂ) * star (shiftDirichletCoeff y n) *
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            ∫ t in T₂..T₁,
              chiKer t * cggFactor 0 ((c : ℂ) - (t : ℂ) * Complex.I) *
                (((n : ℝ) * xp : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) *
                (-Complex.I)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hfn_eq : (fun t : ℝ ↦ term n t) = fun t : ℝ ↦
        star (shiftDirichletCoeff y n) * (chiKer t *
          cggFactor 0 ((c : ℂ) - (t : ℂ) * Complex.I) *
          (((n : ℝ) * xp : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) := by
      ext t
      dsimp [term]
      rw [LSeries.term_of_ne_zero (by omega), cggFactor_zero_eq, mul_one,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hp_pos.le]
      simp only [Complex.cpow_neg, Complex.ofReal_natCast, div_eq_mul_inv]
      ring
    rw [hfn_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm T₁ T₂,
      intervalIntegral.integral_mul_const]
    set J := ∫ t in T₁..T₂, chiKer t * cggFactor 0 ((c : ℂ) - (t : ℂ) * Complex.I) *
      (((n : ℝ) * xp : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hpi_ne, hI_ne]
  have htail_int :
      ‖((xp : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖ ≤ eps := by
    have hsumm_g : Summable (fun i : ℕ ↦ M_χ * xpc * f_maj (i + (N + 1))) :=
      hsumm_shift.mul_left (M_χ * xpc)
    have h_pt : ∀ t ∈ Set.uIoc T₁ T₂,
        ‖∑' i : ℕ, term (i + (N + 1)) t‖ ≤
          M_χ * xpc * (∑' i : ℕ, f_maj (i + (N + 1))) := by
      intro t ht
      rw [Set.uIoc_of_le h12.le] at ht
      have ht_icc : t ∈ Icc T₁ T₂ := ⟨ht.1.le, ht.2⟩
      have hsumm_norm_t : Summable (fun i : ℕ ↦ ‖term (i + (N + 1)) t‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun i ↦ hterm_norm_Icc (i + (N + 1)) t ht_icc) hsumm_g
      calc ‖∑' i : ℕ, term (i + (N + 1)) t‖
          ≤ ∑' i : ℕ, ‖term (i + (N + 1)) t‖ := norm_tsum_le_tsum_norm hsumm_norm_t
        _ ≤ ∑' i : ℕ, M_χ * xpc * f_maj (i + (N + 1)) :=
            hsumm_norm_t.tsum_le_tsum
              (fun i ↦ hterm_norm_Icc (i + (N + 1)) t ht_icc) hsumm_g
        _ = M_χ * xpc * (∑' i : ℕ, f_maj (i + (N + 1))) := tsum_mul_left
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
    rw [abs_of_pos hDelta_pos] at hb
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpref : ‖(xp : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ xp := by
      have hcast : (xp : ℂ) / (2 * (Real.pi : ℂ)) = ((xp / (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp_pos.le h2pi_pos.le)]
      exact div_le_self hp_pos.le (by linarith only [Real.two_le_pi])
    have hmul_lt : xp * ((M_χ * xpc * (∑' i : ℕ, f_maj (i + (N + 1)))) * Delta) ≤ eps := by
      have h1 := mul_le_mul_of_nonneg_left htail_lt.le
        (mul_nonneg (mul_nonneg hp_pos.le (mul_nonneg hM_pos.le hxpc_pos.le)) hDelta_pos.le)
      have h2 : xp * M_χ * xpc * Delta * (eps / (Delta * xp * M_χ * xpc)) = eps := by
        field_simp [hDelta_pos.ne', hxp_ne, hM_pos.ne', hxpc_pos.ne']
      linarith only [h1, h2]
    calc ‖((xp : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖
        = ‖(xp : ℂ) / (2 * (Real.pi : ℂ))‖ *
            ‖∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖ := norm_mul _ _
      _ ≤ xp * ((M_χ * xpc * (∑' i : ℕ, f_maj (i + (N + 1)))) * Delta) :=
          mul_le_mul hpref hb (norm_nonneg _) hp_pos.le
      _ ≤ eps := hmul_lt
  rw [contourJ1_eq]
  change ‖((xp : ℂ) / (2 * (Real.pi : ℂ))) *
      (∫ t in T₁..T₂, logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I) *
          riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          chiKer t * (xp : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) -
      ∑ n ∈ Finset.Icc 1 N, (xp : ℂ) * star (shiftDirichletCoeff y n) *
        ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ t in T₂..T₁,
            chiKer t * cggFactor 0 ((c : ℂ) - (t : ℂ) * Complex.I) *
              (((n : ℝ) * xp : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) *
              (-Complex.I))‖ ≤ eps
  rw [hsplit_int, mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm_rewrite]
  simpa only [add_sub_cancel_left] using htail_int

private lemma contourJ1_main_sum_bound (hRH : RiemannHypothesis) {y Theta : ℝ}
    (hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ) (N : ℕ),
      Real.exp (Real.exp 7) ≤ midHeight T₁ T₂ →
      Real.exp (max 16384 (200 * Real.exp (Real.pi / |y| + 1))) ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)) →
      |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)) →
      p.Prime →
      primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta →
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊ + 1 ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N,
          if T₁ + y < 2 * Real.pi * ((n : ℝ) * (p : ℝ)) ∧
              2 * Real.pi * ((n : ℝ) * (p : ℝ)) ≤ T₂ + y then
            (p : ℂ) * star (shiftDirichletCoeff y n) *
              ((((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
                CircleMethod.stdExp ((n : ℝ) * (p : ℝ)) *
                cggMainFactor 0 ((n : ℝ) * (p : ℝ)))
          else 0‖ ≤
        C * (deltaSpan T₁ T₂ * Real.log (midHeight T₁ T₂) /
            Real.log (Real.log (midHeight T₁ T₂)) +
          midHeight T₁ T₂ * (subExpScale (midHeight T₁ T₂)) ^ (-Theta / 4)) := by
  obtain ⟨C_dy, hC_dy, hdy⟩ := dyadic_shifted_convolution_sum_bound hRH
  set K_y : ℝ := 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) +
    (Real.log (|y| + 2)) ^ 2 + Real.exp (Real.pi / |y|) + Theta / 4 + 2
  refine ⟨C_dy * K_y, by positivity,
    fun T₁ T₂ p N hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi hN ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  set xp : ℝ := (p : ℝ)
  have hp_pos : (0 : ℝ) < xp := Nat.cast_pos.mpr hp.pos
  have h2pix_pos : 0 < 2 * Real.pi * xp := by positivity
  obtain ⟨hlog1096, hll7, h65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf_exp
  have hL_pos : 0 < L_scale := by linarith only [hL_gt1]
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp
  obtain ⟨hT₁_lt_Tbf, _, _, _, _, _, hT₂y_hi⟩ := midHeight_comparability hT₁ h12 h21
  have hy_abs_le_Tbf : |y| ≤ Tbf := by linarith only [hT₁, hT₁_lt_Tbf, abs_nonneg y]
  have h16384 : Real.exp 16384 ≤ Tbf := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hT₀
  have hlog2_le_L4 : (Real.log Tbf) ^ 2 ≤ L_scale ^ (1 / 4 : ℝ) :=
    log_sq_le_subExpScale_quarter h16384
  have hL_Theta_le_Tbf : L_scale ^ Theta ≤ Tbf :=
    subExpScale_pow_Theta_le_self hTbf_exp hTheta hll_Theta
  obtain ⟨_, _, ht'_lo_scale, ht'_ge10, hκ_ge_e, hκ_hi, ht_le_LTheta⟩ :=
    prime_range_t_bounds hTheta hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi
  set t' : ℝ := (T₁ + y) / (2 * Real.pi * xp)
  set t : ℝ := (T₂ + y) / (2 * Real.pi * xp)
  set κ : ℝ := L_scale ^ (Theta / 4)
  have ht'_t : t' < t := div_lt_div_of_pos_right (by linarith only [h12]) h2pix_pos
  have ht_pos : 0 < t := by linarith only [ht'_ge10, ht'_t]
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 N,
        (if T₁ + y < 2 * Real.pi * ((n : ℝ) * xp) ∧
            2 * Real.pi * ((n : ℝ) * xp) ≤ T₂ + y then
          (p : ℂ) * star (shiftDirichletCoeff y n) *
            ((((n : ℝ) * xp : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
              CircleMethod.stdExp ((n : ℝ) * xp) * cggMainFactor 0 ((n : ℝ) * xp))
        else 0) =
      (p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) *
        star (∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊,
          shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)) := by
    have hcond_iff : ∀ n : ℕ,
        (T₁ + y < 2 * Real.pi * ((n : ℝ) * xp) ∧ 2 * Real.pi * ((n : ℝ) * xp) ≤ T₂ + y) ↔
          n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊ := by
      intro n
      have h1 : T₁ + y < 2 * Real.pi * ((n : ℝ) * xp) ↔ t' < (n : ℝ) := by
        dsimp [t']; rw [div_lt_iff₀ h2pix_pos]
        constructor <;> intro h <;> linarith only [h]
      have h2 : 2 * Real.pi * ((n : ℝ) * xp) ≤ T₂ + y ↔ (n : ℝ) ≤ t := by
        dsimp [t]; rw [le_div_iff₀ h2pix_pos]
        constructor <;> intro h <;> linarith only [h]
      rw [h1, h2, Finset.mem_Ioc, Nat.floor_lt (by linarith only [ht'_ge10]),
        Nat.le_floor_iff (by linarith only [ht'_ge10, ht'_t])]
    have hsub : Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊ ⊆ Finset.Icc 1 N := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have h10 : 10 ≤ ⌊t'⌋₊ := Nat.le_floor ht'_ge10
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 N).filter
        (fun n : ℕ ↦ T₁ + y < 2 * Real.pi * ((n : ℝ) * xp) ∧
          2 * Real.pi * ((n : ℝ) * xp) ≤ T₂ + y) = Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊ := by
      ext n
      simp only [Finset.mem_filter, hcond_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [hfilt, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by
      rw [Finset.mem_Ioc] at hn; exact Nat.cast_pos.mpr (by omega)
    have hadd : CircleMethod.stdExp ((n : ℝ) * xp) = 1 := by
      rw [show (n : ℝ) * xp = ((n * p : ℕ) : ℝ) by push_cast; rfl]
      exact CircleMethod.stdExp_natCast (n * p)
    have hstar_cpow : star ((n : ℂ) ^ ((y : ℂ) * Complex.I)) =
        (n : ℂ) ^ (-(y : ℂ) * Complex.I) := by
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hlog : starRingEnd ℂ (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]
      rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
        Complex.star_def, ← Complex.exp_conj, map_mul, hlog, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1; ring
    rw [hadd, cggMainFactor_zero_eq, mul_one, mul_one,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hp_pos.le,
      star_mul, hstar_cpow]
    simp only [xp, Complex.ofReal_natCast]
    ring
  have hnorm_sum :
      ‖∑ n ∈ Finset.Icc 1 N,
          if T₁ + y < 2 * Real.pi * ((n : ℝ) * xp) ∧
              2 * Real.pi * ((n : ℝ) * xp) ≤ T₂ + y then
            (p : ℂ) * star (shiftDirichletCoeff y n) *
              ((((n : ℝ) * xp : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
                CircleMethod.stdExp ((n : ℝ) * xp) * cggMainFactor 0 ((n : ℝ) * xp))
          else 0‖ =
        xp * ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊,
          shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)‖ := by
    rw [hsum_eq, norm_mul, norm_mul, ← Complex.ofReal_natCast p, Complex.norm_real,
      Real.norm_of_nonneg hp_pos.le, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, norm_star]
    simp
  have hdy_bd := hdy y t' t κ hy ht'_ge10 ht'_t hκ_ge_e hκ_hi
  have h1_le_logdiv : 1 ≤ Real.log Tbf / Real.log (Real.log Tbf) := by
    rw [one_le_div (by linarith only [hll7])]
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog1096] : 0 < Real.log Tbf)]
  have hκ_t_term : (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 ≤
      4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) *
        (Real.log Tbf / Real.log (Real.log Tbf)) := by
    have hκ_pos : 0 < κ := by positivity
    have hκ_t_le : κ / t ≤
        4 * Real.pi * Real.exp (Real.pi / |y|) * L_scale ^ (-3 * Theta / 4) := by
      have h1 : κ / t ≤ L_scale ^ (Theta / 4) /
          (L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|))) :=
        div_le_div_of_nonneg_left hκ_pos.le (by positivity)
          (ht'_lo_scale.trans ht'_t.le)
      have hdiv_eq : L_scale ^ (Theta / 4) /
            (L_scale ^ Theta / (4 * Real.pi * Real.exp (Real.pi / |y|))) =
          4 * Real.pi * Real.exp (Real.pi / |y|) * L_scale ^ (-3 * Theta / 4) := by
        have hrpow : L_scale ^ (Theta / 4) / L_scale ^ Theta = L_scale ^ (-3 * Theta / 4) := by
          rw [← Real.rpow_sub hL_pos]; congr 1; ring
        rw [div_div_eq_mul_div, mul_comm (L_scale ^ (Theta / 4)), mul_div_assoc, hrpow]
      exact h1.trans_eq hdiv_eq
    have hL_34_le : L_scale ^ (-3 * Theta / 4) ≤ L_scale ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta])
    have hrpow_kt : (κ / t) ^ (1 / 2 : ℝ) ≤
        (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) * L_scale ^ (-1 / 4 : ℝ) := by
      calc (κ / t) ^ (1 / 2 : ℝ)
          ≤ (4 * Real.pi * Real.exp (Real.pi / |y|) * L_scale ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (hκ_t_le.trans (by gcongr)) (by norm_num)
        _ = (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) *
              (L_scale ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _)
        _ = (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) * L_scale ^ (-1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hL_pos.le]; norm_num
    have htκ_ge1 : 1 ≤ t / κ + |y| := by
      have h1 : Real.exp 1 ≤ t / κ := (le_div_iff₀ hκ_pos).mpr (by
        calc Real.exp 1 * κ = κ * Real.exp 1 := mul_comm _ _
          _ ≤ (t / Real.exp 1) * Real.exp 1 := by gcongr
          _ = t := div_mul_cancel₀ t (Real.exp_pos 1).ne')
      linarith only [h1, Real.one_le_exp zero_le_one, abs_nonneg y]
    have htκ_le_T2 : t / κ + |y| ≤ Tbf ^ 2 := by
      have hκ_ge1 : 1 ≤ κ := le_trans (Real.one_le_exp zero_le_one) hκ_ge_e
      have htκ_le : t / κ ≤ Tbf :=
        (div_le_self ht_pos.le hκ_ge1).trans (ht_le_LTheta.trans hL_Theta_le_Tbf)
      nlinarith only [htκ_le, hy_abs_le_Tbf, h65536]
    have hlog_sq : (Real.log (t / κ + |y|)) ^ 2 ≤ 4 * L_scale ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (t / κ + |y|) ≤ 2 * Real.log Tbf := by
        calc Real.log (t / κ + |y|) ≤ Real.log (Tbf ^ 2) :=
              Real.log_le_log (by linarith only [htκ_ge1]) htκ_le_T2
          _ = 2 * Real.log Tbf := by rw [Real.log_pow]; norm_num
      have h2 : (Real.log (t / κ + |y|)) ^ 2 ≤ 4 * (Real.log Tbf) ^ 2 := by
        have hnn : 0 ≤ Real.log (t / κ + |y|) := Real.log_nonneg htκ_ge1
        nlinarith only [h1, hnn]
      linarith only [h2, hlog2_le_L4]
    have hL_cancel : L_scale ^ (-1 / 4 : ℝ) * L_scale ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hL_pos]; norm_num
    calc (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2
        ≤ ((4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) * L_scale ^ (-1 / 4 : ℝ)) *
            (4 * L_scale ^ (1 / 4 : ℝ)) :=
          mul_le_mul hrpow_kt hlog_sq (sq_nonneg _) (by positivity)
      _ = 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) *
            (L_scale ^ (-1 / 4 : ℝ) * L_scale ^ (1 / 4 : ℝ)) := by ring
      _ = 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) * 1 := by rw [hL_cancel]
      _ ≤ 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) *
            (Real.log Tbf / Real.log (Real.log Tbf)) := by gcongr
  have hlogκ_eq : Real.log κ = (Theta / 4) * (Real.log Tbf / Real.log (Real.log Tbf)) := by
    rw [show κ = L_scale ^ (Theta / 4) from rfl, Real.log_rpow hL_pos,
      show L_scale = subExpScale Tbf from rfl, subExpScale_eq, Real.log_exp]
  have hx_diff : xp * (t - t') ≤ Delta := by
    have heq : xp * (t - t') = Delta / (2 * Real.pi) := by
      dsimp [t, t', Delta]; rw [deltaSpan_eq]
      field_simp [hp_pos.ne', Real.pi_ne_zero]; ring
    rw [heq]
    exact div_le_self (by dsimp [Delta]; rw [deltaSpan_eq]; linarith only [h12])
      (by linarith only [Real.two_le_pi])
  have hx_tκ : xp * (t / κ) ≤ Tbf * L_scale ^ (-Theta / 4) := by
    have heq : xp * (t / κ) = (T₂ + y) / (2 * Real.pi) * L_scale ^ (-Theta / 4) := by
      dsimp [t, κ]
      rw [show -Theta / 4 = -(Theta / 4) by ring, Real.rpow_neg hL_pos.le]
      field_simp [hp_pos.ne', Real.pi_ne_zero]
    rw [heq]
    have h1 : (T₂ + y) / (2 * Real.pi) ≤ Tbf := by
      have h2pi : (3 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hT₂y_hi, h2pi, hTbf_pos]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
  have hx_tk_sq :
      xp * ((t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) ≤
        Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta / 4)) := by
    have hx_hi' : xp ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
      simpa only [primeScaleUpper_eq, primeScaleLower_eq] using hx_hi
    have hκ_pos : 0 < κ := by positivity
    have htk_le : t * κ ≤ L_scale ^ (5 * Theta / 4) := by
      calc t * κ ≤ L_scale ^ Theta * L_scale ^ (Theta / 4) := by gcongr
        _ = L_scale ^ (5 * Theta / 4) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
    have htk_half : (t * κ) ^ (1 / 2 : ℝ) ≤ L_scale ^ (5 * Theta / 8) := by
      calc (t * κ) ^ (1 / 2 : ℝ) ≤ (L_scale ^ (5 * Theta / 4)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (mul_nonneg ht_pos.le hκ_pos.le) htk_le (by norm_num)
        _ = L_scale ^ (5 * Theta / 8) := by rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
    have hlogt_sq : (Real.log t) ^ 2 ≤ L_scale ^ (1 / 4 : ℝ) := by
      have h1 : Real.log t ≤ Real.log Tbf :=
        Real.log_le_log (by linarith only [ht'_ge10, ht'_t])
          (ht_le_LTheta.trans hL_Theta_le_Tbf)
      have h2 : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht'_ge10, ht'_t])
      have h3 : (Real.log t) ^ 2 ≤ (Real.log Tbf) ^ 2 := by nlinarith only [h1, h2]
      exact h3.trans hlog2_le_L4
    have hL_exp_comb : L_scale ^ (-Theta) * L_scale ^ (5 * Theta / 8) * L_scale ^ (1 / 4 : ℝ) ≤
        L_scale ^ (-Theta / 4) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta])
    calc xp * ((t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2)
        ≤ (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) *
            (L_scale ^ (5 * Theta / 8) * L_scale ^ (1 / 4 : ℝ)) :=
          mul_le_mul hx_hi'
            (mul_le_mul htk_half hlogt_sq (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _))
            (mul_nonneg (Real.rpow_nonneg (mul_nonneg ht_pos.le hκ_pos.le) _) (sq_nonneg _))
            (by positivity)
      _ = (Real.exp (Real.pi / |y|) * Tbf) *
            (L_scale ^ (-Theta) * L_scale ^ (5 * Theta / 8) * L_scale ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (Real.exp (Real.pi / |y|) * Tbf) * L_scale ^ (-Theta / 4) :=
          mul_le_mul_of_nonneg_left hL_exp_comb
            (mul_nonneg (Real.exp_pos _).le hTbf_pos.le)
      _ = Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta / 4)) := by ring
  have hlog_y2 : (Real.log (|y| + 2)) ^ 2 ≤
      (Real.log (|y| + 2)) ^ 2 * (Real.log Tbf / Real.log (Real.log Tbf)) := by
    calc (Real.log (|y| + 2)) ^ 2 = (Real.log (|y| + 2)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (Real.log (|y| + 2)) ^ 2 * (Real.log Tbf / Real.log (Real.log Tbf)) := by gcongr
  set D_in : ℝ := |y|⁻¹ + (κ / t) ^ (1 / 2 : ℝ) * (Real.log (t / κ + |y|)) ^ 2 +
    (Real.log (|y| + 2)) ^ 2 + Real.log κ
  set B_dy : ℝ := (t - t') * D_in + t / κ + (t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2
  have hinner_Delta : D_in ≤ K_y * (Real.log Tbf / Real.log (Real.log Tbf)) := by
    have hsum : D_in ≤ (1 + 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) +
        (Real.log (|y| + 2)) ^ 2 + Theta / 4) * (Real.log Tbf / Real.log (Real.log Tbf)) := by
      dsimp [D_in]; linarith only [hll_y, hκ_t_term, hlog_y2, hlogκ_eq]
    have hK_ge : 1 + 4 * (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) +
        (Real.log (|y| + 2)) ^ 2 + Theta / 4 ≤ K_y := by
      dsimp [K_y]; linarith only [Real.exp_pos (Real.pi / |y|)]
    exact hsum.trans (mul_le_mul_of_nonneg_right hK_ge (by linarith only [h1_le_logdiv]))
  have hDelta_nn : 0 ≤ Delta := by dsimp [Delta]; rw [deltaSpan_eq]; linarith only [h12]
  have h_all : xp * B_dy ≤
      K_y * (Delta * Real.log Tbf / Real.log (Real.log Tbf) + Tbf * L_scale ^ (-Theta / 4)) := by
    have hD_nn : 0 ≤ D_in := by
      have hκ_pos : 0 < κ := by positivity
      have hlogκ_nn : 0 ≤ Real.log κ := by
        rw [hlogκ_eq]
        exact mul_nonneg (by linarith only [hTheta]) (by linarith only [h1_le_logdiv])
      exact add_nonneg (add_nonneg (add_nonneg (inv_nonneg.mpr (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (div_nonneg hκ_pos.le ht_pos.le) _) (sq_nonneg _)))
        (sq_nonneg _)) hlogκ_nn
    have h1 : (xp * (t - t')) * D_in ≤
        Delta * (K_y * (Real.log Tbf / Real.log (Real.log Tbf))) :=
      mul_le_mul hx_diff hinner_Delta hD_nn hDelta_nn
    have hK_err : 1 + Real.exp (Real.pi / |y|) ≤ K_y := by
      dsimp [K_y]
      have h1' : 0 ≤ (4 * Real.pi * Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) := by positivity
      linarith only [h1', sq_nonneg (Real.log (|y| + 2)), hTheta]
    have h2 : xp * (t / κ) + xp * ((t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2) ≤
        K_y * (Tbf * L_scale ^ (-Theta / 4)) := by
      have hpos : 0 ≤ Tbf * L_scale ^ (-Theta / 4) := by positivity
      calc xp * (t / κ) + xp * ((t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2)
          ≤ (1 + Real.exp (Real.pi / |y|)) * (Tbf * L_scale ^ (-Theta / 4)) := by
            linarith only [hx_tκ, hx_tk_sq]
        _ ≤ K_y * (Tbf * L_scale ^ (-Theta / 4)) := mul_le_mul_of_nonneg_right hK_err hpos
    calc xp * B_dy = (xp * (t - t')) * D_in +
          (xp * (t / κ) + xp * ((t * κ) ^ (1 / 2 : ℝ) * (Real.log t) ^ 2)) := by
          dsimp [B_dy]; ring
      _ ≤ Delta * (K_y * (Real.log Tbf / Real.log (Real.log Tbf))) +
            K_y * (Tbf * L_scale ^ (-Theta / 4)) := add_le_add h1 h2
      _ = K_y * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
            Tbf * L_scale ^ (-Theta / 4)) := by ring
  rw [hnorm_sum]
  calc xp * ‖∑ n ∈ Finset.Ioc ⌊t'⌋₊ ⌊t⌋₊,
          shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I)‖
      ≤ xp * (C_dy * B_dy) := mul_le_mul_of_nonneg_left hdy_bd hp_pos.le
    _ = C_dy * (xp * B_dy) := by ring
    _ ≤ C_dy * (K_y * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4))) := mul_le_mul_of_nonneg_left h_all hC_dy.le
    _ = (C_dy * K_y) * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) := by ring

private lemma rpow_sub_half_le_nine_exp_two {Tbf t_val c : ℝ}
    (hTbf_pos : 0 < Tbf) (ht_pos : 0 < t_val) (ht_hi : t_val ≤ 3 * Tbf)
    (hc_ge1 : 1 ≤ c) (hc_le2 : c ≤ 2) (hTc_le : Tbf ^ c ≤ Real.exp 2 * Tbf) :
    t_val ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ) := by
  have h3 : (3 : ℝ) ^ (c - 1 / 2) ≤ 9 := by
    calc (3 : ℝ) ^ (c - 1 / 2) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc_le2])
      _ = 9 := by norm_num
  have hT : Tbf ^ (c - 1 / 2) ≤ Real.exp 2 * Tbf ^ (1 / 2 : ℝ) := by
    have heq : Tbf ^ (c - 1 / 2) = Tbf ^ c * Tbf ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hTbf_pos]; congr 1; ring
    have heq2 : Tbf * Tbf ^ (-1 / 2 : ℝ) = Tbf ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one Tbf]
      rw [← Real.rpow_add hTbf_pos]; congr 1; ring
    calc Tbf ^ (c - 1 / 2) = Tbf ^ c * Tbf ^ (-1 / 2 : ℝ) := heq
      _ ≤ (Real.exp 2 * Tbf) * Tbf ^ (-1 / 2 : ℝ) := by gcongr
      _ = Real.exp 2 * (Tbf * Tbf ^ (-1 / 2 : ℝ)) := by ring
      _ = Real.exp 2 * Tbf ^ (1 / 2 : ℝ) := by rw [heq2]
  calc t_val ^ (c - 1 / 2) ≤ (3 * Tbf) ^ (c - 1 / 2) :=
        Real.rpow_le_rpow ht_pos.le ht_hi (by linarith only [hc_ge1])
    _ = (3 : ℝ) ^ (c - 1 / 2) * Tbf ^ (c - 1 / 2) := Real.mul_rpow (by norm_num) hTbf_pos.le
    _ ≤ 9 * (Real.exp 2 * Tbf ^ (1 / 2 : ℝ)) :=
        mul_le_mul h3 hT (Real.rpow_nonneg hTbf_pos.le _) (by norm_num)
    _ = 9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ) := by ring

private lemma contourJ1_osc_sum_piece_bound {C_osc : ℝ} (hC_osc : 0 < C_osc)
    {y Theta T₁ T₂ t_val : ℝ} {p N : ℕ}
    (hTheta : 2 ≤ Theta)
    (hTbf_exp : Real.exp (Real.exp 7) ≤ midHeight T₁ T₂)
    (h16384 : Real.exp 16384 ≤ midHeight T₁ T₂)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)))
    (hp : p.Prime)
    (hx_hi : (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta)
    (hlogx_lo : (1 / 2 : ℝ) * Real.log (midHeight T₁ T₂) ≤ Real.log (p : ℝ))
    (hlogx_hi : Real.log (p : ℝ) ≤ 2 * Real.log (midHeight T₁ T₂))
    (hxp_ge10 : 10 ≤ (p : ℝ))
    (ht_ge_10xp : 10 * (p : ℝ) ≤ t_val)
    (ht_hi : t_val ≤ 3 * midHeight T₁ T₂)
    (hosc : ∀ x t : ℝ, 10 ≤ x → 10 * x ≤ t →
      (Summable (fun n : ℕ ↦
        if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log x) *
          (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ∧
      ∑' n : ℕ, (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log x) *
          (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ≤
          C_osc * ((x + Real.sqrt t * Real.log t) * Real.log t /
              t ^ (1 + 1 / Real.log x + 1 / 2) +
            (Real.log x) ^ 2 / t))) :
    t_val ^ (rightAbscissa (p : ℝ) + 1 / 2) *
        ∑ n ∈ Finset.Icc 2 N,
          Real.log n / ((n : ℝ) ^ (rightAbscissa (p : ℝ)) *
            (|t_val - 2 * Real.pi * n * (p : ℝ)| + Real.sqrt t_val)) ≤
      C_osc * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
        (midHeight T₁ T₂ * (subExpScale (midHeight T₁ T₂)) ^ (-Theta / 4)) := by
  set Tbf := midHeight T₁ T₂
  set L_scale := subExpScale Tbf
  set xp : ℝ := (p : ℝ)
  set c : ℝ := rightAbscissa xp
  have hc_eq : c = 1 + 1 / Real.log xp := rightAbscissa_eq xp
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf_exp
  have hL_pos : 0 < L_scale := by linarith only [hL_gt1]
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp
  have hxp_pos : 0 < xp := Nat.cast_pos.mpr hp.pos
  have ht_pos : 0 < t_val := by linarith only [hxp_ge10, ht_ge_10xp]
  have hTbf_half_log : Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2 ≤ Tbf * L_scale ^ (-Theta / 4) :=
    rpow_half_mul_log_sq_le hTbf_exp h16384 hTheta hll_Theta
  obtain ⟨hsumm_osc, hosc_bd⟩ := hosc xp t_val hxp_ge10 ht_ge_10xp
  rw [← hc_eq] at hsumm_osc hosc_bd
  have hsum_le_tsum :
      ∑ n ∈ Finset.Icc 2 N,
        Real.log n / ((n : ℝ) ^ c * (|t_val - 2 * Real.pi * n * xp| + Real.sqrt t_val)) ≤
      C_osc * ((xp + Real.sqrt t_val * Real.log t_val) * Real.log t_val / t_val ^ (c + 1 / 2) +
        (Real.log xp) ^ 2 / t_val) := by
    have heq :
        ∑ n ∈ Finset.Icc 2 N,
          Real.log n / ((n : ℝ) ^ c * (|t_val - 2 * Real.pi * n * xp| + Real.sqrt t_val)) =
        ∑ n ∈ Finset.Icc 2 N,
          if n < 2 then 0
          else Real.log n / ((n : ℝ) ^ c * (|t_val - 2 * Real.pi * n * xp| + Real.sqrt t_val)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp hn).1)]
    rw [heq]
    exact (hsumm_osc.sum_le_tsum (Finset.Icc 2 N)
      fun _ _ ↦ by split_ifs <;> positivity).trans hosc_bd
  have hmul_bd :
      t_val ^ (c + 1 / 2) *
          ∑ n ∈ Finset.Icc 2 N,
            Real.log n / ((n : ℝ) ^ c * (|t_val - 2 * Real.pi * n * xp| + Real.sqrt t_val)) ≤
        C_osc * ((xp + Real.sqrt t_val * Real.log t_val) * Real.log t_val +
          t_val ^ (c - 1 / 2) * (Real.log xp) ^ 2) := by
    have hsplit_t : t_val ^ (c + 1 / 2) = t_val ^ (c - 1 / 2) * t_val := by
      conv_rhs => rhs; rw [← Real.rpow_one t_val]
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_left hsum_le_tsum (Real.rpow_nonneg ht_pos.le (c + 1 / 2))
    have heq_rhs :
        t_val ^ (c + 1 / 2) * (C_osc *
          ((xp + Real.sqrt t_val * Real.log t_val) * Real.log t_val / t_val ^ (c + 1 / 2) +
            (Real.log xp) ^ 2 / t_val)) =
        C_osc * ((xp + Real.sqrt t_val * Real.log t_val) * Real.log t_val +
          t_val ^ (c - 1 / 2) * (Real.log xp) ^ 2) := by
      rw [hsplit_t]
      have hpow_ne : t_val ^ (c - 1 / 2) * t_val ≠ 0 := by positivity
      field_simp [ht_pos.ne', hpow_ne]
    exact h1.trans_eq heq_rhs
  have hc_le2 : c ≤ 2 := by
    rw [hc_eq]
    have hlog_ge1 : 1 ≤ Real.log xp := by linarith only [hlog1096, hlogx_lo]
    have : 1 / Real.log xp ≤ 1 := (div_le_one (by linarith only [hlog_ge1])).mpr hlog_ge1
    linarith only [this]
  obtain ⟨_, hTc_le⟩ := rpow_rightAbscissa_bounds hTbf_exp hxp_pos hlogx_lo
  have ht_log : 0 ≤ Real.log t_val ∧ Real.log t_val ≤ 2 * Real.log Tbf := by
    refine ⟨Real.log_nonneg (by linarith only [hxp_ge10, ht_ge_10xp]), ?_⟩
    calc Real.log t_val ≤ Real.log (3 * Tbf) := Real.log_le_log ht_pos ht_hi
      _ = Real.log 3 + Real.log Tbf := Real.log_mul (by norm_num) hTbf_pos.ne'
      _ ≤ 2 * Real.log Tbf := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hlog1096]
  have ht_sqrt : Real.sqrt t_val ≤ 2 * Tbf ^ (1 / 2 : ℝ) := by
    calc Real.sqrt t_val ≤ Real.sqrt (4 * Tbf) :=
          Real.sqrt_le_sqrt (by linarith only [ht_hi, hTbf_pos])
      _ = Real.sqrt (2 ^ 2 * Tbf) := by norm_num
      _ = 2 * Real.sqrt Tbf := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ = 2 * Tbf ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hxp_log : xp * Real.log t_val ≤
      2 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta / 4)) := by
    have hx_hi' : xp ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
      simpa only [primeScaleUpper_eq, primeScaleLower_eq] using hx_hi
    have hL_exp : L_scale ^ (-Theta) * L_scale ≤ L_scale ^ (-Theta / 4) := by
      nth_rw 2 [← Real.rpow_one L_scale]
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [hTheta])
    calc xp * Real.log t_val
        ≤ (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) * (2 * Real.log Tbf) :=
          mul_le_mul hx_hi' ht_log.2 ht_log.1 (by positivity)
      _ ≤ (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) * (2 * L_scale) := by gcongr
      _ = (2 * Real.exp (Real.pi / |y|) * Tbf) * (L_scale ^ (-Theta) * L_scale) := by ring
      _ ≤ (2 * Real.exp (Real.pi / |y|) * Tbf) * L_scale ^ (-Theta / 4) :=
          mul_le_mul_of_nonneg_left hL_exp
            (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hTbf_pos.le)
      _ = 2 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta / 4)) := by ring
  have hsqrt_log2 : Real.sqrt t_val * (Real.log t_val) ^ 2 ≤
      8 * (Tbf * L_scale ^ (-Theta / 4)) := by
    have h1 : (Real.log t_val) ^ 2 ≤ 4 * (Real.log Tbf) ^ 2 := by
      nlinarith only [ht_log.1, ht_log.2]
    calc Real.sqrt t_val * (Real.log t_val) ^ 2
        ≤ (2 * Tbf ^ (1 / 2 : ℝ)) * (4 * (Real.log Tbf) ^ 2) :=
          mul_le_mul ht_sqrt h1 (sq_nonneg _) (by positivity)
      _ = 8 * (Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2) := by ring
      _ ≤ 8 * (Tbf * L_scale ^ (-Theta / 4)) := by gcongr
  have hc_ge1 : 1 ≤ c := by rw [hc_eq]; linarith only [show 0 ≤ 1 / Real.log xp by positivity]
  have htc_half : t_val ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ) :=
    rpow_sub_half_le_nine_exp_two hTbf_pos ht_pos ht_hi hc_ge1 hc_le2 hTc_le
  have hlast : t_val ^ (c - 1 / 2) * (Real.log xp) ^ 2 ≤
      36 * Real.exp 2 * (Tbf * L_scale ^ (-Theta / 4)) := by
    have hlogxp_sq : (Real.log xp) ^ 2 ≤ 4 * (Real.log Tbf) ^ 2 := by
      have hnn : 0 ≤ Real.log xp := by linarith only [hlog1096, hlogx_lo]
      nlinarith only [hlogx_hi, hnn]
    calc t_val ^ (c - 1 / 2) * (Real.log xp) ^ 2
        ≤ (9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ)) * (4 * (Real.log Tbf) ^ 2) :=
          mul_le_mul htc_half hlogxp_sq (sq_nonneg _) (by positivity)
      _ = 36 * Real.exp 2 * (Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2) := by ring
      _ ≤ 36 * Real.exp 2 * (Tbf * L_scale ^ (-Theta / 4)) := by gcongr
  calc t_val ^ (c + 1 / 2) *
        ∑ n ∈ Finset.Icc 2 N,
          Real.log n / ((n : ℝ) ^ c * (|t_val - 2 * Real.pi * n * xp| + Real.sqrt t_val))
      ≤ C_osc * ((xp * Real.log t_val + Real.sqrt t_val * (Real.log t_val) ^ 2) +
          t_val ^ (c - 1 / 2) * (Real.log xp) ^ 2) := by
        refine hmul_bd.trans_eq ?_; ring_nf
    _ ≤ C_osc * ((2 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta / 4)) +
            8 * (Tbf * L_scale ^ (-Theta / 4))) +
          36 * Real.exp 2 * (Tbf * L_scale ^ (-Theta / 4))) := by gcongr
    _ = C_osc * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
          (Tbf * L_scale ^ (-Theta / 4)) := by ring

private lemma contourJ1_cgg_error_sum_bound {y Theta : ℝ} (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∀ (T₁ T₂ : ℝ) (p N : ℕ) (C_cgg : ℝ), 0 < C_cgg →
      Real.exp (Real.exp 7) ≤ midHeight T₁ T₂ →
      Real.exp (max 16384 (200 * Real.exp (Real.pi / |y| + 1))) ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)) →
      |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)) →
      p.Prime →
      primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta →
      ∑ n ∈ Finset.Icc 1 N,
          (p : ℝ) * ‖shiftDirichletCoeff y n‖ *
            (C_cgg * ((Real.log (T₁ + y)) ^ (0 : ℤ).natAbs /
                ((n : ℝ) * (p : ℝ)) ^ rightAbscissa (p : ℝ)) *
              ((T₁ + y) ^ (rightAbscissa (p : ℝ) - 1 / 2) +
                (T₁ + y) ^ (rightAbscissa (p : ℝ) + 1 / 2) /
                  (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * (p : ℝ))| +
                    (T₁ + y) ^ (1 / 2 : ℝ)) +
                (T₂ + y) ^ (rightAbscissa (p : ℝ) + 1 / 2) /
                  (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * (p : ℝ))| +
                    (T₂ + y) ^ (1 / 2 : ℝ)))) ≤
        C_cgg * C * (midHeight T₁ T₂ * (subExpScale (midHeight T₁ T₂)) ^ (-Theta / 4)) := by
  obtain ⟨C_osc, hC_osc, hosc⟩ := technical_oscillatory_denom_bound
  set K_err : ℝ := 288 * Real.exp 2 / Real.log 2 +
    2 * C_osc * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2)
  refine ⟨K_err, by positivity,
    fun T₁ T₂ p N C_cgg hC_cgg hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set L_scale := subExpScale Tbf
  set xp : ℝ := (p : ℝ)
  set c : ℝ := rightAbscissa xp
  have hc_eq : c = 1 + 1 / Real.log xp := rightAbscissa_eq xp
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp
  obtain ⟨_, hlogx_lo, hlogx_hi, hc_gt1, hc_le2, hxp_pos⟩ :=
    log_prime_approx hTheta hTbf_exp hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hxc_eq, _⟩ := rpow_rightAbscissa_bounds hTbf_exp hxp_pos hlogx_lo
  obtain ⟨_, _, _, _, hT₁y_ge10, _, hT₂y_hi⟩ := midHeight_comparability hT₁ h12 h21
  have h16384 : Real.exp 16384 ≤ Tbf := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hT₀
  obtain ⟨hxp_ge10, hT₁y_ge_10xp, _, _, _, _, _⟩ :=
    prime_range_t_bounds hTheta hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi
  have hT₂y_ge_10xp : 10 * xp ≤ T₂ + y := by linarith only [hT₁y_ge_10xp, h12]
  set term_err : ℕ → ℝ := fun n ↦
    xp * ‖shiftDirichletCoeff y n‖ *
      (C_cgg * ((Real.log (T₁ + y)) ^ (0 : ℤ).natAbs / ((n : ℝ) * xp) ^ c) *
        ((T₁ + y) ^ (c - 1 / 2) +
          (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
            (T₁ + y) ^ (1 / 2 : ℝ)) +
          (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
            (T₂ + y) ^ (1 / 2 : ℝ))))
  have hsum_Icc2 : ∑ n ∈ Finset.Icc 1 N, term_err n = ∑ n ∈ Finset.Icc 2 N, term_err n := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      simp only [term_err, shiftDirichletCoeff_one, norm_zero, mul_zero, zero_mul, zero_add]
      congr 1; ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hterm_le : ∀ n ∈ Finset.Icc 2 N,
      term_err n ≤
      C_cgg * ((T₁ + y) ^ (c - 1 / 2) * (Real.log n / (n : ℝ) ^ c) +
        (T₁ + y) ^ (c + 1 / 2) *
          (Real.log n / ((n : ℝ) ^ c *
            (|(T₁ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₁ + y)))) +
        (T₂ + y) ^ (c + 1 / 2) *
          (Real.log n / ((n : ℝ) ^ c *
            (|(T₂ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₂ + y))))) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_le : ‖shiftDirichletCoeff y n‖ ≤ Real.log n :=
      norm_shiftDirichletCoeff_le y (by omega)
    have hxp_div : xp / xp ^ c ≤ 1 := by
      rw [hxc_eq, div_le_one (by positivity)]
      exact le_mul_of_one_le_left hxp_pos.le (Real.one_le_exp zero_le_one)
    have hpow_split : xp / ((n : ℝ) * xp) ^ c = (xp / xp ^ c) / (n : ℝ) ^ c := by
      rw [Real.mul_rpow hn_pos.le hxp_pos.le]; ring
    have hbracket_nn : 0 ≤ (T₁ + y) ^ (c - 1 / 2) +
        (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
          (T₁ + y) ^ (1 / 2 : ℝ)) +
        (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
          (T₂ + y) ^ (1 / 2 : ℝ)) := by
      have h1 : 0 ≤ (T₁ + y) ^ (c - 1 / 2) := Real.rpow_nonneg (by linarith only [hT₁y_ge10]) _
      have h2 : 0 ≤ (T₁ + y) ^ (c + 1 / 2) /
          (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| + (T₁ + y) ^ (1 / 2 : ℝ)) :=
        div_nonneg (Real.rpow_nonneg (by linarith only [hT₁y_ge10]) _)
          (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith only [hT₁y_ge10]) _))
      have h3 : 0 ≤ (T₂ + y) ^ (c + 1 / 2) /
          (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| + (T₂ + y) ^ (1 / 2 : ℝ)) :=
        div_nonneg (Real.rpow_nonneg (by linarith only [hT₁y_ge10, h12]) _)
          (add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith only [hT₁y_ge10, h12]) _))
      linarith only [h1, h2, h3]
    have h1 : xp * ‖shiftDirichletCoeff y n‖ *
        (C_cgg * ((Real.log (T₁ + y)) ^ (0 : ℤ).natAbs / ((n : ℝ) * xp) ^ c)) ≤
        C_cgg * (Real.log n / (n : ℝ) ^ c) := by
      simp only [Int.natAbs_zero, pow_zero]
      calc xp * ‖shiftDirichletCoeff y n‖ * (C_cgg * (1 / ((n : ℝ) * xp) ^ c))
          = C_cgg * (‖shiftDirichletCoeff y n‖ * (xp / ((n : ℝ) * xp) ^ c)) := by ring
        _ = C_cgg * (‖shiftDirichletCoeff y n‖ * ((xp / xp ^ c) / (n : ℝ) ^ c)) := by
            rw [hpow_split]
        _ ≤ C_cgg * (Real.log n * (1 / (n : ℝ) ^ c)) := by gcongr
        _ = C_cgg * (Real.log n / (n : ℝ) ^ c) := by ring
    calc term_err n
        = (xp * ‖shiftDirichletCoeff y n‖ *
            (C_cgg * ((Real.log (T₁ + y)) ^ (0 : ℤ).natAbs / ((n : ℝ) * xp) ^ c))) *
            ((T₁ + y) ^ (c - 1 / 2) +
              (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
                (T₁ + y) ^ (1 / 2 : ℝ)) +
              (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
                (T₂ + y) ^ (1 / 2 : ℝ))) := by dsimp [term_err]; ring
      _ ≤ (C_cgg * (Real.log n / (n : ℝ) ^ c)) *
            ((T₁ + y) ^ (c - 1 / 2) +
              (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
                (T₁ + y) ^ (1 / 2 : ℝ)) +
              (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| +
                (T₂ + y) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 hbracket_nn
      _ = C_cgg * ((T₁ + y) ^ (c - 1 / 2) * (Real.log n / (n : ℝ) ^ c) +
            (T₁ + y) ^ (c + 1 / 2) *
              (Real.log n / ((n : ℝ) ^ c *
                (|(T₁ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₁ + y)))) +
            (T₂ + y) ^ (c + 1 / 2) *
              (Real.log n / ((n : ℝ) ^ c *
                (|(T₂ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₂ + y))))) := by
          have ha1 : 2 * Real.pi * ((n : ℝ) * xp) = 2 * Real.pi * n * xp := by ring
          simp only [ha1, Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv]; ring
  have hpiece1 :
      (T₁ + y) ^ (c - 1 / 2) * ∑ n ∈ Finset.Icc 2 N, Real.log n / (n : ℝ) ^ c ≤
        (288 * Real.exp 2 / Real.log 2) * (Tbf * L_scale ^ (-Theta / 4)) := by
    change 1 < c at hc_gt1
    change c ≤ 2 at hc_le2
    have heps_c0 : 0 < 1 / Real.log xp := by linarith only [hc_eq, hc_gt1]
    have heps_c1 : 1 / Real.log xp ≤ 1 := by linarith only [hc_eq, hc_le2]
    obtain ⟨hsumm_base, hbase_bd⟩ := log_div_rpow_summable_and_bound heps_c0 heps_c1
    have hsum_le : ∑ n ∈ Finset.Icc 2 N, Real.log n / (n : ℝ) ^ c ≤
        8 / (Real.log 2 * (1 / Real.log xp) ^ 2) := by
      have heq_f : (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ c) =
          fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 + 1 / Real.log xp) := by
        ext n; rw [hc_eq]
      rw [heq_f]
      exact (hsumm_base.sum_le_tsum (Finset.Icc 2 N) fun _ _ ↦
        div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        hbase_bd
    have hbase_eq : 8 / (Real.log 2 * (1 / Real.log xp) ^ 2) =
        (8 / Real.log 2) * (Real.log xp) ^ 2 := by
      have hlogxp_ne : Real.log xp ≠ 0 := by linarith only [hlog1096, hlogx_lo]
      field_simp [hlogxp_ne, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hlogxp_sq : (Real.log xp) ^ 2 ≤ 4 * (Real.log Tbf) ^ 2 := by
      have hnn : 0 ≤ Real.log xp := by linarith only [hlog1096, hlogx_lo]
      nlinarith only [hlogx_hi, hnn]
    obtain ⟨_, hTc_le⟩ := rpow_rightAbscissa_bounds hTbf_exp hxp_pos hlogx_lo
    have hpow_bd : (T₁ + y) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ) :=
      rpow_sub_half_le_nine_exp_two hTbf_pos (by linarith only [hT₁y_ge10])
        (by linarith only [h12, hT₂y_hi]) hc_gt1.le hc_le2 hTc_le
    have hTbf_half_log : Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2 ≤ Tbf * L_scale ^ (-Theta / 4) :=
      rpow_half_mul_log_sq_le hTbf_exp h16384 hTheta hll_Theta
    calc (T₁ + y) ^ (c - 1 / 2) * ∑ n ∈ Finset.Icc 2 N, Real.log n / (n : ℝ) ^ c
        ≤ (9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ)) * ((8 / Real.log 2) * (Real.log xp) ^ 2) :=
          mul_le_mul hpow_bd (hsum_le.trans_eq hbase_eq)
            (Finset.sum_nonneg fun n _ ↦ div_nonneg (Real.log_natCast_nonneg n)
              (Real.rpow_nonneg (Nat.cast_nonneg n) c)) (by positivity)
      _ ≤ (9 * Real.exp 2 * Tbf ^ (1 / 2 : ℝ)) *
            ((8 / Real.log 2) * (4 * (Real.log Tbf) ^ 2)) := by gcongr
      _ = (288 * Real.exp 2 / Real.log 2) * (Tbf ^ (1 / 2 : ℝ) * (Real.log Tbf) ^ 2) := by ring
      _ ≤ (288 * Real.exp 2 / Real.log 2) * (Tbf * L_scale ^ (-Theta / 4)) := by gcongr
  have hpiece2 := contourJ1_osc_sum_piece_bound hC_osc hTheta hTbf_exp h16384 hll_Theta hp hx_hi
    hlogx_lo hlogx_hi hxp_ge10 hT₁y_ge_10xp (by linarith only [h12, hT₂y_hi]) hosc (N := N)
  have hpiece3 := contourJ1_osc_sum_piece_bound hC_osc hTheta hTbf_exp h16384 hll_Theta hp hx_hi
    hlogx_lo hlogx_hi hxp_ge10 hT₂y_ge_10xp hT₂y_hi hosc (N := N)
  calc ∑ n ∈ Finset.Icc 1 N, term_err n
      = ∑ n ∈ Finset.Icc 2 N, term_err n := hsum_Icc2
    _ ≤ ∑ n ∈ Finset.Icc 2 N,
          C_cgg * ((T₁ + y) ^ (c - 1 / 2) * (Real.log n / (n : ℝ) ^ c) +
            (T₁ + y) ^ (c + 1 / 2) *
              (Real.log n / ((n : ℝ) ^ c *
                (|(T₁ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₁ + y)))) +
            (T₂ + y) ^ (c + 1 / 2) *
              (Real.log n / ((n : ℝ) ^ c *
                (|(T₂ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₂ + y))))) :=
        Finset.sum_le_sum hterm_le
    _ = C_cgg * ((T₁ + y) ^ (c - 1 / 2) * ∑ n ∈ Finset.Icc 2 N, Real.log n / (n : ℝ) ^ c +
          (T₁ + y) ^ (c + 1 / 2) *
            ∑ n ∈ Finset.Icc 2 N,
              Real.log n / ((n : ℝ) ^ c *
                (|(T₁ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₁ + y))) +
          (T₂ + y) ^ (c + 1 / 2) *
            ∑ n ∈ Finset.Icc 2 N,
              Real.log n / ((n : ℝ) ^ c *
                (|(T₂ + y) - 2 * Real.pi * n * xp| + Real.sqrt (T₂ + y)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C_cgg * ((288 * Real.exp 2 / Real.log 2) * (Tbf * L_scale ^ (-Theta / 4)) +
          C_osc * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
            (Tbf * L_scale ^ (-Theta / 4)) +
          C_osc * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
            (Tbf * L_scale ^ (-Theta / 4))) := by gcongr
    _ = C_cgg * K_err * (Tbf * L_scale ^ (-Theta / 4)) := by dsimp [K_err]; ring

/-- Conditional upper bound on the reflected logarithmic-derivative contour integral
`contourJ1` (`\eqref{eq:J1bound}`). -/
theorem contourJ1_bound (hRH : RiemannHypothesis) (y Theta : ℝ) (hy : y ≠ 0)
    (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ),
      T₀ ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let Delta := deltaSpan T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      p.Prime →
      primeScaleLower Tbf Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y Tbf Theta →
      ‖contourJ1 y (p : ℝ) T₁ T₂‖ ≤
        C * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) := by
  obtain ⟨C_cgg, hC_cgg, hcgg⟩ := conrey_ghosh_gonek_chi_integral y
  obtain ⟨C_L1, hC_L1, hL1⟩ := contourJ1_main_sum_bound hRH hy hTheta
  obtain ⟨C_L2, hC_L2, hL2⟩ := contourJ1_cgg_error_sum_bound (y := y) hTheta
  set T₀ : ℝ := Real.exp (max 16384 (200 * Real.exp (Real.pi / |y| + 1)))
  refine ⟨C_L1 + C_cgg * C_L2 + 1, by positivity, T₀, Real.exp_pos _,
    fun T₁ T₂ p hT₀ hT₁ h12 h21 hTbf_exp hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  set xp : ℝ := (p : ℝ)
  set c : ℝ := rightAbscissa xp
  obtain ⟨_, _, _, hc_gt1, hc_le2, hxp_pos⟩ :=
    log_prime_approx hTheta hTbf_exp hll_Theta hll_y hx_lo hx_hi
  refine le_of_forall_pos_le_add fun eps heps ↦ ?_
  obtain ⟨N, hN_ge, happrox⟩ := contourJ1_finite_approx (y := y) hp h12 hc_gt1 hc_le2
    (⌊(T₂ + y) / (2 * Real.pi * xp)⌋₊ + 1) heps
  let chiKer : ℝ → ℂ := fun t ↦
    PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I)
  let I_cgg : ℕ → ℂ := fun n ↦
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ t in T₂..T₁,
        chiKer t * cggFactor 0 ((c : ℂ) - (t : ℂ) * Complex.I) *
          (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) * (-Complex.I)
  let M_cgg : ℕ → ℂ := fun n ↦
    if T₁ + y < 2 * Real.pi * ((n : ℝ) * (p : ℝ)) ∧
        2 * Real.pi * ((n : ℝ) * (p : ℝ)) ≤ T₂ + y then
      (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
        CircleMethod.stdExp ((n : ℝ) * (p : ℝ)) * cggMainFactor 0 ((n : ℝ) * (p : ℝ))
    else 0
  have hsum_err :
      ‖∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * (I_cgg n - M_cgg n)‖ ≤
        C_cgg * C_L2 * (Tbf * L_scale ^ (-Theta / 4)) := by
    have hcgg_each : ∀ n ∈ Finset.Icc 1 N,
        ‖(p : ℂ) * star (shiftDirichletCoeff y n) * (I_cgg n - M_cgg n)‖ ≤
          xp * ‖shiftDirichletCoeff y n‖ *
            (C_cgg * ((Real.log (T₁ + y)) ^ (0 : ℤ).natAbs / ((n : ℝ) * xp) ^ c) *
              ((T₁ + y) ^ (c - 1 / 2) +
                (T₁ + y) ^ (c + 1 / 2) /
                  (|(T₁ + y) - 2 * Real.pi * ((n : ℝ) * xp)| + (T₁ + y) ^ (1 / 2 : ℝ)) +
                (T₂ + y) ^ (c + 1 / 2) /
                  (|(T₂ + y) - 2 * Real.pi * ((n : ℝ) * xp)| + (T₂ + y) ^ (1 / 2 : ℝ)))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnp_pos : 0 < (n : ℝ) * xp := mul_pos (Nat.cast_pos.mpr hn1) hxp_pos
      have hcgg_n := hcgg T₁ T₂ c ((n : ℝ) * xp) 0 hT₁ h12 h21
        (by linarith only [hc_gt1]) (by linarith only [hc_le2]) hnp_pos (Or.inl rfl)
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast p, Complex.norm_real,
        Real.norm_of_nonneg hxp_pos.le, norm_star]
      exact mul_le_mul_of_nonneg_left hcgg_n (by positivity)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hcgg_each).trans
      (hL2 T₁ T₂ p N C_cgg hC_cgg hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi))
  have hmain_bd :
      ‖∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * M_cgg n‖ ≤
        C_L1 * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) := by
    have hite : ∀ n : ℕ, (p : ℂ) * star (shiftDirichletCoeff y n) * M_cgg n =
        if T₁ + y < 2 * Real.pi * ((n : ℝ) * (p : ℝ)) ∧
            2 * Real.pi * ((n : ℝ) * (p : ℝ)) ≤ T₂ + y then
          (p : ℂ) * star (shiftDirichletCoeff y n) *
            ((((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
              CircleMethod.stdExp ((n : ℝ) * (p : ℝ)) * cggMainFactor 0 ((n : ℝ) * (p : ℝ)))
        else 0 := fun n ↦ by dsimp [M_cgg]; split_ifs <;> simp
    simp_rw [hite]
    exact hL1 T₁ T₂ p N hTbf_exp hT₀ hT₁ h12 h21 hll_Theta hll_y hp hx_lo hx_hi hN_ge
  have hsplit_fin :
      ∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * I_cgg n =
        (∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * M_cgg n) +
        (∑ n ∈ Finset.Icc 1 N,
          (p : ℂ) * star (shiftDirichletCoeff y n) * (I_cgg n - M_cgg n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hJ1_fin :
      ‖∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * I_cgg n‖ ≤
        C_L1 * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) +
        C_cgg * C_L2 * (Tbf * L_scale ^ (-Theta / 4)) := by
    rw [hsplit_fin]
    exact (norm_add_le _ _).trans (add_le_add hmain_bd hsum_err)
  have hDelta_nn : 0 ≤ Delta * Real.log Tbf / Real.log (Real.log Tbf) := by
    obtain ⟨hlog1096, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp
    have hDelta_pos : 0 < Delta := by dsimp [Delta]; rw [deltaSpan_eq]; linarith only [h12]
    exact div_nonneg (mul_nonneg hDelta_pos.le (by linarith only [hlog1096]))
      (by linarith only [hll7])
  have hTbfL_nn : 0 ≤ Tbf * L_scale ^ (-Theta / 4) := by
    have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp
    have hL_pos : 0 < L_scale := (subExpScale_bounds hTbf_exp).1.trans_le' zero_le_one
    exact mul_nonneg hTbf_pos.le (Real.rpow_nonneg hL_pos.le _)
  have hcomb :
      C_L1 * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) +
        C_cgg * C_L2 * (Tbf * L_scale ^ (-Theta / 4)) ≤
      (C_L1 + C_cgg * C_L2 + 1) *
        (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) := by
    have h1 : C_cgg * C_L2 * (Tbf * L_scale ^ (-Theta / 4)) ≤
        C_cgg * C_L2 * (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
          Tbf * L_scale ^ (-Theta / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hDelta_nn]) (by positivity)
    have h2 : 0 ≤ Delta * Real.log Tbf / Real.log (Real.log Tbf) +
        Tbf * L_scale ^ (-Theta / 4) := by linarith only [hDelta_nn, hTbfL_nn]
    nlinarith only [h1, h2]
  have htri : ‖contourJ1 y (p : ℝ) T₁ T₂‖ ≤
      ‖contourJ1 y (p : ℝ) T₁ T₂ -
        ∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * I_cgg n‖ +
      ‖∑ n ∈ Finset.Icc 1 N, (p : ℂ) * star (shiftDirichletCoeff y n) * I_cgg n‖ :=
    norm_le_norm_sub_add _ _
  calc ‖contourJ1 y (p : ℝ) T₁ T₂‖
      ≤ eps + (C_L1 + C_cgg * C_L2 + 1) *
          (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
            Tbf * L_scale ^ (-Theta / 4)) := by
        linarith only [htri, happrox, hJ1_fin, hcomb]
    _ = (C_L1 + C_cgg * C_L2 + 1) *
          (Delta * Real.log Tbf / Real.log (Real.log Tbf) +
            Tbf * L_scale ^ (-Theta / 4)) + eps := by ring

end Papers.arxiv_2405_11084
