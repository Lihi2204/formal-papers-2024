module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10580.SpeedMoments

import Mathlib.Analysis.Fourier.Inversion
import Papers.arxiv_2405_10580.SpeedFourier
import Papers.arxiv_2405_10580.SpeedUnlimited

/-!
# Pointwise Almost-Everywhere Density Limits

This module completes the formalization of Theorem `\label{thm:time}` from Section 7.2 and
Appendix B of Eugenia Franco and Juan J. L. Velázquez, *"A stochastic version of the
Hopfield-Ninio kinetic proofreading model"* (`arXiv:2405.10580`, DOI `10.1137/24m1664861`,
`main.tex` lines 1316–1333) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. `L¹` Fourier convergence `∫ w, ‖𝓕 (t ↦ t * U_N t) w - 𝓕 (t ↦ t * U_ξ t) w‖ → 0` and
   Fourier inversion yielding uniform convergence `t * U_N t → t * U_ξ t` on `ℝ` and
   `U_N t → U_ξ t` on `{t | δ ≤ |t|}`.
2. Finite-`M` truncation via `detachmentScaledSumMeasure` (`S_N`), proving the pointwise limits
   `F_N(t) → speedLimitDensity ξ t` (`tendsto_speedScaledDensity`, `∀ t ≠ 1`) and
   `G_N(t) → speedExpLimitDensity ξ t` (`tendsto_speedExpScaledDensity`, `∀ t ≠ exp ξ`).
3. Almost-everywhere convergence on `[0, ∞)` (`ae_tendsto_speedScaledDensity`,
   `ae_tendsto_speedExpScaledDensity`) and both iterated `\label{thm:time}` theorems
   (`tendsto_speedScaledDensity_iterated`, `tendsto_speedExpScaledDensity_iterated`).
-/

public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology FourierTransform

/-! ### Section 1: L¹ Fourier convergence and uniform `t * U_N(t)` convergence -/

private lemma integrable_fourier_mul_expLimitUnscaled (ξ : ℝ) :
    Integrable (𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ))) volume := by
  have heq : (𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ))) =
      fun w : ℝ ↦ phiXiDeriv ξ (2 * Real.pi * w) :=
    funext (fourier_mul_expLimitUnscaled ξ)
  rw [heq]
  let m1 := integrable_if_abs_le_const 1 (Real.exp ξ)⁻¹
  let m2 := integrable_if_abs_gt_rpow one_pos
  have hm_u : Integrable (fun u : ℝ ↦
      (if |u| ≤ 1 then (Real.exp ξ)⁻¹ else 0) +
        Real.exp ξ * (if 1 < |u| then |u| ^ (-2 : ℝ) else 0)) volume :=
    m1.1.add (m2.1.const_mul (Real.exp ξ))
  have hm_w := (integrable_comp_mul_left_iff _ (by positivity : 2 * Real.pi ≠ 0)).mpr hm_u
  have hcont : Continuous (fun w : ℝ ↦ phiXiDeriv ξ (2 * Real.pi * w)) := by
    simp_rw [phiXiDeriv_def]
    refine continuous_const.div (by fun_prop) fun w ↦ pow_ne_zero 2 ?_
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith [Real.exp_pos ξ]
  refine hm_w.mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  set u := 2 * Real.pi * w
  have hre : ‖(Real.exp ξ : ℂ) + Complex.I * (u : ℂ)‖ ^ 2 = (Real.exp ξ) ^ 2 + u ^ 2 := by
    have h1 : (Real.exp ξ : ℂ) + Complex.I * (u : ℂ) =
        (Real.exp ξ : ℂ) * (1 + Complex.I * ((u / Real.exp ξ : ℝ) : ℂ)) := by
      push_cast; field_simp [(Real.exp_pos ξ).ne']
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos ξ), norm_one_add_mul_I_sq]
    field_simp [(Real.exp_pos ξ).ne']
  have hnorm_phi : ‖phiXiDeriv ξ u‖ = Real.exp ξ / ((Real.exp ξ) ^ 2 + u ^ 2) := by
    rw [phiXiDeriv_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos ξ), norm_pow, hre]
  rw [hnorm_phi]
  by_cases hu : |u| ≤ 1
  · have hle : Real.exp ξ / ((Real.exp ξ) ^ 2 + u ^ 2) ≤ (Real.exp ξ)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp ξ = (Real.exp ξ)⁻¹ * (Real.exp ξ) ^ 2 := by
            field_simp [(Real.exp_pos ξ).ne']
        _ ≤ (Real.exp ξ)⁻¹ * ((Real.exp ξ) ^ 2 + u ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg u)) (by positivity)
    have h0 : 0 ≤ Real.exp ξ * (if 1 < |u| then |u| ^ (-2 : ℝ) else 0) := by
      split_ifs <;> positivity
    simp only [hu, ↓reduceIte]; linarith
  · have hu1 : 1 < |u| := lt_of_not_ge hu
    have hu_sq : |u| ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg u),
        Real.rpow_natCast, sq_abs]
    have hu_pos : 0 < |u| := zero_lt_one.trans hu1
    have hle : Real.exp ξ / ((Real.exp ξ) ^ 2 + u ^ 2) ≤ Real.exp ξ * |u| ^ (-2 : ℝ) := by
      rw [hu_sq, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left
        (inv_anti₀ (sq_pos_iff.mpr (abs_pos.mp hu_pos)) ?_) (Real.exp_pos ξ).le
      linarith [sq_nonneg (Real.exp ξ)]
    have h0 : (if |u| ≤ 1 then (Real.exp ξ)⁻¹ else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hu
    simp only [h0, zero_add, hu1, ↓reduceIte]; exact hle

private lemma speedPhiDeriv_sub_phiXiDeriv_norm_le_small {q τ ξ u K : ℝ} {N M : ℕ}
    (hK_pos : 0 < K) (hτ : 0 < τ) (hM1 : 1 ≤ M) (hq_pos : 0 < q) (huK : |u| ≤ K) :
    let δ₁ : ℝ := K * |q⁻¹ - (Real.exp ξ)⁻¹| +
      (K / q) * (Real.exp ((N : ℝ) * K / (M : ℝ)) - 1)
    let δ₂ : ℝ := (M : ℝ)⁻¹ + |q⁻¹ - (Real.exp ξ)⁻¹| +
      q⁻¹ * (Real.exp ((N : ℝ) * K / (M : ℝ)) - 1) +
      (1 + K / (M : ℝ)) * ((N : ℝ) * K / ((M : ℝ) * q)) *
        Real.exp ((N : ℝ) * K / (M : ℝ))
    let η : ℝ := 4 * (δ₂ * (1 + K / Real.exp ξ) ^ 2 +
      (Real.exp ξ)⁻¹ * δ₁ * (2 + 2 * (K / Real.exp ξ) + δ₁))
    δ₁ ≤ 1 / 2 →
    ‖speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2 - phiXiDeriv ξ u‖ ≤ η := by
  intro δ₁ δ₂ η hδ₁_le
  have hMN_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1τ : 0 < 1 + τ := by linarith
  have hexp_sub_nn : 0 ≤ Real.exp ((N : ℝ) * K / (M : ℝ)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hδ₁_nn : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  have hδ₂_nn : 0 ≤ δ₂ := by dsimp only [δ₂]; positivity
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  let L : ℂ := 1 + Complex.I * (u : ℂ) / (Real.exp ξ : ℂ)
  let B : ℂ := speedDenom q τ N M u
  let D : ℂ := speedPhiDerivNum q τ N M u
  let E : ℂ := ((Real.exp ξ : ℂ))⁻¹
  let v : ℝ := u / ((1 + τ) * (M : ℝ))
  let W : ℂ := 1 + Complex.I * (v : ℂ)
  have hL_ge : 1 ≤ ‖L‖ := by
    have : L = 1 + Complex.I * ((u / Real.exp ξ : ℝ) : ℂ) := by
      dsimp only [L]; push_cast; ring
    rw [this]; exact one_le_norm_one_add_mul_I _
  have hv_bd : |v| ≤ K / (M : ℝ) := by
    dsimp only [v]
    rw [abs_div, abs_of_pos (mul_pos h1τ hMN_pos)]
    calc |u| / ((1 + τ) * (M : ℝ))
        ≤ K / (1 * (M : ℝ)) := by gcongr; linarith
      _ = K / (M : ℝ) := by rw [one_mul]
  have hle2_arg : (N : ℝ) * |u| / ((1 + τ) * (M : ℝ)) ≤ (N : ℝ) * K / (M : ℝ) :=
    calc (N : ℝ) * |u| / ((1 + τ) * (M : ℝ))
        ≤ (N : ℝ) * K / ((1 + τ) * (M : ℝ)) := by gcongr
      _ ≤ (N : ℝ) * K / (1 * (M : ℝ)) := by gcongr; linarith
      _ = (N : ℝ) * K / (M : ℝ) := by rw [one_mul]
  have hle2_exp : Real.exp ((N : ℝ) * |u| / ((1 + τ) * (M : ℝ))) - 1 ≤
      Real.exp ((N : ℝ) * K / (M : ℝ)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hle2_arg) 1
  have hLB_le : ‖L - B‖ ≤ δ₁ := by
    have hsplit : L - B =
        (Complex.I * (u : ℂ) * (((Real.exp ξ : ℂ))⁻¹ - (q : ℂ)⁻¹)) -
          (B - (1 + Complex.I * (u : ℂ) / (q : ℂ))) := by
      dsimp only [L, B]; ring
    have h1 : ‖Complex.I * (u : ℂ) * (((Real.exp ξ : ℂ))⁻¹ - (q : ℂ)⁻¹)‖ ≤
        K * |q⁻¹ - (Real.exp ξ)⁻¹| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have heqc : (((Real.exp ξ : ℂ))⁻¹ - (q : ℂ)⁻¹) =
          (((Real.exp ξ)⁻¹ - q⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [heqc, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      gcongr
    have h2 : ‖B - (1 + Complex.I * (u : ℂ) / (q : ℂ))‖ ≤
        (K / q) * (Real.exp ((N : ℝ) * K / (M : ℝ)) - 1) := by
      refine (speedDenom_norm_sub_limit_le hq_pos h1τ hM1 u).trans ?_
      have hle1 : |u| / q ≤ K / q := by gcongr
      exact mul_le_mul hle1 hle2_exp (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
        (by positivity)
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hB_ge : 1 / 2 ≤ ‖B‖ := by
    have hrem_u : ‖B - (1 + Complex.I * (u : ℂ) / (q : ℂ))‖ ≤ 1 / 2 := by
      refine (speedDenom_norm_sub_limit_le hq_pos h1τ hM1 u).trans ?_
      calc (|u| / q) * (Real.exp ((N : ℝ) * |u| / ((1 + τ) * (M : ℝ))) - 1)
          ≤ (K / q) * (Real.exp ((N : ℝ) * K / (M : ℝ)) - 1) :=
            mul_le_mul (by gcongr) hle2_exp
              (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
        _ ≤ δ₁ := le_add_of_nonneg_left (by positivity)
        _ ≤ 1 / 2 := hδ₁_le
    exact speedDenom_norm_ge_of_small u hrem_u
  have hL_le : ‖L‖ ≤ 1 + K / Real.exp ξ := by
    calc ‖L‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (u : ℂ) / (Real.exp ξ : ℂ)‖ := norm_add_le _ _
      _ = 1 + |u| / Real.exp ξ := by
          rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos ξ)]
      _ ≤ 1 + K / Real.exp ξ := by gcongr
  have hB_le : ‖B‖ ≤ 1 + K / Real.exp ξ + δ₁ := by
    have hB_eq : ‖B‖ = ‖L - (L - B)‖ := by congr 1; ring
    calc ‖B‖ = ‖L - (L - B)‖ := hB_eq
      _ ≤ ‖L‖ + ‖L - B‖ := norm_sub_le _ _
      _ ≤ 1 + K / Real.exp ξ + δ₁ := add_le_add hL_le hLB_le
  have hDE_le : ‖D - E‖ ≤ δ₂ := by
    have hW_norm : ‖W‖ ≤ Real.exp (K / (M : ℝ)) := by
      calc ‖W‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (v : ℂ)‖ := norm_add_le _ _
        _ = 1 + |v| := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ 1 + K / (M : ℝ) := by gcongr
        _ ≤ Real.exp (K / (M : ℝ)) := by linarith [Real.add_one_le_exp (K / (M : ℝ))]
    have hWN1_le : ‖W ^ (N - 1)‖ ≤ Real.exp ((N : ℝ) * K / (M : ℝ)) := by
      rw [norm_pow]
      calc ‖W‖ ^ (N - 1) ≤ (Real.exp (K / (M : ℝ))) ^ (N - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hW_norm _
        _ = Real.exp (((N - 1 : ℕ) : ℝ) * (K / (M : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((N : ℝ) * K / (M : ℝ)) := by
            gcongr
            rw [← mul_div_assoc']
            gcongr
            exact_mod_cast Nat.sub_le N 1
    have hsplit : D - E = -((M : ℂ))⁻¹ +
        ((q : ℂ)⁻¹ - E) + (q : ℂ)⁻¹ * (W ^ N - 1) +
        Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
          ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1) := by
      dsimp only [D, E, W, v]; rw [speedPhiDerivNum_def]; ring
    have ht1 : ‖-((M : ℂ))⁻¹‖ = (M : ℝ)⁻¹ := by
      rw [norm_neg, norm_inv, Complex.norm_natCast]
    have ht2 : ‖(q : ℂ)⁻¹ - E‖ = |q⁻¹ - (Real.exp ξ)⁻¹| := by
      have heqc : ((q : ℂ)⁻¹ - E) = ((q⁻¹ - (Real.exp ξ)⁻¹ : ℝ) : ℂ) := by
        dsimp only [E]; push_cast; ring
      rw [heqc, Complex.norm_real, Real.norm_eq_abs]
    have ht3 : ‖(q : ℂ)⁻¹ * (W ^ N - 1)‖ ≤
        q⁻¹ * (Real.exp ((N : ℝ) * K / (M : ℝ)) - 1) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h_norm : ‖Complex.I * (v : ℂ)‖ = |v| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖W ^ N - 1‖ ≤ Real.exp ((N : ℝ) * ‖Complex.I * (v : ℂ)‖) - 1 :=
            norm_one_add_pow_sub_one_le _ N
        _ = Real.exp ((N : ℝ) * |v|) - 1 := by rw [h_norm]
        _ ≤ Real.exp ((N : ℝ) * K / (M : ℝ)) - 1 := by
            gcongr; rw [← mul_div_assoc']; gcongr
    have ht4 : ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
        ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ ≤
        (1 + K / (M : ℝ)) * ((N : ℝ) * K / ((M : ℝ) * q)) *
          Real.exp ((N : ℝ) * K / (M : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
      refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) hWN1_le
        (norm_nonneg _) (by positivity)
      · calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖
            ≤ 1 + |u| / (M : ℝ) := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_natCast]
          _ ≤ 1 + K / (M : ℝ) := by gcongr
      · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
        calc (N : ℝ) * |v| / q ≤ (N : ℝ) * (K / (M : ℝ)) / q := by gcongr
          _ = (N : ℝ) * K / ((M : ℝ) * q) := by ring
    rw [hsplit]
    calc ‖-((M : ℂ))⁻¹ + ((q : ℂ)⁻¹ - E) + (q : ℂ)⁻¹ * (W ^ N - 1) +
          Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
            ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖
        ≤ ‖-((M : ℂ))⁻¹ + ((q : ℂ)⁻¹ - E) + (q : ℂ)⁻¹ * (W ^ N - 1)‖ +
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ := norm_add_le _ _
      _ ≤ ‖-((M : ℂ))⁻¹ + ((q : ℂ)⁻¹ - E)‖ + ‖(q : ℂ)⁻¹ * (W ^ N - 1)‖ +
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ := by
            linarith [norm_add_le (-((M : ℂ))⁻¹ + ((q : ℂ)⁻¹ - E))
              ((q : ℂ)⁻¹ * (W ^ N - 1))]
      _ ≤ ‖-((M : ℂ))⁻¹‖ + ‖(q : ℂ)⁻¹ - E‖ + ‖(q : ℂ)⁻¹ * (W ^ N - 1)‖ +
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ := by
            linarith [norm_add_le (-((M : ℂ))⁻¹) ((q : ℂ)⁻¹ - E)]
      _ ≤ δ₂ := by dsimp only [δ₂]; linarith
  have hphi_eq : phiXiDeriv ξ u = E / L ^ 2 := by
    dsimp only [E, L]; rw [phiXiDeriv_def]
    have hexpC : (Real.exp ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos ξ).ne'
    field_simp [hexpC]
  have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hB_ge; norm_num at hB_ge
  have hL0 : L ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hL_ge; norm_num at hL_ge
  have hdiff_eq : D / B ^ 2 - phiXiDeriv ξ u =
      ((D - E) * L ^ 2 + E * (L - B) * (L + B)) / (B ^ 2 * L ^ 2) := by
    rw [hphi_eq]; field_simp [hB0, hL0]; ring
  have hden_ge : 1 / 4 ≤ ‖B ^ 2 * L ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ ‖B‖ ^ 2 * ‖L‖ ^ 2 := by gcongr
  have hnum_le : ‖(D - E) * L ^ 2 + E * (L - B) * (L + B)‖ ≤ η / 4 := by
    have hE_norm : ‖E‖ = (Real.exp ξ)⁻¹ := by
      dsimp only [E]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos ξ)]
    calc ‖(D - E) * L ^ 2 + E * (L - B) * (L + B)‖
        ≤ ‖D - E‖ * ‖L‖ ^ 2 + ‖E‖ * ‖L - B‖ * (‖L‖ + ‖B‖) := by
          calc ‖(D - E) * L ^ 2 + E * (L - B) * (L + B)‖
              ≤ ‖(D - E) * L ^ 2‖ + ‖E * (L - B) * (L + B)‖ := norm_add_le _ _
            _ = ‖D - E‖ * ‖L‖ ^ 2 + ‖E‖ * ‖L - B‖ * ‖L + B‖ := by
                simp only [norm_mul, norm_pow]
            _ ≤ ‖D - E‖ * ‖L‖ ^ 2 + ‖E‖ * ‖L - B‖ * (‖L‖ + ‖B‖) := by
                gcongr; exact norm_add_le L B
      _ ≤ δ₂ * (1 + K / Real.exp ξ) ^ 2 +
            (Real.exp ξ)⁻¹ * δ₁ * (2 + 2 * (K / Real.exp ξ) + δ₁) := by
          rw [hE_norm]
          have hLB_sum : ‖L‖ + ‖B‖ ≤ 2 + 2 * (K / Real.exp ξ) + δ₁ := by linarith
          have hL_sq : ‖L‖ ^ 2 ≤ (1 + K / Real.exp ξ) ^ 2 := by gcongr
          exact add_le_add (mul_le_mul hDE_le hL_sq (sq_nonneg _) hδ₂_nn)
            (mul_le_mul (mul_le_mul_of_nonneg_left hLB_le (by positivity)) hLB_sum
              (by positivity) (by positivity))
      _ = η / 4 := by dsimp only [η]; ring
  rw [show (speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2 - phiXiDeriv ξ u) =
    D / B ^ 2 - phiXiDeriv ξ u from rfl, hdiff_eq, norm_div]
  calc ‖(D - E) * L ^ 2 + E * (L - B) * (L + B)‖ / ‖B ^ 2 * L ^ 2‖
      ≤ (η / 4) / (1 / 4) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ = η := by ring

private lemma speedPhiDeriv_sub_phiXiDeriv_norm_le_large {q τ ξ u K : ℝ} {N M : ℕ}
    (hK_pos : 0 < K) (hK_C₀ : 4 * Real.exp ξ ≤ K) (hτ : 0 < τ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hq_lo : Real.exp ξ / 2 < q) (hq_hi : q < 2 * Real.exp ξ) (hu_gt : K < |u|) :
    let c₁ : ℝ := 16 * Real.exp (2 * ξ) / (M : ℝ) + 33 * Real.exp ξ
    let c₂ : ℝ := 64 * Real.exp ξ * (N : ℝ) / (M : ℝ)
    let c₃ : ℝ := 64 * Real.exp ξ * (N : ℝ) / (M : ℝ) ^ 2
    ‖speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2 - phiXiDeriv ξ u‖ ≤
      c₁ * |u| ^ (-2 : ℝ) + (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) +
        c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
  intro c₁ c₂ c₃
  have hMN_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1τ : 0 < 1 + τ := by linarith
  have hq_pos : 0 < q := lt_trans (by positivity) hq_lo
  have hu_C₀ : 4 * Real.exp ξ ≤ |u| := hK_C₀.trans hu_gt.le
  have hu_pos : 0 < |u| := hK_pos.trans hu_gt
  have hu0 : u ≠ 0 := abs_pos.mp hu_pos
  have hu_sq : |u| ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg u),
      Real.rpow_natCast, sq_abs]
  have hphi_xi_bd : ‖phiXiDeriv ξ u‖ ≤ Real.exp ξ * |u| ^ (-2 : ℝ) := by
    have hre : ‖(Real.exp ξ : ℂ) + Complex.I * (u : ℂ)‖ ^ 2 = (Real.exp ξ) ^ 2 + u ^ 2 := by
      have h1 : (Real.exp ξ : ℂ) + Complex.I * (u : ℂ) =
          (Real.exp ξ : ℂ) * (1 + Complex.I * ((u / Real.exp ξ : ℝ) : ℂ)) := by
        push_cast; field_simp [(Real.exp_pos ξ).ne']
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos ξ), norm_one_add_mul_I_sq]
      field_simp [(Real.exp_pos ξ).ne']
    rw [phiXiDeriv_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos ξ), norm_pow, hre, hu_sq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_iff.mpr hu0) ?_) (Real.exp_pos ξ).le
    linarith [sq_nonneg (Real.exp ξ)]
  let v : ℝ := u / ((1 + τ) * (M : ℝ))
  let W : ℂ := 1 + Complex.I * (v : ℂ)
  have hW_ge : 1 ≤ ‖W‖ := one_le_norm_one_add_mul_I _
  have hden_ge := speedDenom_norm_ge_of_large (τ := τ) (N := N) (M := M) hq_pos hq_hi.le hu_C₀
  have hden2_ge : (16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ (2 * N) ≤
      ‖speedDenom q τ N M u‖ ^ 2 := by
    have h1 : ((4 * Real.exp ξ)⁻¹ * |u| * ‖W‖ ^ N) ^ 2 =
        (16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ (2 * N) := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, sq_abs, ← pow_mul, mul_comm N 2,
        ← Real.exp_nat_mul, Nat.cast_ofNat]
      norm_num
    rw [← h1]
    exact pow_le_pow_left₀ (by positivity) hden_ge 2
  have hden2_pos : 0 < (16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ (2 * N) := by positivity
  have hqinv_le : q⁻¹ ≤ 2 * (Real.exp ξ)⁻¹ := by
    rw [inv_le_comm₀ hq_pos (by positivity), mul_inv, inv_inv]
    linarith [hq_lo]
  have ht12_bd :
      ‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖ / ‖speedDenom q τ N M u‖ ^ 2 ≤
        (16 * Real.exp (2 * ξ) / (M : ℝ) + 32 * Real.exp ξ) * |u| ^ (-2 : ℝ) := by
    have hnum_le : ‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖ ≤
        ((M : ℝ)⁻¹ + 2 * (Real.exp ξ)⁻¹) * ‖W‖ ^ N := by
      have hWN : 1 ≤ ‖W‖ ^ N := one_le_pow₀ hW_ge
      calc ‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖
          ≤ ‖-((M : ℂ))⁻¹‖ + ‖(q : ℂ)⁻¹ * W ^ N‖ := norm_add_le _ _
        _ = (M : ℝ)⁻¹ + q⁻¹ * ‖W‖ ^ N := by
            rw [norm_neg, norm_inv, Complex.norm_natCast, norm_mul, norm_inv,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos, norm_pow]
        _ ≤ (M : ℝ)⁻¹ * ‖W‖ ^ N + 2 * (Real.exp ξ)⁻¹ * ‖W‖ ^ N :=
            add_le_add (le_mul_of_one_le_right (by positivity) hWN)
              (mul_le_mul_of_nonneg_right hqinv_le (by positivity))
        _ = ((M : ℝ)⁻¹ + 2 * (Real.exp ξ)⁻¹) * ‖W‖ ^ N := by ring
    calc ‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖ / ‖speedDenom q τ N M u‖ ^ 2
        ≤ (((M : ℝ)⁻¹ + 2 * (Real.exp ξ)⁻¹) * ‖W‖ ^ N) /
            ((16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ (2 * N)) :=
          div_le_div₀ (by positivity) hnum_le hden2_pos hden2_ge
      _ ≤ (((M : ℝ)⁻¹ + 2 * (Real.exp ξ)⁻¹) * ‖W‖ ^ N) /
            ((16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ N) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW_ge (by omega)) (by positivity))
      _ = (16 * Real.exp (2 * ξ) / (M : ℝ) + 32 * Real.exp ξ) * |u| ^ (-2 : ℝ) := by
          have hWN0 : ‖W‖ ^ N ≠ 0 := pow_ne_zero N (by linarith)
          have h2ξ : Real.exp (2 * ξ) = Real.exp ξ * Real.exp ξ := by
            rw [← Real.exp_add, two_mul]
          rw [hu_sq, h2ξ]
          field_simp [hWN0, hu0, hMN_pos.ne', (Real.exp_pos ξ).ne']
          ring
  have ht3_num_factor :
      ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
        ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ ≤
        ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖ *
          ((N : ℝ) * (|u| / (M : ℝ)) * (2 * (Real.exp ξ)⁻¹)) * ‖W‖ ^ (N - 1) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hq_pos, norm_pow]
    have hv_le : |v| ≤ |u| / (M : ℝ) := by
      dsimp only [v]
      rw [abs_div, abs_of_pos (mul_pos h1τ hMN_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg u) hMN_pos
        (le_mul_of_one_le_left hMN_pos.le (by linarith))
    have hfac : (N : ℝ) * |v| / q ≤
        (N : ℝ) * (|u| / (M : ℝ)) * (2 * (Real.exp ξ)⁻¹) := by
      rw [div_eq_mul_inv, mul_assoc (N : ℝ) |v| q⁻¹,
        mul_assoc (N : ℝ) (|u| / (M : ℝ)) (2 * (Real.exp ξ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hv_le hqinv_le (by positivity) (by positivity))
        (Nat.cast_nonneg N)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac (norm_nonneg _)) (by positivity)
  have hsplit_num : speedPhiDerivNum q τ N M u =
      (-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N) +
        Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
          ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1) := rfl
  have hnorm_deriv :
      ‖speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2‖ ≤
        c₁ * |u| ^ (-2 : ℝ) - Real.exp ξ * |u| ^ (-2 : ℝ) +
          (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) +
          c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
    have ht3_bd :
        ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
          ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
          ‖speedDenom q τ N M u‖ ^ 2 ≤
          (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) +
            c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
      by_cases huM : |u| ≤ (M : ℝ)
      · have hnum1 : ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖
              ≤ 1 + |u| / (M : ℝ) := by
                refine (norm_add_le _ _).trans_eq ?_
                rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_natCast]
            _ ≤ 1 + (M : ℝ) / (M : ℝ) := by gcongr
            _ = 2 := by rw [div_self hMN_pos.ne']; norm_num
        have hWN1 : ‖W‖ ^ (N - 1) ≤ ‖W‖ ^ (2 * N) := pow_le_pow_right₀ hW_ge (by omega)
        have hle_e3 :
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
              ‖speedDenom q τ N M u‖ ^ 2 ≤
              (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) := by
          calc ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
                ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
                ‖speedDenom q τ N M u‖ ^ 2
              ≤ (2 * ((N : ℝ) * (|u| / (M : ℝ)) * (2 * (Real.exp ξ)⁻¹)) * ‖W‖ ^ (2 * N)) /
                  ((16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * ‖W‖ ^ (2 * N)) :=
                div_le_div₀ (by positivity)
                  (ht3_num_factor.trans (mul_le_mul (mul_le_mul_of_nonneg_right hnum1
                    (by positivity)) hWN1 (by positivity) (by positivity)))
                  hden2_pos hden2_ge
            _ = c₂ * |u|⁻¹ := by
                have hW2N0 : ‖W‖ ^ (2 * N) ≠ 0 := pow_ne_zero _ (by linarith)
                have h2ξ : Real.exp (2 * ξ) = Real.exp ξ * Real.exp ξ := by
                  rw [← Real.exp_add, two_mul]
                dsimp only [c₂]
                rw [← sq_abs u, h2ξ]
                field_simp [hW2N0, hu0, hMN_pos.ne', (Real.exp_pos ξ).ne']
                ring
            _ = if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0 := by simp only [huM, ↓reduceIte]
        exact le_add_of_le_of_nonneg hle_e3 (by dsimp only [c₃]; positivity)
      · have huM_gt : (M : ℝ) < |u| := lt_of_not_ge huM
        have hnum1 : ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖ ≤ 2 * |u| / (M : ℝ) := by
          have h1_lt : 1 ≤ |u| / (M : ℝ) := (one_le_div hMN_pos).mpr huM_gt.le
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M : ℂ)‖
              ≤ 1 + |u| / (M : ℝ) := by
                refine (norm_add_le _ _).trans_eq ?_
                rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_natCast]
            _ ≤ |u| / (M : ℝ) + |u| / (M : ℝ) := by gcongr
            _ = 2 * |u| / (M : ℝ) := by ring
        have hWN_exp : (N - 1) + 2 ≤ 2 * N := by omega
        have hden_ge2 : (16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * (‖W‖ ^ (N - 1) * ‖W‖ ^ 2) ≤
            ‖speedDenom q τ N M u‖ ^ 2 := by
          rw [← pow_add]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW_ge hWN_exp)
            (by positivity)).trans hden2_ge
        have hden2_pos' :
            0 < (16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * (‖W‖ ^ (N - 1) * ‖W‖ ^ 2) := by positivity
        have hle_e4 :
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
              ‖speedDenom q τ N M u‖ ^ 2 ≤
              c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
          calc ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
                ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
                ‖speedDenom q τ N M u‖ ^ 2
              ≤ ((2 * |u| / (M : ℝ)) *
                  ((N : ℝ) * (|u| / (M : ℝ)) * (2 * (Real.exp ξ)⁻¹)) * ‖W‖ ^ (N - 1)) /
                  ((16 * Real.exp (2 * ξ))⁻¹ * u ^ 2 * (‖W‖ ^ (N - 1) * ‖W‖ ^ 2)) :=
                div_le_div₀ (by positivity)
                  (ht3_num_factor.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hnum1 (by positivity)) (by positivity)))
                  hden2_pos' hden_ge2
            _ = c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
                have hWN1_0 : ‖W‖ ^ (N - 1) ≠ 0 := pow_ne_zero _ (by linarith)
                have h2ξ : Real.exp (2 * ξ) = Real.exp ξ * Real.exp ξ := by
                  rw [← Real.exp_add, two_mul]
                rw [norm_one_add_mul_I_sq, ← sq_abs u, h2ξ]
                dsimp only [c₃, v]
                field_simp [hWN1_0, hu0, hMN_pos.ne', (Real.exp_pos ξ).ne']
                ring
        have h0 : 0 ≤ (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) := by
          simp only [huM, ↓reduceIte, le_rfl]
        exact le_add_of_nonneg_of_le h0 hle_e4
    rw [hsplit_num, norm_div, norm_pow]
    calc ‖(-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N) +
          Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
            ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
          ‖speedDenom q τ N M u‖ ^ 2
        ≤ (‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖ +
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖) /
            ‖speedDenom q τ N M u‖ ^ 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)
      _ = ‖-((M : ℂ))⁻¹ + (q : ℂ)⁻¹ * W ^ N‖ / ‖speedDenom q τ N M u‖ ^ 2 +
            ‖Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
              ((N : ℂ) * (v : ℂ) / (q : ℂ)) * W ^ (N - 1)‖ /
            ‖speedDenom q τ N M u‖ ^ 2 := add_div _ _ _
      _ ≤ (16 * Real.exp (2 * ξ) / (M : ℝ) + 32 * Real.exp ξ) * |u| ^ (-2 : ℝ) +
            ((if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) +
              c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹) :=
          add_le_add ht12_bd ht3_bd
      _ = c₁ * |u| ^ (-2 : ℝ) - Real.exp ξ * |u| ^ (-2 : ℝ) +
            (if |u| ≤ (M : ℝ) then c₂ * |u|⁻¹ else 0) +
            c₃ * (1 + (u / ((1 + τ) * (M : ℝ))) ^ 2)⁻¹ := by
          dsimp only [c₁]; ring
  have htri := norm_sub_le
    (speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2) (phiXiDeriv ξ u)
  linarith [htri]

private lemma tendsto_integral_norm_fourier_mul_sub {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    (∀ᶠ N : ℕ in atTop,
      Integrable (𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)))
        volume) ∧
      Tendsto (fun N : ℕ ↦ ∫ w : ℝ,
        ‖𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
          𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w‖) atTop (𝓝 0) := by
  intro τ
  obtain ⟨hτ_lim, _, hq_lim⟩ := tendsto_tau_critical hM hb hlog ξ
  have hτ_inf : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  have hN1M := tendsto_nat_pow_div_of_log_div_tendsto hb hlog 1
  have hN2M := tendsto_nat_pow_div_of_log_div_tendsto hb hlog 2
  have hbound_for : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      Integrable (𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)))
        volume ∧
      ∫ w : ℝ, ‖𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
        𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w‖ ≤ ε := by
    intro ε hε
    let K : ℝ := max (max (4 * Real.exp ξ) 1)
      (8 * (33 * Real.exp ξ + 1) / (Real.pi * ε))
    have hK_pos : 0 < K := by positivity
    have hK_C₀ : 4 * Real.exp ξ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hK_1 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have hK_tail : 2 * (33 * Real.exp ξ + 1) * K⁻¹ / (2 * Real.pi) ≤ ε / 4 := by
      have h1 : 8 * (33 * Real.exp ξ + 1) / (Real.pi * ε) ≤ K := le_max_right _ _
      have h2 : 8 * (33 * Real.exp ξ + 1) ≤ K * (Real.pi * ε) := (div_le_iff₀ (by positivity)).mp h1
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (33 * Real.exp ξ + 1) * K⁻¹ ≤ (K * (Real.pi * ε) / 4) * K⁻¹ := by gcongr; linarith
        _ = (ε / 4) * Real.pi := by field_simp [hK_pos.ne']
        _ ≤ (ε / 4) * (2 * Real.pi) := by gcongr; linarith [Real.pi_pos]
    let q : ℕ → ℝ := fun N ↦ (M N : ℝ) * singleTrialProb (τ N) N
    have hinvM_lim : Tendsto (fun N : ℕ ↦ (M N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hM
    have hq_inv_diff : Tendsto (fun N : ℕ ↦ |(q N)⁻¹ - (Real.exp ξ)⁻¹|) atTop (𝓝 0) := by
      have h := (hq_lim.inv₀ (Real.exp_pos ξ).ne').sub_const (Real.exp ξ)⁻¹
      rw [sub_self] at h
      simpa [q, Real.norm_eq_abs] using h.norm
    have hNK_M : Tendsto (fun N : ℕ ↦ (N : ℝ) * K / (M N : ℝ)) atTop (𝓝 0) := by
      have h := hN1M.mul_const K
      rw [zero_mul] at h
      refine h.congr fun N ↦ ?_
      rw [pow_one]; ring
    have hexp_NK_M : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * K / (M N : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hNK_M
    let δ₁ : ℕ → ℝ := fun N ↦
      K * |(q N)⁻¹ - (Real.exp ξ)⁻¹| +
        (K / q N) * (Real.exp ((N : ℝ) * K / (M N : ℝ)) - 1)
    let δ₂ : ℕ → ℝ := fun N ↦
      (M N : ℝ)⁻¹ + |(q N)⁻¹ - (Real.exp ξ)⁻¹| +
        (q N)⁻¹ * (Real.exp ((N : ℝ) * K / (M N : ℝ)) - 1) +
        (1 + K / (M N : ℝ)) * ((N : ℝ) * K / ((M N : ℝ) * q N)) *
          Real.exp ((N : ℝ) * K / (M N : ℝ))
    let η : ℕ → ℝ := fun N ↦
      4 * (δ₂ N * (1 + K / Real.exp ξ) ^ 2 +
        (Real.exp ξ)⁻¹ * δ₁ N * (2 + 2 * (K / Real.exp ξ) + δ₁ N))
    have hδ₁_lim : Tendsto δ₁ atTop (𝓝 0) := by
      have h1 := hq_inv_diff.const_mul K
      have h2 := ((tendsto_const_nhds (x := K)).div hq_lim (Real.exp_pos ξ).ne').mul
        (hexp_NK_M.sub_const 1)
      simpa [δ₁] using h1.add h2
    have hδ₂_lim : Tendsto δ₂ atTop (𝓝 0) := by
      have h1 := (hinvM_lim.add hq_inv_diff).add
        ((hq_lim.inv₀ (Real.exp_pos ξ).ne').mul (hexp_NK_M.sub_const 1))
      have hfac1 : Tendsto (fun N : ℕ ↦ 1 + K / (M N : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hinvM_lim.const_mul K)
      have hfac2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * K / ((M N : ℝ) * q N)) atTop (𝓝 0) := by
        have hp := hNK_M.div hq_lim (Real.exp_pos ξ).ne'
        rw [zero_div] at hp
        refine hp.congr fun N ↦ ?_
        dsimp only [Pi.div_apply, q]; ring
      have h2 := (hfac1.mul hfac2).mul hexp_NK_M
      simpa [δ₂, q] using h1.add h2
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have h1 := hδ₂_lim.mul_const ((1 + K / Real.exp ξ) ^ 2)
      have h2 := ((hδ₁_lim.const_mul (Real.exp ξ)⁻¹).mul
        ((tendsto_const_nhds (x := 2 + 2 * (K / Real.exp ξ))).add hδ₁_lim))
      simpa [η] using (h1.add h2).const_mul 4
    have hNlogM_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log ((M N : ℝ) / K) / (M N : ℝ))
        atTop (𝓝 0) := by
      have h_le : ∀ᶠ N : ℕ in atTop,
          (N : ℝ) * Real.log ((M N : ℝ) / K) / (M N : ℝ) ≤
            2 * b * ((N : ℝ) ^ 2 / (M N : ℝ)) := by
        filter_upwards [hlog.eventually (Iio_mem_nhds (by linarith : b < 2 * b)),
          eventually_gt_atTop 0, hM.eventually_ge_atTop K] with N hlogN hN hMK
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hlogM : Real.log (M N : ℝ) ≤ 2 * b * (N : ℝ) := ((div_lt_iff₀ hNpos).mp hlogN).le
        have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK_1
        have hlog_div : Real.log ((M N : ℝ) / K) ≤ 2 * b * (N : ℝ) := by
          rw [Real.log_div (hK_pos.trans_le hMK).ne' hK_pos.ne']
          linarith
        calc (N : ℝ) * Real.log ((M N : ℝ) / K) / (M N : ℝ)
            ≤ (N : ℝ) * (2 * b * (N : ℝ)) / (M N : ℝ) := by gcongr
          _ = 2 * b * ((N : ℝ) ^ 2 / (M N : ℝ)) := by ring
      have hbd0 : Tendsto (fun N : ℕ ↦ 2 * b * ((N : ℝ) ^ 2 / (M N : ℝ))) atTop (𝓝 0) := by
        simpa using hN2M.const_mul (2 * b)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd0 ?_ h_le
      filter_upwards [hM.eventually_ge_atTop K] with N hMK
      have h1 : 0 ≤ Real.log ((M N : ℝ) / K) := Real.log_nonneg ((one_le_div hK_pos).mpr hMK)
      positivity
    have hN1M_tau : Tendsto (fun N : ℕ ↦ (1 + τ N) * ((N : ℝ) / (M N : ℝ))) atTop (𝓝 0) := by
      have hp := ((tendsto_const_nhds (x := (1 : ℝ))).add hτ_lim).mul hN1M
      rw [mul_zero] at hp
      refine hp.congr fun N ↦ ?_; rw [pow_one]
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop K,
      hτ_lim.eventually (Ioi_mem_nhds hτ_inf),
      hq_lim.eventually (Ioo_mem_nhds (half_lt_self (Real.exp_pos ξ))
        (lt_two_mul_self (Real.exp_pos ξ))),
      hδ₁_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hη_lim.eventually (Iic_mem_nhds (by positivity : 0 < (Real.pi * ε) / (4 * K))),
      hinvM_lim.eventually (Iic_mem_nhds (by positivity :
        0 < (16 * Real.exp (2 * ξ))⁻¹)),
      hNlogM_lim.eventually (Iic_mem_nhds (by positivity :
        0 < (Real.pi * ε) / (256 * Real.exp ξ))),
      hN1M_tau.eventually (Iic_mem_nhds (by positivity :
        0 < ε / (128 * Real.exp ξ)))] with
        N hN1 hMK hτN_pos hqN hδ₁_le hη_le hM_inv_le hNlogM_le hNtau_le
    have hMN1 : 1 ≤ M N := Nat.one_le_of_lt (by
      exact_mod_cast (by linarith [hK_1, hMK] : (0 : ℝ) < (M N : ℝ)))
    have hMN_pos : (0 : ℝ) < (M N : ℝ) := by positivity
    have hτN : 0 < τ N := hτN_pos
    have h1τ : 0 < 1 + τ N := by linarith
    have hq_pos : 0 < q N := mul_pos hMN_pos (singleTrialProb_pos hτN N)
    have hexp_sub_nn : 0 ≤ Real.exp ((N : ℝ) * K / (M N : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hδ₁_nn : 0 ≤ δ₁ N := by dsimp only [δ₁]; positivity
    have hδ₂_nn : 0 ≤ δ₂ N := by dsimp only [δ₂]; positivity
    have hη_nn : 0 ≤ η N := by dsimp only [η]; positivity
    let c₁ : ℝ := 16 * Real.exp (2 * ξ) / (M N : ℝ) + 33 * Real.exp ξ
    let c₂ : ℝ := 64 * Real.exp ξ * (N : ℝ) / (M N : ℝ)
    let c₃ : ℝ := 64 * Real.exp ξ * (N : ℝ) / (M N : ℝ) ^ 2
    let e1 : ℝ → ℝ := fun u ↦ if |u| ≤ K then η N else 0
    let e2 : ℝ → ℝ := fun u ↦ if K < |u| then c₁ * |u| ^ (-2 : ℝ) else 0
    let e3 : ℝ → ℝ := fun u ↦ if K < |u| ∧ |u| ≤ (M N : ℝ) then c₂ * |u|⁻¹ else 0
    let e4 : ℝ → ℝ := fun u ↦ c₃ * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)⁻¹
    have he_bd : ∀ u : ℝ,
        ‖speedPhiDerivNum (q N) (τ N) N (M N) u / speedDenom (q N) (τ N) N (M N) u ^ 2 -
          phiXiDeriv ξ u‖ ≤ e1 u + e2 u + e3 u + e4 u := fun u ↦ by
      have he1_nn : 0 ≤ e1 u := by
        dsimp only [e1]; split_ifs
        · exact hη_nn
        · exact le_rfl
      have he2_nn : 0 ≤ e2 u := by dsimp only [e2]; split_ifs <;> positivity
      have he3_nn : 0 ≤ e3 u := by dsimp only [e3]; split_ifs <;> positivity
      have he4_nn : 0 ≤ e4 u := by dsimp only [e4]; positivity
      by_cases huK : |u| ≤ K
      · have hsm := speedPhiDeriv_sub_phiXiDeriv_norm_le_small hK_pos hτN hMN1 hq_pos huK hδ₁_le
        have hsm' : ‖speedPhiDerivNum (q N) (τ N) N (M N) u /
            speedDenom (q N) (τ N) N (M N) u ^ 2 - phiXiDeriv ξ u‖ ≤ e1 u := by
          simpa only [e1, huK, ↓reduceIte] using hsm
        linarith [he2_nn, he3_nn, he4_nn]
      · have hu_gt : K < |u| := lt_of_not_ge huK
        have hlg := speedPhiDeriv_sub_phiXiDeriv_norm_le_large hK_pos hK_C₀ hτN hN1 hMN1
          hqN.1 hqN.2 hu_gt
        have hlg' : ‖speedPhiDerivNum (q N) (τ N) N (M N) u /
            speedDenom (q N) (τ N) N (M N) u ^ 2 - phiXiDeriv ξ u‖ ≤
            e2 u + e3 u + e4 u := by
          simpa only [e2, e3, e4, c₁, c₂, c₃, hu_gt, true_and, ↓reduceIte] using hlg
        linarith [he1_nn]
    have he1_int := integrable_if_abs_le_const K (η N)
    have he2_int := integrable_if_abs_gt_rpow hK_pos
    have he3_int := integrable_if_abs_Ioc_inv hK_pos hMK
    have he4_int := integrable_lorentzian_scaled (mul_pos h1τ hMN_pos)
    have he2_int' : Integrable e2 volume :=
      (he2_int.1.const_mul c₁).congr
        (ae_of_all _ fun u ↦ by dsimp only [e2]; split_ifs <;> ring)
    have he3_int' : Integrable e3 volume :=
      (he3_int.1.const_mul c₂).congr
        (ae_of_all _ fun u ↦ by dsimp only [e3]; split_ifs <;> ring)
    have he4_int' : Integrable e4 volume :=
      (he4_int.1.const_mul c₃).congr (ae_of_all _ fun _ ↦ rfl)
    have he_tot : Integrable (fun u : ℝ ↦ e1 u + e2 u + e3 u + e4 u) volume :=
      (((he1_int.1.add he2_int').add he3_int').add he4_int').congr (ae_of_all _ fun _ ↦ rfl)
    have hpi2 : 2 * Real.pi ≠ 0 := by positivity
    have he_tot_w : Integrable (fun w : ℝ ↦
        e1 (2 * Real.pi * w) + e2 (2 * Real.pi * w) +
          e3 (2 * Real.pi * w) + e4 (2 * Real.pi * w)) volume :=
      (integrable_comp_mul_left_iff _ hpi2).mpr he_tot
    have hf_cont : Continuous (fun w : ℝ ↦
        speedPhiDerivNum (q N) (τ N) N (M N) (2 * Real.pi * w) /
          speedDenom (q N) (τ N) N (M N) (2 * Real.pi * w) ^ 2) := by
      refine Continuous.div ?_ (Continuous.pow ?_ 2) fun w ↦
        pow_ne_zero 2 (speedDenom_eq_and_ne_zero hτN N hMN1 (2 * Real.pi * w)).2
      · simp_rw [speedPhiDerivNum_def]; fun_prop
      · simp_rw [speedDenom_def]; fun_prop
    have hf_eq : (𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ))) =
        fun w : ℝ ↦ speedPhiDerivNum (q N) (τ N) N (M N) (2 * Real.pi * w) /
          speedDenom (q N) (τ N) N (M N) (2 * Real.pi * w) ^ 2 :=
      funext fun w ↦ fourier_mul_speedUnlimitedDensity hτN hN1 hMN1 w
    have hg_eq : (𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ))) =
        fun w : ℝ ↦ phiXiDeriv ξ (2 * Real.pi * w) :=
      funext (fourier_mul_expLimitUnscaled ξ)
    have hg_int := integrable_fourier_mul_expLimitUnscaled ξ
    have hdiff_cont : Continuous (fun w : ℝ ↦
        speedPhiDerivNum (q N) (τ N) N (M N) (2 * Real.pi * w) /
          speedDenom (q N) (τ N) N (M N) (2 * Real.pi * w) ^ 2 -
          phiXiDeriv ξ (2 * Real.pi * w)) := by
      refine hf_cont.sub ?_
      simp_rw [phiXiDeriv_def]
      refine continuous_const.div (by fun_prop) fun w ↦ pow_ne_zero 2 ?_
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
      linarith [Real.exp_pos ξ]
    have hdiff_int : Integrable (fun w : ℝ ↦
        𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
          𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w) volume := by
      rw [hf_eq, hg_eq]
      exact he_tot_w.mono' hdiff_cont.aestronglyMeasurable
        (ae_of_all _ fun w ↦ he_bd (2 * Real.pi * w))
    have hf_int : Integrable
        (𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ))) volume := by
      have hadd := hdiff_int.add hg_int
      refine hadd.congr (ae_of_all _ fun w ↦ by simp)
    refine ⟨hf_int, ?_⟩
    have hint_w : ∫ w : ℝ,
        ‖𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
          𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w‖ ≤
        (2 * Real.pi)⁻¹ * ∫ u : ℝ, (e1 u + e2 u + e3 u + e4 u) := by
      have hle_w : ∫ w : ℝ,
          ‖𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
            𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w‖ ≤
          ∫ w : ℝ, (e1 (2 * Real.pi * w) + e2 (2 * Real.pi * w) +
            e3 (2 * Real.pi * w) + e4 (2 * Real.pi * w)) :=
        integral_mono hdiff_int.norm he_tot_w fun w ↦ by
          rw [hf_eq, hg_eq]; exact he_bd (2 * Real.pi * w)
      rw [MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ e1 u + e2 u + e3 u + e4 u)
        (2 * Real.pi), abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
        smul_eq_mul] at hle_w
      exact hle_w
    have he_eval : ∫ u : ℝ, (e1 u + e2 u + e3 u + e4 u) =
        2 * K * η N + 2 * c₁ * K⁻¹ + 2 * c₂ * Real.log ((M N : ℝ) / K) +
          c₃ * ((1 + τ N) * (M N : ℝ) * Real.pi) := by
      have h2 : Integrable e2 volume :=
        (he2_int.1.const_mul c₁).congr (ae_of_all _ fun u ↦ by dsimp only [e2]; split_ifs <;> ring)
      have h3 : Integrable e3 volume :=
        (he3_int.1.const_mul c₂).congr (ae_of_all _ fun u ↦ by dsimp only [e3]; split_ifs <;> ring)
      have h4 : Integrable e4 volume :=
        (he4_int.1.const_mul c₃).congr (ae_of_all _ fun _ ↦ rfl)
      rw [integral_add (f := fun u ↦ e1 u + e2 u + e3 u) (g := e4)
          ((he1_int.1.add h2).add h3) h4,
        integral_add (f := fun u ↦ e1 u + e2 u) (g := e3) (he1_int.1.add h2) h3,
        integral_add (f := e1) (g := e2) he1_int.1 h2]
      have hi1 : ∫ u : ℝ, e1 u = 2 * K * η N := by
        dsimp only [e1]; rw [he1_int.2, max_eq_left hK_pos.le]
      have hi2 : ∫ u : ℝ, e2 u = 2 * c₁ * K⁻¹ := by
        have he2_eq : e2 = fun u : ℝ ↦ c₁ * (if K < |u| then |u| ^ (-2 : ℝ) else 0) := by
          ext u; dsimp only [e2]; split_ifs <;> ring
        rw [he2_eq, integral_const_mul, he2_int.2]; ring
      have hi3 : ∫ u : ℝ, e3 u = 2 * c₂ * Real.log ((M N : ℝ) / K) := by
        have he3_eq : e3 = fun u : ℝ ↦
            c₂ * (if K < |u| ∧ |u| ≤ (M N : ℝ) then |u|⁻¹ else 0) := by
          ext u; dsimp only [e3]; split_ifs <;> ring
        rw [he3_eq, integral_const_mul, he3_int.2]; ring
      have hi4 : ∫ u : ℝ, e4 u = c₃ * ((1 + τ N) * (M N : ℝ) * Real.pi) := by
        have he4_eq : e4 = fun u : ℝ ↦ c₃ * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)⁻¹ := rfl
        rw [he4_eq, integral_const_mul, he4_int.2]
      rw [hi1, hi2, hi3, hi4]
    have hterm1 : (2 * Real.pi)⁻¹ * (2 * K * η N) ≤ ε / 4 := by
      have : 2 * K * η N ≤ (Real.pi * ε) / 2 := by
        calc 2 * K * η N ≤ 2 * K * ((Real.pi * ε) / (4 * K)) := by gcongr
          _ = (Real.pi * ε) / 2 := by field_simp [hK_pos.ne']; ring
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]; linarith
    have hterm2 : (2 * Real.pi)⁻¹ * (2 * c₁ * K⁻¹) ≤ ε / 4 := by
      have hc1 : c₁ ≤ 33 * Real.exp ξ + 1 := by
        dsimp only [c₁]
        have hM16 : 16 * Real.exp (2 * ξ) / (M N : ℝ) ≤ 1 := by
          calc 16 * Real.exp (2 * ξ) / (M N : ℝ)
              = (16 * Real.exp (2 * ξ)) * (M N : ℝ)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (16 * Real.exp (2 * ξ)) * (16 * Real.exp (2 * ξ))⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ (by positivity)
        linarith
      calc (2 * Real.pi)⁻¹ * (2 * c₁ * K⁻¹)
          ≤ 2 * (33 * Real.exp ξ + 1) * K⁻¹ / (2 * Real.pi) := by rw [div_eq_inv_mul]; gcongr
        _ ≤ ε / 4 := hK_tail
    have hterm3 : (2 * Real.pi)⁻¹ * (2 * c₂ * Real.log ((M N : ℝ) / K)) ≤ ε / 4 := by
      have heq3 : (2 * Real.pi)⁻¹ * (2 * c₂ * Real.log ((M N : ℝ) / K)) =
          (64 * Real.exp ξ / Real.pi) * ((N : ℝ) * Real.log ((M N : ℝ) / K) / (M N : ℝ)) := by
        dsimp only [c₂]; field_simp
      rw [heq3]
      calc (64 * Real.exp ξ / Real.pi) * ((N : ℝ) * Real.log ((M N : ℝ) / K) / (M N : ℝ))
          ≤ (64 * Real.exp ξ / Real.pi) * ((Real.pi * ε) / (256 * Real.exp ξ)) := by gcongr
        _ = ε / 4 := by field_simp [(Real.exp_pos ξ).ne', Real.pi_pos.ne']; ring
    have hterm4 : (2 * Real.pi)⁻¹ * (c₃ * ((1 + τ N) * (M N : ℝ) * Real.pi)) ≤ ε / 4 := by
      have heq4 : (2 * Real.pi)⁻¹ * (c₃ * ((1 + τ N) * (M N : ℝ) * Real.pi)) =
          (32 * Real.exp ξ) * ((1 + τ N) * ((N : ℝ) / (M N : ℝ))) := by
        dsimp only [c₃]; field_simp [hMN_pos.ne', Real.pi_pos.ne']; ring
      rw [heq4]
      calc (32 * Real.exp ξ) * ((1 + τ N) * ((N : ℝ) / (M N : ℝ)))
          ≤ (32 * Real.exp ξ) * (ε / (128 * Real.exp ξ)) := by gcongr
        _ = ε / 4 := by field_simp [(Real.exp_pos ξ).ne']; ring
    calc ∫ w : ℝ, ‖𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)) w -
          𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w‖
        ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ, (e1 u + e2 u + e3 u + e4 u) := hint_w
      _ = (2 * Real.pi)⁻¹ * (2 * K * η N) + (2 * Real.pi)⁻¹ * (2 * c₁ * K⁻¹) +
            (2 * Real.pi)⁻¹ * (2 * c₂ * Real.log ((M N : ℝ) / K)) +
            (2 * Real.pi)⁻¹ * (c₃ * ((1 + τ N) * (M N : ℝ) * Real.pi)) := by
          rw [he_eval]; ring
      _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 :=
          add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
      _ = ε := by ring
  refine ⟨(hbound_for 1 one_pos).mono fun _ h ↦ h.1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (hbound_for (ε / 2) (half_pos hε)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (hN₀ N hN).2.trans_lt (half_lt_self hε)

private lemma tendsto_uniform_mul_speedUnlimitedDensity {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      |t * speedUnlimitedDensity (τ N) N (M N) t - t * expLimitUnscaled ξ t| ≤ ε := by
  intro τ ε hε
  obtain ⟨hτ_lim, _, _⟩ := tendsto_tau_critical hM hb hlog ξ
  have hτ_inf : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  obtain ⟨hf_int, hL1⟩ := tendsto_integral_norm_fourier_mul_sub hM hb hlog ξ
  have hg_int := integrable_fourier_mul_expLimitUnscaled ξ
  have hg_inv := Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp (continuous_mul_expLimitUnscaled ξ))
    (Complex.ofRealCLM.integrable_comp (integrable_mul_expLimitUnscaled ξ)) hg_int
  filter_upwards [eventually_ge_atTop 2, hτ_lim.eventually (Ioi_mem_nhds hτ_inf), hf_int,
    hL1.eventually (Iic_mem_nhds hε)] with N hN2 hτN hfi hL1_le t
  have hN1 : 1 ≤ N := by omega
  have h_mul_cont : Continuous (fun s : ℝ ↦ s * speedUnlimitedDensity (τ N) N (M N) s) :=
    continuous_id.mul (continuous_speedUnlimitedDensity hτN hN2 (M N))
  have hf_inv := Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp h_mul_cont)
    (Complex.ofRealCLM.integrable_comp (integrable_mul_speedUnlimitedDensity hτN hN1 (M N))) hfi
  calc |t * speedUnlimitedDensity (τ N) N (M N) t - t * expLimitUnscaled ξ t|
      = ‖((t * speedUnlimitedDensity (τ N) N (M N) t - t * expLimitUnscaled ξ t : ℝ) : ℂ)‖ :=
          (Complex.norm_real _).symm
    _ = ‖((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ) -
          ((t * expLimitUnscaled ξ t : ℝ) : ℂ)‖ := by push_cast; rfl
    _ = ‖𝓕⁻ (𝓕 (fun s : ℝ ↦ ((s * speedUnlimitedDensity (τ N) N (M N) s : ℝ) : ℂ))) t -
          𝓕⁻ (𝓕 (fun s : ℝ ↦ ((s * expLimitUnscaled ξ s : ℝ) : ℂ))) t‖ := by
          have hf_inv_t : 𝓕⁻ (𝓕 (fun s : ℝ ↦
              ((s * speedUnlimitedDensity (τ N) N (M N) s : ℝ) : ℂ))) t =
              ((t * speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ) := congr_fun hf_inv t
          have hg_inv_t : 𝓕⁻ (𝓕 (fun s : ℝ ↦ ((s * expLimitUnscaled ξ s : ℝ) : ℂ))) t =
              ((t * expLimitUnscaled ξ t : ℝ) : ℂ) := congr_fun hg_inv t
          rw [hf_inv_t, hg_inv_t]
    _ ≤ ∫ w : ℝ, ‖𝓕 (fun s : ℝ ↦ ((s * speedUnlimitedDensity (τ N) N (M N) s : ℝ) : ℂ)) w -
          𝓕 (fun s : ℝ ↦ ((s * expLimitUnscaled ξ s : ℝ) : ℂ)) w‖ :=
          norm_fourierInv_sub_le hfi hg_int t
    _ ≤ ε := hL1_le

private lemma tendsto_uniform_speedUnlimitedDensity_on_ge {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, δ ≤ |t| →
      |speedUnlimitedDensity (τ N) N (M N) t - expLimitUnscaled ξ t| ≤ ε := by
  intro τ ε hε
  filter_upwards [tendsto_uniform_mul_speedUnlimitedDensity hM hb hlog ξ (δ * ε)
    (mul_pos hδ hε)] with N hN t ht
  have hmul : |t| * |speedUnlimitedDensity (τ N) N (M N) t - expLimitUnscaled ξ t| ≤ δ * ε := by
    rw [← abs_mul]
    simpa [mul_sub] using hN t
  calc |speedUnlimitedDensity (τ N) N (M N) t - expLimitUnscaled ξ t|
      ≤ (|t| * |speedUnlimitedDensity (τ N) N (M N) t - expLimitUnscaled ξ t|) / δ := by
          rw [le_div_iff₀ hδ, mul_comm]
          exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ ≤ (δ * ε) / δ := div_le_div_of_nonneg_right hmul hδ.le
    _ = ε := by field_simp [hδ.ne']

/-! ### Section 2: Finite-`M` truncation limit and pointwise a.e. theorems -/

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
    intro x y hx hxy
    have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
      linarith [Real.add_one_le_exp (-(y - x))]
    have hx1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    calc Real.exp (-x) - Real.exp (-y)
        = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-x) * (y - x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-x)).le
      _ ≤ 1 * (y - x) := by gcongr
      _ = y - x := one_mul _
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h_le ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h_le hb hba

private lemma tendsto_integral_speedUnlimitedDensity_sub {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ)
    {t : ℝ} (ht : t ≠ 1) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun N : ℕ ↦ ∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y)
        ∂(detachmentScaledSumMeasure (τ N) N (M N)))
      atTop (𝓝 (Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1))) := by
  intro τ
  obtain ⟨hτ_lim, hpow_lim, hq_lim⟩ := tendsto_tau_critical hM hb hlog ξ
  obtain ⟨C, hC_pos, hU_bd⟩ := speedUnlimitedDensity_le_linear_eventually hM hb hlog ξ
  have hτ_inf : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  have hN2M := tendsto_nat_pow_div_of_log_div_tendsto hb hlog 2
  have hN1M := tendsto_nat_pow_div_of_log_div_tendsto hb hlog 1
  have htail_lim : ∀ {δ : ℝ} (hδ : 0 < δ) {C' : ℝ} (hC' : 0 ≤ C'),
      Tendsto (fun N : ℕ ↦ (C' * (N : ℝ) + C') *
        (detachmentScaledSumMeasure (τ N) N (M N)).real {y : ℝ | δ ≤ |y - 1|})
        atTop (𝓝 0) := by
    intro δ hδ C' hC'
    have h1 : Tendsto (fun N : ℕ ↦
        (4 * C' / δ ^ 2) *
          (((M N : ℝ) * singleTrialProb (τ N) N) * ((N : ℝ) ^ 2 / (M N : ℝ))))
        atTop (𝓝 0) := by
      simpa using (hq_lim.mul hN2M).const_mul (4 * C' / δ ^ 2)
    have h2 : Tendsto (fun N : ℕ ↦
        (4 * C' / δ ^ 2) * ((N : ℝ) ^ 1 / (M N : ℝ))) atTop (𝓝 0) := by
      simpa using hN1M.const_mul (4 * C' / δ ^ 2)
    have hcomb : Tendsto (fun N : ℕ ↦
        (4 * C' / δ ^ 2) *
          (((M N : ℝ) * singleTrialProb (τ N) N) * ((N : ℝ) ^ 2 / (M N : ℝ))) +
        (4 * C' / δ ^ 2) * ((N : ℝ) ^ 1 / (M N : ℝ))) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hcomb
    · exact mul_nonneg (by positivity) measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1, hτ_lim.eventually (Ioi_mem_nhds hτ_inf),
        hM.eventually_ge_atTop 1] with N hN1 hτN hM1
      have hMN1 : 1 ≤ M N := by exact_mod_cast hM1
      have hMN_pos : (0 : ℝ) < (M N : ℝ) := by positivity
      have hN_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have htail := detachmentScaledSumMeasure_real_abs_sub_one_ge_le hτN N hMN1 hδ
      have hp_nn : 0 ≤ singleTrialProb (τ N) N := (singleTrialProb_pos hτN N).le
      have hC_le : C' * (N : ℝ) + C' ≤ 2 * C' * (N : ℝ) := by nlinarith
      calc (C' * (N : ℝ) + C') *
            (detachmentScaledSumMeasure (τ N) N (M N)).real {y : ℝ | δ ≤ |y - 1|}
          ≤ (2 * C' * (N : ℝ)) *
              ((2 * (N : ℝ) * singleTrialProb (τ N) N + 2 / (M N : ℝ)) / δ ^ 2) :=
            mul_le_mul hC_le htail measureReal_nonneg (by positivity)
        _ = (4 * C' / δ ^ 2) *
              (((M N : ℝ) * singleTrialProb (τ N) N) * ((N : ℝ) ^ 2 / (M N : ℝ))) +
            (4 * C' / δ ^ 2) * ((N : ℝ) ^ 1 / (M N : ℝ)) := by
            rw [pow_one]; field_simp [hMN_pos.ne', hδ.ne']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ₁ : ℝ := |t - 1| / 2
  have hδ₁ : 0 < δ₁ := half_pos (abs_pos.mpr (sub_ne_zero.mpr ht))
  let δ : ℝ := min δ₁ (ε / (4 * (Real.exp ξ) ^ 2 + 1))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (4 * (Real.exp ξ) ^ 2 + 1) := min_le_right _ _
  let C' : ℝ := max C (Real.exp ξ)
  have hC' : 0 < C' := lt_of_lt_of_le hC_pos (le_max_left _ _)
  have hC_le_C' : C ≤ C' := le_max_left _ _
  have hexp_le_C' : |expLimitUnscaled ξ (t - 1)| ≤ C' := by
    refine le_trans ?_ (le_max_right C (Real.exp ξ))
    by_cases ht1 : 0 < t - 1
    · simp only [expLimitUnscaled_def, ht1, ↓reduceIte]
      have hnn : 0 ≤ Real.exp ξ * Real.exp (-(Real.exp ξ * (t - 1))) := by positivity
      have h1 : Real.exp (-(Real.exp ξ * (t - 1))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.exp_pos ξ).le ht1.le))
      rw [abs_of_nonneg hnn]
      simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_pos ξ).le
    · simp only [expLimitUnscaled_def, ht1, ↓reduceIte, abs_zero]
      exact (Real.exp_pos ξ).le
  have hunif := tendsto_uniform_speedUnlimitedDensity_on_ge hM hb hlog ξ hδ (ε / 4) (by positivity)
  have htail := htail_lim hδ hC'.le
  have hmean : Tendsto (fun N : ℕ ↦
      (1 - singleTrialProb (τ N) N) ^ M N * expLimitUnscaled ξ (t - 1))
      atTop (𝓝 (Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1))) :=
    hpow_lim.mul_const (expLimitUnscaled ξ (t - 1))
  rcases Filter.eventually_atTop.mp (hτ_lim.eventually (Ioi_mem_nhds hτ_inf)) with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.mp (hM.eventually_ge_atTop 1) with ⟨N₂, hN₂⟩
  rcases Filter.eventually_atTop.mp hU_bd with ⟨N₃, hN₃⟩
  rcases Filter.eventually_atTop.mp hunif with ⟨N₄, hN₄⟩
  rcases Filter.eventually_atTop.mp
    (htail.eventually (Iic_mem_nhds (by positivity : 0 < ε / 4))) with ⟨N₅, hN₅⟩
  rcases Filter.eventually_atTop.mp
    (hmean.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))) with ⟨N₆, hN₆⟩
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 2), fun N hN ↦ ?_⟩
  have hτN : 0 < τ N := hN₁ N (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hN)
  have hMN_ge1 : (1 : ℝ) ≤ (M N : ℝ) := hN₂ N (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) (le_max_left _ _)) hN)
  have hU_N : ∀ s : ℝ, speedUnlimitedDensity (τ N) N (M N) s ≤ C * (N : ℝ) :=
    hN₃ N (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_left _ _)) hN)
  have hunif_N : ∀ s : ℝ, δ ≤ |s| →
      |speedUnlimitedDensity (τ N) N (M N) s - expLimitUnscaled ξ s| ≤ ε / 4 :=
    hN₄ N (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_left _ _)) hN)
  have htail_N : (C' * (N : ℝ) + C') *
      (detachmentScaledSumMeasure (τ N) N (M N)).real {y : ℝ | δ ≤ |y - 1|} ≤ ε / 4 :=
    hN₅ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _) |>.trans hN)
  have hmean_N : dist ((1 - singleTrialProb (τ N) N) ^ M N * expLimitUnscaled ξ (t - 1))
      (Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1)) < ε / 4 :=
    hN₆ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _) |>.trans hN)
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  let SN : Measure ℝ := detachmentScaledSumMeasure (τ N) N (M N)
  have : IsFiniteMeasure SN := isFiniteMeasure_detachmentScaledSumMeasure hτN N (M N)
  have hSN_real : SN.real Set.univ = (1 - singleTrialProb (τ N) N) ^ M N :=
    detachmentScaledSumMeasure_real_univ hτN N (M N)
  have hSN_le1 : SN.real Set.univ ≤ 1 := by
    rw [hSN_real]
    exact pow_le_one₀ (by linarith [singleTrialProb_le_one hτN.le N])
      (by linarith [singleTrialProb_pos hτN N])
  let E : Set ℝ := {y : ℝ | δ ≤ |y - 1|}
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
  have hpt : ∀ y : ℝ,
      |speedUnlimitedDensity (τ N) N (M N) (t - y) - expLimitUnscaled ξ (t - 1)| ≤
        ε / 2 + E.indicator (fun _ ↦ C' * (N : ℝ) + C') y := fun y ↦ by
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
      have hU_abs : |speedUnlimitedDensity (τ N) N (M N) (t - y)| ≤ C' * (N : ℝ) := by
        rw [abs_of_nonneg (speedUnlimitedDensity_nonneg hτN.le N (M N) _)]
        exact (hU_N (t - y)).trans (mul_le_mul_of_nonneg_right hC_le_C' (Nat.cast_nonneg N))
      calc |speedUnlimitedDensity (τ N) N (M N) (t - y) - expLimitUnscaled ξ (t - 1)|
          ≤ |speedUnlimitedDensity (τ N) N (M N) (t - y)| + |expLimitUnscaled ξ (t - 1)| :=
            abs_sub _ _
        _ ≤ C' * (N : ℝ) + C' := add_le_add hU_abs hexp_le_C'
        _ ≤ ε / 2 + (C' * (N : ℝ) + C') := le_add_of_nonneg_left (by positivity)
    · have hy_lt : |y - 1| < δ := not_le.mp hy
      rw [Set.indicator_of_notMem hy, add_zero]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hδ₁_eq : δ₁ = (1 - t) / 2 := by
          dsimp only [δ₁]; rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        have hty_neg : t - y < 0 := by
          have hy1 := (abs_lt.mp (hy_lt.trans_le hδ_le_δ₁)).1
          linarith
        have h1 : speedUnlimitedDensity (τ N) N (M N) (t - y) = 0 :=
          speedUnlimitedDensity_of_nonpos hτN.le N (M N) hty_neg.le
        have h2 : expLimitUnscaled ξ (t - 1) = 0 := by
          have htm1 : ¬ (0 < t - 1) := by linarith
          simp only [expLimitUnscaled_def, htm1, ↓reduceIte]
        rw [h1, h2, sub_zero, abs_zero]
        positivity
      · have hδ₁_eq : δ₁ = (t - 1) / 2 := by
          dsimp only [δ₁]; rw [abs_of_pos (sub_pos.mpr hgt)]
        have hty_ge : δ ≤ t - y := by
          have hy1 := (abs_lt.mp hy_lt).2
          linarith
        have hty_pos : 0 < t - y := hδ.trans_le hty_ge
        have ht1_pos : 0 < t - 1 := sub_pos.mpr hgt
        have hterm1 : |speedUnlimitedDensity (τ N) N (M N) (t - y) -
            expLimitUnscaled ξ (t - y)| ≤ ε / 4 :=
          hunif_N (t - y) (hty_ge.trans (le_abs_self _))
        have hterm2 : |expLimitUnscaled ξ (t - y) - expLimitUnscaled ξ (t - 1)| ≤ ε / 4 := by
          simp only [expLimitUnscaled_def, hty_pos, ht1_pos, ↓reduceIte]
          rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos ξ)]
          have hexp_lip := abs_exp_neg_sub_exp_neg_le
            (mul_nonneg (Real.exp_pos ξ).le hty_pos.le)
            (mul_nonneg (Real.exp_pos ξ).le ht1_pos.le)
          have hsub_eq : |Real.exp ξ * (t - y) - Real.exp ξ * (t - 1)| =
              Real.exp ξ * |y - 1| := by
            rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos ξ)]
            congr 1; rw [abs_sub_comm]; congr 1; ring
          calc Real.exp ξ * |Real.exp (-(Real.exp ξ * (t - y))) -
                  Real.exp (-(Real.exp ξ * (t - 1)))|
              ≤ Real.exp ξ * (Real.exp ξ * |y - 1|) := by gcongr; rwa [← hsub_eq]
            _ = (Real.exp ξ) ^ 2 * |y - 1| := by ring
            _ ≤ (Real.exp ξ) ^ 2 * δ := by gcongr
            _ ≤ (Real.exp ξ) ^ 2 * (ε / (4 * (Real.exp ξ) ^ 2 + 1)) := by gcongr
            _ = ((Real.exp ξ) ^ 2 / (4 * (Real.exp ξ) ^ 2 + 1)) * ε := by ring
            _ ≤ (1 / 4 : ℝ) * ε := by
                refine mul_le_mul_of_nonneg_right ?_ hε.le
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith [sq_nonneg (Real.exp ξ)]
            _ = ε / 4 := by ring
        calc |speedUnlimitedDensity (τ N) N (M N) (t - y) - expLimitUnscaled ξ (t - 1)|
            ≤ |speedUnlimitedDensity (τ N) N (M N) (t - y) - expLimitUnscaled ξ (t - y)| +
                |expLimitUnscaled ξ (t - y) - expLimitUnscaled ξ (t - 1)| :=
              abs_sub_le _ _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add hterm1 hterm2
          _ = ε / 2 := by ring
  have hf_int : Integrable (fun y : ℝ ↦ speedUnlimitedDensity (τ N) N (M N) (t - y)) SN := by
    refine (integrable_const (C * (N : ℝ))).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact ((continuous_speedUnlimitedDensity hτN hN2 (M N)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (speedUnlimitedDensity_nonneg hτN.le N (M N) _)]
      exact hU_N _
  have hg_int : Integrable (fun _ : ℝ ↦ expLimitUnscaled ξ (t - 1)) SN := integrable_const _
  have hdom_int : Integrable (fun y : ℝ ↦
      ε / 2 + E.indicator (fun _ ↦ C' * (N : ℝ) + C') y) SN :=
    (integrable_const (ε / 2)).add ((integrable_const _).indicator hE_meas)
  have hdiff_int : |∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y) ∂SN -
      SN.real Set.univ * expLimitUnscaled ξ (t - 1)| ≤ 3 * ε / 4 := by
    have hsub_int : ∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y) ∂SN -
        SN.real Set.univ * expLimitUnscaled ξ (t - 1) =
        ∫ y : ℝ, (speedUnlimitedDensity (τ N) N (M N) (t - y) -
          expLimitUnscaled ξ (t - 1)) ∂SN := by
      rw [integral_sub hf_int hg_int, integral_const, smul_eq_mul]
    have hdom_eval : ∫ y : ℝ, (ε / 2 + E.indicator (fun _ ↦ C' * (N : ℝ) + C') y) ∂SN =
        (ε / 2) * SN.real Set.univ + (C' * (N : ℝ) + C') * SN.real E := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas),
        integral_const, smul_eq_mul, mul_comm (SN.real Set.univ) (ε / 2),
        integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
        mul_comm (SN.real E) (C' * (N : ℝ) + C')]
    calc |∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y) ∂SN -
            SN.real Set.univ * expLimitUnscaled ξ (t - 1)|
        = ‖∫ y : ℝ, (speedUnlimitedDensity (τ N) N (M N) (t - y) -
            expLimitUnscaled ξ (t - 1)) ∂SN‖ := by
          rw [hsub_int, Real.norm_eq_abs]
      _ ≤ ∫ y : ℝ, ‖speedUnlimitedDensity (τ N) N (M N) (t - y) -
            expLimitUnscaled ξ (t - 1)‖ ∂SN := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (ε / 2 + E.indicator (fun _ ↦ C' * (N : ℝ) + C') y) ∂SN :=
          integral_mono (hf_int.sub hg_int).norm hdom_int fun y ↦ by
            simpa only [Real.norm_eq_abs] using hpt y
      _ = (ε / 2) * SN.real Set.univ + (C' * (N : ℝ) + C') * SN.real E := hdom_eval
      _ ≤ (ε / 2) * 1 + ε / 4 := by
          gcongr
      _ = 3 * ε / 4 := by ring
  rw [Real.dist_eq]
  rw [Real.dist_eq, ← hSN_real] at hmean_N
  calc |∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y) ∂SN -
          Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1)|
      ≤ |∫ y : ℝ, speedUnlimitedDensity (τ N) N (M N) (t - y) ∂SN -
            SN.real Set.univ * expLimitUnscaled ξ (t - 1)| +
          |SN.real Set.univ * expLimitUnscaled ξ (t - 1) -
            Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1)| := abs_sub_le _ _ _
    _ < 3 * ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hdiff_int hmean_N
    _ = ε := by ring

/-- Pointwise convergence of the critically rescaled response-time density
`speedScaledDensity (τ N) N (M N) t` (`F_N(t)`) to `speedLimitDensity ξ t` for every `t ≠ 1`
(`\label{thm:time}`, inner `N → ∞` limit for `F(t)`). -/
theorem tendsto_speedScaledDensity {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ)
    {t : ℝ} (ht : t ≠ 1) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun N : ℕ ↦ speedScaledDensity (τ N) N (M N) t) atTop (𝓝 (speedLimitDensity ξ t)) := by
  intro τ
  obtain ⟨hτ_lim, hpow_lim, _⟩ := tendsto_tau_critical hM hb hlog ξ
  have hτ_inf : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  rcases le_or_gt t 0 with ht0 | ht0
  · have hlim0 : speedLimitDensity ξ t = 0 :=
      speedLimitDensity_of_notMem fun h ↦ ht0.not_gt h.1
    rw [hlim0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hτ_lim.eventually (Ioi_mem_nhds hτ_inf)] with N hτN
    exact (speedScaledDensity_of_nonpos hτN.le N (M N) ht0).symm
  · have hpM_lim : Tendsto (fun N : ℕ ↦ multiTrialProb (τ N) N (M N)) atTop
        (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).sub hpow_lim |>.congr fun N ↦ ?_
      rw [multiTrialProb_def]
    have h1e_ne : 1 - Real.exp (-Real.exp ξ) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos ξ)))).ne'
    have hU_lim : Tendsto (fun N : ℕ ↦ speedUnlimitedDensity (τ N) N (M N) t) atTop
        (𝓝 (expLimitUnscaled ξ t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hunif := tendsto_uniform_speedUnlimitedDensity_on_ge hM hb hlog ξ ht0 (ε / 2)
        (half_pos hε)
      rw [Filter.eventually_atTop] at hunif
      rcases hunif with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN₀ N hN t (le_abs_self t)).trans_lt (half_lt_self hε)
    have hsub_lim := hU_lim.sub (tendsto_integral_speedUnlimitedDensity_sub hM hb hlog ξ ht)
    have hquot_lim := hsub_lim.div hpM_lim h1e_ne
    have hlim_eq : (expLimitUnscaled ξ t -
        Real.exp (-Real.exp ξ) * expLimitUnscaled ξ (t - 1)) /
        (1 - Real.exp (-Real.exp ξ)) = speedLimitDensity ξ t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have ht_mem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, hlt.le⟩
        have htm1 : ¬ (0 < t - 1) := by linarith
        rw [speedLimitDensity_of_mem ht_mem]
        simp only [expLimitUnscaled_def, ht0, htm1, ↓reduceIte, mul_zero, sub_zero]
        ring
      · have ht_not : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hgt.not_ge h.2
        have htm1 : 0 < t - 1 := sub_pos.mpr hgt
        rw [speedLimitDensity_of_notMem ht_not]
        simp only [expLimitUnscaled_def, ht0, htm1, ↓reduceIte]
        have hprod : Real.exp (-Real.exp ξ) *
            (Real.exp ξ * Real.exp (-(Real.exp ξ * (t - 1)))) =
            Real.exp ξ * Real.exp (-(Real.exp ξ * t)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
        rw [hprod, sub_self, zero_div]
    rw [hlim_eq] at hquot_lim
    refine hquot_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1,
      hτ_lim.eventually (Ioi_mem_nhds hτ_inf)] with N hN1 hM1 hτN
    have hMN1 : 1 ≤ M N := by exact_mod_cast hM1
    have hp_pos : 0 < multiTrialProb (τ N) N (M N) := by
      rw [multiTrialProb_def, sub_pos]
      exact pow_lt_one₀ (by linarith [singleTrialProb_le_one hτN.le N])
        (by linarith [singleTrialProb_pos hτN N]) (by omega)
    have heq := multiTrialProb_mul_speedScaledDensity_eq hτN hN1 hMN1 t
    dsimp only [τ] at hp_pos
    dsimp only [Pi.div_apply, τ]
    rw [← heq, mul_div_cancel_left₀ _ hp_pos.ne']

/-- Almost-everywhere convergence of the critically rescaled response-time density
`speedScaledDensity (τ N) N (M N) t` (`F_N(t)`) to `speedLimitDensity ξ t` on `[0, ∞)`
(`\label{thm:time}`, inner `N → ∞` limit a.e. `t ≥ 0`). -/
theorem ae_tendsto_speedScaledDensity {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Tendsto (fun N : ℕ ↦ speedScaledDensity (τ N) N (M N) t) atTop
        (𝓝 (speedLimitDensity ξ t)) := by
  intro τ
  exact (ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)).mono fun t ht ↦
    tendsto_speedScaledDensity hM hb hlog ξ ht

/-- Pointwise convergence of the exponentially rescaled response-time density
`speedExpScaledDensity (τ N) N (M N) ξ t` (`G_N(t)`) to `speedExpLimitDensity ξ t` for every
`t ≠ exp ξ` (`\label{thm:time}`, inner `N → ∞` limit for `G(t)`). -/
theorem tendsto_speedExpScaledDensity {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ)
    {t : ℝ} (ht : t ≠ Real.exp ξ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun N : ℕ ↦ speedExpScaledDensity (τ N) N (M N) ξ t) atTop
      (𝓝 (speedExpLimitDensity ξ t)) := by
  intro τ
  have hdiv_ne : t / Real.exp ξ ≠ 1 := by
    intro h1
    exact ht ((div_eq_one_iff_eq (Real.exp_pos ξ).ne').mp h1)
  have hlim := (tendsto_speedScaledDensity hM hb hlog ξ hdiv_ne).const_mul (Real.exp ξ)⁻¹
  have hrel : (fun N : ℕ ↦ speedExpScaledDensity (τ N) N (M N) ξ t) =
      fun N : ℕ ↦ (Real.exp ξ)⁻¹ * speedScaledDensity (τ N) N (M N) (t / Real.exp ξ) :=
    funext fun N ↦ speedExpScaledDensity_eq_inv_exp_mul_speedScaledDensity (τ N) N (M N) ξ t
  have hlim_eq : (Real.exp ξ)⁻¹ * speedLimitDensity ξ (t / Real.exp ξ) =
      speedExpLimitDensity ξ t := by
    have hmem : t / Real.exp ξ ∈ Set.Ioc (0 : ℝ) 1 ↔ t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ) := by
      simp only [Set.mem_Ioc, div_pos_iff_of_pos_right (Real.exp_pos ξ),
        div_le_one (Real.exp_pos ξ)]
    by_cases hm : t ∈ Set.Ioc (0 : ℝ) (Real.exp ξ)
    · rw [speedExpLimitDensity_of_mem hm, speedLimitDensity_of_mem (hmem.mpr hm)]
      have hexp : Real.exp ξ * (t / Real.exp ξ) = t := mul_div_cancel₀ t (Real.exp_pos ξ).ne'
      rw [hexp, div_eq_mul_inv, mul_assoc (Real.exp ξ), ← mul_assoc (Real.exp ξ)⁻¹,
        inv_mul_cancel₀ (Real.exp_pos ξ).ne', one_mul]
    · rw [speedExpLimitDensity_of_notMem hm,
        speedLimitDensity_of_notMem (mt hmem.mp hm), mul_zero]
  rw [hrel, ← hlim_eq]
  exact hlim

/-- Almost-everywhere convergence of the exponentially rescaled response-time density
`speedExpScaledDensity (τ N) N (M N) ξ t` (`G_N(t)`) to `speedExpLimitDensity ξ t` on `[0, ∞)`
(`\label{thm:time}`, inner `N → ∞` limit a.e. `t ≥ 0`). -/
theorem ae_tendsto_speedExpScaledDensity {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Tendsto (fun N : ℕ ↦ speedExpScaledDensity (τ N) N (M N) ξ t) atTop
        (𝓝 (speedExpLimitDensity ξ t)) := by
  intro τ
  exact (ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (Real.exp ξ))).mono fun t ht ↦
    tendsto_speedExpScaledDensity hM hb hlog ξ ht

/-- Iterated a.e. density limit (`\label{thm:time}`, part 1, `main.tex` line 1326): for
Lebesgue-a.e. `t ≥ 0`, every `ξ ∈ ℝ` admits `lim_{N → ∞} F_N(t) = speedLimitDensity ξ t`, and
`lim_{ξ → -∞} speedLimitDensity ξ t = χ_{[0,1]}(t)`. -/
theorem tendsto_speedScaledDensity_iterated {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      (∀ ξ : ℝ, Tendsto (fun N : ℕ ↦ speedScaledDensity (τ ξ N) N (M N) t) atTop
        (𝓝 (speedLimitDensity ξ t))) ∧
      Tendsto (fun ξ : ℝ ↦ speedLimitDensity ξ t) atBot
        (𝓝 (Set.indicator (Set.Icc 0 1) 1 t)) := by
  intro τ
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), t ≠ 0 :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)
  have hae1 : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), t ≠ 1 :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)
  filter_upwards [hae0, hae1, ae_restrict_mem measurableSet_Ici] with t ht0 ht1 ht_nonneg
  refine ⟨fun ξ ↦ tendsto_speedScaledDensity hM hb hlog ξ ht1, ?_⟩
  have hpos : 0 < t := lt_of_le_of_ne ht_nonneg ht0.symm
  have hind : Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) t =
      Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ) t := by
    by_cases h1 : t ≤ 1
    · have hioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos, h1⟩
      have hicc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_nonneg, h1⟩
      rw [Set.indicator_of_mem hioc, Set.indicator_of_mem hicc]
    · have hioc : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ h1 h.2
      have hicc : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ h1 h.2
      rw [Set.indicator_of_notMem hioc, Set.indicator_of_notMem hicc]
  rw [← hind]
  exact tendsto_speedLimitDensity_atBot t

/-- Iterated a.e. density limit (`\label{thm:time}`, part 2, `main.tex` line 1330): for
Lebesgue-a.e. `t ≥ 0` (every `t > 0`), eventually as `ξ → +∞` the inner limit
`lim_{N → ∞} G_N(t) = speedExpLimitDensity ξ t` holds, and
`lim_{ξ → +∞} speedExpLimitDensity ξ t = exp (-t)`. -/
theorem tendsto_speedExpScaledDensity_iterated {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      (∀ᶠ ξ : ℝ in atTop,
        Tendsto (fun N : ℕ ↦ speedExpScaledDensity (τ ξ N) N (M N) ξ t) atTop
          (𝓝 (speedExpLimitDensity ξ t))) ∧
      Tendsto (fun ξ : ℝ ↦ speedExpLimitDensity ξ t) atTop (𝓝 (Real.exp (-t))) := by
  intro τ
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), t ≠ 0 :=
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)
  filter_upwards [hae0, ae_restrict_mem measurableSet_Ici] with t ht0 ht_nonneg
  have hpos : 0 < t := lt_of_le_of_ne ht_nonneg ht0.symm
  refine ⟨?_, tendsto_speedExpLimitDensity_atTop.1 t hpos⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop t] with ξ hξt
  exact tendsto_speedExpScaledDensity hM hb hlog ξ hξt.ne

/-- Iterated `Filter.limUnder` limit (`\label{thm:time}`, part 1, `main.tex` line 1326): for every
`ℓ ∈ (0, 1)`, `Filter.limUnder Filter.atTop (fun N ↦ F_N(ℓ)) → 1` as `ξ → -∞`. -/
theorem tendsto_limUnder_speedScaledDensity_atBot {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun ξ : ℝ ↦ Filter.limUnder Filter.atTop
      (fun N : ℕ ↦ speedScaledDensity (τ ξ N) N (M N) ℓ)) Filter.atBot (𝓝 1) := by
  intro τ
  have hlim : ∀ ξ : ℝ,
      Filter.limUnder Filter.atTop (fun N : ℕ ↦ speedScaledDensity (τ ξ N) N (M N) ℓ) =
        speedLimitDensity ξ ℓ := fun ξ ↦
    (tendsto_speedScaledDensity hM hb hlog ξ hℓ1.ne).limUnder_eq
  simp_rw [hlim]
  have hmem : ℓ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hℓ0, hℓ1.le⟩
  simpa [Set.indicator_of_mem hmem] using tendsto_speedLimitDensity_atBot ℓ

/-- Iterated `Filter.limUnder` limit (`\label{thm:time}`, part 2, `main.tex` line 1330): for every
`ℓ > 0`, `Filter.limUnder Filter.atTop (fun N ↦ G_N(ℓ)) → exp (-ℓ)` as `ξ → +∞`. -/
theorem tendsto_limUnder_speedExpScaledDensity_atTop {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto (fun ξ : ℝ ↦ Filter.limUnder Filter.atTop
      (fun N : ℕ ↦ speedExpScaledDensity (τ ξ N) N (M N) ξ ℓ))
      Filter.atTop (𝓝 (Real.exp (-ℓ))) := by
  intro τ
  refine (tendsto_speedExpLimitDensity_atTop.1 ℓ hℓ).congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop ℓ] with ξ hξℓ
  exact (tendsto_speedExpScaledDensity hM hb hlog ξ hξℓ.ne).limUnder_eq.symm

/-- Almost-everywhere iterated `Filter.limUnder` limit (`\label{thm:time}`, part 1, `main.tex`
line 1326), deduced directly from `tendsto_speedScaledDensity_iterated`: for Lebesgue-a.e.
`t ≥ 0`, `Filter.limUnder Filter.atTop (fun N ↦ F_N(t)) → χ_{[0,1]}(t)` as `ξ → -∞`. -/
theorem ae_tendsto_limUnder_speedScaledDensity_atBot {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Tendsto (fun ξ : ℝ ↦ Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ speedScaledDensity (τ ξ N) N (M N) t))
        Filter.atBot (𝓝 (Set.indicator (Set.Icc 0 1) 1 t)) := by
  intro τ
  filter_upwards [tendsto_speedScaledDensity_iterated hM hb hlog] with t ⟨hinner, houter⟩
  exact houter.congr fun ξ ↦ (hinner ξ).limUnder_eq.symm

/-- Almost-everywhere iterated `Filter.limUnder` limit (`\label{thm:time}`, part 2, `main.tex`
line 1330), deduced directly from `tendsto_speedExpScaledDensity_iterated`: for Lebesgue-a.e.
`t ≥ 0`, `Filter.limUnder Filter.atTop (fun N ↦ G_N(t)) → exp (-t)` as `ξ → +∞`. -/
theorem ae_tendsto_limUnder_speedExpScaledDensity_atTop {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    let τ := fun ξ N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Tendsto (fun ξ : ℝ ↦ Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ speedExpScaledDensity (τ ξ N) N (M N) ξ t))
        Filter.atTop (𝓝 (Real.exp (-t))) := by
  intro τ
  filter_upwards [tendsto_speedExpScaledDensity_iterated hM hb hlog] with t ⟨hinner, houter⟩
  refine houter.congr' ?_
  filter_upwards [hinner] with ξ hξ
  exact hξ.limUnder_eq.symm

/-- Unconditional non-vacuity witness for `\label{thm:time}`: `M N = 2 ^ N`, `b = log 2`,
`ξ = 0`, `ℓ = 1 / 2` satisfy all joint hypotheses and conclusions of
`tendsto_speedScaledDensity`, `tendsto_speedExpScaledDensity`,
`tendsto_limUnder_speedScaledDensity_atBot`, and
`tendsto_limUnder_speedExpScaledDensity_atTop`. -/
theorem exists_speedDensity_witness :
    ∃ (M : ℕ → ℕ) (b ξ ℓ : ℝ),
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      0 < b ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      0 < ℓ ∧
      ℓ < 1 ∧
      ℓ ≠ 1 ∧
      ℓ ≠ Real.exp ξ ∧
      (let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      Tendsto (fun N : ℕ ↦ speedScaledDensity (τ N) N (M N) ℓ) atTop
        (𝓝 (speedLimitDensity ξ ℓ))) ∧
      (let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
      Tendsto (fun N : ℕ ↦ speedExpScaledDensity (τ N) N (M N) ξ ℓ) atTop
        (𝓝 (speedExpLimitDensity ξ ℓ))) ∧
      (let τ := fun ξ' N ↦ criticalTime (M N) N * (1 + ξ' * (1 + criticalTime (M N) N) / N)
      Tendsto (fun ξ' : ℝ ↦ Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ speedScaledDensity (τ ξ' N) N (M N) ℓ)) Filter.atBot (𝓝 1)) ∧
      (let τ := fun ξ' N ↦ criticalTime (M N) N * (1 + ξ' * (1 + criticalTime (M N) N) / N)
      Tendsto (fun ξ' : ℝ ↦ Filter.limUnder Filter.atTop
        (fun N : ℕ ↦ speedExpScaledDensity (τ ξ' N) N (M N) ξ' ℓ)) Filter.atTop
        (𝓝 (Real.exp (-ℓ)))) := by
  let M : ℕ → ℕ := fun N ↦ 2 ^ N
  let b : ℝ := Real.log 2
  let ξ : ℝ := 0
  let ℓ : ℝ := 1 / 2
  have hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
    simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hb : 0 < b := Real.log_pos one_lt_two
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [M, b]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hN']
  have hℓ0 : 0 < ℓ := by norm_num [ℓ]
  have hℓ1 : ℓ < 1 := by norm_num [ℓ]
  have hℓ_ne1 : ℓ ≠ 1 := hℓ1.ne
  have hℓ_ne_exp : ℓ ≠ Real.exp ξ := by norm_num [ℓ, ξ]
  exact ⟨M, b, ξ, ℓ, hM, hb, hlog, hℓ0, hℓ1, hℓ_ne1, hℓ_ne_exp,
    tendsto_speedScaledDensity hM hb hlog ξ hℓ_ne1,
    tendsto_speedExpScaledDensity hM hb hlog ξ hℓ_ne_exp,
    tendsto_limUnder_speedScaledDensity_atBot hM hb hlog hℓ0 hℓ1,
    tendsto_limUnder_speedExpScaledDensity_atTop hM hb hlog hℓ0⟩

end Papers.arxiv_2405_10580
