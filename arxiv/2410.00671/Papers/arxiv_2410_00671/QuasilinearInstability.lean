module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00671.QuasilinearStability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instability of Quasilinear 2×2 Balance Laws with Exponential Lyapunov Weights

This module formalizes Theorem 2 from Section 8 of Martin Gugat,
*New Lyapunov functions for systems with source terms* (`arXiv:2410.00671`), together with an
intended-domain growing solution witness and a classical counterexample showing that the upper
characteristic speed bound $d$ (rather than the lower bound $c$) is required in `\eqref{2602a}`
and `\eqref{2602cordnung}`.

## Main declarations

- `Papers.arxiv_2410_00671.HyperbolicBalance.hasDerivWithinAt_quasilinearExpLyapunov_nonneg`:
  differential inequality $\mathcal{E}'(t) \ge 0$ under `\eqref{2602a}` (with upper speed bound
  $d$, $N - \varepsilon_0 > d\psi$) and `\eqref{suffsmallgainin}` with $\upsilon = 1$.
- `Papers.arxiv_2410_00671.HyperbolicBalance.quasilinear_instability_of_expWeights`:
  monotonicity ($\mathcal{E}$ does not decrease on $[0, T]$) under `\eqref{2602a}` (with upper
  speed bound $d$) and `\eqref{suffsmallgainin}` with $\upsilon = 1$.
- `Papers.arxiv_2410_00671.HyperbolicBalance.quasilinear_instability_of_eta`:
  sufficiency of `\eqref{2602cordnung}` (with upper speed bound $d$:
  $(N - \varepsilon_0)L > \eta d$ and $k_\iota^2 \ge \frac{d}{c}e^{-\eta}$) for non-decreasing
  $\mathcal{E}$ on $[0, T]$.
- `Papers.arxiv_2410_00671.HyperbolicBalance.quasilinear_instability_of_large_length`:
  existence of $L_0 > 0$ such that for all $L > L_0$ and all $k_0, k_L \ne 0$, the Lyapunov
  functional does not decrease on $[0, T]$.
- `Papers.arxiv_2410_00671.HyperbolicBalance.quasilinear_instability_witness_nonvacuous`:
  concrete growing smooth solution witness satisfying all hypotheses of Theorem 2.
- `HyperbolicBalance.quasilinear_instability_counterexample_with_lower_speed`:
  concrete classical solution showing that using the lower speed bound $c$ instead of $d$ in
  `\eqref{2602a}` and `\eqref{2602cordnung}` fails when $c < d$.
- `HyperbolicBalance.quasilinear_instability_lower_speed_false`:
  formal disproof negating the universal implication of Theorem 2
  under the unadjusted lower-speed inequalities `\eqref{2602a}` and `\eqref{2602cordnung}`.

## Source correspondence

- `main.tex`, Section 8:
  - `\eqref{2602a}`, `\eqref{suffsmallgainin}`, `\eqref{2602cordnung}`, Theorem 2:
    `HyperbolicBalance.quasilinear_instability_of_expWeights`,
    `HyperbolicBalance.quasilinear_instability_of_eta`,
    `HyperbolicBalance.quasilinear_instability_of_large_length`,
    `HyperbolicBalance.quasilinear_instability_counterexample_with_lower_speed`,
    `HyperbolicBalance.quasilinear_instability_lower_speed_false`.

## Formalization Notes

In `main.tex`, Section 8 (`\eqref{2602a}`, `\eqref{2602cordnung}`,
and Theorem 2 `\label{proposition2223in}`), the energy lower bound writes the lower speed bound $c$
rather than the upper speed bound $d$ from `\eqref{aprioribound1lemma}` when bounding
$-\psi \lambda_+(\delta) \ge -\psi d$ and $-\psi |\lambda_-(\delta)| \ge -\psi d$. When $c < d$,
the unadjusted inequality `(N - ε₀) L > η c` permits exponentially decaying solutions (see
`quasilinear_instability_counterexample_with_lower_speed` and
`quasilinear_instability_lower_speed_false`); replacing $c$ by $d$ in `\eqref{2602a}`
and `\eqref{2602cordnung}` restores the conclusion of Theorem 2.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

section Instability

private lemma quasilinear_instab_bc0
    {L T : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ} {k₀ : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d ψ : ℝ}
    (hL : 0 < L)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hk0 : (d / c) *
      (Real.hyperbolicWeightPlus 1 ψ (L / 2) / Real.hyperbolicWeightMinus 1 ψ (L / 2)) ≤ k₀ ^ 2)
    (hhPlusHalf : 0 < Real.hyperbolicWeightPlus 1 ψ (L / 2))
    (hhMinusHalf : 0 < Real.hyperbolicWeightMinus 1 ψ (L / 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ Real.hyperbolicWeightPlus 1 ψ (0 - L / 2) *
        lamPlus (δPlus t 0) (δMinus t 0) * k₀ ^ 2 * (δMinus t 0) ^ 2 +
      Real.hyperbolicWeightMinus 1 ψ (0 - L / 2) *
        lamMinus (δPlus t 0) (δMinus t 0) * (δMinus t 0) ^ 2 := by
  have hc : 0 < c := hspd.pos_c
  have hfac :
      Real.hyperbolicWeightPlus 1 ψ (0 - L / 2) *
          lamPlus (δPlus t 0) (δMinus t 0) * k₀ ^ 2 * (δMinus t 0) ^ 2 +
        Real.hyperbolicWeightMinus 1 ψ (0 - L / 2) *
          lamMinus (δPlus t 0) (δMinus t 0) * (δMinus t 0) ^ 2 =
      (k₀ ^ 2 * Real.hyperbolicWeightPlus 1 ψ (0 - L / 2) *
          lamPlus (δPlus t 0) (δMinus t 0) +
        Real.hyperbolicWeightMinus 1 ψ (0 - L / 2) *
          lamMinus (δPlus t 0) (δMinus t 0)) * (δMinus t 0) ^ 2 := by ring
  rw [hfac]
  refine mul_nonneg ?_ (sq_nonneg _)
  have h0L : (0 : ℝ) - L / 2 = -(L / 2) := by ring
  rw [h0L, ← Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg,
    Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg 1 ψ (-(L / 2)), neg_neg]
  have hlam0_ge : c ≤ lamPlus (δPlus t 0) (δMinus t 0) :=
    (hspd.lamPlus_bounds ht ⟨le_rfl, hL.le⟩).1
  have hlam0m_ge : -d ≤ lamMinus (δPlus t 0) (δMinus t 0) :=
    (hspd.lamMinus_bounds ht ⟨le_rfl, hL.le⟩).1
  have hstep1 : (d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2) ≤
      k₀ ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) := by
    calc (d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2)
        = ((d / c) * (Real.hyperbolicWeightPlus 1 ψ (L / 2) /
            Real.hyperbolicWeightMinus 1 ψ (L / 2))) *
            Real.hyperbolicWeightMinus 1 ψ (L / 2) := by
          field_simp [hhMinusHalf.ne']
      _ ≤ k₀ ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) :=
          mul_le_mul_of_nonneg_right hk0 hhMinusHalf.le
  have hstep2 : d * Real.hyperbolicWeightPlus 1 ψ (L / 2) ≤
      k₀ ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) * lamPlus (δPlus t 0) (δMinus t 0) := by
    calc d * Real.hyperbolicWeightPlus 1 ψ (L / 2)
        = ((d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2)) * c := by
          field_simp [hc.ne']
      _ ≤ (k₀ ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2)) * c :=
          mul_le_mul_of_nonneg_right hstep1 hc.le
      _ ≤ (k₀ ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2)) *
            lamPlus (δPlus t 0) (δMinus t 0) :=
          mul_le_mul_of_nonneg_left hlam0_ge (mul_nonneg (sq_nonneg _) hhMinusHalf.le)
  have hstep3 : -d * Real.hyperbolicWeightPlus 1 ψ (L / 2) ≤
      Real.hyperbolicWeightPlus 1 ψ (L / 2) * lamMinus (δPlus t 0) (δMinus t 0) := by
    nlinarith
  linarith

private lemma quasilinear_instab_bcL
    {L T : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ} {kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d ψ : ℝ}
    (hL : 0 < L)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hkL : (d / c) *
      (Real.hyperbolicWeightPlus 1 ψ (L / 2) / Real.hyperbolicWeightMinus 1 ψ (L / 2)) ≤ kL ^ 2)
    (hhPlusHalf : 0 < Real.hyperbolicWeightPlus 1 ψ (L / 2))
    (hhMinusHalf : 0 < Real.hyperbolicWeightMinus 1 ψ (L / 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ -Real.hyperbolicWeightPlus 1 ψ (L - L / 2) * lamPlus (δPlus t L) (δMinus t L) *
      (δPlus t L) ^ 2 -
      Real.hyperbolicWeightMinus 1 ψ (L - L / 2) * lamMinus (δPlus t L) (δMinus t L) *
        kL ^ 2 * (δPlus t L) ^ 2 := by
  have hc : 0 < c := hspd.pos_c
  have hLL : L - L / 2 = L / 2 := by ring
  rw [hLL]
  have hfac :
      -Real.hyperbolicWeightPlus 1 ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) * (δPlus t L) ^ 2 -
        Real.hyperbolicWeightMinus 1 ψ (L / 2) * lamMinus (δPlus t L) (δMinus t L) *
          kL ^ 2 * (δPlus t L) ^ 2 =
      (-(Real.hyperbolicWeightPlus 1 ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) +
          kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) * lamMinus (δPlus t L) (δMinus t L))) *
        (δPlus t L) ^ 2 := by ring
  rw [hfac]
  refine mul_nonneg (neg_nonneg.mpr ?_) (sq_nonneg _)
  have hlamL_le : lamPlus (δPlus t L) (δMinus t L) ≤ d :=
    (hspd.lamPlus_bounds ht ⟨hL.le, le_rfl⟩).2
  have hlamLm_le : lamMinus (δPlus t L) (δMinus t L) ≤ -c :=
    (hspd.lamMinus_bounds ht ⟨hL.le, le_rfl⟩).2
  have hstep1 : (d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2) ≤
      kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) := by
    calc (d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2)
        = ((d / c) * (Real.hyperbolicWeightPlus 1 ψ (L / 2) /
            Real.hyperbolicWeightMinus 1 ψ (L / 2))) *
            Real.hyperbolicWeightMinus 1 ψ (L / 2) := by
          field_simp [hhMinusHalf.ne']
      _ ≤ kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) :=
          mul_le_mul_of_nonneg_right hkL hhMinusHalf.le
  have hstep2 : d * Real.hyperbolicWeightPlus 1 ψ (L / 2) ≤
      kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) * c := by
    calc d * Real.hyperbolicWeightPlus 1 ψ (L / 2)
        = ((d / c) * Real.hyperbolicWeightPlus 1 ψ (L / 2)) * c := by
          field_simp [hc.ne']
      _ ≤ (kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2)) * c :=
          mul_le_mul_of_nonneg_right hstep1 hc.le
  have hstep3 : kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) *
      lamMinus (δPlus t L) (δMinus t L) ≤
      kL ^ 2 * Real.hyperbolicWeightMinus 1 ψ (L / 2) * (-c) :=
    mul_le_mul_of_nonneg_left hlamLm_le (mul_nonneg (sq_nonneg _) hhMinusHalf.le)
  have hstep4 : Real.hyperbolicWeightPlus 1 ψ (L / 2) * lamPlus (δPlus t L) (δMinus t L) ≤
      Real.hyperbolicWeightPlus 1 ψ (L / 2) * d :=
    mul_le_mul_of_nonneg_left hlamL_le hhPlusHalf.le
  linarith

/-- Differential Lyapunov inequality for Theorem 2: under
destabilizing source bound `\eqref{quelltermvoraussetzungdesta}` ($N > \varepsilon_0 > 0$),
speed bounds `\eqref{sourcetermassumption}` and `\eqref{aprioribound1lemma}`, exponential weight
$\upsilon = 1$ with $\psi > 0$ satisfying `\eqref{2602a}` (with upper speed bound $d$, i.e.,
$N - \varepsilon_0 > d \psi$), and boundary gain lower bounds `\eqref{suffsmallgainin}`, the time
derivative of `quasilinearHyperbolicLyapunov` satisfies $\mathcal{E}'(t) \ge 0$ for all
$t \in [0, T]$. -/
theorem hasDerivWithinAt_quasilinearExpLyapunov_nonneg
    {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {k₀ kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d N ψ : ℝ}
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hsrc : HasDestabilizingSourceLowerBound N GPlus GMinus)
    (hε₀ : 0 < ε₀) (hN : ε₀ < N) (hψ : 0 < ψ)
    (hparam : 0 < -(ψ / 2) * (d * ((1 + 1) / (2 * Real.sqrt 1)) - N / ψ + ε₀ / ψ))
    (hk0 : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) - Real.tanh (ψ * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) + Real.tanh (ψ * L))) ≤ k₀ ^ 2)
    (hkL : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) - Real.tanh (ψ * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) + Real.tanh (ψ * L))) ≤ kL ^ 2) :
    ∃ E' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt (quasilinearHyperbolicLyapunov L 1 ψ δPlus δMinus) (E' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, 0 ≤ E' t := by
  have hL : 0 < L := hsol.pos_L
  have hT_nn : 0 ≤ T := hsol.nonneg_T
  have hc : 0 < c := hspd.pos_c
  have hd : 0 < d := lt_of_lt_of_le hc hspd.c_le_d
  by_cases hT : 0 < T
  · refine ⟨_, fun t ht ↦ hasDerivWithinAt_quasilinearLyapunov hT
      ((Real.contDiff_hyperbolicWeightPlus 1 ψ).comp (contDiff_id.sub contDiff_const))
      ((Real.contDiff_hyperbolicWeightMinus 1 ψ).comp (contDiff_id.sub contDiff_const))
      hsol hspd ht, fun t ht ↦ ?_⟩
    have hparam' : d * ψ < N - ε₀ := by
      simp only [Real.sqrt_one, mul_one] at hparam
      have hneg : d * ((1 + 1) / 2) - N / ψ + ε₀ / ψ < 0 := by nlinarith
      have hmul : (d * 1 - N / ψ + ε₀ / ψ) * ψ < 0 := mul_neg_of_neg_of_pos (by linarith) hψ
      have hcancel : (d * 1 - N / ψ + ε₀ / ψ) * ψ = d * ψ - N + ε₀ := by
        field_simp [hψ.ne']
      linarith
    have hk_ratio : (d / c) *
        (Real.hyperbolicWeightPlus 1 ψ (L / 2) / Real.hyperbolicWeightMinus 1 ψ (L / 2)) =
        (d / c) *
          ((Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) - Real.tanh (ψ * L)) /
           (Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) + Real.tanh (ψ * L))) := by
      rw [Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_half, one_div]
    have hk0' : (d / c) *
        (Real.hyperbolicWeightPlus 1 ψ (L / 2) / Real.hyperbolicWeightMinus 1 ψ (L / 2)) ≤
          k₀ ^ 2 := by
      linarith [hk_ratio]
    have hkL' : (d / c) *
        (Real.hyperbolicWeightPlus 1 ψ (L / 2) / Real.hyperbolicWeightMinus 1 ψ (L / 2)) ≤
          kL ^ 2 := by
      linarith [hk_ratio]
    have hυ_lo : Real.tanh (ψ * L) ^ 2 < 1 := by
      have ht1 : Real.tanh (ψ * L) < 1 := Real.tanh_lt_one (ψ * L)
      have ht0 : 0 ≤ Real.tanh (ψ * L) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
        exact div_nonneg
          (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by linarith [mul_nonneg hψ.le hL.le]))) (by norm_num))
          (Real.cosh_pos _).le
      nlinarith
    have hhPlusHalf : 0 < Real.hyperbolicWeightPlus 1 ψ (L / 2) :=
      Real.hyperbolicWeightPlus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
    have hhMinusHalf : 0 < Real.hyperbolicWeightMinus 1 ψ (L / 2) :=
      Real.hyperbolicWeightMinus_pos hL.le hψ hυ_lo ⟨by linarith, by linarith⟩
    have hbc0 := quasilinear_instab_bc0 hL hspd hk0' hhPlusHalf hhMinusHalf ht
    have hbcL := quasilinear_instab_bcL hL hspd hkL' hhPlusHalf hhMinusHalf ht
    have hd1 := hsol.continuousOn_slice_plus ht
    have hd2 := hsol.continuousOn_slice_minus ht
    have hw1 : ContinuousOn (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)) (Icc 0 L) :=
      ((Real.contDiff_hyperbolicWeightPlus (n := 1) 1 ψ).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn
    have hw2 : ContinuousOn (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)) (Icc 0 L) :=
      ((Real.contDiff_hyperbolicWeightMinus (n := 1) 1 ψ).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn
    have hdw1 : ContinuousOn (deriv (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)))
        (Icc 0 L) :=
      (((Real.contDiff_hyperbolicWeightPlus (n := 1) 1 ψ).comp
        (contDiff_id.sub contDiff_const)).continuous_deriv le_rfl).continuousOn
    have hdw2 : ContinuousOn (deriv (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)))
        (Icc 0 L) :=
      (((Real.contDiff_hyperbolicWeightMinus (n := 1) 1 ψ).comp
        (contDiff_id.sub contDiff_const)).continuous_deriv le_rfl).continuousOn
    have hlam1 := hspd.continuousOn_lamPlus ht
    have hlam2 := hspd.continuousOn_lamMinus ht
    have hdlam1 := hspd.intervalIntegrable_derivWithin_lamPlus hL.le ht
    have hdlam2 := hspd.intervalIntegrable_derivWithin_lamMinus hL.le ht
    have hint_sp :
        ∫ x in (0 : ℝ)..L,
          (-(d * ψ + ε₀)) * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 +
            (-(d * ψ + ε₀)) * Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2 ≤
        ∫ x in (0 : ℝ)..L,
          ((deriv (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)) x *
              lamPlus (δPlus t x) (δMinus t x) +
            Real.hyperbolicWeightPlus 1 ψ (x - L / 2) *
              derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
              (δPlus t x) ^ 2 +
           (deriv (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)) x *
              lamMinus (δPlus t x) (δMinus t x) +
            Real.hyperbolicWeightMinus 1 ψ (x - L / 2) *
              derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
              (δMinus t x) ^ 2) := by
      refine intervalIntegral.integral_mono_on hL.le ?_ ?_ fun x hx ↦ ?_
      · exact (((continuousOn_const.mul hw1).mul (hd1.pow 2)).add
          ((continuousOn_const.mul hw2).mul (hd2.pow 2))).intervalIntegrable_of_Icc hL.le
      · have hi1 : IntervalIntegrable
            (fun x ↦ (deriv (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)) x *
              lamPlus (δPlus t x) (δMinus t x)) * (δPlus t x) ^ 2) volume 0 L :=
          ((hdw1.mul hlam1).mul (hd1.pow 2)).intervalIntegrable_of_Icc hL.le
        have hi2 : IntervalIntegrable
            (fun x ↦ (Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2) *
              derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) volume 0 L :=
          hdlam1.continuousOn_mul (by rw [uIcc_of_le hL.le]; exact hw1.mul (hd1.pow 2))
        have hi3 : IntervalIntegrable
            (fun x ↦ (deriv (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)) x *
              lamMinus (δPlus t x) (δMinus t x)) * (δMinus t x) ^ 2) volume 0 L :=
          ((hdw2.mul hlam2).mul (hd2.pow 2)).intervalIntegrable_of_Icc hL.le
        have hi4 : IntervalIntegrable
            (fun x ↦ (Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2) *
              derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) volume 0 L :=
          hdlam2.continuousOn_mul (by rw [uIcc_of_le hL.le]; exact hw2.mul (hd2.pow 2))
        convert (hi1.add hi2).add (hi3.add hi4) using 1
        ext x; ring
      · set hP := Real.hyperbolicWeightPlus 1 ψ (x - L / 2)
        set hM := Real.hyperbolicWeightMinus 1 ψ (x - L / 2)
        set a := δPlus t x
        set b := δMinus t x
        have hhP_pos : 0 < hP :=
          Real.hyperbolicWeightPlus_pos (L := L) hL.le hψ hυ_lo
            ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
        have hhM_pos : 0 < hM :=
          Real.hyperbolicWeightMinus_pos (L := L) hL.le hψ hυ_lo
            ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
        have hodeP : deriv (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)) x = -ψ * hP := by
          have hd' : HasDerivAt (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2))
              (deriv (Real.hyperbolicWeightPlus 1 ψ) (x - L / 2)) x := by
            have hc := ((Real.hasDerivAt_hyperbolicWeightPlus 1 ψ (x - L / 2)).comp x
              ((hasDerivAt_id x).sub_const (L / 2))).congr_deriv
              (g' := deriv (Real.hyperbolicWeightPlus 1 ψ) (x - L / 2))
              (by rw [Real.deriv_hyperbolicWeightPlus]; ring)
            exact hc
          rw [hd'.deriv, Real.deriv_hyperbolicWeightPlus_eq_linear_comb zero_lt_one]
          dsimp only [hP]
          simp
        have hodeM : deriv (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)) x = ψ * hM := by
          have hd' : HasDerivAt (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2))
              (deriv (Real.hyperbolicWeightMinus 1 ψ) (x - L / 2)) x := by
            have hc := ((Real.hasDerivAt_hyperbolicWeightMinus 1 ψ (x - L / 2)).comp x
              ((hasDerivAt_id x).sub_const (L / 2))).congr_deriv
              (g' := deriv (Real.hyperbolicWeightMinus 1 ψ) (x - L / 2))
              (by rw [Real.deriv_hyperbolicWeightMinus]; ring)
            exact hc
          rw [hd'.deriv, Real.deriv_hyperbolicWeightMinus_eq_linear_comb zero_lt_one]
          dsimp only [hM]
          simp
        have hlamP_le : lamPlus a b ≤ d := (hspd.lamPlus_bounds ht hx).2
        have hlamM_ge : -d ≤ lamMinus a b := (hspd.lamMinus_bounds ht hx).1
        have hdlamP_ge : -ε₀ ≤ derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x :=
          (abs_le.mp (hspd.abs_derivWithin_lamPlus_le ht hx)).1
        have hdlamM_ge : -ε₀ ≤
          derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x :=
          (abs_le.mp (hspd.abs_derivWithin_lamMinus_le ht hx)).1
        have hterm1 : (-(d * ψ + ε₀)) * hP * a ^ 2 ≤
            (deriv (fun y ↦ Real.hyperbolicWeightPlus 1 ψ (y - L / 2)) x * lamPlus a b +
              hP * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) * a ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
          rw [hodeP]
          have h1 : (-ψ * hP) * d ≤ (-ψ * hP) * lamPlus a b :=
            mul_le_mul_of_nonpos_left hlamP_le (by nlinarith)
          have h2 : hP * (-ε₀) ≤
              hP * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x :=
            mul_le_mul_of_nonneg_left hdlamP_ge hhP_pos.le
          linarith
        have hterm2 : (-(d * ψ + ε₀)) * hM * b ^ 2 ≤
            (deriv (fun y ↦ Real.hyperbolicWeightMinus 1 ψ (y - L / 2)) x * lamMinus a b +
              hM * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) * b ^ 2 :=
                by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
          rw [hodeM]
          have h1 : (ψ * hM) * (-d) ≤ (ψ * hM) * lamMinus a b :=
            mul_le_mul_of_nonneg_left hlamM_ge (by positivity)
          have h2 : hM * (-ε₀) ≤
              hM * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x :=
            mul_le_mul_of_nonneg_left hdlamM_ge hhM_pos.le
          linarith
        linarith
    have hint_src :
        ∫ x in (0 : ℝ)..L,
          (N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2)) ≤
        ∫ x in (0 : ℝ)..L,
          (δPlus t x * GPlus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            δMinus t x * GMinus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightMinus 1 ψ (x - L / 2)) := by
      have hG1_cont : ContinuousOn (fun x ↦ GPlus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
        have h1 : ContinuousOn
            (fun x ↦ (fderivWithin ℝ (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) (t, x)) (1, 0) +
              lamPlus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x)
            (Icc 0 L) := by
          have hK_uniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 L) :=
            UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hL)
          have hfd := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
            ((hsol.contDiffOn_plus.continuousOn_fderivWithin hK_uniq le_rfl).comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩)
          exact hfd.add (hlam1.mul (hsol.continuousOn_derivWithin_plus ht))
        refine h1.congr fun x hx ↦ ?_
        have hhasf :=
          (hsol.contDiffOn_plus.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) (Icc 0 T) t :=
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
        have hcomp := hhasf.comp_hasDerivWithinAt_of_eq t hline (fun _ hs ↦ ⟨hs, hx⟩) rfl
        have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
        have heq := (hsol.pde_plus ht hx).derivWithin huniq |>.symm.trans (hcomp.derivWithin huniq)
        linarith
      have hG2_cont : ContinuousOn (fun x ↦ GMinus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
        have h1 : ContinuousOn
            (fun x ↦ (fderivWithin ℝ (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) (t, x)) (1, 0) +
              lamMinus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x)
            (Icc 0 L) := by
          have hK_uniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 L) :=
            UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc hL)
          have hfd := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn
            ((hsol.contDiffOn_minus.continuousOn_fderivWithin hK_uniq le_rfl).comp
              (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩)
          exact hfd.add (hlam2.mul (hsol.continuousOn_derivWithin_minus ht))
        refine h1.congr fun x hx ↦ ?_
        have hhasf :=
          (hsol.contDiffOn_minus.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) (Icc 0 T) t :=
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
        have hcomp := hhasf.comp_hasDerivWithinAt_of_eq t hline (fun _ hs ↦ ⟨hs, hx⟩) rfl
        have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
        have heq := (hsol.pde_minus ht hx).derivWithin huniq |>.symm.trans (hcomp.derivWithin huniq)
        linarith
      have hG1_int : IntervalIntegrable
          (fun x ↦ N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2)) volume 0 L :=
        (((continuousOn_const.mul (hd1.pow 2)).mul hw1).add
          ((continuousOn_const.mul (hd2.pow 2)).mul hw2)).intervalIntegrable_of_Icc hL.le
      have hG2_int : IntervalIntegrable
          (fun x ↦ δPlus t x * GPlus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            δMinus t x * GMinus (δPlus t x) (δMinus t x) *
              Real.hyperbolicWeightMinus 1 ψ (x - L / 2)) volume 0 L :=
        (((hd1.mul hG1_cont).mul hw1).add
          ((hd2.mul hG2_cont).mul hw2)).intervalIntegrable_of_Icc hL.le
      refine intervalIntegral.integral_mono_on hL.le hG1_int hG2_int fun x hx ↦ ?_
      have hhP_pos : 0 < Real.hyperbolicWeightPlus 1 ψ (x - L / 2) :=
        Real.hyperbolicWeightPlus_pos (L := L) hL.le hψ hυ_lo
          ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hhM_pos : 0 < Real.hyperbolicWeightMinus 1 ψ (x - L / 2) :=
        Real.hyperbolicWeightMinus_pos (L := L) hL.le hψ hυ_lo
          ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hsrc.le_mul_GPlus _ _) hhP_pos.le)
        (mul_le_mul_of_nonneg_right (hsrc.le_mul_GMinus _ _) hhM_pos.le)
    have hint_comb :
        0 ≤ (1 / 2 : ℝ) *
          (∫ x in (0 : ℝ)..L,
            (-(d * ψ + ε₀)) * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 +
              (-(d * ψ + ε₀)) * Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2) +
        (∫ x in (0 : ℝ)..L,
          (N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2))) := by
      have hiA : IntervalIntegrable
          (fun x ↦ (-(d * ψ + ε₀)) * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 +
            (-(d * ψ + ε₀)) * Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2)
          volume 0 L :=
        (((continuousOn_const.mul hw1).mul (hd1.pow 2)).add
          ((continuousOn_const.mul hw2).mul (hd2.pow 2))).intervalIntegrable_of_Icc hL.le
      have hiB : IntervalIntegrable
          (fun x ↦ N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
            N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2)) volume 0 L :=
        (((continuousOn_const.mul (hd1.pow 2)).mul hw1).add
          ((continuousOn_const.mul (hd2.pow 2)).mul hw2)).intervalIntegrable_of_Icc hL.le
      have hlin_int :
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L,
            (-(d * ψ + ε₀)) * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 +
              (-(d * ψ + ε₀)) * Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2) +
          (∫ x in (0 : ℝ)..L,
            (N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
              N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2))) =
          (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
            ((-(d * ψ + ε₀)) * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 +
              (-(d * ψ + ε₀)) * Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2 +
              2 * (N * (δPlus t x) ^ 2 * Real.hyperbolicWeightPlus 1 ψ (x - L / 2) +
                N * (δMinus t x) ^ 2 * Real.hyperbolicWeightMinus 1 ψ (x - L / 2))) := by
        rw [intervalIntegral.integral_add hiA (hiB.const_mul 2),
          intervalIntegral.integral_const_mul]
        ring
      rw [hlin_int]
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL.le fun x hx ↦ ?_)
      have hhP_pos : 0 < Real.hyperbolicWeightPlus 1 ψ (x - L / 2) :=
        Real.hyperbolicWeightPlus_pos (L := L) hL.le hψ hυ_lo
          ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hhM_pos : 0 < Real.hyperbolicWeightMinus 1 ψ (x - L / 2) :=
        Real.hyperbolicWeightMinus_pos (L := L) hL.le hψ hυ_lo
          ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hpos_coeff : 0 ≤ 2 * N - d * ψ - ε₀ := by linarith
      have hnn1 : 0 ≤ (2 * N - d * ψ - ε₀) *
          Real.hyperbolicWeightPlus 1 ψ (x - L / 2) * (δPlus t x) ^ 2 :=
        mul_nonneg (mul_nonneg hpos_coeff hhP_pos.le) (sq_nonneg _)
      have hnn2 : 0 ≤ (2 * N - d * ψ - ε₀) *
          Real.hyperbolicWeightMinus 1 ψ (x - L / 2) * (δMinus t x) ^ 2 :=
        mul_nonneg (mul_nonneg hpos_coeff hhM_pos.le) (sq_nonneg _)
      linarith
    dsimp only [Function.comp_def, id_eq]
    linarith
  · have hT0 : T = 0 := le_antisymm (not_lt.mp hT) hT_nn
    subst hT0
    refine ⟨fun _ ↦ 0, fun t ht ↦ ?_, fun _ _ ↦ le_rfl⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have htend := tendsto_pure_nhds (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ *
      ‖quasilinearHyperbolicLyapunov L 1 ψ δPlus δMinus x' -
        quasilinearHyperbolicLyapunov L 1 ψ δPlus δMinus 0 - (x' - 0) • (0 : ℝ)‖) 0
    rw [sub_self, norm_zero, inv_zero, zero_mul] at htend
    rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
    exact htend

/-- **Theorem 2 (`\label{proposition2223in}`, exponential-weight form)** — instability of the
quasilinear $2 \times 2$ balance law system on $[0, T]$: with $\upsilon = 1$ and $\psi > 0$
satisfying `\eqref{2602a}` (with upper speed bound $d$, i.e., $N - \varepsilon_0 > d \psi$) and
boundary gain lower bounds `\eqref{suffsmallgainin}`, the Lyapunov functional
`quasilinearHyperbolicLyapunov` is nondecreasing on $[0, T]$. -/
theorem quasilinear_instability_of_expWeights
    {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {k₀ kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d N ψ : ℝ}
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hsrc : HasDestabilizingSourceLowerBound N GPlus GMinus)
    (hε₀ : 0 < ε₀) (hN : ε₀ < N) (hψ : 0 < ψ)
    (hparam : 0 < -(ψ / 2) * (d * ((1 + 1) / (2 * Real.sqrt 1)) - N / ψ + ε₀ / ψ))
    (hk0 : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) - Real.tanh (ψ * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) + Real.tanh (ψ * L))) ≤ k₀ ^ 2)
    (hkL : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) - Real.tanh (ψ * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh (ψ * L))⁻¹) + Real.tanh (ψ * L))) ≤ kL ^ 2) :
    MonotoneOn (quasilinearHyperbolicLyapunov L 1 ψ δPlus δMinus) (Icc 0 T) := by
  obtain ⟨E', hE'⟩ := hasDerivWithinAt_quasilinearExpLyapunov_nonneg
    hsol hspd hsrc hε₀ hN hψ hparam hk0 hkL
  exact monotoneOn_Icc_of_hasDerivWithinAt_nonneg hE'.1 hE'.2

/-- **Theorem 2 (`\label{proposition2223in}`, $\eta$-parameter form `\eqref{2602cordnung}`)**:
for $\eta > 0$, if $(N - \varepsilon_0) L > \eta d$ and $k_\iota^2 \ge \frac{d}{c} e^{-\eta}$ for
$\iota \in \{0, L\}$, then choosing $\psi = \eta / L$ and $\upsilon = 1$, the Lyapunov functional
`quasilinearHyperbolicLyapunov` is nondecreasing on $[0, T]$. -/
theorem quasilinear_instability_of_eta
    {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {k₀ kL : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {ε₀ c d N η : ℝ}
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hsrc : HasDestabilizingSourceLowerBound N GPlus GMinus)
    (hε₀ : 0 < ε₀) (hN : ε₀ < N) (hη : 0 < η)
    (hlen : η * d < (N - ε₀) * L)
    (hk0 : (d / c) * Real.exp (-η) ≤ k₀ ^ 2)
    (hkL : (d / c) * Real.exp (-η) ≤ kL ^ 2) :
    MonotoneOn (quasilinearHyperbolicLyapunov L 1 (η / L) δPlus δMinus) (Icc 0 T) := by
  have hL : 0 < L := hsol.pos_L
  have hψ : 0 < η / L := div_pos hη hL
  have hψL : (η / L) * L = η := div_mul_cancel₀ η hL.ne'
  have hparam : 0 < -((η / L) / 2) *
      (d * ((1 + 1) / (2 * Real.sqrt 1)) - N / (η / L) + ε₀ / (η / L)) := by
    simp only [Real.sqrt_one, mul_one]
    have h1 : (N - ε₀) / (η / L) = ((N - ε₀) * L) / η := by field_simp [hL.ne', hη.ne']
    have h2 : d < ((N - ε₀) * L) / η := (lt_div_iff₀ hη).mpr (by linarith [hlen])
    have h3 : d * ((1 + 1) / 2) - N / (η / L) + ε₀ / (η / L) < 0 := by
      have : N / (η / L) - ε₀ / (η / L) = (N - ε₀) / (η / L) := by ring
      linarith
    exact mul_pos_of_neg_of_neg (by linarith) h3
  have hratio_eq :
      (Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) - Real.tanh ((η / L) * L)) /
      (Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) + Real.tanh ((η / L) * L)) =
      Real.exp (-η) := by
    rw [hψL]
    have hhalf := Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_half 1 1 η
    simp only [one_mul, one_div] at hhalf
    rw [← hhalf, Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one, ← Real.exp_sub]
    congr 1; ring
  have hk0' : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) - Real.tanh ((η / L) * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) + Real.tanh ((η / L) * L))) ≤ k₀ ^ 2 := by
    rw [hratio_eq]; exact hk0
  have hkL' : (d / c) *
      ((Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) - Real.tanh ((η / L) * L)) /
       (Real.sqrt 1 * (1 + (Real.cosh ((η / L) * L))⁻¹) + Real.tanh ((η / L) * L))) ≤ kL ^ 2 := by
    rw [hratio_eq]; exact hkL
  exact quasilinear_instability_of_expWeights hsol hspd hsrc hε₀ hN hψ hparam hk0' hkL'

/-- **Theorem 2 (`\label{proposition2223in}`, large-$L$ conclusion)**: for any fixed
$c, d, \varepsilon_0, N$ with $0 < c \le d$ and $N > \varepsilon_0 > 0$, and any nonzero boundary
gains $k_0 \ne 0, k_L \ne 0$, there exist $\eta > 0$ and $L_0 > 0$ such that for every $L > L_0$
and every classical solution on $[0, T]$ satisfying `\eqref{sourcetermassumption}` and
`\eqref{aprioribound1lemma}`, the Lyapunov functional `quasilinearHyperbolicLyapunov L 1 (η / L)`
is nondecreasing on $[0, T]$. -/
theorem quasilinear_instability_of_large_length
    {ε₀ c d N k₀ kL : ℝ} (hε₀ : 0 < ε₀) (hN : ε₀ < N) (hc : 0 < c) (hcd : c ≤ d)
    (hk0_ne : k₀ ≠ 0) (hkL_ne : kL ≠ 0) :
    ∃ (η L₀ : ℝ), 0 < η ∧ 0 < L₀ ∧
      ∀ {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {δPlus δMinus : ℝ → ℝ → ℝ},
        L₀ < L →
        IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus →
        HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus →
        HasDestabilizingSourceLowerBound N GPlus GMinus →
        MonotoneOn (quasilinearHyperbolicLyapunov L 1 (η / L) δPlus δMinus) (Icc 0 T) := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  set m := min (k₀ ^ 2) (kL ^ 2)
  have hm_pos : 0 < m := lt_min (sq_pos_of_ne_zero hk0_ne) (sq_pos_of_ne_zero hkL_ne)
  set η := max 1 (Real.log ((d / c) / m))
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  set L₀ := (η * d) / (N - ε₀)
  have hL₀_pos : 0 < L₀ := div_pos (mul_pos hη_pos hd) (sub_pos.mpr hN)
  refine ⟨η, L₀, hη_pos, hL₀_pos,
    fun {L T lamPlus lamMinus GPlus GMinus δPlus δMinus} hL hsol hspd hsrc ↦ ?_⟩
  have hlen : η * d < (N - ε₀) * L := by
    have := (div_lt_iff₀ (sub_pos.mpr hN)).mp hL
    linarith
  have hexp_le : Real.exp (-η) ≤ m / (d / c) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos η) (div_pos hm_pos (div_pos hd hc)),
      inv_div]
    exact (Real.log_le_iff_le_exp (div_pos (div_pos hd hc) hm_pos)).mp (le_max_right 1 _)
  have hgain_le : (d / c) * Real.exp (-η) ≤ m := by
    calc (d / c) * Real.exp (-η) ≤ (d / c) * (m / (d / c)) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hd.le hc.le)
      _ = m := by field_simp [(div_pos hd hc).ne']
  exact quasilinear_instability_of_eta hsol hspd hsrc hε₀ hN hη_pos hlen
    (hgain_le.trans (min_le_left _ _)) (hgain_le.trans (min_le_right _ _))

/-- Intended-domain non-vacuity witness for **Theorem 2**:
on $(L, T) = (2, 1)$ with $c = d = 1$, $\varepsilon_0 = 1/2$, $N = 2$, $\eta = 1$, $k_0 = k_L = 1$,
and $G_\pm(\delta_+, \delta_-) = 2 \delta_\pm$, the growing solution $\delta_+(t,x) =
  \delta_-(t,x) = e^{2t}$
satisfies every hypothesis of Theorem 2 and satisfies $\mathcal{E}(0) < \mathcal{E}(1)$. -/
theorem quasilinear_instability_witness_nonvacuous :
    let L : ℝ := 2
    let T : ℝ := 1
    let lamPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let lamMinus : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let GPlus : ℝ → ℝ → ℝ := fun u _ ↦ 2 * u
    let GMinus : ℝ → ℝ → ℝ := fun _ v ↦ 2 * v
    let δPlus : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (2 * t)
    let δMinus : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (2 * t)
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus 1 1 δPlus δMinus ∧
      HasQuasilinearSpeedBounds L T 1 1 (1 / 2) lamPlus lamMinus δPlus δMinus ∧
      HasDestabilizingSourceLowerBound 2 GPlus GMinus ∧
      ((1 : ℝ) * 1 < (2 - 1 / 2) * L) ∧
      ((1 / 1) * Real.exp (-1) ≤ (1 : ℝ) ^ 2) ∧
      quasilinearHyperbolicLyapunov L 1 (1 / L) δPlus δMinus 0 <
        quasilinearHyperbolicLyapunov L 1 (1 / L) δPlus δMinus 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · refine ⟨⟨by norm_num, zero_le_one⟩, ?_, ?_, ?_, ?_⟩
    · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
    · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
    · intro t _ x _
      have hdt : HasDerivAt (fun s ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        simpa using (((hasDerivAt_id t).const_mul 2).exp).congr_deriv (by dsimp; ring)
      have hdx : derivWithin (fun _ : ℝ ↦ Real.exp (2 * t)) (Icc 0 2) x = 0 := by
        rw [derivWithin_fun_const, Pi.zero_apply]
      refine ⟨?_, ?_⟩
      · rw [hdx]; convert hdt.hasDerivWithinAt using 1; ring
      · rw [hdx]; convert hdt.hasDerivWithinAt using 1; ring
    · intro t _; simp
  · exact hasQuasilinearSpeedBounds_of_const (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · exact hasDestabilizingSourceLowerBound_linear 2
  · simp only [one_div, inv_one, one_mul, one_pow]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · rw [quasilinearHyperbolicLyapunov_apply, quasilinearHyperbolicLyapunov_apply]
    simp only [mul_zero, Real.exp_zero, one_pow, mul_one]
    have hpos : 0 < ∫ x in (0 : ℝ)..2,
        (Real.hyperbolicWeightPlus 1 (1 / 2) (x - 2 / 2) +
          Real.hyperbolicWeightMinus 1 (1 / 2) (x - 2 / 2)) := by
      have hge1 : ∀ x ∈ Icc (0 : ℝ) 2,
          (1 : ℝ) ≤ Real.hyperbolicWeightPlus 1 (1 / 2) (x - 2 / 2) +
            Real.hyperbolicWeightMinus 1 (1 / 2) (x - 2 / 2) := by
        intro x _
        rw [Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one]
        rcases le_total 1 x with hx | hx
        · have : 1 ≤ Real.exp (1 / 2 * (x - 2 / 2)) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (-(1 / 2 * (x - 2 / 2)))]
        · have : 1 ≤ Real.exp (-(1 / 2 * (x - 2 / 2))) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (1 / 2 * (x - 2 / 2))]
      have hint : IntervalIntegrable
          (fun x ↦ Real.hyperbolicWeightPlus 1 (1 / 2) (x - 2 / 2) +
            Real.hyperbolicWeightMinus 1 (1 / 2) (x - 2 / 2)) volume 0 2 :=
        ((Real.contDiff_hyperbolicWeightPlus 1 (1 / 2) (n := 1)).continuous.comp
            (continuous_id.sub continuous_const) |>.add
          ((Real.contDiff_hyperbolicWeightMinus 1 (1 / 2) (n := 1)).continuous.comp
            (continuous_id.sub continuous_const))).intervalIntegrable 0 2
      have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 2) (by norm_num)
        intervalIntegrable_const hint hge1
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
      linarith
    have hrewrite :
        (∫ x in (0 : ℝ)..2,
          (Real.hyperbolicWeightPlus 1 (1 / 2) (x - 2 / 2) * Real.exp 2 ^ 2 +
            Real.hyperbolicWeightMinus 1 (1 / 2) (x - 2 / 2) * Real.exp 2 ^ 2)) =
        Real.exp 2 ^ 2 *
          ∫ x in (0 : ℝ)..2,
            (Real.hyperbolicWeightPlus 1 (1 / 2) (x - 2 / 2) +
              Real.hyperbolicWeightMinus 1 (1 / 2) (x - 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hrewrite]
    have hexp : (1 : ℝ) < Real.exp 2 ^ 2 := by
      have : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      nlinarith
    nlinarith

/-- Counterexample demonstrating that Theorem 2 requires the upper
speed bound $d$ rather than the lower speed bound $c$ in `\eqref{2602a}` and `\eqref{2602cordnung}`:
for $L = 1$, $T = 1$, $c = 1$, $d = 20$, $\varepsilon_0 = 1$, $N = 6$, $\eta = 4$, $\psi = 4$,
$\upsilon = 1$, $k_0 = k_L = \sqrt{20 e^{-4}}$, constant speeds $\lambda_+ \equiv 20$,
$\lambda_- \equiv -20$, and destabilizing source $G_\pm(\delta_+, \delta_-) = 6 \delta_\pm$,
both `(N - ε₀) * L > η * c` and `k_ι² ≥ (d / c) * exp (-η)` hold, yet the classical solution
with decay exponent $\sigma = 10 \ln 20 - 34 < 0$ satisfies $\mathcal{E}(1) < \mathcal{E}(0)$. -/
theorem quasilinear_instability_counterexample_with_lower_speed :
    let L : ℝ := 1
    let T : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 20
    let ε₀ : ℝ := 1
    let N : ℝ := 6
    let η : ℝ := 4
    let r : ℝ := Real.sqrt (20 * Real.exp (-4))
    let lamPlus : ℝ → ℝ → ℝ := fun _ _ ↦ 20
    let lamMinus : ℝ → ℝ → ℝ := fun _ _ ↦ -20
    let GPlus : ℝ → ℝ → ℝ := fun u _ ↦ 6 * u
    let GMinus : ℝ → ℝ → ℝ := fun _ v ↦ 6 * v
    let σ : ℝ := 10 * Real.log 20 - 34
    let δPlus : ℝ → ℝ → ℝ := fun t x ↦ r * Real.exp (σ * t + ((6 - σ) / 20) * x)
    let δMinus : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (σ * t - ((6 - σ) / 20) * x)
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus r r δPlus δMinus ∧
      HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus ∧
      HasDestabilizingSourceLowerBound N GPlus GMinus ∧
      r ≠ 0 ∧
      (η * c < (N - ε₀) * L) ∧
      ((d / c) * Real.exp (-η) ≤ r ^ 2) ∧
      quasilinearHyperbolicLyapunov L 1 (η / L) δPlus δMinus 1 <
        quasilinearHyperbolicLyapunov L 1 (η / L) δPlus δMinus 0 := by
  dsimp only
  have hr_pos : 0 < Real.sqrt (20 * Real.exp (-4)) := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : Real.sqrt (20 * Real.exp (-4)) ^ 2 = 20 * Real.exp (-4) :=
    Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, hr_pos.ne', by norm_num, ?_, ?_⟩
  · refine ⟨⟨zero_lt_one, zero_le_one⟩, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_const.mul (Real.contDiff_exp.comp
        ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))).contDiffOn
    · exact (Real.contDiff_exp.comp
        ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd))).contDiffOn
    · intro t _ x hx
      set σ := 10 * Real.log 20 - 34
      refine ⟨?_, ?_⟩
      · have hdt : HasDerivAt
            (fun s ↦ Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * s + (6 - σ) / 20 * x))
            (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * x) * σ) t := by
          have hlin : HasDerivAt (fun s ↦ σ * s + (6 - σ) / 20 * x) σ t := by
            simpa using ((hasDerivAt_id t).const_mul σ).add_const ((6 - σ) / 20 * x)
          exact (hlin.exp.const_mul (Real.sqrt (20 * Real.exp (-4)))).congr_deriv (by ring)
        have hdx : HasDerivAt
            (fun y ↦ Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * y))
            (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * x) *
              ((6 - σ) / 20)) x := by
          have hlin : HasDerivAt (fun y ↦ σ * t + (6 - σ) / 20 * y) ((6 - σ) / 20) x := by
            simpa using ((hasDerivAt_id x).const_mul ((6 - σ) / 20)).const_add (σ * t)
          exact (hlin.exp.const_mul (Real.sqrt (20 * Real.exp (-4)))).congr_deriv (by ring)
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
        convert hdt.hasDerivWithinAt using 1
        ring
      · have hdt : HasDerivAt (fun s ↦ Real.exp (σ * s - (6 - σ) / 20 * x))
            (Real.exp (σ * t - (6 - σ) / 20 * x) * σ) t := by
          simpa using (((hasDerivAt_id t).const_mul σ).sub_const ((6 - σ) / 20 * x)).exp.congr_deriv
            (by dsimp; ring)
        have hdx : HasDerivAt (fun y ↦ Real.exp (σ * t - (6 - σ) / 20 * y))
            (Real.exp (σ * t - (6 - σ) / 20 * x) * (-((6 - σ) / 20))) x := by
          have hlin : HasDerivAt (fun y ↦ σ * t - (6 - σ) / 20 * y) (-((6 - σ) / 20)) x :=
            ((hasDerivAt_const x (σ * t)).sub
              ((hasDerivAt_id x).const_mul ((6 - σ) / 20))).congr_deriv (by ring)
          exact hlin.exp
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
        convert hdt.hasDerivWithinAt using 1
        ring
    · intro t _
      set σ := 10 * Real.log 20 - 34
      refine ⟨?_, ?_⟩
      · simp
      · have hexp_rel : Real.exp (σ * t - (6 - σ) / 20 * 1) =
            (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * 1) := by
          have h20 : (20 : ℝ) = Real.exp (Real.log 20) := (Real.exp_log (by norm_num)).symm
          calc Real.exp (σ * t - (6 - σ) / 20 * 1)
              = Real.exp ((Real.log 20 - 4) + (σ * t + (6 - σ) / 20 * 1)) := by
                  congr 1; dsimp only [σ]; ring
            _ = Real.exp (Real.log 20) * Real.exp (-4) *
                  Real.exp (σ * t + (6 - σ) / 20 * 1) := by
                  rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
            _ = (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * 1) := by
                  rw [← h20]
        calc Real.exp (σ * t - (6 - σ) / 20 * 1)
            = (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * 1) := hexp_rel
          _ = (Real.sqrt (20 * Real.exp (-4)) * Real.sqrt (20 * Real.exp (-4))) *
                Real.exp (σ * t + (6 - σ) / 20 * 1) := by
                rw [Real.mul_self_sqrt (by positivity)]
          _ = Real.sqrt (20 * Real.exp (-4)) *
                (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * t + (6 - σ) / 20 * 1)) := by ring
  · exact hasQuasilinearSpeedBounds_of_const (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · exact hasDestabilizingSourceLowerBound_linear 6
  · rw [hr_sq]; norm_num
  · set σ := 10 * Real.log 20 - 34
    have hσ_neg : σ < 0 := by
      have hlog : Real.log 20 < 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he1 : (2.716 : ℝ) < Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          linarith
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        nlinarith [sq_nonneg (Real.exp 1)]
      dsimp only [σ]; linarith
    rw [quasilinearHyperbolicLyapunov_apply, quasilinearHyperbolicLyapunov_apply]
    have hrewrite :
        (∫ x in (0 : ℝ)..1,
          (Real.hyperbolicWeightPlus 1 (4 / 1) (x - 1 / 2) *
              (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * 1 + (6 - σ) / 20 * x)) ^ 2 +
            Real.hyperbolicWeightMinus 1 (4 / 1) (x - 1 / 2) *
              (Real.exp (σ * 1 - (6 - σ) / 20 * x)) ^ 2)) =
        Real.exp (2 * σ) *
          ∫ x in (0 : ℝ)..1,
            (Real.hyperbolicWeightPlus 1 (4 / 1) (x - 1 / 2) *
                (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * 0 + (6 - σ) / 20 * x)) ^ 2 +
              Real.hyperbolicWeightMinus 1 (4 / 1) (x - 1 / 2) *
                (Real.exp (σ * 0 - (6 - σ) / 20 * x)) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have he1 : Real.exp (σ * 1 + (6 - σ) / 20 * x) ^ 2 =
          Real.exp (2 * σ) * Real.exp (σ * 0 + (6 - σ) / 20 * x) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      have he2 : Real.exp (σ * 1 - (6 - σ) / 20 * x) ^ 2 =
          Real.exp (2 * σ) * Real.exp (σ * 0 - (6 - σ) / 20 * x) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [mul_pow, mul_pow, he1, he2]
      ring
    rw [hrewrite]
    have hE0_pos : 0 < ∫ x in (0 : ℝ)..1,
        (Real.hyperbolicWeightPlus 1 (4 / 1) (x - 1 / 2) *
            (Real.sqrt (20 * Real.exp (-4)) * Real.exp (σ * 0 + (6 - σ) / 20 * x)) ^ 2 +
          Real.hyperbolicWeightMinus 1 (4 / 1) (x - 1 / 2) *
            (Real.exp (σ * 0 - (6 - σ) / 20 * x)) ^ 2) := by
      refine intervalIntegral.integral_pos zero_lt_one
        (by fun_prop)
        (fun x _ ↦ by rw
          [Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one]; positivity)
        ⟨0, ⟨le_rfl, zero_le_one⟩, by
          rw [Real.hyperbolicWeightPlus_one, Real.hyperbolicWeightMinus_one]; positivity⟩
    have hexp_lt : Real.exp (2 * σ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith

/-- Formal disproof of the unadjusted lower-speed statement of Theorem 2: with the lower speed
bound $c$ instead of the upper speed bound $d$
in `\eqref{2602a}` and `\eqref{2602cordnung}`, the universal monotonicity claim for
`quasilinearHyperbolicLyapunov` on $[0, T]$ is false. -/
theorem quasilinear_instability_lower_speed_false :
    ¬ (∀ {L T c d ε₀ N η k₀ kL : ℝ}
        {lamPlus lamMinus GPlus GMinus δPlus δMinus : ℝ → ℝ → ℝ},
        IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus →
        HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus →
        HasDestabilizingSourceLowerBound N GPlus GMinus →
        0 < ε₀ → ε₀ < N → 0 < η → k₀ ≠ 0 → kL ≠ 0 →
        η * c < (N - ε₀) * L →
        0 < -((η / L) / 2) *
          (c * ((1 + 1) / (2 * Real.sqrt 1)) - N / (η / L) + ε₀ / (η / L)) →
        (d / c) * Real.exp (-η) ≤ k₀ ^ 2 →
        (d / c) * Real.exp (-η) ≤ kL ^ 2 →
        MonotoneOn (quasilinearHyperbolicLyapunov L 1 (η / L) δPlus δMinus) (Icc 0 T)) := by
  intro h
  obtain ⟨hsol, hspd, hsrc, hr_ne, hlen, hgain, hdec⟩ :=
    quasilinear_instability_counterexample_with_lower_speed
  have hmono := h hsol hspd hsrc (by norm_num) (by norm_num) (by norm_num) hr_ne hr_ne hlen
    (by simp only [Real.sqrt_one]; norm_num) hgain hgain
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  linarith

end Instability

end HyperbolicBalance

end arxiv_2410_00671

end Papers
