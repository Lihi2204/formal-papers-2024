module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.ZetaNearOneOmega

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Extreme-Value Measure Lower Bound for `-ζ'/ζ` Under RH

This module completes the formalization of Section 4 of Zhonghua Li and
Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`), proving Theorem 1.2 under `RiemannHypothesis`,
all under standard Lean axioms.

## Main declarations

- **Theorem 1.2**:
  - `volume_largeLogDerivSet_ge_of_riemannHypothesis`: under `RiemannHypothesis`, for every
    `A > 0`, `β ∈ (0, 1)`, `x > 0`, and `ε > 0`, for all sufficiently large `T`,
    `volume (largeLogDerivSet A β T x) ≥ ENNReal.ofReal (T ^ (1 - (1 - β) * exp (-x) - ε))`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.2 (`\label{thm2}`, lines 197–203) and Section 4 (`\label{proofthm2}`, lines
    475–533, equations `\eqref{RH approximate}`, `\eqref{M2M1J}`, `\eqref{1/2f}`, `\eqref{measWx}`).

## Formalization Notes

None in this module (the resonator weight repair from Sections 3 and 4 is inherited from
`Resonator`).
-/

public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-- **Theorem 1.2**: assuming `RiemannHypothesis`, for every `A > 0`,
`β ∈ (0, 1)`, `x > 0`, and `ε > 0`, for all sufficiently large `T`,
`volume (largeLogDerivSet A β T x) ≥ ENNReal.ofReal (T ^ (1 - (1 - β) * exp (-x) - ε))`. -/
theorem volume_largeLogDerivSet_ge_of_riemannHypothesis
    (hRH : RiemannHypothesis) {A β x ε : ℝ}
    (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (T ^ (1 - (1 - β) * Real.exp (-x) - ε)) ≤
          MeasureTheory.volume (largeLogDerivSet A β T x) := by
  set ε' : ℝ := min ε (min (x / 2) 1)
  have hε'_pos : 0 < ε' := lt_min hε (lt_min (by linarith) zero_lt_one)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_x2 : ε' ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_1 : ε' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set η : ℝ := ε' / 16
  have hη_pos : 0 < η := by positivity
  set κ : ℝ := ((1 - β) / 2) * Real.exp (-x + η)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hexp_lt1 : Real.exp (-x + η) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [η]; linarith)
  have hβ2κ_lt1 : β + 2 * κ < 1 := by
    have h1 : 2 * κ = (1 - β) * Real.exp (-x + η) := by dsimp only [κ]; ring
    nlinarith
  have h2κ_lt1 : 2 * κ < 1 := by linarith
  set δ : ℝ := min ((1 - (β + 2 * κ)) / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hβ2κδ_lt1 : β + 2 * κ + δ < 1 := by
    have : δ ≤ (1 - (β + 2 * κ)) / 2 := min_le_left _ _
    linarith
  have h2κδ_lt1 : 2 * κ + δ < 1 := by linarith
  have h2κδ_le : 2 * κ + δ ≤ (1 - β) * Real.exp (-x) + ε / 2 := by
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have hexp_diff : Real.exp (-x + η) - Real.exp (-x) ≤ Real.exp 1 * η := by
      have h1 : Real.exp (-x + η) - Real.exp (-x) = Real.exp (-x) * (Real.exp η - 1) := by
        rw [Real.exp_add]; ring
      rw [h1]
      have hexp_negx_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hη_le_half : η ≤ 1 / 2 := by dsimp only [η]; linarith
      have h1_sub : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have hprod : Real.exp η * (1 - η) ≤ 1 := by
        calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) :=
              mul_le_mul_of_nonneg_left h1_sub (Real.exp_pos _).le
          _ = Real.exp (η + -η) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      have habs : Real.exp η - 1 ≤ Real.exp 1 * η := by
        have hexp_le2 : Real.exp η ≤ 2 := by nlinarith [Real.exp_pos η]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [hη_pos]
      calc Real.exp (-x) * (Real.exp η - 1) ≤ 1 * (Real.exp 1 * η) :=
            mul_le_mul hexp_negx_le1 habs (by linarith [Real.add_one_le_exp η]) zero_le_one
        _ = Real.exp 1 * η := one_mul _
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsub : (1 : ℝ) - 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hp : Real.exp (1 / 2 : ℝ) * (1 - 1 / 2) ≤ 1 := by
          calc Real.exp (1 / 2 : ℝ) * (1 - 1 / 2)
              ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
            _ = Real.exp ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (Real.exp_add _ _).symm
            _ = 1 := by simp
        linarith only [hp]
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [hhalf, hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hexp_diff' : Real.exp (-x + η) - Real.exp (-x) ≤ 4 * η :=
      hexp_diff.trans (mul_le_mul_of_nonneg_right hexp1_le4 hη_pos.le)
    have h2κ_eq : 2 * κ = (1 - β) * Real.exp (-x + η) := by dsimp only [κ]; ring
    have h1β_le1 : 1 - β ≤ 1 := by linarith only [hβ0]
    have hdiff_nn : 0 ≤ Real.exp (-x + η) - Real.exp (-x) := by
      have hle := Real.exp_le_exp.mpr (show -x ≤ -x + η by linarith only [hη_pos])
      linarith only [hle]
    have h2κ_sub : 2 * κ - (1 - β) * Real.exp (-x) ≤ 4 * η := by
      calc 2 * κ - (1 - β) * Real.exp (-x)
          = (1 - β) * (Real.exp (-x + η) - Real.exp (-x)) := by rw [h2κ_eq]; ring
        _ ≤ 1 * (4 * η) := mul_le_mul h1β_le1 hexp_diff' hdiff_nn zero_le_one
        _ = 4 * η := one_mul _
    dsimp only [η] at h2κ_sub
    linarith only [h2κ_sub, hδ_le, hε'_le_ε]
  obtain ⟨C_p, hC_p, U₁, hU₁, hprime⟩ :=
    exists_abs_sum_prime_nearOneResonatorCoeff_sub_le hA hκ_pos le_rfl
  obtain ⟨U₂, hU₂, hres_sq⟩ := exists_tsum_nearOneResonatorCoeff_sq_le hκ_pos le_rfl hδ_pos
  obtain ⟨T_app, hT_app, happ⟩ :=
    exists_approx_err_le_of_isZeroFreeRectZeta (A := A) (β := β) (ε := 1 / 4) (η_err := x / 4)
      hA hβ0 (by norm_num) le_rfl (by linarith)
  have hlim_err1 : Tendsto (fun T : ℝ ↦
      (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (1 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 1 (by linarith)
    have hlog2 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 1 (by linarith)
    have heq : (fun T : ℝ ↦ (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)) =ᶠ[atTop]
        fun T : ℝ ↦ 2 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) +
          16 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT
      have hp1 : T ^ (2 * κ + δ) * T ^ β / T = (T ^ (1 - (β + 2 * κ + δ)))⁻¹ := by
        rw [← Real.rpow_add hT_pos]
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      have hp2 : T ^ (2 * κ + δ) / T = (T ^ (1 - (2 * κ + δ)))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      calc (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)
          = 2 * (T ^ (2 * κ + δ) * T ^ β / T) * Real.log T +
              16 * (T ^ (2 * κ + δ) / T) * Real.log T := by
            field_simp [hT_pos.ne', hlog_pos.ne']; ring
        _ = 2 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) +
              16 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
            rw [hp1, hp2, Real.rpow_one]; ring
    rw [tendsto_congr' heq]
    simpa only [mul_zero, add_zero] using (hlog1.const_mul 2).add (hlog2.const_mul 16)
  have hlim_err2 : Tendsto (fun T : ℝ ↦
      (24 * (Real.log T) ^ (80 : ℝ) * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T))
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (81 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 81 (by linarith)
    have hlog2 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (81 : ℝ) / T ^ (1 - (2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 81 (by linarith)
    have heq : (fun T : ℝ ↦
        (24 * (Real.log T) ^ (80 : ℝ) * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)) =ᶠ[atTop]
        fun T : ℝ ↦ 24 * ((Real.log T) ^ (81 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) +
          192 * ((Real.log T) ^ (81 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT
      have hlog81 : (Real.log T) ^ (80 : ℝ) * Real.log T = (Real.log T) ^ (81 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Real.log T)]
        rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hp1 : T ^ (2 * κ + δ) * T ^ β / T = (T ^ (1 - (β + 2 * κ + δ)))⁻¹ := by
        rw [← Real.rpow_add hT_pos]
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      have hp2 : T ^ (2 * κ + δ) / T = (T ^ (1 - (2 * κ + δ)))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      calc (24 * (Real.log T) ^ (80 : ℝ) * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)
          = 24 * (T ^ (2 * κ + δ) * T ^ β / T) * ((Real.log T) ^ (80 : ℝ) * Real.log T) +
              192 * (T ^ (2 * κ + δ) / T) * ((Real.log T) ^ (80 : ℝ) * Real.log T) := by
            field_simp [hT_pos.ne', hlog_pos.ne']; ring
        _ = 24 * ((Real.log T) ^ (81 : ℝ) / T ^ (1 - (β + 2 * κ + δ))) +
              192 * ((Real.log T) ^ (81 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
            rw [hlog81, hp1, hp2]; ring
    rw [tendsto_congr' heq]
    simpa only [mul_zero, add_zero] using (hlog1.const_mul 24).add (hlog2.const_mul 192)
  have h1_lt_eee : (1 : ℝ) < Real.exp (Real.exp (Real.exp 1)) :=
    Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  have hlim_final : Tendsto (fun T : ℝ ↦
      (48 * (Real.log T) ^ (81 : ℝ) * iterLog3 T) / (x * iterLog2 T * T ^ (ε / 2)))
      atTop (𝓝 0) := by
    have hlog82 : Tendsto (fun T : ℝ ↦
        (48 / x) * ((Real.log T) ^ (82 : ℝ) / T ^ (ε / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop 82 (by positivity : 0 < ε / 2)).const_mul (48 / x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog82 ?_ ?_
    · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with T hT
      have hL₂_e : Real.exp 1 ≤ iterLog2 T := by
        have h1 := Real.log_le_log (Real.exp_pos _) hT.le
        rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        simpa only [iterLog2_def] using h2
      have hL₂_ge1 : 1 ≤ iterLog2 T := (Real.one_le_exp zero_le_one).trans hL₂_e
      have hL₃_nn : 0 ≤ iterLog3 T := by
        rw [iterLog3_eq_log_iterLog2]; exact Real.log_nonneg hL₂_ge1
      have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (h1_lt_eee.le.trans hT.le)
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT.le
      positivity
    · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with T hT
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT.le
      have hlog_pos : 0 < Real.log T := Real.log_pos (h1_lt_eee.trans hT)
      have hL₂_e : Real.exp 1 ≤ iterLog2 T := by
        have h1 := Real.log_le_log (Real.exp_pos _) hT.le
        rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        simpa only [iterLog2_def] using h2
      have hL₂_ge1 : 1 ≤ iterLog2 T := (Real.one_le_exp zero_le_one).trans hL₂_e
      have hL₂_pos : 0 < iterLog2 T := lt_of_lt_of_le (Real.exp_pos 1) hL₂_e
      have hL₂_le : iterLog2 T ≤ Real.log T := by
        rw [iterLog2_def]; linarith only [Real.log_le_sub_one_of_pos hlog_pos]
      have hlog_ge1 : 1 ≤ Real.log T := hL₂_ge1.trans hL₂_le
      have hL₃_le_log : iterLog3 T ≤ Real.log T := by
        calc iterLog3 T ≤ iterLog2 T := by
              rw [iterLog3_eq_log_iterLog2]
              linarith only [Real.log_le_sub_one_of_pos hL₂_pos]
          _ ≤ Real.log T := hL₂_le
      have hnum_le : 48 * (Real.log T) ^ (81 : ℝ) * iterLog3 T ≤ 48 * (Real.log T) ^ (82 : ℝ) := by
        calc 48 * (Real.log T) ^ (81 : ℝ) * iterLog3 T
            ≤ 48 * (Real.log T) ^ (81 : ℝ) * (Real.log T) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left hL₃_le_log (by positivity)
          _ = 48 * (Real.log T) ^ (82 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hlog_pos]; congr 2; norm_num
      have hden_ge : x * 1 * T ^ (ε / 2) ≤ x * iterLog2 T * T ^ (ε / 2) := by gcongr
      calc (48 * (Real.log T) ^ (81 : ℝ) * iterLog3 T) / (x * iterLog2 T * T ^ (ε / 2))
          ≤ (48 * (Real.log T) ^ (82 : ℝ)) / (x * T ^ (ε / 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
        _ = (48 / x) * ((Real.log T) ^ (82 : ℝ) / T ^ (ε / 2)) := by ring
  have hev_e1 : ∀ᶠ T : ℝ in atTop,
      (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T) ≤ 1 / 2 :=
    hlim_err1.eventually (ge_mem_nhds (by norm_num))
  have hev_e2 : ∀ᶠ T : ℝ in atTop,
      (24 * (Real.log T) ^ (80 : ℝ) * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T) ≤ 1 / 2 :=
    hlim_err2.eventually (ge_mem_nhds (by norm_num))
  have hev_fin : ∀ᶠ T : ℝ in atTop,
      (48 * (Real.log T) ^ (81 : ℝ) * iterLog3 T) / (x * iterLog2 T * T ^ (ε / 2)) ≤ 1 :=
    hlim_final.eventually (ge_mem_nhds zero_lt_one)
  have hev_X_le_Y : ∀ᶠ T : ℝ in atTop,
      κ * Real.log T * iterLog2 T ≤ (Real.log T) ^ (80 : ℝ) := by
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 κ))] with T hT hlogT
    have hlog_pos : 0 < Real.log T := Real.log_pos (lt_trans (by norm_num) hT)
    have hlog_ge1 : 1 ≤ Real.log T := (le_max_left _ _).trans hlogT
    have hκ_le : κ ≤ Real.log T := (le_max_right _ _).trans hlogT
    have hL₂_nn : 0 ≤ iterLog2 T := iterLog2_nonneg hT.le
    have hL₂_le : iterLog2 T ≤ Real.log T := by
      rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlog_pos]
    calc κ * Real.log T * iterLog2 T ≤ Real.log T * Real.log T * Real.log T := by gcongr
      _ = (Real.log T) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (Real.log T) ^ (80 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  have hev_L₃_bd : ∀ᶠ T : ℝ in atTop,
      (C_p + 1) * iterLog3 T ≤ (iterLog2 T / iterLog3 T) * (x / 2) ∧ 3 * x / 4 ≤ iterLog3 T := by
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
      tendsto_iterLog3_atTop.eventually (eventually_ge_atTop (max 1 (3 * x / 4))),
      tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop.eventually
        (ge_mem_nhds (by positivity : 0 < (x / 2) / (C_p + 1)))] with T hT hL₃_max hratio
    have hL₃_ge1 : 1 ≤ iterLog3 T := (le_max_left _ _).trans hL₃_max
    have hL₃_34 : 3 * x / 4 ≤ iterLog3 T := (le_max_right _ _).trans hL₃_max
    have hL₃_pos : 0 < iterLog3 T := by linarith only [hL₃_ge1]
    have hL₂_pos : 0 < iterLog2 T := lt_of_lt_of_le (Real.exp_pos _) (by
      have h1 := Real.log_le_log (Real.exp_pos _) hT.le
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      simpa only [iterLog2_def] using h2)
    have hden_pos : 0 < iterLog2 T / iterLog3 T := div_pos hL₂_pos hL₃_pos
    have h1 : iterLog3 T ≤ ((x / 2) / (C_p + 1)) * (iterLog2 T / iterLog3 T) :=
      (div_le_iff₀ hden_pos).mp hratio
    refine ⟨?_, hL₃_34⟩
    calc (C_p + 1) * iterLog3 T
        ≤ (C_p + 1) * (((x / 2) / (C_p + 1)) * (iterLog2 T / iterLog3 T)) := by gcongr
      _ = (iterLog2 T / iterLog3 T) * (x / 2) := by field_simp [(by positivity : C_p + 1 ≠ 0)]
  set T_floor : ℝ := max (Real.exp (Real.exp (Real.exp 1))) (max U₁ (max U₂ T_app))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop T_floor).and
      (hev_e1.and (hev_e2.and (hev_fin.and (hev_X_le_Y.and hev_L₃_bd)))))
  refine ⟨T₀, (le_max_left _ _).trans (hT₀ T₀ le_rfl).1, fun T hT ↦ ?_⟩
  obtain ⟨hT_fl, he1, he2, hfin, hXY, hL₃_bd, hL₃_34⟩ := hT₀ T hT
  have hT_eee : Real.exp (Real.exp (Real.exp 1)) ≤ T := (le_max_left _ _).trans hT_fl
  have hT_U₁ : U₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_fl
  have hT_U₂ : U₂ ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_fl
  have hT_app : T_app ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_fl
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_eee
  have hT_gt1 : 1 < T := lt_of_lt_of_le h1_lt_eee hT_eee
  have hT_exp1 : Real.exp 1 ≤ T :=
    (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hT_eee
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hT_exp1
    rwa [Real.log_exp] at h1
  have hlogT_pos : 0 < Real.log T := by linarith
  have hL₂_e : Real.exp 1 ≤ iterLog2 T := by
    have h1 := Real.log_le_log (Real.exp_pos _) hT_eee
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    simpa only [iterLog2_def] using h2
  have hL₂_pos : 0 < iterLog2 T := lt_of_lt_of_le (Real.exp_pos 1) hL₂_e
  have hL₃_ge1 : 1 ≤ iterLog3 T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_e
    rw [Real.log_exp] at h1
    simpa only [iterLog3_eq_log_iterLog2] using h1
  have hL₃_pos : 0 < iterLog3 T := by linarith
  have hTβ_le_T : T ^ β ≤ T := by
    calc T ^ β ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ1.le
      _ = T := Real.rpow_one T
  set L₂ : ℝ := iterLog2 T
  set L₃ : ℝ := iterLog3 T
  set σ : ℝ := sigmaNearOneZeta A T
  set X : ℝ := κ * Real.log T * L₂
  set Y : ℝ := (Real.log T) ^ (80 : ℝ)
  obtain ⟨hσ₀_ge, hY_ge3, hYb_le, happ_pt⟩ := happ T hT_app
  have hσ_nn : 0 ≤ σ := by dsimp only [σ] at *; linarith
  have hY_ge4 : 4 ≤ Y := by
    dsimp only [Y]
    have h4_le_logT : (4 : ℝ) ≤ Real.log T := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have he_sq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by nlinarith only [he2, he_sq]
      have h2 := Real.log_le_log (Real.exp_pos _) hT_eee
      rw [Real.log_exp] at h2
      have h3 : (4 : ℝ) ≤ Real.exp (Real.exp 1) :=
        h4_le_exp2.trans (Real.exp_le_exp.mpr he2)
      linarith only [h2, h3]
    calc (4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ (Real.log T) ^ (80 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [h4_le_logT]) (by norm_num)
  have hY_nonneg : 0 ≤ Y := by linarith
  have hpsi_le : Chebyshev.psi Y ≤ 6 * Y := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; linarith
    exact (Chebyshev.psi_le_const_mul_self hY_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith) hY_nonneg)
  have hw_bd : ∀ t : ℝ, |(truncVonMangoldtSum Y σ t).re| ≤ 6 * Y := fun t ↦
    (Complex.abs_re_le_norm _).trans
      ((norm_truncVonMangoldtSum_le_of_nonneg Y hσ_nn t).trans hpsi_le)
  -- Resonator supremum bound `‖R(t)‖^2 ≤ T^(2κ + δ)`.
  set R_max : ℝ := ∑' n : ℕ, nearOneResonatorCoeff X n
  have hR_max_nn : 0 ≤ R_max := tsum_nonneg fun n ↦ nearOneResonatorCoeff_nonneg X n
  have hR_max_sq : R_max ^ 2 ≤ T ^ (2 * κ + δ) :=
    hres_sq T hT_U₂ κ ⟨le_rfl, le_rfl⟩
  have hR_pt_sq : ∀ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 ≤ T ^ (2 * κ + δ) := fun t ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorZeta_le X t) 2).trans hR_max_sq
  -- Truncation and moment lower bounds.
  set I1 : ℝ := zetaResonatorFullMoment1 X T
  set I2 : ℝ := zetaResonatorFullMoment2 X Y σ T
  set M1 : ℝ := zetaResonatorMoment1 X β T
  set M2 : ℝ := zetaResonatorMoment2 X Y σ β T
  set E1 : ℝ := 2 * T ^ (2 * κ + δ) * (T ^ β + 8)
  set E2 : ℝ := 12 * Y * T ^ (2 * κ + δ) * (T ^ β + 8)
  have hM1_trunc := abs_integral_even_mul_resonator_sub_two_mul_Icc_le
    (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl)
    zero_le_one (fun _ ↦ by norm_num) (fun t ↦ norm_nearOneResonatorZeta_le X t) hβ1 hT_exp1
  have hM1_diff : |I1 - 2 * M1| ≤ E1 := by
    have h1 : (∫ t : ℝ, (1 : ℝ) * ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)) = I1 := by
      dsimp only [I1]; rw [zetaResonatorFullMoment1_def]; simp_rw [one_mul]
    have h2 : (∫ t in T ^ β..T, (1 : ℝ) * ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)) = M1 := by
      dsimp only [M1]; rw [zetaResonatorMoment1_def]; simp_rw [one_mul]
    rw [h1, h2] at hM1_trunc
    calc |I1 - 2 * M1| ≤ 2 * 1 * R_max ^ 2 * (T ^ β + 8) := hM1_trunc
      _ ≤ 2 * 1 * T ^ (2 * κ + δ) * (T ^ β + 8) := by gcongr
      _ = E1 := by dsimp only [E1]; ring
  have hM2_trunc := abs_integral_even_mul_resonator_sub_two_mul_Icc_le
    (continuous_re_truncVonMangoldtSum Y σ) (re_truncVonMangoldtSum_neg Y σ)
    (by positivity) hw_bd (fun t ↦ norm_nearOneResonatorZeta_le X t) hβ1 hT_exp1
  have hM2_diff : |I2 - 2 * M2| ≤ E2 := by
    calc |I2 - 2 * M2| ≤ 2 * (6 * Y) * R_max ^ 2 * (T ^ β + 8) := hM2_trunc
      _ ≤ 2 * (6 * Y) * T ^ (2 * κ + δ) * (T ^ β + 8) := by gcongr
      _ = E2 := by dsimp only [E2]; ring
  set S_log : ℝ := T / Real.log T
  have hS_pos : 0 < S_log := div_pos hT_pos hlogT_pos
  have hI1_ge : 2 * S_log ≤ I1 := by
    have h4_le : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt2 : 2 ≤ Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_sq zero_le_two).symm.trans_le (Real.sqrt_le_sqrt h4_le)
    calc 2 * S_log ≤ Real.sqrt (2 * Real.pi) * S_log :=
          mul_le_mul_of_nonneg_right hsqrt2 hS_pos.le
      _ ≤ I1 := zetaResonatorFullMoment1_ge_diagonal X hT_gt1
  have he1_mul : E1 ≤ (1 / 2) * S_log := (div_le_iff₀ hS_pos).mp he1
  have he2_mul : 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) ≤ (1 / 2) * S_log :=
    (div_le_iff₀ hS_pos).mp he2
  have h2M1_ge : (3 / 2) * S_log ≤ 2 * M1 := by
    have h1 := (abs_sub_le_iff.mp hM1_diff).1
    linarith
  have hM1_pos : 0 < M1 := by linarith
  have hprime_T := hprime T hT_U₁ κ ⟨le_rfl, le_rfl⟩
  have hP_ge : (Real.exp A - 1) / A * L₂ - C_p * L₃ ≤
      ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p := by
    have h1 := (abs_sub_le_iff.mp hprime_T).2
    dsimp only [L₂, L₃, σ, X] at *
    rw [sigmaNearOneZeta_def, iterLog2_def, iterLog3_eq_log_iterLog2, iterLog2_def] at *
    linarith
  have hI2_ge : ((Real.exp A - 1) / A * L₂ - C_p * L₃) * I1 ≤ I2 := by
    calc ((Real.exp A - 1) / A * L₂ - C_p * L₃) * I1
        ≤ (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
            (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) * I1 :=
          mul_le_mul_of_nonneg_right hP_ge (by linarith)
      _ ≤ I2 := zetaResonatorFullMoment2_ge_prime_sum_mul_fullMoment1 hXY σ hT_gt1
  have hI2_le_6YI1 : I2 ≤ 6 * Y * I1 := by
    dsimp only [I2, I1]
    rw [zetaResonatorFullMoment2_def, zetaResonatorFullMoment1_def, ← integral_const_mul]
    have hint1 : Integrable (fun t : ℝ ↦
        ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) := by
      have hS_ne : Real.log T / T ≠ 0 := div_ne_zero hlogT_pos.ne' hT_pos.ne'
      have hsc : Integrable (fun t : ℝ ↦ gaussianWindow (t * Real.log T / T)) :=
        (integrable_gaussianWindow.comp_mul_right' hS_ne).congr
          (Filter.Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def]; congr 1; ring)
      exact (hsc.const_mul (T ^ (2 * κ + δ))).mono'
        ((((continuous_nearOneResonatorZeta X).norm.pow 2).mul
          (continuous_gaussianWindow.comp
            ((continuous_id.mul continuous_const).div_const T))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hR_pt_sq t) (gaussianWindow_nonneg _))
    refine integral_mono (hint1.const_mul (6 * Y) |>.mono'
      (((continuous_re_truncVonMangoldtSum Y σ).mul
        ((continuous_nearOneResonatorZeta X).norm.pow 2)).mul
        (continuous_gaussianWindow.comp
          ((continuous_id.mul continuous_const).div_const T))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (‖nearOneResonatorZeta X t‖)),
          abs_of_nonneg (gaussianWindow_nonneg _)]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hw_bd t) (sq_nonneg _))
          (gaussianWindow_nonneg _)).trans_eq (by ring)))
      (hint1.const_mul (6 * Y)) fun t ↦ by
        have hre := (le_abs_self _).trans (hw_bd t)
        calc (truncVonMangoldtSum Y σ t).re * ‖nearOneResonatorZeta X t‖ ^ 2 *
              gaussianWindow (t * Real.log T / T)
            ≤ 6 * Y * ‖nearOneResonatorZeta X t‖ ^ 2 *
                gaussianWindow (t * Real.log T / T) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hre (sq_nonneg _)) (gaussianWindow_nonneg _)
          _ = 6 * Y * (‖nearOneResonatorZeta X t‖ ^ 2 *
                gaussianWindow (t * Real.log T / T)) := by ring
  set L_thresh : ℝ := (L₂ / L₃) * ((Real.exp A - 1) / A * L₃ - 3 * x / 4)
  have hM2_div_M1 : L_thresh + (L₂ / L₃) * (x / 4) ≤ M2 / M1 := by
    have h1 := abs_sub_le_iff.mp hM1_diff
    have h2 := abs_sub_le_iff.mp hM2_diff
    have hE2_le : E2 ≤ (1 / 2) * S_log := by
      have hring : 2 * E2 = 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) := by dsimp only [E2]; ring
      linarith only [hring, he2_mul, hS_pos]
    have hI2_ge_2S : 2 * S_log ≤ I2 := by
      have hexp : 1 ≤ (Real.exp A - 1) / A := by
        rw [one_le_div hA]; linarith only [Real.add_one_le_exp A]
      have hL₂_eq : L₂ = (L₂ / L₃) * L₃ := by field_simp [hL₃_pos.ne']
      have h1_le : 1 ≤ L₂ / L₃ := (one_le_div hL₃_pos).mpr (by
        dsimp only [L₃]; rw [iterLog3_eq_log_iterLog2]
        linarith only [Real.log_le_sub_one_of_pos hL₂_pos])
      have hmain : 1 ≤ (Real.exp A - 1) / A * L₂ - C_p * L₃ := by
        have h_pos : (C_p + 1) * L₃ ≤ (Real.exp A - 1) / A * L₂ := by
          have hL_ge : L₂ ≤ (Real.exp A - 1) / A * L₂ :=
            (one_mul L₂).symm.trans_le (mul_le_mul_of_nonneg_right hexp hL₂_pos.le)
          have hx_le : (L₂ / L₃) * (x / 2) ≤ (L₂ / L₃) * L₃ :=
            mul_le_mul_of_nonneg_left (by linarith only [hx, hL₃_34]) (by positivity)
          linarith only [hL₃_bd, hL_ge, hL₂_eq, hx_le]
        linarith only [h_pos, hL₃_ge1]
      calc 2 * S_log ≤ 1 * I1 := by linarith only [hI1_ge]
        _ ≤ ((Real.exp A - 1) / A * L₂ - C_p * L₃) * I1 :=
            mul_le_mul_of_nonneg_right hmain (by linarith only [hI1_ge, hS_pos])
        _ ≤ I2 := hI2_ge
    have hdiv_eq : M2 / M1 = (2 * M2) / (2 * M1) := by ring
    have hpert : I2 / I1 - 1 / 2 ≤ M2 / M1 := by
      rw [hdiv_eq]
      have herr_eq : 6 * Y * E1 + E2 = 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) := by
        dsimp only [E1, E2]; ring
      exact div_sub_div_ge_of_perturbation (E₁ := E1) (E₂ := E2) (W := 6 * Y)
        (S := S_log) (η := 1 / 2)
        (by linarith only [h2.1, h2.2]) (by linarith only [h2M1_ge, hS_pos])
        (by linarith only [h1.1, h1.2]) (by linarith only [hI1_ge, hS_pos])
        hI2_le_6YI1 (by linarith only [hI2_ge_2S, hE2_le, hS_pos])
        (by positivity) (by positivity)
        (by positivity) hS_pos (by linarith only [hI1_ge, hS_pos])
        (by linarith only [herr_eq, he2_mul])
    have hI2_div : (Real.exp A - 1) / A * L₂ - C_p * L₃ ≤ I2 / I1 :=
      (le_div_iff₀ (by linarith only [hI1_ge, hS_pos])).mpr hI2_ge
    have hid : L_thresh + (L₂ / L₃) * (x / 4) =
        (Real.exp A - 1) / A * L₂ - (L₂ / L₃) * (x / 2) := by
      dsimp only [L_thresh]; field_simp [hL₃_pos.ne']; ring
    linarith only [hpert, hI2_div, hid, hL₃_bd, hL₃_ge1]
  -- Split `[T^β, T]` into `W_x` and `V_x` at `L_thresh`, with `W_x ⊆ largeLogDerivSet A β T x`.
  set g₁ : ℝ → ℝ := fun t ↦ ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)
  set g₂ : ℝ → ℝ := fun t ↦ (truncVonMangoldtSum Y σ t).re * g₁ t
  set I_seg : Set ℝ := Set.Icc (T ^ β) T
  set W_x : Set ℝ := {t ∈ I_seg | L_thresh ≤ (truncVonMangoldtSum Y σ t).re}
  set V_x : Set ℝ := I_seg \ W_x
  have hWx_meas : MeasurableSet W_x :=
    measurableSet_Icc.inter
      (measurableSet_le measurable_const (continuous_re_truncVonMangoldtSum Y σ).measurable)
  have hWx_sub : W_x ⊆ largeLogDerivSet A β T x := by
    intro t htW
    rw [mem_largeLogDerivSet_iff]
    refine ⟨htW.1, ?_⟩
    have hY_eq : Y = (Real.log T) ^ (20 / (1 / 4 : ℝ)) := by
      dsimp only [Y]; congr 1; norm_num
    have ht_ge_Y3 : Y + 3 ≤ t := by
      rw [hY_eq]; exact hYb_le.trans htW.1.1
    have hzf : IsZeroFreeRectZeta (sigmaNearOneZeta A T - 1 / 4) t
        ((Real.log T) ^ (20 / (1 / 4 : ℝ))) := by
      rw [← hY_eq]
      exact isZeroFreeRectZeta_of_riemannHypothesis hRH hσ₀_ge ht_ge_Y3
    have herr : ‖-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I) -
        truncVonMangoldtSum Y σ t‖ ≤ x / 4 := by
      have h0 := happ_pt t htW.1 hzf
      dsimp only [σ]; rwa [hY_eq]
    have hre_diff : |(truncVonMangoldtSum Y σ t).re -
        (-(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re)| ≤
        x / 4 := by
      have h1 : ((truncVonMangoldtSum Y σ t) -
          (-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I))).re =
          (truncVonMangoldtSum Y σ t).re -
            (-(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re) := by
        rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add]
      rw [← h1]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_sub_rev]
      exact herr
    have h1 := (abs_sub_le_iff.mp hre_diff).1
    have hL_diff : (L₂ / L₃) * ((Real.exp A - 1) / A * L₃ - x) =
        L_thresh - (L₂ / L₃) * (x / 4) := by
      dsimp only [L_thresh]; field_simp [hL₃_pos.ne']; ring
    have h1_le_ratio : 1 ≤ L₂ / L₃ := (one_le_div hL₃_pos).mpr (by
      dsimp only [L₃]; rw [iterLog3_eq_log_iterLog2]
      linarith only [Real.log_le_sub_one_of_pos hL₂_pos])
    have hx_nn : 0 ≤ x := hx.le
    have hmul_x : x ≤ (L₂ / L₃) * x := by nlinarith only [h1_le_ratio, hx_nn]
    have hL_mul : (L₂ / L₃) * L₃ = L₂ := div_mul_cancel₀ L₂ hL₃_pos.ne'
    have h_expand : (L₂ / L₃) * ((Real.exp A - 1) / A * L₃ - x) =
        (Real.exp A - 1) / A * L₂ - (L₂ / L₃) * x := by
      rw [mul_sub, mul_left_comm (L₂ / L₃), hL_mul]
    have ht_ge : L_thresh ≤ (truncVonMangoldtSum Y σ t).re := htW.2
    linarith only [h1, hL_diff, hmul_x, h_expand, ht_ge]
  have hg₁_cont : Continuous g₁ :=
    ((continuous_nearOneResonatorZeta X).norm.pow 2).mul
      (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
  have hg₂_cont : Continuous g₂ := (continuous_re_truncVonMangoldtSum Y σ).mul hg₁_cont
  have hM1_icc : ∫ t in I_seg, g₁ t = M1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTβ_le_T]
    rfl
  have hM2_icc : ∫ t in I_seg, g₂ t = M2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTβ_le_T]
    change ∫ t in T ^ β..T, (truncVonMangoldtSum Y σ t).re *
        (‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) =
      zetaResonatorMoment2 X Y σ β T
    rw [zetaResonatorMoment2_def]
    congr 1; ext t; ring
  have hWx_inter : I_seg ∩ W_x = W_x := Set.inter_eq_right.mpr fun _ ht ↦ ht.1
  have hM1_split : (∫ t in W_x, g₁ t) + (∫ t in V_x, g₁ t) = M1 := by
    rw [← hWx_inter, ← hM1_icc]
    exact MeasureTheory.integral_inter_add_sdiff hWx_meas hg₁_cont.continuousOn.integrableOn_Icc
  have hM2_split : (∫ t in W_x, g₂ t) + (∫ t in V_x, g₂ t) = M2 := by
    rw [← hWx_inter, ← hM2_icc]
    exact MeasureTheory.integral_inter_add_sdiff hWx_meas hg₂_cont.continuousOn.integrableOn_Icc
  have hVx_le : ∫ t in V_x, g₂ t ≤ L_thresh * ∫ t in V_x, g₁ t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (hg₂_cont.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset)
      ((hg₁_cont.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset).const_mul L_thresh)
      (measurableSet_Icc.diff hWx_meas) fun t htV ↦ ?_
    have hnot : ¬ L_thresh ≤ (truncVonMangoldtSum Y σ t).re := fun h ↦ htV.2 ⟨htV.1, h⟩
    dsimp only [g₂]
    exact mul_le_mul_of_nonneg_right (not_le.mp hnot).le
      (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))
  have hWx_ge : (L₂ / L₃) * (x / 4) * M1 ≤ ∫ t in W_x, g₂ t := by
    have h1 : L_thresh * M1 + (L₂ / L₃) * (x / 4) * M1 ≤ M2 := by
      have := (le_div_iff₀ hM1_pos).mp hM2_div_M1
      linarith only [this]
    have hWx1_nn : 0 ≤ ∫ t in W_x, g₁ t :=
      MeasureTheory.setIntegral_nonneg hWx_meas fun _ _ ↦
        mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _)
    have hL_nn : 0 ≤ L_thresh := by
      have h_exp : 1 ≤ (Real.exp A - 1) / A := by
        rw [one_le_div hA]; linarith only [Real.add_one_le_exp A]
      have h_L₂ : L₂ = (L₂ / L₃) * L₃ := by field_simp [hL₃_pos.ne']
      have h_div_nn : 0 ≤ L₂ / L₃ := by positivity
      have h_prod : L₂ ≤ (Real.exp A - 1) / A * L₂ :=
        (one_mul L₂).symm.trans_le (mul_le_mul_of_nonneg_right h_exp hL₂_pos.le)
      have h_lt_eq : L_thresh = (Real.exp A - 1) / A * L₂ - (L₂ / L₃) * (3 * x / 4) := by
        dsimp only [L_thresh]; field_simp [hL₃_pos.ne']
      have h_34 : (L₂ / L₃) * (3 * x / 4) ≤ (L₂ / L₃) * L₃ :=
        mul_le_mul_of_nonneg_left hL₃_34 h_div_nn
      linarith only [h_lt_eq, h_prod, h_L₂, h_34]
    have hL_mul : L_thresh * M1 =
        L_thresh * (∫ t in W_x, g₁ t) + L_thresh * (∫ t in V_x, g₁ t) := by
      rw [← hM1_split]; ring
    have hLWx_nn : 0 ≤ L_thresh * ∫ t in W_x, g₁ t := mul_nonneg hL_nn hWx1_nn
    linarith only [h1, hM2_split, hVx_le, hL_mul, hLWx_nn]
  have hvol_Wx_lt : MeasureTheory.volume W_x < ⊤ :=
    (measure_mono (show W_x ⊆ I_seg from fun _ ht ↦ ht.1)).trans_lt
      (by dsimp only [I_seg]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hWx_le : ∫ t in W_x, g₂ t ≤
      (6 * Y * T ^ (2 * κ + δ)) * (MeasureTheory.volume W_x).toReal := by
    have hpt : ∀ t ∈ W_x, ‖g₂ t‖ ≤ 6 * Y * T ^ (2 * κ + δ) := fun t _ ↦ by
      dsimp only [g₂, g₁]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg (‖nearOneResonatorZeta X t‖)),
        abs_of_nonneg (gaussianWindow_nonneg _), ← mul_assoc]
      calc |(truncVonMangoldtSum Y σ t).re| * ‖nearOneResonatorZeta X t‖ ^ 2 *
              gaussianWindow (t * Real.log T / T)
          ≤ (6 * Y) * T ^ (2 * κ + δ) * 1 :=
            mul_le_mul (mul_le_mul (hw_bd t) (hR_pt_sq t) (sq_nonneg _) (by positivity))
              (gaussianWindow_le_one _) (gaussianWindow_nonneg _) (by positivity)
        _ = 6 * Y * T ^ (2 * κ + δ) := by ring
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_Wx_lt hpt).trans_eq
        (by rw [MeasureTheory.measureReal_def])))
  have hvol_real_ge : T ^ (1 - (1 - β) * Real.exp (-x) - ε) ≤
      (MeasureTheory.volume W_x).toReal := by
    have hprod_le : (L₂ / L₃) * (x / 4) * ((1 / 2) * S_log) ≤
        (6 * Y * T ^ (2 * κ + δ)) * (MeasureTheory.volume W_x).toReal := by
      calc (L₂ / L₃) * (x / 4) * ((1 / 2) * S_log)
          ≤ (L₂ / L₃) * (x / 4) * M1 := by
            gcongr; linarith only [h2M1_ge, hS_pos]
        _ ≤ ∫ t in W_x, g₂ t := hWx_ge
        _ ≤ (6 * Y * T ^ (2 * κ + δ)) * (MeasureTheory.volume W_x).toReal := hWx_le
    have hcoeff_pos : 0 < 6 * Y * T ^ (2 * κ + δ) := by positivity
    have hdiv_ge : (L₂ / L₃) * (x / 4) * ((1 / 2) * S_log) / (6 * Y * T ^ (2 * κ + δ)) ≤
        (MeasureTheory.volume W_x).toReal := (div_le_iff₀' hcoeff_pos).mpr hprod_le
    have hfin_mul : 48 * (Real.log T) ^ (81 : ℝ) * L₃ ≤ x * L₂ * T ^ (ε / 2) :=
      ((div_le_iff₀ (by positivity)).mp hfin).trans_eq (one_mul _)
    have hpow_cmp : T ^ (1 - (1 - β) * Real.exp (-x) - ε) * (6 * Y * T ^ (2 * κ + δ)) ≤
        (L₂ / L₃) * (x / 4) * ((1 / 2) * S_log) := by
      have hexp_le : (1 - (1 - β) * Real.exp (-x) - ε) + (2 * κ + δ) ≤ 1 - ε / 2 := by
        linarith only [h2κδ_le]
      have hTp : T ^ (1 - (1 - β) * Real.exp (-x) - ε) * T ^ (2 * κ + δ) ≤
          T ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hT_pos]
        exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le hexp_le
      have hT1_eps : T ^ (1 - ε / 2) * T ^ (ε / 2) = T := by
        rw [← Real.rpow_add hT_pos]; norm_num
      have hlog81 : (Real.log T) ^ (80 : ℝ) * Real.log T = (Real.log T) ^ (81 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Real.log T)]
        rw [← Real.rpow_add hlogT_pos]; congr 1; norm_num
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 8 * L₃ * Real.log T)
      have hrewrite_lhs : T ^ (1 - (1 - β) * Real.exp (-x) - ε) *
          (6 * Y * T ^ (2 * κ + δ)) * (8 * L₃ * Real.log T) =
          (T ^ (1 - (1 - β) * Real.exp (-x) - ε) * T ^ (2 * κ + δ)) *
            (48 * (Real.log T) ^ (81 : ℝ) * L₃) := by
        dsimp only [Y]; rw [← hlog81]; ring
      have hrewrite_rhs : (L₂ / L₃) * (x / 4) * ((1 / 2) * S_log) * (8 * L₃ * Real.log T) =
          T * (x * L₂) := by
        dsimp only [S_log]; field_simp [hL₃_pos.ne', hlogT_pos.ne']; ring
      rw [hrewrite_lhs, hrewrite_rhs]
      calc (T ^ (1 - (1 - β) * Real.exp (-x) - ε) * T ^ (2 * κ + δ)) *
              (48 * (Real.log T) ^ (81 : ℝ) * L₃)
          ≤ T ^ (1 - ε / 2) * (x * L₂ * T ^ (ε / 2)) := by gcongr
        _ = (T ^ (1 - ε / 2) * T ^ (ε / 2)) * (x * L₂) := by ring
        _ = T * (x * L₂) := by rw [hT1_eps]
    refine ((le_div_iff₀ hcoeff_pos).mpr hpow_cmp).trans hdiv_ge
  calc ENNReal.ofReal (T ^ (1 - (1 - β) * Real.exp (-x) - ε))
      ≤ ENNReal.ofReal ((MeasureTheory.volume W_x).toReal) :=
        ENNReal.ofReal_le_ofReal hvol_real_ge
    _ = MeasureTheory.volume W_x := ENNReal.ofReal_toReal hvol_Wx_lt.ne
    _ ≤ MeasureTheory.volume (largeLogDerivSet A β T x) := measure_mono hWx_sub

end Papers.arxiv_2404_17250

end
