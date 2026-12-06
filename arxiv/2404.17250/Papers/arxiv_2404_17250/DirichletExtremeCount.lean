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

public import Papers.arxiv_2404_17250.DirichletNearOneOmega

import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Extreme-Value Character Count Lower Bound for `-L'/L` Under GRH

This module completes the formalization of Section 6 of Zhonghua Li and
Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`), proving Theorem 1.4 under
`GeneralizedRiemannHypothesis`, all under standard Lean axioms.

## Main declarations

- **Theorem 1.4**:
  - `card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis`: under
    `GeneralizedRiemannHypothesis`, for every `A > 0`, `x > 0`, and `ε > 0`, for all sufficiently
    large primes `q`, `((largeLogDerivFinset A q x).card : ℝ) ≥ (q : ℝ) ^ (1 - exp (-x) - ε)`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.4 (`\label{thm4}`, lines 214–220) and Section 6 (`\label{proofthm4}`, lines
    645–714, equations `\eqref{GRH approximate}`, `\eqref{Rchi1}`, `\eqref{S2S1J}`, `\eqref{1/2fq}`,
    `\eqref{jingWx}`).

## Formalization Notes

None in this module (the resonator weight repair from Sections 3 and 5 is inherited from
`Resonator`).
-/

public section

open Complex Real Filter Set Finset
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-- **Theorem 1.4**: assuming `GeneralizedRiemannHypothesis`, for every `A > 0`,
`x > 0`, and `ε > 0`, for all sufficiently large primes `q`,
`((largeLogDerivFinset A q x).card : ℝ) ≥ (q : ℝ) ^ (1 - exp (-x) - ε)`. -/
theorem card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) {A x ε : ℝ}
    (hA : 0 < A) (hx : 0 < x) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        (q : ℝ) ^ (1 - Real.exp (-x) - ε) ≤ ((largeLogDerivFinset A q x).card : ℝ) := by
  classical
  set ε' : ℝ := min ε (min (x / 2) 1)
  have hε'_pos : 0 < ε' := lt_min hε (lt_min (by linarith) zero_lt_one)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_x2 : ε' ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_1 : ε' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set η : ℝ := ε' / 16
  have hη_pos : 0 < η := by positivity
  set κ : ℝ := (1 / 2) * Real.exp (-x + η)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hexp_lt1 : Real.exp (-x + η) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [η]; linarith)
  have h2κ_lt1 : 2 * κ < 1 := by
    have h1 : 2 * κ = Real.exp (-x + η) := by dsimp only [κ]; ring
    linarith
  set δ : ℝ := min ((1 - 2 * κ) / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have h2κδ_lt1 : 2 * κ + δ < 1 := by
    have : δ ≤ (1 - 2 * κ) / 2 := min_le_left _ _
    linarith
  have h2κδ_le : 2 * κ + δ ≤ Real.exp (-x) + ε / 2 := by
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
    have h2κ_eq : 2 * κ = Real.exp (-x + η) := by dsimp only [κ]; ring
    dsimp only [η] at hexp_diff'
    linarith only [h2κ_eq, hexp_diff', hδ_le, hε'_le_ε]
  obtain ⟨C_p, hC_p, U₁, hU₁, hprime⟩ :=
    exists_abs_sum_prime_nearOneResonatorCoeff_sub_le hA hκ_pos le_rfl
  obtain ⟨U₂, hU₂, hres_sq⟩ := exists_tsum_nearOneResonatorCoeff_sq_le hκ_pos le_rfl hδ_pos
  obtain ⟨q_app, hq_app, happ⟩ :=
    exists_approx_err_le_of_isZeroFreeRectDirichlet (A := A) (ε := 1 / 4) (η_err := x / 4)
      hA (by norm_num) le_rfl (by linarith)
  set rem_exp : ℝ := 1 - (2 * κ + δ)
  have hrem_pos : 0 < rem_exp := by dsimp only [rem_exp]; linarith
  have hlim_err1 : Tendsto (fun u : ℝ ↦ u ^ (2 * κ + δ) / (u - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ (-rem_exp)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hrem_pos
    have h2 : Tendsto (fun u : ℝ ↦ u / (u - 1)) atTop (𝓝 1) := by
      have heq : (fun u : ℝ ↦ u / (u - 1)) =ᶠ[atTop] fun u : ℝ ↦ (1 - u⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : u ≠ 0 := by linarith
        have hsub : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu0]
        rw [hsub, inv_div]
      rw [tendsto_congr' heq]
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    have heq : (fun u : ℝ ↦ u ^ (2 * κ + δ) / (u - 1)) =ᶠ[atTop]
        fun u : ℝ ↦ u ^ (-rem_exp) * (u / (u - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hu1 : u - 1 ≠ 0 := by linarith
      have hp : u ^ (2 * κ + δ) / u = u ^ (-rem_exp) := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos]; congr 1; dsimp only [rem_exp]; ring
      calc u ^ (2 * κ + δ) / (u - 1) = (u ^ (2 * κ + δ) / u) * (u / (u - 1)) := by
            field_simp [hu_pos.ne', hu1]
        _ = u ^ (-rem_exp) * (u / (u - 1)) := by rw [hp]
    rw [tendsto_congr' heq]
    simpa only [zero_mul] using h1.mul h2
  have hlim_err2 : Tendsto (fun u : ℝ ↦
      (Real.log u) ^ (160 : ℝ) * u ^ (2 * κ + δ) / (u - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (160 : ℝ) / u ^ rem_exp) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 160 hrem_pos
    have h2 : Tendsto (fun u : ℝ ↦ u / (u - 1)) atTop (𝓝 1) := by
      have heq : (fun u : ℝ ↦ u / (u - 1)) =ᶠ[atTop] fun u : ℝ ↦ (1 - u⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : u ≠ 0 := by linarith
        have hsub : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu0]
        rw [hsub, inv_div]
      rw [tendsto_congr' heq]
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    have heq : (fun u : ℝ ↦ (Real.log u) ^ (160 : ℝ) * u ^ (2 * κ + δ) / (u - 1)) =ᶠ[atTop]
        fun u : ℝ ↦ ((Real.log u) ^ (160 : ℝ) / u ^ rem_exp) * (u / (u - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hu1 : u - 1 ≠ 0 := by linarith
      have hp : u ^ (2 * κ + δ) / u = (u ^ rem_exp)⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; dsimp only [rem_exp]; ring
      calc (Real.log u) ^ (160 : ℝ) * u ^ (2 * κ + δ) / (u - 1)
          = ((Real.log u) ^ (160 : ℝ) * (u ^ (2 * κ + δ) / u)) * (u / (u - 1)) := by
            field_simp [hu_pos.ne', hu1]
        _ = ((Real.log u) ^ (160 : ℝ) / u ^ rem_exp) * (u / (u - 1)) := by rw [hp]; ring
    rw [tendsto_congr' heq]
    simpa only [zero_mul] using h1.mul h2
  have h1_lt_eee : (1 : ℝ) < Real.exp (Real.exp (Real.exp 1)) :=
    Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  have hlim_final : Tendsto (fun u : ℝ ↦
      (16 * (Real.log u) ^ (160 : ℝ) * iterLog3 u) / (x * iterLog2 u * u ^ (ε / 2)))
      atTop (𝓝 0) := by
    have hlog161 : Tendsto (fun u : ℝ ↦
        (16 / x) * ((Real.log u) ^ (161 : ℝ) / u ^ (ε / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop 161 (by positivity : 0 < ε / 2)).const_mul (16 / x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog161 ?_ ?_
    · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with u hu
      have hL₂_e : Real.exp 1 ≤ iterLog2 u := by
        have h1 := Real.log_le_log (Real.exp_pos _) hu.le
        rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        simpa only [iterLog2_def] using h2
      have hL₂_ge1 : 1 ≤ iterLog2 u := (Real.one_le_exp zero_le_one).trans hL₂_e
      have hL₃_nn : 0 ≤ iterLog3 u := by
        rw [iterLog3_eq_log_iterLog2]; exact Real.log_nonneg hL₂_ge1
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (h1_lt_eee.le.trans hu.le)
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu.le
      positivity
    · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu.le
      have hlog_pos : 0 < Real.log u := Real.log_pos (h1_lt_eee.trans hu)
      have hL₂_e : Real.exp 1 ≤ iterLog2 u := by
        have h1 := Real.log_le_log (Real.exp_pos _) hu.le
        rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        simpa only [iterLog2_def] using h2
      have hL₂_ge1 : 1 ≤ iterLog2 u := (Real.one_le_exp zero_le_one).trans hL₂_e
      have hL₂_pos : 0 < iterLog2 u := lt_of_lt_of_le (Real.exp_pos 1) hL₂_e
      have hL₂_le : iterLog2 u ≤ Real.log u := by
        rw [iterLog2_def]; linarith only [Real.log_le_sub_one_of_pos hlog_pos]
      have hlog_ge1 : 1 ≤ Real.log u := hL₂_ge1.trans hL₂_le
      have hL₃_le_log : iterLog3 u ≤ Real.log u := by
        calc iterLog3 u ≤ iterLog2 u := by
              rw [iterLog3_eq_log_iterLog2]
              linarith only [Real.log_le_sub_one_of_pos hL₂_pos]
          _ ≤ Real.log u := hL₂_le
      have hnum_le :
          16 * (Real.log u) ^ (160 : ℝ) * iterLog3 u ≤ 16 * (Real.log u) ^ (161 : ℝ) := by
        calc 16 * (Real.log u) ^ (160 : ℝ) * iterLog3 u
            ≤ 16 * (Real.log u) ^ (160 : ℝ) * (Real.log u) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left hL₃_le_log (by positivity)
          _ = 16 * (Real.log u) ^ (161 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hlog_pos]; congr 2; norm_num
      have hden_ge : x * 1 * u ^ (ε / 2) ≤ x * iterLog2 u * u ^ (ε / 2) := by gcongr
      calc (16 * (Real.log u) ^ (160 : ℝ) * iterLog3 u) / (x * iterLog2 u * u ^ (ε / 2))
          ≤ (16 * (Real.log u) ^ (161 : ℝ)) / (x * u ^ (ε / 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
        _ = (16 / x) * ((Real.log u) ^ (161 : ℝ) / u ^ (ε / 2)) := by ring
  have hev_e1 : ∀ᶠ u : ℝ in atTop, u ^ (2 * κ + δ) / (u - 1) ≤ 1 / 2 :=
    hlim_err1.eventually (ge_mem_nhds (by norm_num))
  have hev_e2 : ∀ᶠ u : ℝ in atTop,
      (Real.log u) ^ (160 : ℝ) * u ^ (2 * κ + δ) / (u - 1) ≤ 1 / 2 :=
    hlim_err2.eventually (ge_mem_nhds (by norm_num))
  have hev_fin : ∀ᶠ u : ℝ in atTop,
      (16 * (Real.log u) ^ (160 : ℝ) * iterLog3 u) / (x * iterLog2 u * u ^ (ε / 2)) ≤ 1 :=
    hlim_final.eventually (ge_mem_nhds zero_lt_one)
  have hev_Xu : ∀ᶠ u : ℝ in atTop, κ * Real.log u * iterLog2 u < u := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ) / u) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        tendsto_log_rpow_div_rpow_atTop (2 : ℝ) zero_lt_one
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / κ))] with u hu hrat
    have hu_pos : 0 < u := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    have hL₂_le : iterLog2 u ≤ Real.log u := by
      rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have h2 : (Real.log u) ^ (2 : ℝ) < (1 / κ) * u := (div_lt_iff₀ hu_pos).mp hrat
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h2
    calc κ * Real.log u * iterLog2 u ≤ κ * Real.log u * Real.log u := by gcongr
      _ = κ * (Real.log u) ^ 2 := by ring
      _ < κ * ((1 / κ) * u) := mul_lt_mul_of_pos_left h2 hκ_pos
      _ = u := by field_simp [hκ_pos.ne']
  have hev_L₃_bd : ∀ᶠ u : ℝ in atTop,
      (C_p + 1) * iterLog3 u ≤ (iterLog2 u / iterLog3 u) * (x / 2) ∧ 3 * x / 4 ≤ iterLog3 u := by
    filter_upwards [tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_iterLog3_atTop.eventually (eventually_ge_atTop (max 1 (3 * x / 4))),
      tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop.eventually
        (ge_mem_nhds (by positivity : 0 < (x / 2) / (C_p + 1)))]
      with u hL₂_ge1 hL₃_max hratio
    have hL₂_pos : 0 < iterLog2 u := by linarith only [hL₂_ge1]
    have hL₃_ge1 : 1 ≤ iterLog3 u := (le_max_left _ _).trans hL₃_max
    have hL₃_34 : 3 * x / 4 ≤ iterLog3 u := (le_max_right _ _).trans hL₃_max
    have hL₃_pos : 0 < iterLog3 u := by linarith only [hL₃_ge1]
    have hden_pos : 0 < iterLog2 u / iterLog3 u := div_pos hL₂_pos hL₃_pos
    have h1 : iterLog3 u ≤ ((x / 2) / (C_p + 1)) * (iterLog2 u / iterLog3 u) :=
      (div_le_iff₀ hden_pos).mp hratio
    refine ⟨?_, hL₃_34⟩
    calc (C_p + 1) * iterLog3 u
        ≤ (C_p + 1) * (((x / 2) / (C_p + 1)) * (iterLog2 u / iterLog3 u)) := by gcongr
      _ = (iterLog2 u / iterLog3 u) * (x / 2) := by field_simp [(by positivity : C_p + 1 ≠ 0)]
  set U_floor : ℝ := max (Real.exp (Real.exp (Real.exp 1))) (max U₁ U₂)
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop U_floor).and
      (hev_e1.and (hev_e2.and (hev_fin.and (hev_Xu.and hev_L₃_bd)))))
  set q₀ : ℕ := max q_app (max 3 (Nat.ceil U₀))
  refine ⟨q₀, le_trans (le_max_left 3 _) (le_max_right _ _), fun {q} _ hq hq_pr ↦ ?_⟩
  have hq_app_le : q_app ≤ q := (le_max_left _ _).trans hq
  have hq_ge_U₀ : U₀ ≤ (q : ℝ) :=
    (Nat.le_ceil U₀).trans
      (by exact_mod_cast (le_max_right 3 _).trans ((le_max_right _ _).trans hq))
  obtain ⟨hq_fl, he1, he2, hfin, hXq, hL₃_bd, hL₃_34⟩ := hU₀ (q : ℝ) hq_ge_U₀
  have hq_eee : Real.exp (Real.exp (Real.exp 1)) ≤ (q : ℝ) := (le_max_left _ _).trans hq_fl
  have hq_U₁ : U₁ ≤ (q : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hq_fl
  have hq_U₂ : U₂ ≤ (q : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hq_fl
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  set L₂ : ℝ := iterLog2 (q : ℝ)
  set L₃ : ℝ := iterLog3 (q : ℝ)
  set σ : ℝ := sigmaNearOneDirichlet A q
  set X : ℝ := κ * Real.log (q : ℝ) * L₂
  set Y : ℝ := (Real.log (q : ℝ)) ^ (80 : ℝ)
  have hL₂_e : Real.exp 1 ≤ L₂ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hq_eee
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    dsimp only [L₂]; rw [iterLog2_def]; exact h2
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos 1) hL₂_e
  have hL₃_ge1 : 1 ≤ L₃ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_e
    rw [Real.log_exp] at h1
    dsimp only [L₃]; rw [iterLog3_eq_log_iterLog2]; exact h1
  have hL₃_pos : 0 < L₃ := by linarith
  obtain ⟨hσ₀_ge, hY_ge3, happ_pt⟩ := happ hq_app_le hq_pr
  have hσ_nn : 0 ≤ σ := by
    have : 0 ≤ σ - 1 / 4 := by dsimp only [σ]; linarith
    linarith
  have hYsq_eq : Y ^ 2 = (Real.log (q : ℝ)) ^ (160 : ℝ) := by
    dsimp only [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogq_pos.le]; congr 1; norm_num
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hXY : X ≤ Y := by
    have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have h1 : Real.exp 1 ≤ (q : ℝ) :=
        (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hq_eee
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hL₂_le : L₂ ≤ Real.log (q : ℝ) := by
      dsimp only [L₂]; rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlogq_pos]
    have hκ_le1 : κ ≤ 1 := by dsimp only [κ]; linarith
    calc X ≤ 1 * Real.log (q : ℝ) * Real.log (q : ℝ) := by dsimp only [X]; gcongr
      _ = (Real.log (q : ℝ)) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hlogq_ge1 (by norm_num)
  set R_max : ℝ := ∑' n : ℕ, nearOneResonatorCoeff X n
  have hR_max_sq : R_max ^ 2 ≤ (q : ℝ) ^ (2 * κ + δ) :=
    hres_sq (q : ℝ) hq_U₂ κ ⟨le_rfl, le_rfl⟩
  set G_star : Finset (DirichletCharacter ℂ q) := nonprincipalFinset q
  set S1 : ℝ := dirichletResonatorMoment1 q X
  set S2 : ℝ := dirichletResonatorMoment2 q X Y σ
  set S1_star : ℝ := dirichletResonatorSubsetMoment1 G_star X
  set S2_star : ℝ := dirichletResonatorSubsetMoment2 G_star X Y σ
  have hcomp_eq : Finset.univ \ G_star = {1} := by
    ext χ
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, G_star, mem_nonprincipalFinset,
      ne_eq, not_not, Finset.mem_singleton]
  have hS1_sub : S1 - S1_star = ‖nearOneResonatorDirichlet X (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
    dsimp only [S1, S1_star]
    rw [dirichletResonatorMoment1_def, dirichletResonatorSubsetMoment1_def,
      ← Finset.sum_sdiff (Finset.subset_univ G_star), hcomp_eq, Finset.sum_singleton]
    ring
  have hS1_diff : S1 - S1_star ≤ ((q : ℝ) - 1) / 2 := by
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rw [hS1_sub]
    calc ‖nearOneResonatorDirichlet X (1 : DirichletCharacter ℂ q)‖ ^ 2
        ≤ (q : ℝ) ^ (2 * κ + δ) :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorDirichlet_le X 1) 2).trans
            hR_max_sq
      _ ≤ ((q : ℝ) - 1) / 2 := ((div_le_iff₀ hq1_pos).mp he1).trans_eq (by ring)
  have hS1_ge : (q : ℝ) - 1 ≤ S1 := by
    have h1 : (q.totient : ℝ) ≤ S1 := dirichletResonatorMoment1_ge_totient q X
    rw [Nat.totient_prime hq_pr, Nat.cast_sub hq_pr.one_lt.le, Nat.cast_one] at h1
    exact h1
  have hS1_star_ge : ((q : ℝ) - 1) / 2 ≤ S1_star := by linarith
  have hS1_star_pos : 0 < S1_star := by linarith
  have hS1_star_le_S1 : S1_star ≤ S1 := dirichletResonatorSubsetMoment1_le_moment1 G_star X
  have hS2_sub : S2 - S2_star =
      (truncVonMangoldtTwistSum (1 : DirichletCharacter ℂ q) Y σ 0).re *
        ‖nearOneResonatorDirichlet X (1 : DirichletCharacter ℂ q)‖ ^ 2 := by
    dsimp only [S2, S2_star]
    rw [dirichletResonatorMoment2_def, dirichletResonatorSubsetMoment2_def,
      ← Finset.sum_sdiff (Finset.subset_univ G_star), hcomp_eq, Finset.sum_singleton]
    ring
  have hS2_diff : S2 - S2_star ≤ ((q : ℝ) - 1) / 2 := by
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rw [hS2_sub]
    have hre_bd : (truncVonMangoldtTwistSum (1 : DirichletCharacter ℂ q) Y σ 0).re ≤ Y ^ 2 := by
      have hY_ge3' : 3 ≤ Y := by convert hY_ge3 using 2; norm_num
      exact (Complex.re_le_norm _).trans (norm_truncVonMangoldtTwistSum_le_sq 1 hY_ge3' hσ_nn 0)
    have hr_bd : ‖nearOneResonatorDirichlet X (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤
        (q : ℝ) ^ (2 * κ + δ) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorDirichlet_le X 1) 2).trans hR_max_sq
    calc (truncVonMangoldtTwistSum (1 : DirichletCharacter ℂ q) Y σ 0).re *
            ‖nearOneResonatorDirichlet X (1 : DirichletCharacter ℂ q)‖ ^ 2
        ≤ Y ^ 2 * (q : ℝ) ^ (2 * κ + δ) := mul_le_mul hre_bd hr_bd (sq_nonneg _) (sq_nonneg Y)
      _ = (Real.log (q : ℝ)) ^ (160 : ℝ) * (q : ℝ) ^ (2 * κ + δ) := by rw [hYsq_eq]
      _ ≤ ((q : ℝ) - 1) / 2 := ((div_le_iff₀ hq1_pos).mp he2).trans_eq (by ring)
  have hprime_q := hprime (q : ℝ) hq_U₁ κ ⟨le_rfl, le_rfl⟩
  have hP_ge : (Real.exp A - 1) / A * L₂ - C_p * L₃ ≤
      ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p := by
    have h1 := (abs_sub_le_iff.mp hprime_q).2
    dsimp only [L₂, L₃, σ, X] at *
    rw [sigmaNearOneDirichlet_def, iterLog2_def, iterLog3_eq_log_iterLog2, iterLog2_def] at *
    linarith only [h1]
  have hS1_pos : 0 < S1 := by linarith only [hS1_ge, hq_gt1]
  have hS2_ge_PS1 : ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1 ≤ S2 := by
    calc ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1
        ≤ (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
            (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) * S1 :=
          mul_le_mul_of_nonneg_right hP_ge hS1_pos.le
      _ ≤ S2 := dirichletResonatorMoment2_ge_prime_sum_mul_moment1 hq_pr hX_pos hXY hXq σ
  set L_thresh : ℝ := (L₂ / L₃) * ((Real.exp A - 1) / A * L₃ - 3 * x / 4)
  have hS2_div_S1 : L_thresh + (L₂ / L₃) * (x / 4) ≤ S2_star / S1_star := by
    have hstep : (Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃ ≤ S2_star / S1_star := by
      rw [le_div_iff₀ hS1_star_pos]
      have hnonneg : 0 ≤ (Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃ := by
        have h_exp : 1 ≤ (Real.exp A - 1) / A := by
          rw [one_le_div hA]; linarith only [Real.add_one_le_exp A]
        have h_L₂ : L₂ = (L₂ / L₃) * L₃ := by field_simp [hL₃_pos.ne']
        have h_div_nn : 0 ≤ L₂ / L₃ := by positivity
        have h_prod : L₂ ≤ (Real.exp A - 1) / A * L₂ :=
          (one_mul L₂).symm.trans_le (mul_le_mul_of_nonneg_right h_exp hL₂_pos.le)
        have h_rhs : (L₂ / L₃) * (x / 2) ≤ (L₂ / L₃) * L₃ :=
          mul_le_mul_of_nonneg_left (by linarith only [hx, hL₃_34]) h_div_nn
        linarith only [hL₃_bd, h_prod, h_L₂, h_rhs]
      have hprod_le : ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1_star ≤
          ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1 :=
        mul_le_mul_of_nonneg_left hS1_star_le_S1 hnonneg
      calc ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1_star
          ≤ ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1 := hprod_le
        _ = ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1 - L₃ * S1 := by ring
        _ ≤ S2 - 1 * ((q : ℝ) - 1) :=
            sub_le_sub hS2_ge_PS1
              (mul_le_mul hL₃_ge1 hS1_ge (by linarith only [hq_gt1]) (by positivity))
        _ ≤ S2_star := by linarith only [hS2_diff, hq_gt1]
    have hid : L_thresh + (L₂ / L₃) * (x / 4) =
        (Real.exp A - 1) / A * L₂ - (L₂ / L₃) * (x / 2) := by
      dsimp only [L_thresh]; field_simp [hL₃_pos.ne']; ring
    linarith only [hstep, hid, hL₃_bd]
  -- Split `G_star` into `W_x` and `V_x` at `L_thresh`, with `W_x ⊆ largeLogDerivFinset A q x`.
  set W_x : Finset (DirichletCharacter ℂ q) :=
    @Finset.filter (DirichletCharacter ℂ q)
      (fun χ ↦ L_thresh ≤ (truncVonMangoldtTwistSum χ Y σ 0).re)
      (Classical.decPred _) G_star
  set V_x : Finset (DirichletCharacter ℂ q) := G_star \ W_x
  have hWx_sub : W_x ⊆ largeLogDerivFinset A q x := by
    intro χ hχW
    have hχ_mem := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hχW
    have hχ_ne : χ ≠ 1 := mem_nonprincipalFinset.mp hχ_mem.1
    rw [mem_largeLogDerivFinset]
    have hzf : IsZeroFreeRectDirichlet χ (sigmaNearOneDirichlet A q - 1 / 4) 0
        ((Real.log (q : ℝ)) ^ (20 / (1 / 4 : ℝ))) := by
      have hY_eq : Y = (Real.log (q : ℝ)) ^ (20 / (1 / 4 : ℝ)) := by
        dsimp only [Y]; congr 1; norm_num
      rw [← hY_eq]
      exact isZeroFreeRectDirichlet_of_riemannHypothesis (@hGRH q _ χ) hχ_ne hσ₀_ge 0 Y
    have herr : ‖-logDeriv χ.LFunction (σ : ℂ) - truncVonMangoldtTwistSum χ Y σ 0‖ ≤ x / 4 := by
      have hY_eq : Y = (Real.log (q : ℝ)) ^ (20 / (1 / 4 : ℝ)) := by
        dsimp only [Y]; congr 1; norm_num
      have h0 := happ_pt χ hχ_ne hzf
      dsimp only [σ]; rwa [hY_eq]
    have hre_diff : |(truncVonMangoldtTwistSum χ Y σ 0).re -
        (-(logDeriv χ.LFunction (σ : ℂ)).re)| ≤ x / 4 := by
      have h1 : ((truncVonMangoldtTwistSum χ Y σ 0) -
          (-logDeriv χ.LFunction (σ : ℂ))).re =
          (truncVonMangoldtTwistSum χ Y σ 0).re -
            (-(logDeriv χ.LFunction (σ : ℂ)).re) := by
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
    have hχ_ge : L_thresh ≤ (truncVonMangoldtTwistSum χ Y σ 0).re := hχ_mem.2
    linarith only [h1, hL_diff, hmul_x, h_expand, hχ_ge]
  have hWx_sub_G : W_x ⊆ G_star := Finset.filter_subset _ G_star
  have hS1_eq : S1_star =
      (∑ χ ∈ W_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2) +
        (∑ χ ∈ V_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2) := by
    dsimp only [S1_star, V_x]
    rw [dirichletResonatorSubsetMoment1_def]
    exact (Finset.sum_sdiff hWx_sub_G).symm.trans (add_comm _ _)
  have hS2_eq : S2_star =
      (∑ χ ∈ W_x, (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2) +
        (∑ χ ∈ V_x,
          (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2) := by
    dsimp only [S2_star, V_x]
    rw [dirichletResonatorSubsetMoment2_def]
    exact (Finset.sum_sdiff hWx_sub_G).symm.trans (add_comm _ _)
  have hVx_le : ∑ χ ∈ V_x,
      (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤
      L_thresh * ∑ χ ∈ V_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχV ↦ ?_
    obtain ⟨hχG, hχnotW⟩ := Finset.mem_sdiff.mp hχV
    have hnot : ¬ L_thresh ≤ (truncVonMangoldtTwistSum χ Y σ 0).re := fun h ↦
      hχnotW ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hχG, h⟩)
    exact mul_le_mul_of_nonneg_right (not_le.mp hnot).le (sq_nonneg _)
  have hWx_ge : (L₂ / L₃) * (x / 4) * S1_star ≤
      ∑ χ ∈ W_x, (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
    have h1 : L_thresh * S1_star + (L₂ / L₃) * (x / 4) * S1_star ≤ S2_star := by
      have := (le_div_iff₀ hS1_star_pos).mp hS2_div_S1
      linarith only [this]
    have hWx_nn : 0 ≤ ∑ χ ∈ W_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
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
    have hLWx_nn : 0 ≤ L_thresh * ∑ χ ∈ W_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2 :=
      mul_nonneg hL_nn hWx_nn
    have hL_mul : L_thresh * S1_star =
        L_thresh * (∑ χ ∈ W_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2) +
          L_thresh * (∑ χ ∈ V_x, ‖nearOneResonatorDirichlet X χ‖ ^ 2) := by
      rw [hS1_eq]; ring
    linarith only [h1, hS2_eq, hVx_le, hLWx_nn, hL_mul]
  have hWx_le : ∑ χ ∈ W_x,
      (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤
      (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) * (W_x.card : ℝ) := by
    have hY_ge3' : 3 ≤ Y := by convert hY_ge3 using 2; norm_num
    calc ∑ χ ∈ W_x, (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2
        ≤ ∑ _χ ∈ W_x, (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          have hre_bd : (truncVonMangoldtTwistSum χ Y σ 0).re ≤ Y ^ 2 :=
            (Complex.re_le_norm _).trans (norm_truncVonMangoldtTwistSum_le_sq χ hY_ge3' hσ_nn 0)
          have hr_bd : ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤ (q : ℝ) ^ (2 * κ + δ) :=
            (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorDirichlet_le X χ) 2).trans
              hR_max_sq
          exact mul_le_mul hre_bd hr_bd (sq_nonneg _) (sq_nonneg Y)
      _ = (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) * (W_x.card : ℝ) := by simp [mul_comm]
  have hcard_Wx_ge : (q : ℝ) ^ (1 - Real.exp (-x) - ε) ≤ (W_x.card : ℝ) := by
    have hq_half_le : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      linarith only [this]
    have hprod_le : (L₂ / L₃) * (x / 4) * ((q : ℝ) / 4) ≤
        (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) * (W_x.card : ℝ) := by
      calc (L₂ / L₃) * (x / 4) * ((q : ℝ) / 4)
          ≤ (L₂ / L₃) * (x / 4) * S1_star := by
            gcongr; linarith only [hq_half_le, hS1_star_ge]
        _ ≤ ∑ χ ∈ W_x, (truncVonMangoldtTwistSum χ Y σ 0).re *
              ‖nearOneResonatorDirichlet X χ‖ ^ 2 := hWx_ge
        _ ≤ (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) * (W_x.card : ℝ) := hWx_le
    have hcoeff_pos : 0 < Y ^ 2 * (q : ℝ) ^ (2 * κ + δ) := by positivity
    have hdiv_ge : (L₂ / L₃) * (x / 4) * ((q : ℝ) / 4) / (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) ≤
        (W_x.card : ℝ) := (div_le_iff₀' hcoeff_pos).mpr hprod_le
    have hfin_mul : 16 * (Real.log (q : ℝ)) ^ (160 : ℝ) * L₃ ≤ x * L₂ * (q : ℝ) ^ (ε / 2) :=
      ((div_le_iff₀ (by positivity)).mp hfin).trans_eq (one_mul _)
    have hpow_cmp : (q : ℝ) ^ (1 - Real.exp (-x) - ε) * (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) ≤
        (L₂ / L₃) * (x / 4) * ((q : ℝ) / 4) := by
      have hexp_le : (1 - Real.exp (-x) - ε) + (2 * κ + δ) ≤ 1 - ε / 2 := by
        linarith only [h2κδ_le]
      have hqp : (q : ℝ) ^ (1 - Real.exp (-x) - ε) * (q : ℝ) ^ (2 * κ + δ) ≤
          (q : ℝ) ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
      have hq1_eps : (q : ℝ) ^ (1 - ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 16 * L₃)
      have hrewrite_lhs : (q : ℝ) ^ (1 - Real.exp (-x) - ε) *
          (Y ^ 2 * (q : ℝ) ^ (2 * κ + δ)) * (16 * L₃) =
          ((q : ℝ) ^ (1 - Real.exp (-x) - ε) * (q : ℝ) ^ (2 * κ + δ)) *
            (16 * (Real.log (q : ℝ)) ^ (160 : ℝ) * L₃) := by
        rw [hYsq_eq]; ring
      have hrewrite_rhs : (L₂ / L₃) * (x / 4) * ((q : ℝ) / 4) * (16 * L₃) =
          (q : ℝ) * (x * L₂) := by
        field_simp [hL₃_pos.ne']; ring
      rw [hrewrite_lhs, hrewrite_rhs]
      calc ((q : ℝ) ^ (1 - Real.exp (-x) - ε) * (q : ℝ) ^ (2 * κ + δ)) *
              (16 * (Real.log (q : ℝ)) ^ (160 : ℝ) * L₃)
          ≤ (q : ℝ) ^ (1 - ε / 2) * (x * L₂ * (q : ℝ) ^ (ε / 2)) := by gcongr
        _ = ((q : ℝ) ^ (1 - ε / 2) * (q : ℝ) ^ (ε / 2)) * (x * L₂) := by ring
        _ = (q : ℝ) * (x * L₂) := by rw [hq1_eps]
    refine ((le_div_iff₀ hcoeff_pos).mpr hpow_cmp).trans hdiv_ge
  have hcard_mono : (W_x.card : ℝ) ≤ ((largeLogDerivFinset A q x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hWx_sub
  exact hcard_Wx_ge.trans hcard_mono

end Papers.arxiv_2404_17250

end
