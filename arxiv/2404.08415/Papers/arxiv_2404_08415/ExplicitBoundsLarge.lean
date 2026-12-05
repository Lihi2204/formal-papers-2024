module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.ExplicitBoundsLargeAux

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-$z_0$ Airy Residual Bounds (`arXiv:2404.08415`)

Uniform large-$z_0$ ($z_0 = a_1 + B(j + 1)t \ge 2$) domination bounds for the cleared Taylor-5
recurrence residual of `tildeX` ($\eta = 0$, $\sigma = -1$) and `hatX`
($\eta > \frac{(k+2)^2}{72(k-1)^2}$, $\sigma = 1$) in Section 3.3 of `arXiv:2404.08415v1`.

For $z_0 \ge 2$, $\mathrm{Ai}'(z_0) \sim -\sqrt{z_0}\,\mathrm{Ai}(z_0)$ and the Taylor-5 remainder
and pure-difference polynomials are dominated by $t^\delta$ times the dominant
$(t^{7/2} + j^{7/2}t^{15/2})$ (`tildeX`) or $(t^{7/2} + j^{7/2}t^{15/2} + j^{11/2}t^{21/2})$
(`hatX`) terms, where $\delta = \min(1/7, 3\varepsilon/2) > 0$.

## Main declarations

- `tilde_large_z0_residual_le`, `hat_large_z0_residual_ge`: large-$z_0$ recurrence inequalities
  for `tildeX` ($j \le i^{2/3 - \varepsilon}$) and `hatX` ($j \le i^{1 - \varepsilon}$).
-/

public section

namespace Papers.arxiv_2404_08415

private lemma abs_deriv_airyAi_le_large {k : ℕ} (hk : 2 ≤ k) {j t : ℝ}
    (hj0 : 0 ≤ j) (_ht0 : 0 ≤ t)
    (hz₀_ge2 : 2 ≤ airyLargestRoot + airyScaleB k * (j + 1) * t)
    (hz₀_le : airyLargestRoot + airyScaleB k * (j + 1) * t ≤ 2 * airyScaleB k * j * t) :
    let B := airyScaleB k
    let z₀ := airyLargestRoot + B * (j + 1) * t
    |deriv Real.airyAi z₀| ≤
      2 * Real.sqrt (2 * B) * (j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.airyAi z₀ := by
  intro B z₀
  have hB_pos : 0 < B := airyScaleB_pos hk
  have hz₀_nn : 0 ≤ z₀ := by linarith
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz₀_nn
  have h1 := abs_deriv_airyAi_le_two_sqrt_mul hz₀_ge2
  have h2 : Real.sqrt z₀ ≤ Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    have heq : 2 * B * j * t = (2 * B) * (j * t) := by ring
    calc Real.sqrt z₀ ≤ Real.sqrt (2 * B * (j * t)) := Real.sqrt_le_sqrt (heq ▸ hz₀_le)
      _ = Real.sqrt (2 * B) * (Real.sqrt j * Real.sqrt t) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hj0]
      _ = Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow j, Real.sqrt_eq_rpow t]; ring
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hAi_pos.le)
  calc 2 * Real.sqrt z₀
      ≤ 2 * (Real.sqrt (2 * B) * j ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = _ := by ring

private lemma tilde_cleared_alg
    {rk denom polyP0 tildePrefRem t72 ai aip pureAi pureAip c37 j3 t7 c510 j5 t10
      pureAipRem uNum errM errP lhs : ℝ}
    (hres : lhs = (-1 : ℝ) * rk * denom * polyP0 * t72 * ai + pureAi * ai + pureAip * aip -
      (uNum * errM + denom * errP))
    (hpref : denom * polyP0 = (rk - 1) + tildePrefRem)
    (haip : pureAip = c37 * j3 * t7 + c510 * j5 * t10 + pureAipRem)
    (hc510 : c510 = 0) :
    lhs = -(rk * (rk - 1) * t72 * ai) +
      (-rk * (tildePrefRem * t72)) * ai +
      pureAi * ai + c37 * j3 * t7 * aip + pureAipRem * aip -
      (uNum * errM + denom * errP) := by
  rw [hres, haip, hc510, zero_mul, zero_mul, add_zero]
  have hmain : (-1 : ℝ) * rk * denom * polyP0 * t72 * ai =
      -(rk * (denom * polyP0) * t72 * ai) := by ring
  rw [hmain, hpref]
  ring

private lemma hat_cleared_alg
    {rk denom polyPeta t72 ai aip pureAi pureAip c37 j3 t7 c510 j5 t10
      pureAipRem uNum errM errP lhs : ℝ}
    (hres : lhs = (1 : ℝ) * rk * denom * polyPeta * t72 * ai + pureAi * ai + pureAip * aip -
      (uNum * errM + denom * errP))
    (haip : pureAip = c37 * j3 * t7 + c510 * j5 * t10 + pureAipRem) :
    lhs = rk * denom * polyPeta * t72 * ai + pureAi * ai +
      c37 * j3 * t7 * aip + c510 * j5 * t10 * aip + pureAipRem * aip -
      (uNum * errM + denom * errP) := by
  rw [hres, haip]
  ring

/-- Large-$z_0$ (`z₀ ≥ 2`) lower-bound recurrence inequality for `tildeX` when
`j ≤ i ^ (2 / 3 - ε)`. -/
theorem tilde_large_z0_residual_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      2 ≤ airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) →
      (j : ℝ) ≤ (i : ℝ) ^ (2 / 3 - ε) →
      tildeX k i j * tildeS k i ≤
        dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
          tildeX k (i - 1) ((j : ℤ) + k - 1) := by
  let B := airyScaleB k
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  obtain ⟨C_d, hC_d_pos, hC_d_eq⟩ : ∃ C > 0, (3 * (k : ℝ) + 1) * B = C := ⟨_, by positivity, rfl⟩
  obtain ⟨C_shift, hC_shift_pos, hC_shift_eq⟩ : ∃ C > 0, largeShiftConst k = C :=
    ⟨_, largeShiftConst_pos hk, rfl⟩
  obtain ⟨C_pdiff, hC_pdiff_pos, hP_diff⟩ := abs_polyP_t1_sub_t_large k (η := 0) le_rfl
  obtain ⟨C_p, hC_p_pos, hP_bnd⟩ := abs_polyP_tilde_large k
  obtain ⟨C_pref, hC_pref_nn, hC_pref_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ 0 tildePrefRemPoly = C :=
    ⟨_, poly5Const_nonneg (a₁ := a₁) hB_pos.le le_rfl tildePrefRemPoly, rfl⟩
  obtain ⟨C_ai, hC_ai_nn, hC_ai_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ 0 pureDiffAiPoly = C :=
    ⟨_, poly5Const_nonneg (a₁ := a₁) hB_pos.le le_rfl pureDiffAiPoly, rfl⟩
  obtain ⟨C_aip, hC_aip_nn, hC_aip_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ 0 pureDiffAipRemPoly = C :=
    ⟨_, poly5Const_nonneg (a₁ := a₁) hB_pos.le le_rfl pureDiffAipRemPoly, rfl⟩
  obtain ⟨c37, hc37_pos, hc37_eq⟩ :
      ∃ c > 0, 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - 0) = c :=
    ⟨_, by rw [sub_zero]; positivity, rfl⟩
  obtain ⟨c_main, hc_main_pos, hc_main_le1, hc_main_le2⟩ :
      ∃ c > 0, c ≤ (k : ℝ) * ((k : ℝ) - 1) ∧ c ≤ c37 * Real.sqrt (2 * B / (2 - a₁)) :=
    ⟨min ((k : ℝ) * ((k : ℝ) - 1)) (c37 * Real.sqrt (2 * B / (2 - a₁))),
      lt_min (by positivity) (mul_pos hc37_pos (Real.sqrt_pos.mpr (div_pos (by positivity)
        (by linarith)))),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C_uerr, hC_uerr_pos, hC_uerr_eq⟩ : ∃ C > 0, 48 * C_pdiff + 10 * C_p * C_shift = C :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_tot, hC_tot_pos, hC_tot_eq⟩ :
      ∃ C > 0, (k : ℝ) * C_pref + C_ai + 2 * Real.sqrt (2 * B) * C_aip +
        (((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) + (k : ℝ)) * C_uerr = C :=
    ⟨_, by positivity, rfl⟩
  let δ : ℝ := min (1 / 7 : ℝ) (3 * ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_3ε : δ ≤ 3 * ε := (min_le_right _ _).trans (by linarith)
  let c_thr : ℝ := min (1 / (2 * B + 1)) (min (1 / C_d)
    (min (1 / (3 * B * C_d ^ 2 + 1)) (c_main / C_tot)))
  have hc_thr_pos : 0 < c_thr := by dsimp [c_thr]; positivity
  obtain ⟨i₀, hi₀, hi₀_spec⟩ := rpow_neg_one_third_rpow_le_of_ge hδ_pos hc_thr_pos
  refine ⟨i₀, hi₀, fun {i j} hi hz₀_ge2 hj_ub ↦ ?_⟩
  have hi2 : 2 ≤ i := hi₀.trans hi
  obtain ⟨ht0, ht1, ht1_sub_nn, ht1_diff, ht1_lin_nn, ht1_lin_le⟩ :=
    rpow_sub_one_neg_one_third_bounds hi2
  obtain ⟨_, _, _, ht3_eq, _⟩ := rpow_neg_one_third_powers hi2
  obtain ⟨ht_le_thr, htδ_le_thr⟩ := hi₀_spec hi
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
  change t ≤ c_thr at ht_le_thr
  change t ^ δ ≤ c_thr at htδ_le_thr
  change 0 < t at ht0
  change t < 1 at ht1
  change 0 ≤ t₁ - t at ht1_sub_nn
  change t₁ - t ≤ 2 * t ^ 4 at ht1_diff
  change 0 ≤ t₁ - (t + t ^ 4 / 3) at ht1_lin_nn
  change t₁ - (t + t ^ 4 / 3) ≤ t ^ 7 at ht1_lin_le
  change t ^ 3 = (i : ℝ)⁻¹ at ht3_eq
  have hBt : B * t ≤ 1 / 2 := by
    have h := ht_le_thr.trans (min_le_left _ _)
    have hhm : B * t ≤ B * (1 / (2 * B + 1)) := mul_le_mul_of_nonneg_left h hB_pos.le
    have hdiv : B / (2 * B + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc B * t ≤ B * (1 / (2 * B + 1)) := hhm
      _ = B / (2 * B + 1) := mul_one_div _ _
      _ ≤ 1 / 2 := hdiv
  have ht_Cd : C_d * t ≤ 1 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_d * t ≤ C_d * (1 / C_d) := mul_le_mul_of_nonneg_left h hC_d_pos.le
      _ = 1 := mul_one_div_cancel hC_d_pos.ne'
  have ht_Cd' : (3 * (k : ℝ) + 1) * B * t ≤ 1 := hC_d_eq.symm ▸ ht_Cd
  have ht_zD : (3 * B * C_d ^ 2) * t ^ (3 * ε) ≤ 1 := by
    have h1 : t ^ (3 * ε) ≤ t ^ δ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hδ_le_3ε
    have h2 := htδ_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have h3 : (3 * B * C_d ^ 2) * t ^ δ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * B * C_d ^ 2)
      have hdiv : (3 * B * C_d ^ 2) / (3 * B * C_d ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (3 * B * C_d ^ 2) * t ^ δ ≤ (3 * B * C_d ^ 2) * (1 / (3 * B * C_d ^ 2 + 1)) := hmul
        _ = (3 * B * C_d ^ 2) / (3 * B * C_d ^ 2 + 1) := mul_one_div _ _
        _ ≤ 1 := hdiv
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * B * C_d ^ 2)).trans h3
  have htδ_main : C_tot * t ^ δ ≤ c_main := by
    have h := htδ_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    calc C_tot * t ^ δ ≤ C_tot * (c_main / C_tot) :=
          mul_le_mul_of_nonneg_left h hC_tot_pos.le
      _ = c_main := mul_div_cancel₀ c_main hC_tot_pos.ne'
  let z₀ : ℝ := a₁ + B * ((j : ℝ) + 1) * t
  obtain ⟨hj1, _, hz₀_le, hz₀1_le, hz₀_lo⟩ := z0_large_geom_bounds hk ht0 hBt hz₀_ge2
  change 1 ≤ (j : ℝ) at hj1
  change z₀ ≤ 2 * B * (j : ℝ) * t at hz₀_le
  change z₀ + 1 ≤ 3 * B * (j : ℝ) * t at hz₀1_le
  change 2 * B / (2 - a₁) * ((j : ℝ) * t) ≤ z₀ at hz₀_lo
  have hz₀_ge2' : 2 ≤ z₀ := hz₀_ge2
  have hz₀_nn : 0 ≤ z₀ := by linarith only [hz₀_ge2']
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ub' : (j : ℝ) ≤ t ^ (-2 + 3 * ε) := by
    have ht_eq : (i : ℝ) ^ (2 / 3 - ε) = t ^ (-2 + 3 * ε) := by
      dsimp [t]; rw [← Real.rpow_mul hi_pos.le]; congr 1; ring
    exact ht_eq ▸ hj_ub
  have hjt2 : (j : ℝ) * t ^ 2 ≤ t ^ (3 * ε) := by
    calc (j : ℝ) * t ^ 2 = (j : ℝ) * t ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ t ^ (-2 + 3 * ε) * t ^ ((2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hj_ub' (Real.rpow_nonneg ht0.le _)
      _ = t ^ ((-2 + 3 * ε) + 2) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ (3 * ε) := by ring_nf
  have ht3ε_le1 : t ^ (3 * ε) ≤ 1 := Real.rpow_le_one ht0.le ht1.le (by linarith)
  have hjt2_le1 : (j : ℝ) * t ^ 2 ≤ 1 := hjt2.trans ht3ε_le1
  have hjt3_le1 : (j : ℝ) * t ^ 3 ≤ 1 := by
    calc (j : ℝ) * t ^ 3 = ((j : ℝ) * t ^ 2) * t := by ring
      _ ≤ 1 * 1 := mul_le_mul hjt2_le1 ht1.le ht0.le zero_le_one
      _ = 1 := one_mul 1
  have hzD_le : Real.sqrt (z₀ + 1) * ((3 * (k : ℝ) + 1) * B * t) ≤ 1 := by
    rw [hC_d_eq]
    have hsq : (z₀ + 1) * (C_d * t) ^ 2 ≤ 1 := by
      calc (z₀ + 1) * (C_d * t) ^ 2
          ≤ (3 * B * (j : ℝ) * t) * (C_d * t) ^ 2 :=
            mul_le_mul_of_nonneg_right hz₀1_le (by positivity)
        _ = (3 * B * C_d ^ 2) * ((j : ℝ) * t ^ 2) * t := by ring
        _ ≤ (3 * B * C_d ^ 2) * t ^ (3 * ε) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hjt2 (by positivity))
              ht1.le ht0.le (by positivity)
        _ ≤ 1 := by linarith only [ht_zD]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by linarith only [hz₀_nn]),
      Real.sqrt_sq (mul_nonneg hC_d_pos.le ht0.le), Real.sqrt_one] at hrt
    exact hrt
  have ht3_le1 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1.le
  obtain ⟨huNum_le, hdenom_le⟩ := large_uNum_denom_le hk (by linarith) ht0 hjt3_le1 ht3_le1
  have ht1_le_2t : t₁ ≤ 2 * t := by
    have h2t3 : 2 * t ^ 3 ≤ 1 := by
      rw [ht3_eq, ← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast hi2
    have h2t4 : 2 * t ^ 4 ≤ t := by
      calc 2 * t ^ 4 = (2 * t ^ 3) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2t3 ht0.le
        _ = t := one_mul t
    linarith only [ht1_diff, h2t4]
  have hdiff_lin : |t₁ - (t + t ^ 4 / 3)| ≤ t ^ 7 := by
    rw [abs_of_nonneg ht1_lin_nn]; exact ht1_lin_le
  obtain ⟨hδm, hδ₀m, hδp, hδ₀p, hdm0, hdp0, hdml, hdpl⟩ :=
    shift_params_bounds hk (by linarith) ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_diff hdiff_lin
      hjt3_le1
  obtain ⟨hxm_le, hxp_le⟩ := large_z0_shift_coords hk hj1
  let δm := -B * t + B * (j : ℝ) * (t₁ - t)
  let δp := ((k : ℝ) - 1) * B * t + B * ((j : ℝ) + (k : ℝ)) * (t₁ - t)
  let δ₀m := -B * t
  let δ₀p := ((k : ℝ) - 1) * B * t
  let δlinm := δ₀m + B * (j : ℝ) * t ^ 4 / 3
  let δlinp := δ₀p + B * ((j : ℝ) + (k : ℝ)) * t ^ 4 / 3
  let denom := ((k : ℝ) - 1) + (j : ℝ) * t ^ 3
  let uNum := ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - (j : ℝ)) * t ^ 3)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz₀_nn
  have hErrm_raw := airyShiftErr_large_single hk hC_p_pos.le
    (by positivity : 0 ≤ 1 + (j : ℝ) ^ 2 * t ^ 3) ht0 ht1 hBt hz₀_ge2 ht_Cd' hzD_le hδm hδ₀m
    hdm0 hdml
    (hP_diff hj1 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hxm_le)
    (hP_bnd hj1 ht0 ht1 hjt2_le1 hxm_le)
  have hErrp_raw := airyShiftErr_large_single hk hC_p_pos.le
    (by positivity : 0 ≤ 1 + (j : ℝ) ^ 2 * t ^ 3) ht0 ht1 hBt hz₀_ge2 ht_Cd' hzD_le hδp hδ₀p
    hdp0 hdpl
    (hP_diff hj1 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hxp_le)
    (hP_bnd hj1 ht0 ht1 hjt2_le1 hxp_le)
  rw [hC_shift_eq] at hErrm_raw hErrp_raw
  let U : ℝ := t ^ δ * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ))
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := tilde_large_err_monomials hε ht0 ht1 hj1 hj_ub'
  change (j : ℝ) * t ^ 5 ≤ U at m1
  change (j : ℝ) ^ 2 * t ^ 6 ≤ U at m2
  change (j : ℝ) ^ 3 * t ^ 8 ≤ U at m3
  change (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ 2 * t ^ 6) ≤ 2 * U at m4
  change (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ 3 * t ^ 9) ≤ 2 * U at m5
  change (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U at m6
  change (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U at m7
  change (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 2 * U at m8
  have herr_simp : ∀ {x δx δ₀x δlx : ℝ},
      |airyShiftErr k 0 (j : ℝ) t t₁ x δx δ₀x δlx| ≤
        (16 * C_pdiff * ((j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 +
            (j : ℝ) ^ 3 * t ^ 8 + 0 * (j : ℝ) ^ 4 * t ^ 9) +
          C_p * C_shift * (1 + (j : ℝ) ^ 2 * t ^ 3) *
            ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
              (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))) * Real.airyAi z₀ →
      |airyShiftErr k 0 (j : ℝ) t t₁ x δx δ₀x δlx| ≤ C_uerr * U * Real.airyAi z₀ := by
    intro x δx δ₀x δlx hraw
    refine hraw.trans (mul_le_mul_of_nonneg_right ?_ hAi_pos.le)
    have hp1 : 16 * C_pdiff * ((j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 +
          (j : ℝ) ^ 3 * t ^ 8 + 0 * (j : ℝ) ^ 4 * t ^ 9) ≤ 48 * C_pdiff * U := by
      have hzero : 0 * (j : ℝ) ^ 4 * t ^ 9 = 0 := by ring
      have hs : (j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 8 +
          0 * (j : ℝ) ^ 4 * t ^ 9 ≤ 3 * U := by
        rw [hzero, add_zero]; linarith only [m1, m2, m3]
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16 * C_pdiff)
      linarith only [hm]
    have hp2 : C_p * C_shift * (1 + (j : ℝ) ^ 2 * t ^ 3) *
          ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
            (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 10 * C_p * C_shift * U := by
      have hsum : (1 + (j : ℝ) ^ 2 * t ^ 3) * ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
            (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 10 * U := by
        have hm := add_le_add (add_le_add (add_le_add (add_le_add m4 m5) m6) m7) m8
        linarith only [hm]
      have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC_p_pos.le hC_shift_pos.le)
      calc C_p * C_shift * (1 + (j : ℝ) ^ 2 * t ^ 3) * _
          = C_p * C_shift * ((1 + (j : ℝ) ^ 2 * t ^ 3) * _) := by ring
        _ ≤ C_p * C_shift * (10 * U) := hm
        _ = 10 * C_p * C_shift * U := by ring
    rw [← hC_uerr_eq]; linarith only [hp1, hp2]
  have hErrm := herr_simp hErrm_raw
  have hErrp := herr_simp hErrp_raw
  have hpPref : |evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly * t ^ (7 / 2 : ℝ)| ≤ C_pref * U := by
    have hpoly := abs_evalPoly5_tildePrefRem_dom (a₁ := a₁) hB_pos.le hε ht0 ht1 hj1 hj_ub'
      tildePrefRemPoly_valid
    rw [hC_pref_eq] at hpoly
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact hpoly
  have hpAi : |evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAiPoly| ≤ C_ai * U := by
    have hpoly := abs_evalPoly5_tilde_dom (a₁ := a₁) hB_pos.le hε ht0 ht1 hj1 hj_ub' false
      pureDiffAiPoly_valid.2.1
    rw [hC_ai_eq] at hpoly
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using hpoly
  have hsqrt_j := abs_deriv_airyAi_le_large hk (by linarith) ht0.le hz₀_ge2 hz₀_le
  have hpAip : |evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀| ≤
      (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ := by
    have hpoly := abs_evalPoly5_tilde_dom (a₁ := a₁) hB_pos.le hε ht0 ht1 hj1 hj_ub' true
      pureDiffAipRemPoly_valid.1
    rw [hC_aip_eq] at hpoly
    simp only [↓reduceIte] at hpoly
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_j
      (abs_nonneg (evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly))
    calc |evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly| * |deriv Real.airyAi z₀|
        ≤ |evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly| *
            (2 * Real.sqrt (2 * B) * ((j : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
              Real.airyAi z₀) := hmul
      _ = (|evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly| *
            ((j : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) *
            (2 * Real.sqrt (2 * B) * Real.airyAi z₀) := by ring
      _ ≤ (C_aip * U) * (2 * Real.sqrt (2 * B) * Real.airyAi z₀) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ := by ring
  have hc37_lo := tilde_neg_c37_le hk (by linarith : 0 < (j : ℝ)) ht0 hz₀_ge2 hz₀_lo
  change (4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
      (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - 0)) * (j : ℝ) ^ 3 * t ^ 7 *
      deriv Real.airyAi z₀ ≤
    -((4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - 0)) *
      Real.sqrt (2 * B / (2 - a₁))) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
      Real.airyAi z₀ at hc37_lo
  rw [hc37_eq] at hc37_lo
  have hpref_eq : denom * polyP k 0 (j : ℝ) t =
      ((k : ℝ) - 1) + evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly := by
    have he := eval_tildePrefRemPoly hk (j : ℝ) t
    change evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly = denom * polyP k 0 (j : ℝ) t - ((k : ℝ) - 1)
      at he
    linarith only [he]
  have haip_eq := eval_pureDiffAip_split hk 0 (j : ℝ) t
  change evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipPoly =
    (4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - 0)) * (j : ℝ) ^ 3 * t ^ 7 +
      (-(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * 0) * (j : ℝ) ^ 5 * t ^ 10 +
      evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly at haip_eq
  rw [hc37_eq] at haip_eq
  have hres := hatX_cleared_residual_eq hk 0 (-1) hi2 j
  let s₀ : ℝ := (k : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * (k : ℝ) - 6) / 6 * t ^ 3)
  have hs : s₀ + (-1) * (k : ℝ) * t ^ (7 / 2 : ℝ) = tildeS k i := by
    dsimp [s₀]; rw [tildeS_eq_s0_sub hi2]; ring
  change denom * (hatX k 0 i j * (s₀ + (-1) * (k : ℝ) * t ^ (7 / 2 : ℝ)) -
      (dyckWeightU k i j * hatX k 0 (i - 1) ((j : ℤ) - 1) +
        hatX k 0 (i - 1) ((j : ℤ) + k - 1))) =
    (-1) * (k : ℝ) * denom * polyP k 0 (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
      evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
      evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
      (uNum * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
        denom * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) at hres
  have hres' : denom * (tildeX k i j * tildeS k i -
        (dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
          tildeX k (i - 1) ((j : ℤ) + k - 1))) =
      -((k : ℝ) * ((k : ℝ) - 1) * t ^ (7 / 2 : ℝ) * Real.airyAi z₀) +
        (-(k : ℝ) * (evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly * t ^ (7 / 2 : ℝ))) *
          Real.airyAi z₀ +
        evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
        c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ +
        evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀ -
        (uNum * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
    simp only [tildeX_eq_hatX_zero]
    rw [← hs]
    exact tilde_cleared_alg hres hpref_eq haip_eq (mul_zero _)
  have he1 : -(k : ℝ) * (evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly * t ^ (7 / 2 : ℝ)) *
        Real.airyAi z₀ ≤ (k : ℝ) * C_pref * U * Real.airyAi z₀ := by
    have h1 := mul_le_mul_of_nonneg_left
      (neg_le_abs (evalPoly5 B a₁ 0 (j : ℝ) t tildePrefRemPoly * t ^ (7 / 2 : ℝ)))
      (by positivity : 0 ≤ (k : ℝ))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hpPref (by positivity : 0 ≤ (k : ℝ)))
    have h3 := mul_le_mul_of_nonneg_right h2 hAi_pos.le
    linarith only [h3]
  have he2 : evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ ≤
      C_ai * U * Real.airyAi z₀ :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hpAi) hAi_pos.le).trans_eq (by ring)
  have he3 : evalPoly5 B a₁ 0 (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀ ≤
      (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ :=
    (le_abs_self _).trans hpAip
  have he4 : -(uNum * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm) ≤
      ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_uerr * U * Real.airyAi z₀) := by
    have h1 : -(uNum * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm) ≤
        |uNum| * |airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| := by
      rw [← abs_mul]; exact neg_le_abs _
    exact h1.trans (mul_le_mul huNum_le hErrm (abs_nonneg _) (by positivity))
  have he5 : -(denom * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) ≤
      (k : ℝ) * (C_uerr * U * Real.airyAi z₀) := by
    have h1 : -(denom * airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) ≤
        |denom| * |airyShiftErr k 0 (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| := by
      rw [← abs_mul]; exact neg_le_abs _
    exact h1.trans (mul_le_mul hdenom_le hErrp (abs_nonneg _) (by positivity))
  have hmain_neg : -((k : ℝ) * ((k : ℝ) - 1) * t ^ (7 / 2 : ℝ) * Real.airyAi z₀) +
      c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ ≤
      -(c_main * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
        Real.airyAi z₀) := by
    have h3 : c_main * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ ≤
        (k : ℝ) * ((k : ℝ) - 1) * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_main_le1 (by positivity))
        hAi_pos.le
    have h4 : c_main * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀ ≤
        c37 * Real.sqrt (2 * B / (2 - a₁)) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
          Real.airyAi z₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_main_le2 (by positivity))
        hAi_pos.le
    have hneg1 := neg_le_neg h3
    have hneg2 : c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ ≤
        -(c_main * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀) := by
      calc c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀
          ≤ -(c37 * Real.sqrt (2 * B / (2 - a₁))) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
              Real.airyAi z₀ := hc37_lo
        _ = -(c37 * Real.sqrt (2 * B / (2 - a₁)) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
              Real.airyAi z₀) := by ring
        _ ≤ -(c_main * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀) :=
            neg_le_neg h4
    have hsum := add_le_add hneg1 hneg2
    exact hsum.trans_eq (by ring)
  have herr_sum : C_tot * U * Real.airyAi z₀ ≤
      c_main * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
        Real.airyAi z₀ := by
    have heq : C_tot * U = (C_tot * t ^ δ) *
        (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) := by dsimp [U]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htδ_main (by positivity)) hAi_pos.le
  have htot_eq : (k : ℝ) * C_pref * U * Real.airyAi z₀ + C_ai * U * Real.airyAi z₀ +
      (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ +
      ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_uerr * U * Real.airyAi z₀) +
      (k : ℝ) * (C_uerr * U * Real.airyAi z₀) = C_tot * U * Real.airyAi z₀ := by
    rw [← hC_tot_eq]; ring
  have hcle : denom * (tildeX k i j * tildeS k i -
      (dyckWeightU k i j * tildeX k (i - 1) ((j : ℤ) - 1) +
        tildeX k (i - 1) ((j : ℤ) + k - 1))) ≤ 0 := by
    rw [hres']
    linarith only [hmain_neg, he1, he2, he3, he4, he5, herr_sum, htot_eq]
  have hsub_np := nonpos_of_mul_nonpos_right hcle hdenom_pos
  linarith only [hsub_np]

/-- Large-$z_0$ (`z₀ ≥ 2`) upper-bound recurrence inequality for `hatX` when
`j ≤ i ^ (1 - ε)` and `η > (k + 2)^2 / (72 * (k - 1)^2)`. -/
theorem hat_large_z0_residual_ge {k : ℕ} (hk : 2 ≤ k) {η : ℝ}
    (hη : ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ ≥ (2 : ℕ), ∀ {i j : ℕ}, i₀ ≤ i →
      2 ≤ airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * (i : ℝ) ^ (-1 / 3 : ℝ) →
      (j : ℝ) ≤ (i : ℝ) ^ (1 - ε) →
      hatX k η i j * hatS k i ≥
        dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1) := by
  let B := airyScaleB k
  let a₁ := airyLargestRoot
  have hB_pos : 0 < B := airyScaleB_pos hk
  have ha1_neg : a₁ < 0 := airyLargestRoot_neg
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hη_pos : 0 < η := lt_trans (by positivity) hη
  obtain ⟨C_d, hC_d_pos, hC_d_eq⟩ : ∃ C > 0, (3 * (k : ℝ) + 1) * B = C := ⟨_, by positivity, rfl⟩
  obtain ⟨C_shift, hC_shift_pos, hC_shift_eq⟩ : ∃ C > 0, largeShiftConst k = C :=
    ⟨_, largeShiftConst_pos hk, rfl⟩
  obtain ⟨iP, _, hP_ge⟩ := polyP_hat_pos hk hη
  obtain ⟨C_pdiff, hC_pdiff_pos, hP_diff⟩ := abs_polyP_t1_sub_t_large k hη_pos.le
  obtain ⟨C_p, hC_p_pos, hP_bnd⟩ := abs_polyP_hat_large k hη_pos.le
  obtain ⟨C_ai, hC_ai_nn, hC_ai_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ η pureDiffAiPoly = C :=
    ⟨_, poly5Const_nonneg (a₁ := a₁) hB_pos.le hη_pos.le pureDiffAiPoly, rfl⟩
  obtain ⟨C_aip, hC_aip_nn, hC_aip_eq⟩ :
      ∃ C ≥ 0, poly5Const B a₁ η pureDiffAipRemPoly = C :=
    ⟨_, poly5Const_nonneg (a₁ := a₁) hB_pos.le hη_pos.le pureDiffAipRemPoly, rfl⟩
  obtain ⟨c37, hc37_neg_pos, hc37_eq⟩ :
      ∃ c, 0 < -c ∧ 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η) = c := by
    have : 0 < 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (η - ((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2)) := by
      have := sub_pos.mpr hη; positivity
    exact ⟨_, by linarith only [this], rfl⟩
  obtain ⟨c510, hc510_neg_pos, hc510_eq⟩ :
      ∃ c, 0 < -c ∧ -(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η = c :=
    ⟨_, by rw [neg_mul, neg_neg]; positivity, rfl⟩
  obtain ⟨c_main, hc_main_pos, hc_main_le1, hc_main_le2, hc_main_le3⟩ :
      ∃ c > 0, c ≤ (k : ℝ) * ((k : ℝ) - 1) / 4 ∧
        c ≤ (-c37) * Real.sqrt (2 * B / (2 - a₁)) ∧
        c ≤ (-c510) * Real.sqrt (2 * B / (2 - a₁)) :=
    ⟨min ((k : ℝ) * ((k : ℝ) - 1) / 4)
        (min ((-c37) * Real.sqrt (2 * B / (2 - a₁))) ((-c510) * Real.sqrt (2 * B / (2 - a₁)))),
      lt_min (by positivity) (lt_min
        (mul_pos hc37_neg_pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))))
        (mul_pos hc510_neg_pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C_uerr, hC_uerr_pos, hC_uerr_eq⟩ :
      ∃ C > 0, 16 * (3 + η) * C_pdiff + 10 * C_p * C_shift = C :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_tot, hC_tot_pos, hC_tot_eq⟩ :
      ∃ C > 0, C_ai + 2 * Real.sqrt (2 * B) * C_aip +
        (((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) + (k : ℝ)) * C_uerr = C :=
    ⟨_, by positivity, rfl⟩
  let δ : ℝ := min (1 / 7 : ℝ) (3 * ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_3ε : δ ≤ 3 * ε := (min_le_right _ _).trans (by linarith)
  let c_thr : ℝ := min (1 / (2 * B + 1)) (min (1 / C_d)
    (min (1 / (3 * B * C_d ^ 2 + 1)) (c_main / C_tot)))
  have hc_thr_pos : 0 < c_thr := by dsimp [c_thr]; positivity
  obtain ⟨i₀, hi₀, hi₀_spec⟩ := rpow_neg_one_third_rpow_le_of_ge hδ_pos hc_thr_pos
  refine ⟨max i₀ iP, le_trans (by omega) (le_max_left _ _), fun {i j} hi hz₀_ge2 hj_ub ↦ ?_⟩
  have hi_ge_i0 : i₀ ≤ i := (le_max_left _ _).trans hi
  have hi_ge_iP : iP ≤ i := (le_max_right _ _).trans hi
  have hi2 : 2 ≤ i := hi₀.trans hi_ge_i0
  obtain ⟨ht0, ht1, ht1_sub_nn, ht1_diff, ht1_lin_nn, ht1_lin_le⟩ :=
    rpow_sub_one_neg_one_third_bounds hi2
  obtain ⟨_, _, _, ht3_eq, _⟩ := rpow_neg_one_third_powers hi2
  obtain ⟨ht_le_thr, htδ_le_thr⟩ := hi₀_spec hi_ge_i0
  let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
  let t₁ : ℝ := ((i - 1 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
  change t ≤ c_thr at ht_le_thr
  change t ^ δ ≤ c_thr at htδ_le_thr
  change 0 < t at ht0
  change t < 1 at ht1
  change 0 ≤ t₁ - t at ht1_sub_nn
  change t₁ - t ≤ 2 * t ^ 4 at ht1_diff
  change 0 ≤ t₁ - (t + t ^ 4 / 3) at ht1_lin_nn
  change t₁ - (t + t ^ 4 / 3) ≤ t ^ 7 at ht1_lin_le
  change t ^ 3 = (i : ℝ)⁻¹ at ht3_eq
  have hBt : B * t ≤ 1 / 2 := by
    have h := ht_le_thr.trans (min_le_left _ _)
    have hhm : B * t ≤ B * (1 / (2 * B + 1)) := mul_le_mul_of_nonneg_left h hB_pos.le
    have hdiv : B / (2 * B + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc B * t ≤ B * (1 / (2 * B + 1)) := hhm
      _ = B / (2 * B + 1) := mul_one_div _ _
      _ ≤ 1 / 2 := hdiv
  have ht_Cd : C_d * t ≤ 1 := by
    have h := ht_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_d * t ≤ C_d * (1 / C_d) := mul_le_mul_of_nonneg_left h hC_d_pos.le
      _ = 1 := mul_one_div_cancel hC_d_pos.ne'
  have ht_Cd' : (3 * (k : ℝ) + 1) * B * t ≤ 1 := hC_d_eq.symm ▸ ht_Cd
  have ht_zD : (3 * B * C_d ^ 2) * t ^ (3 * ε) ≤ 1 := by
    have h1 : t ^ (3 * ε) ≤ t ^ δ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hδ_le_3ε
    have h2 := htδ_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have h3 : (3 * B * C_d ^ 2) * t ^ δ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * B * C_d ^ 2)
      have hdiv : (3 * B * C_d ^ 2) / (3 * B * C_d ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (3 * B * C_d ^ 2) * t ^ δ ≤ (3 * B * C_d ^ 2) * (1 / (3 * B * C_d ^ 2 + 1)) := hmul
        _ = (3 * B * C_d ^ 2) / (3 * B * C_d ^ 2 + 1) := mul_one_div _ _
        _ ≤ 1 := hdiv
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * B * C_d ^ 2)).trans h3
  have htδ_main : C_tot * t ^ δ ≤ c_main := by
    have h := htδ_le_thr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    calc C_tot * t ^ δ ≤ C_tot * (c_main / C_tot) :=
          mul_le_mul_of_nonneg_left h hC_tot_pos.le
      _ = c_main := mul_div_cancel₀ c_main hC_tot_pos.ne'
  let z₀ : ℝ := a₁ + B * ((j : ℝ) + 1) * t
  obtain ⟨hj1, _, hz₀_le, hz₀1_le, hz₀_lo⟩ := z0_large_geom_bounds hk ht0 hBt hz₀_ge2
  change 1 ≤ (j : ℝ) at hj1
  change z₀ ≤ 2 * B * (j : ℝ) * t at hz₀_le
  change z₀ + 1 ≤ 3 * B * (j : ℝ) * t at hz₀1_le
  change 2 * B / (2 - a₁) * ((j : ℝ) * t) ≤ z₀ at hz₀_lo
  have hz₀_ge2' : 2 ≤ z₀ := hz₀_ge2
  have hz₀_nn : 0 ≤ z₀ := by linarith only [hz₀_ge2']
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ub' : (j : ℝ) ≤ t ^ (-3 + 3 * ε) := by
    have ht_eq : (i : ℝ) ^ (1 - ε) = t ^ (-3 + 3 * ε) := by
      dsimp [t]; rw [← Real.rpow_mul hi_pos.le]; congr 1; ring
    exact ht_eq ▸ hj_ub
  have hjt3 : (j : ℝ) * t ^ 3 ≤ t ^ (3 * ε) := by
    calc (j : ℝ) * t ^ 3 = (j : ℝ) * t ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ t ^ (-3 + 3 * ε) * t ^ ((3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hj_ub' (Real.rpow_nonneg ht0.le _)
      _ = t ^ ((-3 + 3 * ε) + 3) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ (3 * ε) := by ring_nf
  have ht3ε_le1 : t ^ (3 * ε) ≤ 1 := Real.rpow_le_one ht0.le ht1.le (by linarith)
  have hjt3_le1 : (j : ℝ) * t ^ 3 ≤ 1 := hjt3.trans ht3ε_le1
  have hzD_le : Real.sqrt (z₀ + 1) * ((3 * (k : ℝ) + 1) * B * t) ≤ 1 := by
    rw [hC_d_eq]
    have hsq : (z₀ + 1) * (C_d * t) ^ 2 ≤ 1 := by
      calc (z₀ + 1) * (C_d * t) ^ 2
          ≤ (3 * B * (j : ℝ) * t) * (C_d * t) ^ 2 :=
            mul_le_mul_of_nonneg_right hz₀1_le (by positivity)
        _ = (3 * B * C_d ^ 2) * ((j : ℝ) * t ^ 3) := by ring
        _ ≤ (3 * B * C_d ^ 2) * t ^ (3 * ε) :=
            mul_le_mul_of_nonneg_left hjt3 (by positivity)
        _ ≤ 1 := ht_zD
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by linarith only [hz₀_nn]),
      Real.sqrt_sq (mul_nonneg hC_d_pos.le ht0.le), Real.sqrt_one] at hrt
    exact hrt
  have ht3_le1 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1.le
  obtain ⟨huNum_le, hdenom_le⟩ := large_uNum_denom_le hk (by linarith) ht0 hjt3_le1 ht3_le1
  have ht1_le_2t : t₁ ≤ 2 * t := by
    have h2t3 : 2 * t ^ 3 ≤ 1 := by
      rw [ht3_eq, ← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast hi2
    have h2t4 : 2 * t ^ 4 ≤ t := by
      calc 2 * t ^ 4 = (2 * t ^ 3) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2t3 ht0.le
        _ = t := one_mul t
    linarith only [ht1_diff, h2t4]
  have hdiff_lin : |t₁ - (t + t ^ 4 / 3)| ≤ t ^ 7 := by
    rw [abs_of_nonneg ht1_lin_nn]; exact ht1_lin_le
  obtain ⟨hδm, hδ₀m, hδp, hδ₀p, hdm0, hdp0, hdml, hdpl⟩ :=
    shift_params_bounds hk (by linarith) ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_diff hdiff_lin
      hjt3_le1
  obtain ⟨hxm_le, hxp_le⟩ := large_z0_shift_coords hk hj1
  let δm := -B * t + B * (j : ℝ) * (t₁ - t)
  let δp := ((k : ℝ) - 1) * B * t + B * ((j : ℝ) + (k : ℝ)) * (t₁ - t)
  let δ₀m := -B * t
  let δ₀p := ((k : ℝ) - 1) * B * t
  let δlinm := δ₀m + B * (j : ℝ) * t ^ 4 / 3
  let δlinp := δ₀p + B * ((j : ℝ) + (k : ℝ)) * t ^ 4 / 3
  let denom := ((k : ℝ) - 1) + (j : ℝ) * t ^ 3
  let uNum := ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - (j : ℝ)) * t ^ 3)
  have hdenom_ge : (k : ℝ) - 1 ≤ denom := by
    have hnn : 0 ≤ (j : ℝ) * t ^ 3 := by positivity
    dsimp [denom]; linarith only [hnn]
  have hdenom_pos : 0 < denom := by linarith only [hk1_pos, hdenom_ge]
  have hAi_pos : 0 < Real.airyAi z₀ := Real.airyAi_pos_of_nonneg hz₀_nn
  have hP_pos := hP_ge i hi_ge_iP (j : ℝ) (by linarith)
  change (1 / 4 : ℝ) ≤ polyP k η (j : ℝ) t at hP_pos
  have hErrm_raw := airyShiftErr_large_single hk hC_p_pos.le
    (by positivity : 0 ≤ 1 + (j : ℝ) ^ 4 * t ^ 6) ht0 ht1 hBt hz₀_ge2 ht_Cd' hzD_le hδm hδ₀m
    hdm0 hdml
    (hP_diff hj1 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hxm_le)
    (hP_bnd hj1 ht0 ht1 hjt3_le1 hxm_le)
  have hErrp_raw := airyShiftErr_large_single hk hC_p_pos.le
    (by positivity : 0 ≤ 1 + (j : ℝ) ^ 4 * t ^ 6) ht0 ht1 hBt hz₀_ge2 ht_Cd' hzD_le hδp hδ₀p
    hdp0 hdpl
    (hP_diff hj1 ht0 ht1 (sub_nonneg.mp ht1_sub_nn) ht1_le_2t ht1_diff hxp_le)
    (hP_bnd hj1 ht0 ht1 hjt3_le1 hxp_le)
  rw [hC_shift_eq] at hErrm_raw hErrp_raw
  let U : ℝ := t ^ δ * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
    (j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ))
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ :=
    hat_large_err_monomials hε ht0 ht1 hj1 hj_ub'
  change (j : ℝ) * t ^ 5 ≤ U at m1
  change (j : ℝ) ^ 2 * t ^ 6 ≤ U at m2
  change (j : ℝ) ^ 3 * t ^ 8 ≤ U at m3
  change (j : ℝ) ^ 4 * t ^ 9 ≤ U at m4
  change (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ 2 * t ^ 6) ≤ 2 * U at m5
  change (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ 3 * t ^ 9) ≤ 2 * U at m6
  change (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U at m7
  change (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) ≤ 2 * U at m8
  change (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 2 * U at m9
  have herr_simp : ∀ {x δx δ₀x δlx : ℝ},
      |airyShiftErr k η (j : ℝ) t t₁ x δx δ₀x δlx| ≤
        (16 * C_pdiff * ((j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 +
            (j : ℝ) ^ 3 * t ^ 8 + η * (j : ℝ) ^ 4 * t ^ 9) +
          C_p * C_shift * (1 + (j : ℝ) ^ 4 * t ^ 6) *
            ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
              (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
              (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ))) * Real.airyAi z₀ →
      |airyShiftErr k η (j : ℝ) t t₁ x δx δ₀x δlx| ≤ C_uerr * U * Real.airyAi z₀ := by
    intro x δx δ₀x δlx hraw
    refine hraw.trans (mul_le_mul_of_nonneg_right ?_ hAi_pos.le)
    have hp1 : 16 * C_pdiff * ((j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 +
          (j : ℝ) ^ 3 * t ^ 8 + η * (j : ℝ) ^ 4 * t ^ 9) ≤
        16 * (3 + η) * C_pdiff * U := by
      have h4 : η * (j : ℝ) ^ 4 * t ^ 9 ≤ η * U :=
        (mul_assoc η ((j : ℝ) ^ 4) (t ^ 9)).symm ▸ mul_le_mul_of_nonneg_left m4 hη_pos.le
      have hs : (j : ℝ) * t ^ 5 + (j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 8 +
          η * (j : ℝ) ^ 4 * t ^ 9 ≤ (3 + η) * U := by linarith only [m1, m2, m3, h4]
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16 * C_pdiff)
      linarith only [hm]
    have hp2 : C_p * C_shift * (1 + (j : ℝ) ^ 4 * t ^ 6) *
          ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
            (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 10 * C_p * C_shift * U := by
      have hsum : (1 + (j : ℝ) ^ 4 * t ^ 6) * ((j : ℝ) ^ 2 * t ^ 6 + (j : ℝ) ^ 3 * t ^ 9 +
            (j : ℝ) ^ (3 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (5 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
            (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) ≤ 10 * U := by
        have hm := add_le_add (add_le_add (add_le_add (add_le_add m5 m6) m7) m8) m9
        linarith only [hm]
      have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC_p_pos.le hC_shift_pos.le)
      calc C_p * C_shift * (1 + (j : ℝ) ^ 4 * t ^ 6) * _
          = C_p * C_shift * ((1 + (j : ℝ) ^ 4 * t ^ 6) * _) := by ring
        _ ≤ C_p * C_shift * (10 * U) := hm
        _ = 10 * C_p * C_shift * U := by ring
    rw [← hC_uerr_eq]; linarith only [hp1, hp2]
  have hErrm := herr_simp hErrm_raw
  have hErrp := herr_simp hErrp_raw
  have hpAi : |evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly| ≤ C_ai * U := by
    have hpoly := abs_evalPoly5_hat_dom (a₁ := a₁) hB_pos.le hη_pos.le hε ht0 ht1 hj1 hj_ub'
      false pureDiffAiPoly_valid.2.2
    rw [hC_ai_eq] at hpoly
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using hpoly
  have hsqrt_j := abs_deriv_airyAi_le_large hk (by linarith) ht0.le hz₀_ge2 hz₀_le
  have hpAip : |evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀| ≤
      (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ := by
    have hpoly := abs_evalPoly5_hat_dom (a₁ := a₁) hB_pos.le hη_pos.le hε ht0 ht1 hj1 hj_ub'
      true pureDiffAipRemPoly_valid.2
    rw [hC_aip_eq] at hpoly
    simp only [↓reduceIte] at hpoly
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_j
      (abs_nonneg (evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly))
    calc |evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly| * |deriv Real.airyAi z₀|
        ≤ |evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly| *
            (2 * Real.sqrt (2 * B) * ((j : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
              Real.airyAi z₀) := hmul
      _ = (|evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly| *
            ((j : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) *
            (2 * Real.sqrt (2 * B) * Real.airyAi z₀) := by ring
      _ ≤ (C_aip * U) * (2 * Real.sqrt (2 * B) * Real.airyAi z₀) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ := by ring
  obtain ⟨hc37_lo, hc510_lo⟩ := hat_pos_c37_c510_ge hk hη (by linarith : 0 < (j : ℝ)) ht0
    hz₀_ge2 hz₀_lo
  change (-(4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)) *
      Real.sqrt (2 * B / (2 - a₁))) * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) *
      Real.airyAi z₀ ≤
    (4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
      (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)) * (j : ℝ) ^ 3 * t ^ 7 *
      deriv Real.airyAi z₀ at hc37_lo
  change (-(-(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η) *
      Real.sqrt (2 * B / (2 - a₁))) * ((j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) *
      Real.airyAi z₀ ≤
    (-(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η) * (j : ℝ) ^ 5 * t ^ 10 *
      deriv Real.airyAi z₀ at hc510_lo
  rw [hc37_eq] at hc37_lo
  rw [hc510_eq] at hc510_lo
  have haip_eq := eval_pureDiffAip_split hk η (j : ℝ) t
  change evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly =
    (4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)) * (j : ℝ) ^ 3 * t ^ 7 +
      (-(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η) * (j : ℝ) ^ 5 * t ^ 10 +
      evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly at haip_eq
  rw [hc37_eq, hc510_eq] at haip_eq
  have hres := hatX_cleared_residual_eq hk η 1 hi2 j
  let s₀ : ℝ := (k : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * (k : ℝ) - 6) / 6 * t ^ 3)
  have hs : s₀ + (1 : ℝ) * (k : ℝ) * t ^ (7 / 2 : ℝ) = hatS k i := by
    dsimp [s₀]; rw [hatS_eq_s0_add hi2]; ring
  change denom * (hatX k η i j * (s₀ + (1 : ℝ) * (k : ℝ) * t ^ (7 / 2 : ℝ)) -
      (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
        hatX k η (i - 1) ((j : ℤ) + k - 1))) =
    (1 : ℝ) * (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
      evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
      evalPoly5 B a₁ η (j : ℝ) t pureDiffAipPoly * deriv Real.airyAi z₀ -
      (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
        denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) at hres
  have hres' : denom * (hatX k η i j * hatS k i -
        (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
          hatX k η (i - 1) ((j : ℤ) + k - 1))) =
      (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ +
        c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ +
        c510 * (j : ℝ) ^ 5 * t ^ 10 * deriv Real.airyAi z₀ +
        evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀ -
        (uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm +
          denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
    rw [← hs]
    exact hat_cleared_alg hres haip_eq
  have ht72_nn : 0 ≤ t ^ (7 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
  have hj72_nn : 0 ≤ (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ (j : ℝ)) _) (Real.rpow_nonneg ht0.le _)
  have hj112_nn : 0 ≤ (j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ (j : ℝ)) _) (Real.rpow_nonneg ht0.le _)
  have hmain1_lo : ((k : ℝ) * ((k : ℝ) - 1) / 4) * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ ≤
      (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ := by
    have h1 : ((k : ℝ) - 1) * (1 / 4 : ℝ) ≤ denom * polyP k η (j : ℝ) t :=
      mul_le_mul hdenom_ge hP_pos (by norm_num) hdenom_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ))
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ht72_nn hAi_pos.le)
    calc ((k : ℝ) * ((k : ℝ) - 1) / 4) * t ^ (7 / 2 : ℝ) * Real.airyAi z₀
        = (k : ℝ) * (((k : ℝ) - 1) * (1 / 4 : ℝ)) * (t ^ (7 / 2 : ℝ) * Real.airyAi z₀) := by ring
      _ ≤ (k : ℝ) * (denom * polyP k η (j : ℝ) t) * (t ^ (7 / 2 : ℝ) * Real.airyAi z₀) := h3
      _ = (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ := by ring
  have hmain_pos : c_main * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        (j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * Real.airyAi z₀ ≤
      (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ +
        c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ +
        c510 * (j : ℝ) ^ 5 * t ^ 10 * deriv Real.airyAi z₀ := by
    have a1 : c_main * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ ≤
        (k : ℝ) * denom * polyP k η (j : ℝ) t * t ^ (7 / 2 : ℝ) * Real.airyAi z₀ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_main_le1 ht72_nn) hAi_pos.le).trans
        hmain1_lo
    have a2 : c_main * ((j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ)) * Real.airyAi z₀ ≤
        c37 * (j : ℝ) ^ 3 * t ^ 7 * deriv Real.airyAi z₀ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_main_le2 hj72_nn) hAi_pos.le).trans
        hc37_lo
    have a3 : c_main * ((j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * Real.airyAi z₀ ≤
        c510 * (j : ℝ) ^ 5 * t ^ 10 * deriv Real.airyAi z₀ :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_main_le3 hj112_nn) hAi_pos.le).trans hc510_lo
    have hsum := add_le_add (add_le_add a1 a2) a3
    simp only [add_mul, mul_add]
    exact hsum
  have he1 : -(C_ai * U * Real.airyAi z₀) ≤
      evalPoly5 B a₁ η (j : ℝ) t pureDiffAiPoly * Real.airyAi z₀ :=
    (mul_le_mul_of_nonneg_right (neg_le_of_abs_le hpAi) hAi_pos.le).trans_eq' (by ring)
  have he2 : -((2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀) ≤
      evalPoly5 B a₁ η (j : ℝ) t pureDiffAipRemPoly * deriv Real.airyAi z₀ :=
    neg_le_of_abs_le hpAip
  have he3 : -(((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_uerr * U * Real.airyAi z₀)) ≤
      -(uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm) := by
    have h1 : |uNum * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) - 1) δm δ₀m δlinm| ≤
        ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_uerr * U * Real.airyAi z₀) := by
      rw [abs_mul]; exact mul_le_mul huNum_le hErrm (abs_nonneg _) (by positivity)
    exact (neg_le_neg (le_abs_self _)).trans' (neg_le_neg h1)
  have he4 : -((k : ℝ) * (C_uerr * U * Real.airyAi z₀)) ≤
      -(denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp) := by
    have h1 : |denom * airyShiftErr k η (j : ℝ) t t₁ ((j : ℝ) + (k : ℝ) - 1) δp δ₀p δlinp| ≤
        (k : ℝ) * (C_uerr * U * Real.airyAi z₀) := by
      rw [abs_mul]; exact mul_le_mul hdenom_le hErrp (abs_nonneg _) (by positivity)
    exact (neg_le_neg (le_abs_self _)).trans' (neg_le_neg h1)
  have herr_sum : C_tot * U * Real.airyAi z₀ ≤
      c_main * (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
        (j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) * Real.airyAi z₀ := by
    have heq : C_tot * U = (C_tot * t ^ δ) *
        (t ^ (7 / 2 : ℝ) + (j : ℝ) ^ (7 / 2 : ℝ) * t ^ (15 / 2 : ℝ) +
          (j : ℝ) ^ (11 / 2 : ℝ) * t ^ (21 / 2 : ℝ)) := by dsimp [U]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htδ_main (by positivity)) hAi_pos.le
  have htot_eq : C_ai * U * Real.airyAi z₀ +
      (2 * Real.sqrt (2 * B) * C_aip) * U * Real.airyAi z₀ +
      ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 2) * (C_uerr * U * Real.airyAi z₀) +
      (k : ℝ) * (C_uerr * U * Real.airyAi z₀) = C_tot * U * Real.airyAi z₀ := by
    rw [← hC_tot_eq]; ring
  have hcge : 0 ≤ denom * (hatX k η i j * hatS k i -
      (dyckWeightU k i j * hatX k η (i - 1) ((j : ℤ) - 1) +
        hatX k η (i - 1) ((j : ℤ) + k - 1))) := by
    rw [hres']
    linarith only [hmain_pos, he1, he2, he3, he4, herr_sum, htot_eq]
  have hsub_nn := nonneg_of_mul_nonneg_right hcge hdenom_pos
  linarith only [hsub_nn]

end Papers.arxiv_2404_08415

end
