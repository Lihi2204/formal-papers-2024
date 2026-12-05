module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.EigenvalueCenters

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Large-Zero Exhaustion Near the Four Asymptotic Rays

This module proves the complete large-zero exhaustion theorem (`charDelta_large_zero_near_asymp`)
showing that every sufficiently large zero `z` of `L.charDelta (z ^ 2) = 0` lies within
`C / ‖z‖` of one of the four asymptotic root sequences `±L.asympRhoBranch1 k` or
`±L.asympRhoBranch2 k`, following V. A. Yurko, *"Global Solution of the Inverse Spectral Problem
for Differential Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `charDelta_large_zero_near_asymp`: exhaustion showing every large zero `z` of
  `L.charDelta (z ^ 2) = 0` lies within `C / ‖z‖` of `±L.asympRhoBranch1 k` or
  `±L.asympRhoBranch2 k`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 206–215 (Eq. (2.6)).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Unified exhaustion lemma: every large zero `z` of `L.charDelta (z^2) = 0` in the half-cone
`(z * a_dom).im ≥ c_axis * ‖z‖` lies within `C / ‖z‖` of an exact exponential root
`c₀ - (m π) / (a_sub l_sub)` for some `m : ℤ`. -/
private lemma zero_near_exp_root_of_axis_margin (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L)
    (a_dom a_sub ω_lead A c₀ : ℂ) (l_dom l_sub c_axis : ℝ)
    (ha_sub : a_sub ≠ 0) (hl_dom : 0 < l_dom) (hl_sub : 0 < l_sub)
    (hω : ω_lead ≠ 0) (hA : A ≠ 0) (hc_axis : 0 < c_axis)
    (hc₀_root : Complex.exp (-2 * Complex.I * a_sub * (l_sub : ℂ) * c₀) = A)
    (hLead : ∀ z : ℂ, charDeltaLead L z =
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub) *
        ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
         (Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom)) *
           (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)))
    (hExpNorm : ∀ z : ℂ, ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖ =
      ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C_ex ≥ (0 : ℝ), ∀ z : ℂ, R₀ ≤ ‖z‖ →
      c_axis * ‖z‖ ≤ (z * a_dom).im → L.charDelta (z ^ 2) = 0 →
      ∃ m : ℤ, ‖z - (c₀ - (m : ℂ) * Real.pi / (a_sub * l_sub))‖ ≤ C_ex / ‖z‖ := by
  obtain ⟨ρ_as, _, C_as, hC_as, hΔ_as⟩ := charDelta_asymptotics L F
  set α : ℂ := -2 * Complex.I * a_sub * (l_sub : ℂ)
  have hα : α ≠ 0 := by
    simp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      Complex.I_ne_zero) ha_sub) (Complex.ofReal_ne_zero.mpr hl_sub.ne')
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hω_pos : 0 < ‖ω_lead‖ := norm_pos_iff.mpr hω
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hmin_pos : 0 < min 1 ‖A‖ := lt_min zero_lt_one hA_pos
  set M_cut : ℝ := Real.log (2 * (1 + ‖A‖) / min 1 ‖A‖ + 1) + 1
  have hM_cut_pos : 0 < M_cut := by
    have h1 : (1 : ℝ) < 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1 := lt_add_of_pos_left 1 (by positivity)
    linarith [Real.log_pos h1]
  have hM_exp : Real.exp (2 * M_cut) ≥ 2 * (1 + ‖A‖) / min 1 ‖A‖ := by
    have h1 : Real.log (2 * (1 + ‖A‖) / min 1 ‖A‖ + 1) ≤ 2 * M_cut := by
      dsimp only [M_cut]; linarith
    have h2 : 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1 ≤ Real.exp (2 * M_cut) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1)]
      exact Real.exp_le_exp.mpr h1
    linarith
  set M_e : ℝ := Real.exp M_cut
  set C_g : ℝ := (2 * c_axis * l_dom)⁻¹ * (‖A‖ * M_e ^ 2 + 1) + 4 * C_as * M_e ^ 2 / ‖ω_lead‖
  set K_far : ℝ := (1 + ‖A‖) / (2 * c_axis * l_dom * (min 1 ‖A‖ / 4))
  set R₀ : ℝ := max (max (max ρ_as 1) (max K_far (32 * C_as / (‖ω_lead‖ * min 1 ‖A‖) + 1)))
    (2 * C_g / ‖A‖ + 1)
  have hR₀_ge1 : 1 ≤ R₀ :=
    (le_max_right ρ_as 1).trans ((le_max_left _ _).trans (le_max_left _ _))
  set C_ex : ℝ := (3 / 2) * C_g / (‖A‖ * ‖α‖)
  refine ⟨R₀, hR₀_ge1, C_ex, by positivity, fun z hz_R hz_dom hΔz0 ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_as : ρ_as ≤ ‖z‖ :=
    ((le_max_left ρ_as 1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hz_R
  have hz_sub_lt : |(z * a_sub).im| * l_sub < M_cut := by
    by_contra hge
    push Not at hge
    have hEdom_eq : ‖Complex.exp (-Complex.I * z * a_dom * l_dom)‖ =
        ‖expGrowthE a_dom z l_dom‖ := by
      have him_pos : 0 < (z * a_dom).im := lt_of_lt_of_le (by positivity) hz_dom
      rw [norm_expGrowthE, Complex.norm_exp]
      have hre : (-Complex.I * z * a_dom * (l_dom : ℂ)).re = (z * a_dom).im * l_dom := by
        simp [Complex.mul_re]; ring
      rw [hre, abs_of_pos him_pos]
    have hrat : ‖Complex.exp (Complex.I * z * a_dom * l_dom) /
        Complex.exp (-Complex.I * z * a_dom * l_dom)‖ ≤ (2 * c_axis * l_dom * ‖z‖)⁻¹ := by
      have heq : Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom) =
          Complex.exp (2 * Complex.I * z * a_dom * l_dom) := by
        rw [← Complex.exp_sub]; congr 1; ring
      have hre : (2 * Complex.I * z * a_dom * (l_dom : ℂ)).re = -(2 * (z * a_dom).im * l_dom) := by
        simp [Complex.mul_re]; ring
      rw [heq, Complex.norm_exp, hre, Real.exp_neg]
      have h1 : 2 * c_axis * l_dom * ‖z‖ ≤ 2 * (z * a_dom).im * l_dom := by nlinarith
      have h2 : 2 * (z * a_dom).im * l_dom ≤ Real.exp (2 * (z * a_dom).im * l_dom) := by
        linarith [Real.add_one_le_exp (2 * (z * a_dom).im * l_dom)]
      exact inv_anti₀ (by positivity) (h1.trans h2)
    set Ep_sub := Complex.exp (Complex.I * z * a_sub * l_sub)
    set En_sub := Complex.exp (-Complex.I * z * a_sub * l_sub)
    have hmain_ge : (min 1 ‖A‖ / 2) * ‖expGrowthE a_sub z l_sub‖ ≤
        ‖Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A)‖ := by
      have hid : Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) =
          En_sub - A * Ep_sub := by
        dsimp only [Ep_sub, En_sub]
        rw [mul_sub]
        have h1 : Complex.exp (Complex.I * z * a_sub * (l_sub : ℂ)) *
            Complex.exp (-2 * Complex.I * a_sub * (l_sub : ℂ) * z) =
            Complex.exp (-Complex.I * z * a_sub * (l_sub : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [h1, mul_comm _ A]
      rw [hid]
      exact norm_exp_sub_const_mul_exp_ge_aux hA a_sub z l_sub hM_exp hge
    have hsub_le : ‖Ep_sub * ((Complex.exp (Complex.I * z * a_dom * l_dom) /
        Complex.exp (-Complex.I * z * a_dom * l_dom)) *
          (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1))‖ ≤
        (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub z l_sub‖ := by
      have hid : Ep_sub * (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1) =
          A * En_sub - Ep_sub := by
        dsimp only [Ep_sub, En_sub]
        rw [mul_sub, mul_one, mul_left_comm]
        have h1 : Complex.exp (Complex.I * z * a_sub * (l_sub : ℂ)) *
            Complex.exp (-2 * Complex.I * a_sub * (l_sub : ℂ) * z) =
            Complex.exp (-Complex.I * z * a_sub * (l_sub : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [h1]
      have hfac : Ep_sub * ((Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom)) *
            (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)) =
          (Complex.exp (Complex.I * z * a_dom * l_dom) /
            Complex.exp (-Complex.I * z * a_dom * l_dom)) * (A * En_sub - Ep_sub) := by
        rw [← hid]; ring
      obtain ⟨hp_s, hn_s⟩ := norm_cexp_I_mul_le_norm_expGrowthE a_sub z hl_sub.le
      have hbr : ‖A * En_sub - Ep_sub‖ ≤ (1 + ‖A‖) * ‖expGrowthE a_sub z l_sub‖ := by
        calc
          ‖A * En_sub - Ep_sub‖ ≤ ‖A * En_sub‖ + ‖Ep_sub‖ := norm_sub_le _ _
          _ = ‖A‖ * ‖En_sub‖ + ‖Ep_sub‖ := by rw [norm_mul]
          _ ≤ ‖A‖ * ‖expGrowthE a_sub z l_sub‖ + ‖expGrowthE a_sub z l_sub‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hn_s (norm_nonneg _)) hp_s
          _ = (1 + ‖A‖) * ‖expGrowthE a_sub z l_sub‖ := by ring
      have hz_K : K_far ≤ ‖z‖ :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hz_R
      have hrat_le : (2 * c_axis * l_dom * ‖z‖)⁻¹ * (1 + ‖A‖) ≤ min 1 ‖A‖ / 4 := by
        have h1 : 1 + ‖A‖ ≤ (2 * c_axis * l_dom * (min 1 ‖A‖ / 4)) * ‖z‖ := by
          dsimp only [K_far] at hz_K
          exact (div_le_iff₀ (by positivity)).mp hz_K |>.trans_eq (mul_comm _ _)
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      rw [hfac, norm_mul]
      calc
        _ ≤ (2 * c_axis * l_dom * ‖z‖)⁻¹ * ((1 + ‖A‖) * ‖expGrowthE a_sub z l_sub‖) :=
          mul_le_mul hrat hbr (norm_nonneg _) (by positivity)
        _ = ((2 * c_axis * l_dom * ‖z‖)⁻¹ * (1 + ‖A‖)) * ‖expGrowthE a_sub z l_sub‖ := by ring
        _ ≤ (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub z l_sub‖ :=
          mul_le_mul_of_nonneg_right hrat_le (norm_nonneg _)
    have hlead_ge : (‖ω_lead‖ * min 1 ‖A‖ / 16) * ‖z‖ *
        (‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖) ≤ ‖charDeltaLead L z‖ := by
      have hpre : ‖-Complex.I * z / 4‖ = ‖z‖ / 4 := by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
      have hsum_ge : (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub z l_sub‖ ≤
          ‖Ep_sub * ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
            (Complex.exp (Complex.I * z * a_dom * l_dom) /
              Complex.exp (-Complex.I * z * a_dom * l_dom)) *
              (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1))‖ := by
        rw [mul_add]
        have htri := norm_sub_norm_le
          (Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A))
          (-(Ep_sub * ((Complex.exp (Complex.I * z * a_dom * l_dom) /
            Complex.exp (-Complex.I * z * a_dom * l_dom)) *
              (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1))))
        rw [sub_neg_eq_add, norm_neg] at htri
        linarith
      rw [hLead z, mul_assoc ((-Complex.I * z / 4) * ω_lead *
        Complex.exp (-Complex.I * z * a_dom * l_dom)), norm_mul, norm_mul, norm_mul, hpre,
        hEdom_eq]
      calc
        (‖ω_lead‖ * min 1 ‖A‖ / 16) * ‖z‖ *
            (‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)
            = (‖z‖ / 4 * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖) *
                ((min 1 ‖A‖ / 4) * ‖expGrowthE a_sub z l_sub‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have herr_le : ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ <
        (‖ω_lead‖ * min 1 ‖A‖ / 16) * ‖z‖ *
          (‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖) := by
      have hz_err : 32 * C_as / (‖ω_lead‖ * min 1 ‖A‖) + 1 ≤ ‖z‖ :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hz_R
      have hC_lt : C_as / ‖z‖ < ‖ω_lead‖ * min 1 ‖A‖ / 16 := by
        rw [div_lt_iff₀ hz_pos]
        have h1 : 32 * C_as < (‖ω_lead‖ * min 1 ‖A‖) * ‖z‖ := by
          have h2 : 32 * C_as / (‖ω_lead‖ * min 1 ‖A‖) < ‖z‖ := by linarith
          exact (div_lt_iff₀ (by positivity)).mp h2 |>.trans_eq (mul_comm _ _)
        nlinarith [mul_pos hω_pos hmin_pos]
      have hpos_prod : 0 < ‖z‖ * (‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖) :=
        mul_pos hz_pos (mul_pos (norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _))
          (norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _)))
      have hΔ_z := hΔ_as z hz_as
      rw [mul_assoc (‖z‖), hExpNorm z] at hΔ_z
      calc
        ‖L.charDelta (z ^ 2) - charDeltaLead L z‖
            ≤ (C_as / ‖z‖) * (‖z‖ * (‖expGrowthE a_dom z l_dom‖ *
                ‖expGrowthE a_sub z l_sub‖)) := hΔ_z
        _ < (‖ω_lead‖ * min 1 ‖A‖ / 16) *
              (‖z‖ * (‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)) :=
          mul_lt_mul_of_pos_right hC_lt hpos_prod
        _ = _ := by ring
    have hzero_err : ‖charDeltaLead L z‖ = ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ := by
      rw [hΔz0, zero_sub, norm_neg]
    linarith
  obtain ⟨_, hg_le⟩ := normalized_charDelta_perturbation_bound L hl_dom hl_sub hω
    hc_axis hM_cut_pos.le hC_as hLead hExpNorm hz_pos (hΔ_as z hz_as) hz_dom hz_sub_lt.le
  rw [hΔz0, zero_div, zero_sub, norm_neg] at hg_le
  set u : ℂ := (Complex.exp (α * z) - A) / A
  have hu_le : ‖u‖ ≤ C_g / (‖A‖ * ‖z‖) := by
    rw [norm_div, div_le_iff₀ hA_pos]
    calc
      ‖Complex.exp (α * z) - A‖ ≤ C_g / ‖z‖ := by simpa only [α, C_g, M_e] using hg_le
      _ = C_g / (‖A‖ * ‖z‖) * ‖A‖ := by field_simp [hA_pos.ne', hz_pos.ne']
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    have hz_u : 2 * C_g / ‖A‖ + 1 ≤ ‖z‖ := (le_max_right _ _).trans hz_R
    have h1 : 2 * C_g ≤ ‖A‖ * ‖z‖ := by
      have h2 : 2 * C_g / ‖A‖ ≤ ‖z‖ := by linarith
      exact (div_le_iff₀ hA_pos).mp h2 |>.trans_eq (mul_comm _ _)
    have h2 : C_g / (‖A‖ * ‖z‖) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact hu_le.trans h2
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := by
      rw [show u = -1 from eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have hexp_eq : Complex.exp (α * (z - c₀)) = Complex.exp (Complex.log (1 + u)) := by
    rw [Complex.exp_log h1u_ne, mul_sub, Complex.exp_sub, hc₀_root]
    dsimp only [u]
    field_simp [hA]
    ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨m, ?_⟩
  have hdiff_eq : α * (z - (c₀ - (m : ℂ) * Real.pi / (a_sub * l_sub))) =
      Complex.log (1 + u) := by
    have hl_sub_ne : (l_sub : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl_sub.ne'
    have hterm : α * ((m : ℂ) * Real.pi / (a_sub * l_sub)) =
        -(m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [α]
      field_simp [ha_sub, hl_sub_ne]
    linear_combination hm + hterm
  have hnorm_diff : ‖α‖ * ‖z - (c₀ - (m : ℂ) * Real.pi / (a_sub * l_sub))‖ =
      ‖Complex.log (1 + u)‖ := by
    rw [← norm_mul, hdiff_eq]
  have hlog_le : ‖Complex.log (1 + u)‖ ≤ (3 / 2) * ‖u‖ :=
    Complex.norm_log_one_add_half_le_self hu_half
  have hmul_le : ‖α‖ * ‖z - (c₀ - (m : ℂ) * Real.pi / (a_sub * l_sub))‖ ≤
      ‖α‖ * (C_ex / ‖z‖) := by
    calc
      ‖α‖ * ‖z - (c₀ - (m : ℂ) * Real.pi / (a_sub * l_sub))‖
          = ‖Complex.log (1 + u)‖ := hnorm_diff
      _ ≤ (3 / 2) * ‖u‖ := hlog_le
      _ ≤ (3 / 2) * (C_g / (‖A‖ * ‖z‖)) := by gcongr
      _ = ‖α‖ * (C_ex / ‖z‖) := by
        dsimp only [C_ex]; field_simp [hA_pos.ne', hα_pos.ne', hz_pos.ne']
  exact le_of_mul_le_mul_left hmul_le hα_pos

/-- **Complete large-zero localization**: every sufficiently large zero `z` of
`L.charDelta (z ^ 2) = 0` lies within `C / ‖z‖` of one of the four asymptotic root sequences
`±L.asympRhoBranch1 k` or `±L.asympRhoBranch2 k`. -/
theorem charDelta_large_zero_near_asymp (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ z : ℂ, R₀ ≤ ‖z‖ → L.charDelta (z ^ 2) = 0 →
      (∃ k : ℕ, ‖z - L.asympRhoBranch1 k‖ ≤ C / ‖z‖) ∨
      (∃ k : ℕ, ‖z - (-L.asympRhoBranch1 k)‖ ≤ C / ‖z‖) ∨
      (∃ k : ℕ, ‖z - L.asympRhoBranch2 k‖ ≤ C / ‖z‖) ∨
      (∃ k : ℕ, ‖z - (-L.asympRhoBranch2 k)‖ ≤ C / ‖z‖) := by
  obtain ⟨c_add, hc_add, him_add⟩ := exists_im_margin_add L
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  have hc₁_root : Complex.exp (-2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * C₁) =
      -L.omegaMinusL / L.omegaPlusL := by
    have h0 := L.exp_neg_two_I_mul_asympRhoBranch1 0
    rw [JumpSturmLiouville.asympRhoBranch1_def] at h0
    simpa only [Nat.cast_zero, zero_mul, zero_div, neg_zero, zero_add] using h0
  have hc₂_root : Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * C₂) =
      L.omegaMinusL / L.omegaPlusL := by
    have h0 := L.exp_neg_two_I_mul_asympRhoBranch2 0
    rw [JumpSturmLiouville.asympRhoBranch2_def] at h0
    simpa only [Nat.cast_zero, zero_mul, zero_div, zero_add] using h0
  obtain ⟨R₁, hR₁, K₁, hK₁, hex₁⟩ := zero_near_exp_root_of_axis_margin L F
    L.a₂ L.a₁ (-L.omegaPlusL) (-L.omegaMinusL / L.omegaPlusL) C₁ L.l₂ L.l₁ (c_add / 2)
    L.ha₁_ne L.hl₂_pos L.hl₁_pos (neg_ne_zero.mpr hwp) (div_ne_zero (neg_ne_zero.mpr hwm) hwp)
    (half_pos hc_add) hc₁_root (charDeltaLead_factor_branch1 L) (fun _ ↦ mul_comm _ _)
  obtain ⟨R₂, hR₂, K₂, hK₂, hex₂⟩ := zero_near_exp_root_of_axis_margin L F
    L.a₁ L.a₂ (-L.omegaPlusL) (L.omegaMinusL / L.omegaPlusL) C₂ L.l₁ L.l₂ (c_add / 2)
    L.ha₂_ne L.hl₁_pos L.hl₂_pos (neg_ne_zero.mpr hwp) (div_ne_zero hwm hwp)
    (half_pos hc_add) hc₂_root (charDeltaLead_factor_branch2 L) (fun _ ↦ rfl)
  set C := max K₁ K₂
  have hC : 0 ≤ C := le_trans hK₁ (le_max_left _ _)
  set R_sign1 : ℝ := (|(C₁ * L.a₂).im| + C * ‖L.a₂‖ + 1) / (c_add / 2)
  set R_sign2 : ℝ := (|(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1) / (c_add / 2)
  set R₀ : ℝ := max (max R₁ R₂) (max R_sign1 R_sign2)
  have hR₀ : 1 ≤ R₀ := hR₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have him_q1 : 0 < (-L.a₂ / L.a₁).im := im_neg_a2_div_a1_pos L
  have him_q2 : 0 < (L.a₁ / L.a₂).im := im_a1_div_a2_pos L
  have hpos_branch1 : ∀ z : ℂ, R₀ ≤ ‖z‖ → (c_add / 2) * ‖z‖ ≤ (z * L.a₂).im →
      L.charDelta (z ^ 2) = 0 → ∃ k : ℕ, ‖z - L.asympRhoBranch1 k‖ ≤ C / ‖z‖ := by
    intro z hz_R hz_im hΔ0
    have hz_1 : 1 ≤ ‖z‖ := hR₀.trans hz_R
    have hz_R₁ : R₁ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hz_R
    obtain ⟨m, hm⟩ := hex₁ z hz_R₁ hz_im hΔ0
    set w₀ : ℂ := C₁ - (m : ℂ) * Real.pi / (L.a₁ * L.l₁)
    have hdist : ‖z - w₀‖ ≤ C / ‖z‖ :=
      hm.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
    have hm_nonneg : 0 ≤ m := by
      have hw₀_im : (w₀ * L.a₂).im = (m : ℝ) * (Real.pi / L.l₁) * (-L.a₂ / L.a₁).im +
          (C₁ * L.a₂).im := by
        have hmul : w₀ * L.a₂ =
            (((m : ℝ) * (Real.pi / L.l₁) : ℝ) : ℂ) * (-L.a₂ / L.a₁) + C₁ * L.a₂ := by
          dsimp only [w₀]
          have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
          push_cast; field_simp [L.ha₁_ne, hl₁_ne]; ring
        rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
      have hdiff_im : |(z * L.a₂).im - (w₀ * L.a₂).im| ≤ C * ‖L.a₂‖ := by
        calc
          |(z * L.a₂).im - (w₀ * L.a₂).im| = |((z - w₀) * L.a₂).im| := by
            congr 1; simp [sub_mul]
          _ ≤ ‖(z - w₀) * L.a₂‖ := Complex.abs_im_le_norm _
          _ = ‖z - w₀‖ * ‖L.a₂‖ := norm_mul _ _
          _ ≤ (C / ‖z‖) * ‖L.a₂‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
          _ ≤ C * ‖L.a₂‖ := mul_le_mul_of_nonneg_right (div_le_self hC hz_1) (norm_nonneg _)
      have hz_rs : R_sign1 ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hz_R
      have hdom_big : |(C₁ * L.a₂).im| + C * ‖L.a₂‖ + 1 ≤ (c_add / 2) * ‖z‖ := by
        dsimp only [R_sign1] at hz_rs
        exact (div_le_iff₀ (half_pos hc_add)).mp hz_rs |>.trans_eq (mul_comm _ _)
      have hprod_pos : 0 < (m : ℝ) * ((Real.pi / L.l₁) * (-L.a₂ / L.a₁).im) := by
        have h1 : (z * L.a₂).im - C * ‖L.a₂‖ ≤ (w₀ * L.a₂).im := by
          linarith [(abs_le.mp hdiff_im).2]
        have h2 : (C₁ * L.a₂).im ≤ |(C₁ * L.a₂).im| := le_abs_self _
        linarith
      have hfac_pos : 0 < (Real.pi / L.l₁) * (-L.a₂ / L.a₁).im :=
        mul_pos (div_pos Real.pi_pos L.hl₁_pos) him_q1
      have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left hprod_pos hfac_pos.le
      exact_mod_cast hm_pos.le
    refine ⟨m.toNat, ?_⟩
    have hm_cast : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_nonneg
    have heq : L.asympRhoBranch1 m.toNat = w₀ := by
      rw [L.asympRhoBranch1_def, hm_cast]; dsimp only [w₀]; ring
    rwa [heq]
  have hpos_branch2 : ∀ z : ℂ, R₀ ≤ ‖z‖ → (c_add / 2) * ‖z‖ ≤ (z * L.a₁).im →
      L.charDelta (z ^ 2) = 0 → ∃ k : ℕ, ‖z - L.asympRhoBranch2 k‖ ≤ C / ‖z‖ := by
    intro z hz_R hz_im hΔ0
    have hz_1 : 1 ≤ ‖z‖ := hR₀.trans hz_R
    have hz_R₂ : R₂ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz_R
    obtain ⟨m, hm⟩ := hex₂ z hz_R₂ hz_im hΔ0
    set w₀ : ℂ := C₂ - (m : ℂ) * Real.pi / (L.a₂ * L.l₂)
    have hdist : ‖z - w₀‖ ≤ C / ‖z‖ :=
      hm.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))
    have hm_nonpos : 0 ≤ -m := by
      have hw₀_im : (w₀ * L.a₁).im = ((-m : ℤ) : ℝ) * (Real.pi / L.l₂) * (L.a₁ / L.a₂).im +
          (C₂ * L.a₁).im := by
        have hmul : w₀ * L.a₁ =
            ((((-m : ℤ) : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * (L.a₁ / L.a₂) + C₂ * L.a₁ := by
          dsimp only [w₀]
          have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
          push_cast; field_simp [L.ha₂_ne, hl₂_ne]; ring
        rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
      have hdiff_im : |(z * L.a₁).im - (w₀ * L.a₁).im| ≤ C * ‖L.a₁‖ := by
        calc
          |(z * L.a₁).im - (w₀ * L.a₁).im| = |((z - w₀) * L.a₁).im| := by
            congr 1; simp [sub_mul]
          _ ≤ ‖(z - w₀) * L.a₁‖ := Complex.abs_im_le_norm _
          _ = ‖z - w₀‖ * ‖L.a₁‖ := norm_mul _ _
          _ ≤ (C / ‖z‖) * ‖L.a₁‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
          _ ≤ C * ‖L.a₁‖ := mul_le_mul_of_nonneg_right (div_le_self hC hz_1) (norm_nonneg _)
      have hz_rs : R_sign2 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hz_R
      have hdom_big : |(C₂ * L.a₁).im| + C * ‖L.a₁‖ + 1 ≤ (c_add / 2) * ‖z‖ := by
        dsimp only [R_sign2] at hz_rs
        exact (div_le_iff₀ (half_pos hc_add)).mp hz_rs |>.trans_eq (mul_comm _ _)
      have hprod_pos : 0 < ((-m : ℤ) : ℝ) * ((Real.pi / L.l₂) * (L.a₁ / L.a₂).im) := by
        have h1 : (z * L.a₁).im - C * ‖L.a₁‖ ≤ (w₀ * L.a₁).im := by
          linarith [(abs_le.mp hdiff_im).2]
        have h2 : (C₂ * L.a₁).im ≤ |(C₂ * L.a₁).im| := le_abs_self _
        linarith
      have hfac_pos : 0 < (Real.pi / L.l₂) * (L.a₁ / L.a₂).im :=
        mul_pos (div_pos Real.pi_pos L.hl₂_pos) him_q2
      have hm_pos : (0 : ℝ) < ((-m : ℤ) : ℝ) := pos_of_mul_pos_left hprod_pos hfac_pos.le
      exact_mod_cast hm_pos.le
    refine ⟨(-m).toNat, ?_⟩
    have hm_cast : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by
      have h1 : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg hm_nonpos
      exact_mod_cast h1
    have heq : L.asympRhoBranch2 (-m).toNat = w₀ := by
      rw [L.asympRhoBranch2_def, hm_cast]; dsimp only [w₀]; ring
    rwa [heq]
  refine ⟨R₀, hR₀, C, hC, fun z hz_R hΔ0 ↦ ?_⟩
  have him := him_add z
  rcases le_total ((c_add / 2) * ‖z‖) |(z * L.a₁).im| with ha₁_ge | ha₁_lt
  · rcases le_or_gt 0 (z * L.a₁).im with him₁ | him₁
    · rw [abs_of_nonneg him₁] at ha₁_ge
      exact Or.inr (Or.inr (Or.inl (hpos_branch2 z hz_R ha₁_ge hΔ0)))
    · rw [abs_of_neg him₁] at ha₁_ge
      have hneg_im : (c_add / 2) * ‖-z‖ ≤ ((-z) * L.a₁).im := by
        rw [norm_neg, neg_mul, Complex.neg_im]; exact ha₁_ge
      have hneg_R : R₀ ≤ ‖-z‖ := by rwa [norm_neg]
      have hneg_Δ : L.charDelta ((-z) ^ 2) = 0 := by rwa [neg_sq]
      obtain ⟨k, hk⟩ := hpos_branch2 (-z) hneg_R hneg_im hneg_Δ
      refine Or.inr (Or.inr (Or.inr ⟨k, ?_⟩))
      have hnorm_eq : ‖z - (-L.asympRhoBranch2 k)‖ = ‖-z - L.asympRhoBranch2 k‖ := by
        rw [← norm_neg (-z - L.asympRhoBranch2 k)]; congr 1; ring
      rw [hnorm_eq]; simpa only [norm_neg] using hk
  · have ha₂_ge : (c_add / 2) * ‖z‖ ≤ |(z * L.a₂).im| := by linarith
    rcases le_or_gt 0 (z * L.a₂).im with him₂ | him₂
    · rw [abs_of_nonneg him₂] at ha₂_ge
      exact Or.inl (hpos_branch1 z hz_R ha₂_ge hΔ0)
    · rw [abs_of_neg him₂] at ha₂_ge
      have hneg_im : (c_add / 2) * ‖-z‖ ≤ ((-z) * L.a₂).im := by
        rw [norm_neg, neg_mul, Complex.neg_im]; exact ha₂_ge
      have hneg_R : R₀ ≤ ‖-z‖ := by rwa [norm_neg]
      have hneg_Δ : L.charDelta ((-z) ^ 2) = 0 := by rwa [neg_sq]
      obtain ⟨k, hk⟩ := hpos_branch1 (-z) hneg_R hneg_im hneg_Δ
      refine Or.inr (Or.inl ⟨k, ?_⟩)
      have hnorm_eq : ‖z - (-L.asympRhoBranch1 k)‖ = ‖-z - L.asympRhoBranch1 k‖ := by
        rw [← norm_neg (-z - L.asympRhoBranch1 k)]; congr 1; ring
      rw [hnorm_eq]; simpa only [norm_neg] using hk

end Papers.arxiv_2402_05697
