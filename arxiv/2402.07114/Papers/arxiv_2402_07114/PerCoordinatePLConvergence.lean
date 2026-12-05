module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.PerCoordinatePLDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_07114.ScalarDecay

/-!
# Main Convergence Theorems Under Per-Coordinate Smoothness and PL

Formalization of `thm-adanorm-plc-full` and `thm-adanorm-plc` (`main-adam.tex`, lines 521–529,
1392–1530) together with the anisotropic non-vacuity and separation witness (`rmk11-jan29`) in Das,
Agarwal, Sanghavi, and Dhillon, *Towards Quantifying the Preconditioning Effect of Adam*
(`arXiv:2402.07114v1`, 2024).

## Main declarations

- `Papers.«arxiv-2402.07114».thm_adanorm_plc_full`: explicit hyperparameters and iteration-count
  bound for `0 < ε` and `0 < f x0 - fStar`.
- `Papers.«arxiv-2402.07114».thm_adanorm_plc`: existential convergence theorem for every
  `0 < ε`.
- `Papers.«arxiv-2402.07114».perCoordPL_nonvacuity_witness`: joint non-vacuity and Remark
  `rmk11-jan29` separation witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `thm-adanorm-plc-full`, `thm-adanorm-plc`, `rmk11-jan29` (`main-adam.tex`, lines 521–529,
  1392–1530): `thm_adanorm_plc_full`, `thm_adanorm_plc`, `perCoordPL_nonvacuity_witness`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Finset

/-! ### Main convergence theorems (`thm-adanorm-plc-full`, `thm-adanorm-plc`) & witness -/

section MainTheorems

private lemma log_log_ge_one_of_ge_three {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.le.trans (by linarith only [hx]))

private lemma adanorm_initScale_ge {d : ℕ} [NeZero d] {L μ0 : Fin d → ℝ}
    {μTilde kappaMax0 fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hinit : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0)
    (hΔ0 : 0 < f x0 - fStar) :
    2 * max (1 / kappaMax0) (lMin L / lMax L) * (f x0 - fStar) / lMax L ≤
      initScale L grad x0 (Real.sqrt (2 * lMin L * (f x0 - fStar))) := by
  set Δ0 := f x0 - fStar
  have hkap_pos : 0 < kappaMax0 := zero_lt_one.trans_le hinit.one_le_kappaMax0
  have hlMin := hpl.lMin_pos
  have hlMax := hpl.lMax_pos
  have h1 : 2 * (1 / kappaMax0) * Δ0 / lMax L ≤
      Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ (grad x0 i) ^ 2 / L i ^ 2 := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    have hLi : 0 < L i := hpl.coord_pos i
    have hmu_le : 1 / kappaMax0 ≤ μ0 i / L i := by
      rw [div_le_div_iff₀ hkap_pos hLi, one_mul, mul_comm]
      exact (div_le_iff₀ (hinit.pos i)).mp (hinit.div_le i)
    have hμi : 0 < μ0 i := hinit.pos i
    calc
      2 * (1 / kappaMax0) * Δ0 / lMax L
        ≤ 2 * (μ0 i / L i) * Δ0 / L i := div_le_div₀
          (mul_nonneg (mul_nonneg two_pos.le (div_nonneg hμi.le hLi.le)) hΔ0.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_le two_pos.le) hΔ0.le)
          hLi (le_lMax L i)
      _ = 2 * μ0 i * Δ0 / L i ^ 2 := by ring
      _ ≤ (grad x0 i) ^ 2 / L i ^ 2 :=
          div_le_div_of_nonneg_right (hinit.grad_sq_ge i) (sq_nonneg _)
  have h2 : 2 * (lMin L / lMax L) * Δ0 / lMax L ≤
      (Real.sqrt (2 * lMin L * Δ0)) ^ 2 / lMax L ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hne : lMax L ≠ 0 := hlMax.ne'; field_simp; rfl
  have hmax_mul : 2 * max (1 / kappaMax0) (lMin L / lMax L) * Δ0 / lMax L =
      max (2 * (1 / kappaMax0) * Δ0 / lMax L) (2 * (lMin L / lMax L) * Δ0 / lMax L) := by
    rcases le_total (1 / kappaMax0) (lMin L / lMax L) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h two_pos.le) hΔ0.le) hlMax.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h two_pos.le) hΔ0.le) hlMax.le)]
  rw [initScale_def, hmax_mul]; exact max_le_max h1 h2

private lemma adanorm_complexity_eq {κMax lMinV lMaxV μTilde Δ0 logR logLogR : ℝ}
    (hκ : 0 < κMax) (hlMin : 0 < lMinV) (hlMax : 0 < lMaxV)
    (hμ : 0 < μTilde) (hΔ0 : 0 < Δ0) (hlog : 0 < logR) :
    2 * logLogR /
        ((Real.sqrt (max (1 / κMax) (lMinV / lMaxV) * Δ0 ^ 2 / (μTilde * lMaxV)) / logR) *
          μTilde / (16 * Δ0)) =
      32 * Real.sqrt (lMaxV / μTilde) *
        min (Real.sqrt (lMaxV / lMinV)) (Real.sqrt κMax) * logR * logLogR := by
  have hmax_pos : 0 < max (1 / κMax) (lMinV / lMaxV) :=
    lt_max_of_lt_left (div_pos one_pos hκ)
  have hmin_eq : 1 / Real.sqrt (max (1 / κMax) (lMinV / lMaxV)) =
      min (Real.sqrt (lMaxV / lMinV)) (Real.sqrt κMax) := by
    have h1 : Real.sqrt (1 / κMax) = (Real.sqrt κMax)⁻¹ := by rw [one_div, Real.sqrt_inv]
    have h2 : Real.sqrt (lMinV / lMaxV) = (Real.sqrt (lMaxV / lMinV))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    have hmax_sqrt : Real.sqrt (max (1 / κMax) (lMinV / lMaxV)) =
        max (Real.sqrt (1 / κMax)) (Real.sqrt (lMinV / lMaxV)) := by
      rcases le_total (1 / κMax) (lMinV / lMaxV) with h | h
      · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
      · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]
    rw [hmax_sqrt, h1, h2, one_div]
    rcases le_total (Real.sqrt (lMaxV / lMinV)) (Real.sqrt κMax) with h | h
    · have hinv := inv_anti₀ (Real.sqrt_pos.mpr (div_pos hlMax hlMin)) h
      rw [max_eq_right hinv, min_eq_left h, inv_inv]
    · have hinv := inv_anti₀ (Real.sqrt_pos.mpr hκ) h
      rw [max_eq_left hinv, min_eq_right h, inv_inv]
  have hsqrt_split :
      Real.sqrt (max (1 / κMax) (lMinV / lMaxV) * Δ0 ^ 2 / (μTilde * lMaxV)) =
        Real.sqrt (max (1 / κMax) (lMinV / lMaxV)) * Δ0 / Real.sqrt (μTilde * lMaxV) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hmax_pos.le, Real.sqrt_sq hΔ0.le]
  have hsqrt_rat : Real.sqrt (μTilde * lMaxV) / μTilde = Real.sqrt (lMaxV / μTilde) := by
    rw [Real.sqrt_mul hμ.le, Real.sqrt_div hlMax.le]
    have hs : Real.sqrt μTilde ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    calc
      Real.sqrt μTilde * Real.sqrt lMaxV / μTilde
        = Real.sqrt μTilde * Real.sqrt lMaxV / (Real.sqrt μTilde * Real.sqrt μTilde) := by
          rw [Real.mul_self_sqrt hμ.le]
      _ = Real.sqrt lMaxV / Real.sqrt μTilde := by field_simp
  rw [hsqrt_split, ← hsqrt_rat, ← hmin_eq]
  have hΔne : Δ0 ≠ 0 := hΔ0.ne'
  have hμne : μTilde ≠ 0 := hμ.ne'
  have hlne : logR ≠ 0 := hlog.ne'
  have hms : Real.sqrt (max (1 / κMax) (lMinV / lMaxV)) ≠ 0 :=
    (Real.sqrt_pos.mpr hmax_pos).ne'
  have hml : Real.sqrt (μTilde * lMaxV) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ hlMax)).ne'
  field_simp; ring

private lemma adanorm_alpha_props {c0 Δ0 μTilde lMaxV logR : ℝ}
    (hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1) (hΔ0 : 0 < Δ0) (hμ : 0 < μTilde) (hμ_le : μTilde ≤ lMaxV)
    (hlog3 : 3 ≤ logR) :
    let alpha := (c0 * Δ0 ^ 2 / (μTilde * lMaxV)) ^ (1 / 4 : ℝ) * logR ^ (-(1 / 2 : ℝ))
    0 < alpha ∧ alpha ^ 4 = c0 * Δ0 ^ 2 / (μTilde * lMaxV) / logR ^ 2 ∧
      alpha ^ 2 = Real.sqrt (c0 * Δ0 ^ 2 / (μTilde * lMaxV)) / logR ∧
      alpha ≤ Real.sqrt (Δ0 / μTilde) := by
  intro alpha
  have hlMax : 0 < lMaxV := hμ.trans_le hμ_le
  have hlog_pos : 0 < logR := by linarith only [hlog3]
  have hbase_pos : 0 < c0 * Δ0 ^ 2 / (μTilde * lMaxV) := by positivity
  have hα_pos : 0 < alpha :=
    mul_pos (Real.rpow_pos_of_pos hbase_pos _) (Real.rpow_pos_of_pos hlog_pos _)
  have hα4 : alpha ^ 4 = c0 * Δ0 ^ 2 / (μTilde * lMaxV) / logR ^ 2 := by
    dsimp only [alpha]
    rw [mul_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase_pos.le,
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul hlog_pos.le]
    norm_num; rw [← div_eq_mul_inv]
  have hα_sq_eq : alpha ^ 2 = Real.sqrt (c0 * Δ0 ^ 2 / (μTilde * lMaxV)) / logR := by
    have h4 : (alpha ^ 2) ^ 2 = (Real.sqrt (c0 * Δ0 ^ 2 / (μTilde * lMaxV)) / logR) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hbase_pos.le, ← pow_mul]; exact hα4
    exact le_antisymm (le_of_sq_le_sq h4.le (by positivity))
      (le_of_sq_le_sq h4.symm.le (sq_nonneg alpha))
  have hα_le : alpha ≤ Real.sqrt (Δ0 / μTilde) := by
    have hle4 : alpha ^ 4 ≤ (Δ0 / μTilde) ^ 2 := by
      rw [hα4]
      calc
        c0 * Δ0 ^ 2 / (μTilde * lMaxV) / logR ^ 2 ≤ 1 * Δ0 ^ 2 / (μTilde * μTilde) / 9 := by
            refine div_le_div₀ (by positivity) ?_ (by norm_num) (by nlinarith only [hlog3])
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc0_le (sq_nonneg _))
              (mul_pos hμ hμ) (mul_le_mul_of_nonneg_left hμ_le hμ.le)
        _ ≤ (Δ0 / μTilde) ^ 2 := by
          rw [div_pow, one_mul, ← sq]; exact div_le_self (by positivity) (by norm_num)
    exact Real.le_sqrt_of_sq_le (le_of_sq_le_sq (by rwa [← pow_mul]) (div_pos hΔ0 hμ).le)
  exact ⟨hα_pos, hα4, hα_sq_eq, hα_le⟩

/-- Detailed version of Theorem `thm-adanorm-plc-full` (`main-adam.tex`, lines 1392–1530):
explicit hyperparameter choice and `O(√(L_max / μ̃) * min(√(L_max / L_min), √κ_{max,0}) *
log R * log(log R))` iteration complexity valid for every `0 < ε` and `0 < f x0 - fStar`. -/
theorem thm_adanorm_plc_full {d : ℕ} [NeZero d] {L μ0 : Fin d → ℝ}
    {μTilde kappaMax0 fStar ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad)
    (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hinit : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0)
    (hΔ0 : 0 < f x0 - fStar) (hε : 0 < ε) :
    let Δ0 : ℝ := f x0 - fStar
    let R : ℝ := Real.exp 3 * max 1 (Δ0 / ε)
    let phi : ℝ := Real.sqrt (2 * lMin L * Δ0)
    let alpha : ℝ :=
      (max (1 / kappaMax0) (lMin L / lMax L) * Δ0 ^ 2 / (μTilde * lMax L)) ^ (1 / 4 : ℝ) *
        (Real.log R) ^ (-(1 / 2 : ℝ))
    let beta2 : ℝ := 1 - alpha ^ 2 * μTilde / (16 * Δ0)
    let delta : ℕ → ℝ := fun k ↦
      beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2))
    let Kstar : ℕ :=
      if Δ0 ≤ ε then 0
      else Nat.ceil (Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2) /
        Real.log (1 / beta2))
    0 < alpha ∧ beta2 ∈ Set.Ioo 0 1 ∧ 0 < phi ∧ (∀ k, 0 < delta k) ∧
      f (adamNoMomIter grad alpha beta2 phi delta x0 Kstar) - fStar ≤ ε ∧
      (Kstar : ℝ) ≤
        32 * Real.sqrt (lMax L / μTilde) *
          min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) *
          Real.log R * Real.log (Real.log R) + 1 := by
  intro Δ0 R phi alpha beta2 delta Kstar
  have hμ := hpl.pos
  have hlMin := hpl.lMin_pos
  have hlMax := hpl.lMax_pos
  have hR_ge : Real.exp 3 ≤ R := le_mul_of_one_le_right (Real.exp_pos 3).le (le_max_left _ _)
  have hlog3 : 3 ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hR_ge
  have hlog_pos : 0 < Real.log R := by linarith only [hlog3]
  have hloglog1 : 1 ≤ Real.log (Real.log R) := log_log_ge_one_of_ge_three hlog3
  have hkap_pos : 0 < kappaMax0 := zero_lt_one.trans_le hinit.one_le_kappaMax0
  have hmax_pos : 0 < max (1 / kappaMax0) (lMin L / lMax L) :=
    lt_max_of_lt_left (div_pos one_pos hkap_pos)
  have hmax_le_one : max (1 / kappaMax0) (lMin L / lMax L) ≤ 1 :=
    max_le ((div_le_one hkap_pos).mpr hinit.one_le_kappaMax0)
      ((div_le_one hlMax).mpr (lMin_le_lMax L))
  have hφ_pos : 0 < phi := Real.sqrt_pos.mpr (by positivity)
  rcases adanorm_alpha_props hmax_pos hmax_le_one hΔ0 hμ (hpl.le_lMin.trans (lMin_le_lMax L))
      hlog3 with
    ⟨hα_pos, hα4, hα_sq_eq, hα_le⟩
  set Minit : ℝ := max (Finset.inf' Finset.univ Finset.univ_nonempty
    fun i ↦ (grad x0 i) ^ 2 / L i ^ 2) (phi ^ 2 / lMax L ^ 2)
  have hM_ge : 2 * max (1 / kappaMax0) (lMin L / lMax L) * Δ0 / lMax L ≤ Minit :=
    adanorm_initScale_ge hpl hinit hΔ0
  have hM_pos : 0 < Minit :=
    (div_pos (mul_pos (mul_pos two_pos hmax_pos) hΔ0) hlMax).trans_le hM_ge
  rcases lem2_dec15 hsm hpl hΔ0 hφ_pos.le le_rfl hα_pos hα_le rfl (fun _ ↦ rfl) hM_pos with
    ⟨⟨hβ2_half, hβ2_lt⟩, _, hlem2_forall⟩
  have hβ2_pos : 0 < beta2 := by linarith only [hβ2_half]
  have h1sub_pos : 0 < 1 - beta2 := sub_pos.mpr hβ2_lt
  refine ⟨hα_pos, ⟨hβ2_pos, hβ2_lt⟩, hφ_pos, fun k ↦
    div_pos (Real.rpow_pos_of_pos hβ2_pos _) (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  by_cases hΔε : Δ0 ≤ ε
  · simp only [Kstar, hΔε, ↓reduceIte, adamNoMomIter_zero, Nat.cast_zero]
    refine ⟨hΔε, ?_⟩
    have hmin_nn : 0 ≤ min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) :=
      le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hterm_nn : 0 ≤ 32 * Real.sqrt (lMax L / μTilde) *
        min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) *
        Real.log R * Real.log (Real.log R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        hmin_nn) hlog_pos.le) (zero_le_one.trans hloglog1)
    exact le_add_of_nonneg_of_le hterm_nn zero_le_one
  · simp only [Kstar, hΔε, ↓reduceIte]
    push Not at hΔε
    have hdiv_gt1 : 1 < Δ0 / ε := (one_lt_div hε).mpr hΔε
    have he2_eq : Real.log (Real.exp 2 * Δ0 / ε) = 2 + Real.log (Δ0 / ε) := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 2).ne' (div_pos hΔ0 hε).ne', Real.log_exp]
    have hL2_gt2 : 2 < Real.log (Real.exp 2 * Δ0 / ε) := by
      rw [he2_eq]; linarith only [Real.log_pos hdiv_gt1]
    have hL2_le_R : Real.log (Real.exp 2 * Δ0 / ε) ≤ Real.log R := by
      refine Real.log_le_log (by positivity) ?_
      rw [mul_div_assoc]
      exact mul_le_mul (Real.exp_le_exp.mpr (by norm_num)) (le_max_right _ _)
        (div_pos hΔ0 hε).le (Real.exp_pos 3).le
    have hinner_gt1 : 1 < (1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 := by
      nlinarith only [hL2_gt2]
    have hnum_pos : 0 < Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2) :=
      Real.log_pos hinner_gt1
    have hden_pos : 0 < Real.log (1 / beta2) := Real.log_pos ((one_lt_div hβ2_pos).mpr hβ2_lt)
    set T : ℝ := Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2) /
      Real.log (1 / beta2)
    set Kstar' : ℕ := Nat.ceil T
    set KtildeR : ℝ := Real.log (Minit / (2 * (1 - beta2) * alpha ^ 2)) / Real.log (1 / beta2)
    have hT_pos : 0 < T := div_pos hnum_pos hden_pos
    have hL2_sq_le : (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 ≤ (Real.log R) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hL2_gt2]) hL2_le_R 2
    have hT_le : T ≤ KtildeR := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hinner_gt1]) ?_)
        hden_pos.le
      have hlog_e2 : (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 ≤ 4 * (Real.log R) ^ 2 := by
        nlinarith only [hL2_sq_le, sq_nonneg (Real.log R)]
      have h1sub : 1 - beta2 = alpha ^ 2 * μTilde / (16 * Δ0) := by dsimp only [beta2]; ring
      rw [h1sub]
      have ha : alpha ≠ 0 := hα_pos.ne'
      have hμne : μTilde ≠ 0 := hμ.ne'
      have hΔne : Δ0 ≠ 0 := hΔ0.ne'
      have hM_rhs : Minit / (2 * (alpha ^ 2 * μTilde / (16 * Δ0)) * alpha ^ 2) =
          8 * Minit * Δ0 / (alpha ^ 4 * μTilde) := by field_simp; ring
      rw [hM_rhs, le_div_iff₀ (by positivity)]
      have hα_prod : alpha ^ 4 * (μTilde * (Real.log R) ^ 2) =
          max (1 / kappaMax0) (lMin L / lMax L) * Δ0 ^ 2 / lMax L := by
        rw [hα4]; have hl := hlog_pos.ne'; field_simp; dsimp only [Δ0]
      calc
        (1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 * (alpha ^ 4 * μTilde)
          ≤ (1 / 4 : ℝ) * (4 * (Real.log R) ^ 2) * (alpha ^ 4 * μTilde) := by gcongr
        _ = alpha ^ 4 * (μTilde * (Real.log R) ^ 2) := by ring
        _ = (2 * max (1 / kappaMax0) (lMin L / lMax L) * Δ0 / lMax L) * Δ0 / 2 := by
          rw [hα_prod]; ring
        _ ≤ Minit * Δ0 / 2 := by gcongr
        _ ≤ 8 * Minit * Δ0 := by linarith only [mul_pos hM_pos hΔ0]
    have hKtilde_nn : 0 ≤ KtildeR := hT_pos.le.trans hT_le
    have hKstar_pos : 0 < Kstar' := Nat.ceil_pos.mpr hT_pos
    have hk_le_Ktilde : Kstar' - 1 ≤ Nat.floor KtildeR := by
      refine (Nat.le_floor_iff hKtilde_nn).mpr ?_
      rw [Nat.cast_sub hKstar_pos, Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one hT_pos.le, hT_le]
    have hlem1 := lem1_dec15 hsm hpl hΔ0 hφ_pos.le le_rfl hα_pos hα_le rfl (fun _ ↦ rfl)
      (fun k hk ↦ (hlem2_forall k ((Nat.cast_le.mpr hk).trans (Nat.floor_le hKtilde_nn))).1)
      (Kstar' - 1) hk_le_Ktilde
    rw [Nat.sub_add_cancel hKstar_pos] at hlem1
    have hK_rpow :
        (1 / 2 : ℝ) * Real.log (Real.exp 2 * Δ0 / ε) ≤ beta2 ^ (-((Kstar' : ℝ) / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp (Nat.le_ceil T))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hrhs : (1 / 2 : ℝ) * ((Kstar' : ℝ) * Real.log (1 / beta2)) =
          Real.log beta2 * (-((Kstar' : ℝ) / 2)) := by
        rw [one_div beta2, Real.log_inv]; ring
      have hlhs : (1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2) =
          Real.log ((1 / 2 : ℝ) * Real.log (Real.exp 2 * Δ0 / ε)) := by
        rw [show (1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 =
          ((1 / 2 : ℝ) * Real.log (Real.exp 2 * Δ0 / ε)) ^ 2 by ring,
          Real.log_pow, Nat.cast_ofNat]
        ring
      rw [hlhs, hrhs] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log (by linarith only [hL2_gt2]), ← Real.rpow_def_of_pos hβ2_pos] at hexp
    have hexp_bound :
        Real.exp (-2 * (beta2 ^ (-((((Kstar' - 1 : ℕ) : ℝ) + 1) / 2)) - 1)) * Δ0 ≤ ε := by
      rw [Nat.cast_sub hKstar_pos, Nat.cast_one, sub_add_cancel]
      have hge_log : Real.log (Δ0 / ε) ≤ 2 * (beta2 ^ (-((Kstar' : ℝ) / 2)) - 1) := by
        have h1 := mul_le_mul_of_nonneg_left hK_rpow two_pos.le
        rw [he2_eq] at h1; linarith only [h1]
      calc
        Real.exp (-2 * (beta2 ^ (-((Kstar' : ℝ) / 2)) - 1)) * Δ0
          ≤ Real.exp (-Real.log (Δ0 / ε)) * Δ0 := by gcongr; linarith only [hge_log]
        _ = (ε / Δ0) * Δ0 := by rw [Real.exp_neg, Real.exp_log (div_pos hΔ0 hε), inv_div]
        _ = ε := div_mul_cancel₀ ε hΔ0.ne'
    refine ⟨hlem1.trans (by dsimp only [beta2, Δ0] at hexp_bound; exact hexp_bound), ?_⟩
    have hlog_num : Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2) ≤
        2 * Real.log (Real.log R) := by
      calc
        Real.log ((1 / 4 : ℝ) * (Real.log (Real.exp 2 * Δ0 / ε)) ^ 2)
          ≤ Real.log ((Real.log R) ^ 2) :=
            Real.log_le_log (by positivity)
              (by nlinarith only [hL2_sq_le, sq_nonneg (Real.log R)])
        _ = 2 * Real.log (Real.log R) := by rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_den : alpha ^ 2 * μTilde / (16 * Δ0) ≤ Real.log (1 / beta2) :=
      log_inv_one_sub_ge (by linarith only [hβ2_half])
    have hT_bound : T ≤
        32 * Real.sqrt (lMax L / μTilde) *
          min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) *
          Real.log R * Real.log (Real.log R) := by
      have hdiv := div_le_div₀ (by linarith only [hloglog1]) hlog_num (by positivity) hlog_den
      refine hdiv.trans_eq ?_
      rw [hα_sq_eq]
      exact adanorm_complexity_eq hkap_pos hlMin hlMax hμ hΔ0 hlog_pos
    exact (Nat.ceil_lt_add_one hT_pos.le).le.trans (add_le_add hT_bound le_rfl)

/-- Main convergence theorem for Adam without momentum under per-coordinate smoothness and
smoothness-dependent global PL (`thm-adanorm-plc`, `main-adam.tex` lines 521–528), valid for
every target accuracy `0 < ε`. -/
theorem thm_adanorm_plc {d : ℕ} [NeZero d] {L μ0 : Fin d → ℝ}
    {μTilde kappaMax0 fStar ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad)
    (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hinit : PerCoordPLInit μ0 kappaMax0 fStar L f grad x0)
    (hε : 0 < ε) :
    ∃ alpha beta2 phi : ℝ, ∃ delta : ℕ → ℝ, ∃ Kstar : ℕ,
      0 < alpha ∧ beta2 ∈ Set.Ioo 0 1 ∧ 0 < phi ∧ (∀ k, 0 < delta k) ∧
        f (adamNoMomIter grad alpha beta2 phi delta x0 Kstar) - fStar ≤ ε ∧
        (Kstar : ℝ) ≤
          32 * Real.sqrt (lMax L / μTilde) *
            min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) *
            Real.log (Real.exp 3 * max 1 ((f x0 - fStar) / ε)) *
            Real.log (Real.log (Real.exp 3 * max 1 ((f x0 - fStar) / ε))) + 1 := by
  rcases (hpl.sub_nonneg x0).eq_or_lt with hΔ0_zero | hΔ0
  · set R : ℝ := Real.exp 3 * max 1 ((f x0 - fStar) / ε)
    have hlog_ge3 : 3 ≤ Real.log R := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3)
        (le_mul_of_one_le_right (Real.exp_pos 3).le (le_max_left _ _))
    have hloglog_ge1 : 1 ≤ Real.log (Real.log R) := log_log_ge_one_of_ge_three hlog_ge3
    refine ⟨1, 1 / 2, 1, fun _ ↦ 1, 0, zero_lt_one, ⟨by norm_num, by norm_num⟩,
      zero_lt_one, fun _ ↦ zero_lt_one,
      by simp only [adamNoMomIter_zero, ← hΔ0_zero, hε.le], ?_⟩
    have hmin_nn : 0 ≤ min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) :=
      le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hterm_nn : 0 ≤ 32 * Real.sqrt (lMax L / μTilde) *
        min (Real.sqrt (lMax L / lMin L)) (Real.sqrt kappaMax0) *
        Real.log R * Real.log (Real.log R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        hmin_nn) (zero_le_three.trans hlog_ge3)) (zero_le_one.trans hloglog_ge1)
    rw [Nat.cast_zero]
    exact le_add_of_nonneg_of_le hterm_nn zero_le_one
  · exact ⟨_, _, _, _, _, thm_adanorm_plc_full hsm hpl hinit hΔ0 hε⟩

/-- Joint non-vacuity and Remark `rmk11-jan29` separation witness on `EuclideanSpace ℝ (Fin 2)`:
for `f(x) = 1/2 * (x 0^2 + 4 * x 1^2)` with `L = ![1, 4]` and `x0 = (2, 1)`, all three hypotheses
(`IsPerCoordSmooth`, `IsSmoothDepGlobalPL`, `PerCoordPLInit`) hold simultaneously with
`kappaMax0 = 2 < 4 = lMax L / lMin L`. -/
theorem perCoordPL_nonvacuity_witness :
    let L : Fin 2 → ℝ := ![1, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal L
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadObj Q 0
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := quadGrad Q 0
    let μ0 : Fin 2 → ℝ := ![1 / 2, 2]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    IsPerCoordSmooth L f grad ∧ IsSmoothDepGlobalPL 1 0 L f grad ∧
      PerCoordPLInit μ0 2 0 L f grad x0 ∧ 2 < lMax L / lMin L := by
  intro L Q f grad μ0 x0
  have hQ_herm : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, L]
  have hgrad_0 : ∀ x, grad x 0 = x 0 := fun x ↦ by
    simp [grad, quadGrad_apply, Q, L, Matrix.mulVec_diagonal]
  have hgrad_1 : ∀ x, grad x 1 = 4 * x 1 := fun x ↦ by
    simp [grad, quadGrad_apply, Q, L, Matrix.mulVec_diagonal]
  have hf_val : ∀ x, f x = (1 / 2 : ℝ) * ((x 0) ^ 2 + 4 * (x 1) ^ 2) := fun x ↦ by
    dsimp only [f]
    rw [quadObj_def, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have h0 : (Q.toEuclideanLin x) 0 = x 0 := by simpa [grad, quadGrad_def] using hgrad_0 x
    have h1 : (Q.toEuclideanLin x) 1 = 4 * x 1 := by simpa [grad, quadGrad_def] using hgrad_1 x
    simp only [RCLike.inner_apply, conj_trivial, h0, h1]
    ring
  have hlMin : lMin L = 1 := by
    rw [lMin_def]
    refine le_antisymm (Finset.inf'_le L (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty L fun i _ ↦ by fin_cases i <;> norm_num [L])
  have hlMax : lMax L = 4 := by
    rw [lMax_def]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty L fun i _ ↦ by fin_cases i <;> norm_num [L])
      (Finset.le_sup' L (Finset.mem_univ 1))
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [L],
      fun x ↦ hasFDerivAt_quadObj hQ_herm 0 x, fun x y i ↦ ?_⟩,
    ⟨one_pos, by rw [hlMin], fun x ↦ by rw [hf_val]; positivity, fun x ↦ ?_⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [μ0, L], fun i ↦ ?_⟩,
    by rw [hlMax, hlMin]; norm_num⟩
  · fin_cases i
    · simp [L, hgrad_0]
    · simp [L, hgrad_1, ← mul_sub, abs_mul]
  · rw [Fin.sum_univ_two, hf_val, hgrad_0, hgrad_1]
    norm_num [L]
    have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq two_pos.le]
    rw [hsqrt8]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    calc
      Real.sqrt 2 * ((1 / 2 : ℝ) * (x 0 ^ 2 + 4 * x 1 ^ 2))
        = (x 0 ^ 2 + 4 * x 1 ^ 2) / Real.sqrt 2 := by field_simp; rw [Real.sq_sqrt two_pos.le]
      _ ≤ x 0 ^ 2 / Real.sqrt 2 + (4 * x 1) ^ 2 / (2 * Real.sqrt 2) := by
          rw [add_div, add_le_add_iff_left, div_le_div_iff₀ hpos2 (by positivity)]
          nlinarith only [hpos2]
  · have hx0 : f x0 - 0 = 4 := by rw [hf_val]; simp [x0]; norm_num
    rw [hx0]; fin_cases i <;> simp [μ0, hgrad_0, hgrad_1, x0] <;> norm_num

end MainTheorems

end Papers.arxiv_2402_07114
