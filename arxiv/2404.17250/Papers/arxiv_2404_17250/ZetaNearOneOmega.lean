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

public import Papers.arxiv_2404_17250.ApproxLogDeriv
public import Papers.arxiv_2404_17250.ZetaResonatorMoments

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyZeroDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Omega Theorems for `-ζ'/ζ` Near the `1`-Line

This module completes the formalization of Section 3 of Zhonghua Li and
Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`), proving Theorem 1.1 unconditionally under
standard Lean axioms.

## Main declarations

- **Theorem 1.1**:
  - `exists_neg_re_logDeriv_riemannZeta_ge_near_one`: for every `A > 0` and `β ∈ (0, 1)`, there
    exist `C > 0` and `T₀` such that for all `T ≥ T₀`, there is a height `t ∈ [T^β, T]` with
    `-Re(ζ'/ζ(σ_A(T) + it)) ≥ ((e^A - 1)/A) log_2 T - C * (log_2 T / log_3 T)`.
  - `sSup_neg_re_logDeriv_riemannZeta_ge_near_one`: supremum form over `t ∈ [T^β, T]`.
  - `exists_norm_logDeriv_riemannZeta_ge_near_one`: modulus existential form on `[T^β, T]`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.1 (`\label{thm1}`, lines 187–193) and Section 3 (`\label{proofthm1}`, lines
    313–461, equations `\eqref{final1}`, `\eqref{meas bad set}`, `\eqref{Rt}`, `\eqref{kappa1}`,
    `\eqref{M2M1I2I1}`, `\eqref{final4}`, `\eqref{final6}`, `\eqref{kappa2}`).

## Formalization Notes

None in this module (the resonator weight repair from Section 3 is inherited from `Resonator`).
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-! ### 1. Resonator Supremum Bound and Zero-Free Rectangle Error Control -/

/-- Uniform power bound `(∑' n, r(n))^2 ≤ u ^ (2 * κ + δ)` for `X = κ * log u * log_2 u` and
`κ ∈ [κ₁, κ₂]` when `u` is sufficiently large. -/
theorem exists_tsum_nearOneResonatorCoeff_sq_le
    {κ₁ κ₂ δ : ℝ} (hκ₁ : 0 < κ₁) (_hκ₂ : κ₁ ≤ κ₂) (hδ : 0 < δ) :
    ∃ U₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u → ∀ κ ∈ Set.Icc κ₁ κ₂,
        (∑' n : ℕ, nearOneResonatorCoeff (κ * Real.log u * iterLog2 u) n) ^ 2 ≤
          u ^ (2 * κ + δ) := by
  obtain ⟨C_R, hC_R, hlogR⟩ := exists_log_tsum_nearOneResonatorCoeff_le
  set M₀ : ℝ := max (Real.exp 1)
    (max (3 / κ₁) (max (Real.exp (-Real.log κ₁)) (2 * C_R * κ₂ / δ)))
  have hexp1_le : Real.exp 1 ≤ M₀ := le_max_left _ _
  have h3κ_le : 3 / κ₁ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hexpκ_le : Real.exp (-Real.log κ₁) ≤ M₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCR_le : 2 * C_R * κ₂ / δ ≤ M₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set U₀ : ℝ := Real.exp (Real.exp M₀)
  refine ⟨U₀, Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hexp1_le), fun u hu κ hκ ↦ ?_⟩
  set L₂ : ℝ := iterLog2 u
  set L₃ : ℝ := iterLog3 u
  set X : ℝ := κ * Real.log u * L₂
  have hlogu_ge : Real.exp M₀ ≤ Real.log u := by
    have h1 := Real.log_le_log (Real.exp_pos _) hu
    rwa [Real.log_exp] at h1
  have hL₂_ge : M₀ ≤ L₂ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlogu_ge
    rw [Real.log_exp] at h1
    simpa only [L₂, iterLog2_def] using h1
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos 1) (hexp1_le.trans hL₂_ge)
  have hlogu_ge1 : 1 ≤ Real.log u :=
    (Real.one_le_exp (by linarith [Real.exp_pos 1])).trans hlogu_ge
  have hu_gt1 : 1 < u := by
    have h1 : Real.exp 0 < u := lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.exp_pos _))
      ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hexp1_le)).trans hu)
    simpa using h1
  have hu_pos : 0 < u := by linarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₁ hκ.1
  have hX_ge3 : 3 ≤ X := by
    calc (3 : ℝ) = κ₁ * 1 * (3 / κ₁) := by field_simp [hκ₁.ne']
      _ ≤ κ * Real.log u * L₂ := by
          refine mul_le_mul (mul_le_mul hκ.1 hlogu_ge1 zero_le_one hκ_pos.le)
            (h3κ_le.trans hL₂_ge) (by positivity) (by positivity)
  have hX_pos : 0 < X := by linarith
  have hL₃_ge_neg : -Real.log κ₁ ≤ L₃ := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hexpκ_le.trans hL₂_ge)
    rw [Real.log_exp] at h1
    simpa only [L₃, iterLog3_eq_log_iterLog2, L₂] using h1
  have hlogκ_ge : Real.log κ₁ ≤ Real.log κ := Real.log_le_log hκ₁ hκ.1
  have hlogX_eq : Real.log X = L₂ + (L₃ + Real.log κ) := by
    have h1 : κ * Real.log u ≠ 0 := mul_ne_zero hκ_pos.ne' (by linarith)
    dsimp only [X]
    rw [Real.log_mul h1 hL₂_pos.ne', Real.log_mul hκ_pos.ne' (by linarith),
      ← iterLog2_def, ← iterLog3_eq_log_iterLog2]
    ring
  have hlogX_ge_L₂ : L₂ ≤ Real.log X := by linarith
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hL₂_pos hlogX_ge_L₂
  have hterm1 : X / Real.log X ≤ κ * Real.log u := by
    calc X / Real.log X ≤ X / L₂ := div_le_div_of_nonneg_left hX_pos.le hL₂_pos hlogX_ge_L₂
      _ = κ * Real.log u := by dsimp only [X]; field_simp [hL₂_pos.ne']
  have hterm2 : C_R * X / (Real.log X) ^ 2 ≤ (δ / 2) * Real.log u := by
    have hsq_le : L₂ ^ 2 ≤ (Real.log X) ^ 2 := pow_le_pow_left₀ hL₂_pos.le hlogX_ge_L₂ 2
    have hCR_L₂ : C_R * κ₂ / L₂ ≤ δ / 2 := by
      rw [div_le_div_iff₀ hL₂_pos zero_lt_two]
      have h1 : 2 * C_R * κ₂ ≤ M₀ * δ := (div_le_iff₀ hδ).mp hCR_le
      nlinarith
    calc C_R * X / (Real.log X) ^ 2
        ≤ C_R * X / L₂ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL₂_pos) hsq_le
      _ = (C_R * κ / L₂) * Real.log u := by dsimp only [X]; field_simp [hL₂_pos.ne']
      _ ≤ (C_R * κ₂ / L₂) * Real.log u := by gcongr; exact hκ.2
      _ ≤ (δ / 2) * Real.log u := mul_le_mul_of_nonneg_right hCR_L₂ (by linarith)
  have hlog_sum_le : Real.log (∑' n : ℕ, nearOneResonatorCoeff X n) ≤ (κ + δ / 2) * Real.log u := by
    linarith [hlogR X hX_ge3]
  have hsum_pos : 0 < ∑' n : ℕ, nearOneResonatorCoeff X n :=
    lt_of_lt_of_le zero_lt_one (one_le_tsum_nearOneResonatorCoeff X)
  have hsum_le : ∑' n : ℕ, nearOneResonatorCoeff X n ≤ u ^ (κ + δ / 2) := by
    rw [Real.rpow_def_of_pos hu_pos, mul_comm, ← Real.log_le_iff_le_exp hsum_pos]
    exact hlog_sum_le
  calc (∑' n : ℕ, nearOneResonatorCoeff X n) ^ 2
      ≤ (u ^ (κ + δ / 2)) ^ 2 := pow_le_pow_left₀ hsum_pos.le hsum_le 2
    _ = u ^ ((κ + δ / 2) * (2 : ℕ)) :=
        (Real.rpow_natCast _ 2).symm ▸ (Real.rpow_mul hu_pos.le _ _).symm
    _ = u ^ (2 * κ + δ) := by congr 1; push_cast; ring

/-- Quantitative decay bound for the Perron approximation error in Lemma 2.1 when
`Y = (log T)^(20 / ε)` and `σ₀ = σ_A(T) - ε`: for any `η_err > 0`, the approximation error is at
most `η_err` uniformly for `t ∈ [T^β, T]` whenever `IsZeroFreeRectZeta σ₀ t Y` holds and `T` is
sufficiently large. -/
theorem exists_approx_err_le_of_isZeroFreeRectZeta
    {A β ε η_err : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη : 0 < η_err) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        let Y : ℝ := (Real.log T) ^ (20 / ε)
        let σ₀ : ℝ := sigmaNearOneZeta A T - ε
        1 / 2 ≤ σ₀ ∧ 3 ≤ Y ∧ Y + 3 ≤ T ^ β ∧
          ∀ t ∈ Set.Icc (T ^ β) T, IsZeroFreeRectZeta σ₀ t Y →
            ‖-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I) -
                truncVonMangoldtSum Y (sigmaNearOneZeta A T) t‖ ≤ η_err := by
  obtain ⟨C_app, hC_app, happ⟩ := exists_norm_logDeriv_riemannZeta_add_truncVonMangoldtSum_le
  set K : ℝ := C_app * Real.exp 1 * (20 / ε) * (20 / ε + 1)
  have hK_pos : 0 < K := by positivity
  have hlim_pow : Tendsto (fun T : ℝ ↦ K * (Real.log T) ^ (-17 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-17 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa only [Function.comp_def, mul_zero] using (h1.comp Real.tendsto_log_atTop).const_mul K
  have hlim_Yb : Tendsto (fun T : ℝ ↦ ((Real.log T) ^ (20 / ε) + 3) / T ^ β) atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (20 / ε) / T ^ β) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop (20 / ε) hβ0
    have h3 : Tendsto (fun T : ℝ ↦ (3 : ℝ) / T ^ β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hβ0)
    have heq : (fun T : ℝ ↦ ((Real.log T) ^ (20 / ε) + 3) / T ^ β) =
        fun T : ℝ ↦ (Real.log T) ^ (20 / ε) / T ^ β + 3 / T ^ β := by
      ext T; ring
    rw [heq]; simpa only [add_zero] using hpow.add h3
  have hev1 : ∀ᶠ T : ℝ in atTop, K * (Real.log T) ^ (-17 : ℝ) ≤ η_err :=
    hlim_pow.eventually (ge_mem_nhds hη)
  have hev2 : ∀ᶠ T : ℝ in atTop, ((Real.log T) ^ (20 / ε) + 3) / T ^ β ≤ 1 :=
    hlim_Yb.eventually (ge_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ T : ℝ in atTop, 4 * A ≤ iterLog2 T :=
    tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (4 * A))
  have hev4 : ∀ᶠ T : ℝ in atTop, max (Real.exp 3) (2 / ε) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))).and
      (hev1.and (hev2.and (hev3.and hev4))))
  refine ⟨T₀, (hT₀ T₀ le_rfl).1, fun T hT ↦ ?_⟩
  obtain ⟨hT_eee, hK_bd, hYb_bd, hL₂_4A, hlogT_big⟩ := hT₀ T hT
  intro Y σ₀
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_eee
  have hT_ee : Real.exp (Real.exp 1) < T :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)))
      hT_eee
  have hT_gt1 : 1 < T :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hT_eee
  have hexp3_le : Real.exp 3 ≤ Real.log T := (le_max_left _ _).trans hlogT_big
  have h2ε_le : 2 / ε ≤ Real.log T := (le_max_right _ _).trans hlogT_big
  have hlogT_ge3 : 3 ≤ Real.log T := by
    have : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hexp1_lt_T : Real.exp 1 < T :=
    lt_trans (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) hT_ee
  have hL₂_pos : 0 < iterLog2 T := iterLog2_pos hexp1_lt_T
  have hσ₀_ge : 1 / 2 ≤ σ₀ := by
    have hAL₂ : A / iterLog2 T ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hL₂_pos (by norm_num)]
      linarith
    dsimp only [σ₀]; rw [sigmaNearOneZeta_def]; linarith
  have h20ε_ge1 : 1 ≤ 20 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hY_ge4 : 4 ≤ Y := by
    dsimp only [Y]
    have h4_le_logT : (4 : ℝ) ≤ Real.log T := by
      have h1 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      linarith
    calc (4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ (Real.log T) ^ (20 / ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) h20ε_ge1
  have hY_ge3 : 3 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hYb_le : Y + 3 ≤ T ^ β := by
    have hTb_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
    exact (div_le_one hTb_pos).mp hYb_bd
  refine ⟨hσ₀_ge, hY_ge3, hYb_le, fun t ht hzf ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos β) ht.1
  have ht_ge_Y3 : Y + 3 ≤ t := hYb_le.trans ht.1
  have hlogY_eq : Real.log Y = (20 / ε) * iterLog2 T := by
    dsimp only [Y]; rw [Real.log_rpow hlogT_pos (20 / ε), ← iterLog2_def]
  have hlogY_ge : 2 / ε ≤ Real.log Y := by
    have hL₂_ge1 : 1 ≤ iterLog2 T := by
      have h1 : Real.exp 1 ≤ iterLog2 T := by
        rw [iterLog2_def, Real.le_log_iff_exp_le hlogT_pos]
        exact (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)).trans
          hexp3_le
      exact (Real.one_le_exp zero_le_one).trans h1
    have h20_ge : 2 / ε ≤ (20 / ε) * 1 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hε0.le
    have hmul_le : (20 / ε) * 1 ≤ (20 / ε) * iterLog2 T :=
      mul_le_mul_of_nonneg_left hL₂_ge1 (by positivity)
    linarith
  have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge
  set σ₁ : ℝ := σ₀ + 1 / Real.log Y
  have hσ₀₁ : σ₀ < σ₁ := lt_add_of_pos_right σ₀ (one_div_pos.mpr hlogY_pos)
  have hσ₁_lt : σ₁ < sigmaNearOneZeta A T := by
    have h1 : 1 / Real.log Y ≤ ε / 2 := by
      rw [div_le_div_iff₀ hlogY_pos zero_lt_two]
      have hmul := (div_le_iff₀ hε0).mp hlogY_ge
      nlinarith
    dsimp only [σ₁, σ₀]; linarith
  have hbound := happ hA hT_ee hY_ge3 ht_ge_Y3 hσ₀_ge hσ₀₁ hσ₁_lt hzf
  have hlogt_le : Real.log t ≤ Real.log T := Real.log_le_log ht_pos ht.2
  have hlogY_le : Real.log Y ≤ (20 / ε) * Real.log T := by
    rw [hlogY_eq]
    gcongr
    rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlogT_pos]
  have hlog_ratio_le : Real.log (Y / (sigmaNearOneZeta A T - σ₁)) ≤ (20 / ε + 1) * Real.log T := by
    have hdiff_ge : ε / 2 ≤ sigmaNearOneZeta A T - σ₁ := by
      have h1 : 1 / Real.log Y ≤ ε / 2 := by
        rw [div_le_div_iff₀ hlogY_pos zero_lt_two]
        have hmul := (div_le_iff₀ hε0).mp hlogY_ge
        nlinarith
      dsimp only [σ₁, σ₀]; linarith
    have harg_le : Y / (sigmaNearOneZeta A T - σ₁) ≤ (2 / ε) * Y := by
      calc Y / (sigmaNearOneZeta A T - σ₁) ≤ Y / (ε / 2) :=
            div_le_div_of_nonneg_left hY_pos.le (by positivity) hdiff_ge
        _ = (2 / ε) * Y := by ring
    have harg_pos : 0 < Y / (sigmaNearOneZeta A T - σ₁) := div_pos hY_pos (by linarith)
    calc Real.log (Y / (sigmaNearOneZeta A T - σ₁))
        ≤ Real.log ((2 / ε) * Y) := Real.log_le_log harg_pos harg_le
      _ = Real.log (2 / ε) + Real.log Y := Real.log_mul (by positivity) hY_pos.ne'
      _ ≤ Real.log (Real.log T) + (20 / ε) * Real.log T :=
          add_le_add (Real.log_le_log (by positivity) h2ε_le) hlogY_le
      _ ≤ 1 * Real.log T + (20 / ε) * Real.log T := by
          gcongr; linarith [Real.log_le_sub_one_of_pos hlogT_pos]
      _ = (20 / ε + 1) * Real.log T := by ring
  have hlog_ratio_nn : 0 ≤ Real.log (Y / (sigmaNearOneZeta A T - σ₁)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; nlinarith [hY_ge4])
  have hYrpow_le : Y ^ (σ₁ - sigmaNearOneZeta A T) ≤ Real.exp 1 * (Real.log T) ^ (-20 : ℝ) := by
    have hexp_eq : σ₁ - sigmaNearOneZeta A T = -ε + 1 / Real.log Y := by
      dsimp only [σ₁, σ₀]; ring
    rw [hexp_eq, Real.rpow_add hY_pos, mul_comm]
    have hY_inv_log : Y ^ (1 / Real.log Y) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hY_pos, mul_one_div_cancel hlogY_pos.ne']
    have hY_neg_eps : Y ^ (-ε) = (Real.log T) ^ (-20 : ℝ) := by
      dsimp only [Y]
      rw [← Real.rpow_mul hlogT_pos.le]
      congr 1; field_simp [hε0.ne']
    rw [hY_inv_log, hY_neg_eps]
  have hdiv_eq : Real.log t / (σ₁ - σ₀) = Real.log t * Real.log Y := by
    have hsub : σ₁ - σ₀ = 1 / Real.log Y := by dsimp only [σ₁]; ring
    rw [hsub]; field_simp [hlogY_pos.ne']
  calc ‖-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I) -
          truncVonMangoldtSum Y (sigmaNearOneZeta A T) t‖
      ≤ C_app * (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - sigmaNearOneZeta A T) *
          Real.log (Y / (sigmaNearOneZeta A T - σ₁)) := hbound
    _ = C_app * (Real.log t * Real.log Y) * Y ^ (σ₁ - sigmaNearOneZeta A T) *
          Real.log (Y / (sigmaNearOneZeta A T - σ₁)) := by rw [hdiv_eq]
    _ ≤ C_app * (Real.log T * ((20 / ε) * Real.log T)) *
          (Real.exp 1 * (Real.log T) ^ (-20 : ℝ)) * ((20 / ε + 1) * Real.log T) := by
        gcongr
    _ = K * ((Real.log T) ^ (3 : ℕ) * (Real.log T) ^ (-20 : ℝ)) := by
        dsimp only [K]; ring
    _ = K * (Real.log T) ^ (-17 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hlogT_pos]
        congr 2; norm_num
    _ ≤ η_err := hK_bd

/-! ### 2. Huxley Zero-Density Exceptional Height Set `𝔅(T)` -/

/-- The exceptional height set `𝔅(T)` consisting of
heights `t` within `(log T)^(240) + 2` of the imaginary part of a zero `ρ` of `ζ(s)` with
`Re(ρ) ≥ σ_A(T) - 1/12` and `|Im(ρ)| ≤ T + (log T)^(240) + 2`. -/
noncomputable def badSetZeta (A T : ℝ) : Set ℝ :=
  ⋃ ρ ∈ RiemannZeta.zetaZerosInBox (sigmaNearOneZeta A T - 1 / 12)
      (T + (Real.log T) ^ (240 : ℝ) + 2),
    Set.Icc (ρ.im - ((Real.log T) ^ (240 : ℝ) + 2)) (ρ.im + ((Real.log T) ^ (240 : ℝ) + 2))

/-- `badSetZeta A T` is Borel measurable (being a finite union of closed intervals). -/
theorem measurableSet_badSetZeta (A T : ℝ) : MeasurableSet (badSetZeta A T) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc

/-- Every height `t ∈ [T^β, T] \ badSetZeta A T` admits a zero-free rectangle of width
`σ_A(T) - 1/12` and half-height `(log T)^(240) + 2`. -/
theorem isZeroFreeRectZeta_of_not_mem_badSetZeta {A β T t : ℝ} (_hβ0 : 0 < β) (hT1 : 1 < T)
    (ht : t ∈ Set.Icc (T ^ β) T) (ht_good : t ∉ badSetZeta A T) :
    IsZeroFreeRectZeta (sigmaNearOneZeta A T - 1 / 12) t ((Real.log T) ^ (240 : ℝ)) := by
  rw [isZeroFreeRectZeta_def]
  intro s hlo hhi him hζ
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) β) ht.1
  have hsim : |s.im| ≤ T + (Real.log T) ^ (240 : ℝ) + 2 := by
    have htri : |s.im| - |t| ≤ |s.im - t| := abs_sub_abs_le_abs_sub s.im t
    rw [abs_of_pos ht_pos] at htri
    linarith [ht.2]
  have hs_mem : s ∈ RiemannZeta.zetaZerosInBox (sigmaNearOneZeta A T - 1 / 12)
      (T + (Real.log T) ^ (240 : ℝ) + 2) :=
    RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo.le, hhi, hsim⟩
  have ht_icc : t ∈ Set.Icc (s.im - ((Real.log T) ^ (240 : ℝ) + 2))
      (s.im + ((Real.log T) ^ (240 : ℝ) + 2)) := by
    rw [Set.mem_Icc]
    have h1 := abs_le.mp him
    exact ⟨by linarith, by linarith⟩
  exact ht_good (Set.mem_iUnion₂.mpr ⟨s, hs_mem, ht_icc⟩)

/-- Measure bound `\label{meas bad set}` via Huxley's zero-density estimate: for fixed `A > 0`
and all sufficiently large `T`, `volume (badSetZeta A T) ≤ ENNReal.ofReal (T ^ (2/5))`. -/
theorem exists_volume_badSetZeta_le {A : ℝ} (hA : 0 < A) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        MeasureTheory.volume (badSetZeta A T) ≤ ENNReal.ofReal (T ^ (2 / 5 : ℝ)) := by
  obtain ⟨C_H, B_H, hC_H, hB_H, hhux⟩ := RiemannZeta.exists_huxley_zero_density
  set K : ℝ := 4 * C_H * 2 ^ (3 / 10 : ℝ) * 2 ^ B_H
  have hK_pos : 0 < K := by positivity
  have hlim : Tendsto (fun T : ℝ ↦
      K * ((Real.log T) ^ (240 : ℝ) + 2) * (Real.log T) ^ B_H / T ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (240 + B_H) / T ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop (240 + B_H) (by norm_num)
    have h2 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ B_H / T ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop B_H (by norm_num)
    have heq : (fun T : ℝ ↦
        K * ((Real.log T) ^ (240 : ℝ) + 2) * (Real.log T) ^ B_H / T ^ (1 / 10 : ℝ)) =ᶠ[atTop]
        fun T : ℝ ↦ K * ((Real.log T) ^ (240 + B_H) / T ^ (1 / 10 : ℝ)) +
          2 * K * ((Real.log T) ^ B_H / T ^ (1 / 10 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hlog_pos : 0 < Real.log T := Real.log_pos hT
      rw [Real.rpow_add hlog_pos]
      ring
    rw [tendsto_congr' heq]
    simpa only [mul_zero, add_zero] using (h1.const_mul K).add (h2.const_mul (2 * K))
  have hev1 : ∀ᶠ T : ℝ in atTop,
      K * ((Real.log T) ^ (240 : ℝ) + 2) * (Real.log T) ^ B_H / T ^ (1 / 10 : ℝ) ≤ 1 :=
    hlim.eventually (ge_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ T : ℝ in atTop, 24 * A ≤ iterLog2 T :=
    tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (24 * A))
  have hev3 : ∀ᶠ T : ℝ in atTop, ((Real.log T) ^ (240 : ℝ) + 2) / T ≤ 1 := by
    have hpow : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (240 : ℝ) / T) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        tendsto_log_rpow_div_rpow_atTop (240 : ℝ) zero_lt_one
    have h2 : Tendsto (fun T : ℝ ↦ (2 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (240 : ℝ) / T + 2 / T) atTop (𝓝 0) := by
      simpa only [add_zero] using hpow.add h2
    simp_rw [add_div]
    exact hsum.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))).and
      (hev1.and (hev2.and hev3)))
  refine ⟨T₀, (hT₀ T₀ le_rfl).1, fun T hT ↦ ?_⟩
  obtain ⟨hT_eee, hK_bd, hL₂_24A, hYT_bd⟩ := hT₀ T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_eee
  have hT3 : 3 ≤ T := by
    have h2_le_e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3_le_e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he2_le_eee : Real.exp 2 ≤ Real.exp (Real.exp (Real.exp 1)) :=
      (Real.exp_le_exp.mpr h2_le_e1).trans
        (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)))
    linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ T)
    rwa [Real.log_exp] at h1
  have hL₂_pos : 0 < iterLog2 T := iterLog2_pos (by linarith [Real.exp_one_lt_d9])
  set Y : ℝ := (Real.log T) ^ (240 : ℝ)
  set σ₀ : ℝ := sigmaNearOneZeta A T - 1 / 12
  set H : ℝ := T + Y + 2
  have hY_nonneg : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hH_ge3 : 3 ≤ H := by dsimp only [H]; linarith
  have hH_le_2T : H ≤ 2 * T := by
    have h1 : Y + 2 ≤ T := (div_le_one hT_pos).mp hYT_bd
    dsimp only [H]; linarith
  have hσ₀_lo : 1 / 2 ≤ σ₀ := by
    have h1 : A / iterLog2 T ≤ 1 / 24 := by
      rw [div_le_div_iff₀ hL₂_pos (by norm_num)]; linarith
    dsimp only [σ₀]; rw [sigmaNearOneZeta_def]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by
    have : 0 < A / iterLog2 T := div_pos hA hL₂_pos
    dsimp only [σ₀]; rw [sigmaNearOneZeta_def]; linarith
  have hσ₀_hi : σ₀ ≤ 1 := hσ₀_lt1.le
  have hexp_le : (12 / 5 : ℝ) * (1 - σ₀) ≤ 3 / 10 := by
    have h1 : A / iterLog2 T ≤ 1 / 24 := by
      rw [div_le_div_iff₀ hL₂_pos (by norm_num)]; linarith
    have h2 : 1 - σ₀ = A / iterLog2 T + 1 / 12 := by
      dsimp only [σ₀]; rw [sigmaNearOneZeta_def]; ring
    linarith
  have hcnt_le : ((RiemannZeta.zetaZerosInBox σ₀ H).card : ℝ) ≤
      (RiemannZeta.zetaZeroCount σ₀ H : ℝ) := by
    have hnat : (RiemannZeta.zetaZerosInBox σ₀ H).card ≤ RiemannZeta.zetaZeroCount σ₀ H := by
      calc (RiemannZeta.zetaZerosInBox σ₀ H).card
          = ∑ _ρ ∈ RiemannZeta.zetaZerosInBox σ₀ H, 1 := by simp
        _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox σ₀ H, RiemannZeta.zetaZeroOrder ρ := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            obtain ⟨hζ, hlo, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
            have hρ1 : ρ ≠ 1 := fun h1 ↦ riemannZeta_one_ne_zero (h1 ▸ hζ)
            exact RiemannZeta.zetaZeroOrder_pos_of_eq_zero hζ hρ1
        _ = RiemannZeta.zetaZeroCount σ₀ H := rfl
    exact_mod_cast hnat
  have hhux_H := hhux H hH_ge3 σ₀ hσ₀_lo hσ₀_hi
  have hH_rpow : H ^ ((12 / 5 : ℝ) * (1 - σ₀)) ≤ 2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ) := by
    calc H ^ ((12 / 5 : ℝ) * (1 - σ₀)) ≤ H ^ (3 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      _ ≤ (2 * T) ^ (3 / 10 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hH_le_2T (by norm_num)
      _ = 2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ) :=
          Real.mul_rpow (by norm_num) hT_pos.le
  have hlogH_rpow : (Real.log H) ^ B_H ≤ 2 ^ B_H * (Real.log T) ^ B_H := by
    have hlogH_le : Real.log H ≤ 2 * Real.log T := by
      have h1 : H ≤ T ^ (2 : ℕ) := by nlinarith
      calc Real.log H ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    calc (Real.log H) ^ B_H ≤ (2 * Real.log T) ^ B_H :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogH_le hB_H
      _ = 2 ^ B_H * (Real.log T) ^ B_H :=
          Real.mul_rpow (by norm_num) (by linarith : 0 ≤ Real.log T)
  have hvol_union : MeasureTheory.volume (badSetZeta A T) ≤
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox σ₀ H,
        MeasureTheory.volume (Set.Icc (ρ.im - (Y + 2)) (ρ.im + (Y + 2))) :=
    measure_biUnion_finset_le _ _
  have hvol_each : ∀ ρ : ℂ,
      MeasureTheory.volume (Set.Icc (ρ.im - (Y + 2)) (ρ.im + (Y + 2))) =
        ENNReal.ofReal (2 * (Y + 2)) := fun ρ ↦ by
    rw [Real.volume_Icc]
    congr 1; ring
  rw [Finset.sum_congr rfl fun ρ _ ↦ hvol_each ρ, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_union
  refine hvol_union.trans (ENNReal.ofReal_le_ofReal ?_)
  have hprod_le : ((RiemannZeta.zetaZerosInBox σ₀ H).card : ℝ) * (2 * (Y + 2)) ≤
      K * (Y + 2) * (Real.log T) ^ B_H * T ^ (3 / 10 : ℝ) := by
    calc ((RiemannZeta.zetaZerosInBox σ₀ H).card : ℝ) * (2 * (Y + 2))
        ≤ (C_H * H ^ ((12 / 5 : ℝ) * (1 - σ₀)) * (Real.log H) ^ B_H) * (2 * (Y + 2)) :=
          mul_le_mul_of_nonneg_right (hcnt_le.trans hhux_H) (by linarith)
      _ ≤ (C_H * (2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ)) * (2 ^ B_H * (Real.log T) ^ B_H)) *
            (2 * (Y + 2)) := by
          gcongr
          exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      _ ≤ K * (Y + 2) * (Real.log T) ^ B_H * T ^ (3 / 10 : ℝ) := by
          have hnn : 0 ≤ C_H * 2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ) *
              2 ^ B_H * (Real.log T) ^ B_H * (Y + 2) := by positivity
          have hid : K * (Y + 2) * (Real.log T) ^ B_H * T ^ (3 / 10 : ℝ) =
              4 * (C_H * 2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ) *
                2 ^ B_H * (Real.log T) ^ B_H * (Y + 2)) := by
            dsimp only [K]; ring
          have hid2 : (C_H * (2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ)) *
              (2 ^ B_H * (Real.log T) ^ B_H)) * (2 * (Y + 2)) =
              2 * (C_H * 2 ^ (3 / 10 : ℝ) * T ^ (3 / 10 : ℝ) *
                2 ^ B_H * (Real.log T) ^ B_H * (Y + 2)) := by ring
          linarith
  have hT_tenth_pos : 0 < T ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hK_mul : K * (Y + 2) * (Real.log T) ^ B_H ≤ T ^ (1 / 10 : ℝ) :=
    (div_le_one hT_tenth_pos).mp hK_bd
  calc ((RiemannZeta.zetaZerosInBox σ₀ H).card : ℝ) * (2 * (Y + 2))
      ≤ K * (Y + 2) * (Real.log T) ^ B_H * T ^ (3 / 10 : ℝ) := hprod_le
    _ ≤ T ^ (1 / 10 : ℝ) * T ^ (3 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hK_mul (Real.rpow_nonneg hT_pos.le _)
    _ = T ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hT_pos]; congr 1; norm_num

/-! ### 3. Theorem 1.1: Unconditional Omega Theorem Near the `1`-Line -/

/-- Continuity of `t ↦ Re(truncVonMangoldtSum Y σ t)` along vertical lines. -/
theorem continuous_re_truncVonMangoldtSum (Y σ : ℝ) :
    Continuous (fun t : ℝ ↦ (truncVonMangoldtSum Y σ t).re) := by
  have hcont_s : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦
      ∑ n ∈ s, (Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      rcases Nat.eq_zero_or_pos a with rfl | hn
      · simp [continuous_const]
      · exact continuous_const.div
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))
          (fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))
  have heq : (fun t : ℝ ↦ (truncVonMangoldtSum Y σ t).re) =
      fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    ext t; rw [truncVonMangoldtSum_def]
  rw [heq]
  exact Complex.continuous_re.comp (hcont_s _)

/-- Quotient perturbation lower bound: if `B₂ - E₂ ≤ A₂`, `0 < A₁ ≤ B₁ + E₁`, `0 < B₁`,
`B₂ ≤ W * B₁`, `0 ≤ B₂ - E₂`, `0 ≤ E₁`, `0 ≤ E₂`, `0 ≤ W`, `0 < S ≤ B₁`, and `W * E₁ + E₂ ≤ η * S`,
then `B₂ / B₁ - η ≤ A₂ / A₁`. -/
theorem div_sub_div_ge_of_perturbation
    {A₁ A₂ B₁ B₂ E₁ E₂ W S η : ℝ}
    (hA₂ : B₂ - E₂ ≤ A₂) (hA₁_pos : 0 < A₁) (hA₁_le : A₁ ≤ B₁ + E₁)
    (hB₁_pos : 0 < B₁) (hB₂_le : B₂ ≤ W * B₁) (hnum_nn : 0 ≤ B₂ - E₂)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hW : 0 ≤ W) (hS_pos : 0 < S) (hS_le : S ≤ B₁)
    (herr : W * E₁ + E₂ ≤ η * S) :
    B₂ / B₁ - η ≤ A₂ / A₁ := by
  have hB₁E_pos : 0 < B₁ + E₁ := by linarith
  have hstep1 : (B₂ - E₂) / (B₁ + E₁) ≤ A₂ / A₁ :=
    (div_le_div_of_nonneg_left hnum_nn hA₁_pos hA₁_le).trans
      (div_le_div_of_nonneg_right hA₂ hA₁_pos.le)
  have hstep2 : B₂ / B₁ - η ≤ (B₂ - E₂) / (B₁ + E₁) := by
    rw [div_sub' hB₁_pos.ne', div_le_div_iff₀ hB₁_pos hB₁E_pos]
    have h1 : B₂ * E₁ ≤ W * B₁ * E₁ := mul_le_mul_of_nonneg_right hB₂_le hE₁
    have hη_nn : 0 ≤ η := by
      have hWE : 0 ≤ W * E₁ + E₂ := add_nonneg (mul_nonneg hW hE₁) hE₂
      exact nonneg_of_mul_nonneg_left (hWE.trans herr) hS_pos
    have h2 : (W * E₁ + E₂) * B₁ ≤ η * B₁ * (B₁ + E₁) := by
      calc (W * E₁ + E₂) * B₁ ≤ (η * S) * B₁ := mul_le_mul_of_nonneg_right herr hB₁_pos.le
        _ ≤ (η * B₁) * B₁ := by gcongr
        _ ≤ η * B₁ * (B₁ + E₁) := by nlinarith [mul_nonneg (mul_nonneg hη_nn hB₁_pos.le) hE₁]
    nlinarith
  exact hstep2.trans hstep1

/-- **Theorem 1.1 (`\label{thm1}`, existential form)**: for every `A > 0` and `β ∈ (0, 1)`, there
exist `C > 0` and `T₀` such that for all `T ≥ T₀`, there exists `t ∈ [T^β, T]` satisfying
`-Re(ζ'/ζ(σ_A(T) + it)) ≥ ((e^A - 1)/A) log_2 T - C * (log_2 T / log_3 T)`. -/
theorem exists_neg_re_logDeriv_riemannZeta_ge_near_one
    {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Icc (T ^ β) T,
          (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T) ≤
            -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re := by
  set κ : ℝ := (1 - β) / 8
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  set δ : ℝ := (1 - β) / 8
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C_p, hC_p, U₁, hU₁, hprime⟩ :=
    exists_abs_sum_prime_nearOneResonatorCoeff_sub_le hA hκ_pos le_rfl
  obtain ⟨U₂, hU₂, hres_sq⟩ := exists_tsum_nearOneResonatorCoeff_sq_le hκ_pos le_rfl hδ_pos
  obtain ⟨T_app, hT_app, happ⟩ :=
    exists_approx_err_le_of_isZeroFreeRectZeta (A := A) (β := β) (ε := 1 / 12) (η_err := 1)
      hA hβ0 (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨T_bad, hT_bad, hbad_vol⟩ := exists_volume_badSetZeta_le hA
  set C : ℝ := C_p + 2
  have hC_pos : 0 < C := by positivity
  have hlim_err1 : Tendsto (fun T : ℝ ↦
      (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (1 : ℝ) / T ^ (5 * (1 - β) / 8)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 1 (by linarith)
    have hlog2 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 1 (by dsimp only [κ, δ]; linarith)
    have heq : (fun T : ℝ ↦ (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)) =ᶠ[atTop]
        fun T : ℝ ↦ 2 * ((Real.log T) ^ (1 : ℝ) / T ^ (5 * (1 - β) / 8)) +
          16 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT
      have hp1 : T ^ (2 * κ + δ) * T ^ β / T = (T ^ (5 * (1 - β) / 8))⁻¹ := by
        rw [← Real.rpow_add hT_pos]
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; dsimp only [κ, δ]; ring
      have hp2 : T ^ (2 * κ + δ) / T = (T ^ (1 - (2 * κ + δ)))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      calc (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T)
          = 2 * (T ^ (2 * κ + δ) * T ^ β / T) * Real.log T +
              16 * (T ^ (2 * κ + δ) / T) * Real.log T := by
            field_simp [hT_pos.ne', hlog_pos.ne']; ring
        _ = 2 * ((Real.log T) ^ (1 : ℝ) / T ^ (5 * (1 - β) / 8)) +
              16 * ((Real.log T) ^ (1 : ℝ) / T ^ (1 - (2 * κ + δ))) := by
            rw [hp1, hp2, Real.rpow_one]; ring
    rw [tendsto_congr' heq]
    simpa only [mul_zero, add_zero] using (hlog1.const_mul 2).add (hlog2.const_mul 16)
  have hlim_err2 : Tendsto (fun T : ℝ ↦
      (24 * (Real.log T) ^ (240 : ℝ) * T ^ (2 * κ + δ) *
        (T ^ β + 8 + T ^ (2 / 5 : ℝ))) / (T / Real.log T)) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (241 : ℝ) / T ^ (5 * (1 - β) / 8)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 241 (by linarith)
    have hlog2 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (241 : ℝ) / T ^ (1 - (2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 241 (by dsimp only [κ, δ]; linarith)
    have hlog3 : Tendsto (fun T : ℝ ↦
        (Real.log T) ^ (241 : ℝ) / T ^ (3 / 5 - (2 * κ + δ))) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop 241 (by dsimp only [κ, δ]; linarith)
    have heq : (fun T : ℝ ↦ (24 * (Real.log T) ^ (240 : ℝ) * T ^ (2 * κ + δ) *
        (T ^ β + 8 + T ^ (2 / 5 : ℝ))) / (T / Real.log T)) =ᶠ[atTop]
        fun T : ℝ ↦ 24 * ((Real.log T) ^ (241 : ℝ) / T ^ (5 * (1 - β) / 8)) +
          192 * ((Real.log T) ^ (241 : ℝ) / T ^ (1 - (2 * κ + δ))) +
          24 * ((Real.log T) ^ (241 : ℝ) / T ^ (3 / 5 - (2 * κ + δ))) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT
      have hlog241 : (Real.log T) ^ (240 : ℝ) * Real.log T = (Real.log T) ^ (241 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Real.log T)]
        rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hp1 : T ^ (2 * κ + δ) * T ^ β / T = (T ^ (5 * (1 - β) / 8))⁻¹ := by
        rw [← Real.rpow_add hT_pos]
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; dsimp only [κ, δ]; ring
      have hp2 : T ^ (2 * κ + δ) / T = (T ^ (1 - (2 * κ + δ)))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      have hp3 : T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) / T =
          (T ^ (3 / 5 - (2 * κ + δ)))⁻¹ := by
        rw [← Real.rpow_add hT_pos]
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
        congr 1; ring
      calc (24 * (Real.log T) ^ (240 : ℝ) * T ^ (2 * κ + δ) *
              (T ^ β + 8 + T ^ (2 / 5 : ℝ))) / (T / Real.log T)
          = 24 * (T ^ (2 * κ + δ) * T ^ β / T) * ((Real.log T) ^ (240 : ℝ) * Real.log T) +
              192 * (T ^ (2 * κ + δ) / T) * ((Real.log T) ^ (240 : ℝ) * Real.log T) +
              24 * (T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) / T) *
                ((Real.log T) ^ (240 : ℝ) * Real.log T) := by
            field_simp [hT_pos.ne', hlog_pos.ne']; ring
        _ = 24 * ((Real.log T) ^ (241 : ℝ) / T ^ (5 * (1 - β) / 8)) +
              192 * ((Real.log T) ^ (241 : ℝ) / T ^ (1 - (2 * κ + δ))) +
              24 * ((Real.log T) ^ (241 : ℝ) / T ^ (3 / 5 - (2 * κ + δ))) := by
            rw [hlog241, hp1, hp2, hp3]; ring
    rw [tendsto_congr' heq]
    simpa only [mul_zero, add_zero] using
      ((hlog1.const_mul 24).add (hlog2.const_mul 192)).add (hlog3.const_mul 24)
  have hev_e1 : ∀ᶠ T : ℝ in atTop,
      (2 * T ^ (2 * κ + δ) * (T ^ β + 8)) / (T / Real.log T) ≤ 1 / 2 :=
    hlim_err1.eventually (ge_mem_nhds (by norm_num))
  have hev_e2 : ∀ᶠ T : ℝ in atTop,
      (24 * (Real.log T) ^ (240 : ℝ) * T ^ (2 * κ + δ) *
        (T ^ β + 8 + T ^ (2 / 5 : ℝ))) / (T / Real.log T) ≤ 1 / 2 :=
    hlim_err2.eventually (ge_mem_nhds (by norm_num))
  have hev_X_le_Y : ∀ᶠ T : ℝ in atTop,
      κ * Real.log T * iterLog2 T ≤ (Real.log T) ^ (240 : ℝ) := by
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
      _ ≤ (Real.log T) ^ (240 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  have hev_L₃_ratio : ∀ᶠ T : ℝ in atTop,
      (Real.exp A - 1) / A * iterLog2 T - (C_p + 2) * iterLog3 T ≥
        (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T) ∧
      (C_p + 2) * iterLog3 T ≤ (Real.exp A - 1) / A * iterLog2 T := by
    have hc_pos : 0 < (Real.exp A - 1) / A := by
      have : 0 < Real.exp A - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hA)
      positivity
    filter_upwards [tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_iterLog3_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop.eventually (ge_mem_nhds zero_lt_one),
      tendsto_iterLog2_div_iterLog3_atTop.eventually
        (eventually_ge_atTop ((C_p + 2) / ((Real.exp A - 1) / A)))]
      with T hL₂_ge1 hL₃_ge1 hratio hdom
    have hL₂_pos : 0 < iterLog2 T := by linarith
    have hL₃_pos : 0 < iterLog3 T := by linarith
    have hden_pos : 0 < iterLog2 T / iterLog3 T := div_pos hL₂_pos hL₃_pos
    have h1 : iterLog3 T ≤ iterLog2 T / iterLog3 T := (div_le_one hden_pos).mp hratio
    have hC_ge : C_p + 2 ≤ C := by dsimp only [C]; linarith
    have h2 : (C_p + 2) * iterLog3 T ≤ (Real.exp A - 1) / A * iterLog2 T := by
      have hmul := (div_le_iff₀ hc_pos).mp hdom
      have hL₂_eq : iterLog2 T = (iterLog2 T / iterLog3 T) * iterLog3 T := by
        field_simp [hL₃_pos.ne']
      nlinarith
    exact ⟨by nlinarith, h2⟩
  set T_floor : ℝ := max (Real.exp (Real.exp (Real.exp 1)))
    (max U₁ (max U₂ (max T_app T_bad)))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop T_floor).and (hev_e1.and (hev_e2.and (hev_X_le_Y.and hev_L₃_ratio))))
  refine ⟨C, hC_pos, T₀, (le_max_left _ _).trans (hT₀ T₀ le_rfl).1, fun T hT ↦ ?_⟩
  obtain ⟨hT_fl, he1, he2, hXY, hL₃_bd, hpos_main⟩ := hT₀ T hT
  have hT_eee : Real.exp (Real.exp (Real.exp 1)) ≤ T := (le_max_left _ _).trans hT_fl
  have hT_U₁ : U₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_fl
  have hT_U₂ : U₂ ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_fl
  have hT_app : T_app ≤ T :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT_fl
  have hT_bad : T_bad ≤ T :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT_fl
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_eee
  have hT_gt1 : 1 < T :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hT_eee
  have hT_exp1 : Real.exp 1 ≤ T :=
    (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hT_eee
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hT_exp1
    rwa [Real.log_exp] at h1
  have hlogT_pos : 0 < Real.log T := by linarith
  have hL₃_ge1 : 1 ≤ iterLog3 T := by
    have hL₂_e : Real.exp 1 ≤ iterLog2 T := by
      have h1 := Real.log_le_log (Real.exp_pos _) hT_eee
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      simpa only [iterLog2_def] using h2
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_e
    rw [Real.log_exp] at h1
    simpa only [iterLog3_eq_log_iterLog2] using h1
  have hTβ_le_T : T ^ β ≤ T := by
    calc T ^ β ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ1.le
      _ = T := Real.rpow_one T
  set L₂ : ℝ := iterLog2 T
  set L₃ : ℝ := iterLog3 T
  set σ : ℝ := sigmaNearOneZeta A T
  set X : ℝ := κ * Real.log T * L₂
  set Y : ℝ := (Real.log T) ^ (240 : ℝ)
  have hσ_nn : 0 ≤ σ := by
    have := (happ T hT_app).1
    dsimp only [σ] at *; linarith
  have hY_ge4 : 4 ≤ Y := by
    dsimp only [Y]
    have h4_le_logT : (4 : ℝ) ≤ Real.log T := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he_sq : (4 : ℝ) ≤ Real.exp 2 := by
        have := pow_le_pow_left₀ zero_le_two he2 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
      have h2 := Real.log_le_log (Real.exp_pos _) hT_eee
      rw [Real.log_exp] at h2
      exact le_trans he_sq ((Real.exp_le_exp.mpr he2).trans h2)
    calc (4 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ (Real.log T) ^ (240 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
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
  -- Truncation of `I₁(R, T)` and `I₂(R, T)` to `[T^β, T]`.
  set I1 : ℝ := zetaResonatorFullMoment1 X T
  set I2 : ℝ := zetaResonatorFullMoment2 X Y σ T
  set M1 : ℝ := zetaResonatorMoment1 X β T
  set M2 : ℝ := zetaResonatorMoment2 X Y σ β T
  have hM1_trunc := abs_integral_even_mul_resonator_sub_two_mul_Icc_le
    (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl)
    zero_le_one (fun _ ↦ by norm_num) (fun t ↦ norm_nearOneResonatorZeta_le X t) hβ1 hT_exp1
  have hM1_diff : |I1 - 2 * M1| ≤ 2 * T ^ (2 * κ + δ) * (T ^ β + 8) := by
    have h1 : (∫ t : ℝ, (1 : ℝ) * ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)) = I1 := by
      dsimp only [I1]; rw [zetaResonatorFullMoment1_def]; simp_rw [one_mul]
    have h2 : (∫ t in T ^ β..T, (1 : ℝ) * ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)) = M1 := by
      dsimp only [M1]; rw [zetaResonatorMoment1_def]; simp_rw [one_mul]
    rw [h1, h2] at hM1_trunc
    calc |I1 - 2 * M1| ≤ 2 * 1 * R_max ^ 2 * (T ^ β + 8) := hM1_trunc
      _ ≤ 2 * 1 * T ^ (2 * κ + δ) * (T ^ β + 8) := by gcongr
      _ = 2 * T ^ (2 * κ + δ) * (T ^ β + 8) := by ring
  have hM2_trunc := abs_integral_even_mul_resonator_sub_two_mul_Icc_le
    (continuous_re_truncVonMangoldtSum Y σ) (re_truncVonMangoldtSum_neg Y σ)
    (by positivity) hw_bd (fun t ↦ norm_nearOneResonatorZeta_le X t) hβ1 hT_exp1
  have hM2_diff : |I2 - 2 * M2| ≤ 12 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) := by
    calc |I2 - 2 * M2| ≤ 2 * (6 * Y) * R_max ^ 2 * (T ^ β + 8) := hM2_trunc
      _ ≤ 2 * (6 * Y) * T ^ (2 * κ + δ) * (T ^ β + 8) := by gcongr
      _ = 12 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) := by ring
  -- Lower bounds on `I₁`, `M₁`, and `I₂`.
  set S_log : ℝ := T / Real.log T
  have hS_pos : 0 < S_log := div_pos hT_pos hlogT_pos
  have hI1_ge : 2 * S_log ≤ I1 := by
    have h4_le : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsqrt2 : 2 ≤ Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_sq zero_le_two).symm.trans_le (Real.sqrt_le_sqrt h4_le)
    calc 2 * S_log ≤ Real.sqrt (2 * Real.pi) * S_log :=
          mul_le_mul_of_nonneg_right hsqrt2 hS_pos.le
      _ ≤ I1 := zetaResonatorFullMoment1_ge_diagonal X hT_gt1
  have he1_mul : 2 * T ^ (2 * κ + δ) * (T ^ β + 8) ≤ (1 / 2) * S_log :=
    (div_le_iff₀ hS_pos).mp he1
  have he2_mul : 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) ≤ (1 / 2) * S_log :=
    (div_le_iff₀ hS_pos).mp he2
  have h2M1_ge : (3 / 2) * S_log ≤ 2 * M1 := by
    have h1 := (abs_sub_le_iff.mp hM1_diff).1
    linarith
  have hM1_pos : 0 < M1 := by linarith
  have hM1_le_I1 : M1 ≤ I1 := zetaResonatorMoment1_le_fullMoment1 X hT_gt1 hTβ_le_T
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
  -- Pass from `I₂ / I₁` to `M₂ / M₁`.
  set E1 : ℝ := 2 * T ^ (2 * κ + δ) * (T ^ β + 8)
  set E2 : ℝ := 12 * Y * T ^ (2 * κ + δ) * (T ^ β + 8)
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
  have hM2_div_M1 : I2 / I1 - 1 / 2 ≤ M2 / M1 := by
    have h1 := abs_sub_le_iff.mp hM1_diff
    have h2 := abs_sub_le_iff.mp hM2_diff
    have hT25_nn : 0 ≤ T ^ (2 / 5 : ℝ) := Real.rpow_nonneg hT_pos.le _
    have hYT_nn : 0 ≤ Y * T ^ (2 * κ + δ) := by positivity
    have hE2_le : E2 ≤ (1 / 2) * S_log := by
      have hprod_le : Y * T ^ (2 * κ + δ) * (T ^ β + 8) ≤
          Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hYT_nn
      have hE2_expand : E2 ≤ 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by
        dsimp only [E2]; linarith
      linarith
    have hcoef_ge2 : 2 ≤ (Real.exp A - 1) / A * L₂ - C_p * L₃ := by
      have hCp_nn : 0 ≤ C_p * L₃ := by positivity
      dsimp only [L₂, L₃] at *; linarith [hpos_main]
    have hI2_ge_2S : 2 * S_log ≤ I2 := by
      calc 2 * S_log ≤ 2 * I1 := by linarith
        _ ≤ ((Real.exp A - 1) / A * L₂ - C_p * L₃) * I1 :=
            mul_le_mul_of_nonneg_right hcoef_ge2 (by linarith)
        _ ≤ I2 := hI2_ge
    have hdiv_eq : M2 / M1 = (2 * M2) / (2 * M1) := by ring
    rw [hdiv_eq]
    have herr_eq : 6 * Y * E1 + E2 = 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) := by
      dsimp only [E1, E2]; ring
    have herr_le : 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8) ≤
        24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by
      have hT25_nn : 0 ≤ T ^ (2 / 5 : ℝ) := Real.rpow_nonneg hT_pos.le _
      have hprod_le : Y * T ^ (2 * κ + δ) * (T ^ β + 8) ≤
          Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT25_nn]) hYT_nn
      linarith only [hprod_le]
    refine div_sub_div_ge_of_perturbation (E₁ := E1) (E₂ := E2) (W := 6 * Y)
      (S := S_log) (η := 1 / 2)
      (by linarith only [h2.1, h2.2]) (by linarith only [h2M1_ge, hS_pos])
      (by linarith only [h1.1, h1.2]) (by linarith only [hI1_ge, hS_pos])
      hI2_le_6YI1 (by linarith only [hI2_ge_2S, hE2_le, hS_pos])
      (by positivity) (by positivity)
      (by positivity) hS_pos (by linarith only [hI1_ge, hS_pos])
      (by linarith only [herr_eq, herr_le, he2_mul])
  -- Remove the bad height set `𝔅(T)` (`badSetZeta A T`).
  set g₁ : ℝ → ℝ := fun t ↦ ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)
  set g₂ : ℝ → ℝ := fun t ↦ (truncVonMangoldtSum Y σ t).re * g₁ t
  set I_seg : Set ℝ := Set.Icc (T ^ β) T
  set B_bad : Set ℝ := badSetZeta A T
  set G_good : Set ℝ := I_seg \ B_bad
  have hg₁_cont : Continuous g₁ :=
    ((continuous_nearOneResonatorZeta X).norm.pow 2).mul
      (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
  have hg₂_cont : Continuous g₂ := (continuous_re_truncVonMangoldtSum Y σ).mul hg₁_cont
  have hM1_icc : ∫ t in I_seg, g₁ t = M1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTβ_le_T]
    change ∫ t in T ^ β..T, ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) =
      zetaResonatorMoment1 X β T
    rw [zetaResonatorMoment1_def]
  have hM2_icc : ∫ t in I_seg, g₂ t = M2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTβ_le_T]
    change ∫ t in T ^ β..T, (truncVonMangoldtSum Y σ t).re *
        (‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) =
      zetaResonatorMoment2 X Y σ β T
    rw [zetaResonatorMoment2_def]
    congr 1; ext t; ring
  set M1_good : ℝ := ∫ t in G_good, g₁ t
  set M2_good : ℝ := ∫ t in G_good, g₂ t
  set G1 : ℝ := T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ)
  set G2 : ℝ := 6 * Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ)
  have hB_meas : MeasurableSet B_bad := measurableSet_badSetZeta A T
  have hM1_split : (∫ t in I_seg ∩ B_bad, g₁ t) + M1_good = M1 := by
    rw [← hM1_icc]
    exact MeasureTheory.integral_inter_add_sdiff hB_meas hg₁_cont.continuousOn.integrableOn_Icc
  have hM2_split : (∫ t in I_seg ∩ B_bad, g₂ t) + M2_good = M2 := by
    rw [← hM2_icc]
    exact MeasureTheory.integral_inter_add_sdiff hB_meas hg₂_cont.continuousOn.integrableOn_Icc
  have hvol_bad : MeasureTheory.volume (I_seg ∩ B_bad) ≤ ENNReal.ofReal (T ^ (2 / 5 : ℝ)) :=
    (measure_mono Set.inter_subset_right).trans (hbad_vol T hT_bad)
  have hvol_real_le : (MeasureTheory.volume (I_seg ∩ B_bad)).toReal ≤ T ^ (2 / 5 : ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvol_bad).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hT_pos.le _))
  have hM1_bad_bd : |∫ t in I_seg ∩ B_bad, g₁ t| ≤ G1 := by
    have hpt : ∀ t ∈ I_seg ∩ B_bad, ‖g₁ t‖ ≤ T ^ (2 * κ + δ) := fun t _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))]
      exact le_trans (mul_le_mul_of_nonneg_right (hR_pt_sq t) (gaussianWindow_nonneg _))
        (mul_le_of_le_one_right (Real.rpow_nonneg hT_pos.le _) (gaussianWindow_le_one _))
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hvol_bad.trans_lt ENNReal.ofReal_lt_top) hpt
    rw [Real.norm_eq_abs, MeasureTheory.measureReal_def] at hbd
    calc |∫ t in I_seg ∩ B_bad, g₁ t|
        ≤ T ^ (2 * κ + δ) * (MeasureTheory.volume (I_seg ∩ B_bad)).toReal := hbd
      _ ≤ T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hvol_real_le (Real.rpow_nonneg hT_pos.le _)
  have hM2_bad_bd : |∫ t in I_seg ∩ B_bad, g₂ t| ≤ G2 := by
    have hpt : ∀ t ∈ I_seg ∩ B_bad, ‖g₂ t‖ ≤ 6 * Y * T ^ (2 * κ + δ) := fun t _ ↦ by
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
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hvol_bad.trans_lt ENNReal.ofReal_lt_top) hpt
    rw [Real.norm_eq_abs, MeasureTheory.measureReal_def] at hbd
    calc |∫ t in I_seg ∩ B_bad, g₂ t|
        ≤ 6 * Y * T ^ (2 * κ + δ) * (MeasureTheory.volume (I_seg ∩ B_bad)).toReal := hbd
      _ ≤ 6 * Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hvol_real_le (by positivity)
  have hG1_le : G1 ≤ (1 / 2) * S_log := by
    have hT25_nn : 0 ≤ T ^ (2 / 5 : ℝ) := Real.rpow_nonneg hT_pos.le _
    have hTb_nn : 0 ≤ T ^ β := Real.rpow_nonneg hT_pos.le _
    have hT_kd_nn : 0 ≤ T ^ (2 * κ + δ) := Real.rpow_nonneg hT_pos.le _
    have h1_le_24Y : (1 : ℝ) ≤ 24 * Y := by linarith only [hY_ge4]
    have hT25_le_sum : T ^ (2 / 5 : ℝ) ≤ T ^ β + 8 + T ^ (2 / 5 : ℝ) := by
      have h8 : 0 ≤ T ^ β + 8 := by positivity
      linarith only [h8]
    have hG1_le_he2 : G1 ≤ 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by
      calc G1 = 1 * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) := by dsimp only [G1]; ring
        _ ≤ (24 * Y) * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by
            gcongr
        _ = 24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by ring
    linarith only [hG1_le_he2, he2_mul]
  have hM1_good_pos : 0 < M1_good := by
    have hb := (abs_le.mp hM1_bad_bd).2
    have h2 : (3 / 2 : ℝ) * S_log ≤ 2 * M1 := h2M1_ge
    linarith only [hM1_split, hb, hG1_le, h2, hS_pos]
  have hM1_ge_34S : (3 / 4 : ℝ) * S_log ≤ M1 := by
    have h2 : (3 / 2 : ℝ) * S_log ≤ 2 * M1 := h2M1_ge
    linarith only [h2]
  have hM2_le_6YM1 : M2 ≤ 6 * Y * M1 := by
    rw [← hM2_icc, ← hM1_icc, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hg₂_cont.continuousOn.integrableOn_Icc
      (hg₁_cont.continuousOn.integrableOn_Icc.const_mul (6 * Y)) measurableSet_Icc fun t _ ↦ ?_
    dsimp only [g₂]
    have hre := (le_abs_self _).trans (hw_bd t)
    exact mul_le_mul_of_nonneg_right hre
      (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))
  have hM2g_div_M1g : M2 / M1 - 1 / 2 ≤ M2_good / M1_good := by
    have h1 := abs_le.mp hM1_bad_bd
    have h2 := abs_le.mp hM2_bad_bd
    have hYT_nn : 0 ≤ Y * T ^ (2 * κ + δ) := by positivity
    have hT25_le : T ^ (2 / 5 : ℝ) ≤ T ^ β + 8 + T ^ (2 / 5 : ℝ) := by
      have h8 : 0 ≤ T ^ β + 8 := by positivity
      linarith only [h8]
    have hmul_T : Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ) ≤
        Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hT25_le hYT_nn
    have hG2_le : G2 ≤ (1 / 4) * S_log := by
      have h4G2 : 4 * G2 = 24 * (Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ)) := by
        dsimp only [G2]; ring
      have he2_r : 24 * (Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ))) ≤ 1 / 2 * S_log := by
        have hring : 24 * (Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ))) =
            24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by ring
        linarith only [hring, he2_mul]
      linarith only [h4G2, hmul_T, he2_r, hS_pos]
    have hM2_ge : (3 / 4 : ℝ) * S_log ≤ M2 := by
      have hI2_div : 2 ≤ I2 / I1 := by
        have hCp_nn : 0 ≤ C_p * L₃ := by positivity
        have h2_le : 2 ≤ (C_p + 2) * L₃ - C_p * L₃ := by
          have hring : (C_p + 2) * L₃ - C_p * L₃ = 2 * L₃ := by ring
          linarith only [hring, hL₃_ge1]
        have hcoef : 2 ≤ (Real.exp A - 1) / A * L₂ - C_p * L₃ := by
          linarith only [h2_le, hpos_main]
        exact hcoef.trans ((le_div_iff₀ (by linarith only [hS_pos, hI1_ge])).mpr hI2_ge)
      have hM2_div_ge : 3 / 2 ≤ M2 / M1 := by linarith only [hI2_div, hM2_div_M1]
      have hmul := (le_div_iff₀ hM1_pos).mp hM2_div_ge
      linarith only [hmul, hM1_ge_34S, hS_pos]
    have hM2_sub_G2 : 0 ≤ M2 - G2 := by linarith only [hM2_ge, hG2_le, hS_pos]
    have hA2_ge : M2 - G2 ≤ M2_good := by linarith only [hM2_split, h2.2]
    have hA1_le : M1_good ≤ M1 + G1 := by linarith only [hM1_split, h1.1, h1.2]
    have herr_le : 6 * Y * G1 + G2 ≤ (1 / 2) * ((3 / 4 : ℝ) * S_log) := by
      have herr_eq : 6 * Y * G1 + G2 = 12 * (Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ)) := by
        dsimp only [G1, G2]; ring
      have he2_r : 24 * (Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ))) ≤ 1 / 2 * S_log := by
        have hring : 24 * (Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ))) =
            24 * Y * T ^ (2 * κ + δ) * (T ^ β + 8 + T ^ (2 / 5 : ℝ)) := by ring
        linarith only [hring, he2_mul]
      have hnonneg : 0 ≤ 12 * (Y * T ^ (2 * κ + δ) * T ^ (2 / 5 : ℝ)) := by positivity
      linarith only [herr_eq, hmul_T, he2_r, hnonneg, hS_pos]
    exact div_sub_div_ge_of_perturbation (E₁ := G1) (E₂ := G2) (W := 6 * Y)
      (S := (3 / 4 : ℝ) * S_log) (η := 1 / 2)
      hA2_ge hM1_good_pos hA1_le hM1_pos hM2_le_6YM1 hM2_sub_G2
      (by positivity) (by positivity) (by positivity) (by positivity) hM1_ge_34S herr_le
  -- Extract a good height `t ∈ G_good` where `Re(truncVonMangoldtSum Y σ t) ≥ M2_good / M1_good`.
  have hex_good : ∃ t ∈ G_good, M2_good / M1_good ≤ (truncVonMangoldtSum Y σ t).re := by
    by_contra hnot
    push Not at hnot
    set R_q : ℝ := M2_good / M1_good
    set h_err : ℝ → ℝ := fun t ↦ R_q * g₁ t - g₂ t
    have hG_meas : MeasurableSet G_good := measurableSet_Icc.diff hB_meas
    have hg₁_G_int : IntegrableOn g₁ G_good :=
      hg₁_cont.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
    have hg₂_G_int : IntegrableOn g₂ G_good :=
      hg₂_cont.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
    have hh_int : IntegrableOn h_err G_good :=
      (hg₁_G_int.const_mul R_q).sub hg₂_G_int
    have hh_nn : ∀ t ∈ G_good, 0 ≤ h_err t := fun t ht ↦ by
      dsimp only [h_err, g₂]
      have hg1_nn : 0 ≤ g₁ t := mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hnot t ht).le hg1_nn)
    have hh_int_zero : ∫ t in G_good, h_err t = 0 := by
      dsimp only [h_err]
      rw [MeasureTheory.integral_sub (hg₁_G_int.const_mul R_q) hg₂_G_int,
        MeasureTheory.integral_const_mul]
      change R_q * M1_good - M2_good = 0
      dsimp only [R_q]
      rw [div_mul_cancel₀ _ hM1_good_pos.ne', sub_self]
    have hh_ae : h_err =ᵐ[MeasureTheory.volume.restrict G_good] 0 :=
      (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
        ((MeasureTheory.ae_restrict_iff' hG_meas).mpr (Filter.Eventually.of_forall hh_nn))
        hh_int).mp hh_int_zero
    have hg1_ae : g₁ =ᵐ[MeasureTheory.volume.restrict G_good] 0 := by
      filter_upwards [hh_ae, MeasureTheory.ae_restrict_mem hG_meas] with t hht htG
      have hdiff_ne : R_q - (truncVonMangoldtSum Y σ t).re ≠ 0 := sub_ne_zero.mpr (hnot t htG).ne'
      have hfac : (R_q - (truncVonMangoldtSum Y σ t).re) * g₁ t = 0 := by
        have h0 : R_q * g₁ t - (truncVonMangoldtSum Y σ t).re * g₁ t = 0 := hht
        linarith only [h0]
      exact (mul_eq_zero.mp hfac).resolve_left hdiff_ne
    have hM1g_zero : M1_good = 0 := by
      dsimp only [M1_good]
      rw [MeasureTheory.integral_congr_ae hg1_ae]
      simp only [Pi.zero_apply, MeasureTheory.integral_zero]
    linarith only [hM1g_zero, hM1_good_pos]
  obtain ⟨t, htG, ht_re_ge⟩ := hex_good
  obtain ⟨ht_icc, ht_not_bad⟩ := htG
  have hzf : IsZeroFreeRectZeta (sigmaNearOneZeta A T - 1 / 12) t
      ((Real.log T) ^ (20 / (1 / 12 : ℝ))) := by
    have hY_eq : Y = (Real.log T) ^ (20 / (1 / 12 : ℝ)) := by
      dsimp only [Y]; congr 1; norm_num
    rw [← hY_eq]
    exact isZeroFreeRectZeta_of_not_mem_badSetZeta hβ0 hT_gt1 ht_icc ht_not_bad
  have herr : ‖-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I) -
      truncVonMangoldtSum Y σ t‖ ≤ 1 := by
    have hY_eq : Y = (Real.log T) ^ (20 / (1 / 12 : ℝ)) := by
      dsimp only [Y]; congr 1; norm_num
    have h0 := (happ T hT_app).2.2.2 t ht_icc hzf
    dsimp only [σ]; rwa [hY_eq]
  have hre_diff : |(truncVonMangoldtSum Y σ t).re -
      (-(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re)| ≤ 1 := by
    have h1 : ((truncVonMangoldtSum Y σ t) -
        (-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I))).re =
        (truncVonMangoldtSum Y σ t).re -
          (-(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re) := by
      rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add]
    rw [← h1]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_sub_rev]
    exact herr
  have hI2_div : (Real.exp A - 1) / A * L₂ - C_p * L₃ ≤ I2 / I1 :=
    (le_div_iff₀ (by linarith only [hS_pos, hI1_ge])).mpr hI2_ge
  have h1 := (abs_sub_le_iff.mp hre_diff).1
  have h2L₃ : (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ + 2 ≤
      (Real.exp A - 1) / A * L₂ - C_p * L₃ := by
    have hring : (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ + 2 =
        ((Real.exp A - 1) / A * L₂ - C_p * L₃) - 2 * (L₃ - 1) := by ring
    linarith only [hring, hL₃_ge1]
  have hfinal :
      (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T) ≤
        -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re := by
    calc (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T)
        ≤ (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ := hL₃_bd
      _ ≤ ((Real.exp A - 1) / A * L₂ - C_p * L₃) - 2 := by linarith only [h2L₃]
      _ ≤ I2 / I1 - 2 := by linarith only [hI2_div]
      _ ≤ M2 / M1 - 3 / 2 := by linarith only [hM2_div_M1]
      _ ≤ M2_good / M1_good - 1 := by linarith only [hM2g_div_M1g]
      _ ≤ (truncVonMangoldtSum Y σ t).re - 1 := by linarith only [ht_re_ge]
      _ ≤ -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re := by
          linarith only [h1]
  exact ⟨t, ht_icc, hfinal⟩

/-- **Theorem 1.1 (`\label{thm1}`, `sSup` real-part form)**: for every `A > 0` and `β ∈ (0, 1)`,
there exist `C > 0` and `T₀` such that for all `T ≥ T₀`,
`sSup { -Re(ζ'/ζ(σ_A(T) + it)) | t ∈ [T^β, T] } ≥ ((e^A - 1)/A) log_2 T - C * (log_2 T / log_3 T)`.
-/
theorem sSup_neg_re_logDeriv_riemannZeta_ge_near_one
    {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T) ≤
          sSup ((fun t : ℝ ↦
            -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re) ''
            Set.Icc (T ^ β) T) := by
  obtain ⟨C, hC, T₀, hT₀, hex⟩ := exists_neg_re_logDeriv_riemannZeta_ge_near_one hA hβ0 hβ1
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨t, ht, hbound⟩ := hex T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (hT₀.trans hT)
  have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
  have hbdd := bddAbove_neg_re_logDeriv_riemannZeta_image_Icc
    (sigmaNearOneZeta A T) hTβ_pos (ht.1.trans ht.2)
  exact hbound.trans (le_csSup hbdd ⟨t, ht, rfl⟩)

/-- **Theorem 1.1 (`\label{thm1}`, modulus existential form)**: for every `A > 0` and `β ∈ (0, 1)`,
there exist `C > 0` and `T₀` such that for all `T ≥ T₀`, there exists `t ∈ [T^β, T]` with
`‖ζ'/ζ(σ_A(T) + it)‖ ≥ ((e^A - 1)/A) log_2 T - C * (log_2 T / log_3 T)`. -/
theorem exists_norm_logDeriv_riemannZeta_ge_near_one
    {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Icc (T ^ β) T,
          (Real.exp A - 1) / A * iterLog2 T - C * (iterLog2 T / iterLog3 T) ≤
            ‖logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨C, hC, T₀, hT₀, hex⟩ := exists_neg_re_logDeriv_riemannZeta_ge_near_one hA hβ0 hβ1
  refine ⟨C, hC, T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨t, ht, hbound⟩ := hex T hT
  have hnorm_ge :
      -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re ≤
      ‖logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have h1 : -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re =
        (-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re := by simp
    rw [h1]
    exact (Complex.re_le_norm _).trans_eq (norm_neg _)
  exact ⟨t, ht, hbound.trans hnorm_ge⟩

end Papers.arxiv_2404_17250

end
