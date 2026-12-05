module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EnergyEstimates
public import Papers.arxiv_2405_03431.EulerBootstrap
public import Papers.arxiv_2405_03431.EulerBootstrapOrder2
public import Papers.arxiv_2405_03431.EulerEnergyClosure
public import Papers.arxiv_2405_03431.EulerEnergyDecay
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.GalerkinExistence
public import Papers.arxiv_2405_03431.GalerkinJetContinuity
public import Papers.arxiv_2405_03431.GalerkinODE
public import Papers.arxiv_2405_03431.NumericsAndScaling
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedBridge
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
public import Papers.arxiv_2405_03431.SymmetrizedTameH5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Global Nonlinear Stability in the Subcritical Regime

Carries out the global continuity-bootstrap continuation on `[1, ∞)` using `SymmetrizedBridge` and
`GalerkinExistence`, and proves Theorem 1 of `arXiv:2405.03431v1`
(`thm_main_parameterized`, `thm_main`, `thm_main_printed`) under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter
open scoped ContDiff

/-! ### 1. Global Bootstrap Continuation and Theorem 1 -/

private lemma symmH2Sq_le_M2_of_boot {K C₁ L_bar₀ δ_target : ℝ}
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hC₁ : 0 < C₁) (hC₁_le : C₁ ≤ 1)
    (hδt_le1 : δ_target ≤ 1) {ws zs z0 : ℝ → ℝ}
    (hws_per : Function.Periodic ws (2 * Real.pi))
    (hzs_per : Function.Periodic zs (2 * Real.pi))
    (hws_cd : ContDiff ℝ 3 ws) (hzs_cd : ContDiff ℝ 3 zs) (hz0_cd : ContDiff ℝ 3 z0)
    (hH2_le : perturbationH2Norm (fun x ↦ Real.tanh (ws x))
      (fun x ↦ invSymmVarL K (zs x) + L_bar₀) ≤ C₁)
    (hv_quarter : ∀ x, |Real.tanh (ws x)| ≤ 1 / 4)
    (hL_drift : |periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) -
      periodicMean2Pi (fun y ↦ invSymmVarL K (z0 y) + L_bar₀)| ≤ 1)
    (hz0_inf : ∀ x, |z0 x| ≤ 3 * δ_target) :
    symmH2Sq ws zs ≤ (15 + 15 * ((1 + K) / Real.sqrt K)) ^ 2 := by
  set κ : ℝ := (1 + K) / Real.sqrt K
  have hκ_pos : 0 < κ := by positivity
  have hw_s_bd : ∀ x, |ws x| ≤ 1 := fun x ↦ by
    simpa only [Real.artanh_tanh] using
      abs_artanh_le_one_of_abs_le_half ((hv_quarter x).trans (by norm_num))
  have hw_l2 : periodicL2Sq ws ≤ 9 := by
    have hn := periodicL2Norm_const_le zero_le_one hws_cd.continuous hw_s_bd
    have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hn 2
    rw [sq_periodicL2Norm] at hsq; linarith
  have hv_cd : ContDiff ℝ 2 (fun y ↦ Real.tanh (ws y)) :=
    Real.contDiff_tanh.comp (hws_cd.of_le (by norm_num))
  have hdv_le : periodicL2Norm (deriv (fun y ↦ Real.tanh (ws y))) ≤ C₁ := by
    refine le_trans ?_ hH2_le; rw [perturbationH2Norm_apply]
    linarith [periodicL2Norm_nonneg (deriv (deriv (fun y ↦ Real.tanh (ws y)))),
      periodicL2Norm_nonneg (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)),
      periodicL2Norm_nonneg (deriv (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)))]
  have hddv_le : periodicL2Norm (deriv (deriv (fun y ↦ Real.tanh (ws y)))) ≤ C₁ := by
    refine le_trans ?_ hH2_le; rw [perturbationH2Norm_apply]
    linarith [periodicL2Norm_nonneg (deriv (fun y ↦ Real.tanh (ws y))),
      periodicL2Norm_nonneg (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)),
      periodicL2Norm_nonneg (deriv (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)))]
  have hdL_le : periodicL2Norm (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)) ≤ C₁ := by
    refine le_trans ?_ hH2_le; rw [perturbationH2Norm_apply]
    linarith [periodicL2Norm_nonneg (deriv (fun y ↦ Real.tanh (ws y))),
      periodicL2Norm_nonneg (deriv (deriv (fun y ↦ Real.tanh (ws y)))),
      periodicL2Norm_nonneg (deriv (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀)))]
  have hddL_le : periodicL2Norm (deriv (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀))) ≤ C₁ := by
    refine le_trans ?_ hH2_le; rw [perturbationH2Norm_apply]
    linarith [periodicL2Norm_nonneg (deriv (fun y ↦ Real.tanh (ws y))),
      periodicL2Norm_nonneg (deriv (deriv (fun y ↦ Real.tanh (ws y)))),
      periodicL2Norm_nonneg (deriv (fun y ↦ invSymmVarL K (zs y) + L_bar₀))]
  have hdw_eq : deriv ws = fun x ↦
      (1 - Real.tanh (ws x) ^ 2)⁻¹ * deriv (fun y ↦ Real.tanh (ws y)) x := by
    ext x
    have hden : 1 - Real.tanh (ws x) ^ 2 ≠ 0 := by have := abs_le.mp (hv_quarter x); nlinarith
    have h1 := (((Real.one_sub_tanh_sq (ws x) ▸ Real.hasDerivAt_tanh (ws x)) :
      HasDerivAt Real.tanh (1 - Real.tanh (ws x) ^ 2) (ws x)).comp x
      ((hws_cd.differentiable (by norm_num) x).hasDerivAt)).deriv
    change deriv (fun y ↦ Real.tanh (ws y)) x = (1 - Real.tanh (ws x) ^ 2) * deriv ws x at h1
    rw [h1]; field_simp [hden]
  have hw1_l2 : periodicL2Sq (deriv ws) ≤ 4 := by
    rw [hdw_eq]
    have hpt : ∀ x, |(1 - Real.tanh (ws x) ^ 2)⁻¹ * deriv (fun y ↦ Real.tanh (ws y)) x| ≤
        2 * |deriv (fun y ↦ Real.tanh (ws y)) x| := fun x ↦ by
      rw [abs_mul, abs_inv]
      have hden : 15 / 16 ≤ 1 - Real.tanh (ws x) ^ 2 := by
        have := abs_le.mp (hv_quarter x); nlinarith
      rw [abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num) hden).trans (by norm_num))
        (abs_nonneg _)
    have hn := periodicL2Norm_le_of_abs_le
      (f := fun x ↦ (1 - Real.tanh (ws x) ^ 2)⁻¹ * deriv (fun y ↦ Real.tanh (ws y)) x)
      (g := fun x ↦ 2 * |deriv (fun y ↦ Real.tanh (ws y)) x|)
      (((continuous_const.sub ((Real.continuous_tanh.comp hws_cd.continuous).pow 2)).inv₀
        fun x ↦ by have := abs_le.mp (hv_quarter x); dsimp; nlinarith).mul
        (hv_cd.continuous_deriv (by norm_num)))
      (continuous_const.mul (hv_cd.continuous_deriv (by norm_num)).abs) hpt
    rw [periodicL2Norm_const_mul, abs_of_pos (by norm_num), periodicL2Norm_abs] at hn
    have hle : periodicL2Norm (fun x ↦ (1 - Real.tanh (ws x) ^ 2)⁻¹ *
        deriv (fun y ↦ Real.tanh (ws y)) x) ≤ 2 := hn.trans (by linarith)
    have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle 2
    rw [sq_periodicL2Norm] at hsq; linarith
  have hddw_l2 : periodicL2Sq (iteratedDeriv 2 ws) ≤ 100 := by
    have hv_cd' : ContDiff ℝ ((1 : ℕ∞) + 1) (fun y ↦ Real.tanh (ws y)) := hv_cd
    have hcomp : ∀ x, iteratedDeriv 2 ws x =
        (2 * Real.tanh (ws x) / (1 - Real.tanh (ws x) ^ 2) ^ 2) *
          deriv (fun y ↦ Real.tanh (ws y)) x ^ 2 +
        (1 - Real.tanh (ws x) ^ 2)⁻¹ * deriv (deriv (fun y ↦ Real.tanh (ws y))) x := fun x ↦ by
      have hden : 1 - Real.tanh (ws x) ^ 2 ≠ 0 := by have := abs_le.mp (hv_quarter x); nlinarith
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdw_eq]
      have h1 : HasDerivAt (fun y ↦ (1 - Real.tanh (ws y) ^ 2)⁻¹)
          (2 * Real.tanh (ws x) * deriv (fun u ↦ Real.tanh (ws u)) x /
            (1 - Real.tanh (ws x) ^ 2) ^ 2) x := by
        refine ((((hv_cd.differentiable (by norm_num) x).hasDerivAt.pow 2).const_sub
          1).inv hden).congr_deriv ?_
        dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hden]; norm_num; ring
      have h2 := ((contDiff_succ_iff_deriv (n := 1)).mp hv_cd').2.2.differentiable
        (by norm_num) x |>.hasDerivAt
      exact ((h1.mul h2).deriv).trans (by field_simp [hden])
    have hdv_inf : ∀ x, |deriv (fun y ↦ Real.tanh (ws y)) x| ≤ 3 * C₁ := fun x ↦ by
      have h1 := abs_deriv_vel_le_perturbationH2Norm
        (L := fun y ↦ invSymmVarL K (zs y) + L_bar₀)
        (fun y ↦ by simp [hws_per y]) hv_cd x
      exact h1.trans (mul_le_mul two_pi_sqrt_le_three hH2_le
        (perturbationH2Norm_nonneg _ _) (by norm_num))
    have hpt : ∀ x, |iteratedDeriv 2 ws x| ≤
        (8 * C₁) * |deriv (fun y ↦ Real.tanh (ws y)) x| +
        2 * |deriv (deriv (fun y ↦ Real.tanh (ws y))) x| := fun x ↦ by
      rw [hcomp x]
      have hden : 15 / 16 ≤ 1 - Real.tanh (ws x) ^ 2 := by
        have := abs_le.mp (hv_quarter x); nlinarith
      have hc1 : |2 * Real.tanh (ws x) / (1 - Real.tanh (ws x) ^ 2) ^ 2| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
          abs_of_pos (by linarith : 0 < 1 - Real.tanh (ws x) ^ 2), div_le_one (by positivity)]
        nlinarith [hv_quarter x, abs_nonneg (Real.tanh (ws x))]
      have hc2 : |(1 - Real.tanh (ws x) ^ 2)⁻¹| ≤ 2 := by
        rw [abs_inv, abs_of_pos (by linarith)]
        exact (inv_anti₀ (by norm_num) hden).trans (by norm_num)
      have htri := abs_add_le
        ((2 * Real.tanh (ws x) / (1 - Real.tanh (ws x) ^ 2) ^ 2) *
          deriv (fun y ↦ Real.tanh (ws y)) x ^ 2)
        ((1 - Real.tanh (ws x) ^ 2)⁻¹ * deriv (deriv (fun y ↦ Real.tanh (ws y))) x)
      rw [abs_mul, abs_mul, abs_pow] at htri
      have hm1 : |2 * Real.tanh (ws x) / (1 - Real.tanh (ws x) ^ 2) ^ 2| *
          |deriv (fun y ↦ Real.tanh (ws y)) x| ^ 2 ≤
          (8 * C₁) * |deriv (fun y ↦ Real.tanh (ws y)) x| := by
        have h1 := hdv_inf x
        have h2 : |deriv (fun y ↦ Real.tanh (ws y)) x| ^ 2 ≤
            (3 * C₁) * |deriv (fun y ↦ Real.tanh (ws y)) x| := by
          nlinarith [abs_nonneg (deriv (fun y ↦ Real.tanh (ws y)) x)]
        nlinarith [abs_nonneg (deriv (fun y ↦ Real.tanh (ws y)) x)]
      have hm2 := mul_le_mul_of_nonneg_right hc2
        (abs_nonneg (deriv (deriv (fun y ↦ Real.tanh (ws y))) x))
      linarith
    have hdv_c := hv_cd.continuous_deriv (by norm_num)
    have hddv_c := ((contDiff_succ_iff_deriv (n := 1)).mp hv_cd').2.2.continuous_deriv (by norm_num)
    have hn := periodicL2Norm_le_of_abs_le
      (f := iteratedDeriv 2 ws)
      (g := fun x ↦ (8 * C₁) * |deriv (fun y ↦ Real.tanh (ws y)) x| +
        2 * |deriv (deriv (fun y ↦ Real.tanh (ws y))) x|)
      ((hws_cd.of_le (by norm_num)).continuous_iteratedDeriv' 2)
      ((continuous_const.mul hdv_c.abs).add (continuous_const.mul hddv_c.abs)) hpt
    have htri := periodicL2Norm_add_le
      (f := fun x ↦ (8 * C₁) * |deriv (fun y ↦ Real.tanh (ws y)) x|)
      (g := fun x ↦ 2 * |deriv (deriv (fun y ↦ Real.tanh (ws y))) x|)
      (continuous_const.mul hdv_c.abs) (continuous_const.mul hddv_c.abs)
    rw [periodicL2Norm_const_mul, periodicL2Norm_const_mul, abs_of_pos (by positivity),
      abs_of_pos (by norm_num), periodicL2Norm_abs, periodicL2Norm_abs] at htri
    have hle10 : periodicL2Norm (iteratedDeriv 2 ws) ≤ 10 :=
      (hn.trans htri).trans (by
        nlinarith [periodicL2Norm_nonneg (deriv (fun y ↦ Real.tanh (ws y)))])
    have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle10 2
    rw [sq_periodicL2Norm] at hsq; linarith
  have hL_cd : ContDiff ℝ 2 (fun y ↦ invSymmVarL K (zs y) + L_bar₀) := by
    simp only [invSymmVarL_apply]
    exact (contDiff_const.mul (hzs_cd.of_le (by norm_num))).add contDiff_const
  have hL_per : Function.Periodic (fun y ↦ invSymmVarL K (zs y) + L_bar₀) (2 * Real.pi) :=
    fun y ↦ by simp [hzs_per y]
  have hL0_mean : |periodicMean2Pi (fun y ↦ invSymmVarL K (z0 y) + L_bar₀) - L_bar₀| ≤
      3 * κ * δ_target := by
    rw [periodicMean2Pi_apply]
    have heq : (2 * Real.pi)⁻¹ *
        (∫ y in (0 : ℝ)..(2 * Real.pi), (invSymmVarL K (z0 y) + L_bar₀)) - L_bar₀ =
        (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), invSymmVarL K (z0 y) := by
      simp only [invSymmVarL_apply]
      have hi_z : IntervalIntegrable (fun y ↦ (1 +
        K) / Real.sqrt K * z0 y) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hz0_cd.continuous).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_z (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add]
      have := Real.two_pi_pos.ne'; field_simp; ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hi_abs : IntervalIntegrable (fun y ↦ |invSymmVarL K (z0 y)|) volume 0 (2 * Real.pi) :=
      (by simp only [invSymmVarL_apply]; exact continuous_const.mul hz0_cd.continuous :
        Continuous (fun y ↦ invSymmVarL K (z0 y))).abs.intervalIntegrable _ _
    have hi_c : IntervalIntegrable (fun _ : ℝ ↦ κ * (3 * δ_target)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi := (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le hi_abs hi_c fun y _ ↦ by
        rw [invSymmVarL_apply, abs_mul, abs_of_pos hκ_pos]
        exact mul_le_mul_of_nonneg_left (hz0_inf y) hκ_pos.le)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hcK1 : (Real.sqrt K / (1 + K)) ^ 2 ≤ 1 := by
    have : 0 ≤ Real.sqrt K / (1 + K) := by positivity
    have : Real.sqrt K / (1 + K) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [Real.sqrt_le_one.mpr (by linarith : K ≤ 1)]
    nlinarith
  have hz0_l2 : periodicL2Sq zs ≤ 2 + 18 * (1 + 3 * κ) ^ 2 := by
    have hpoin := poincare_periodic_2pi hL_per (hL_cd.of_le (by norm_num))
    simp_rw [← periodicMean2Pi_apply] at hpoin
    rw [← periodicL2Sq_apply, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm (deriv fun y ↦ invSymmVarL K (zs y) + L_bar₀)] at hpoin
    have hpoin_le : periodicL2Sq (fun y ↦ (invSymmVarL K (zs y) + L_bar₀) -
        periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀)) ≤ 1 :=
      hpoin.trans ((pow_le_pow_left₀ (periodicL2Norm_nonneg _) hdL_le 2).trans
        (by nlinarith [hC₁, hC₁_le]))
    have hμ_diff : |periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) - L_bar₀| ≤
        1 + 3 * κ := by
      have htri := abs_add_le
        (periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) -
          periodicMean2Pi (fun y ↦ invSymmVarL K (z0 y) + L_bar₀))
        (periodicMean2Pi (fun y ↦ invSymmVarL K (z0 y) + L_bar₀) - L_bar₀)
      rw [sub_add_sub_cancel] at htri
      nlinarith [hL_drift, hL0_mean, hδt_le1, hκ_pos]
    have hconst_l2 : periodicL2Sq (fun _ ↦
        periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) - L_bar₀) ≤
        9 * (1 + 3 * κ) ^ 2 := by
      have hn := periodicL2Norm_const_le (by positivity : 0 ≤ 1 + 3 * κ) continuous_const
        (fun _ ↦ hμ_diff)
      have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hn 2
      rw [sq_periodicL2Norm] at hsq; linarith
    have hsum_l2 := periodicL2Sq_add_le
      (f := fun y ↦ (invSymmVarL K (zs y) + L_bar₀) -
        periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀))
      (g := fun _ ↦ periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) - L_bar₀)
      (hL_cd.continuous.sub continuous_const) continuous_const
    have hsplit_L : (fun y ↦ ((invSymmVarL K (zs y) + L_bar₀) -
        periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀)) +
        (periodicMean2Pi (fun y ↦ invSymmVarL K (zs y) + L_bar₀) - L_bar₀)) =
        fun y ↦ (invSymmVarL K (zs y) + L_bar₀) - L_bar₀ := by ext y; ring
    rw [hsplit_L] at hsum_l2
    have hz_eq : zs = fun y ↦ (Real.sqrt K / (1 + K)) *
        ((invSymmVarL K (zs y) + L_bar₀) - L_bar₀) := by
      ext y; have := (Real.sqrt_pos.mpr hK₀).ne'; have : 1 + K ≠ 0 := by linarith
      simp only [invSymmVarL_apply]; field_simp; ring
    rw [hz_eq, periodicL2Sq_apply]
    simp only [mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply]
    nlinarith [periodicL2Sq_nonneg (fun y ↦ (invSymmVarL K (zs y) + L_bar₀) - L_bar₀)]
  have hz1_l2 : periodicL2Sq (deriv zs) ≤ 1 := by
    have hd_eq : deriv zs = fun y ↦ (Real.sqrt K / (1 + K)) *
        deriv (fun u ↦ invSymmVarL K (zs u) + L_bar₀) y := by
      ext y; have := (Real.sqrt_pos.mpr hK₀).ne'; have : 1 + K ≠ 0 := by linarith
      simp only [invSymmVarL_apply]; rw [deriv_add_const, deriv_const_mul_field]; field_simp
    rw [hd_eq, periodicL2Sq_apply]
    simp only [mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm]
    nlinarith [pow_le_pow_left₀ (periodicL2Norm_nonneg _) hdL_le 2]
  have hz2_l2 : periodicL2Sq (iteratedDeriv 2 zs) ≤ 1 := by
    have hdd_eq : iteratedDeriv 2 zs = fun y ↦ (Real.sqrt K / (1 + K)) *
        deriv (deriv (fun u ↦ invSymmVarL K (zs u) + L_bar₀)) y := by
      ext y; have := (Real.sqrt_pos.mpr hK₀).ne'; have : 1 + K ≠ 0 := by linarith
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun u ↦ invSymmVarL K (zs u) + L_bar₀) =
          fun u ↦ ((1 + K) / Real.sqrt K) * deriv zs u := funext fun u ↦ by
        simp only [invSymmVarL_apply]; rw [deriv_add_const, deriv_const_mul_field]
      rw [hd1, deriv_const_mul_field]; field_simp
    rw [hdd_eq, periodicL2Sq_apply]
    simp only [mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm]
    nlinarith [pow_le_pow_left₀ (periodicL2Norm_nonneg _) hddL_le 2]
  rw [symmH2Sq_eq]
  have hsum : (periodicL2Sq ws + periodicL2Sq zs) +
      (periodicL2Sq (deriv ws) + periodicL2Sq (deriv zs)) +
      (periodicL2Sq (iteratedDeriv 2 ws) + periodicL2Sq (iteratedDeriv 2 zs)) ≤
      (9 + (2 + 18 * (1 + 3 * κ) ^ 2)) + (4 + 1) + (100 + 1) :=
    add_le_add (add_le_add (add_le_add hw_l2 hz0_l2) (add_le_add hw1_l2 hz1_l2))
      (add_le_add hddw_l2 hz2_l2)
  exact hsum.trans (by nlinarith [hκ_pos])

private lemma abs_sub_sqrt_le_sqrt_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
    intro x y hx hxy
    have h1 : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
    have h2 : (Real.sqrt y - Real.sqrt x) ^ 2 ≤ y - x := by
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (hx.trans hxy)
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_le_sqrt hxy]
    exact (Real.sqrt_sq h1).symm.trans_le (Real.sqrt_le_sqrt h2)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hsq_le ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hsq_le hb hba

/-- Continuity of `perturbationH2Norm` in time along a `C³` parameterized Euler solution. -/
private lemma continuousOn_perturbationH2Norm_of_c3 {wSrc : ℝ → ℝ} {α K a b : ℝ}
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc a b) v L) :
    ContinuousOn (fun r ↦ perturbationH2Norm (v r) (L r)) (Icc a b) := by
  rcases (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨_, _, hcp, _⟩
  have hsub_p : Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Icc a b ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have hl2_c : ∀ (g : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun r ↦ periodicL2Norm (g r)) (Icc a b) := fun g hg ↦ by
    rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
    have hp := (hg.pow 2).mono hsub_p
    have hu := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hp)
    have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
    obtain ⟨η, hη, hη_bd⟩ := hu (ε ^ 2 / (2 * Real.pi + 1)) (div_pos (sq_pos_of_pos hε) hden)
    refine ⟨η, hη, fun r hr hdist ↦ ?_⟩
    rw [Real.dist_eq, periodicL2Norm_apply, periodicL2Norm_apply]
    have hsq_diff : |periodicL2Sq (g r) - periodicL2Sq (g r₀)| < ε ^ 2 := by
      rw [periodicL2Sq_apply, periodicL2Sq_apply]
      have hi1 : IntervalIntegrable (fun y ↦ g r y ^ 2) volume 0 (2 * Real.pi) :=
        (hp.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy ↦ ⟨hr, hy⟩).intervalIntegrable_of_Icc Real.two_pi_pos.le
      have hi2 : IntervalIntegrable (fun y ↦ g r₀ y ^ 2) volume 0 (2 * Real.pi) :=
        (hp.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy ↦ ⟨hr₀, hy⟩).intervalIntegrable_of_Icc Real.two_pi_pos.le
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi1.sub hi2).abs
          ((continuous_const (y := ε ^ 2 / (2 * Real.pi + 1))).intervalIntegrable _ _)
          fun y hy ↦ ?_)).trans_lt ?_
      · exact (Real.dist_eq _ _ ▸ hη_bd (r, y) ⟨hr, hy⟩ (r₀, y) ⟨hr₀, hy⟩
          (by simpa [Prod.dist_eq] using hdist)).le
      · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact (mul_lt_mul_of_pos_right (by linarith)
          (div_pos (sq_pos_of_pos hε) hden)).trans_eq (mul_div_cancel₀ _ hden.ne')
    have hrt_sub := abs_sub_sqrt_le_sqrt_abs (periodicL2Sq_nonneg (g r))
      (periodicL2Sq_nonneg (g r₀))
    rw [← Real.sqrt_sq hε.le]
    exact hrt_sub.trans_lt (Real.sqrt_lt_sqrt (abs_nonneg _) hsq_diff)
  have h1 := (hcp 1 (by norm_num)).1; have h2 := (hcp 2 (by norm_num)).1
  have h3 := (hcp 1 (by norm_num)).2; have h4 := (hcp 2 (by norm_num)).2
  simp only [iteratedDeriv_one] at h1 h3
  simp only [iteratedDeriv_succ] at h2 h4
  have heq : (fun r ↦ perturbationH2Norm (v r) (L r)) =
      fun r ↦ periodicL2Norm (deriv (v r)) + periodicL2Norm (deriv (deriv (v r))) +
        periodicL2Norm (deriv (L r)) + periodicL2Norm (deriv (deriv (L r))) := funext fun r ↦ by
    rw [perturbationH2Norm_apply]
  rw [heq]
  exact (((hl2_c _ h1).add (hl2_c _ h2)).add (hl2_c _ h3)).add (hl2_c _ h4)

/-- Continuity of `|periodicMean2Pi (v r)|` in time along a `C³` parameterized Euler solution. -/
private lemma continuousOn_abs_periodicMean2Pi_of_c3 {wSrc : ℝ → ℝ} {α K a b : ℝ}
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc a b) v L) :
    ContinuousOn (fun r ↦ |periodicMean2Pi (v r)|) (Icc a b) := by
  rcases (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨_, _, hcp, _⟩
  have h0 := (hcp 0 (by norm_num)).1; simp only [iteratedDeriv_zero] at h0
  have hsub_p : Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Icc a b ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have heq : (fun r ↦ |periodicMean2Pi (v r)|) =
      fun r ↦ |(2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), v r y| := funext fun r ↦ by
    rw [periodicMean2Pi_apply]
  rw [heq]
  refine ContinuousOn.abs (continuousOn_const.mul ?_)
  rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
  have hp := h0.mono hsub_p
  have hu := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hp)
  have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
  obtain ⟨η, hη, hη_bd⟩ := hu (ε / (2 * Real.pi + 1)) (div_pos hε hden)
  refine ⟨η, hη, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hi1 : IntervalIntegrable (fun y ↦ v r y) volume 0 (2 * Real.pi) :=
    (hp.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hr, hy⟩).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hi2 : IntervalIntegrable (fun y ↦ v r₀ y) volume 0 (2 * Real.pi) :=
    (hp.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hr₀, hy⟩).intervalIntegrable_of_Icc Real.two_pi_pos.le
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi1.sub hi2).abs
      ((continuous_const (y := ε / (2 * Real.pi + 1))).intervalIntegrable _ _)
      fun y hy ↦ ?_)).trans_lt ?_
  · exact (Real.dist_eq _ _ ▸ hη_bd (r, y) ⟨hr, hy⟩ (r₀, y) ⟨hr₀, hy⟩
      (by simpa [Prod.dist_eq] using hdist)).le
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)).trans_eq
      (mul_div_cancel₀ _ hden.ne')

/-- Pointwise bound `|w t x| ≤ 1` from either the initial `H²` bound on `[1, T₀]` or the bootstrap
bounds on `[T₀, T]`. -/
private lemma abs_w_le_one_of_h2_or_boot {wSrc : ℝ → ℝ} {α K δ_b C₁ C₂ T₀ T δ_target L_bar₀ : ℝ}
    (hT₀_ge1 : 1 ≤ T₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC12_sum : C₁ + C₂ ≤ 1 / (8 * Real.sqrt (2 * Real.pi)))
    (hδt_pos : 0 < δ_target) (hδt_le : δ_target ≤ 1 / 3)
    (hexp1 : -α * (1 - 3 * K) / 2 + δ_b ≤ 0) (hexp2 : -α * (1 - 3 * K) + δ_b ≤ 0)
    {w z : ℝ → ℝ → ℝ} (hsol_T : IsC3SymmEulerSolOn wSrc α K (Icc 1 T) w z)
    (hh2_init : ∀ t ∈ Icc 1 T₀, symmH2Sq (w t) (z t) ≤ δ_target ^ 2)
    (hboot : SatisfiesBootstrapBoundsOn α K δ_b C₁ C₂ T₀ T
      (fun t x ↦ Real.tanh (w t x)) (fun t x ↦ invSymmVarL K (z t x) + L_bar₀))
    {t : ℝ} (ht : t ∈ Icc 1 T) (x : ℝ) : |w t x| ≤ 1 := by
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_T with ⟨hbase, hsob, _, _⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase with ⟨hper, _⟩
  rcases le_or_gt t T₀ with htT₀ | hT₀t
  · have h1 := abs_le_three_sqrt_symmH2Sq (z := z t) (hper t ht).1
      ((hsob t ht).2.2.1.of_le (by norm_num)) x
    have h2 : Real.sqrt (symmH2Sq (w t) (z t)) ≤ δ_target :=
      (Real.sqrt_le_sqrt (hh2_init t ⟨ht.1, htT₀⟩)).trans_eq (Real.sqrt_sq hδt_pos.le)
    linarith only [h1, h2, hδt_le]
  · have ht_mem : t ∈ Icc T₀ T := ⟨hT₀t.le, ht.2⟩
    have hv_per : Function.Periodic (fun y ↦ Real.tanh (w t y)) (2 * Real.pi) := fun y ↦ by
      simp [(hper t ht).1 y]
    have hv_cd : ContDiff ℝ 1 (fun y ↦ Real.tanh (w t y)) :=
      Real.contDiff_tanh.comp ((hsob t ht).2.2.1.of_le (by norm_num))
    have hv_inf := abs_le_mean_add_perturbationH2Norm
      (L := fun y ↦ invSymmVarL K (z t y) + L_bar₀) hv_per hv_cd x
    have hp1_le : t ^ (-α * (1 - 3 * K) / 2 + δ_b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hT₀_ge1.trans ht_mem.1) hexp1
    have hp2_le : t ^ (-α * (1 - 3 * K) + δ_b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hT₀_ge1.trans ht_mem.1) hexp2
    have hb := (satisfiesBootstrapBoundsOn_iff ..).mp hboot t ht_mem
    have hrt1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hm_le : |periodicMean2Pi (fun y ↦ Real.tanh (w t y))| ≤ C₂ := by
      nlinarith only [hb.2, hp2_le, hC₂]
    have hh_le : perturbationH2Norm (fun y ↦ Real.tanh (w t y))
        (fun y ↦ invSymmVarL K (z t y) + L_bar₀) ≤ C₁ := by
      nlinarith only [hb.1, hp1_le, hC₁]
    have hsum_le : |periodicMean2Pi (fun y ↦ Real.tanh (w t y))| +
        Real.sqrt (2 * Real.pi) * perturbationH2Norm (fun y ↦ Real.tanh (w t y))
          (fun y ↦ invSymmVarL K (z t y) + L_bar₀) ≤
        Real.sqrt (2 * Real.pi) * (C₁ + C₂) := by
      nlinarith only [hm_le, hh_le, hrt1, abs_nonneg (periodicMean2Pi (fun y ↦ Real.tanh (w t y)))]
    have hv_half : |Real.tanh (w t x)| ≤ 1 / 2 := by
      have h1 := (le_div_iff₀' (by positivity : 0 < 8 * Real.sqrt (2 * Real.pi))).mp hC12_sum
      linarith only [hv_inf, hsum_le, h1]
    simpa only [Real.artanh_tanh] using abs_artanh_le_one_of_abs_le_half hv_half

/-- Global nonlinear stability in the subcritical regime `(1 - K) α > 2 / 3`, `0 < K < 1 / 3`
for any continuous reaction weight `wSrc` with `|wSrc t| ≤ t ^ (-α)`. -/
theorem thm_main_parameterized {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hgap : 2 / 3 < (1 - K) * α)
    {δ : ℝ} (hδ : 0 < δ) {wSrc : ℝ → ℝ} (hwSrc_c : ContinuousOn wSrc (Ici 1))
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) :
    ∃ (ε C_H2 C_mean : ℝ), 0 < ε ∧ 0 < C_H2 ∧ 0 < C_mean ∧
      ∀ {v₀ L₀ : ℝ → ℝ}, IsPeriodicSobolev 5 v₀ → IsPeriodicSobolev 5 L₀ →
        |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ < ε →
        ∃ (v L : ℝ → ℝ → ℝ), v 1 = v₀ ∧ L 1 = L₀ ∧ IsParameterizedEulerSolution wSrc α K v L ∧
          (∀ t ≥ 1, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
          ∀ t ≥ 1, perturbationH2Norm (v t) (L t) ≤ C_H2 * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
            |periodicMean2Pi (v t)| ≤ C_mean * t ^ (-α * (1 - 3 * K) + δ) := by
  have hKlt : K < 1 := by linarith
  have hgap2 : 2 * (1 - α) < α * (1 - 3 * K) := by linarith
  set δ_b : ℝ := min δ (min (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20))
  have hδb_exp : IsBootstrapExponent α K δ_b := by
    rw [isBootstrapExponent_iff]
    have hm1 := min_le_right δ (min (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20))
    have hm2 := min_le_left (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20)
    have hm3 := min_le_right (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20)
    exact ⟨lt_min hδ (lt_min (by positivity) (by linarith)), by linarith, by linarith⟩
  have hδb_le : δ_b ≤ δ := min_le_left _ _
  have hexp_h2_neg : -α * (1 - 3 * K) / 2 + δ_b ≤ 0 := by
    have := ((isBootstrapExponent_iff α K δ_b).mp hδb_exp).2.2; linarith
  have hexp_m_neg : -α * (1 - 3 * K) + δ_b ≤ 0 := by
    have := ((isBootstrapExponent_iff α K δ_b).mp hδb_exp).2.2; linarith
  obtain ⟨T₀, C₁, C₂, η₀, hT₀_coer, hC₁, hC₂, hη₀, hC12_sum, hboot_close⟩ :=
    bootstrap_closure_on_Icc hα₀ hα₁ hK₀ hK₁ hgap hδb_exp
  have hT₀_ge1 : 1 ≤ T₀ := by
    have h := hT₀_coer; rw [energyCoerciveThreshold_apply] at h; exact (le_max_left _ _).trans h
  have hT₀_pos : 0 < T₀ := by linarith
  set κ : ℝ := (1 + K) / Real.sqrt K
  have hκ_pos : 0 < κ := by positivity
  set p1 : ℝ := -α * (1 - 3 * K) / 2 + δ_b
  set p2 : ℝ := -α * (1 - 3 * K) + δ_b
  set C_H2 : ℝ := max (C₁ * T₀ ^ p1) C₁
  set C_mean : ℝ := max (C₂ * T₀ ^ p2) C₂
  have hCH2_pos : 0 < C_H2 := lt_of_lt_of_le hC₁ (le_max_right _ _)
  have hCmean_pos : 0 < C_mean := lt_of_lt_of_le hC₂ (le_max_right _ _)
  set δ_target : ℝ := min (1 / 3)
    (min η₀ (min ((C₁ / 2) * T₀ ^ p1) ((C₂ / 2) * T₀ ^ p2)) / (11 + 2 * κ))
  have hδt_pos : 0 < δ_target := lt_min (by norm_num) (by positivity)
  have hδt_le1 : δ_target ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨η₁, hη₁, hsmall_h2⟩ :=
    symm_exists_on_Icc_small_h2 hα₀ hα₁ hK₀ hK₁ hT₀_ge1 hδt_pos hδt_le1
  obtain ⟨C_loc, hC_loc, hloc⟩ := symm_local_existence_on_Icc hα₀ hα₁ hK₀ hK₁
  obtain ⟨C_tame, hC_tame, htame⟩ := symm_continue_on_Icc_of_h2_bound hα₀ hα₁ hK₀ hK₁
  set ε : ℝ := min (1 / (2 * Real.sqrt (2 * Real.pi))) (η₁ / Real.sqrt 80)
  refine ⟨ε, C_H2, C_mean, lt_min (by positivity) (by positivity), hCH2_pos, hCmean_pos,
    fun {v₀ L₀} hv₀ hL₀ hinit_lt ↦ ?_⟩
  have hinit_le1 : |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ ≤
      1 / (2 * Real.sqrt (2 * Real.pi)) := hinit_lt.le.trans (min_le_left _ _)
  obtain ⟨hv_half, hH2_init⟩ := symmH2Sq_init_le_of_perturbationH2Norm hK₀ hK₁ hv₀ hL₀ hinit_le1
  set L_bar₀ : ℝ := periodicMean2Pi L₀
  let w₀ : ℝ → ℝ := fun x ↦ Real.artanh (v₀ x)
  let z0t : ℝ → ℝ := fun x ↦ symmVarZ K (L₀ x - L_bar₀)
  have hw₀_sob : IsPeriodicSobolev 5 w₀ := isPeriodicSobolev_artanh_comp hv₀ hv_half
  have hz0t_sob : IsPeriodicSobolev 5 z0t := isPeriodicSobolev_symmVarZ_sub_mean hL₀
  have hH2_le_η₁ : symmH2Sq w₀ z0t ≤ η₁ ^ 2 := by
    have hlt2 : |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ ≤ η₁ / Real.sqrt 80 :=
      hinit_lt.le.trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀
      (add_nonneg (abs_nonneg _) (perturbationH2Norm_nonneg _ _)) hlt2 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hH2_init.trans (by linarith)
  obtain ⟨w_init, z_init, hw_i1, hz_i1, hsol_init, hh2_init⟩ :=
    hsmall_h2 hwSrc_c hwSrc hw₀_sob hz0t_sob hH2_le_η₁
  let GoodSolOn : ℝ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop := fun T w z ↦
    w 1 = w₀ ∧ z 1 = z0t ∧ IsC3SymmEulerSolOn wSrc α K (Icc 1 T) w z ∧
      (∀ t ∈ Icc 1 T₀, symmH2Sq (w t) (z t) ≤ δ_target ^ 2) ∧
      SatisfiesBootstrapBoundsOn α K δ_b C₁ C₂ T₀ T
        (fun t x ↦ Real.tanh (w t x)) (fun t x ↦ invSymmVarL K (z t x) + L_bar₀)
  have hGood_T₀ : GoodSolOn T₀ w_init z_init := by
    refine ⟨hw_i1, hz_i1, hsol_init, hh2_init,
      (satisfiesBootstrapBoundsOn_iff ..).mpr fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1]
    rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_init with ⟨hbase, hsob, _, _⟩
    rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase with ⟨hper, _⟩
    have h0 : T₀ ∈ Icc 1 T₀ := ⟨hT₀_ge1, le_rfl⟩
    have hb := perturbationH2Norm_and_mean_le_of_symmH2Sq hK₀ (hper T₀ h0).1
      ((hsob T₀ h0).2.2.1.of_le (by norm_num)) ((hsob T₀ h0).2.2.2.of_le (by norm_num))
      hδt_pos hδt_le1 (hh2_init T₀ h0) L_bar₀
    have hdt_le : (11 + 2 * κ) * δ_target ≤
        min ((C₁ / 2) * T₀ ^ p1) ((C₂ / 2) * T₀ ^ p2) := by
      have h1 : δ_target ≤ min η₀ (min ((C₁ / 2) * T₀ ^ p1) ((C₂ / 2) * T₀ ^ p2)) / (11 + 2 * κ) :=
        min_le_right _ _
      have h2 := (le_div_iff₀' (by positivity : 0 < 11 + 2 * κ)).mp h1
      exact h2.trans (min_le_right _ _)
    have hC1_nn : 0 ≤ (C₁ / 2) * T₀ ^ p1 := by positivity
    have hC2_nn : 0 ≤ (C₂ / 2) * T₀ ^ p2 := by positivity
    have hdt1 : (11 + 2 * κ) * δ_target ≤ (C₁ / 2) * T₀ ^ p1 := hdt_le.trans (min_le_left _ _)
    have hdt2 : (11 + 2 * κ) * δ_target ≤ (C₂ / 2) * T₀ ^ p2 := hdt_le.trans (min_le_right _ _)
    exact ⟨hb.2.2.trans (by dsimp [κ, p1] at hdt1 hC1_nn; linarith only [hdt1, hC1_nn, hδt_pos]),
      hb.2.1.trans (by dsimp [κ, p2] at hdt2 hC2_nn; nlinarith only [hdt2, hC2_nn, hδt_pos,
        hκ_pos])⟩
  have hGood_all : ∀ T ≥ T₀, ∃ w z, GoodSolOn T w z := by
    by_contra hnot; push Not at hnot
    obtain ⟨T_fail, hT_fail, hno_fail⟩ := hnot
    let S_good : Set ℝ := {T : ℝ | T₀ ≤ T ∧ T ≤ T_fail ∧ ∃ w z, GoodSolOn T w z}
    have hS_ne : S_good.Nonempty := ⟨T₀, le_rfl, hT_fail, w_init, z_init, hGood_T₀⟩
    have hS_bdd : BddAbove S_good := ⟨T_fail, fun _ hT ↦ hT.2.1⟩
    set T_star : ℝ := sSup S_good
    have hT0_star : T₀ ≤ T_star := le_csSup hS_bdd ⟨le_rfl, hT_fail, w_init, z_init, hGood_T₀⟩
    have hstar_fail : T_star ≤ T_fail := csSup_le hS_ne fun _ hT ↦ hT.2.1
    have hw_bound_of_good : ∀ {T : ℝ}, T₀ ≤ T → ∀ {w z : ℝ → ℝ → ℝ}, GoodSolOn T w z →
        ∀ t ∈ Icc 1 T, ∀ x, |w t x| ≤ 1 := fun {_} _ {w z} hG t ht x ↦
      abs_w_le_one_of_h2_or_boot hT₀_ge1 hC₁ hC₂ hC12_sum hδt_pos (min_le_left _ _)
        hexp_h2_neg hexp_m_neg hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 ht x
    have hboot_close_of_good : ∀ {T : ℝ}, T₀ ≤ T → ∀ {w z : ℝ → ℝ → ℝ}, GoodSolOn T w z →
        ∀ t ∈ Icc T₀ T,
          perturbationH2Norm (fun x ↦ Real.tanh (w t x))
              (fun x ↦ invSymmVarL K (z t x) + L_bar₀) ≤
            (C₁ / 2) * t ^ p1 ∧
          |periodicMean2Pi (fun x ↦ Real.tanh (w t x))| ≤ (C₂ / 2) * t ^ p2 ∧
          (∀ x, |Real.tanh (w t x)| ≤ 1 / 4) ∧
          |periodicMean2Pi (fun x ↦ invSymmVarL K (z t x) + L_bar₀) -
            periodicMean2Pi (fun x ↦ invSymmVarL K (z T₀ x) + L_bar₀)| ≤ 1 := by
      intro T hT w z hG
      have hw_bd := hw_bound_of_good hT hG
      rcases hG with ⟨_, _, hsol_T, hh2_init_T, hboot_T⟩
      have hsub_T₀ : Icc T₀ T ⊆ Icc 1 T := fun r hr ↦ ⟨hT₀_ge1.trans hr.1, hr.2⟩
      have hsol_p := isC3ParameterizedEulerSolOn_of_isC3SymmEulerSolOn_add_const hK₀ hKlt
        (isC3SymmEulerSolOn_mono hsol_T hsub_T₀) (fun r hr x ↦ hw_bd r (hsub_T₀ hr) x) L_bar₀
      have hinit_T₀ : |periodicMean2Pi (fun x ↦ Real.tanh (w T₀ x))| +
          perturbationH2Norm (fun x ↦ Real.tanh (w T₀ x))
            (fun x ↦ invSymmVarL K (z T₀ x) + L_bar₀) ≤ η₀ := by
        rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_T with ⟨hbase, hsob, _, _⟩
        rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase with ⟨hper, _⟩
        have h0 : T₀ ∈ Icc 1 T := ⟨hT₀_ge1, hT⟩
        have hb := perturbationH2Norm_and_mean_le_of_symmH2Sq hK₀ (hper T₀ h0).1
          ((hsob T₀ h0).2.2.1.of_le (by norm_num)) ((hsob T₀ h0).2.2.2.of_le (by norm_num))
          hδt_pos hδt_le1 (hh2_init_T T₀ ⟨hT₀_ge1, le_rfl⟩) L_bar₀
        have hdt_le : (11 + 2 * κ) * δ_target ≤ η₀ := by
          have h1 : δ_target ≤
            min η₀ (min ((C₁ / 2) * T₀ ^ p1) ((C₂ / 2) * T₀ ^ p2)) / (11 + 2 * κ) :=
            min_le_right _ _
          exact ((le_div_iff₀' (by positivity : 0 < 11 + 2 * κ)).mp h1).trans (min_le_left _ _)
        exact hb.1.trans hdt_le
      exact hboot_close T hT wSrc (hwSrc_c.mono fun r hr ↦ hT₀_ge1.trans hr.1)
        (fun r hr ↦ hwSrc r (hT₀_ge1.trans hr.1))
        (fun t x ↦ Real.tanh (w t x)) (fun t x ↦ invSymmVarL K (z t x) + L_bar₀)
        hsol_p hinit_T₀ hboot_T
    have hunif_H5 : ∃ M₅_unif : ℝ, 0 ≤ M₅_unif ∧ ∀ {T : ℝ}, T₀ ≤ T → T ≤ T_fail →
        ∀ {w z : ℝ → ℝ → ℝ}, GoodSolOn T w z → ∀ t ∈ Icc 1 T, symmH5Sq (w t) (z t) ≤ M₅_unif := by
      set M₂_unif : ℝ := 15 + 15 * κ
      have hM₂_pos : 0 < M₂_unif := by positivity
      have hH5_0 : 0 ≤ symmH5Sq w₀ z0t := symmH5Sq_nonneg _ _
      refine ⟨(symmH5Sq w₀ z0t + 1) * Real.exp (C_tame * (1 + M₂_unif) ^ 5 * (T_fail - 1)),
        by positivity, fun {T} hT hTf {w z} hG t ht ↦ ?_⟩
      have hclose := hboot_close_of_good hT hG
      rcases hG with ⟨hw1, hz1, hsol_T, hh2_init_T, hboot_T⟩
      have hh2_all : ∀ s ∈ Icc 1 T, symmH2Sq (w s) (z s) ≤ M₂_unif ^ 2 := by
        intro s hs
        rcases le_or_gt s T₀ with hsT₀ | hT₀s
        · exact (hh2_init_T s ⟨hs.1, hsT₀⟩).trans (pow_le_pow_left₀ hδt_pos.le
            (hδt_le1.trans (by dsimp [M₂_unif]; linarith)) 2)
        · have hs_mem : s ∈ Icc T₀ T := ⟨hT₀s.le, hs.2⟩
          rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_T with ⟨hbase, hsob, _, _⟩
          rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase with ⟨hper, _⟩
          rcases hclose s hs_mem with ⟨hH2_s, _, hv_quarter, hL_drift⟩
          have hp1_le : s ^ p1 ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (hT₀_ge1.trans hs_mem.1) hexp_h2_neg
          have hH2_le_C1 : perturbationH2Norm (fun x ↦ Real.tanh (w s x))
              (fun x ↦ invSymmVarL K (z s x) + L_bar₀) ≤ C₁ := by
            nlinarith [hH2_s, hp1_le, hC₁]
          have hC1_le1 : C₁ ≤ 1 := by
            have hrt1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
              Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
            have h1 : 1 / (8 * Real.sqrt (2 * Real.pi)) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            linarith [hC12_sum, hC₂]
          have h0 : T₀ ∈ Icc 1 T := ⟨hT₀_ge1, hT⟩
          have hT0_inf : ∀ x, |z T₀ x| ≤ 3 * δ_target := fun x ↦ by
            have h1 := abs_le_three_sqrt_symmH2Sq (z := w T₀) (hper T₀ h0).2
              ((hsob T₀ h0).2.2.2.of_le (by norm_num)) x
            have h2 : Real.sqrt (symmH2Sq (z T₀) (w T₀)) ≤ δ_target := by
              rw [symmH2Sq_comm]
              exact (Real.sqrt_le_sqrt (hh2_init_T T₀ ⟨hT₀_ge1, le_rfl⟩)).trans_eq
                (Real.sqrt_sq hδt_pos.le)
            linarith
          exact symmH2Sq_le_M2_of_boot hK₀ hK₁ hC₁ hC1_le1 hδt_le1
            (hper s hs).1 (hper s hs).2 (hsob s hs).2.2.1 (hsob s hs).2.2.2 (hsob T₀ h0).2.2.2
            hH2_le_C1 hv_quarter hL_drift hT0_inf
      have ht_bd := htame hwSrc_c hwSrc le_rfl (hT₀_ge1.trans hT) hM₂_pos.le hsol_T hh2_all t ht
      rw [hw1, hz1] at ht_bd
      have hexp : Real.exp (C_tame * (1 + M₂_unif) ^ 5 * (t - 1)) ≤
          Real.exp (C_tame * (1 + M₂_unif) ^ 5 * (T_fail - 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, hTf]) (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ symmH5Sq w₀ z0t + 1)
      linarith only [ht_bd, h1]
    obtain ⟨M₅_unif, hM₅_nn, hM₅_bd⟩ := hunif_H5
    have hstar_mem : ∃ w_s z_s, GoodSolOn T_star w_s z_s := by
      rcases eq_or_lt_of_le hT0_star with h_eq | h_lt
      · rw [← h_eq]; exact ⟨w_init, z_init, hGood_T₀⟩
      · set τ_s : ℝ := 1 / (C_loc * (M₅_unif + 1) ^ 3)
        have hτs_pos : 0 < τ_s := by positivity
        set T₁ : ℝ := max T₀ (T_star - τ_s / 2)
        have hT₁_lt : T₁ < T_star := max_lt h_lt (by linarith)
        obtain ⟨T₂, hT₂_mem, hT₁_lt_T₂⟩ := exists_lt_of_lt_csSup hS_ne hT₁_lt
        rcases hT₂_mem with ⟨hT₀_T₂, hT₂_Tf, w₂, z₂, hG₂⟩
        have hT₁_le_T₂ : T₁ ≤ T₂ := hT₁_lt_T₂.le
        have hG₁ : GoodSolOn T₁ w₂ z₂ := by
          rcases hG₂ with ⟨hw1, hz1, hsol2, hh2_2, hboot2⟩
          exact ⟨hw1, hz1, isC3SymmEulerSolOn_mono hsol2 (Icc_subset_Icc_right hT₁_le_T₂),
            hh2_2, (satisfiesBootstrapBoundsOn_iff ..).mpr fun t ht ↦
              (satisfiesBootstrapBoundsOn_iff ..).mp hboot2 t ⟨ht.1, ht.2.trans hT₁_le_T₂⟩⟩
        have hH5_T₁ : symmH5Sq (w₂ T₁) (z₂ T₁) ≤ M₅_unif :=
          hM₅_bd (le_max_left _ _) (hT₁_le_T₂.trans hT₂_Tf) hG₁ T₁
            ⟨hT₀_ge1.trans (le_max_left _ _), le_rfl⟩
        rcases hG₁ with ⟨hw1_1, hz1_1, hsol_1, hh2_1, hboot_1⟩
        rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_1 with ⟨_, hsob_1, _, _⟩
        have hT₁_mem1 : T₁ ∈ Icc 1 T₁ := ⟨hT₀_ge1.trans (le_max_left _ _), le_rfl⟩
        obtain ⟨w_e, z_e, hwe_1, hze_1, hsol_e, _⟩ := hloc hwSrc_c hwSrc
          (hT₀_ge1.trans (le_max_left _ _)) hT₁_lt.le hM₅_nn
          (by have : T_star - τ_s / 2 ≤ T₁ := le_max_right _ _; dsimp [τ_s]; linarith)
          (hsob_1 T₁ hT₁_mem1).1 (hsob_1 T₁ hT₁_mem1).2.1 hH5_T₁
        obtain ⟨w_s, z_s, hagree1, hagree2, hsol_s⟩ := symm_glue_on_Icc
          (hT₀_ge1.trans (le_max_left _ _)) hT₁_lt.le hsol_1 hsol_e hwe_1.symm hze_1.symm
        have hT₀_mem1 : T₀ ∈ Icc 1 T₁ := ⟨hT₀_ge1, le_max_left _ _⟩
        refine ⟨w_s, z_s, ?_, ?_, hsol_s, ?_, (satisfiesBootstrapBoundsOn_iff ..).mpr fun t ht ↦ ?_⟩
        · rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1]
        · rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1]
        · intro t ht
          have ht1 : t ∈ Icc 1 T₁ := ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
          rw [(hagree1 t ht1).1, (hagree1 t ht1).2]; exact hh2_1 t ht
        · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
          · set T₃ : ℝ := max T₁ t
            have hT₃_lt : T₃ < T_star := max_lt hT₁_lt ht_lt
            obtain ⟨T₄, hT₄_mem, hT₃_lt_T₄⟩ := exists_lt_of_lt_csSup hS_ne hT₃_lt
            rcases hT₄_mem with ⟨_, hT₄_Tf, w₄, z₄, hG₄⟩
            rcases hG₄ with ⟨hw1_4, hz1_4, hsol_4, _, hboot_4⟩
            have huniq := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl (hT₀_ge1.trans ht.1)
              hwSrc_c hwSrc (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_right ht.2))
              (isC3SymmEulerSolOn_mono hsol_4 (Icc_subset_Icc_right
                ((le_max_right T₁ t).trans hT₃_lt_T₄.le)))
              (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1, hw1_4])
              (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1, hz1_4])
              t ⟨hT₀_ge1.trans ht.1, le_rfl⟩
            rw [huniq.1, huniq.2]
            exact (satisfiesBootstrapBoundsOn_iff ..).mp hboot_4 t
              ⟨ht.1, (le_max_right T₁ t).trans hT₃_lt_T₄.le⟩
          · -- At `t = T_star`, pass to the left limit from `Ico T₀ T_star` by continuity!
            have hw_bd_s : ∀ r ∈ Icc T₀ T_star, ∀ x, |w_s r x| ≤ 1 := by
              intro r hr x
              rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
              · set T₃ : ℝ := max T₁ r
                have hT₃_lt : T₃ < T_star := max_lt hT₁_lt hr_lt
                obtain ⟨T₄, hT₄_mem, hT₃_lt_T₄⟩ := exists_lt_of_lt_csSup hS_ne hT₃_lt
                rcases hT₄_mem with ⟨hT₀_T₄, _, w₄, z₄, hG₄⟩
                have huniq := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl (hT₀_ge1.trans hr.1)
                  hwSrc_c hwSrc (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_right hr.2))
                  (isC3SymmEulerSolOn_mono hG₄.2.2.1 (Icc_subset_Icc_right
                    ((le_max_right T₁ r).trans hT₃_lt_T₄.le)))
                  (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1, hG₄.1])
                  (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1, hG₄.2.1])
                  r ⟨hT₀_ge1.trans hr.1, le_rfl⟩
                rw [huniq.1]
                exact hw_bound_of_good hT₀_T₄ hG₄ r
                  ⟨hT₀_ge1.trans hr.1, (le_max_right T₁ r).trans hT₃_lt_T₄.le⟩ x
              · rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_s with ⟨_, _, hc_s, _⟩
                have hc0 : ContinuousWithinAt (fun r ↦ w_s r x) (Iio T_star) T_star := by
                  have h0 := (hc_s 0 (by norm_num)).1
                  simp only [iteratedDeriv_zero] at h0
                  have hc_path := h0.comp
                    (continuous_id.prodMk (continuous_const (y := x))).continuousOn
                    (fun r (hr : r ∈ Icc 1 T_star) ↦ ⟨hr, trivial⟩)
                  exact (hc_path T_star ⟨hT₀_ge1.trans h_lt.le, le_rfl⟩).mono_of_mem_nhdsWithin
                    (Filter.mem_of_superset (Ico_mem_nhdsLT (by linarith : (1 : ℝ) < T_star))
                      Ico_subset_Icc_self)
                -- Left limit of `|w_s r x| ≤ 1` as `r → T_star⁻`
                have hle_left : ∀ᶠ r in nhdsWithin T_star (Iio T_star), |w_s r x| ≤ 1 := by
                  filter_upwards [Ioo_mem_nhdsLT h_lt] with r hr
                  set T₃ : ℝ := max T₁ r
                  have hT₃_lt : T₃ < T_star := max_lt hT₁_lt hr.2
                  obtain ⟨T₄, hT₄_mem, hT₃_lt_T₄⟩ := exists_lt_of_lt_csSup hS_ne hT₃_lt
                  rcases hT₄_mem with ⟨hT₀_T₄, _, w₄, z₄, hG₄⟩
                  have huniq := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl
                    (hT₀_ge1.trans hr.1.le) hwSrc_c hwSrc
                    (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_right hr.2.le))
                    (isC3SymmEulerSolOn_mono hG₄.2.2.1 (Icc_subset_Icc_right
                      ((le_max_right T₁ r).trans hT₃_lt_T₄.le)))
                    (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1, hG₄.1])
                    (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1,
                      hG₄.2.1])
                    r ⟨hT₀_ge1.trans hr.1.le, le_rfl⟩
                  rw [huniq.1]
                  exact hw_bound_of_good hT₀_T₄ hG₄ r
                    ⟨hT₀_ge1.trans hr.1.le, (le_max_right T₁ r).trans hT₃_lt_T₄.le⟩ x
                have : NeBot (nhdsWithin T_star (Iio T_star)) := nhdsLT_neBot T_star
                exact le_of_tendsto hc0.abs hle_left
            have hsol_p := isC3ParameterizedEulerSolOn_of_isC3SymmEulerSolOn_add_const hK₀ hKlt
              (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_left hT₀_ge1)) hw_bd_s L_bar₀
            have hcont_h2 := continuousOn_perturbationH2Norm_of_c3 hsol_p
            have hcont_m := continuousOn_abs_periodicMean2Pi_of_c3 hsol_p
            have hrhs1 : ContinuousOn (fun r : ℝ ↦ C₁ * r ^ p1) (Icc T₀ T_star) :=
              continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
                fun r hr ↦ Or.inl (by linarith [hT₀_ge1, hr.1]))
            have hrhs2 : ContinuousOn (fun r : ℝ ↦ C₂ * r ^ p2) (Icc T₀ T_star) :=
              continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
                fun r hr ↦ Or.inl (by linarith [hT₀_ge1, hr.1]))
            have hmem_nhds : Ico T₀ T_star ∈ nhdsWithin T_star (Iio T_star) :=
              Ico_mem_nhdsLT h_lt
            have hIcc_nhds : Icc T₀ T_star ∈ nhdsWithin T_star (Iio T_star) :=
              Filter.mem_of_superset hmem_nhds Ico_subset_Icc_self
            have : NeBot (nhdsWithin T_star (Iio T_star)) := nhdsLT_neBot T_star
            have hev1 : ∀ᶠ r in nhdsWithin T_star (Iio T_star),
                perturbationH2Norm (fun y ↦ Real.tanh (w_s r y))
                  (fun y ↦ invSymmVarL K (z_s r y) + L_bar₀) ≤ C₁ * r ^ p1 := by
              filter_upwards [hmem_nhds] with r hr
              set T₃ : ℝ := max T₁ r
              have hT₃_lt : T₃ < T_star := max_lt hT₁_lt hr.2
              obtain ⟨T₄, hT₄_mem, hT₃_lt_T₄⟩ := exists_lt_of_lt_csSup hS_ne hT₃_lt
              rcases hT₄_mem with ⟨_, _, w₄, z₄, hG₄⟩
              have huniq := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl (hT₀_ge1.trans hr.1)
                hwSrc_c hwSrc (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_right hr.2.le))
                (isC3SymmEulerSolOn_mono hG₄.2.2.1 (Icc_subset_Icc_right
                  ((le_max_right T₁ r).trans hT₃_lt_T₄.le)))
                (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1, hG₄.1])
                (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1, hG₄.2.1])
                r ⟨hT₀_ge1.trans hr.1, le_rfl⟩
              rw [huniq.1, huniq.2]
              exact ((satisfiesBootstrapBoundsOn_iff ..).mp hG₄.2.2.2.2 r
                ⟨hr.1, (le_max_right T₁ r).trans hT₃_lt_T₄.le⟩).1
            have hev2 : ∀ᶠ r in nhdsWithin T_star (Iio T_star),
                |periodicMean2Pi (fun y ↦ Real.tanh (w_s r y))| ≤ C₂ * r ^ p2 := by
              filter_upwards [hmem_nhds] with r hr
              set T₃ : ℝ := max T₁ r
              have hT₃_lt : T₃ < T_star := max_lt hT₁_lt hr.2
              obtain ⟨T₄, hT₄_mem, hT₃_lt_T₄⟩ := exists_lt_of_lt_csSup hS_ne hT₃_lt
              rcases hT₄_mem with ⟨_, _, w₄, z₄, hG₄⟩
              have huniq := symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl (hT₀_ge1.trans hr.1)
                hwSrc_c hwSrc (isC3SymmEulerSolOn_mono hsol_s (Icc_subset_Icc_right hr.2.le))
                (isC3SymmEulerSolOn_mono hG₄.2.2.1 (Icc_subset_Icc_right
                  ((le_max_right T₁ r).trans hT₃_lt_T₄.le)))
                (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).1, hw1_1, hG₄.1])
                (by rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans (le_max_left _ _)⟩).2, hz1_1, hG₄.2.1])
                r ⟨hT₀_ge1.trans hr.1, le_rfl⟩
              rw [huniq.1]
              exact ((satisfiesBootstrapBoundsOn_iff ..).mp hG₄.2.2.2.2 r
                ⟨hr.1, (le_max_right T₁ r).trans hT₃_lt_T₄.le⟩).2
            refine ⟨le_of_tendsto_of_tendsto
                ((hcont_h2 T_star ⟨hT0_star, le_rfl⟩).mono_of_mem_nhdsWithin hIcc_nhds)
                ((hrhs1 T_star ⟨hT0_star, le_rfl⟩).mono_of_mem_nhdsWithin hIcc_nhds) hev1,
              le_of_tendsto_of_tendsto
                ((hcont_m T_star ⟨hT0_star, le_rfl⟩).mono_of_mem_nhdsWithin hIcc_nhds)
                ((hrhs2 T_star ⟨hT0_star, le_rfl⟩).mono_of_mem_nhdsWithin hIcc_nhds) hev2⟩
    obtain ⟨w_s, z_s, hG_star⟩ := hstar_mem
    rcases eq_or_lt_of_le hstar_fail with h_eq | h_lt
    · rw [h_eq] at hG_star; exact hno_fail w_s z_s hG_star
    · -- Extend strictly beyond T_star via `bootstrap_closure_on_Icc` +
      -- `symm_local_existence_on_Icc`
      have hclose_s := hboot_close_of_good hT0_star hG_star
      rcases hG_star with ⟨hw1_s, hz1_s, hsol_s, hh2_init_s, hboot_s⟩
      rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_s with ⟨_, hsob_s, _, _⟩
      have hstar_mem1 : T_star ∈ Icc 1 T_star := ⟨hT₀_ge1.trans hT0_star, le_rfl⟩
      set M₅_s : ℝ := symmH5Sq (w_s T_star) (z_s T_star)
      have hM₅_s_nn : 0 ≤ M₅_s := symmH5Sq_nonneg _ _
      set τ_ext : ℝ := min (T_fail - T_star) (1 / (C_loc * (M₅_s + 1) ^ 3))
      have hτ_ext_pos : 0 < τ_ext := lt_min (by linarith) (by positivity)
      obtain ⟨w_e, z_e, hwe_s, hze_s, hsol_e, _⟩ := hloc hwSrc_c hwSrc
        (hT₀_ge1.trans hT0_star) (by linarith : T_star ≤ T_star + τ_ext) hM₅_s_nn
        (by have := min_le_right (T_fail - T_star) (1 / (C_loc * (M₅_s + 1) ^ 3)); linarith)
        (hsob_s T_star hstar_mem1).1 (hsob_s T_star hstar_mem1).2.1 le_rfl
      obtain ⟨w_n, z_n, hagree1, hagree2, hsol_n⟩ := symm_glue_on_Icc
        (hT₀_ge1.trans hT0_star) (by linarith : T_star ≤ T_star + τ_ext) hsol_s hsol_e
        hwe_s.symm hze_s.symm
      have hw_bd_n : ∃ τ₁ : ℝ, 0 < τ₁ ∧ τ₁ ≤ τ_ext ∧
          ∀ r ∈ Icc T_star (T_star + τ₁), ∀ x, |w_n r x| ≤ 1 := by
        rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_n with ⟨hbase_n, _, hc_n, _⟩
        rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase_n with ⟨hper_n, _⟩
        have h0_c : ContinuousOn (fun p : ℝ × ℝ ↦ w_n p.1 p.2)
            (Icc 1 (T_star + τ_ext) ×ˢ Icc 0 (2 * Real.pi)) := by
          have h := (hc_n 0 (by norm_num)).1
          simp only [iteratedDeriv_zero] at h
          exact h.mono (prod_mono Subset.rfl (subset_univ _))
        have hu := Metric.uniformContinuousOn_iff.mp
          ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h0_c)
        obtain ⟨η, hη_pos, hη_bd⟩ := hu (1 / 2) (by norm_num)
        refine ⟨min τ_ext (η / 2), lt_min hτ_ext_pos (half_pos hη_pos), min_le_left _ _,
          fun r hr x ↦ ?_⟩
        obtain ⟨y, hy1, hy2⟩ := (hper_n r ⟨(hT₀_ge1.trans hT0_star).trans hr.1,
          hr.2.trans (by linarith [min_le_left τ_ext (η / 2)])⟩).1.exists_mem_Ico₀
          Real.two_pi_pos x
        rw [hy2]
        have hr_mem : r ∈ Icc 1 (T_star + τ_ext) :=
          ⟨(hT₀_ge1.trans hT0_star).trans hr.1,
            hr.2.trans (by linarith [min_le_left τ_ext (η / 2)])⟩
        have hdist : dist (r, y) (T_star, y) < η := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          have h1 : |r - T_star| ≤ η / 2 := abs_le.mpr
            ⟨by linarith [hr.1], by linarith [hr.2, min_le_right τ_ext (η / 2)]⟩
          exact max_lt (by linarith) hη_pos
        have hdiff_w : |w_n r y - w_n T_star y| < 1 / 2 := by
          simpa only [Real.dist_eq] using
            hη_bd (r, y) ⟨hr_mem, Ico_subset_Icc_self hy1⟩
              (T_star, y) ⟨⟨hT₀_ge1.trans hT0_star, by linarith⟩, Ico_subset_Icc_self hy1⟩ hdist
        have hw_star : |w_n T_star y| ≤ 1 / 2 := by
          rw [(hagree1 T_star hstar_mem1).1]
          have hvq := (hclose_s T_star ⟨hT0_star, le_rfl⟩).2.2.1 y
          have h1 := Real.artanh_le_self_div_one_sub_sq (abs_nonneg (Real.tanh (w_s T_star y)))
            (hvq.trans_lt (by norm_num))
          rw [Real.artanh_abs, Real.artanh_tanh, sq_abs] at h1
          have hden : (15 / 16 : ℝ) ≤ 1 - Real.tanh (w_s T_star y) ^ 2 := by
            have := abs_le.mp hvq; nlinarith only [this.1, this.2]
          exact h1.trans ((div_le_iff₀ (by linarith only [hden])).mpr
            (by linarith only [hvq, hden]))
        have htri := abs_add_le (w_n r y - w_n T_star y) (w_n T_star y)
        rw [sub_add_cancel] at htri; linarith only [htri, hdiff_w, hw_star]
      obtain ⟨τ₁, hτ₁_pos, hτ₁_le, hw_bd1⟩ := hw_bd_n
      have hsol_p1 := isC3ParameterizedEulerSolOn_of_isC3SymmEulerSolOn_add_const hK₀ hKlt
        (isC3SymmEulerSolOn_mono hsol_n (Icc_subset_Icc (hT₀_ge1.trans hT0_star)
          (by linarith only [hτ₁_le] : T_star + τ₁ ≤ T_star + τ_ext)))
        (fun r hr x ↦ hw_bd1 r hr x) L_bar₀
      have hcont_h2_n := continuousOn_perturbationH2Norm_of_c3 hsol_p1
      have hcont_m_n := continuousOn_abs_periodicMean2Pi_of_c3 hsol_p1
      -- At T_star, strict improvement `(C₁ / 2) * T_star ^ p1 < C₁ * T_star ^ p1` persists on
      -- `[T_star, T_star + τ₂]`!
      have hTstar_mem_n : T_star ∈ Icc T_star (T_star + τ₁) := ⟨le_rfl, by linarith only [hτ₁_pos]⟩
      have hTstar_pos : 0 < T_star := by linarith only [hT₀_pos, hT0_star]
      have hlt_h2_star : perturbationH2Norm (fun y ↦ Real.tanh (w_n T_star y))
          (fun y ↦ invSymmVarL K (z_n T_star y) + L_bar₀) < C₁ * T_star ^ p1 := by
        rw [(hagree1 T_star hstar_mem1).1, (hagree1 T_star hstar_mem1).2]
        have h1 := (hclose_s T_star ⟨hT0_star, le_rfl⟩).1
        have htp : 0 < T_star ^ p1 := Real.rpow_pos_of_pos hTstar_pos p1
        nlinarith only [h1, htp, hC₁]
      have hlt_m_star :
          |periodicMean2Pi (fun y ↦ Real.tanh (w_n T_star y))| < C₂ * T_star ^ p2 := by
        rw [(hagree1 T_star hstar_mem1).1]
        have h1 := (hclose_s T_star ⟨hT0_star, le_rfl⟩).2.1
        have htp : 0 < T_star ^ p2 := Real.rpow_pos_of_pos hTstar_pos p2
        nlinarith only [h1, htp, hC₂]
      have hrhs1_c : ContinuousOn (fun r : ℝ ↦ C₁ * r ^ p1) (Icc T_star (T_star + τ₁)) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun r hr ↦ Or.inl (by linarith only [hTstar_pos, hr.1]))
      have hrhs2_c : ContinuousOn (fun r : ℝ ↦ C₂ * r ^ p2) (Icc T_star (T_star + τ₁)) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun r hr ↦ Or.inl (by linarith only [hTstar_pos, hr.1]))
      have hev1_r : ∀ᶠ r in nhdsWithin T_star (Icc T_star (T_star + τ₁)),
          perturbationH2Norm (fun y ↦ Real.tanh (w_n r y))
            (fun y ↦ invSymmVarL K (z_n r y) + L_bar₀) < C₁ * r ^ p1 :=
        (hcont_h2_n T_star hTstar_mem_n).eventually_lt (hrhs1_c T_star hTstar_mem_n) hlt_h2_star
      have hev2_r : ∀ᶠ r in nhdsWithin T_star (Icc T_star (T_star + τ₁)),
          |periodicMean2Pi (fun y ↦ Real.tanh (w_n r y))| < C₂ * r ^ p2 :=
        (hcont_m_n T_star hTstar_mem_n).eventually_lt (hrhs2_c T_star hTstar_mem_n) hlt_m_star
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev1_r hev2_r
      obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := hev1_r
      obtain ⟨δ₂, hδ₂_pos, hδ₂_bd⟩ := hev2_r
      set τ₂ : ℝ := min τ₁ (min (δ₁ / 2) (δ₂ / 2))
      have hτ₂_pos : 0 < τ₂ := lt_min hτ₁_pos (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
      have hτ₂_le1 : τ₂ ≤ τ₁ := min_le_left _ _
      have hτ₂_le_ext : τ₂ ≤ τ_ext := hτ₂_le1.trans hτ₁_le
      have hGood_ext : GoodSolOn (T_star + τ₂) w_n z_n := by
        refine ⟨?_, ?_,
          isC3SymmEulerSolOn_mono hsol_n (Icc_subset_Icc_right (by linarith only [hτ₂_le_ext])),
          ?_, (satisfiesBootstrapBoundsOn_iff ..).mpr fun r hr ↦ ?_⟩
        · rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans hT0_star⟩).1, hw1_s]
        · rw [(hagree1 1 ⟨le_rfl, hT₀_ge1.trans hT0_star⟩).2, hz1_s]
        · intro r hr
          have hr_s : r ∈ Icc 1 T_star := ⟨hr.1, hr.2.trans hT0_star⟩
          rw [(hagree1 r hr_s).1, (hagree1 r hr_s).2]; exact hh2_init_s r hr
        · rcases le_or_gt r T_star with hr_le | hTstar_r
          · have hr_s : r ∈ Icc 1 T_star := ⟨hT₀_ge1.trans hr.1, hr_le⟩
            rw [(hagree1 r hr_s).1, (hagree1 r hr_s).2]
            exact (satisfiesBootstrapBoundsOn_iff ..).mp hboot_s r ⟨hr.1, hr_le⟩
          · have hr_n : r ∈ Icc T_star (T_star + τ₁) :=
              ⟨hTstar_r.le, by linarith only [hr.2, hτ₂_le1]⟩
            have hd1 : r ∈ Metric.ball T_star δ₁ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hTstar_r)]
              have hm : τ₂ ≤ δ₁ / 2 :=
                (min_le_right τ₁ (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_left _ _)
              linarith only [hr.2, hm, hδ₁_pos]
            have hd2 : r ∈ Metric.ball T_star δ₂ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hTstar_r)]
              have hm : τ₂ ≤ δ₂ / 2 :=
                (min_le_right τ₁ (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_right _ _)
              linarith only [hr.2, hm, hδ₂_pos]
            exact ⟨(hδ₁_bd ⟨hd1, hr_n⟩).le, (hδ₂_bd ⟨hd2, hr_n⟩).le⟩
      have hτ₂_le_gap : τ₂ ≤ T_fail - T_star :=
        hτ₂_le_ext.trans (min_le_left (T_fail - T_star) (1 / (C_loc * (M₅_s + 1) ^ 3)))
      have hS_mem : T_star + τ₂ ∈ S_good :=
        ⟨by linarith only [hT0_star, hτ₂_pos], by linarith only [hτ₂_le_gap], w_n, z_n, hGood_ext⟩
      linarith only [le_csSup hS_bdd hS_mem, hτ₂_pos]
  -- Glue GoodSolOn n for n ≥ T₀ into a global solution on `[1, ∞)`
  let N₀ : ℕ := Nat.ceil T₀ + 1
  have hT₀_le_N₀ : T₀ ≤ (N₀ : ℝ) :=
    (Nat.le_ceil T₀).trans ((Nat.cast_le (α := ℝ)).mpr (Nat.le_succ _))
  choose W_seq Z_seq hG_seq using fun n : ℕ ↦ hGood_all (N₀ + n : ℕ)
    (hT₀_le_N₀.trans ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right N₀ n)))
  have h_agree_seq : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (1 : ℝ) ((N₀ + m : ℕ) : ℝ),
      W_seq m t = W_seq n t ∧ Z_seq m t = Z_seq n t := fun m n hmn t ht ↦ by
    have hm_le_n : ((N₀ + m : ℕ) : ℝ) ≤ ((N₀ + n : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add_left hmn N₀)
    rcases hG_seq m with ⟨hwm1, hzm1, hsolm, _, _⟩
    rcases hG_seq n with ⟨hwn1, hzn1, hsoln, _, _⟩
    exact symm_uniqueness_on_Icc hα₀ hα₁ hK₀ hK₁ le_rfl ht.1 hwSrc_c hwSrc
      (isC3SymmEulerSolOn_mono hsolm (Icc_subset_Icc_right ht.2))
      (isC3SymmEulerSolOn_mono hsoln (Icc_subset_Icc_right (ht.2.trans hm_le_n)))
      (by rw [hwm1, hwn1]) (by rw [hzm1, hzn1]) t ⟨ht.1, le_rfl⟩
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil t
  let w_glob : ℝ → ℝ → ℝ := fun t ↦ W_seq (idx t) t
  let z_glob : ℝ → ℝ → ℝ := fun t ↦ Z_seq (idx t) t
  have h_le_idx : ∀ t : ℝ, t ≤ ((N₀ + idx t : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left (idx t) N₀))
  have h_glob_agree : ∀ n : ℕ, ∀ t ∈ Icc (1 : ℝ) ((N₀ + n : ℕ) : ℝ),
      w_glob t = W_seq n t ∧ z_glob t = Z_seq n t := fun n t ht ↦ by
    rcases le_total (idx t) n with hle | hge
    · exact h_agree_seq (idx t) n hle t ⟨ht.1, h_le_idx t⟩
    · exact ⟨(h_agree_seq n (idx t) hge t ht).1.symm, (h_agree_seq n (idx t) hge t ht).2.symm⟩
  have hw_glob_bd : ∀ t ≥ 1, ∀ x, |w_glob t x| ≤ 1 := fun t ht x ↦ by
    have ht_mem : t ∈ Icc (1 : ℝ) ((N₀ + idx t : ℕ) : ℝ) := ⟨ht, h_le_idx t⟩
    exact abs_w_le_one_of_h2_or_boot hT₀_ge1 hC₁ hC₂ hC12_sum hδt_pos (min_le_left _ _)
      hexp_h2_neg hexp_m_neg (hG_seq (idx t)).2.2.1 (hG_seq (idx t)).2.2.2.1
      (hG_seq (idx t)).2.2.2.2 ht_mem x
  have hsol_glob : IsSymmEulerSolutionOn wSrc α K (Ici 1) w_glob z_glob := by
    rw [isSymmEulerSolutionOn_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · have ht_mem : t ∈ Icc (1 : ℝ) ((N₀ + idx t : ℕ) : ℝ) := ⟨ht, h_le_idx t⟩
      rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp (hG_seq (idx t)).2.2.1 with ⟨hbase, _, _, _⟩
      exact ((isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase).1 t ht_mem
    · set n : ℕ := idx t + 1
      have ht_lt_n : t < ((N₀ + n : ℕ) : ℝ) := by
        have h1 : t ≤ (idx t : ℝ) := Nat.le_ceil t
        have h2 : ((idx t : ℕ) : ℝ) < ((N₀ + n : ℕ) : ℝ) :=
          (Nat.cast_lt (α := ℝ)).mpr (by omega)
        linarith
      rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp (hG_seq n).2.2.1 with ⟨hbase, _, _, _⟩
      have hhd := ((isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase).2 t
        ⟨ht, ht_lt_n.le⟩ x
      have heq_on : EqOn (fun s ↦ w_glob s x) (fun s ↦ W_seq n s x) (Icc 1 ((N₀ + n : ℕ) : ℝ)) :=
        fun s hs ↦ congrFun (h_glob_agree n s hs).1 x
      have heq_onz : EqOn (fun s ↦ z_glob s x) (fun s ↦ Z_seq n s x) (Icc 1 ((N₀ + n : ℕ) : ℝ)) :=
        fun s hs ↦ congrFun (h_glob_agree n s hs).2 x
      have hnhds : Icc (1 : ℝ) ((N₀ + n : ℕ) : ℝ) ∈ nhdsWithin t (Ici 1) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 1) (Iio_mem_nhds ht_lt_n))
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2.le⟩
      have h1 : HasDerivWithinAt (fun s ↦ w_glob s x)
          (symmVelRhsWith wSrc α K t (w_glob t x) (deriv (w_glob t) x) (deriv (z_glob t) x))
          (Icc 1 ((N₀ + n : ℕ) : ℝ)) t := by
        rw [(h_glob_agree n t ⟨ht, ht_lt_n.le⟩).1, (h_glob_agree n t ⟨ht, ht_lt_n.le⟩).2]
        exact hhd.1.congr heq_on (heq_on ⟨ht, ht_lt_n.le⟩)
      have h2 : HasDerivWithinAt (fun s ↦ z_glob s x)
          (symmDensRhsWith wSrc α K t (w_glob t x) (deriv (w_glob t) x) (deriv (z_glob t) x))
          (Icc 1 ((N₀ + n : ℕ) : ℝ)) t := by
        rw [(h_glob_agree n t ⟨ht, ht_lt_n.le⟩).1, (h_glob_agree n t ⟨ht, ht_lt_n.le⟩).2]
        exact hhd.2.congr heq_onz (heq_onz ⟨ht, ht_lt_n.le⟩)
      exact ⟨h1.mono_of_mem_nhdsWithin hnhds, h2.mono_of_mem_nhdsWithin hnhds⟩
  have hw_glob_diff : ∀ t ≥ 1, Differentiable ℝ (w_glob t) := fun t ht ↦ by
    have ht_mem : t ∈ Icc (1 : ℝ) ((N₀ + idx t : ℕ) : ℝ) := ⟨ht, h_le_idx t⟩
    rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp (hG_seq (idx t)).2.2.1 with ⟨_, hsob, _, _⟩
    exact ((hsob t ht_mem).2.2.1.of_le (by norm_num)).differentiable_one
  have hp_glob := isParameterizedEulerSolutionOn_of_isSymmEulerSolutionOn hK₀ hKlt
    hsol_glob (fun t ht x ↦ hw_glob_bd t ht x) hw_glob_diff
  let v : ℝ → ℝ → ℝ := fun t x ↦ Real.tanh (w_glob t x)
  let L : ℝ → ℝ → ℝ := fun t x ↦ invSymmVarL K (z_glob t x) + L_bar₀
  have h1_le_N0 : (1 : ℝ) ≤ ((N₀ + 0 : ℕ) : ℝ) := by
    rw [Nat.add_zero]; exact hT₀_ge1.trans hT₀_le_N₀
  have hv_init : v 1 = v₀ := by
    ext x; dsimp [v]
    have h1 := (h_glob_agree 0 1 ⟨le_rfl, h1_le_N0⟩).1
    rw [h1, (hG_seq 0).1]; exact Real.tanh_artanh (abs_lt.mp ((hv_half x).trans_lt (by norm_num)))
  have hL_init : L 1 = L₀ := by
    ext x; dsimp [L]
    have h1 := (h_glob_agree 0 1 ⟨le_rfl, h1_le_N0⟩).2
    rw [h1, (hG_seq 0).2.1]
    simp only [z0t]; rw [invSymmVarL_symmVarZ hK₀]; ring
  have hsol_param : IsParameterizedEulerSolution wSrc α K v L := by
    rcases (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hp_glob with ⟨hper, hsub, heq⟩
    rw [isParameterizedEulerSolution_iff]
    refine ⟨fun t ht ↦ ⟨(hper t ht).1, fun x ↦ by
      have hLp := (hper t ht).2 x
      dsimp only [L]; dsimp only at hLp; rw [hLp]⟩, hsub, fun t ht x ↦ ?_⟩
    rcases heq t ht x with ⟨hvt, hLt⟩
    have hdL : deriv (L t) x = deriv (fun y ↦ invSymmVarL K (z_glob t y)) x := by
      dsimp only [L]; exact deriv_add_const L_bar₀
    rw [hdL]
    exact ⟨hvt, hLt.add_const L_bar₀⟩
  have hreg_glob : ∀ t ≥ 1, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t) := fun t ht ↦ by
    have ht_mem : t ∈ Icc (1 : ℝ) ((N₀ + idx t : ℕ) : ℝ) := ⟨ht, h_le_idx t⟩
    rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp (hG_seq (idx t)).2.2.1 with ⟨_, hsob, _, _⟩
    dsimp only [v, L]; simp only [invSymmVarL_apply]
    exact ⟨Real.contDiff_tanh.comp (hsob t ht_mem).2.2.1,
      (contDiff_const.mul (hsob t ht_mem).2.2.2).add contDiff_const⟩
  refine ⟨v, L, hv_init, hL_init, hsol_param, hreg_glob, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have htp1_le : t ^ p1 ≤ t ^ (-α * (1 - 3 * K) / 2 + δ) :=
    Real.rpow_le_rpow_of_exponent_le ht (by dsimp [p1]; linarith)
  have htp2_le : t ^ p2 ≤ t ^ (-α * (1 - 3 * K) + δ) :=
    Real.rpow_le_rpow_of_exponent_le ht (by dsimp [p2]; linarith)
  have ht_mem : t ∈ Icc (1 : ℝ) ((N₀ + idx t : ℕ) : ℝ) := ⟨ht, h_le_idx t⟩
  rcases hG_seq (idx t) with ⟨_, _, hsol_T, hh2_init_T, hboot_T⟩
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol_T with ⟨hbase, hsob, _, _⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hbase with ⟨hper, _⟩
  rcases le_or_gt t T₀ with htT₀ | hT₀t
  · have hb := perturbationH2Norm_and_mean_le_of_symmH2Sq hK₀ (hper t ht_mem).1
      ((hsob t ht_mem).2.2.1.of_le (by norm_num))
      ((hsob t ht_mem).2.2.2.of_le (by norm_num))
      hδt_pos hδt_le1 (hh2_init_T t ⟨ht, htT₀⟩) L_bar₀
    have hdt_le : (11 + 2 * κ) * δ_target ≤ min ((C₁ / 2) * T₀ ^ p1) ((C₂ / 2) * T₀ ^ p2) :=
      ((le_div_iff₀' (by positivity : 0 < 11 + 2 * κ)).mp (min_le_right _ _)).trans
        (min_le_right _ _)
    have hT0_p1_le : T₀ ^ p1 ≤ t ^ p1 :=
      Real.rpow_le_rpow_of_nonpos ht_pos htT₀ hexp_h2_neg
    have hT0_p2_le : T₀ ^ p2 ≤ t ^ p2 := Real.rpow_le_rpow_of_nonpos ht_pos htT₀ hexp_m_neg
    have h1 : perturbationH2Norm (v t) (L t) ≤ C_H2 * t ^ (-α * (1 - 3 * K) / 2 + δ) := by
      have hdt1 : (11 + 2 * κ) * δ_target ≤ (C₁ / 2) * T₀ ^ p1 := hdt_le.trans (min_le_left _ _)
      have h_init1 : perturbationH2Norm (v t) (L t) ≤ C₁ * T₀ ^ p1 :=
        hb.2.2.trans (by
          dsimp [κ] at hdt1
          nlinarith only [hdt1, Real.rpow_pos_of_pos hT₀_pos p1, hC₁, hδt_pos])
      have h_pow1 : C₁ * T₀ ^ p1 ≤ C_H2 * t ^ p1 :=
        mul_le_mul (le_max_right _ _) hT0_p1_le (Real.rpow_nonneg hT₀_pos.le _) hCH2_pos.le
      exact h_init1.trans (h_pow1.trans (mul_le_mul_of_nonneg_left htp1_le hCH2_pos.le))
    have h2 : |periodicMean2Pi (v t)| ≤ C_mean * t ^ (-α * (1 - 3 * K) + δ) := by
      have hdt2 : (11 + 2 * κ) * δ_target ≤ (C₂ / 2) * T₀ ^ p2 := hdt_le.trans (min_le_right _ _)
      have h_init2 : |periodicMean2Pi (v t)| ≤ C₂ * T₀ ^ p2 :=
        hb.2.1.trans (by
          dsimp [κ] at hdt2
          nlinarith only [hdt2, Real.rpow_pos_of_pos hT₀_pos p2, hC₂, hδt_pos, hκ_pos])
      have h_pow2 : C₂ * T₀ ^ p2 ≤ C_mean * t ^ p2 :=
        mul_le_mul (le_max_right _ _) hT0_p2_le (Real.rpow_nonneg hT₀_pos.le _) hCmean_pos.le
      exact h_init2.trans (h_pow2.trans (mul_le_mul_of_nonneg_left htp2_le hCmean_pos.le))
    exact ⟨h1, h2⟩
  · have hb := (satisfiesBootstrapBoundsOn_iff ..).mp hboot_T t ⟨hT₀t.le, ht_mem.2⟩
    refine ⟨hb.1.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht_pos.le _)).trans (mul_le_mul_of_nonneg_left htp1_le hCH2_pos.le)),
      hb.2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht_pos.le _)).trans (mul_le_mul_of_nonneg_left htp2_le hCmean_pos.le))⟩

/-- Theorem 1 (`\label{thm-main}` of `arXiv:2405.03431v1`, `fluid_instabilities.tex:296-309`)
for the exact covariant barotropic relativistic Euler system (`IsExactEulerSolution`, $w(t) =
t^{-1}$) in the subcritical regime $(1 - K)\alpha > 2/3$, $0 < K < 1/3$: for any $\delta > 0$,
there exist $\varepsilon > 0$ and uniform decay constants $C_{H^2}, C_{\mathrm{mean}} > 0$ such that
all $2\pi$-periodic initial perturbations $(v_0, L_0) \in H^5(\mathbb{S}^1)^2$ with
$|\overline{v}_0| + \|(v_0, L_0)\|_{(2)} < \varepsilon$ launch a global classical solution on
$[1, \infty)$ decaying as $\|(v(t), L(t))\|_{(2)} \le C_{H^2} t^{-\alpha(1 - 3K)/2 + \delta}$ and
$|\overline{v}(t)| \le C_{\mathrm{mean}} t^{-\alpha(1 - 3K) + \delta}$. -/
theorem thm_main {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hgap : 2 / 3 < (1 - K) * α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε C_H2 C_mean : ℝ), 0 < ε ∧ 0 < C_H2 ∧ 0 < C_mean ∧
      ∀ {v₀ L₀ : ℝ → ℝ}, IsPeriodicSobolev 5 v₀ → IsPeriodicSobolev 5 L₀ →
        |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ < ε →
        ∃ (v L : ℝ → ℝ → ℝ), v 1 = v₀ ∧ L 1 = L₀ ∧ IsExactEulerSolution α K v L ∧
          (∀ t ≥ 1, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
          ∀ t ≥ 1, perturbationH2Norm (v t) (L t) ≤ C_H2 * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
            |periodicMean2Pi (v t)| ≤ C_mean * t ^ (-α * (1 - 3 * K) + δ) := by
  have hw_c : ContinuousOn (Inv.inv : ℝ → ℝ) (Ici 1) :=
    continuousOn_inv₀.mono fun t (ht : 1 ≤ t) ↦ (by linarith : t ≠ 0)
  have hw_bd : ∀ t ≥ (1 : ℝ), |(t : ℝ)⁻¹| ≤ t ^ (-α) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    rw [abs_of_pos (inv_pos.mpr ht_pos), ← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  simpa only [isExactEulerSolution_iff] using
    thm_main_parameterized hα₀ hα₁ hK₀ hK₁ hgap hδ hw_c hw_bd

/-- Theorem 1 for the printed evolution equations (`IsPrintedEulerSolution`,
$w(t) = t^{-\alpha}$) in the subcritical regime $(1 - K)\alpha > 2/3$, $0 < K < 1/3$. -/
theorem thm_main_printed {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hgap : 2 / 3 < (1 - K) * α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε C_H2 C_mean : ℝ), 0 < ε ∧ 0 < C_H2 ∧ 0 < C_mean ∧
      ∀ {v₀ L₀ : ℝ → ℝ}, IsPeriodicSobolev 5 v₀ → IsPeriodicSobolev 5 L₀ →
        |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ < ε →
        ∃ (v L : ℝ → ℝ → ℝ), v 1 = v₀ ∧ L 1 = L₀ ∧ IsPrintedEulerSolution α K v L ∧
          (∀ t ≥ 1, ContDiff ℝ 3 (v t) ∧ ContDiff ℝ 3 (L t)) ∧
          ∀ t ≥ 1, perturbationH2Norm (v t) (L t) ≤ C_H2 * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
            |periodicMean2Pi (v t)| ≤ C_mean * t ^ (-α * (1 - 3 * K) + δ) := by
  have hw_c : ContinuousOn (fun s : ℝ ↦ s ^ (-α)) (Ici 1) :=
    ContinuousOn.rpow_const continuousOn_id fun t (ht : 1 ≤ t) ↦ Or.inl (by linarith)
  have hw_bd : ∀ t ≥ (1 : ℝ), |t ^ (-α)| ≤ t ^ (-α) := fun t ht ↦
    le_of_eq (abs_of_pos (Real.rpow_pos_of_pos (by linarith) _))
  simpa only [isPrintedEulerSolution_iff] using
    thm_main_parameterized hα₀ hα₁ hK₀ hK₁ hgap hδ hw_c hw_bd

end Papers.arxiv_2405_03431
