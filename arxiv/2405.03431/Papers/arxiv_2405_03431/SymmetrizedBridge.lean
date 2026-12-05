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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EulerBootstrap
public import Papers.arxiv_2405_03431.EulerBootstrapOrder2
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.GalerkinJetContinuity
public import Papers.arxiv_2405_03431.NumericsAndScaling
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2405_03431.SymmetrizedTameH5
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Symmetrization Bridge Between `(v, L)` and `(w, z)` for Cosmological Euler

Connects the normalized perturbation variables `(v, L)` and the symmetrized hyperbolic variables
`(w, z) = (artanh v, (√K/(1 + K))(L - L̄))` in both directions:
1. Initial-data $H^2$ bound `symmH2Sq_init_le_of_perturbationH2Norm`: smallness of
   `|v̄₀| + ‖(v₀, L₀)‖_{(2)}` controls `|v₀| ≤ 1/2` and
   `symmH2Sq w₀ z₀ ≤ 80 (|v̄₀| + ‖(v₀, L₀)‖_{(2)})²`.
2. Forward transport `isC3ParameterizedEulerSolOn_of_isC3SymmEulerSolOn_add_const`: transports a
   $C^3$ symmetrized solution `(w, z)` back to a $C^3$ parameterized Euler solution
   `(tanh w, ((1 + K)/√K) z + L̄₀)` together with its $H^2$ and mean bounds
   `perturbationH2Norm_and_mean_le_of_symmH2Sq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter
open scoped ContDiff

/-! ### 1. Initial-Data `H²` Symmetrization Bound -/

/-- Initial-data bridge: for $0 < K < 1/3$ and $2\pi$-periodic $H^5$ initial data `(v₀, L₀)` with
`|v̄₀| + ‖(v₀, L₀)‖_{(2)} ≤ 1 / (2√(2π))`, we have `|v₀(x)| ≤ 1/2` everywhere and the squared
symmetrized $H^2$ energy of `(artanh v₀, (√K/(1+K))(L₀ - L̄₀))` is at most
`80 * (|v̄₀| + ‖(v₀, L₀)‖_{(2)})²`. -/
theorem symmH2Sq_init_le_of_perturbationH2Norm {K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    {v₀ L₀ : ℝ → ℝ} (hv₀ : IsPeriodicSobolev 5 v₀) (hL₀ : IsPeriodicSobolev 5 L₀)
    (hsmall : |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀ ≤ 1 / (2 * Real.sqrt (2 * Real.pi))) :
    (∀ x, |v₀ x| ≤ 1 / 2) ∧
      symmH2Sq (fun x ↦ Real.artanh (v₀ x)) (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀)) ≤
        80 * (|periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀) ^ 2 := by
  set E₀ : ℝ := |periodicMean2Pi v₀| + perturbationH2Norm v₀ L₀
  have hE₀_nn : 0 ≤ E₀ := add_nonneg (abs_nonneg _) (perturbationH2Norm_nonneg _ _)
  have hrt1 : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hv_sob := (isPeriodicSobolev_iff 5 v₀).mp hv₀
  have hL_sob := (isPeriodicSobolev_iff 5 L₀).mp hL₀
  have hv3 := contDiff_three_of_isPeriodicSobolev_five hv₀
  have hL3 := contDiff_three_of_isPeriodicSobolev_five hL₀
  have hv_half : ∀ x, |v₀ x| ≤ 1 / 2 := fun x ↦ by
    have h1 := abs_le_mean_add_perturbationH2Norm (L := L₀) hv_sob.2.1 (hv3.of_le (by norm_num)) x
    have h2 : |periodicMean2Pi v₀| + Real.sqrt (2 * Real.pi) * perturbationH2Norm v₀ L₀ ≤
        Real.sqrt (2 * Real.pi) * E₀ := by
      dsimp [E₀]; nlinarith [abs_nonneg (periodicMean2Pi v₀)]
    have h3 : Real.sqrt (2 * Real.pi) * E₀ ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt (2 * Real.pi))).mp hsmall
      linarith
    linarith
  refine ⟨hv_half, ?_⟩
  have hcK : 0 ≤ Real.sqrt K / (1 + K) ∧ Real.sqrt K / (1 + K) ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    have : Real.sqrt K ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  have hcK_sq : (Real.sqrt K / (1 + K)) ^ 2 ≤ 1 := by nlinarith [hcK.1, hcK.2]
  have hL_poin : periodicL2Sq (fun x ↦ L₀ x - periodicMean2Pi L₀) ≤ E₀ ^ 2 := by
    have hp := poincare_periodic_2pi hL_sob.2.1 (hL3.of_le (by norm_num))
    rw [← periodicMean2Pi_apply, ← periodicL2Sq_apply, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm (deriv L₀)] at hp
    have hle : periodicL2Norm (deriv L₀) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv v₀),
        periodicL2Norm_nonneg (deriv (deriv v₀)), periodicL2Norm_nonneg (deriv (deriv L₀))]
    exact hp.trans (pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle 2)
  have hz0 : periodicL2Sq (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀)) ≤ E₀ ^ 2 := by
    rw [periodicL2Sq_apply]
    simp only [symmVarZ_apply, mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply]
    exact (mul_le_of_le_one_left (periodicL2Sq_nonneg _) hcK_sq).trans hL_poin
  have hdz_eq : deriv (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀)) =
      fun x ↦ (Real.sqrt K / (1 + K)) * deriv L₀ x := by
    ext x; simp only [symmVarZ_apply]
    exact (((hL3.differentiable (by norm_num) x).hasDerivAt.sub_const _).const_mul _).deriv
  have hddz_eq : deriv (deriv (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀))) =
      fun x ↦ (Real.sqrt K / (1 + K)) * deriv (deriv L₀) x := by
    ext x; rw [hdz_eq]
    exact (((contDiff_succ_iff_deriv (n := 1)).mp
      (hL3.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 3))).2.2.differentiable
      (by norm_num) x).hasDerivAt.const_mul _ |>.deriv
  have hz1 : periodicL2Sq (deriv (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀))) ≤ E₀ ^ 2 := by
    rw [hdz_eq, periodicL2Sq_apply]
    simp only [mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm (deriv L₀)]
    have hle : periodicL2Norm (deriv L₀) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv v₀),
        periodicL2Norm_nonneg (deriv (deriv v₀)), periodicL2Norm_nonneg (deriv (deriv L₀))]
    exact (mul_le_of_le_one_left (sq_nonneg _) hcK_sq).trans
      (pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle 2)
  have hz2 : periodicL2Sq (deriv (deriv (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀)))) ≤
    E₀ ^ 2 := by
    rw [hddz_eq, periodicL2Sq_apply]
    simp only [mul_pow, intervalIntegral.integral_const_mul, ← periodicL2Sq_apply,
      ← sq_periodicL2Norm (deriv (deriv L₀))]
    have hle : periodicL2Norm (deriv (deriv L₀)) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv v₀),
        periodicL2Norm_nonneg (deriv (deriv v₀)), periodicL2Norm_nonneg (deriv L₀)]
    exact (mul_le_of_le_one_left (sq_nonneg _) hcK_sq).trans
      (pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle 2)
  have hw0 : periodicL2Sq (fun x ↦ Real.artanh (v₀ x)) ≤ 16 * E₀ ^ 2 := by
    have hpt : ∀ x, |Real.artanh (v₀ x)| ≤ (4 / 3) * |v₀ x| := fun x ↦ by
      rw [← Real.artanh_abs]
      have ha : |v₀ x| ≤ 1 / 2 := hv_half x
      have h1 := Real.artanh_le_self_div_one_sub_sq (abs_nonneg _) (by linarith)
      have hden : 3 / 4 ≤ 1 - |v₀ x| ^ 2 := by nlinarith [abs_nonneg (v₀ x)]
      have h2 : |v₀ x| / (1 - |v₀ x| ^ 2) ≤ (4 / 3) * |v₀ x| := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (v₀ x)]
      linarith
    have hc : Continuous (fun x ↦ Real.artanh (v₀ x)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (Real.hasDerivAt_artanh (by
          have := abs_le.mp (hv_half x); exact ⟨by linarith, by linarith⟩)).continuousAt.comp
          hv_sob.1.continuousAt
    have hsq_le : periodicL2Sq (fun x ↦ Real.artanh (v₀ x)) ≤
        (16 / 9) * periodicL2Sq v₀ := by
      rw [periodicL2Sq_apply, periodicL2Sq_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hc.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (hv_sob.1.pow 2)).intervalIntegrable _ _) fun x _ ↦ ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
      rw [sq_abs, mul_pow, sq_abs] at this
      linarith
    have hv0_l2 : periodicL2Sq v₀ ≤ 2 * Real.pi * periodicMean2Pi v₀ ^ 2 +
        periodicL2Sq (deriv v₀) := by
      have hpoin := poincare_periodic_2pi hv_sob.2.1 (hv3.of_le (by norm_num))
      have hcross : ∫ x in (0 : ℝ)..(2 * Real.pi), (v₀ x - periodicMean2Pi v₀) = 0 := by
        rw [intervalIntegral.integral_sub (hv_sob.1.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, periodicMean2Pi_apply]
        have := Real.two_pi_pos.ne'; field_simp; ring
      have hexp : periodicL2Sq v₀ =
          (∫ x in (0 : ℝ)..(2 * Real.pi), (v₀ x - periodicMean2Pi v₀) ^ 2) +
            2 * Real.pi * periodicMean2Pi v₀ ^ 2 := by
        have hid : (fun x ↦ v₀ x ^ 2) = fun x ↦
            (v₀ x - periodicMean2Pi v₀) ^ 2 + 2 * periodicMean2Pi v₀ * (v₀ x - periodicMean2Pi v₀) +
              periodicMean2Pi v₀ ^ 2 := funext fun x ↦ by ring
        have hi1 : IntervalIntegrable (fun x ↦ (v₀ x - periodicMean2Pi v₀) ^ 2)
            volume 0 (2 * Real.pi) :=
          ((hv_sob.1.sub continuous_const).pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun x ↦ 2 * periodicMean2Pi v₀ * (v₀ x - periodicMean2Pi v₀))
            volume 0 (2 * Real.pi) :=
          (continuous_const.mul (hv_sob.1.sub continuous_const)).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun _ : ℝ ↦ periodicMean2Pi v₀ ^ 2)
            volume 0 (2 * Real.pi) :=
          continuous_const.intervalIntegrable _ _
        rw [periodicL2Sq_apply, hid, intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hcross,
          mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hexp, periodicL2Sq_apply]
      rw [← periodicMean2Pi_apply] at hpoin
      linarith
    have hdv_le : periodicL2Norm (deriv v₀) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv (deriv v₀)),
        periodicL2Norm_nonneg (deriv L₀), periodicL2Norm_nonneg (deriv (deriv L₀))]
    have hm_le : |periodicMean2Pi v₀| ≤ E₀ := by
      dsimp [E₀]; linarith [perturbationH2Norm_nonneg v₀ L₀]
    have hdv_sq : periodicL2Sq (deriv v₀) ≤ E₀ ^ 2 := by
      have := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hdv_le 2
      rwa [sq_periodicL2Norm] at this
    have hm_sq : periodicMean2Pi v₀ ^ 2 ≤ E₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hm_le 2
      rwa [sq_abs] at this
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    nlinarith [sq_nonneg E₀, sq_nonneg (periodicMean2Pi v₀)]
  have hdw_eq : deriv (fun x ↦ Real.artanh (v₀ x)) = fun x ↦ (1 - v₀ x ^ 2)⁻¹ * deriv v₀ x := by
    ext x
    have hm : v₀ x ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_le.mp (hv_half x); exact ⟨by linarith, by linarith⟩
    exact ((Real.hasDerivAt_artanh hm).comp x (hv3.differentiable (by norm_num) x).hasDerivAt).deriv
  have hw1 : periodicL2Sq (deriv (fun x ↦ Real.artanh (v₀ x))) ≤ 2 * E₀ ^ 2 := by
    rw [hdw_eq]
    have hpt : ∀ x, |(1 - v₀ x ^ 2)⁻¹ * deriv v₀ x| ≤ (4 / 3) * |deriv v₀ x| := fun x ↦ by
      rw [abs_mul, abs_inv]
      have hden : 3 / 4 ≤ 1 - v₀ x ^ 2 := by have := abs_le.mp (hv_half x); nlinarith
      rw [abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num) hden).trans_eq (by norm_num))
        (abs_nonneg _)
    have hn := periodicL2Norm_le_of_abs_le
      (((continuous_const.sub (hv_sob.1.pow 2)).inv₀ fun x ↦ by
        have := abs_le.mp (hv_half x); dsimp; nlinarith).mul (hv3.continuous_deriv (by norm_num)))
      (continuous_const.mul (hv3.continuous_deriv (by norm_num)).abs) hpt
    change periodicL2Norm (fun x ↦ (1 - v₀ x ^ 2)⁻¹ * deriv v₀ x) ≤
      periodicL2Norm (fun x ↦ (4 / 3 : ℝ) * |deriv v₀ x|) at hn
    rw [periodicL2Norm_const_mul, abs_of_pos (by norm_num), periodicL2Norm_abs] at hn
    have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hn 2
    rw [sq_periodicL2Norm, mul_pow, sq_periodicL2Norm] at hsq
    have hle : periodicL2Norm (deriv v₀) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv (deriv v₀)),
        periodicL2Norm_nonneg (deriv L₀), periodicL2Norm_nonneg (deriv (deriv L₀))]
    have := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hle 2
    rw [sq_periodicL2Norm] at this
    nlinarith [sq_nonneg E₀]
  have hddw_eq : deriv (deriv (fun x ↦ Real.artanh (v₀ x))) = fun x ↦
      (2 * v₀ x / (1 - v₀ x ^ 2) ^ 2) * deriv v₀ x ^ 2 + (1 - v₀ x ^ 2)⁻¹ * deriv (deriv v₀) x := by
    ext x; rw [hdw_eq]
    have hden : 1 - v₀ x ^ 2 ≠ 0 := by have := abs_le.mp (hv_half x); nlinarith
    have h1 : HasDerivAt (fun y ↦ (1 - v₀ y ^ 2)⁻¹) (2 * v₀ x * deriv v₀ x / (1 -
      v₀ x ^ 2) ^ 2) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).sub
        ((hv3.differentiable (by norm_num) x).hasDerivAt.pow 2)).inv hden).congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hden]; norm_num; ring
    have h2 := ((contDiff_succ_iff_deriv (n := 1)).mp
      (hv3.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 3))).2.2.differentiable
      (by norm_num) x |>.hasDerivAt
    exact ((h1.mul h2).deriv).trans (by field_simp [hden])
  have hw2 : periodicL2Sq (deriv (deriv (fun x ↦ Real.artanh (v₀ x)))) ≤ 59 * E₀ ^ 2 := by
    rw [hddw_eq]
    have hpt : ∀ x, |(2 * v₀ x / (1 - v₀ x ^ 2) ^ 2) * deriv v₀ x ^ 2 +
        (1 - v₀ x ^ 2)⁻¹ * deriv (deriv v₀) x| ≤
        6 * |deriv v₀ x| + (4 / 3) * |deriv (deriv v₀) x| := fun x ↦ by
      have ha : |v₀ x| ≤ 1 / 2 := hv_half x
      have hden : 3 / 4 ≤ 1 - v₀ x ^ 2 := by nlinarith [abs_le.mp ha]
      have hdv_inf := abs_deriv_vel_le_perturbationH2Norm (L :=
        L₀) hv_sob.2.1 (hv3.of_le (by norm_num)) x
      have hdv_le : |deriv v₀ x| ≤ 3 := by
        have h1 : perturbationH2Norm v₀ L₀ ≤ 1 / (2 * Real.sqrt (2 * Real.pi)) := by
          linarith [abs_nonneg (periodicMean2Pi v₀)]
        have := (le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt (2 * Real.pi))).mp h1
        linarith
      have hc1 : |2 * v₀ x / (1 - v₀ x ^ 2) ^ 2| ≤ 16 / 9 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
          abs_of_pos (by linarith : 0 < 1 - v₀ x ^ 2)]
        rw [div_le_iff₀ (by positivity)]; nlinarith [abs_le.mp ha, hden]
      have hc2 : |(1 - v₀ x ^ 2)⁻¹| ≤ 4 / 3 := by
        rw [abs_inv, abs_of_pos (by linarith)]
        exact (inv_anti₀ (by norm_num) hden).trans_eq (by norm_num)
      have htri := abs_add_le ((2 * v₀ x / (1 - v₀ x ^ 2) ^ 2) * deriv v₀ x ^ 2)
        ((1 - v₀ x ^ 2)⁻¹ * deriv (deriv v₀) x)
      rw [abs_mul, abs_mul, abs_pow] at htri
      have hm1 : |2 * v₀ x / (1 - v₀ x ^ 2) ^ 2| * |deriv v₀ x| ^ 2 ≤
        (16 / 9) * (3 * |deriv v₀ x|) := by
        have : |deriv v₀ x| ^ 2 ≤ 3 * |deriv v₀ x| := by nlinarith [abs_nonneg (deriv v₀ x)]
        exact mul_le_mul hc1 this (sq_nonneg _) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (deriv (deriv v₀) x))
      linarith [htri, hm1, hm2, abs_nonneg (deriv v₀ x)]
    have hdv_c := hv3.continuous_deriv (by norm_num)
    have hddv_c :=
      (contDiff_succ_iff_deriv (n := 1)).mp
        (hv3.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 3)) |>.2.2.continuous_deriv
        (by norm_num)
    have hn := periodicL2Norm_le_of_abs_le
      (f := fun x ↦ (2 * v₀ x / (1 - v₀ x ^ 2) ^ 2) * deriv v₀ x ^ 2 +
        (1 - v₀ x ^ 2)⁻¹ * deriv (deriv v₀) x)
      (g := fun x ↦ 6 * |deriv v₀ x| + (4 / 3) * |deriv (deriv v₀) x|)
      ((((continuous_const.mul hv_sob.1).div
          ((continuous_const.sub (hv_sob.1.pow 2)).pow 2) fun x ↦ by
        have := abs_le.mp (hv_half x); dsimp; nlinarith).mul (hdv_c.pow 2)).add
        (((continuous_const.sub (hv_sob.1.pow 2)).inv₀ fun x ↦ by
          have := abs_le.mp (hv_half x); dsimp; nlinarith).mul hddv_c))
      ((continuous_const.mul hdv_c.abs).add (continuous_const.mul hddv_c.abs)) hpt
    have htri := periodicL2Norm_add_le
      (f := fun x ↦ 6 * |deriv v₀ x|) (g := fun x ↦ (4 / 3) * |deriv (deriv v₀) x|)
      (continuous_const.mul hdv_c.abs) (continuous_const.mul hddv_c.abs)
    rw [periodicL2Norm_const_mul, periodicL2Norm_const_mul, abs_of_pos (by norm_num),
      abs_of_pos (by norm_num), periodicL2Norm_abs, periodicL2Norm_abs] at htri
    have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) (hn.trans htri) 2
    rw [sq_periodicL2Norm] at hsq
    have hdv_le : periodicL2Norm (deriv v₀) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv (deriv v₀)),
        periodicL2Norm_nonneg (deriv L₀), periodicL2Norm_nonneg (deriv (deriv L₀))]
    have hddv_le : periodicL2Norm (deriv (deriv v₀)) ≤ E₀ := by
      dsimp [E₀]; rw [perturbationH2Norm_apply]
      linarith [abs_nonneg (periodicMean2Pi v₀), periodicL2Norm_nonneg (deriv v₀),
        periodicL2Norm_nonneg (deriv L₀), periodicL2Norm_nonneg (deriv (deriv L₀))]
    have hsum : 6 * periodicL2Norm (deriv v₀) + 4 / 3 * periodicL2Norm (deriv (deriv v₀)) ≤
        (22 / 3) * E₀ := by linarith
    have hsq2 := pow_le_pow_left₀
      (add_nonneg (mul_nonneg (by norm_num) (periodicL2Norm_nonneg _))
        (mul_nonneg (by norm_num) (periodicL2Norm_nonneg _))) hsum 2
    exact (hsq.trans hsq2).trans (by rw [mul_pow]; linarith only [sq_nonneg E₀])
  have h2_eq : ∀ f : ℝ → ℝ, deriv (deriv f) = iteratedDeriv 2 f := fun f ↦ by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2_eq] at hw2 hz2
  rw [symmH2Sq_eq]
  exact (add_le_add (add_le_add (add_le_add hw0 hz0) (add_le_add hw1 hz1))
    (add_le_add hw2 hz2)).trans_eq (by ring)

/-! ### 2. Forward Transport `IsC3SymmEulerSolOn → IsC3ParameterizedEulerSolOn` -/

private lemma hasDerivAt_tanh_higher (w : ℝ) :
    deriv Real.tanh w = 1 - Real.tanh w ^ 2 ∧
    iteratedDeriv 2 Real.tanh w = -2 * Real.tanh w * (1 - Real.tanh w ^ 2) ∧
    iteratedDeriv 3 Real.tanh w =
      -2 * (1 - Real.tanh w ^ 2) ^ 2 + 4 * Real.tanh w ^ 2 * (1 - Real.tanh w ^ 2) := by
  have hd1 : deriv Real.tanh = fun y ↦ 1 - Real.tanh y ^ 2 := funext fun y ↦
    ((Real.one_sub_tanh_sq y ▸ Real.hasDerivAt_tanh y) :
      HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y).deriv
  have hd2 : iteratedDeriv 2 Real.tanh = fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := ((hasDerivAt_const y (1 : ℝ)).sub
      (((Real.one_sub_tanh_sq y ▸ Real.hasDerivAt_tanh y) :
        HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y).pow 2))
    refine h.deriv.trans (by ring)
  have hd3 : iteratedDeriv 3 Real.tanh w =
      -2 * (1 - Real.tanh w ^ 2) ^ 2 + 4 * Real.tanh w ^ 2 * (1 - Real.tanh w ^ 2) := by
    rw [iteratedDeriv_succ, hd2]
    have h1 : HasDerivAt Real.tanh (1 - Real.tanh w ^ 2) w :=
      Real.one_sub_tanh_sq w ▸ Real.hasDerivAt_tanh w
    have h := ((h1.const_mul (-2 : ℝ)).mul ((hasDerivAt_const w (1 : ℝ)).sub (h1.pow 2)))
    refine h.deriv.trans (by dsimp only [Pi.sub_apply, Pi.pow_apply]; ring)
  exact ⟨congr_fun hd1 w, congr_fun hd2 w, hd3⟩

private lemma one_sub_tanh_sq_mul_symmVelRhsWith_bridge {wSrc : ℝ → ℝ} {α K t w dw dz : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hw : |w| ≤ 1) :
    (1 - Real.tanh w ^ 2) * symmVelRhsWith wSrc α K t w dw dz =
      eulerVelRhsWith wSrc α K t (Real.tanh w) ((1 - Real.tanh w ^ 2) * dw)
        (((1 + K) / Real.sqrt K) * dz) := by
  have hcosh_ne : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  have h1mt : 1 - Real.tanh w ^ 2 = 1 / Real.cosh w ^ 2 := Real.one_sub_tanh_sq w
  have ht1 : (1 - Real.tanh w ^ 2) * (Real.sinh w * Real.cosh w) = Real.tanh w := by
    rw [h1mt, Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh_ne]
  have ht2 : (1 - Real.tanh w ^ 2) * (Real.tanh w ^ 3 * Real.cosh w ^ 2 /
      (1 - K * Real.tanh w ^ 2)) = Real.tanh w ^ 3 / (1 - K * Real.tanh w ^ 2) := by
    rw [h1mt]; field_simp [hcosh_ne]
  have hcoup : (1 - Real.tanh w ^ 2) * (symmCoupB K w * dz) =
      (K / (1 + K)) * ((1 - Real.tanh w ^ 2) ^ 2 / (1 - K * Real.tanh w ^ 2)) *
        (((1 + K) / Real.sqrt K) * dz) := by
    by_cases hKzero : K = 0
    · subst hKzero; simp [symmCoupB_apply]
    · have := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hK₀ (Ne.symm hKzero))
      have : 1 + K ≠ 0 := by linarith
      have := (one_sub_mul_sq_tanh_pos hK₁ w).ne'
      rw [symmCoupB_apply, show K / (1 + K) = Real.sqrt K * Real.sqrt K / (1 + K) by
        rw [Real.mul_self_sqrt hK₀]]
      field_simp
  rw [symmVelRhsWith_apply, eulerVelRhsWith_apply, symmDampNonlin_apply, symmReactW_apply,
    symmCutoff_eq_one_of_abs_le_one hw, mul_one, mul_one,
    show w + (Real.sinh w * Real.cosh w - w) = Real.sinh w * Real.cosh w by ring]
  have h1 : (1 - Real.tanh w ^ 2) * (-(α * (1 - 3 * K) / t) * (Real.sinh w * Real.cosh w)) =
      -(α * (1 - 3 * K) / t) * Real.tanh w := by rw [mul_left_comm, ht1]
  have h2 : (1 - Real.tanh w ^ 2) * (t ^ (-α) * symmTransA K w * dw) =
      t ^ (-α) * ((1 - K) / (1 - K * Real.tanh w ^ 2)) * Real.tanh w *
        ((1 - Real.tanh w ^ 2) * dw) := by rw [symmTransA_apply]; ring
  have h4 : (1 - Real.tanh w ^ 2) * (α * (1 - K) * (1 - 3 * K) * wSrc t *
        (Real.tanh w ^ 3 * Real.cosh w ^ 2 / (1 - K * Real.tanh w ^ 2))) =
      α * (1 - K) * (1 - 3 * K) * (wSrc t / (1 - K * Real.tanh w ^ 2)) * Real.tanh w ^ 3 := by
    rw [mul_left_comm, ht2]; ring
  linear_combination h1 - h2 - t ^ (-α) * hcoup + h4

private lemma sqrt_div_one_add_mul_eulerLogRhoRhsWith_bridge {wSrc : ℝ → ℝ}
    {α K t w dw dL : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1) (hw : |w| ≤ 1) :
    (Real.sqrt K / (1 + K)) * eulerLogRhoRhsWith wSrc α K t (Real.tanh w)
        ((1 - Real.tanh w ^ 2) * dw) dL =
      symmDensRhsWith wSrc α K t w dw ((Real.sqrt K / (1 + K)) * dL) := by
  have := (one_sub_mul_sq_tanh_pos hK₁ w).ne'; have : 1 + K ≠ 0 := by linarith
  rw [eulerLogRhoRhsWith_apply, symmDensRhsWith_apply, symmCoupB_apply, symmTransA_apply,
    symmReactZ_apply, symmCutoff_eq_one_of_abs_le_one hw, mul_one]
  field_simp; ring

/-- Forward $C^3$ transport: if `(w, z)` satisfies `IsC3SymmEulerSolOn wSrc α K S w z` with
`|w| ≤ 1` on `S` and `0 < K < 1`, then `(tanh w, ((1 + K)/√K) z + L̄₀)` satisfies
`IsC3ParameterizedEulerSolOn wSrc α K S`. -/
theorem isC3ParameterizedEulerSolOn_of_isC3SymmEulerSolOn_add_const
    {wSrc : ℝ → ℝ} {α K : ℝ} (hK₀ : 0 < K) (hK₁ : K < 1) {S : Set ℝ}
    {w z : ℝ → ℝ → ℝ} (hsol : IsC3SymmEulerSolOn wSrc α K S w z)
    (hw_bd : ∀ t ∈ S, ∀ x, |w t x| ≤ 1) (L_bar₀ : ℝ) :
    IsC3ParameterizedEulerSolOn wSrc α K S
      (fun t x ↦ Real.tanh (w t x)) (fun t x ↦ invSymmVarL K (z t x) + L_bar₀) := by
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨hbase, hsob, hc, hd⟩
  have hbase_p := isParameterizedEulerSolutionOn_of_isSymmEulerSolutionOn hK₀ hK₁ hbase hw_bd
    (fun t ht ↦ (hsob t ht).2.2.1.differentiable (by norm_num))
  rcases (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hbase_p with ⟨hp_p, hsub_p, heq_p⟩
  have hL_deriv_eq : ∀ (s : ℝ) (x : ℝ),
      deriv (fun y ↦ invSymmVarL K (z s y) + L_bar₀) x =
        deriv (fun y ↦ invSymmVarL K (z s y)) x := fun s x ↦ by
    simpa only [invSymmVarL_apply] using
      deriv_add_const (f := fun y ↦ ((1 + K) / Real.sqrt K) * z s y) L_bar₀
  rw [isC3ParameterizedEulerSolOn_iff, isParameterizedEulerSolutionOn_iff]
  refine ⟨⟨fun t ht ↦ ⟨(hp_p t ht).1, fun x ↦ congrArg (· + L_bar₀) ((hp_p t ht).2 x)⟩, hsub_p,
      fun t ht x ↦ ?_⟩, fun t ht ↦ ?_, fun k hk ↦ ⟨?_, ?_⟩, fun k hk t ht x ↦ ?_⟩
  · rw [hL_deriv_eq]
    exact ⟨(heq_p t ht x).1, ((heq_p t ht x).2.add_const L_bar₀)⟩
  · simp only [invSymmVarL_apply]
    exact ⟨Real.contDiff_tanh.comp (hsob t ht).2.2.1,
      ((contDiff_const.mul (hsob t ht).2.2.2).add contDiff_const)⟩
  · have hct : ∀ r : ℕ, Continuous (iteratedDeriv r Real.tanh) := fun r ↦
      ((Real.contDiff_tanh).of_le le_top).continuous_iteratedDeriv' r
    have h0 := (hc 0 (by norm_num)).1
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (S ×ˢ univ) := by
      simpa only [iteratedDeriv_one] using (hc 1 (by norm_num)).1
    have h2 := (hc 2 (by norm_num)).1
    have h3 := (hc 3 (by norm_num)).1
    rcases Nat.le_succ_iff.mp hk with hk2 | rfl
    · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
        · simpa only [iteratedDeriv_zero, Function.comp_def] using (hct 0).comp_continuousOn h0
        · refine (((hct 1).comp_continuousOn h0).mul h1).congr fun p hp ↦ ?_
          change iteratedDeriv 1 (Real.tanh ∘ w p.1) p.2 = _
          rw [iteratedDeriv_comp_one (Real.contDiff_tanh.of_le le_top)
            ((hsob p.1 hp.1).2.2.1.of_le (by norm_num)) p.2]
          simp only [iteratedDeriv_zero, iteratedDeriv_one, Function.comp_def, Pi.mul_apply]
      · refine ((((hct 2).comp_continuousOn h0).mul (h1.pow 2)).add
          (((hct 1).comp_continuousOn h0).mul h2)).congr fun p hp ↦ ?_
        change iteratedDeriv 2 (Real.tanh ∘ w p.1) p.2 = _
        rw [iteratedDeriv_comp_two (Real.contDiff_tanh.of_le le_top)
          ((hsob p.1 hp.1).2.2.1.of_le (by norm_num)) p.2]
        simp only [iteratedDeriv_zero, iteratedDeriv_one, Function.comp_def, Pi.mul_apply,
          Pi.add_apply, Pi.pow_apply]
    · refine (((((hct 3).comp_continuousOn h0).mul (h1.pow 3)).add
        ((((continuousOn_const (c := (3 : ℝ)).mul ((hct 2).comp_continuousOn h0)).mul h1).mul
          h2))).add (((hct 1).comp_continuousOn h0).mul h3)).congr fun p hp ↦ ?_
      change iteratedDeriv 3 (Real.tanh ∘ w p.1) p.2 = _
      rw [iteratedDeriv_comp_three (Real.contDiff_tanh.of_le le_top)
        (hsob p.1 hp.1).2.2.1 p.2]
      simp only [iteratedDeriv_zero, iteratedDeriv_one, Function.comp_def, Pi.mul_apply,
        Pi.add_apply, Pi.pow_apply]
  · refine ((continuousOn_const (c := (1 + K) / Real.sqrt K).mul (hc k hk).2).add
        (continuousOn_const (c := if k = 0 then L_bar₀ else 0))).congr fun p hp ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [invSymmVarL_apply]
    · simp only [invSymmVarL_apply]
      rw [iteratedDeriv_fun_add ((contDiff_const.mul ((hsob p.1 hp.1).2.2.2.of_le
          (by exact_mod_cast (by omega : k ≤ 3)))).contDiffAt) contDiffAt_const,
        iteratedDeriv_const_mul_field, iteratedDeriv_const,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
      simp
  · have hF_id : (fun y ↦ eulerVelRhsWith wSrc α K t (Real.tanh (w t y))
        (deriv (fun u ↦ Real.tanh (w t u)) y)
        (deriv (fun u ↦ invSymmVarL K (z t u) + L_bar₀) y)) =
        fun y ↦ (1 - Real.tanh (w t y) ^ 2) * symmF wSrc α K t (w t) (z t) y := by
      ext y
      have hdv : deriv (fun u ↦ Real.tanh (w t u)) y =
        (1 - Real.tanh (w t y) ^ 2) * deriv (w t) y :=
        (((Real.one_sub_tanh_sq (w t y) ▸ Real.hasDerivAt_tanh (w t y)) :
          HasDerivAt Real.tanh (1 - Real.tanh (w t y) ^ 2) (w t y)).comp y
          ((hsob t ht).2.2.1.differentiable (by norm_num) y).hasDerivAt).deriv
      have hdL : deriv (fun u ↦ invSymmVarL K (z t u) + L_bar₀) y =
          ((1 + K) / Real.sqrt K) * deriv (z t) y := by
        rw [hL_deriv_eq]; simpa only [invSymmVarL_apply] using deriv_const_mul_field _ (v := z t)
      rw [hdv, hdL, symmF_apply]
      exact (one_sub_tanh_sq_mul_symmVelRhsWith_bridge hK₀.le hK₁.le (hw_bd t ht y)).symm
    have hG_id : (fun y ↦ eulerLogRhoRhsWith wSrc α K t (Real.tanh (w t y))
        (deriv (fun u ↦ Real.tanh (w t u)) y)
        (deriv (fun u ↦ invSymmVarL K (z t u) + L_bar₀) y)) =
        fun y ↦ ((1 + K) / Real.sqrt K) * symmG wSrc α K t (w t) (z t) y := by
      ext y
      have hdv : deriv (fun u ↦ Real.tanh (w t u)) y =
        (1 - Real.tanh (w t y) ^ 2) * deriv (w t) y :=
        (((Real.one_sub_tanh_sq (w t y) ▸ Real.hasDerivAt_tanh (w t y)) :
          HasDerivAt Real.tanh (1 - Real.tanh (w t y) ^ 2) (w t y)).comp y
          ((hsob t ht).2.2.1.differentiable (by norm_num) y).hasDerivAt).deriv
      have hdL : deriv (fun u ↦ invSymmVarL K (z t u) + L_bar₀) y =
          ((1 + K) / Real.sqrt K) * deriv (z t) y := by
        rw [hL_deriv_eq]; simpa only [invSymmVarL_apply] using deriv_const_mul_field _ (v := z t)
      have := (Real.sqrt_pos.mpr hK₀).ne'; have : 1 + K ≠ 0 := by linarith
      have hs := sqrt_div_one_add_mul_eulerLogRhoRhsWith_bridge (wSrc := wSrc) (α := α) (t := t)
        (dw := deriv (w t) y) (dL := ((1 + K) / Real.sqrt K) * deriv (z t) y)
        hK₀.le hK₁.le (hw_bd t ht y)
      rw [show (Real.sqrt K / (1 + K)) * (((1 + K) / Real.sqrt K) * deriv (z t) y) =
          deriv (z t) y by field_simp] at hs
      rw [hdv, hdL, symmG_apply, ← hs]; field_simp
    have hL_time : HasDerivWithinAt
        (fun s ↦ iteratedDeriv k (fun y ↦ invSymmVarL K (z s y) + L_bar₀) x)
        (iteratedDeriv k (fun y ↦ eulerLogRhoRhsWith wSrc α K t (Real.tanh (w t y))
          (deriv (fun u ↦ Real.tanh (w t u)) y)
          (deriv (fun u ↦ invSymmVarL K (z t u) + L_bar₀) y)) x) S t := by
      rw [hG_id, iteratedDeriv_const_mul_field]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [iteratedDeriv_zero, invSymmVarL_apply]
        exact (((hd 0 (by norm_num) t ht x).2).const_mul _).add_const L_bar₀
      · refine (((hd k hk t ht x).2).const_mul ((1 + K) / Real.sqrt K)).congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ ?_) ?_
        · simp only [invSymmVarL_apply]
          rw [iteratedDeriv_fun_add ((contDiff_const.mul ((hsob s hs).2.2.2.of_le
              (by exact_mod_cast (by omega : k ≤ 3)))).contDiffAt) contDiffAt_const,
            iteratedDeriv_const_mul_field, iteratedDeriv_const,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), add_zero]
        · simp only [invSymmVarL_apply]
          rw [iteratedDeriv_fun_add ((contDiff_const.mul ((hsob t ht).2.2.2.of_le
              (by exact_mod_cast (by omega : k ≤ 3)))).contDiffAt) contDiffAt_const,
            iteratedDeriv_const_mul_field, iteratedDeriv_const,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), add_zero]
    refine ⟨?_, hL_time⟩
    rw [hF_id]
    rcases Nat.le_succ_iff.mp hk with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp only [iteratedDeriv_zero]
        exact ((Real.one_sub_tanh_sq (w t x) ▸ Real.hasDerivAt_tanh (w t x)) :
          HasDerivAt Real.tanh (1 - Real.tanh (w t x) ^ 2) (w t x)).comp_hasDerivWithinAt t
          (hd 0 (by norm_num) t ht x).1
      · have heq_s : EqOn (fun s ↦ iteratedDeriv 1 (fun y ↦ Real.tanh (w s y)) x)
            (fun s ↦ (1 - Real.tanh (w s x) ^ 2) * iteratedDeriv 1 (w s) x) S := fun s hs ↦ by
          change iteratedDeriv 1 (Real.tanh ∘ w s) x =
            (1 - Real.tanh (w s x) ^ 2) * iteratedDeriv 1 (w s) x
          rw [iteratedDeriv_comp_one (Real.contDiff_tanh.of_le le_top)
            ((hsob s hs).2.2.1.of_le (by norm_num)) x, (hasDerivAt_tanh_higher (w s x)).1,
            iteratedDeriv_one]
        have hd0 := (hd 0 (by norm_num) t ht x).1
        have hd1 := (hd 1 (by norm_num) t ht x).1
        simp only [iteratedDeriv_zero] at hd0
        have ht_d : HasDerivAt Real.tanh (1 - Real.tanh (w t x) ^ 2) (w t x) :=
          Real.one_sub_tanh_sq (w t x) ▸ Real.hasDerivAt_tanh (w t x)
        have hprod := (((ht_d.comp_hasDerivWithinAt t hd0).pow 2).const_sub 1).mul hd1
        have hF_sp : iteratedDeriv 1 (fun y ↦ (1 - Real.tanh (w t y) ^ 2) *
            symmF wSrc α K t (w t) (z t) y) x =
            (-2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2) * deriv (w t) x) *
              symmF wSrc α K t (w t) (z t) x +
            (1 - Real.tanh (w t x) ^ 2) * iteratedDeriv 1 (symmF wSrc α K t (w t) (z t)) x := by
          have h1 : ContDiff ℝ 1 (fun y ↦ 1 - Real.tanh (w t y) ^ 2) :=
            contDiff_const.sub ((Real.contDiff_tanh.comp
              ((hsob t ht).2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).pow 2)
          have h2 : ContDiff ℝ 1 (symmF wSrc α K t (w t) (z t)) :=
            contDiff_symmF 1 wSrc α hK₁ t ((hsob t ht).2.2.1.of_le (by norm_num))
              ((hsob t ht).2.2.2.of_le (by norm_num))
          rw [iteratedDeriv_fun_mul h1.contDiffAt h2.contDiffAt, Finset.sum_range_succ,
            Finset.sum_range_one]
          have hd_y : iteratedDeriv 1 (fun y ↦ 1 - Real.tanh (w t y) ^ 2) x =
              -2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2) * deriv (w t) x := by
            rw [iteratedDeriv_one]
            exact ((((ht_d.comp x
              ((hsob t ht).2.2.1.differentiable (by norm_num) x).hasDerivAt).pow 2).const_sub
                1).deriv).trans (by dsimp only [Function.comp_def, Pi.pow_apply]; ring)
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
            iteratedDeriv_zero, Nat.sub_zero, Nat.sub_self, hd_y]
          ring
        rw [hF_sp]
        refine (hprod.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn heq_s)
          (heq_s ht)).congr_deriv ?_
        rw [iteratedDeriv_one]; dsimp only [Function.comp_def, Pi.pow_apply]; ring
    · have heq_s : EqOn (fun s ↦ iteratedDeriv 2 (fun y ↦ Real.tanh (w s y)) x)
          (fun s ↦ (-2 * Real.tanh (w s x) * (1 - Real.tanh (w s x) ^ 2)) *
            iteratedDeriv 1 (w s) x ^ 2 +
            (1 - Real.tanh (w s x) ^ 2) * iteratedDeriv 2 (w s) x) S := fun s hs ↦ by
        change iteratedDeriv 2 (Real.tanh ∘ w s) x = _
        rw [iteratedDeriv_comp_two (Real.contDiff_tanh.of_le le_top)
          ((hsob s hs).2.2.1.of_le (by norm_num)) x, (hasDerivAt_tanh_higher (w s x)).1,
          (hasDerivAt_tanh_higher (w s x)).2.1]
        dsimp only; rw [iteratedDeriv_one]
      have hd0 := (hd 0 (by norm_num) t ht x).1
      have hd1 := (hd 1 (by norm_num) t ht x).1
      have hd2 := (hd 2 (by norm_num) t ht x).1
      simp only [iteratedDeriv_zero] at hd0
      have ht_d : HasDerivAt Real.tanh (1 - Real.tanh (w t x) ^ 2) (w t x) :=
        Real.one_sub_tanh_sq (w t x) ▸ Real.hasDerivAt_tanh (w t x)
      have h_coeff : HasDerivWithinAt (fun s ↦ -2 * Real.tanh (w s x) * (1 - Real.tanh (w s x) ^ 2))
          ((-2 * (1 - Real.tanh (w t x) ^ 2) ^ 2 +
            4 * Real.tanh (w t x) ^ 2 * (1 - Real.tanh (w t x) ^ 2)) *
            symmF wSrc α K t (w t) (z t) x) S t := by
        refine ((((ht_d.comp_hasDerivWithinAt t hd0).const_mul (-2 : ℝ)).mul
          (((ht_d.comp_hasDerivWithinAt t hd0).pow 2).const_sub 1))).congr_deriv ?_
        dsimp only [Function.comp_def, Pi.pow_apply]; ring
      have hprod := ((h_coeff.mul (hd1.pow 2)).add
        ((((ht_d.comp_hasDerivWithinAt t hd0).pow 2).const_sub 1).mul hd2))
      have hF_sp : iteratedDeriv 2 (fun y ↦ (1 - Real.tanh (w t y) ^ 2) *
          symmF wSrc α K t (w t) (z t) y) x =
          ((-2 * (1 - Real.tanh (w t x) ^ 2) ^ 2 +
              4 * Real.tanh (w t x) ^ 2 * (1 - Real.tanh (w t x) ^ 2)) * deriv (w t) x ^ 2 +
            (-2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2)) * iteratedDeriv 2 (w t) x) *
            symmF wSrc α K t (w t) (z t) x +
          2 * (-2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2) * deriv (w t) x) *
            iteratedDeriv 1 (symmF wSrc α K t (w t) (z t)) x +
          (1 - Real.tanh (w t x) ^ 2) * iteratedDeriv 2 (symmF wSrc α K t (w t) (z t)) x := by
        have h1 : ContDiff ℝ 2 (fun y ↦ 1 - Real.tanh (w t y) ^ 2) :=
          contDiff_const.sub
            ((Real.contDiff_tanh.comp ((hsob t ht).2.2.1.of_le
              (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).pow 2)
        have h2 : ContDiff ℝ 2 (symmF wSrc α K t (w t) (z t)) :=
          contDiff_symmF 2 wSrc α hK₁ t (hsob t ht).2.2.1 (hsob t ht).2.2.2
        rw [iteratedDeriv_fun_mul h1.contDiffAt h2.contDiffAt, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have hd1_y : iteratedDeriv 1 (fun y ↦ 1 - Real.tanh (w t y) ^ 2) x =
            -2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2) * deriv (w t) x := by
          rw [iteratedDeriv_one]
          exact ((((ht_d.comp x
            ((hsob t ht).2.2.1.differentiable (by norm_num) x).hasDerivAt).pow 2).const_sub
              1).deriv).trans (by dsimp only [Function.comp_def, Pi.pow_apply]; ring)
        have hd2_y : iteratedDeriv 2 (fun y ↦ 1 - Real.tanh (w t y) ^ 2) x =
            (-2 * (1 - Real.tanh (w t x) ^ 2) ^ 2 +
              4 * Real.tanh (w t x) ^ 2 * (1 - Real.tanh (w t x) ^ 2)) * deriv (w t) x ^ 2 +
            (-2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2)) * iteratedDeriv 2 (w t) x := by
          have heq_f : (fun y ↦ 1 - Real.tanh (w t y) ^ 2) = (fun u ↦ 1 - Real.tanh u ^ 2) ∘ w t :=
            rfl
          have hg_cd : ContDiff ℝ 2 (fun u ↦ 1 - Real.tanh u ^ 2) :=
            contDiff_const.sub (Real.contDiff_tanh.pow 2)
          rw [heq_f, iteratedDeriv_comp_two hg_cd ((hsob t ht).2.2.1.of_le (by norm_num)) x]
          have hg1 : deriv (fun u ↦ 1 - Real.tanh u ^ 2) (w t x) =
              -2 * Real.tanh (w t x) * (1 - Real.tanh (w t x) ^ 2) :=
            (((ht_d.pow 2).const_sub 1).deriv).trans (by ring)
          have hg2 : iteratedDeriv 2 (fun u ↦ 1 - Real.tanh u ^ 2) (w t x) =
              -2 * (1 - Real.tanh (w t x) ^ 2) ^ 2 +
              4 * Real.tanh (w t x) ^ 2 * (1 - Real.tanh (w t x) ^ 2) := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            have hdg : deriv (fun u ↦ 1 - Real.tanh u ^ 2) =
                fun u ↦ -2 * Real.tanh u * (1 - Real.tanh u ^ 2) := funext fun u ↦
              (((((Real.one_sub_tanh_sq u ▸ Real.hasDerivAt_tanh u) :
                HasDerivAt Real.tanh (1 -
                  Real.tanh u ^ 2) u).pow 2).const_sub 1).deriv).trans (by ring)
            rw [hdg]
            exact (((ht_d.const_mul (-2 : ℝ)).mul ((ht_d.pow 2).const_sub 1)).deriv).trans
              (by dsimp only [Function.comp_def, Pi.pow_apply]; ring)
          rw [hg1, hg2]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          iteratedDeriv_zero, Nat.sub_zero, Nat.sub_self, hd1_y, hd2_y]
        have hc21 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
        rw [hc21]; ring
      rw [hF_sp]
      refine (hprod.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn heq_s)
        (heq_s ht)).congr_deriv ?_
      dsimp only [Function.comp_def, Pi.pow_apply]; rw [iteratedDeriv_one]; ring

/-- Backward $H^2$ and mean control: if `(w, z)` is $2\pi$-periodic $C^2$ with
`symmH2Sq w z ≤ δ²` (`0 < δ ≤ 1`), then `v = tanh w` and `L = ((1 + K)/√K) z + L̄₀` satisfy
`|v̄| ≤ 3δ`, `‖(v, L)‖_{(2)} ≤ (8 + 2(1 + K)/√K)δ`, and their sum is at most
`(11 + 2(1 + K)/√K)δ`. -/
theorem perturbationH2Norm_and_mean_le_of_symmH2Sq {K : ℝ} (hK₀ : 0 < K)
    {w z : ℝ → ℝ} (hw_per : Function.Periodic w (2 * Real.pi)) (hw_cd : ContDiff ℝ 2 w)
    (hz_cd : ContDiff ℝ 2 z) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh2 : symmH2Sq w z ≤ δ ^ 2) (L_bar₀ : ℝ) :
    let v := fun x ↦ Real.tanh (w x)
    let L := fun x ↦ invSymmVarL K (z x) + L_bar₀
    |periodicMean2Pi v| + perturbationH2Norm v L ≤ (11 + 2 * ((1 + K) / Real.sqrt K)) * δ ∧
      |periodicMean2Pi v| ≤ 3 * δ ∧
      perturbationH2Norm v L ≤ (8 + 2 * ((1 + K) / Real.sqrt K)) * δ := by
  intro v L
  have hrt_h2 : ∀ k ≤ 2, periodicL2Norm (iteratedDeriv k w) ≤ δ ∧
      periodicL2Norm (iteratedDeriv k z) ≤ δ := fun k hk ↦ by
    have h := periodicL2Norm_iteratedDeriv_le_sqrt_symmH2Sq (w := w) (z := z) hk
    have hrt : Real.sqrt (symmH2Sq w z) ≤ δ :=
      (Real.sqrt_le_sqrt hh2).trans_eq (Real.sqrt_sq hδ.le)
    exact ⟨h.1.trans hrt, h.2.trans hrt⟩
  have hw_inf : ∀ x, |w x| ≤ 3 * δ := fun x ↦
    (abs_le_three_sqrt_symmH2Sq (z := z) hw_per (hw_cd.of_le (by norm_num)) x).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh2) (by norm_num)).trans_eq
        (by rw [Real.sqrt_sq hδ.le]))
  have hdw_inf : ∀ x, |deriv w x| ≤ 3 := fun x ↦
    (abs_deriv_le_three_sqrt_symmH2Sq (z := z) hw_per hw_cd x).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh2) (by norm_num)).trans
        (by rw [Real.sqrt_sq hδ.le]; linarith))
  have hmean : |periodicMean2Pi v| ≤ 3 * δ := by
    rw [periodicMean2Pi_apply, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hi := (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
        ((Real.continuous_tanh.comp hw_cd.continuous).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun x _ ↦
        (abs_tanh_le_abs (w x)).trans (hw_inf x))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hdv_eq : deriv v = fun x ↦ (1 - Real.tanh (w x) ^ 2) * deriv w x := funext fun x ↦
    (((Real.one_sub_tanh_sq (w x) ▸ Real.hasDerivAt_tanh (w x)) :
      HasDerivAt Real.tanh (1 - Real.tanh (w x) ^ 2) (w x)).comp x
      (hw_cd.differentiable (by norm_num) x).hasDerivAt).deriv
  have hdv_l2 : periodicL2Norm (deriv v) ≤ δ := by
    rw [hdv_eq]
    have h1 : ∀ x, |1 - Real.tanh (w x) ^ 2| ≤ 1 := fun x ↦ by
      have ht := abs_lt.mp (abs_tanh_lt_one (w x))
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Real.tanh (w x))],
        by nlinarith [sq_nonneg (Real.tanh (w x))]⟩
    exact (periodicL2Norm_mul_le_left zero_le_one
      (continuous_const.sub ((Real.continuous_tanh.comp hw_cd.continuous).pow 2))
      (hw_cd.continuous_deriv (by norm_num)) h1).trans
      (by simpa [iteratedDeriv_one] using (hrt_h2 1 (by norm_num)).1)
  have hddv_eq : deriv (deriv v) = fun x ↦
      (-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)) * deriv w x ^ 2 +
        (1 - Real.tanh (w x) ^ 2) * iteratedDeriv 2 w x := by
    ext x
    change deriv (deriv (Real.tanh ∘ w)) x = _
    have hcomp := iteratedDeriv_comp_two (Real.contDiff_tanh.of_le le_top) hw_cd x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hcomp
    rw [hcomp, (hasDerivAt_tanh_higher (w x)).1, (hasDerivAt_tanh_higher (w x)).2.1]
  have hddv_l2 : periodicL2Norm (deriv (deriv v)) ≤ 7 * δ := by
    rw [hddv_eq]
    have hpt : ∀ x, |(-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)) * deriv w x ^ 2 +
        (1 - Real.tanh (w x) ^ 2) * iteratedDeriv 2 w x| ≤
        6 * |deriv w x| + |iteratedDeriv 2 w x| := fun x ↦ by
      have ht := abs_lt.mp (abs_tanh_lt_one (w x))
      have h1mt : |1 - Real.tanh (w x) ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (Real.tanh (w x))],
          by nlinarith [sq_nonneg (Real.tanh (w x))]⟩
      have hc : |-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)| ≤ 2 := by
        rw [abs_mul (-2 * Real.tanh (w x)), abs_mul (-2), abs_neg, abs_of_pos (by norm_num)]
        nlinarith [abs_lt.mpr ht, h1mt, abs_nonneg (Real.tanh (w x)),
          abs_nonneg (1 - Real.tanh (w x) ^ 2)]
      have hm1 : |-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)| * |deriv w x| ^ 2 ≤
          2 * (3 * |deriv w x|) := by
        have := hdw_inf x
        have : |deriv w x| ^ 2 ≤ 3 * |deriv w x| := by nlinarith [abs_nonneg (deriv w x)]
        exact mul_le_mul hc this (sq_nonneg _) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right h1mt (abs_nonneg (iteratedDeriv 2 w x))
      have htri : |(-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)) * deriv w x ^ 2 +
          (1 - Real.tanh (w x) ^ 2) * iteratedDeriv 2 w x| ≤
          |-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)| * |deriv w x| ^ 2 +
          |1 - Real.tanh (w x) ^ 2| * |iteratedDeriv 2 w x| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_pow]
        · rw [abs_mul]
      linarith [htri, hm1, hm2]
    have hdw_c := hw_cd.continuous_deriv (by norm_num)
    have hddw_c : Continuous (deriv (deriv w)) := by
      have : deriv (deriv w) = iteratedDeriv 2 w := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [this]; exact hw_cd.continuous_iteratedDeriv' 2
    have hn := periodicL2Norm_le_of_abs_le
      (f := fun x ↦ (-2 * Real.tanh (w x) * (1 - Real.tanh (w x) ^ 2)) * deriv w x ^ 2 +
        (1 - Real.tanh (w x) ^ 2) * iteratedDeriv 2 w x)
      (g := fun x ↦ 6 * |deriv w x| + |iteratedDeriv 2 w x|)
      ((((continuous_const.mul (Real.continuous_tanh.comp hw_cd.continuous)).mul
          (continuous_const.sub ((Real.continuous_tanh.comp hw_cd.continuous).pow 2))).mul
          (hdw_c.pow 2)).add
        ((continuous_const.sub ((Real.continuous_tanh.comp hw_cd.continuous).pow 2)).mul
          (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hddw_c)))
      ((continuous_const.mul hdw_c.abs).add
        (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hddw_c.abs)) hpt
    have htri := periodicL2Norm_add_le (f := fun x ↦ 6 * |deriv w x|)
      (g := fun x ↦ |iteratedDeriv 2 w x|) (continuous_const.mul hdw_c.abs)
      (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hddw_c.abs)
    rw [periodicL2Norm_const_mul, abs_of_pos (by norm_num), periodicL2Norm_abs,
      periodicL2Norm_abs] at htri
    have h1 := (hrt_h2 1 (by norm_num)).1; rw [iteratedDeriv_one] at h1
    have h2 := (hrt_h2 2 (by norm_num)).1
    linarith
  set κ : ℝ := (1 + K) / Real.sqrt K
  have hκ_pos : 0 < κ := by positivity
  have hdL_eq : deriv L = fun x ↦ κ * deriv z x := by
    ext x; dsimp [L, κ]; simp only [invSymmVarL_apply]
    exact ((hz_cd.differentiable (by norm_num) x).hasDerivAt.const_mul _ |>.add_const _).deriv
  have hddL_eq : deriv (deriv L) = fun x ↦ κ * iteratedDeriv 2 z x := by
    ext x; rw [hdL_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have hz' : ContDiff ℝ ((1 : ℕ∞) + 1) z := hz_cd
    exact (((contDiff_succ_iff_deriv.mp
      hz').2.2.differentiable (by norm_num) x).hasDerivAt.const_mul _).deriv
  have hdL_l2 : periodicL2Norm (deriv L) ≤ κ * δ := by
    rw [hdL_eq, periodicL2Norm_const_mul, abs_of_pos hκ_pos]
    have h1 := (hrt_h2 1 (by norm_num)).2; rw [iteratedDeriv_one] at h1
    exact mul_le_mul_of_nonneg_left h1 hκ_pos.le
  have hddL_l2 : periodicL2Norm (deriv (deriv L)) ≤ κ * δ := by
    rw [hddL_eq, periodicL2Norm_const_mul, abs_of_pos hκ_pos]
    exact mul_le_mul_of_nonneg_left (hrt_h2 2 (by norm_num)).2 hκ_pos.le
  rw [perturbationH2Norm_apply]
  refine ⟨by linarith, hmean, by linarith⟩

/-! ### 3. Periodic `H⁵` Closure Under Initial Symmetrization -/

/-- Subtracting the mean and rescaling by `√K / (1 + K)` preserves `IsPeriodicSobolev 5`. -/
theorem isPeriodicSobolev_symmVarZ_sub_mean {K : ℝ} {L₀ : ℝ → ℝ}
    (hL₀ : IsPeriodicSobolev 5 L₀) :
    IsPeriodicSobolev 5 (fun x ↦ symmVarZ K (L₀ x - periodicMean2Pi L₀)) := by
  rcases (isPeriodicSobolev_iff 5 L₀).mp hL₀ with ⟨hLc, hLp, hLs⟩
  set c : ℝ := Real.sqrt K / (1 + K)
  set μ : ℝ := periodicMean2Pi L₀
  rw [isPeriodicSobolev_iff]
  refine ⟨by simp only [symmVarZ_apply]; exact continuous_const.mul (hLc.sub continuous_const),
    fun x ↦ by simp only [symmVarZ_apply, hLp x], ?_⟩
  have hcoeff : ∀ n : ℕ, n ≠ 0 →
      trigCoeff (fun x ↦ symmVarZ K (L₀ x - μ)) n = c * trigCoeff L₀ n := fun n hn ↦ by
    rw [trigCoeff_apply, trigCoeff_apply]
    have hsplit : (fun x ↦ symmVarZ K (L₀ x - μ) * trigMode n x) =
        fun x ↦ c * (L₀ x * trigMode n x) -
          (c * μ * Real.sqrt (2 * Real.pi)) * (trigMode 0 x * trigMode n x) := funext fun x ↦ by
      rw [symmVarZ_apply, trigMode_zero]
      have hrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      dsimp only [c]; field_simp [hrt]
    have hi1 : IntervalIntegrable (fun x ↦ c * (L₀ x * trigMode n x)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hLc.mul (contDiff_trigMode n).continuous)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ (c * μ * Real.sqrt (2 * Real.pi)) * (trigMode 0 x * trigMode n x))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        ((contDiff_trigMode 0).continuous.mul (contDiff_trigMode n).continuous)).intervalIntegrable
        _ _
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_trigMode_mul_trigMode 0 n]
    simp only [hn.symm, ↓reduceIte, mul_zero, sub_zero]
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr (hLs.mul_left (c ^ 2))).congr fun k ↦ ?_
  rw [hcoeff (k + 1) (Nat.succ_ne_zero k)]; ring

/-- Composing a `2π`-periodic `H⁵` function satisfying `|v₀| ≤ 1 / 2` with `Real.artanh` preserves
`IsPeriodicSobolev 5` (proved by uniform `H⁵` Moser bounds along Fourier projections and
coordinatewise passage to the limit). -/
theorem isPeriodicSobolev_artanh_comp {v₀ : ℝ → ℝ}
    (hv₀ : IsPeriodicSobolev 5 v₀) (hv_half : ∀ x, |v₀ x| ≤ 1 / 2) :
    IsPeriodicSobolev 5 (fun x ↦ Real.artanh (v₀ x)) := by
  rcases (isPeriodicSobolev_iff 5 v₀).mp hv₀ with ⟨hv_c, hv_p, _⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun y ↦ φ y * Real.artanh y
  have hg_eq : ∀ y : ℝ, |y| ≤ 3 / 4 → g y = Real.artanh y := fun y hy ↦ by
    have h1 : φ y = 1 :=
      φ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, φ] using hy)
    simp only [g, h1, one_mul]
  have hg_zero : ∀ y : ℝ, 7 / 8 ≤ |y| → g y = 0 := fun y hy ↦ by
    have h0 : φ y = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq, φ] using hy)
    simp only [g, h0, zero_mul]
  have hg_cd : ContDiff ℝ 5 g := by
    rw [contDiff_iff_contDiffAt]; intro y
    rcases lt_or_ge |y| (15 / 16) with hy | hy
    · have hmem : Ioo (-1 : ℝ) 1 ∈ nhds y :=
        Ioo_mem_nhds (by linarith [(abs_lt.mp hy).1]) (by linarith [(abs_lt.mp hy).2])
      have hlog : ContDiffAt ℝ 5 (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) y := by
        have h1 : 1 + y ≠ 0 := by linarith [(abs_lt.mp hy).1]
        have h2 : 1 - y ≠ 0 := by linarith [(abs_lt.mp hy).2]
        have hdiv : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1 h2
        exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hdiv).comp y
          ((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h2))
      have hev : Real.artanh =ᶠ[nhds y] fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) :=
        Filter.eventually_of_mem hmem fun x hx ↦ Real.artanh_eq_half_log (Ioo_subset_Icc_self hx)
      exact (φ.contDiff.contDiffAt (n := 5)).mul (hlog.congr_of_eventuallyEq hev)
    · have hev : g =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : y - 1 / 16 < y)
          (by linarith : y < y + 1 / 16)] with z hz
        apply hg_zero
        have h1 : |y| - |z - y| ≤ |z| := by
          have := abs_add_le z (y - z); rw [add_sub_cancel, abs_sub_comm] at this; linarith
        have h2 : |z - y| < 1 / 16 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ 5, ∀ y : ℝ, |iteratedDeriv r g y| ≤ B := by
    have hbd : ∀ r : Fin 6, ∃ Br : ℝ, 0 ≤ Br ∧ ∀ y : ℝ, |iteratedDeriv r.1 g y| ≤ Br := fun r ↦ by
      have hc : Continuous (iteratedDeriv r.1 g) :=
        hg_cd.continuous_iteratedDeriv r.1 (by exact_mod_cast Nat.le_of_lt_succ r.2)
      obtain ⟨c, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn
        (s := Icc (-1 : ℝ) 1) (nonempty_Icc.mpr (by norm_num)) hc.abs.continuousOn
      refine ⟨|iteratedDeriv r.1 g c|, abs_nonneg _, fun y ↦ ?_⟩
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · exact hc_max hy
      · have hy_gt : 1 < |y| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : g =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : y - 1 / 16 < y)
            (by linarith : y < y + 1 / 16)] with z hz
          apply hg_zero
          have h1 : |y| - |z - y| ≤ |z| := by
            have := abs_add_le z (y - z); rw [add_sub_cancel, abs_sub_comm] at this; linarith
          have h2 : |z - y| < 1 / 16 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
          linarith
        rw [hev.iteratedDeriv_eq r.1, iteratedDeriv_fun_const_zero, abs_zero]
        exact abs_nonneg _
    choose Br hBr_nn hBr using hbd
    refine ⟨∑ r : Fin 6, Br r, Finset.sum_nonneg fun r _ ↦ hBr_nn r, fun r hr y ↦ ?_⟩
    exact (hBr ⟨r, Nat.lt_succ_of_le hr⟩ y).trans
      (Finset.single_le_sum (f := Br) (fun j _ ↦ hBr_nn j) (Finset.mem_univ _))
  obtain ⟨B, hB_nn, hB_bd⟩ := hB_ex
  have hE5_nn : 0 ≤ periodicHmSq 5 v₀ := by
    rw [periodicHmSq_apply]
    exact tsum_nonneg fun n ↦
      mul_nonneg (by rw [periodicSobolevWeight_apply]; positivity) (sq_nonneg _)
  set M₂ : ℝ := Real.sqrt (3 * periodicHmSq 5 v₀)
  have hM₂_nn : 0 ≤ M₂ := Real.sqrt_nonneg _
  set M_bd : ℝ := 2 * Real.pi * B ^ 2 +
    (622 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt (periodicHmSq 5 v₀))) ^ 2
  have hproj_hm5 : ∀ N : ℕ, periodicHmSq 5 (g ∘ trigProj N v₀) ≤ M_bd := fun N ↦ by
    set u : ℝ → ℝ := trigProj N v₀
    have hu_per : Function.Periodic u (2 * Real.pi) := periodic_trigProj N v₀
    have hu_cd : ContDiff ℝ 5 u := (contDiff_trigProj N v₀).of_le le_top
    have hgu_per : Function.Periodic (g ∘ u) (2 * Real.pi) := fun x ↦ by
      simp only [Function.comp_apply, hu_per x]
    have hgu_cd : ContDiff ℝ 5 (g ∘ u) := hg_cd.comp hu_cd
    have hu_h5 : periodicHmSq 5 u ≤ periodicHmSq 5 v₀ := periodicHmSq_trigProj_le 5 N hv₀
    have hu_h2 : ∀ k ≤ 2, periodicL2Sq (iteratedDeriv k u) ≤ M₂ ^ 2 := fun k hk ↦ by
      have hsymm := symmH2Sq_le_three_mul_symmH5Sq (z := fun _ : ℝ ↦ (0 : ℝ))
        hu_per (fun _ ↦ rfl) hu_cd contDiff_const
      have h0 : periodicHmSq 5 (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
        rw [periodicHmSq_eq_of_contDiff 5 (fun _ ↦ rfl) contDiff_const]
        simp [iteratedDeriv_fun_const_zero]
      rw [symmH5Sq_apply, h0, add_zero] at hsymm
      have hle_sum : periodicL2Sq (iteratedDeriv k u) ≤ symmH2Sq u (fun _ ↦ 0) := by
        rw [symmH2Sq_apply]
        have hk_mem : k ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
        exact (le_add_of_nonneg_right (periodicL2Sq_nonneg _)).trans
          (Finset.single_le_sum (f := fun j ↦ periodicL2Sq (iteratedDeriv j u) +
              periodicL2Sq (iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ))))
            (fun j _ ↦ add_nonneg (periodicL2Sq_nonneg _) (periodicL2Sq_nonneg _)) hk_mem)
      calc periodicL2Sq (iteratedDeriv k u) ≤ 3 * periodicHmSq 5 u := hle_sum.trans hsymm
        _ ≤ 3 * periodicHmSq 5 v₀ := by linarith
        _ = M₂ ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hcomp5 := iteratedDeriv_five_comp_bound hB_nn hM₂_nn hg_cd hB_bd hu_per hu_cd hu_h2
    have hcomp5' : periodicL2Norm (iteratedDeriv 5 (g ∘ u)) ≤
        622 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt (periodicHmSq 5 v₀)) :=
      hcomp5.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.sqrt_le_sqrt hu_h5) 1) (by positivity))
    have hsq5 : (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 5 (g ∘ u) x ^ 2) ≤
        (622 * B * (1 + M₂) ^ 5 * (1 + Real.sqrt (periodicHmSq 5 v₀))) ^ 2 := by
      have hsq := pow_le_pow_left₀ (periodicL2Norm_nonneg _) hcomp5' 2
      rwa [sq_periodicL2Norm, periodicL2Sq_apply] at hsq
    have hsq0 : (∫ x in (0 : ℝ)..(2 * Real.pi), (g ∘ u) x ^ 2) ≤ 2 * Real.pi * B ^ 2 := by
      refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hgu_cd.continuous.pow 2).intervalIntegrable _ _)
        ((continuous_const (y := B ^ 2)).intervalIntegrable _ _) fun x _ ↦ ?_).trans_eq ?_
      · have hb0 := hB_bd 0 (by norm_num) (u x)
        rw [iteratedDeriv_zero] at hb0
        have := pow_le_pow_left₀ (abs_nonneg _) hb0 2
        simpa [sq_abs] using this
      · simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [periodicHmSq_eq_of_contDiff 5 hgu_per hgu_cd]
    dsimp only [M_bd]; linarith
  have hcomp_eq : (fun x ↦ Real.artanh (v₀ x)) = g ∘ v₀ := funext fun x ↦
    (hg_eq (v₀ x) ((hv_half x).trans (by norm_num))).symm
  rw [hcomp_eq, isPeriodicSobolev_iff]
  refine ⟨hg_cd.continuous.comp hv_c, fun x ↦ by simp only [Function.comp_apply, hv_p x], ?_⟩
  have hcoeff_tendsto : ∀ m : ℕ,
      Tendsto (fun N : ℕ ↦ trigCoeff (g ∘ trigProj N v₀) m) atTop
        (nhds (trigCoeff (g ∘ v₀) m)) := by
    intro m
    rw [Metric.tendsto_atTop]; intro ε hε
    have hgu_uc : UniformContinuousOn g (Icc (-1 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cd.continuous.continuousOn
    have hden : 0 < 2 * Real.pi * (1 / Real.sqrt Real.pi + 1) := by positivity
    obtain ⟨η, hη_pos, hη_bd⟩ := Metric.uniformContinuousOn_iff.mp hgu_uc
      (ε / (2 * Real.pi * (1 / Real.sqrt Real.pi + 1))) (div_pos hε hden)
    obtain ⟨N₀, hN₀⟩ := uniform_iteratedDeriv_trigProj_of_isPeriodicSobolev_five hv₀
      (k := 0) (by norm_num) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hη_pos)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, trigCoeff_apply, trigCoeff_apply]
    have hi1 : IntervalIntegrable (fun x ↦ (g ∘ trigProj N v₀) x * trigMode m x)
        volume 0 (2 * Real.pi) :=
      ((hg_cd.continuous.comp (contDiff_trigProj N v₀).continuous).mul
        (contDiff_trigMode m).continuous).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun x ↦ (g ∘ v₀) x * trigMode m x) volume 0 (2 * Real.pi) :=
      ((hg_cd.continuous.comp hv_c).mul
        (contDiff_trigMode m).continuous).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hpt : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
        |(g ∘ trigProj N v₀) x * trigMode m x - (g ∘ v₀) x * trigMode m x| ≤
          (ε / (2 * Real.pi * (1 / Real.sqrt Real.pi + 1))) * (1 / Real.sqrt Real.pi) := by
      intro x _
      rw [← sub_mul, abs_mul]
      have hdiff : |trigProj N v₀ x - v₀ x| < min (1 / 2) η := by
        simpa only [iteratedDeriv_zero] using hN₀ N hN x
      have hu_mem : trigProj N v₀ x ∈ Icc (-1 : ℝ) 1 := by
        have h1 : |trigProj N v₀ x - v₀ x| < 1 / 2 := hdiff.trans_le (min_le_left _ _)
        have h2 := hv_half x
        exact ⟨by linarith [(abs_lt.mp h1).1, (abs_le.mp h2).1],
          by linarith [(abs_lt.mp h1).2, (abs_le.mp h2).2]⟩
      have hv_mem : v₀ x ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [(abs_le.mp (hv_half x)).1], by linarith [(abs_le.mp (hv_half x)).2]⟩
      have hg_diff : |g (trigProj N v₀ x) - g (v₀ x)| <
          ε / (2 * Real.pi * (1 / Real.sqrt Real.pi + 1)) := by
        simpa only [Real.dist_eq] using hη_bd (trigProj N v₀ x) hu_mem (v₀ x) hv_mem
          (by rw [Real.dist_eq]; exact hdiff.trans_le (min_le_right _ _))
      have hmode : |trigMode m x| ≤ 1 / Real.sqrt Real.pi := by
        rw [trigMode_apply]; split_ifs
        · rw [abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr Real.pi_pos)
            (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      exact mul_le_mul hg_diff.le hmode (abs_nonneg _) (by positivity)
    refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi1.sub hi2).abs
        (continuous_const.intervalIntegrable _ _) hpt)).trans_lt ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlt1 : 1 / Real.sqrt Real.pi < 1 / Real.sqrt Real.pi + 1 := by linarith
    have h1 : 2 * Real.pi * ((ε / (2 * Real.pi * (1 / Real.sqrt Real.pi + 1))) *
        (1 / Real.sqrt Real.pi)) <
        2 * Real.pi * ((ε / (2 * Real.pi * (1 / Real.sqrt Real.pi + 1))) *
        (1 / Real.sqrt Real.pi + 1)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt1 (div_pos hε hden)) Real.two_pi_pos
    exact h1.trans_eq (by field_simp [Real.two_pi_pos.ne', hden.ne'])
  refine summable_of_sum_range_le (c := M_bd)
    (fun n ↦ mul_nonneg (by rw [periodicSobolevWeight_apply]; positivity) (sq_nonneg _))
    fun K ↦ ?_
  have ht_sum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range K,
      periodicSobolevWeight 5 m * trigCoeff (g ∘ trigProj N v₀) m ^ 2) atTop
      (nhds (∑ m ∈ Finset.range K, periodicSobolevWeight 5 m * trigCoeff (g ∘ v₀) m ^ 2)) := by
    induction K with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (tendsto_const_nhds.mul ((hcoeff_tendsto k).pow 2))
  refine le_of_tendsto ht_sum (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsummN : Summable (fun m : ℕ ↦
      periodicSobolevWeight 5 m * trigCoeff (g ∘ trigProj N v₀) m ^ 2) :=
    (isPeriodicSobolev_iff 5 _).mp (isPeriodicSobolev_of_contDiff 5
      (fun x ↦ by simp only [Function.comp_apply, periodic_trigProj N v₀ x])
      (hg_cd.comp ((contDiff_trigProj N v₀).of_le le_top))) |>.2.2
  have hle : ∑ m ∈ Finset.range K,
      periodicSobolevWeight 5 m * trigCoeff (g ∘ trigProj N v₀) m ^ 2 ≤
      periodicHmSq 5 (g ∘ trigProj N v₀) := by
    rw [periodicHmSq_apply]
    exact hsummN.sum_le_tsum (Finset.range K)
      fun m _ ↦ mul_nonneg (by rw [periodicSobolevWeight_apply]; positivity) (sq_nonneg _)
  exact hle.trans (hproj_hm5 N)

end Papers.arxiv_2405_03431
