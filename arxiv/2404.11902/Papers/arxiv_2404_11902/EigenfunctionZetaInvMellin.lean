module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_11902.Eigenfunction

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_11902.ExplicitDeltaFormula

/-!
# Mellin Representation and Rapid Vertical Decay of $Z^{-1}F_\rho$

This module establishes the exact Mellin transform, rapid vertical polynomial decay, and vertical
Mellin inversion formula for $f(y) = Z^{-1}F_\rho(y) = \int_1^\infty \eta(ty) t^{\rho - 1}\,dt$
on every vertical line $\mathrm{Re}\,s = \sigma > \mathrm{Re}\,\rho$, used in the proofs of
Lemmas 3.2, 3.3, and 3.4 of Xian-Jin Li, *"On the spectrum of a differential operator on a
Hilbert–Pólya space"* (`arXiv:2404.11902`).

## Main declarations

* `mellinConvergent_liEta_of_gt`: `MellinConvergent liEta s` for `-2 < s.re`.
* `mellinConvergent_zetaInv_eigenfunctionF`: `MellinConvergent (zetaInv (eigenfunctionF ρ)) s`
  for `ρ.re < s.re` (when `ρ.re < 2`).
* `mellin_zetaInv_eigenfunctionF_eq`: exact Mellin transform
  `mellin (zetaInv (eigenfunctionF ρ)) s = mellin liEta s / (s - ρ)` for `ρ.re < s.re`.
* `hasDerivAt_zetaInv_eigenfunctionF`, `eulerHomogOp_zetaInv_eigenfunctionF`:
  the Euler differential relation $y f'(y) = -\rho f(y) - \eta(y)$ on $(0, \infty)$.
* `norm_pow_mul_norm_mellin_zetaInv_eigenfunctionF_le`: rapid vertical polynomial decay
  $\|\sigma + i y\|^n \cdot \|\widehat{f}(\sigma + i y)\| \le C$ for every $n \in \mathbb{N}$
  and every $\sigma > \mathrm{Re}\,\rho$.
* `verticalIntegrable_mellin_zetaInv_eigenfunctionF`: vertical integrability of
  `fun s ↦ mellin liEta s / (s - ρ)` along every vertical line $\mathrm{Re}\,s = \sigma >
  \mathrm{Re}\,\rho$.
* `zetaInv_eigenfunctionF_eq_mellinInv`: pointwise vertical Mellin inversion
  `zetaInv (eigenfunctionF ρ) y = mellinInv σ (fun s ↦ mellin liEta s / (s - ρ)) y`
  for every $\sigma > \mathrm{Re}\,\rho$ and $y > 0$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Kernel Bounds and Mellin Convergence for $\eta$ and its Euler Iterates -/

private lemma continuous_liEta_mellin : Continuous liEta := by
  rw [show liEta = _ from funext liEta_def]
  fun_prop

private lemma norm_liEta_le_inv_rpow_mellin (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖liEta y‖ ≤ C * y ^ (-(N : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay N 0
  refine ⟨max C₀ 1, by positivity, fun y hy ↦ ?_⟩
  have h := hC₀ y
  simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply, ← Real.rpow_natCast y N] at h
  rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
  exact h.trans (le_max_left C₀ 1)

private lemma norm_liEta_le_sq_mellin {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖liEta y‖ ≤ (8 * Real.pi * (Real.pi + 3 / 2)) * y ^ 2 := by
  rw [liEta_def, show Complex.exp (-Real.pi * (y : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; rfl,
    norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hy0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsub : ‖(Real.pi : ℂ) * (y : ℂ) ^ 2 - 3 / 2‖ ≤ Real.pi + 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hy0,
      show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [Real.pi_pos, show y ^ 2 ≤ 1 by nlinarith]
  have hexp : Real.exp (-Real.pi * y ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
  calc 8 * Real.pi * y ^ 2 * ‖(Real.pi : ℂ) * (y : ℂ) ^ 2 - 3 / 2‖ * Real.exp (-Real.pi * y ^ 2)
      ≤ 8 * Real.pi * y ^ 2 * (Real.pi + 3 / 2) * 1 := by gcongr
    _ = (8 * Real.pi * (Real.pi + 3 / 2)) * y ^ 2 := by ring

private lemma norm_poly_mul_gaussian_le_inv_rpow (P : Polynomial ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ‖P.eval (y : ℂ) * Complex.exp (-Real.pi * (y : ℂ) ^ 2)‖ ≤ C * y ^ (-(N : ℝ)) := by
  let gS : SchwartzMap ℝ ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ P.eval (x : ℂ)) gaussianSchwartz
  have hgS_app : ∀ x : ℝ, gS x = P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
    intro x
    have htp : Function.HasTemperateGrowth (fun t : ℝ ↦ P.eval (t : ℂ)) := by
      have hpoly : (fun t : ℝ ↦ P.eval (t : ℂ)) =
          fun t : ℝ ↦ ∑ i ∈ P.support, P.coeff i * (t : ℂ) ^ i := by
        ext t; exact Polynomial.eval_eq_sum
      rw [hpoly]
      refine Function.HasTemperateGrowth.sum fun i _ ↦ ?_
      exact (Function.HasTemperateGrowth.const (P.coeff i)).mul
        (Complex.ofRealCLM.hasTemperateGrowth.pow i)
    rw [SchwartzMap.smulLeftCLM_apply_apply htp, smul_eq_mul, gaussianSchwartz_apply]
  obtain ⟨C₀, _, hC₀⟩ := gS.decay N 0
  refine ⟨max C₀ 1, by positivity, fun y hy ↦ ?_⟩
  have h := hC₀ y
  simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, hgS_app, ← Real.rpow_natCast y N] at h
  rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
  exact h.trans (le_max_left C₀ 1)

private lemma hasDerivAt_poly_mul_gaussian_mellin (P : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((Polynomial.derivative P -
          2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P).eval (x : ℂ) *
        Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
    simpa using (P.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
    have hp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Real.pi * z ^ 2))
        ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (x : ℂ) :=
      ((((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-Real.pi : ℂ)).cexp).congr_deriv
        (by dsimp only [id_eq, Pi.pow_apply]; ring)
    simpa using hp.comp_ofReal
  convert h1.mul h2 using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma exists_poly_eulerHomogOp_iterate_liEta (k : ℕ) :
    ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧ P.derivative.eval 0 = 0 ∧
      ∀ x : ℝ, (eulerHomogOp^[k] liEta) x =
        P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  induction k with
  | zero =>
    let P₀ : Polynomial ℂ :=
      8 * Polynomial.C (Real.pi : ℂ) * Polynomial.X ^ 2 *
        (Polynomial.C (Real.pi : ℂ) * Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ))
    refine ⟨P₀, by simp [P₀], ?_, fun x ↦ ?_⟩
    · simp only [P₀, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
        Polynomial.eval_zero]
      ring
    · simp only [eulerHomogOp_iterate_zero, liEta_def, P₀, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat]
  | succ k ih =>
    obtain ⟨P, hP0, hP'0, hP⟩ := ih
    let Q : Polynomial ℂ :=
      Polynomial.X * (Polynomial.derivative P - 2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P)
    refine ⟨Q, by simp [Q], ?_, fun x ↦ ?_⟩
    · simp only [Q, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat, hP0, hP'0]
      ring
    · rw [eulerHomogOp_iterate_succ, eulerHomogOp_apply, funext hP,
        (hasDerivAt_poly_mul_gaussian_mellin P x).deriv, Complex.real_smul]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      ring

private lemma differentiable_eulerHomogOp_iterate_liEta (k : ℕ) :
    Differentiable ℝ (eulerHomogOp^[k] liEta) := by
  obtain ⟨P, _, _, hP⟩ := exists_poly_eulerHomogOp_iterate_liEta k
  intro x
  rw [funext hP]
  exact (hasDerivAt_poly_mul_gaussian_mellin P x).differentiableAt

private lemma mellinConvergent_eulerHomogOp_iterate_liEta (k : ℕ) {s : ℂ} (hs : -2 < s.re) :
    MellinConvergent (eulerHomogOp^[k] liEta) s := by
  obtain ⟨P, hP0, hP'0, hP⟩ := exists_poly_eulerHomogOp_iterate_liEta k
  have hfun : eulerHomogOp^[k] liEta =
      fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := funext hP
  rw [hfun]
  have hloc : LocallyIntegrableOn
      (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (Set.Ioi 0) :=
    ((differentiable_eulerHomogOp_iterate_liEta k).continuous.congr
      hP).locallyIntegrable.locallyIntegrableOn (Set.Ioi 0)
  let N : ℕ := Nat.ceil (max (s.re + 1) 1)
  have hN_gt : s.re < (N : ℝ) := by
    have h1 : max (s.re + 1) 1 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s.re + 1) 1]
  obtain ⟨C, _, hC⟩ := norm_poly_mul_gaussian_le_inv_rpow P N
  have htop : (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) =O[atTop]
      (· ^ (-(N : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact hC y hy
  have hP_coeff0 : P.coeff 0 = 0 := by
    rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hP_coeff1 : P.coeff 1 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hP'0
    simpa using hP'0
  have hbot : (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) =O[𝓝[>] 0]
      (· ^ (-(-2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (∑ i ∈ P.support, ‖P.coeff i‖)
      (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun y ⟨hy0, hy1⟩ ↦ ?_)
    rw [neg_neg, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg y), norm_mul]
    have hexp_le : ‖Complex.exp (-Real.pi * (y : ℂ) ^ 2)‖ ≤ 1 := by
      rw [show -Real.pi * (y : ℂ) ^ 2 = ((-Real.pi * y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
    have hP_le : ‖P.eval (y : ℂ)‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * y ^ 2 := by
      rw [Polynomial.eval_eq_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      have hi2 : 2 ≤ i := by
        by_contra hlt
        push Not at hlt
        interval_cases i
        · exact (Polynomial.mem_support_iff.mp hi) hP_coeff0
        · exact (Polynomial.mem_support_iff.mp hi) hP_coeff1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0.le hy1 hi2) (norm_nonneg _)
    calc ‖P.eval (y : ℂ)‖ * ‖Complex.exp (-Real.pi * (y : ℂ) ^ 2)‖
        ≤ ‖P.eval (y : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * y ^ 2 := by rw [mul_one]; exact hP_le
  exact mellinConvergent_of_isBigO_rpow hloc htop hN_gt hbot hs

/-- `liEta` has convergent Mellin transform on `{s : ℂ | -2 < s.re}`. -/
theorem mellinConvergent_liEta_of_gt {s : ℂ} (hs : -2 < s.re) : MellinConvergent liEta s := by
  simpa using mellinConvergent_eulerHomogOp_iterate_liEta 0 hs

/-! ### 2. Mellin Transform of $Z^{-1}F_\rho$ via Fubini -/

private lemma norm_zetaInv_eigenfunctionF_le_near_zero {ρ : ℂ} (hρ2 : ρ.re < 2)
    (hρ_gt : -2 < ρ.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖zetaInv (eigenfunctionF ρ) y‖ ≤ C * y ^ (-ρ.re) := by
  have hint_eta : IntegrableOn (fun w : ℝ ↦ w ^ (ρ.re - 1) * ‖liEta w‖) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_liEta_of_gt hρ_gt).norm
      (fun w (hw : 0 < w) ↦ by
        simp [Complex.norm_cpow_eq_rpow_re_of_pos hw]) measurableSet_Ioi
  let I₀ : ℝ := ∫ w in Set.Ioi (0 : ℝ), w ^ (ρ.re - 1) * ‖liEta w‖
  refine ⟨max I₀ 1, by positivity, fun y hy ↦ ?_⟩
  rw [zetaInv_eigenfunctionF_pos hρ2 hy]
  have hchange := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ ‖liEta w‖ * w ^ (ρ.re - 1)) (a := (1 : ℝ)) hy
  refine (norm_integral_le_integral_norm _).trans ?_
  have hrewrite : (∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖) =
      y ^ (-ρ.re) * ∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖ := by
    have h1 : (∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖) =
        y ^ (1 - ρ.re) * ∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y)‖ * (t * y) ^ (ρ.re - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp,
        Real.mul_rpow ht0.le hy.le]
      have hy_cancel : y ^ (1 - ρ.re) * y ^ (ρ.re - 1) = 1 := by
        rw [← Real.rpow_add hy]; norm_num
      calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
          = (y ^ (1 - ρ.re) * y ^ (ρ.re - 1)) * (‖liEta (t * y)‖ * t ^ (ρ.re - 1)) := by
            rw [hy_cancel, one_mul]
        _ = y ^ (1 - ρ.re) * (‖liEta (t * y)‖ * (t ^ (ρ.re - 1) * y ^ (ρ.re - 1))) := by ring
    rw [h1, hchange, one_mul, smul_eq_mul]
    have hy_pow : y ^ (1 - ρ.re) * y⁻¹ = y ^ (-ρ.re) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; congr 1; ring
    calc y ^ (1 - ρ.re) * (y⁻¹ * ∫ w in Set.Ioi y, ‖liEta w‖ * w ^ (ρ.re - 1))
        = (y ^ (1 - ρ.re) * y⁻¹) * ∫ w in Set.Ioi y, ‖liEta w‖ * w ^ (ρ.re - 1) := by ring
      _ = y ^ (-ρ.re) * ∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖ := by
          rw [hy_pow]; congr 1
          exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
  rw [hrewrite, mul_comm (y ^ (-ρ.re))]
  have hmono : (∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖) ≤ I₀ :=
    setIntegral_mono_set hint_eta
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w (hw : 0 < w) ↦
        mul_nonneg (Real.rpow_nonneg hw.le _) (norm_nonneg _))
      (Filter.Eventually.of_forall fun w (hw : y < w) ↦ hy.trans hw)
  exact mul_le_mul_of_nonneg_right (hmono.trans (le_max_left I₀ 1)) (Real.rpow_nonneg hy.le _)

/-- `zetaInv (eigenfunctionF ρ)` has convergent Mellin transform on `{s : ℂ | ρ.re < s.re}`
for every `ρ` with `-2 < ρ.re < 2` (in particular every nontrivial zero of `ζ`). -/
theorem mellinConvergent_zetaInv_eigenfunctionF {ρ s : ℂ} (hρ_lo : -2 < ρ.re) (hρ_hi : ρ.re < 2)
    (hs : ρ.re < s.re) : MellinConvergent (zetaInv (eigenfunctionF ρ)) s := by
  obtain ⟨C₀, _, hC₀⟩ := norm_zetaInv_eigenfunctionF_le_near_zero hρ_hi hρ_lo
  let N : ℕ := Nat.ceil (max (s.re + 1) (max (ρ.re + 1) 1))
  have hN_s : s.re < (N : ℝ) := by
    have h1 : max (s.re + 1) (max (ρ.re + 1) 1) ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s.re + 1) (max (ρ.re + 1) 1)]
  have hN_rho : ρ.re < (N : ℝ) := by
    have h1 : max (s.re + 1) (max (ρ.re + 1) 1) ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : ρ.re + 1 ≤ max (ρ.re + 1) 1 := le_max_left _ _
    linarith [h2.trans (le_max_right (s.re + 1) (max (ρ.re + 1) 1))]
  obtain ⟨CN, hCN_pos, hCN⟩ := norm_liEta_le_inv_rpow_mellin N
  have htop_bd : ∀ y : ℝ, 0 < y →
      ‖zetaInv (eigenfunctionF ρ) y‖ ≤ (CN / ((N : ℝ) - ρ.re)) * y ^ (-(N : ℝ)) := by
    intro y hy
    rw [zetaInv_eigenfunctionF_pos hρ_hi hy]
    have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 1 - (N : ℝ) < -1 by linarith)
      zero_lt_one
    refine (norm_integral_le_of_norm_le (hrpow_int.const_mul (CN * y ^ (-(N : ℝ))))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)).trans_eq ?_
    · have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
      calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
          ≤ (CN * (t * y) ^ (-(N : ℝ))) * t ^ (ρ.re - 1) :=
            mul_le_mul_of_nonneg_right (hCN (t * y) (mul_pos ht0 hy)) (Real.rpow_nonneg ht0.le _)
        _ = (CN * y ^ (-(N : ℝ))) * (t ^ (-(N : ℝ)) * t ^ (ρ.re - 1)) := by
            rw [Real.mul_rpow ht0.le hy.le]; ring
        _ = (CN * y ^ (-(N : ℝ))) * t ^ (ρ.re - 1 - (N : ℝ)) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (show ρ.re - 1 - (N : ℝ) < -1 by linarith)
        zero_lt_one, Real.one_rpow]
      have hne : (N : ℝ) - ρ.re ≠ 0 := by linarith
      have hne' : ρ.re - 1 - (N : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne, hne']; ring
  have hcont : ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) := by
    intro y₀ (hy₀ : 0 < y₀)
    obtain ⟨a, ha0, hay₀⟩ := exists_between hy₀
    have hcongr : Set.EqOn (zetaInv (eigenfunctionF ρ))
        (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi a) :=
      fun y hy ↦ zetaInv_eigenfunctionF_pos hρ_hi (ha0.trans hy)
    have hcont_at : ContinuousAt
        (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) y₀ := by
      have hball : Set.Ioi a ∈ 𝓝 y₀ := isOpen_Ioi.mem_nhds hay₀
      obtain ⟨C3, _, hC3⟩ := norm_liEta_le_inv_rpow_mellin 3
      have hr3 := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
      refine continuousAt_of_dominated
        (bound := fun t : ℝ ↦ (C3 * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4)) ?_ ?_ (hr3.const_mul _) ?_
      · filter_upwards [hball] with y hy
        have hcy : ContinuousOn (fun t : ℝ ↦ liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) :=
          (continuous_liEta_mellin.comp (continuous_id.mul continuous_const)).continuousOn.mul
            ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
              (Set.Ioi_subset_Ioi zero_le_one))
        exact hcy.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [hball] with y (hy : a < y)
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hy0 : 0 < y := ha0.trans hy
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
        have hle := hC3 (t * y) (mul_pos ht0 hy0)
        rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow ht0.le hy0.le] at hle
        have hya : y ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos ha0 hy.le (by norm_num)
        calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
            ≤ (C3 * (t ^ (-3 : ℝ) * y ^ (-3 : ℝ))) * t ^ (ρ.re - 1) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
          _ ≤ (C3 * (t ^ (-3 : ℝ) * a ^ (-3 : ℝ))) * t ^ (ρ.re - 1) := by gcongr
          _ = (C3 * a ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by ring
          _ = (C3 * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
              rw [← Real.rpow_add ht0]; congr 2; ring
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
        exact (continuous_liEta_mellin.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)).mul continuousAt_const
    exact (hcont_at.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hay₀)
      (fun y hy ↦ (hcongr hy).symm))).continuousWithinAt
  have hloc : LocallyIntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) :=
    hcont.locallyIntegrableOn measurableSet_Ioi
  have htop : zetaInv (eigenfunctionF ρ) =O[atTop] (· ^ (-(N : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (CN / ((N : ℝ) - ρ.re))
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact htop_bd y hy
  have hbot : zetaInv (eigenfunctionF ρ) =O[𝓝[>] 0] (· ^ (-ρ.re)) := by
    refine Asymptotics.IsBigO.of_bound C₀
      (Filter.Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact hC₀ y hy
  exact mellinConvergent_of_isBigO_rpow hloc htop hN_s hbot hs

/-- Exact Mellin transform of $Z^{-1}F_\rho$: for $-2 < \mathrm{Re}\,\rho < 2$ and
$\mathrm{Re}\,\rho < \mathrm{Re}\,s$,
$$\widehat{Z^{-1}F_\rho}(s) = \frac{\widehat{\eta}(s)}{s - \rho}.$$ -/
theorem mellin_zetaInv_eigenfunctionF_eq {ρ s : ℂ} (hρ_lo : -2 < ρ.re) (hρ_hi : ρ.re < 2)
    (hs : ρ.re < s.re) :
    mellin (zetaInv (eigenfunctionF ρ)) s = mellin liEta s / (s - ρ) := by
  have hs_gt : -2 < s.re := hρ_lo.trans hs
  have hsub_ne : s - ρ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.zero_re] at hre
    linarith
  have hcongr_lhs : mellin (zetaInv (eigenfunctionF ρ)) s =
      ∫ y in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (1 : ℝ),
        (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1)) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [smul_eq_mul, zetaInv_eigenfunctionF_pos hρ_hi hy, ← integral_const_mul]
  rw [hcongr_lhs]
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (1 : ℝ)) := by
      refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
      · exact (contDiffOn_ofReal_cpow_Ioi (s - 1)).continuousOn.comp continuousOn_fst
          (fun p hp ↦ hp.1)
      · exact (continuous_liEta_mellin.comp (continuous_snd.mul continuous_fst)).continuousOn
      · exact ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
          (Set.Ioi_subset_Ioi zero_le_one)).comp continuousOn_snd (fun p hp ↦ hp.2)
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hint_eta_norm : IntegrableOn (fun w : ℝ ↦ w ^ (s.re - 1) * ‖liEta w‖) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_liEta_of_gt hs_gt).norm
      (fun w (hw : 0 < w) ↦ by
        simp [Complex.norm_cpow_eq_rpow_re_of_pos hw]) measurableSet_Ioi
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (ρ.re - s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (show ρ.re - s.re - 1 < -1 by linarith) zero_lt_one
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas_prod]
    constructor
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hscaled : IntegrableOn
          (fun y : ℝ ↦ ((t * y : ℝ) : ℂ) ^ (s - 1) • liEta (t * y)) (Set.Ioi 0) := by
        have hind : Integrable
            ((Set.Ioi (0 : ℝ)).indicator fun w : ℝ ↦ (w : ℂ) ^ (s - 1) • liEta w) :=
          (integrable_indicator_iff measurableSet_Ioi).mpr (mellinConvergent_liEta_of_gt hs_gt)
        exact (integrable_indicator_iff measurableSet_Ioi).mp
          ((hind.comp_mul_left' ht0.ne').congr (Filter.Eventually.of_forall fun y ↦ by
            by_cases hy : 0 < y
            · have hty : 0 < t * y := mul_pos ht0 hy
              dsimp only
              rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hty),
                Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
            · have hty : ¬ 0 < t * y := fun h ↦ hy (pos_of_mul_pos_right h ht0.le)
              dsimp only
              rw [Set.indicator_of_notMem (fun h ↦ hty (Set.mem_Ioi.mp h)),
                Set.indicator_of_notMem (fun h ↦ hy (Set.mem_Ioi.mp h))]))
      refine IntegrableOn.congr_fun (Integrable.const_mul hscaled ((t : ℂ) ^ (ρ - s)))
        (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [smul_eq_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht0.le hy.le]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have ht_pow : (t : ℂ) ^ (ρ - s) * (t : ℂ) ^ (s - 1) = (t : ℂ) ^ (ρ - 1) := by
        rw [← Complex.cpow_add _ _ ht_c]; congr 1; ring
      calc (t : ℂ) ^ (ρ - s) * ((t : ℂ) ^ (s - 1) * (y : ℂ) ^ (s - 1) * liEta (t * y))
          = ((t : ℂ) ^ (ρ - s) * (t : ℂ) ^ (s - 1)) * ((y : ℂ) ^ (s - 1) * liEta (t * y)) := by
            ring
        _ = (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1)) := by rw [ht_pow]; ring
    · refine IntegrableOn.congr_fun
        (Integrable.const_mul hint_t (∫ w in Set.Ioi (0 : ℝ), w ^ (s.re - 1) * ‖liEta w‖))
        (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hch := MeasureTheory.integral_comp_mul_left_Ioi
        (fun w : ℝ ↦ w ^ (s.re - 1) * ‖liEta w‖) (a := (0 : ℝ)) ht0
      rw [mul_zero, smul_eq_mul] at hch
      have hstep : (∫ y in Set.Ioi (0 : ℝ),
            ‖(y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))‖) =
          t ^ (ρ.re - s.re) * ∫ y in Set.Ioi (0 : ℝ), (t * y) ^ (s.re - 1) * ‖liEta (t * y)‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (s - 1).re = s.re - 1 by simp,
          show (ρ - 1).re = ρ.re - 1 by simp, Real.mul_rpow ht0.le hy.le]
        have ht_pow : t ^ (ρ.re - s.re) * t ^ (s.re - 1) = t ^ (ρ.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc y ^ (s.re - 1) * (‖liEta (t * y)‖ * t ^ (ρ.re - 1))
            = (t ^ (ρ.re - s.re) * t ^ (s.re - 1)) * (y ^ (s.re - 1) * ‖liEta (t * y)‖) := by
              rw [ht_pow]; ring
          _ = t ^ (ρ.re - s.re) * (t ^ (s.re - 1) * y ^ (s.re - 1) * ‖liEta (t * y)‖) := by ring
      rw [hstep, hch]
      have ht_pow : t ^ (ρ.re - s.re) * t⁻¹ = t ^ (ρ.re - s.re - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1
      rw [← ht_pow]
      ring
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ t : ℝ, 1 < t →
      (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))) =
        (t : ℂ) ^ (ρ - s - 1) * mellin liEta s := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1 : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))) =
        (t : ℂ) ^ (ρ - 1) * mellin (fun y : ℝ ↦ liEta (t * y)) s := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [smul_eq_mul]; ring
    rw [h1, mellin_comp_mul_left liEta s ht0, smul_eq_mul]
    have ht_pow : (t : ℂ) ^ (ρ - 1) * (t : ℂ) ^ (-s) = (t : ℂ) ^ (ρ - s - 1) := by
      rw [← Complex.cpow_add _ _ ht_c]; congr 1; ring
    calc (t : ℂ) ^ (ρ - 1) * ((t : ℂ) ^ (-s) * mellin liEta s)
        = ((t : ℂ) ^ (ρ - 1) * (t : ℂ) ^ (-s)) * mellin liEta s := by ring
      _ = (t : ℂ) ^ (ρ - s - 1) * mellin liEta s := by rw [ht_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  have hcpow_int : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (ρ - s - 1)) = (s - ρ)⁻¹ := by
    have hre : (ρ - s - 1).re < -1 := by simp; linarith
    have h1 := integral_Ioi_cpow_of_lt hre zero_lt_one
    rw [Complex.ofReal_one, Complex.one_cpow] at h1
    rw [h1]
    have hne : ρ - s - 1 + 1 ≠ 0 := by
      have : ρ - s - 1 + 1 = -(s - ρ) := by ring
      rw [this]; exact neg_ne_zero.mpr hsub_ne
    have h_eq : -(1 : ℂ) / (ρ - s - 1 + 1) = (s - ρ)⁻¹ := by
      field_simp [hne, hsub_ne]; ring
    exact h_eq
  rw [hcpow_int, div_eq_mul_inv, mul_comm]

/-! ### 3. Euler Differential Relation, Rapid Vertical Decay, and Mellin Inversion -/

/-- On `(0, ∞)`, $f(y) = Z^{-1}F_\rho(y)$ satisfies the Euler ODE
$y f'(y) = -\rho f(y) - \eta(y)$. -/
theorem hasDerivAt_zetaInv_eigenfunctionF {ρ : ℂ} (hρ2 : ρ.re < 2) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (zetaInv (eigenfunctionF ρ))
      (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ)) y := by
  let g : ℝ → ℂ := fun w ↦ liEta w * (w : ℂ) ^ (ρ - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuous_liEta_mellin.continuousOn.mul (contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn
  have hg_int_at : ∀ a : ℝ, 0 < a → IntegrableOn g (Set.Ioi a) := by
    intro a ha
    obtain ⟨C3, _, hC3⟩ := norm_liEta_le_inv_rpow_mellin 3
    have hr3 := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) ha
    refine (hr3.const_mul C3).mono'
      ((hg_cont.mono (Set.Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w (hw : a < w) ↦ ?_)
    have hw0 : 0 < w := ha.trans hw
    dsimp [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw0, show (ρ - 1).re = ρ.re - 1 by simp]
    have h3 := hC3 w hw0
    rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num] at h3
    calc ‖liEta w‖ * w ^ (ρ.re - 1)
        ≤ (C3 * w ^ (-3 : ℝ)) * w ^ (ρ.re - 1) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hw0.le _)
      _ = C3 * (w ^ (-3 : ℝ) * w ^ (ρ.re - 1)) := by ring
      _ = C3 * w ^ (ρ.re - 4) := by rw [← Real.rpow_add hw0]; congr 2; ring
  have hrep : ∀ z : ℝ, 0 < z →
      zetaInv (eigenfunctionF ρ) z = (z : ℂ) ^ (-ρ) * ∫ w in Set.Ioi z, g w := by
    intro z hz
    rw [zetaInv_eigenfunctionF_pos hρ2 hz]
    have hch := MeasureTheory.integral_comp_mul_right_Ioi g (a := (1 : ℝ)) hz
    rw [one_mul, Complex.real_smul] at hch
    have hsc : (∫ t in Set.Ioi (1 : ℝ), liEta (t * z) * (t : ℂ) ^ (ρ - 1)) =
        (z : ℂ) ^ (1 - ρ) * ∫ t in Set.Ioi (1 : ℝ), g (t * z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      dsimp [g]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht0.le hz.le]
      have hz_cancel : (z : ℂ) ^ (1 - ρ) * (z : ℂ) ^ (ρ - 1) = 1 := by
        rw [← Complex.cpow_add _ _ hz_c]; simp
      calc liEta (t * z) * (t : ℂ) ^ (ρ - 1)
          = ((z : ℂ) ^ (1 - ρ) * (z : ℂ) ^ (ρ - 1)) * (liEta (t * z) * (t : ℂ) ^ (ρ - 1)) := by
            rw [hz_cancel, one_mul]
        _ = (z : ℂ) ^ (1 - ρ) * (liEta (t * z) * ((t : ℂ) ^ (ρ - 1) * (z : ℂ) ^ (ρ - 1))) := by
            ring
    rw [hsc, hch]
    have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hz_pow : (z : ℂ) ^ (1 - ρ) * ((z⁻¹ : ℝ) : ℂ) = (z : ℂ) ^ (-ρ) := by
      rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hz_c]
      congr 1; ring
    calc (z : ℂ) ^ (1 - ρ) * (((z⁻¹ : ℝ) : ℂ) * ∫ w in Set.Ioi z, g w)
        = ((z : ℂ) ^ (1 - ρ) * ((z⁻¹ : ℝ) : ℂ)) * ∫ w in Set.Ioi z, g w := by ring
      _ = (z : ℂ) ^ (-ρ) * ∫ w in Set.Ioi z, g w := by rw [hz_pow]
  have hpow_d : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ (-ρ)) ((-ρ) * (y : ℂ) ^ (-ρ - 1)) y := by
    simpa using (Complex.hasStrictDerivAt_cpow_const (c := -ρ)
      (Or.inl (show (0 : ℝ) < ((y : ℂ)).re by simpa using hy))).hasDerivAt.comp_ofReal
  let H : ℝ → ℂ := fun z ↦ ∫ w in Set.Ioi z, g w
  have hy_mem : y ∈ Set.Ioi (y / 2) := half_lt_self hy
  have hH_d : HasDerivAt H (-g y) y := by
    have hsplit : ∀ z ∈ Set.Ioi (y / 2), H z = H (y / 2) - ∫ w in (y / 2)..z, g w := by
      intro z (hz : y / 2 < z)
      dsimp [H]
      have hI := hg_int_at (y / 2) (half_pos hy)
      have hunion : Set.Ioi (y / 2) = Set.Ioc (y / 2) z ∪ Set.Ioi z :=
        (Set.Ioc_union_Ioi_eq_Ioi hz.le).symm
      have hadd : (∫ w in Set.Ioi (y / 2), g w) =
          (∫ w in Set.Ioc (y / 2) z, g w) + ∫ w in Set.Ioi z, g w := by
        rw [hunion]
        exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hI.mono_set (by rw [hunion]; exact Set.subset_union_left))
          (hI.mono_set (by rw [hunion]; exact Set.subset_union_right))
      rw [intervalIntegral.integral_of_le hz.le]
      linear_combination -hadd
    have hftc : HasDerivAt (fun z : ℝ ↦ ∫ w in (y / 2)..z, g w) (g y) y := by
      have hmeas : StronglyMeasurableAtFilter g (𝓝 y) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg_cont y hy
      have hint_ivl : IntervalIntegrable g volume (y / 2) y :=
        (hg_cont.mono fun w (hw : w ∈ Set.Icc (y / 2) y) ↦
          (half_pos hy).trans_le hw.1).intervalIntegrable_of_Icc (half_lt_self hy).le
      have hcont_y : ContinuousAt g y :=
        (hg_cont y hy).continuousAt (isOpen_Ioi.mem_nhds hy)
      exact intervalIntegral.integral_hasDerivAt_right hint_ivl hmeas hcont_y
    have hd_sub := (hasDerivAt_const y (H (y / 2))).sub hftc
    rw [zero_sub] at hd_sub
    exact hd_sub.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy_mem) hsplit)
  have hprod_d := hpow_d.mul hH_d
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hval_eq : ((-ρ) * (y : ℂ) ^ (-ρ - 1)) * H y + (y : ℂ) ^ (-ρ) * (-g y) =
      ((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ) := by
    rw [hrep y hy]
    dsimp [H, g]
    have hp1 : (y : ℂ) ^ (-ρ - 1) = (y : ℂ) ^ (-ρ) / (y : ℂ) := by
      rw [Complex.cpow_sub _ _ hy_c, Complex.cpow_one]
    have hp2 : (y : ℂ) ^ (-ρ) * (y : ℂ) ^ (ρ - 1) = (y : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hy_c, show -ρ + (ρ - 1) = -1 by ring, Complex.cpow_neg_one]
    rw [hp1]
    calc (-ρ) * ((y : ℂ) ^ (-ρ) / (y : ℂ)) * (∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1)) +
          (y : ℂ) ^ (-ρ) * -(liEta y * (y : ℂ) ^ (ρ - 1))
        = (-ρ) * ((y : ℂ) ^ (-ρ) * (∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1))) / (y : ℂ) -
            liEta y * ((y : ℂ) ^ (-ρ) * (y : ℂ) ^ (ρ - 1)) := by ring
      _ = ((-ρ) * ((y : ℂ) ^ (-ρ) * (∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1))) -
            liEta y) / (y : ℂ) := by rw [hp2]; field_simp [hy_c]
  refine (hprod_d.congr_deriv hval_eq).congr_of_eventuallyEq ?_
  exact Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun z hz ↦ hrep z hz

/-- Euler homogeneity identity on `(0, ∞)`:
`eulerHomogOp (zetaInv (eigenfunctionF ρ)) y = -ρ * zetaInv (eigenfunctionF ρ) y - liEta y`. -/
theorem eulerHomogOp_zetaInv_eigenfunctionF {ρ : ℂ} (hρ2 : ρ.re < 2) {y : ℝ} (hy : 0 < y) :
    eulerHomogOp (zetaInv (eigenfunctionF ρ)) y =
      -ρ * zetaInv (eigenfunctionF ρ) y - liEta y := by
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [eulerHomogOp_apply, (hasDerivAt_zetaInv_eigenfunctionF hρ2 hy).deriv, Complex.real_smul]
  field_simp [hy_c]

private lemma exists_linearComb_eulerHomogOp_iterate_zetaInv_eigenfunctionF
    {ρ : ℂ} (hρ_hi : ρ.re < 2) (k : ℕ) :
    ∃ c : ℕ → ℂ, Set.EqOn (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ)))
      (fun y ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) y +
        ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) y) (Set.Ioi 0) := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 0, fun y _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → ℂ := fun j ↦ match j with
      | 0 => -((-ρ) ^ k)
      | j' + 1 => c j'
    refine ⟨c', fun y (hy : 0 < y) ↦ ?_⟩
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi hc hy]
    have hdf : HasDerivAt (zetaInv (eigenfunctionF ρ))
        (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ)) y :=
      hasDerivAt_zetaInv_eigenfunctionF hρ_hi hy
    have hdg : ∀ j ∈ Finset.range k,
        HasDerivAt (eulerHomogOp^[j] liEta) (deriv (eulerHomogOp^[j] liEta) y) y :=
      fun j _ ↦ (differentiable_eulerHomogOp_iterate_liEta j y).hasDerivAt
    have hd_sum : HasDerivAt
        (fun z : ℝ ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) z +
          ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) z)
        ((-ρ) ^ k * (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ)) +
          ∑ j ∈ Finset.range k, c j * deriv (eulerHomogOp^[j] liEta) y) y := by
      refine (hdf.const_mul ((-ρ) ^ k)).add ?_
      exact HasDerivAt.fun_sum fun j hj ↦ (hdg j hj).const_mul (c j)
    rw [eulerHomogOp_apply, hd_sum.deriv, Complex.real_smul]
    have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hterm1 : (y : ℂ) * ((-ρ) ^ k *
          (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ))) =
        (-ρ) ^ (k + 1) * zetaInv (eigenfunctionF ρ) y +
          c' 0 * (eulerHomogOp^[0] liEta) y := by
      dsimp only [c']
      rw [eulerHomogOp_iterate_zero, pow_succ]
      field_simp [hy_c]
      ring
    have hterm2 : (y : ℂ) * (∑ j ∈ Finset.range k, c j * deriv (eulerHomogOp^[j] liEta) y) =
        ∑ j ∈ Finset.range k, c' (j + 1) * (eulerHomogOp^[j + 1] liEta) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c']
      rw [eulerHomogOp_iterate_succ, eulerHomogOp_apply, Complex.real_smul]
      ring
    dsimp only
    rw [mul_add, hterm1, hterm2, Finset.sum_range_succ']
    ring

private lemma differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF
    {ρ : ℂ} (hρ_hi : ρ.re < 2) (k : ℕ) :
    DifferentiableOn ℝ (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ))) (Set.Ioi 0) := by
  obtain ⟨c, hc⟩ := exists_linearComb_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi k
  intro y (hy : 0 < y)
  have hdf : DifferentiableAt ℝ (zetaInv (eigenfunctionF ρ)) y :=
    (hasDerivAt_zetaInv_eigenfunctionF hρ_hi hy).differentiableAt
  have hd_rhs : DifferentiableAt ℝ
      (fun z : ℝ ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) z +
        ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) z) y := by
    refine (hdf.const_mul ((-ρ) ^ k)).add ?_
    exact DifferentiableAt.fun_sum fun j _ ↦
      (differentiable_eulerHomogOp_iterate_liEta j y).const_mul (c j)
  exact (hd_rhs.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) hc)).differentiableWithinAt

private lemma mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF
    {ρ s : ℂ} (hρ_lo : -2 < ρ.re) (hρ_hi : ρ.re < 2) (hs : ρ.re < s.re) (k : ℕ) :
    MellinConvergent (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ))) s := by
  obtain ⟨c, hc⟩ := exists_linearComb_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi k
  have hs_gt : -2 < s.re := hρ_lo.trans hs
  have hf_mc : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ((-ρ) ^ k * zetaInv (eigenfunctionF ρ) y))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun
      (Integrable.const_mul (mellinConvergent_zetaInv_eigenfunctionF hρ_lo hρ_hi hs) ((-ρ) ^ k))
      (fun y _ ↦ ?_) measurableSet_Ioi
    change ((-ρ) ^ k) * ((y : ℂ) ^ (s - 1) • zetaInv (eigenfunctionF ρ) y) =
      (y : ℂ) ^ (s - 1) • (((-ρ) ^ k) * zetaInv (eigenfunctionF ρ) y)
    rw [smul_eq_mul, smul_eq_mul]; ring
  have hsum_mc : ∀ S : Finset ℕ, IntegrableOn
      (fun y : ℝ ↦ ∑ j ∈ S,
        (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)) (Set.Ioi 0) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have hj_mc : IntegrableOn
          (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)) (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun
          (Integrable.const_mul (mellinConvergent_eulerHomogOp_iterate_liEta j hs_gt) (c j))
          (fun y _ ↦ ?_) measurableSet_Ioi
        change c j * ((y : ℂ) ^ (s - 1) • (eulerHomogOp^[j] liEta) y) =
          (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)
        rw [smul_eq_mul, smul_eq_mul]; ring
      refine IntegrableOn.congr_fun (hj_mc.add ih) (fun y _ ↦ ?_) measurableSet_Ioi
      simp [Finset.sum_insert hj]
  refine IntegrableOn.congr_fun (hf_mc.add (hsum_mc (Finset.range k)))
    (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [hc hy, smul_add, Finset.smul_sum]

/-- Rapid vertical polynomial decay of $\widehat{Z^{-1}F_\rho}(\sigma + i y) =
\frac{\widehat{\eta}(\sigma + i y)}{(\sigma + i y) - \rho}$ along every vertical line
$\sigma > \mathrm{Re}\,\rho$ when $-2 < \mathrm{Re}\,\rho < 2$. -/
theorem norm_pow_mul_norm_mellin_zetaInv_eigenfunctionF_le {ρ : ℂ} (hρ_lo : -2 < ρ.re)
    (hρ_hi : ρ.re < 2) {σ : ℝ} (hσ : ρ.re < σ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ n *
        ‖mellin liEta ((σ : ℂ) + (y : ℂ) * Complex.I) /
          (((σ : ℂ) + (y : ℂ) * Complex.I) - ρ)‖ ≤ C := by
  refine ⟨max (mellinL1Norm (eulerHomogOp^[n] (zetaInv (eigenfunctionF ρ))) σ) 1,
    by positivity, fun y ↦ ?_⟩
  have hre : (((σ : ℂ) + (y : ℂ) * Complex.I)).re = σ := by simp
  rw [← mellin_zetaInv_eigenfunctionF_eq hρ_lo hρ_hi (by rw [hre]; exact hσ)]
  exact (norm_pow_mul_norm_mellin_vertical_le
    (fun k _ ↦ differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi k)
    (fun k _ ↦ mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
      (by simpa using hσ) k)
    y).trans (le_max_left _ _)

/-- Vertical integrability of $s \mapsto \widehat{\eta}(s) / (s - \rho)$ along every vertical line
$\mathrm{Re}\,s = \sigma > \mathrm{Re}\,\rho$ when $-2 < \mathrm{Re}\,\rho < 2$. -/
theorem verticalIntegrable_mellin_zetaInv_eigenfunctionF {ρ : ℂ} (hρ_lo : -2 < ρ.re)
    (hρ_hi : ρ.re < 2) {σ : ℝ} (hσ : ρ.re < σ) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ mellin liEta s / (s - ρ)) σ := by
  have hvi : Complex.VerticalIntegrable (mellin (zetaInv (eigenfunctionF ρ))) σ :=
    verticalIntegrable_mellin_of_eulerHomogOp_two
      (differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi 0)
      (differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi 1)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 0)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 1)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 2)
  exact hvi.congr (Filter.Eventually.of_forall fun y : ℝ ↦
    mellin_zetaInv_eigenfunctionF_eq hρ_lo hρ_hi (by simpa using hσ))

/-- Pointwise vertical Mellin inversion for $Z^{-1}F_\rho(y)$ on every vertical line
$\mathrm{Re}\,s = \sigma > \mathrm{Re}\,\rho$ when $-2 < \mathrm{Re}\,\rho < 2$ and $y > 0$:
$$Z^{-1}F_\rho(y) = \frac{1}{2\pi} \int_{-\infty}^\infty y^{-(\sigma + i \tau)}
  \frac{\widehat{\eta}(\sigma + i \tau)}{(\sigma + i \tau) - \rho}\,d\tau.$$ -/
theorem zetaInv_eigenfunctionF_eq_mellinInv {ρ : ℂ} (hρ_lo : -2 < ρ.re) (hρ_hi : ρ.re < 2)
    {σ : ℝ} (hσ : ρ.re < σ) {y : ℝ} (hy : 0 < y) :
    zetaInv (eigenfunctionF ρ) y =
      mellinInv σ (fun s : ℂ ↦ mellin liEta s / (s - ρ)) y := by
  have hinv : mellinInv σ (mellin (zetaInv (eigenfunctionF ρ))) y =
      zetaInv (eigenfunctionF ρ) y :=
    mellinInv_mellin_eq_of_eulerHomogOp_two
      (differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi 0)
      (differentiableOn_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_hi 1)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 0)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 1)
      (mellinConvergent_eulerHomogOp_iterate_zetaInv_eigenfunctionF hρ_lo hρ_hi
        (by simpa using hσ) 2) hy
  rw [← hinv, mellinInv, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)
  dsimp only
  rw [mellin_zetaInv_eigenfunctionF_eq hρ_lo hρ_hi (by simpa using hσ)]

end Papers.arxiv_2404_11902
