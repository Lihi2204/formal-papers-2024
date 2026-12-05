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

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_11902.Eigenfunction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Papers.arxiv_2404_11902.ZetaInvFourier
import Papers.arxiv_2404_11902.ZetaInvL1

/-!
# Explicit Formulas for $\delta_{l, F_\rho}(x)$ (`lem2.2` and `thm1.2`)

This module formalizes Section 2 (`\label{lem2.2}` and `\label{thm1.2}`) of Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902v1`).

## Main declarations

* `zetaInv_eigenfunctionF_pos`: for every $\rho \in \mathbb{C}$ with $\mathrm{Re}\,\rho < 2$ and
  $y > 0$,
  $$Z^{-1}F_\rho(y) = \int_1^\infty \eta(ty) t^{\rho - 1}\,dt.$$
* `fourier2Pi_zetaInv_eigenfunctionF`: for every nontrivial zero $\rho$ of $\zeta$ and
  $v \in \mathbb{R}$,
  $$\mathfrak{F} Z^{-1}F_\rho(v) = \int_1^\infty \eta\left(\frac{v}{u}\right) u^{\rho - 2}\,du.$$
* `lem2_2`: for every nontrivial zero $\rho$ of $\zeta$, $l \in \mathbb{N}$, and $x > 0$,
  $$\delta_{l, F_\rho}(x) =
    \frac{\widehat{\eta}(1 - \rho)(l + 1/2)^\rho}{\rho x^\rho}
    - \int_0^{(l + 1/2)/x} \left(\int_1^\infty \eta(tu) u^{-\rho}\,du\right) dt.$$
* `thm1_2_first`, `thm1_2_second`, `thm1_2`: for every nontrivial zero $\rho$ of $\zeta$,
  $l \in \mathbb{N}$, and $x > 0$,
  $$\delta_{l, F_\rho}(x)
    = \frac{\widehat{\eta}(1 - \rho)(l + 1/2)^\rho}{\rho x^\rho}
      + 4\pi \left(\frac{l + 1/2}{x}\right)^\rho
        \int_{(l + 1/2)/x}^\infty e^{-\pi u^2} u^{2 - \rho}\,du
    = -4\pi \left(\frac{l + 1/2}{x}\right)^3
      \int_0^1 u^{2 - \rho} e^{-\pi ((l + 1/2) u / x)^2}\,du.$$

## Source correspondence

* `\label{lem2.2}` (`main.tex`, lines 126–131): `lem2_2`.
* `\label{thm1.2}` (`main.tex`, lines 95–104):
  `thm1_2_first`, `thm1_2_second`, `thm1_2`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Kernel Bounds, Primitive, and Mellin Transform of $\eta$ -/

private lemma continuous_liEta : Continuous liEta := by
  rw [show liEta = _ from funext liEta_def]
  fun_prop

private lemma norm_liEta_le_inv_rpow (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖liEta y‖ ≤ C * y ^ (-(N : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay N 0
  refine ⟨max C₀ 1, by positivity, fun y hy ↦ ?_⟩
  have h := hC₀ y
  simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply, ← Real.rpow_natCast y N] at h
  rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
  exact h.trans (le_max_left C₀ 1)

private lemma norm_liEta_le_sq_of_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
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

private lemma norm_liEta_le_const : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ‖liEta y‖ ≤ M := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay 0 0
  refine ⟨max C₀ 1, by positivity, fun y ↦ ?_⟩
  have h := hC₀ y
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply] at h
  exact h.trans (le_max_left C₀ 1)

private lemma norm_liEta_le_rpow_neg {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → ‖liEta z‖ ≤ C * z ^ (-β) := by
  obtain ⟨M₀, _, hM₀⟩ := norm_liEta_le_const
  let N : ℕ := Nat.ceil β
  obtain ⟨CN, _, hCN⟩ := norm_liEta_le_inv_rpow N
  refine ⟨max M₀ CN, by positivity, fun z hz ↦ ?_⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · have h1 : (1 : ℝ) ≤ z ^ (-β) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz1 (by linarith)
    calc ‖liEta z‖ ≤ M₀ := hM₀ z
      _ ≤ max M₀ CN := le_max_left _ _
      _ ≤ (max M₀ CN) * z ^ (-β) := le_mul_of_one_le_right (by positivity) h1
  · have hle : -(N : ℝ) ≤ -β := by linarith [Nat.le_ceil β]
    calc ‖liEta z‖ ≤ CN * z ^ (-(N : ℝ)) := hCN z hz
      _ ≤ (max M₀ CN) * z ^ (-β) :=
        mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hz1.le hle)
          (Real.rpow_nonneg hz.le _) (by positivity)

private lemma mellinConvergent_liEta {s : ℂ} (hs : -2 < s.re) :
    MellinConvergent liEta s := by
  have hloc : LocallyIntegrableOn liEta (Set.Ioi 0) :=
    continuous_liEta.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0)
  let N : ℕ := Nat.ceil (max (s.re + 1) 1)
  have hN_gt : s.re < (N : ℝ) := by
    have h1 : max (s.re + 1) 1 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s.re + 1) 1]
  obtain ⟨C, _, hC⟩ := norm_liEta_le_inv_rpow N
  have htop : liEta =O[atTop] (· ^ (-(N : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact hC y hy
  have hbot : liEta =O[𝓝[>] 0] (· ^ (-(-2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (8 * Real.pi * (Real.pi + 3 / 2))
      (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun y ⟨hy0, hy1⟩ ↦ ?_)
    rw [neg_neg, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg y)]
    exact norm_liEta_le_sq_of_le_one hy0.le hy1
  exact mellinConvergent_of_isBigO_rpow hloc htop hN_gt hbot hs

private noncomputable def liEtaPrim (t : ℝ) : ℂ :=
  ((-4 : ℂ) * (Real.pi : ℂ) * (t : ℂ) ^ 3) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)

private lemma hasDerivAt_liEtaPrim (t : ℝ) : HasDerivAt liEtaPrim (liEta t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ((-4 : ℂ) * (Real.pi : ℂ)) * (x : ℂ) ^ 3)
      (((-4 : ℂ) * (Real.pi : ℂ)) * (3 * (t : ℂ) ^ 2)) t := by
    simpa using (((hasDerivAt_id (t : ℂ)).pow 3).const_mul ((-4 : ℂ) * (Real.pi : ℂ))).comp_ofReal
  have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2))
      ((-2 * Real.pi * (t : ℂ)) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) t := by
    have hp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Real.pi * z ^ 2))
        ((-2 * Real.pi * (t : ℂ)) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) (t : ℂ) :=
      ((((hasDerivAt_id (t : ℂ)).pow 2).const_mul (-Real.pi : ℂ)).cexp).congr_deriv
        (by dsimp only [id_eq, Pi.pow_apply]; ring)
    simpa using hp.comp_ofReal
  have hderiv_eq : ((-4 : ℂ) * (Real.pi : ℂ)) * (3 * (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (t : ℂ) ^ 2) +
      ((-4 : ℂ) * (Real.pi : ℂ)) * (t : ℂ) ^ 3 *
        ((-2 * Real.pi * (t : ℂ)) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) = liEta t := by
    rw [liEta_def]; ring
  have hmul := (h1.mul h2).congr_deriv hderiv_eq
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integral_zero_to_liEta (B : ℝ) :
    ∫ t in (0 : ℝ)..B, liEta t = liEtaPrim B := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_liEtaPrim t)
    (continuous_liEta.intervalIntegrable _ _)]
  simp [liEtaPrim]

private lemma integrableOn_Ioc_rpow_of_gt {r c : ℝ} (hc : 0 ≤ c) (hr : -1 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ r) (Set.Ioc 0 c) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr
  rwa [intervalIntegrable_iff, Set.uIoc_of_le hc] at h

private lemma integrableOn_gaussian_mul_cpow {w : ℂ} (hw : -1 < w.re) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ w) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ w) (Set.Ioi 0) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow 2))).continuousOn.mul
      (contDiffOn_ofReal_cpow_Ioi w).continuousOn
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_Ioc_rpow_of_gt zero_le_one hw).mono'
      (hcont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u ⟨hu0, _⟩ ↦ ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hexp_le : ‖Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)‖ ≤ 1 := by
      rw [show -(Real.pi : ℂ) * (u : ℂ) ^ 2 = ((-Real.pi * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg u])
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) hexp_le
  · let K : ℕ := Nat.ceil (max (w.re + 2) 0)
    have hK_ge : w.re + 2 ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    obtain ⟨C, _, hC⟩ := gaussianSchwartz.decay K 0
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (max C 1)).mono'
      (hcont.mono (Set.Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu1 : 1 < u) ↦ ?_)
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hsch := hC u
    simp only [Real.norm_eq_abs, abs_of_pos hu0, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_zero, gaussianSchwartz_apply] at hsch
    rw [← Real.rpow_natCast u K] at hsch
    have hexp_bd : ‖Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)‖ ≤ (max C 1) * u ^ (-(K : ℝ)) := by
      rw [Real.rpow_neg hu0.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hu0 K), mul_comm,
        show -(Real.pi : ℂ) * (u : ℂ) ^ 2 = -Real.pi * (u : ℂ) ^ 2 by ring]
      exact hsch.trans (le_max_left C 1)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    calc ‖Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)‖ * u ^ w.re
        ≤ ((max C 1) * u ^ (-(K : ℝ))) * u ^ w.re :=
          mul_le_mul_of_nonneg_right hexp_bd (Real.rpow_nonneg hu0.le _)
      _ = (max C 1) * u ^ (w.re - (K : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hu0]; ring_nf
      _ ≤ (max C 1) * u ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)) (by positivity)

/-- Integration-by-parts identity expressing $\widehat{\eta}(1 - \rho) / \rho$ as a Gaussian
integral for $\rho \neq 0$ with $\mathrm{Re}\,\rho < 3$:
$$\frac{\widehat{\eta}(1 - \rho)}{\rho} =
  -4\pi \int_0^\infty e^{-\pi u^2} u^{2 - \rho}\,du.$$ -/
theorem mellin_liEta_one_sub_div_eq_gaussian_integral {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ3 : ρ.re < 3) :
    mellin liEta (1 - ρ) / ρ =
      -4 * (Real.pi : ℂ) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
  let u_fn : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-ρ)
  let u'_fn : ℝ → ℂ := fun t ↦ -ρ * (t : ℂ) ^ (-ρ - 1)
  have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u_fn (u'_fn t) t := fun t ht ↦ by
    simpa [u_fn, u'_fn] using (Complex.hasStrictDerivAt_cpow_const (c := -ρ)
      (Or.inl (by simpa using ht : 0 < ((t : ℂ)).re))).hasDerivAt.comp_ofReal
  have hv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt liEtaPrim (liEta t) t :=
    fun t _ ↦ hasDerivAt_liEtaPrim t
  have huv_eq : ∀ t : ℝ, 0 < t →
      u_fn t * liEtaPrim t =
        ((-4 : ℂ) * (Real.pi : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * (t : ℂ) ^ (3 - ρ)) := fun t ht ↦ by
    dsimp [u_fn, liEtaPrim]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow : (t : ℂ) ^ (-ρ) * (t : ℂ) ^ 3 = (t : ℂ) ^ (3 - ρ) := by
      rw [← Complex.cpow_natCast (t : ℂ) 3, ← Complex.cpow_add _ _ ht0]
      congr 1; push_cast; ring
    calc (t : ℂ) ^ (-ρ) * (((-4 : ℂ) * (Real.pi : ℂ) * (t : ℂ) ^ 3) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
        = ((-4 : ℂ) * (Real.pi : ℂ)) * (((t : ℂ) ^ (-ρ) * (t : ℂ) ^ 3) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) := by ring
      _ = ((-4 : ℂ) * (Real.pi : ℂ)) *
            (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * (t : ℂ) ^ (3 - ρ)) := by
          rw [hpow, mul_comm ((t : ℂ) ^ (3 - ρ))]
  have hu'v_eq : ∀ t : ℝ, 0 < t →
      u'_fn t * liEtaPrim t =
        (4 * (Real.pi : ℂ) * ρ) *
          (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * (t : ℂ) ^ (2 - ρ)) := fun t ht ↦ by
    dsimp [u'_fn, liEtaPrim]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow : (t : ℂ) ^ (-ρ - 1) * (t : ℂ) ^ 3 = (t : ℂ) ^ (2 - ρ) := by
      rw [← Complex.cpow_natCast (t : ℂ) 3, ← Complex.cpow_add _ _ ht0]
      congr 1; push_cast; ring
    calc -ρ * (t : ℂ) ^ (-ρ - 1) * (((-4 : ℂ) * (Real.pi : ℂ) * (t : ℂ) ^ 3) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
        = (4 * (Real.pi : ℂ) * ρ) * (((t : ℂ) ^ (-ρ - 1) * (t : ℂ) ^ 3) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) := by ring
      _ = (4 * (Real.pi : ℂ) * ρ) *
            (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * (t : ℂ) ^ (2 - ρ)) := by
          rw [hpow, mul_comm ((t : ℂ) ^ (2 - ρ))]
  have huv' : IntegrableOn (u_fn * liEta) (Set.Ioi 0) := by
    have hm := mellinConvergent_liEta (s := 1 - ρ) (by simp; linarith)
    refine hm.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [u_fn, smul_eq_mul, sub_sub_cancel_left]
  have hu'v : IntegrableOn (u'_fn * liEtaPrim) (Set.Ioi 0) := by
    have hg : IntegrableOn (fun u : ℝ ↦ (4 * (Real.pi : ℂ) * ρ) *
        (Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ))) (Set.Ioi 0) :=
      (integrableOn_gaussian_mul_cpow (w := 2 - ρ) (by simp; linarith)).const_mul _
    exact hg.congr_fun (fun t ht ↦ (hu'v_eq t ht).symm) measurableSet_Ioi
  have hnorm_neg4pi : ‖((-4 : ℂ) * (Real.pi : ℂ))‖ = 4 * Real.pi := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have h_zero : Tendsto (u_fn * liEtaPrim) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcont0 : ContinuousAt (fun t : ℝ ↦ (4 * Real.pi) * t ^ (3 - ρ.re)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (3 - ρ.re) (Or.inr (by linarith)))
    have hrpow : Tendsto (fun t : ℝ ↦ (4 * Real.pi) * t ^ (3 - ρ.re)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ ↦ (4 * Real.pi) * t ^ (3 - ρ.re)) (𝓝[>] 0)
          (𝓝 ((4 * Real.pi) * (0 : ℝ) ^ (3 - ρ.re))) :=
        hcont0.tendsto.mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow (by linarith : 3 - ρ.re ≠ 0), mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Pi.mul_apply]
    rw [huv_eq t ht, norm_mul, hnorm_neg4pi, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, show (3 - ρ).re = 3 - ρ.re by simp]
    have hexp_le : ‖Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)‖ ≤ 1 := by
      rw [show -(Real.pi : ℂ) * (t : ℂ) ^ 2 = ((-Real.pi * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hexp_le) (by positivity)
  have h_infty : Tendsto (u_fn * liEtaPrim) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let K : ℕ := Nat.ceil (max (4 - ρ.re) 1)
    have hK_ge : 4 - ρ.re ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    obtain ⟨C, _, hC⟩ := gaussianSchwartz.decay K 0
    have hrpow : Tendsto (fun t : ℝ ↦ (4 * Real.pi * max C 1) * t ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul (4 * Real.pi * max C 1)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    dsimp only [Pi.mul_apply]
    rw [huv_eq t ht0, norm_mul, hnorm_neg4pi, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (3 - ρ).re = 3 - ρ.re by simp]
    have hsch := hC t
    simp only [Real.norm_eq_abs, abs_of_pos ht0, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_zero, gaussianSchwartz_apply] at hsch
    rw [← Real.rpow_natCast t K] at hsch
    have hexp_bd : ‖Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)‖ ≤ (max C 1) * t ^ (-(K : ℝ)) := by
      rw [Real.rpow_neg ht0.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht0 K), mul_comm,
        show -(Real.pi : ℂ) * (t : ℂ) ^ 2 = -Real.pi * (t : ℂ) ^ 2 by ring]
      exact hsch.trans (le_max_left C 1)
    calc (4 * Real.pi) * (‖Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)‖ * t ^ (3 - ρ.re))
        ≤ (4 * Real.pi) * (((max C 1) * t ^ (-(K : ℝ))) * t ^ (3 - ρ.re)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_bd (Real.rpow_nonneg ht0.le _)) (by positivity)
      _ = (4 * Real.pi * max C 1) * (t ^ (-(K : ℝ)) * t ^ (3 - ρ.re)) := by ring
      _ = (4 * Real.pi * max C 1) * t ^ (3 - ρ.re - (K : ℝ)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
      _ ≤ (4 * Real.pi * max C 1) * t ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) (by positivity)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hlhs : (∫ t in Set.Ioi (0 : ℝ), u_fn t * liEta t) = mellin liEta (1 - ρ) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [u_fn, smul_eq_mul, sub_sub_cancel_left]
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), u'_fn t * liEtaPrim t) =
      (4 * (Real.pi : ℂ) * ρ) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hu'v_eq t ht
  rw [hlhs, hrhs, sub_zero, zero_sub] at hibp
  rw [hibp]
  field_simp [hρ0]

/-! ### 2. Integral Representation of $Z^{-1}F_\rho$ and its Fourier Transform -/

private lemma norm_liEta_mul_cpow_le {Cη : ℝ}
    (hCη : ∀ z : ℝ, 0 < z → ‖liEta z‖ ≤ Cη * z ^ (-(3 : ℕ) : ℝ))
    {ρ : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ‖liEta (a * t) * (t : ℂ) ^ (ρ - 1)‖ ≤ (Cη * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
  have hat : 0 < a * t := mul_pos ha ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, show (ρ - 1).re = ρ.re - 1 by simp]
  have hb := hCη (a * t) hat
  rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num] at hb
  calc ‖liEta (a * t)‖ * t ^ (ρ.re - 1)
      ≤ (Cη * (a * t) ^ (-3 : ℝ)) * t ^ (ρ.re - 1) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _)
    _ = (Cη * a ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by
        rw [Real.mul_rpow ha.le ht.le]; ring
    _ = (Cη * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
        rw [← Real.rpow_add ht]; congr 2; ring

/-- Integral representation $Z^{-1}F_\rho(y) = \int_1^\infty \eta(ty) t^{\rho - 1}\,dt$ for every
$\rho$ with $\mathrm{Re}\,\rho < 2$ and $y > 0$. -/
theorem zetaInv_eigenfunctionF_pos {ρ : ℂ} (hρ2 : ρ.re < 2) {y : ℝ} (hy : 0 < y) :
    zetaInv (eigenfunctionF ρ) y =
      ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1) := by
  obtain ⟨Cη, hCη_pos, hCη⟩ := norm_liEta_le_inv_rpow 3
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
  have hF_sum : ∀ x : ℝ, 0 < x →
      eigenfunctionF ρ x =
        ∑' n : ℕ+, ∫ t in Set.Ioi (1 : ℝ), liEta ((n : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1) := by
    intro x hx
    rw [eigenfunctionF_apply_pos ρ hx]
    have h_int : ∀ n : ℕ+, IntegrableOn
        (fun t : ℝ ↦ liEta ((n : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) := by
      intro n
      have hcont : ContinuousOn
          (fun t : ℝ ↦ liEta ((n : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) :=
        (continuous_liEta.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).continuousOn.mul
          ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
            (Set.Ioi_subset_Ioi zero_le_one))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      refine (hrpow_int.const_mul (Cη * ((n : ℝ) * x) ^ (-3 : ℝ))).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
      have heq_arg : (n : ℝ) * (t * x) = ((n : ℝ) * x) * t := by ring
      rw [heq_arg]
      exact norm_liEta_mul_cpow_le hCη (mul_pos hn_pos hx) (zero_lt_one.trans ht)
    have h_sum_norm : Summable (fun n : ℕ+ ↦
        ∫ t in Set.Ioi (1 : ℝ), ‖liEta ((n : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)‖) := by
      let I₀ : ℝ := ∫ t in Set.Ioi (1 : ℝ), t ^ (ρ.re - 4)
      have hsum_n : Summable (fun n : ℕ+ ↦ (Cη * x ^ (-3 : ℝ) * I₀) * (n : ℝ) ^ (-3 : ℝ)) :=
        (summable_pnat_rpow_neg_two.of_nonneg_of_le
          (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (fun n ↦ Real.rpow_le_rpow_of_exponent_le
            (Nat.one_le_cast.mpr n.pos) (by norm_num))).mul_left _
      refine hsum_n.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hmono : (∫ t in Set.Ioi (1 : ℝ), ‖liEta ((n : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)‖) ≤
          ∫ t in Set.Ioi (1 : ℝ), (Cη * ((n : ℝ) * x) ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
        refine setIntegral_mono_on (h_int n).norm
          (hrpow_int.const_mul _) measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
        have heq_arg : (n : ℝ) * (t * x) = ((n : ℝ) * x) * t := by ring
        rw [heq_arg]
        exact norm_liEta_mul_cpow_le hCη (mul_pos hn_pos hx) (zero_lt_one.trans ht)
      refine hmono.trans_eq ?_
      rw [integral_const_mul, Real.mul_rpow hn_pos.le hx.le]
      dsimp [I₀]; ring
    have htsum := integral_tsum_of_summable_integral_norm h_int h_sum_norm
    rw [htsum]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have htx : 0 < t * x := mul_pos (zero_lt_one.trans ht) hx
    rw [zetaOp_apply_pos htx, ← tsum_mul_right]
  let J : ℕ+ → ℂ := fun k ↦ ∫ t in Set.Ioi (1 : ℝ), liEta ((k : ℝ) * (t * y)) * (t : ℂ) ^ (ρ - 1)
  have hJ_bd : ∀ k : ℕ+, ‖J k‖ ≤
      (Cη * y ^ (-3 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (ρ.re - 4)) * (k : ℝ) ^ (-3 : ℝ) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    refine (norm_integral_le_of_norm_le (hrpow_int.const_mul (Cη * ((k : ℝ) * y) ^ (-3 : ℝ)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)).trans_eq ?_
    · have heq_arg : (k : ℝ) * (t * y) = ((k : ℝ) * y) * t := by ring
      rw [heq_arg]
      exact norm_liEta_mul_cpow_le hCη (mul_pos hk_pos hy) (zero_lt_one.trans ht)
    · rw [integral_const_mul, Real.mul_rpow hk_pos.le hy.le]; ring
  let g : ℕ+ × ℕ+ → ℂ := fun p ↦ (ArithmeticFunction.moebius p.1 : ℂ) * J (p.1 * p.2)
  let CJ : ℝ := Cη * y ^ (-3 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (ρ.re - 4)
  have hCJ_nonneg : 0 ≤ CJ :=
    mul_nonneg (mul_nonneg hCη_pos.le (Real.rpow_nonneg hy.le _))
      (setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
        Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hg_sum : Summable g := by
    have hprod : Summable (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ)) :=
      Summable.mul_of_nonneg summable_pnat_rpow_neg_two summable_pnat_rpow_neg_two
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine (hprod.mul_left CJ).of_norm_bounded fun p ↦ ?_
    dsimp [g]
    rw [norm_mul]
    have hmoeb : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases ArithmeticFunction.moebius_eq_or p.1 with h | h | h <;> simp [h]
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr p.1.pos
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr p.2.pos
    have h1 := hJ_bd (p.1 * p.2)
    rw [PNat.mul_coe, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h1
    calc ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ * ‖J (p.1 * p.2)‖
        ≤ 1 * (CJ * ((p.1 : ℝ) ^ (-3 : ℝ) * (p.2 : ℝ) ^ (-3 : ℝ))) :=
          mul_le_mul hmoeb h1 (norm_nonneg _) zero_le_one
      _ ≤ CJ * ((p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
              (Real.rpow_le_rpow_of_exponent_le hp2 (by norm_num))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            hCJ_nonneg
  have hiter : zetaInv (eigenfunctionF ρ) y = ∑' p : ℕ+ × ℕ+, g p := by
    rw [zetaInv_apply_pos hy, hg_sum.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    have hmy : 0 < (m : ℝ) * y := mul_pos (Nat.cast_pos.mpr m.pos) hy
    rw [hF_sum ((m : ℝ) * y) hmy, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [g, J]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2
    rw [Nat.cast_mul]
    ring
  rw [hiter, ← sigmaAntidiagonalEquivProd.tsum_eq g]
  have hsig_sum : Summable (fun c : (Σ k : ℕ+, (k : ℕ).divisorsAntidiagonal) ↦
      g (sigmaAntidiagonalEquivProd c)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hg_sum
  rw [hsig_sum.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  have hfactor_eq : ∀ (k : ℕ+) (d : {z // z ∈ (k : ℕ).divisorsAntidiagonal}),
      g (sigmaAntidiagonalEquivProd ⟨k, d⟩) =
        (ArithmeticFunction.moebius d.1.1 : ℂ) * J k := by
    intro k d
    have hmul_eq : (sigmaAntidiagonalEquivProd ⟨k, d⟩).1 *
        (sigmaAntidiagonalEquivProd ⟨k, d⟩).2 = k := by
      apply PNat.eq
      exact (Nat.mem_divisorsAntidiagonal.mp d.2).1
    dsimp only [g]
    rw [hmul_eq]
    rfl
  rw [tsum_eq_single (1 : ℕ+)]
  · simp only [tsum_fintype]
    simp_rw [hfactor_eq 1]
    rw [Finset.univ_eq_attach,
      ((1 : ℕ+) : ℕ).divisorsAntidiagonal.sum_attach
        (fun z : ℕ × ℕ ↦ (ArithmeticFunction.moebius z.1 : ℂ) * J 1),
      show ((1 : ℕ+) : ℕ).divisorsAntidiagonal = {(1, 1)} from Nat.divisorsAntidiagonal_one,
      Finset.sum_singleton]
    simp [J]
  · intro k hk1
    simp only [tsum_fintype]
    simp_rw [hfactor_eq k]
    rw [Finset.univ_eq_attach,
      (k : ℕ).divisorsAntidiagonal.sum_attach
        (fun z : ℕ × ℕ ↦ (ArithmeticFunction.moebius z.1 : ℂ) * J k),
      ← Finset.sum_mul]
    have hmoeb_zero : (∑ z ∈ (k : ℕ).divisorsAntidiagonal,
        (ArithmeticFunction.moebius z.1 : ℂ)) = 0 := by
      have hconv : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) k = (1 : ArithmeticFunction ℂ) k :=
        congrArg (fun f : ArithmeticFunction ℂ ↦ f k) ArithmeticFunction.coe_moebius_mul_coe_zeta
      have hone_k : (1 : ArithmeticFunction ℂ) k = 0 := by
        have hne1 : (k : ℕ) ≠ 1 := PNat.coe_injective.ne hk1
        simp [hne1]
      rw [ArithmeticFunction.mul_apply, hone_k] at hconv
      rw [← hconv]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_mul : z.1 * z.2 = (k : ℕ) := (Nat.mem_divisorsAntidiagonal.mp hz).1
      have hz2_ne : z.2 ≠ 0 := fun h0 ↦ k.ne_zero (by rw [← hz_mul, h0, mul_zero])
      simp [ArithmeticFunction.zeta_apply, hz2_ne]
    rw [hmoeb_zero, zero_mul]

/-- Fourier transform formula for $Z^{-1}F_\rho$: for every nontrivial zero $\rho$ of $\zeta$ and
every $v \in \mathbb{R}$,
$$\mathfrak{F} Z^{-1}F_\rho(v) = \int_1^\infty \eta\left(\frac{v}{u}\right) u^{\rho - 2}\,du.$$ -/
theorem fourier2Pi_zetaInv_eigenfunctionF {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (v : ℝ) :
    fourier2Pi (zetaInv (eigenfunctionF ρ)) v =
      ∫ u in Set.Ioi (1 : ℝ), liEta (v / u) * (u : ℂ) ^ (ρ - 2) := by
  obtain ⟨_, hρ0, hρ1⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
  have hF : IsHMinus (eigenfunctionF ρ) := eigenfunctionF_mem_HMinus hρ
  have hint : Integrable (zetaInv (eigenfunctionF ρ)) volume := integrable_zetaInv_of_isHMinus hF
  rw [fourier2Pi_even (zetaInv_neg _) hint v]
  let K : ℝ × ℝ → ℂ := fun p ↦
    2 * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1) *
      (Real.cos (2 * Real.pi * p.1 * v) : ℂ))
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hcont : ContinuousOn K ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (1 : ℝ))) := by
      refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · refine (continuous_liEta.comp (continuous_snd.mul continuous_fst)).continuousOn.mul ?_
        exact (contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.comp continuous_snd.continuousOn
          fun p hp ↦ zero_lt_one.trans hp.2
      · exact (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp
            ((continuous_const.mul continuous_fst).mul continuous_const))).continuousOn
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  let β : ℝ := (ρ.re + 1) / 2
  have hβ0 : 0 ≤ β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hρβ : ρ.re - 1 - β < -1 := by dsimp [β]; linarith
  obtain ⟨Cβ, hCβ_pos, hCβ⟩ := norm_liEta_le_rpow_neg hβ0
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_liEta_le_inv_rpow 2
  let d₁ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator fun y ↦ 2 * Cβ * y ^ (-β)
  let e₁ : ℝ → ℝ := fun u ↦ u ^ (ρ.re - 1 - β)
  let d₂ : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun y ↦ 2 * C₂ * y ^ (-2 : ℝ)
  let e₂ : ℝ → ℝ := fun u ↦ u ^ (ρ.re - 3)
  have hd₁_int : IntegrableOn d₁ (Set.Ioi 0) := by
    have hfull : Integrable d₁ volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (integrableOn_Ioc_rpow_of_gt zero_le_one (by linarith : -1 < -β)).const_mul (2 * Cβ)
    exact hfull.integrableOn
  have he₁_int : IntegrableOn e₁ (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hρβ zero_lt_one
  have hd₂_int : IntegrableOn d₂ (Set.Ioi 0) := by
    have hfull : Integrable d₂ volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (2 * C₂)
    exact hfull.integrableOn
  have he₂_int : IntegrableOn e₂ (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : ρ.re - 3 < -1) zero_lt_one
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ d₁ p.1 * e₁ p.2 + d₂ p.1 * e₂ p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
      (hd₁_int.mul_prod he₁_int).add (hd₂_int.mul_prod he₂_int)
    refine hdom.mono' hK_meas ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      fun p ⟨(hy : 0 < p.1), (hu : 1 < p.2)⟩ ↦ ?_
    have hu0 : 0 < p.2 := zero_lt_one.trans hu
    have huy : 0 < p.2 * p.1 := mul_pos hu0 hy
    dsimp [K]
    rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0, show (ρ - 1).re = ρ.re - 1 by simp,
      Complex.norm_real, Real.norm_eq_abs]
    have hcos_le : |Real.cos (2 * Real.pi * p.1 * v)| ≤ 1 := Real.abs_cos_le_one _
    have hbase : 2 * (‖liEta (p.2 * p.1)‖ * p.2 ^ (ρ.re - 1) *
        |Real.cos (2 * Real.pi * p.1 * v)|) ≤
        2 * (‖liEta (p.2 * p.1)‖ * p.2 ^ (ρ.re - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu0.le _)) hcos_le)
        (by norm_num)
    refine hbase.trans ?_
    rcases le_or_gt p.1 1 with hy1 | hy1
    · have hmem1 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy, hy1⟩
      have hnot2 : p.1 ∉ Set.Ioi (1 : ℝ) := not_lt.mpr hy1
      dsimp only [d₁, e₁, d₂, e₂]
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2, zero_mul, add_zero]
      calc 2 * (‖liEta (p.2 * p.1)‖ * p.2 ^ (ρ.re - 1))
          ≤ 2 * ((Cβ * (p.2 * p.1) ^ (-β)) * p.2 ^ (ρ.re - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hCβ _ huy) (Real.rpow_nonneg hu0.le _)) (by norm_num)
        _ = (2 * Cβ * p.1 ^ (-β)) * (p.2 ^ (-β) * p.2 ^ (ρ.re - 1)) := by
            rw [Real.mul_rpow hu0.le hy.le]; ring
        _ = (2 * Cβ * p.1 ^ (-β)) * p.2 ^ (ρ.re - 1 - β) := by
            rw [← Real.rpow_add hu0]; congr 2; ring
    · have hnot1 : p.1 ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hy1.not_ge h.2
      have hmem2 : p.1 ∈ Set.Ioi (1 : ℝ) := hy1
      dsimp only [d₁, e₁, d₂, e₂]
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, zero_mul, zero_add]
      have hb2 := hC₂ (p.2 * p.1) huy
      rw [show (-(2 : ℕ) : ℝ) = -2 by norm_num] at hb2
      calc 2 * (‖liEta (p.2 * p.1)‖ * p.2 ^ (ρ.re - 1))
          ≤ 2 * ((C₂ * (p.2 * p.1) ^ (-2 : ℝ)) * p.2 ^ (ρ.re - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hu0.le _)) (by norm_num)
        _ = (2 * C₂ * p.1 ^ (-2 : ℝ)) * (p.2 ^ (-2 : ℝ) * p.2 ^ (ρ.re - 1)) := by
            rw [Real.mul_rpow hu0.le hy.le]; ring
        _ = (2 * C₂ * p.1 ^ (-2 : ℝ)) * p.2 ^ (ρ.re - 3) := by
            rw [← Real.rpow_add hu0]; congr 2; ring
  have hfub := MeasureTheory.integral_integral_swap (f := fun y u ↦ K (y, u)) hK_int
  have hLHS : 2 * (∫ y in Set.Ioi (0 : ℝ),
        zetaInv (eigenfunctionF ρ) y * Complex.cos (2 * Real.pi * (y : ℂ) * (v : ℂ))) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (1 : ℝ), K (y, u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [zetaInv_eigenfunctionF_pos (by linarith : ρ.re < 2) hy, ← integral_mul_const,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [K]
    have hcos_eq : Complex.cos (2 * Real.pi * (y : ℂ) * (v : ℂ)) =
        (Real.cos (2 * Real.pi * y * v) : ℂ) := by
      rw [Complex.ofReal_cos]; congr 1; push_cast; ring
    rw [hcos_eq]
  have hinner : ∀ u : ℝ, 1 < u →
      (∫ y in Set.Ioi (0 : ℝ), K (y, u)) = liEta (v / u) * (u : ℂ) ^ (ρ - 2) := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hpull : (∫ y in Set.Ioi (0 : ℝ), K (y, u)) =
        (u : ℂ) ^ (ρ - 1) *
          (2 * ∫ y in Set.Ioi (0 : ℝ),
            liEta (u * y) * Complex.cos (2 * Real.pi * (y : ℂ) * (v : ℂ))) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp [K]
      have hcos_eq : Complex.cos (2 * Real.pi * (y : ℂ) * (v : ℂ)) =
          (Real.cos (2 * Real.pi * y * v) : ℂ) := by
        rw [Complex.ofReal_cos]; congr 1; push_cast; ring
      rw [hcos_eq]
      ring
    have hf2 : 2 * (∫ y in Set.Ioi (0 : ℝ),
          liEta (u * y) * Complex.cos (2 * Real.pi * (y : ℂ) * (v : ℂ))) =
        fourier2Pi (fun y : ℝ ↦ liEta (u * y)) v := by
      have hev : ∀ y : ℝ, liEta (u * (-y)) = liEta (u * y) := fun y ↦ by
        rw [mul_neg, liEta_neg]
      have hint_u : Integrable (fun y : ℝ ↦ liEta (u * y)) volume := by
        have h : Integrable (liEtaSchwartz : ℝ → ℂ) volume := liEtaSchwartz.integrable
        have hcomp := h.comp_mul_left' hu0.ne'
        exact hcomp.congr (Eventually.of_forall fun y ↦ liEtaSchwartz_apply (u * y))
      exact (fourier2Pi_even hev hint_u v).symm
    have hscale_f : fourier2Pi (fun y : ℝ ↦ liEta (u * y)) v =
        (u : ℂ)⁻¹ * liEta (v / u) := by
      rw [fourier2Pi_def]
      have heven_int : (∫ y : ℝ, liEta (u * y) *
            Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (v : ℂ))) =
          (u : ℂ)⁻¹ * ∫ z : ℝ, liEta z *
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * ((v / u : ℝ) : ℂ)) := by
        have hcomp := Measure.integral_comp_mul_left
          (fun z : ℝ ↦ liEta z *
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * ((v / u : ℝ) : ℂ))) u
        rw [abs_of_pos (inv_pos.mpr hu0), Complex.real_smul, Complex.ofReal_inv] at hcomp
        rw [← hcomp]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        congr 2
        have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
        push_cast
        field_simp [hu_c]
      rw [heven_int, ← fourier2Pi_def, fourier2Pi_liEta (v / u)]
    rw [hpull, hf2, hscale_f]
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hpow : (u : ℂ) ^ (ρ - 1) * (u : ℂ)⁻¹ = (u : ℂ) ^ (ρ - 2) := by
      rw [show (u : ℂ)⁻¹ = (u : ℂ) ^ (-1 : ℂ) by
          rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
            Complex.cpow_natCast, pow_one],
        ← Complex.cpow_add _ _ hu_c]
      congr 1; ring
    calc (u : ℂ) ^ (ρ - 1) * ((u : ℂ)⁻¹ * liEta (v / u))
        = liEta (v / u) * ((u : ℂ) ^ (ρ - 1) * (u : ℂ)⁻¹) := by ring
      _ = liEta (v / u) * (u : ℂ) ^ (ρ - 2) := by rw [hpow]
  rw [hLHS, hfub]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hinner u hu

/-! ### 3. Proof of Lemma 2.2 and Theorem 1.2 -/

private lemma integral_Ioc_inv_substitution {g : ℝ → ℂ} :
    (∫ u in Set.Ioc (0 : ℝ) 1, g u) =
      ∫ w in Set.Ioi (1 : ℝ), ((w ^ (-2 : ℝ) : ℝ) : ℂ) * g w⁻¹ := by
  have himg : (fun w : ℝ ↦ w⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw1, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hw1), inv_lt_one_of_one_lt₀ hw1⟩
    · rintro ⟨hu0, hu1⟩
      exact ⟨u⁻¹, one_lt_inv₀ hu0 |>.mpr hu1, inv_inv u⟩
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f := fun w : ℝ ↦ w⁻¹) (f' := fun w : ℝ ↦ -(w ^ 2)⁻¹)
    (fun w (hw : 1 < w) ↦ (hasDerivAt_inv (zero_lt_one.trans hw).ne').hasDerivWithinAt)
    (fun w₁ _ w₂ _ h ↦ inv_injective h) g
  rw [himg, setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc] at hjac
  rw [hjac]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 1 < w) ↦ ?_
  have hw0 : 0 < w := zero_lt_one.trans hw
  rw [abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hw0), Complex.real_smul,
    show (w ^ 2)⁻¹ = w ^ (-2 : ℝ) by
      rw [Real.rpow_neg hw0.le, Real.rpow_two]]

/-- **Lemma 2.2**: for every nontrivial zero $\rho$ of $\zeta$,
$l \in \mathbb{N}$, and $x > 0$,
$$\delta_{l, F_\rho}(x) =
  \frac{\widehat{\eta}(1 - \rho)(l + 1/2)^\rho}{\rho x^\rho}
  - \int_0^{(l + 1/2)/x} \left(\int_1^\infty \eta(tu) u^{-\rho}\,du\right) dt.$$ -/
theorem lem2_2 {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    deltaF l (eigenfunctionF ρ) x =
      mellin liEta (1 - ρ) * ((l : ℂ) + 1 / 2) ^ ρ / (ρ * (x : ℂ) ^ ρ) -
        ∫ t in (0 : ℝ)..(((l : ℝ) + 1 / 2) / x),
          ∫ u in Set.Ioi (1 : ℝ), liEta (t * u) * (u : ℂ) ^ (-ρ) := by
  obtain ⟨_, hρ0, hρ1⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
  have hρ_ne : ρ ≠ 0 := by intro h; subst h; simp at hρ0
  have hF : IsHMinus (eigenfunctionF ρ) := eigenfunctionF_mem_HMinus hρ
  set A : ℝ := ((l : ℝ) + 1 / 2) / x
  have hA_pos : 0 < A := by positivity
  rw [lem2_1 hF l hx]
  have hsplit_pt : ∀ v : ℝ, 0 < v →
      fourier2Pi (zetaInv (eigenfunctionF ρ)) v =
        (v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ) -
          ∫ w in Set.Ioi (1 : ℝ), liEta (v * w) * (w : ℂ) ^ (-ρ) := by
    intro v hv
    rw [fourier2Pi_zetaInv_eigenfunctionF hρ v]
    have hm_inv : mellin (fun u : ℝ ↦ liEta (v / u)) (ρ - 1) =
        (v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ) := by
      have heq_fn : (fun u : ℝ ↦ liEta (v / u)) = fun u : ℝ ↦ liEta (v * u⁻¹) := by
        ext u; rw [div_eq_mul_inv]
      have h1 := mellin_comp_inv (fun t : ℝ ↦ liEta (v * t)) (ρ - 1)
      have h2 := mellin_comp_mul_left liEta (-(ρ - 1)) hv
      rw [show -(ρ - 1) = 1 - ρ by ring] at h1 h2
      rw [show -(1 - ρ) = ρ - 1 by ring, smul_eq_mul] at h2
      simpa [heq_fn] using h1.trans h2
    have hm_int : IntegrableOn (fun u : ℝ ↦ liEta (v / u) * (u : ℂ) ^ (ρ - 2)) (Set.Ioi 0) := by
      have hmc : MellinConvergent (fun u : ℝ ↦ liEta (v / u)) (ρ - 1) := by
        have hloc : LocallyIntegrableOn (fun u : ℝ ↦ liEta (v / u)) (Set.Ioi 0) :=
          (continuous_liEta.comp_continuousOn
            (continuousOn_const.div continuousOn_id fun u hu ↦
              (Set.mem_Ioi.mp hu).ne')).locallyIntegrableOn measurableSet_Ioi
        have htop : (fun u : ℝ ↦ liEta (v / u)) =O[atTop] (· ^ (-(2 : ℝ))) := by
          refine Asymptotics.IsBigO.of_bound
            ((8 * Real.pi * (Real.pi + 3 / 2)) * v ^ 2)
            ((eventually_ge_atTop (max v 1)).mono fun u hu ↦ ?_)
          have hu0 : 0 < u := (zero_lt_one.trans_le (le_max_right v 1)).trans_le hu
          have hvu0 : 0 ≤ v / u := div_nonneg hv.le hu0.le
          have hvu1 : v / u ≤ 1 := (div_le_one hu0).mpr ((le_max_left v 1).trans hu)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
          calc ‖liEta (v / u)‖
              ≤ (8 * Real.pi * (Real.pi + 3 / 2)) * (v / u) ^ 2 :=
                norm_liEta_le_sq_of_le_one hvu0 hvu1
            _ = ((8 * Real.pi * (Real.pi + 3 / 2)) * v ^ 2) * u ^ (-2 : ℝ) := by
                rw [div_pow, Real.rpow_neg hu0.le, Real.rpow_two]; ring
        obtain ⟨C₁, _, hC₁⟩ := norm_liEta_le_inv_rpow 1
        have hbot : (fun u : ℝ ↦ liEta (v / u)) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
          refine Asymptotics.IsBigO.of_bound (C₁ * v⁻¹)
            (Filter.Eventually.mono self_mem_nhdsWithin fun u (hu0 : 0 < u) ↦ ?_)
          rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg hu0.le]
          have hvu : 0 < v / u := div_pos hv hu0
          have hb := hC₁ (v / u) hvu
          rw [show (-(1 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg hvu.le, Real.rpow_one,
            inv_div] at hb
          calc ‖liEta (v / u)‖ ≤ C₁ * (u / v) := hb
            _ = (C₁ * v⁻¹) * u := by ring
        exact mellinConvergent_of_isBigO_rpow hloc htop (by simp; linarith) hbot (by simp; linarith)
      refine hmc.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [smul_eq_mul, mul_comm, show (ρ - 1) - 1 = ρ - 2 by ring]
    have hunion : (∫ u in Set.Ioi (0 : ℝ), liEta (v / u) * (u : ℂ) ^ (ρ - 2)) =
        (∫ u in Set.Ioc (0 : ℝ) 1, liEta (v / u) * (u : ℂ) ^ (ρ - 2)) +
          ∫ u in Set.Ioi (1 : ℝ), liEta (v / u) * (u : ℂ) ^ (ρ - 2) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hm_int.mono_set Set.Ioc_subset_Ioi_self)
        (hm_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))
    have hm_eq : (∫ u in Set.Ioi (0 : ℝ), liEta (v / u) * (u : ℂ) ^ (ρ - 2)) =
        mellin (fun u : ℝ ↦ liEta (v / u)) (ρ - 1) := by
      rw [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [smul_eq_mul, mul_comm, show (ρ - 1) - 1 = ρ - 2 by ring]
    have hIoc_eq : (∫ u in Set.Ioc (0 : ℝ) 1, liEta (v / u) * (u : ℂ) ^ (ρ - 2)) =
        ∫ w in Set.Ioi (1 : ℝ), liEta (v * w) * (w : ℂ) ^ (-ρ) := by
      rw [integral_Ioc_inv_substitution]
      refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 1 < w) ↦ ?_
      have hw0 : 0 < w := zero_lt_one.trans hw
      have hw_c : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
      have hwinv_c : ((w⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hw0.ne')
      have hinv_pow : ((w⁻¹ : ℝ) : ℂ) ^ (ρ - 2) = (w : ℂ) ^ (2 - ρ) := by
        rw [Complex.cpow_def_of_ne_zero hwinv_c, Complex.cpow_def_of_ne_zero hw_c,
          ← Complex.ofReal_log (inv_nonneg.mpr hw0.le), ← Complex.ofReal_log hw0.le,
          Real.log_inv]
        congr 1; push_cast; ring
      rw [div_inv_eq_mul, hinv_pow, Complex.ofReal_cpow hw0.le,
        show ((-2 : ℝ) : ℂ) = (-2 : ℂ) by norm_num]
      calc (w : ℂ) ^ (-2 : ℂ) * (liEta (v * w) * (w : ℂ) ^ (2 - ρ))
          = liEta (v * w) * ((w : ℂ) ^ (-2 : ℂ) * (w : ℂ) ^ (2 - ρ)) := by ring
        _ = liEta (v * w) * (w : ℂ) ^ (-ρ) := by
            rw [← Complex.cpow_add _ _ hw_c]; congr 2; ring
    rw [hm_eq, hm_inv, hIoc_eq] at hunion
    exact eq_sub_of_add_eq' hunion.symm
  have hint_f2 : IntervalIntegrable (fourier2Pi (zetaInv (eigenfunctionF ρ))) volume 0 A := by
    have hcont : Continuous (fourier2Pi (zetaInv (eigenfunctionF ρ))) := by
      have heq_f : fourier2Pi (zetaInv (eigenfunctionF ρ)) =
          fun y : ℝ ↦ 𝓕 (zetaInv (eigenfunctionF ρ)) (-y) :=
        funext (fourier2Pi_eq_fourierIntegral_neg _)
      rw [heq_f]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact Continuous.inner continuous_fst continuous_snd)
        (integrable_zetaInv_of_isHMinus hF)).comp continuous_neg
    exact hcont.intervalIntegrable 0 A
  have hint_first : IntervalIntegrable
      (fun v : ℝ ↦ (v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ)) volume 0 A := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hA_pos.le]
    have hc : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (ρ - 1)) (Set.Ioc 0 A) := by
      have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ (v : ℂ) ^ (ρ - 1))
          (volume.restrict (Set.Ioc 0 A)) :=
        ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
          Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
      exact (integrableOn_Ioc_rpow_of_gt hA_pos.le
        (show -1 < (ρ - 1).re by simp; linarith)).mono' hmeas
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v ⟨hv0, _⟩ ↦ by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0])
    exact hc.mul_const _
  have hint_second : IntervalIntegrable
      (fun v : ℝ ↦ ∫ w in Set.Ioi (1 : ℝ), liEta (v * w) * (w : ℂ) ^ (-ρ)) volume 0 A := by
    have hae : (fun v : ℝ ↦
          (v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ) -
            fourier2Pi (zetaInv (eigenfunctionF ρ)) v) =ᵐ[volume.restrict (Set.uIoc 0 A)]
        (fun v : ℝ ↦ ∫ w in Set.Ioi (1 : ℝ), liEta (v * w) * (w : ℂ) ^ (-ρ)) := by
      rw [Set.uIoc_of_le hA_pos.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v ⟨hv0, _⟩
      rw [hsplit_pt v hv0]
      ring
    exact (hint_first.sub hint_f2).congr_ae hae
  have hcongr_int : (∫ v in (0 : ℝ)..A, fourier2Pi (zetaInv (eigenfunctionF ρ)) v) =
      ∫ v in (0 : ℝ)..A,
        ((v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ) -
          ∫ w in Set.Ioi (1 : ℝ), liEta (v * w) * (w : ℂ) ^ (-ρ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    exact ae_of_all volume fun v hv ↦ by
      rw [Set.uIoc_of_le hA_pos.le] at hv
      exact hsplit_pt v hv.1
  have hfirst_eval : (∫ v in (0 : ℝ)..A, (v : ℂ) ^ (ρ - 1) * mellin liEta (1 - ρ)) =
      mellin liEta (1 - ρ) * ((l : ℂ) + 1 / 2) ^ ρ / (ρ * (x : ℂ) ^ ρ) := by
    rw [intervalIntegral.integral_mul_const,
      integral_cpow (Or.inl (show -1 < (ρ - 1).re by simp; linarith)),
      show ρ - 1 + 1 = ρ by ring, Complex.ofReal_zero, Complex.zero_cpow hρ_ne, sub_zero]
    have hnum_eq : (A : ℂ) ^ ρ = ((l : ℂ) + 1 / 2) ^ ρ / (x : ℂ) ^ ρ := by
      dsimp [A]
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hx.le]
      congr 1
      push_cast
      rfl
    rw [hnum_eq]
    have hx_pow_ne : (x : ℂ) ^ ρ ≠ 0 := by
      intro h0
      have hn := congrArg norm h0
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_zero] at hn
      exact (Real.rpow_pos_of_pos hx ρ.re).ne' hn
    field_simp [hρ_ne, hx_pow_ne]
  rw [hcongr_int, intervalIntegral.integral_sub hint_first hint_second, hfirst_eval]

private lemma double_integral_liEta_eval {ρ : ℂ} (hρ0 : 0 < ρ.re) {A : ℝ} (hA : 0 < A) :
    (∫ t in (0 : ℝ)..A, ∫ u in Set.Ioi (1 : ℝ), liEta (t * u) * (u : ℂ) ^ (-ρ)) =
      -4 * (Real.pi : ℂ) * (A : ℂ) ^ ρ *
        ∫ u in Set.Ioi A, Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
  let K : ℝ × ℝ → ℂ := fun p ↦ liEta (p.1 * p.2) * (p.2 : ℂ) ^ (-ρ)
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioc (0 : ℝ) A)).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hcont : ContinuousOn K ((Set.Ioc (0 : ℝ) A) ×ˢ (Set.Ioi (1 : ℝ))) :=
      (continuous_liEta.comp (continuous_fst.mul continuous_snd)).continuousOn.mul
        ((contDiffOn_ofReal_cpow_Ioi (-ρ)).continuousOn.comp continuous_snd.continuousOn
          fun _ hp ↦ zero_lt_one.trans hp.2)
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
  let δ : ℝ := min (ρ.re / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hρ0) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_rho : δ ≤ ρ.re / 2 := min_le_left _ _
  let β : ℝ := 1 - δ
  have hβ0 : 0 ≤ β := by dsimp [β]; linarith
  obtain ⟨Cβ, _, hCβ⟩ := norm_liEta_le_rpow_neg hβ0
  have ht_int : IntegrableOn (fun t : ℝ ↦ Cβ * t ^ (-β)) (Set.Ioc (0 : ℝ) A) :=
    (integrableOn_Ioc_rpow_of_gt hA.le (by dsimp [β]; linarith)).const_mul Cβ
  have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (-β - ρ.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by dsimp [β]; linarith) zero_lt_one
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioc (0 : ℝ) A)).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    refine (ht_int.mul_prod hu_int).mono' hK_meas ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioi)
      fun p ⟨⟨(ht0 : 0 < p.1), _⟩, (hu1 : 1 < p.2)⟩ ↦ ?_
    have hu0 : 0 < p.2 := zero_lt_one.trans hu1
    have htu : 0 < p.1 * p.2 := mul_pos ht0 hu0
    dsimp [K]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]
    calc ‖liEta (p.1 * p.2)‖ * p.2 ^ (-ρ.re)
        ≤ (Cβ * (p.1 * p.2) ^ (-β)) * p.2 ^ (-ρ.re) :=
          mul_le_mul_of_nonneg_right (hCβ _ htu) (Real.rpow_nonneg hu0.le _)
      _ = (Cβ * p.1 ^ (-β)) * (p.2 ^ (-β) * p.2 ^ (-ρ.re)) := by
          rw [Real.mul_rpow ht0.le hu0.le]; ring
      _ = (Cβ * p.1 ^ (-β)) * p.2 ^ (-β - ρ.re) := by
          rw [← Real.rpow_add hu0]; congr 1
  have hfub := MeasureTheory.integral_integral_swap (f := fun t u ↦ K (t, u)) hK_int
  rw [intervalIntegral.integral_of_le hA.le]
  change (∫ t in Set.Ioc (0 : ℝ) A, ∫ u in Set.Ioi (1 : ℝ), K (t, u)) = _
  rw [hfub]
  have hinner : ∀ u : ℝ, 1 < u →
      (∫ t in Set.Ioc (0 : ℝ) A, K (t, u)) =
        (-4 * (Real.pi : ℂ) * (A : ℂ) ^ 3) *
          (Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) := by
    intro u hu1
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    dsimp [K]
    rw [← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_mul_const]
    have hsub : (∫ t in (0 : ℝ)..A, liEta (t * u)) =
        (u : ℂ)⁻¹ * ∫ w in (0 : ℝ)..(A * u), liEta w := by
      have hmul := intervalIntegral.smul_integral_comp_mul_right liEta u (a := 0) (b := A)
      rw [zero_mul, Complex.real_smul] at hmul
      calc (∫ t in (0 : ℝ)..A, liEta (t * u))
          = (u : ℂ)⁻¹ * ((u : ℂ) * ∫ t in (0 : ℝ)..A, liEta (t * u)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu_c, one_mul]
        _ = (u : ℂ)⁻¹ * ∫ w in (0 : ℝ)..(A * u), liEta w := by rw [hmul]
    rw [hsub, integral_zero_to_liEta (A * u)]
    dsimp [liEtaPrim]
    have hpow : (u : ℂ)⁻¹ * ((u : ℂ) ^ 3 * (u : ℂ) ^ (-ρ)) = (u : ℂ) ^ (2 - ρ) := by
      rw [show (u : ℂ)⁻¹ = (u : ℂ) ^ (-1 : ℂ) by
          rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
            Complex.cpow_natCast, pow_one],
        ← Complex.cpow_natCast (u : ℂ) 3, ← Complex.cpow_add _ _ hu_c,
        ← Complex.cpow_add _ _ hu_c]
      congr 1; push_cast; ring
    have hAu_cube : ((A * u : ℝ) : ℂ) ^ 3 = (A : ℂ) ^ 3 * (u : ℂ) ^ 3 := by
      rw [Complex.ofReal_mul A u, mul_pow]
    calc (u : ℂ)⁻¹ * (((-4 : ℂ) * (Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 3) *
            Complex.exp (-Real.pi * ((A * u : ℝ) : ℂ) ^ 2)) * (u : ℂ) ^ (-ρ)
        = (u : ℂ)⁻¹ * (((-4 : ℂ) * (Real.pi : ℂ) * ((A : ℂ) ^ 3 * (u : ℂ) ^ 3)) *
            Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2)) * (u : ℂ) ^ (-ρ) := by
          rw [hAu_cube]
      _ = (-4 * (Real.pi : ℂ) * (A : ℂ) ^ 3) *
            (Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) *
              ((u : ℂ)⁻¹ * ((u : ℂ) ^ 3 * (u : ℂ) ^ (-ρ)))) := by ring
      _ = (-4 * (Real.pi : ℂ) * (A : ℂ) ^ 3) *
            (Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) := by
          rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hinner u hu, integral_const_mul]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun w : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ)) 1 hA
  rw [mul_one, Complex.real_smul, Complex.ofReal_inv] at hscale
  have hA_c : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hpull : (∫ u in Set.Ioi (1 : ℝ),
        Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) =
      (A : ℂ) ^ (ρ - 3) *
        ∫ w in Set.Ioi A, Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ) := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * ((A * x : ℝ) : ℂ) ^ 2) * ((A * x : ℝ) : ℂ) ^ (2 - ρ)) =
        (A : ℂ) ^ (2 - ρ) *
          ∫ u in Set.Ioi (1 : ℝ),
            Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      rw [Complex.ofReal_mul A u, Complex.mul_cpow_ofReal_nonneg hA.le (zero_lt_one.trans hu).le]
      ring
    rw [hcongr] at hscale
    calc (∫ u in Set.Ioi (1 : ℝ),
            Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ))
        = (A : ℂ) ^ (ρ - 2) * ((A : ℂ) ^ (2 - ρ) *
            ∫ u in Set.Ioi (1 : ℝ),
              Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) := by
          rw [← mul_assoc, ← Complex.cpow_add _ _ hA_c,
            show (ρ - 2) + (2 - ρ) = 0 by ring, Complex.cpow_zero, one_mul]
      _ = (A : ℂ) ^ (ρ - 2) * ((A : ℂ)⁻¹ *
            ∫ w in Set.Ioi A,
              Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ)) := by
          rw [hscale]
      _ = (A : ℂ) ^ (ρ - 3) *
            ∫ w in Set.Ioi A,
              Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ) := by
          rw [← mul_assoc, show (A : ℂ)⁻¹ = (A : ℂ) ^ (-1 : ℂ) by
              rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
                Complex.cpow_natCast, pow_one],
            ← Complex.cpow_add _ _ hA_c]
          congr 2; ring
  rw [hpull]
  have hA_pow : (A : ℂ) ^ 3 * (A : ℂ) ^ (ρ - 3) = (A : ℂ) ^ ρ := by
    rw [← Complex.cpow_natCast (A : ℂ) 3, ← Complex.cpow_add _ _ hA_c]
    congr 1; push_cast; ring
  calc (-4 * (Real.pi : ℂ) * (A : ℂ) ^ 3) *
        ((A : ℂ) ^ (ρ - 3) *
          ∫ w in Set.Ioi A, Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ))
      = (-4 * (Real.pi : ℂ)) * (((A : ℂ) ^ 3 * (A : ℂ) ^ (ρ - 3)) *
          ∫ w in Set.Ioi A, Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ)) := by
        ring
    _ = -4 * (Real.pi : ℂ) * (A : ℂ) ^ ρ *
          ∫ w in Set.Ioi A, Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ) := by
        rw [hA_pow]; ring

/-- First explicit formula of **Theorem 1.2**: for every nontrivial zero $\rho$
of $\zeta$, $l \in \mathbb{N}$, and $x > 0$,
$$\delta_{l, F_\rho}(x) =
  \frac{\widehat{\eta}(1 - \rho)(l + 1/2)^\rho}{\rho x^\rho}
  + 4\pi \left(\frac{l + 1/2}{x}\right)^\rho
    \int_{(l + 1/2)/x}^\infty e^{-\pi u^2} u^{2 - \rho}\,du.$$ -/
theorem thm1_2_first {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    deltaF l (eigenfunctionF ρ) x =
      mellin liEta (1 - ρ) * ((l : ℂ) + 1 / 2) ^ ρ / (ρ * (x : ℂ) ^ ρ) +
        4 * (Real.pi : ℂ) * (((l : ℂ) + 1 / 2) / (x : ℂ)) ^ ρ *
          ∫ u in Set.Ioi (((l : ℝ) + 1 / 2) / x),
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
  obtain ⟨_, hρ0, _⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
  set A : ℝ := ((l : ℝ) + 1 / 2) / x
  have hA_pos : 0 < A := by positivity
  rw [lem2_2 hρ l hx, double_integral_liEta_eval hρ0 hA_pos]
  have hA_cast : (A : ℂ) = ((l : ℂ) + 1 / 2) / (x : ℂ) := by
    dsimp [A]; push_cast; rfl
  rw [hA_cast]
  ring

/-- Second explicit formula of **Theorem 1.2**: for every nontrivial zero $\rho$
of $\zeta$, $l \in \mathbb{N}$, and $x > 0$,
$$\delta_{l, F_\rho}(x) =
  -4\pi \left(\frac{l + 1/2}{x}\right)^3
    \int_0^1 u^{2 - \rho} e^{-\pi ((l + 1/2) u / x)^2}\,du.$$ -/
theorem thm1_2_second {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    deltaF l (eigenfunctionF ρ) x =
      -4 * (Real.pi : ℂ) * (((l : ℂ) + 1 / 2) / (x : ℂ)) ^ 3 *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ (2 - ρ) *
            Complex.exp (-(Real.pi : ℂ) * ((((l : ℂ) + 1 / 2) / (x : ℂ)) * (u : ℂ)) ^ 2) := by
  obtain ⟨_, hρ0, hρ1⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
  have hρ_ne : ρ ≠ 0 := by intro h; subst h; simp at hρ0
  set A : ℝ := ((l : ℝ) + 1 / 2) / x
  have hA_pos : 0 < A := by positivity
  have hA_c : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hA_cast : (A : ℂ) = ((l : ℂ) + 1 / 2) / (x : ℂ) := by
    dsimp [A]; push_cast; rfl
  rw [thm1_2_first hρ l hx, ← hA_cast]
  have hquot : mellin liEta (1 - ρ) * ((l : ℂ) + 1 / 2) ^ ρ / (ρ * (x : ℂ) ^ ρ) =
      (mellin liEta (1 - ρ) / ρ) * (A : ℂ) ^ ρ := by
    have hdiv_pow : (A : ℂ) ^ ρ = ((l : ℂ) + 1 / 2) ^ ρ / (x : ℂ) ^ ρ := by
      dsimp [A]
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hx.le]
      congr 1; push_cast; rfl
    rw [hdiv_pow]
    ring
  rw [hquot, mellin_liEta_one_sub_div_eq_gaussian_integral hρ_ne (by linarith : ρ.re < 3)]
  have hg_int := integrableOn_gaussian_mul_cpow (w := 2 - ρ) (by simp; linarith)
  have hsplit : (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) =
      (∫ u in Set.Ioc (0 : ℝ) A,
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) +
      ∫ u in Set.Ioi A,
        Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hA_pos.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set (Set.Ioi_subset_Ioi hA_pos.le))
  rw [hsplit]
  have hcancel : (-4 * (Real.pi : ℂ) *
        ((∫ u in Set.Ioc (0 : ℝ) A,
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ)) +
          ∫ u in Set.Ioi A,
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ))) * (A : ℂ) ^ ρ +
      4 * (Real.pi : ℂ) * (A : ℂ) ^ ρ *
        ∫ u in Set.Ioi A,
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) =
      -4 * (Real.pi : ℂ) * (A : ℂ) ^ ρ *
        ∫ u in (0 : ℝ)..A,
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) := by
    rw [intervalIntegral.integral_of_le hA_pos.le]
    ring
  rw [hcancel]
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (fun w : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (w : ℂ) ^ 2) * (w : ℂ) ^ (2 - ρ)) A (a := 0) (b := 1)
  rw [mul_zero, mul_one, Complex.real_smul] at hscale
  rw [← hscale]
  have hcongr : (∫ u in (0 : ℝ)..1,
        Complex.exp (-(Real.pi : ℂ) * ((A * u : ℝ) : ℂ) ^ 2) * ((A * u : ℝ) : ℂ) ^ (2 - ρ)) =
      (A : ℂ) ^ (2 - ρ) *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ (2 - ρ) * Complex.exp (-(Real.pi : ℂ) * ((A : ℂ) * (u : ℂ)) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [Complex.ofReal_mul A u, Complex.mul_cpow_ofReal_nonneg hA_pos.le hu.1.le]
    ring
  rw [hcongr]
  have hA_pow : (A : ℂ) ^ ρ * ((A : ℂ) * (A : ℂ) ^ (2 - ρ)) = (A : ℂ) ^ 3 := by
    calc (A : ℂ) ^ ρ * ((A : ℂ) * (A : ℂ) ^ (2 - ρ))
        = (A : ℂ) ^ ρ * ((A : ℂ) ^ (1 : ℂ) * (A : ℂ) ^ (2 - ρ)) := by rw [Complex.cpow_one]
      _ = (A : ℂ) ^ ρ * (A : ℂ) ^ (1 + (2 - ρ)) := by rw [← Complex.cpow_add _ _ hA_c]
      _ = (A : ℂ) ^ (ρ + (1 + (2 - ρ))) := by rw [← Complex.cpow_add _ _ hA_c]
      _ = (A : ℂ) ^ ((3 : ℕ) : ℂ) := by congr 1; push_cast; ring
      _ = (A : ℂ) ^ 3 := Complex.cpow_natCast (A : ℂ) 3
  calc -4 * (Real.pi : ℂ) * (A : ℂ) ^ ρ *
        ((A : ℂ) * ((A : ℂ) ^ (2 - ρ) *
          ∫ u in (0 : ℝ)..1,
            (u : ℂ) ^ (2 - ρ) * Complex.exp (-(Real.pi : ℂ) * ((A : ℂ) * (u : ℂ)) ^ 2)))
      = -4 * (Real.pi : ℂ) * ((A : ℂ) ^ ρ * ((A : ℂ) * (A : ℂ) ^ (2 - ρ))) *
          ∫ u in (0 : ℝ)..1,
            (u : ℂ) ^ (2 - ρ) * Complex.exp (-(Real.pi : ℂ) * ((A : ℂ) * (u : ℂ)) ^ 2) := by ring
    _ = -4 * (Real.pi : ℂ) * (A : ℂ) ^ 3 *
          ∫ u in (0 : ℝ)..1,
            (u : ℂ) ^ (2 - ρ) * Complex.exp (-(Real.pi : ℂ) * ((A : ℂ) * (u : ℂ)) ^ 2) := by
        rw [hA_pow]

/-- **Theorem 1.2**: combined statement of both explicit integral representations
of $\delta_{l, F_\rho}(x)$ for every nontrivial zero $\rho$ of $\zeta$, $l \in \mathbb{N}$, and
$x > 0$. -/
theorem thm1_2 {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    deltaF l (eigenfunctionF ρ) x =
      mellin liEta (1 - ρ) * ((l : ℂ) + 1 / 2) ^ ρ / (ρ * (x : ℂ) ^ ρ) +
        4 * (Real.pi : ℂ) * (((l : ℂ) + 1 / 2) / (x : ℂ)) ^ ρ *
          ∫ u in Set.Ioi (((l : ℝ) + 1 / 2) / x),
            Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 - ρ) ∧
    deltaF l (eigenfunctionF ρ) x =
      -4 * (Real.pi : ℂ) * (((l : ℂ) + 1 / 2) / (x : ℂ)) ^ 3 *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ (2 - ρ) *
            Complex.exp (-(Real.pi : ℂ) * ((((l : ℂ) + 1 / 2) / (x : ℂ)) * (u : ℂ)) ^ 2) :=
  ⟨thm1_2_first hρ l hx, thm1_2_second hρ l hx⟩

end Papers.arxiv_2404_11902

