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

public import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.HMinus

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.ExplicitDeltaFormula
import Papers.arxiv_2404_11902.FourierDirichletKernel
import Papers.arxiv_2404_11902.ZetaInvMellin

/-!
# Critical-Line Counterexample to the Unguarded Lemma 3.3

This module constructs a compiling counterexample (`lem3_3_counterexample`) showing that the
literal unguarded statement of Lemma 3.3 in Xian-Jin Li, *"On the spectrum of
a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`) — which omits the
condition $\mathrm{Re}\,\rho < 1/2$ — fails at the nontrivial critical-line zero
$\rho_0 = \text{riemannZetaCriticalLineZero } 0$ ($\mathrm{Re}\,\rho_0 = 1/2$).

## Main declarations

* `lem3_3_counterexample`: exhibits $l \ge 1$ such that the `L^2((0, \infty))` integral of the
  cotangent-defect term for $F_{\rho_0}$ diverges and the function fails to belong to
  `MemLp ... 2 (volume.restrict (Set.Ioi 0))`.

## Source correspondence

* `\label{lem3.3}` (`main.tex`, lines 331–334):
  `lem3_3_counterexample`.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Nonvanishing of $\widehat{\eta}(\rho_0)$ at the First Critical-Line Zero -/

private lemma isNontrivialZetaZero_criticalLineZero_zero :
    IsNontrivialZetaZero (riemannZetaCriticalLineZero 0) :=
  (isNontrivialZetaZero_iff_re_mem_Ioo _).mpr
    ⟨riemannZeta_criticalLineZero_eq_zero 0,
      by rw [riemannZetaCriticalLineZero_re]; norm_num,
      by rw [riemannZetaCriticalLineZero_re]; norm_num⟩

private lemma mellin_liEta_criticalLineZero_ne_zero :
    mellin liEta (riemannZetaCriticalLineZero 0) ≠ 0 := by
  set ρ : ℂ := riemannZetaCriticalLineZero 0
  have hρ_re : ρ.re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  have h1_sub_ne : 1 - ρ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hgauss := mellin_liEta_one_sub_div_eq_gaussian_integral (ρ := 1 - ρ) h1_sub_ne
    (by simp [hρ_re]; norm_num)
  rw [show 1 - (1 - ρ) = ρ by ring, show 2 - (1 - ρ) = 1 + ρ by ring] at hgauss
  have hz_re : 0 < (1 + ρ / 2).re := by simp [hρ_re]; norm_num
  have hGamma_eq : Complex.Gamma (1 + ρ / 2) =
      (2 * (Real.pi : ℂ) ^ (1 + ρ / 2)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (1 + ρ) := by
    rw [Complex.Gamma_eq_integral hz_re, Complex.GammaIntegral]
    let ψ : ℝ → ℝ := fun u ↦ Real.pi * u ^ 2
    have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext w
      simp only [Set.mem_image, Set.mem_Ioi, ψ]
      refine ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ mul_pos Real.pi_pos (sq_pos_of_pos hu), fun hw ↦ ?_⟩
      refine ⟨Real.sqrt (w / Real.pi), Real.sqrt_pos.mpr (div_pos hw Real.pi_pos), ?_⟩
      rw [Real.sq_sqrt (div_pos hw Real.pi_pos).le, mul_div_cancel₀ _ Real.pi_ne_zero]
    have hinj : Set.InjOn ψ (Set.Ioi 0) := fun u hu v hv huv ↦ by
      dsimp only [ψ] at huv
      have hsq : u ^ 2 = v ^ 2 := mul_left_cancel₀ Real.pi_ne_zero huv
      exact (sq_eq_sq₀ (Set.mem_Ioi.mp hu).le (Set.mem_Ioi.mp hv).le).mp hsq
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt ψ (2 * Real.pi * u) (Set.Ioi 0) u := fun u _ ↦
      (((hasDerivAt_pow 2 u).const_mul Real.pi).congr_deriv (by ring)).hasDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hderiv hinj
      (fun w : ℝ ↦ (Real.exp (-w) : ℂ) * (w : ℂ) ^ (1 + ρ / 2 - 1))
    rw [himg] at hcov
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hu_pos : 0 < u := hu
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hu20 : ((u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hu_pos).ne'
    have hpow_u : ((u ^ 2 : ℝ) : ℂ) ^ (ρ / 2) = (u : ℂ) ^ ρ := by
      rw [Complex.cpow_def_of_ne_zero hu20, Complex.cpow_def_of_ne_zero hu0,
        ← Complex.ofReal_log (sq_pos_of_pos hu_pos).le, Real.log_pow,
        ← Complex.ofReal_log hu_pos.le]
      congr 1; push_cast; ring
    have hpow_piu : ((Real.pi * u ^ 2 : ℝ) : ℂ) ^ (1 + ρ / 2 - 1) =
        (Real.pi : ℂ) ^ (ρ / 2) * (u : ℂ) ^ ρ := by
      rw [show (1 + ρ / 2 - 1 : ℂ) = ρ / 2 by ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg u), hpow_u]
    have hpow_pi1 : (Real.pi : ℂ) * (Real.pi : ℂ) ^ (ρ / 2) = (Real.pi : ℂ) ^ (1 + ρ / 2) := by
      nth_rw 1 [← Complex.cpow_one (Real.pi : ℂ)]
      rw [← Complex.cpow_add _ _ hpi0]
    have hpow_u1 : (u : ℂ) * (u : ℂ) ^ ρ = (u : ℂ) ^ (1 + ρ) := by
      nth_rw 1 [← Complex.cpow_one (u : ℂ)]
      rw [← Complex.cpow_add _ _ hu0]
    dsimp only [ψ]
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi * u), Complex.real_smul,
      Complex.ofReal_exp, hpow_piu, show (-(Real.pi * u ^ 2) : ℝ) = -Real.pi * u ^ 2 by ring,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast
    calc (2 * (Real.pi : ℂ) * (u : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * ((Real.pi : ℂ) ^ (ρ / 2) * (u : ℂ) ^ ρ))
        = 2 * ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (ρ / 2)) *
            (Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * ((u : ℂ) * (u : ℂ) ^ ρ)) := by ring
      _ = 2 * (Real.pi : ℂ) ^ (1 + ρ / 2) *
            (Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (1 + ρ)) := by
          rw [hpow_pi1, hpow_u1]
  have hint_ne : (∫ u in Set.Ioi (0 : ℝ),
      Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (1 + ρ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hGamma_eq
    exact Complex.Gamma_ne_zero_of_re_pos hz_re hGamma_eq
  intro hm0
  rw [hm0, zero_div] at hgauss
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hint_ne ((mul_eq_zero.mp hgauss.symm).resolve_left (mul_ne_zero (by norm_num) hpi_ne))

/-! ### 2. Asymptotic Expansion and Integrability of the Defect Integral -/

private noncomputable def counterexampleIntegrand (ρ : ℂ) (l : ℕ) (x t : ℝ) : ℂ :=
  zetaInv (eigenfunctionF ρ) (x * t) *
    (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)

private noncomputable def counterexampleIntegral (ρ : ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / 2 : ℝ), counterexampleIntegrand ρ l x t

private noncomputable def modeIntegral (ρ : ℂ) (l : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
    (t : ℂ) ^ (-ρ) * ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)

private lemma norm_liEta_le_sq_counter {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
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

private lemma zetaInv_eigenfunctionF_eq_cpow_sub_Ioc {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {y : ℝ} (hy : 0 < y) :
    zetaInv (eigenfunctionF ρ) y =
      (y : ℂ) ^ (-ρ) * (mellin liEta ρ - ∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)) := by
  rw [zetaInv_eigenfunctionF_pos (by linarith : ρ.re < 2) hy]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun w : ℝ ↦ liEta w * (w : ℂ) ^ (ρ - 1)) 1 hy
  rw [mul_one, Complex.real_smul, Complex.ofReal_inv] at hscale
  have hpull : (∫ t in Set.Ioi (1 : ℝ), liEta (y * t) * ((y * t : ℝ) : ℂ) ^ (ρ - 1)) =
      (y : ℂ) ^ (ρ - 1) * ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le (zero_lt_one.trans ht).le,
      mul_comm y t]
    ring
  rw [hpull] at hscale
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsplit : (∫ w in Set.Ioi (0 : ℝ), liEta w * (w : ℂ) ^ (ρ - 1)) =
      (∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)) +
        ∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1) := by
    have hm := (mellinConvergent_liEta_of_gt (by linarith : -2 < ρ.re)).congr_fun
      (g := fun w : ℝ ↦ liEta w * (w : ℂ) ^ (ρ - 1))
      (fun w _ ↦ by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hm.mono_set Set.Ioc_subset_Ioi_self) (hm.mono_set (Set.Ioi_subset_Ioi hy.le)),
      Set.Ioc_union_Ioi_eq_Ioi hy.le]
  have hm_eq : (∫ w in Set.Ioi (0 : ℝ), liEta w * (w : ℂ) ^ (ρ - 1)) = mellin liEta ρ := by
    rw [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by simp [smul_eq_mul, mul_comm]
  rw [hm_eq] at hsplit
  have hIoi_y : (∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1)) =
      mellin liEta ρ - ∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1) :=
    eq_sub_of_add_eq' hsplit.symm
  calc ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)
      = (y : ℂ) ^ (1 - ρ) * ((y : ℂ) ^ (ρ - 1) *
          ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) := by
        rw [← mul_assoc, ← Complex.cpow_add _ _ hy0,
          show (1 - ρ) + (ρ - 1) = 0 by ring, Complex.cpow_zero, one_mul]
    _ = (y : ℂ) ^ (1 - ρ) * ((y : ℂ)⁻¹ * ∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1)) := by
        rw [hscale]
    _ = (y : ℂ) ^ (-ρ) * ∫ w in Set.Ioi y, liEta w * (w : ℂ) ^ (ρ - 1) := by
        rw [← mul_assoc, show (y : ℂ)⁻¹ = (y : ℂ) ^ (-1 : ℂ) by
            rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
              Complex.cpow_natCast, pow_one],
          ← Complex.cpow_add _ _ hy0, show (1 - ρ) + (-1 : ℂ) = -ρ by ring]
    _ = (y : ℂ) ^ (-ρ) * (mellin liEta ρ - ∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)) := by
        rw [hIoi_y]

private lemma norm_zetaInv_eigenfunctionF_sub_mellin_le {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ‖zetaInv (eigenfunctionF ρ) y - mellin liEta ρ * (y : ℂ) ^ (-ρ)‖ ≤
      (8 * Real.pi * (Real.pi + 3 / 2)) * y ^ 2 := by
  let M₂ : ℝ := 8 * Real.pi * (Real.pi + 3 / 2)
  have hM₂_nonneg : 0 ≤ M₂ := by dsimp [M₂]; positivity
  rw [zetaInv_eigenfunctionF_eq_cpow_sub_Ioc hρ_re hy0,
    show (y : ℂ) ^ (-ρ) * (mellin liEta ρ - ∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)) -
        mellin liEta ρ * (y : ℂ) ^ (-ρ) =
      -((y : ℂ) ^ (-ρ) * ∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)) by ring,
    norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M₂ * y ^ (ρ.re + 1)) (Set.Ioc 0 y) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hIoc_bd : ‖∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)‖ ≤ M₂ * y ^ (ρ.re + 2) := by
    refine (norm_integral_le_of_norm_le hint_const
      ((ae_restrict_mem measurableSet_Ioc).mono fun w ⟨hw0, hwy⟩ ↦ ?_)).trans_eq ?_
    · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw0, Complex.sub_re, Complex.one_re]
      have hli := norm_liEta_le_sq_counter hw0.le (hwy.trans hy1)
      have hpow_w : w ^ 2 * w ^ (ρ.re - 1) = w ^ (ρ.re + 1) := by
        rw [← Real.rpow_natCast w 2, ← Real.rpow_add hw0]
        congr 1; ring
      calc ‖liEta w‖ * w ^ (ρ.re - 1)
          ≤ (M₂ * w ^ 2) * w ^ (ρ.re - 1) :=
            mul_le_mul_of_nonneg_right hli (Real.rpow_nonneg hw0.le _)
        _ = M₂ * w ^ (ρ.re + 1) := by rw [mul_assoc, hpow_w]
        _ ≤ M₂ * y ^ (ρ.re + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hw0.le hwy (by linarith)) hM₂_nonneg
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy0.le, sub_zero,
        mul_comm y (M₂ * y ^ (ρ.re + 1)), mul_assoc, ← Real.rpow_add_one hy0.ne']
      congr 2; ring
  calc y ^ (-ρ.re) * ‖∫ w in Set.Ioc 0 y, liEta w * (w : ℂ) ^ (ρ - 1)‖
      ≤ y ^ (-ρ.re) * (M₂ * y ^ (ρ.re + 2)) :=
        mul_le_mul_of_nonneg_left hIoc_bd (Real.rpow_nonneg hy0.le _)
    _ = M₂ * (y ^ (-ρ.re) * y ^ (ρ.re + 2)) := by ring
    _ = M₂ * y ^ 2 := by
        rw [← Real.rpow_add hy0, show -ρ.re + (ρ.re + 2) = (2 : ℝ) by ring, Real.rpow_two]

private lemma cotPiDefect_linear_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |cotPiDefect t| ≤ C₀ * t := by
  obtain ⟨C₀, _, _, hbd⟩ := cotPiDefect_bounds
  refine ⟨max C₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  exact (hbd t ht).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1)

private lemma intervalIntegrable_modeIntegrand (ρ : ℂ) (hρ_re : ρ.re = 1 / 2) (l : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-ρ) *
      ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
      volume 0 (1 / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := cotPiDefect_linear_bound
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-ρ) *
      ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
      (Set.Ioc 0 (1 / 2)) := by
    refine ContinuousOn.mul ((contDiffOn_ofReal_cpow_Ioi (-ρ)).continuousOn.mono
      Set.Ioc_subset_Ioi_self) ?_
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ (by fun_prop))
    intro t ht
    have hcont_cot :=
      (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).continuousAt
    exact hcont_cot.continuousWithinAt
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc) C₀
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, ht1⟩ ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hρ_re,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hcot := hC₀ t ⟨ht0.le, ht1⟩
  have hsin : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have ht_half : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by norm_num)
  calc t ^ (-(1 / 2 : ℝ)) * (|cotPiDefect t| * |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)|)
      ≤ t ^ (-(1 / 2 : ℝ)) * ((C₀ * t) * 1) := by gcongr
    _ = C₀ * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C₀ * t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left ht_half hC₀0
    _ = C₀ := mul_one C₀

private lemma intervalIntegrable_counterexampleIntegrand {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (hρ_re : ρ.re = 1 / 2) (l : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IntervalIntegrable (counterexampleIntegrand ρ l x) volume 0 (1 / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := cotPiDefect_linear_bound
  let M₂ : ℝ := 8 * Real.pi * (Real.pi + 3 / 2)
  have hcont_z : ContinuousOn (fun t : ℝ ↦ zetaInv (eigenfunctionF ρ) (x * t))
      (Set.Ioc 0 (1 / 2)) :=
    (continuousOn_zetaInv_Ioi (eigenfunctionF_mem_HMinus hρ)).comp
      (continuous_const.mul continuous_id).continuousOn fun t ht ↦ mul_pos hx0 ht.1
  have hcont_d : ContinuousOn (fun t : ℝ ↦
      ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
      (Set.Ioc 0 (1 / 2)) := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ (by fun_prop))
    intro t ht
    have hcont_cot :=
      (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).continuousAt
    exact hcont_cot.continuousWithinAt
  have hmeas : AEStronglyMeasurable (counterexampleIntegrand ρ l x)
      (volume.restrict (Set.Ioc 0 (1 / 2))) := by
    refine (hcont_z.mul hcont_d).aestronglyMeasurable measurableSet_Ioc |>.congr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, ht1⟩ ↦ ?_
    dsimp [counterexampleIntegrand]
    rw [cotPiDefect_eq_sub ht0.ne' (abs_le.mpr ⟨by linarith, ht1⟩), one_div, one_div]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas
    (‖mellin liEta ρ‖ * x ^ (-(1 / 2 : ℝ)) * C₀ + M₂ * C₀)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, ht1⟩ ↦ ?_)
  dsimp [counterexampleIntegrand]
  rw [one_div, one_div, ← cotPiDefect_eq_sub ht0.ne' (abs_le.mpr ⟨by linarith, ht1⟩),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hxt0 : 0 < x * t := mul_pos hx0 ht0
  have hxt1 : x * t ≤ 1 := by nlinarith
  have hdiff := norm_zetaInv_eigenfunctionF_sub_mellin_le hρ_re hxt0 hxt1
  have hz_bd : ‖zetaInv (eigenfunctionF ρ) (x * t)‖ ≤
      ‖mellin liEta ρ‖ * (x * t) ^ (-(1 / 2 : ℝ)) + M₂ * (x * t) ^ 2 := by
    have htri := norm_add_le
      (zetaInv (eigenfunctionF ρ) (x * t) - mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ))
      (mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ))
    rw [sub_add_cancel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxt0,
      Complex.neg_re, hρ_re] at htri
    dsimp [M₂] at hdiff ⊢
    linarith [htri, hdiff]
  have hsin : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have hcot := hC₀ t ⟨ht0.le, ht1⟩
  have h1 : (x * t) ^ (-(1 / 2 : ℝ)) * t = x ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hx0.le ht0.le, mul_assoc]
    congr 1
    calc t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
  have ht_half : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by norm_num)
  have hxt_sq : (x * t) ^ 2 * t ≤ 1 := by nlinarith [sq_nonneg (x * t)]
  calc ‖zetaInv (eigenfunctionF ρ) (x * t)‖ *
        (|cotPiDefect t| * |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)|)
      ≤ (‖mellin liEta ρ‖ * (x * t) ^ (-(1 / 2 : ℝ)) + M₂ * (x * t) ^ 2) * ((C₀ * t) * 1) := by
        gcongr
    _ = ‖mellin liEta ρ‖ * C₀ * ((x * t) ^ (-(1 / 2 : ℝ)) * t) + M₂ * C₀ * ((x * t) ^ 2 * t) := by
        ring
    _ = ‖mellin liEta ρ‖ * x ^ (-(1 / 2 : ℝ)) * C₀ * t ^ (1 / 2 : ℝ) +
          M₂ * C₀ * ((x * t) ^ 2 * t) := by rw [h1]; ring
    _ ≤ ‖mellin liEta ρ‖ * x ^ (-(1 / 2 : ℝ)) * C₀ * 1 + M₂ * C₀ * 1 := by gcongr
    _ = ‖mellin liEta ρ‖ * x ^ (-(1 / 2 : ℝ)) * C₀ + M₂ * C₀ := by ring

private lemma counterexampleIntegral_error_bound {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (hρ_re : ρ.re = 1 / 2) (l : ℕ) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ‖counterexampleIntegral ρ l x - (mellin liEta ρ * modeIntegral ρ l) * (x : ℂ) ^ (-ρ)‖ ≤
        C_E * x ^ 2 := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := cotPiDefect_linear_bound
  let M₂ : ℝ := 8 * Real.pi * (Real.pi + 3 / 2)
  refine ⟨1 / 2 * (M₂ * C₀), by positivity, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  let φ : ℝ → ℂ := fun t ↦ ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)
  have hmain_eq : (mellin liEta ρ * modeIntegral ρ l) * (x : ℂ) ^ (-ρ) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)) * φ t := by
    rw [mul_assoc, mul_comm (modeIntegral ρ l), ← mul_assoc, modeIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [Complex.ofReal_mul x t, Complex.mul_cpow_ofReal_nonneg hx0.le ht.1.le]
    dsimp [φ]; ring
  have hint1 := intervalIntegrable_counterexampleIntegrand hρ hρ_re l hx0 hx1
  have hint2 := (intervalIntegrable_modeIntegrand ρ hρ_re l).const_mul
    (mellin liEta ρ * (x : ℂ) ^ (-ρ))
  have hint2' : IntervalIntegrable
      (fun t : ℝ ↦ (mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)) * φ t) volume 0 (1 / 2) := by
    refine hint2.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [Complex.ofReal_mul x t, Complex.mul_cpow_ofReal_nonneg hx0.le ht.1.le]
    dsimp [φ]; ring
  rw [counterexampleIntegral, hmain_eq, ← intervalIntegral.integral_sub hint1 hint2']
  have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (counterexampleIntegrand ρ l x t - (mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)) * φ t) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (zetaInv (eigenfunctionF ρ) (x * t) - mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)) * φ t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    dsimp [counterexampleIntegrand, φ]
    rw [cotPiDefect_eq_sub ht.1.ne' (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩), one_div, one_div]
    ring
  rw [hcongr]
  have hnorm : ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (zetaInv (eigenfunctionF ρ) (x * t) - mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)) * φ t‖ ≤
      (M₂ * C₀ * x ^ 2) * |(1 / 2 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hxt0 : 0 < x * t := mul_pos hx0 ht.1
      have hxt1 : x * t ≤ 1 := by nlinarith [ht.2]
      have hbd := norm_zetaInv_eigenfunctionF_sub_mellin_le hρ_re hxt0 hxt1
      have hcot := hC₀ t ⟨ht.1.le, ht.2⟩
      have hsin : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have ht3 : t ^ 3 ≤ 1 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      calc ‖zetaInv (eigenfunctionF ρ) (x * t) - mellin liEta ρ * ((x * t : ℝ) : ℂ) ^ (-ρ)‖ *
            (|cotPiDefect t| * |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t)|)
          ≤ (M₂ * (x * t) ^ 2) * ((C₀ * t) * 1) := by
            gcongr
            exact mul_nonneg hC₀0 ht.1.le
        _ = M₂ * C₀ * x ^ 2 * t ^ 3 := by ring
        _ ≤ M₂ * C₀ * x ^ 2 * 1 := by gcongr
        _ = M₂ * C₀ * x ^ 2 := mul_one _
  refine hnorm.trans_eq ?_
  rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-! ### 3. Lower Bound and Fourier Nonvanishing for `modeIntegral ρ l` -/

private lemma abs_cotPiDefect_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.pi / 32 * t ≤ |cotPiDefect t| := by
  let N : ℝ := ∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u)
  let D : ℝ := ∫ v in (0 : ℝ)..1, Real.cos (Real.pi * t * v)
  have hD_pos : 0 < D := by
    have hs := two_le_sincPi (abs_le.mpr ⟨by linarith, ht1⟩)
    rw [sincPi_def] at hs
    nlinarith [Real.pi_pos]
  have hD_le : D ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
      ((by fun_prop : Continuous fun v ↦ Real.cos (Real.pi * t * v)).intervalIntegrable _ _)
      intervalIntegrable_const fun v _ ↦ Real.cos_le_one _
    simpa using h1
  have hcont_N : Continuous (fun u : ℝ ↦ ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u)) := by
    fun_prop
  have hN_split : N = (∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u)) +
      ∫ u in (1 / 2 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_N.intervalIntegrable _ _) (hcont_N.intervalIntegrable _ _)).symm
  have hN_hi : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u ⟨hu0, hu1⟩ ↦ ?_
    have htu_nn : 0 ≤ t * u := mul_nonneg ht0 (by linarith)
    have htu_le : t * u ≤ 1 / 2 := by nlinarith
    refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have : 0 ≤ Real.pi * (t * u) := mul_nonneg Real.pi_pos.le htu_nn
      linarith [Real.pi_pos, show Real.pi * t * u = Real.pi * (t * u) by ring]
    · have : Real.pi * (t * u) ≤ Real.pi / 2 :=
        (mul_le_mul_of_nonneg_left htu_le Real.pi_pos.le).trans_eq (by ring)
      linarith [show Real.pi * t * u = Real.pi * (t * u) by ring]
  have hN_lo : 1 / 32 ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u) := by
    have hmono : (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 / 16 : ℝ)) ≤
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u) :=
      intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) intervalIntegrable_const (hcont_N.intervalIntegrable _ _)
        fun u ⟨hu0, hu1⟩ ↦ by
        have hsq : (1 / 8 : ℝ) ≤ (1 - u) ^ 2 / 2 := by nlinarith
        have htu_nn : 0 ≤ t * u := mul_nonneg ht0 hu0
        have htu_le : t * u ≤ 1 / 4 := by nlinarith
        have hpi_nn : 0 ≤ Real.pi * (t * u) := mul_nonneg Real.pi_pos.le htu_nn
        have hpi_le3 : Real.pi * (t * u) ≤ Real.pi / 3 := by
          have h1 : Real.pi * (t * u) ≤ Real.pi / 4 :=
            (mul_le_mul_of_nonneg_left htu_le Real.pi_pos.le).trans_eq (by ring)
          linarith [Real.pi_pos]
        have hcos : 1 / 2 ≤ Real.cos (Real.pi * t * u) := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [show Real.pi * t * u = Real.pi * (t * u) by ring],
              by linarith [Real.pi_pos, show Real.pi * t * u = Real.pi * (t * u) by ring]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            (by linarith [show Real.pi * t * u = Real.pi * (t * u) by ring])
        nlinarith
    refine le_trans ?_ hmono
    norm_num
  have hN_ge : 1 / 32 ≤ N := by linarith
  have hnonneg : 0 ≤ Real.pi * t * N / D := by positivity
  rw [cotPiDefect_def, show -Real.pi * t * N / D = -(Real.pi * t * N / D) by ring,
    abs_neg, abs_of_nonneg hnonneg]
  calc Real.pi / 32 * t = Real.pi * t * (1 / 32) / 1 := by ring
    _ ≤ Real.pi * t * N / D :=
        div_le_div₀ (by positivity) (by gcongr) hD_pos hD_le

private noncomputable def scaledDefect (ρ : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ (-ρ) * (cotPiDefect t : ℂ) else 0

private lemma norm_scaledDefect_lower {ρ : ℂ} (hρ_re : ρ.re = 1 / 2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Real.pi / 32 * t ^ (1 / 2 : ℝ) ≤ ‖scaledDefect ρ t‖ := by
  dsimp [scaledDefect]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ht0), norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.neg_re, hρ_re, Complex.norm_real, Real.norm_eq_abs]
  have hlow := abs_cotPiDefect_lower ht0.le ht1
  have hpow_t : t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) * t :=
    (calc t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num).symm
  calc Real.pi / 32 * t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) * (Real.pi / 32 * t) := by
        rw [hpow_t]; ring
    _ ≤ t ^ (-(1 / 2 : ℝ)) * |cotPiDefect t| := by gcongr

private lemma continuousOn_scaledDefect {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) :
    ContinuousOn (scaledDefect ρ) (Set.Icc 0 (1 / 2)) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := cotPiDefect_linear_bound
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · have hzero : scaledDefect ρ 0 = 0 := by simp [scaledDefect]
    rw [ContinuousWithinAt, hzero, tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun t : ℝ ↦ C₀ * t ^ (1 / 2 : ℝ)) (𝓝[Set.Icc 0 (1 / 2)] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C₀)).mul
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Icc 0 (1 / 2))))
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    refine Eventually.mono self_mem_nhdsWithin fun t ⟨ht0, ht1⟩ ↦ ?_
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [scaledDefect]
    · dsimp [scaledDefect]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht_pos), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re, hρ_re, Complex.norm_real,
        Real.norm_eq_abs]
      have hpow_t : t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
        calc t ^ (-(1 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
      calc t ^ (-(1 / 2 : ℝ)) * |cotPiDefect t| ≤ t ^ (-(1 / 2 : ℝ)) * (C₀ * t) := by
            gcongr; exact hC₀ t ⟨ht0, ht1⟩
        _ = C₀ * (t ^ (-(1 / 2 : ℝ)) * t) := by ring
        _ = C₀ * t ^ (1 / 2 : ℝ) := by rw [hpow_t]
  · have hev : scaledDefect ρ =ᶠ[𝓝 t₀] fun t : ℝ ↦ (t : ℂ) ^ (-ρ) * (cotPiDefect t : ℂ) :=
      Eventually.mono (isOpen_Ioi.mem_nhds ht₀_pos) fun t ht ↦
        ite_eq_left_of_eq_true _ _ (eq_true ht)
    have hcont_at : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (-ρ) * (cotPiDefect t : ℂ)) t₀ :=
      ((contDiffOn_ofReal_cpow_Ioi (-ρ)).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds ht₀_pos)).mul
        (Complex.continuous_ofReal.continuousAt.comp
          (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith, ht₀.2⟩)).continuousAt)
    exact (hcont_at.congr hev.symm).continuousWithinAt

private noncomputable def scaledDefectEvenHalf (ρ : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then scaledDefect ρ t else scaledDefect ρ (1 - t)

private noncomputable def scaledDefectOddExt (ρ : ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then scaledDefectEvenHalf ρ t else -scaledDefectEvenHalf ρ (-t)

private lemma scaledDefectEvenHalf_one_sub (ρ : ℂ) (t : ℝ) :
    scaledDefectEvenHalf ρ (1 - t) = scaledDefectEvenHalf ρ t := by
  dsimp [scaledDefectEvenHalf]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.le),
      ite_eq_right_of_eq_false _ _ (eq_false (by linarith)), sub_sub_cancel]
  · norm_num
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith)),
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))]

private lemma scaledDefectOddExt_neg (ρ : ℂ) (t : ℝ) :
    scaledDefectOddExt ρ (-t) = -scaledDefectOddExt ρ t := by
  dsimp [scaledDefectOddExt]
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith)),
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h)), neg_neg]
  · simp [scaledDefectEvenHalf, scaledDefect]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith)),
      ite_eq_left_of_eq_true _ _ (eq_true h.le), neg_neg]

private lemma scaledDefectOddExt_eq_zero_at_neg_one_and_one (ρ : ℂ) :
    scaledDefectOddExt ρ (-1) = 0 ∧ scaledDefectOddExt ρ 1 = 0 := by
  have h1 : scaledDefectOddExt ρ 1 = 0 := by
    dsimp [scaledDefectOddExt, scaledDefectEvenHalf, scaledDefect]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)),
      ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
      ite_eq_right_of_eq_false _ _ (eq_false (by norm_num))]
  exact ⟨by rw [scaledDefectOddExt_neg, h1, neg_zero], h1⟩

private lemma continuousOn_union_of_isClosed {f : ℝ → ℂ} {s₁ s₂ : Set ℝ}
    (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂)
    (hf₁ : ContinuousOn f s₁) (hf₂ : ContinuousOn f s₂) :
    ContinuousOn f (s₁ ∪ s₂) := by
  intro x _
  refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
  · by_cases hx₁ : x ∈ s₁
    · exact hf₁ x hx₁
    · have hbot : 𝓝[s₁] x = ⊥ := Filter.empty_mem_iff_bot.mp
        (by simpa using inter_mem_nhdsWithin s₁ (hs₁.isOpen_compl.mem_nhds hx₁))
      simp [ContinuousWithinAt, hbot]
  · by_cases hx₂ : x ∈ s₂
    · exact hf₂ x hx₂
    · have hbot : 𝓝[s₂] x = ⊥ := Filter.empty_mem_iff_bot.mp
        (by simpa using inter_mem_nhdsWithin s₂ (hs₂.isOpen_compl.mem_nhds hx₂))
      simp [ContinuousWithinAt, hbot]

private lemma continuousOn_scaledDefectOddExt {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) :
    ContinuousOn (scaledDefectOddExt ρ) (Set.Icc (-1) 1) := by
  have hcont_eh : ContinuousOn (scaledDefectEvenHalf ρ) (Set.Icc 0 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine continuousOn_union_of_isClosed isClosed_Icc isClosed_Icc ?_ ?_
    · exact (continuousOn_scaledDefect hρ_re).congr fun t ht ↦ by
        dsimp [scaledDefectEvenHalf]
        exact ite_eq_left_of_eq_true _ _ (eq_true ht.2)
    · have hcomp : ContinuousOn (fun t : ℝ ↦ scaledDefect ρ (1 - t)) (Set.Icc (1 / 2) 1) :=
        (continuousOn_scaledDefect hρ_re).comp (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine hcomp.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · dsimp [scaledDefectEvenHalf]
        rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      · dsimp [scaledDefectEvenHalf]
        exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hgt))
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)]
  refine continuousOn_union_of_isClosed isClosed_Icc isClosed_Icc ?_ ?_
  · have hcomp : ContinuousOn (fun t : ℝ ↦ -scaledDefectEvenHalf ρ (-t)) (Set.Icc (-1) 0) :=
      (hcont_eh.comp continuous_neg.continuousOn fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg
    refine hcomp.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [scaledDefectOddExt, scaledDefectEvenHalf, scaledDefect]
    · dsimp [scaledDefectOddExt]
      exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hlt))
  · exact hcont_eh.congr fun t ht ↦ by
      dsimp [scaledDefectOddExt]
      exact ite_eq_left_of_eq_true _ _ (eq_true ht.1)

private lemma fourierCoeff_scaledDefectCircle {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) :
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let fCircle : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIoc (2 : ℝ) (-1) (scaledDefectOddExt ρ)
    (∀ k : ℤ, fourierCoeff fCircle (2 * k) = 0) ∧
    (∀ l : ℕ, fourierCoeff fCircle (2 * (l : ℤ) + 1) = -2 * Complex.I * modeIntegral ρ l) ∧
    (∀ n : ℤ, fourierCoeff fCircle (-n) = -fourierCoeff fCircle n) := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let fCircle : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIoc (2 : ℝ) (-1) (scaledDefectOddExt ρ)
  have hf_cont : ContinuousOn (scaledDefectOddExt ρ) (Set.Icc (-1) 1) :=
    continuousOn_scaledDefectOddExt hρ_re
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff fCircle n =
      -Complex.I * ∫ t in (0 : ℝ)..1,
        (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t := by
    intro n
    rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    rw [show (-1 : ℝ) + 2 = 1 by norm_num, show (1 - (-1 : ℝ)) = 2 by norm_num,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    let φ : ℝ → ℂ := fun t ↦
      Complex.exp (-(n : ℂ) * Real.pi * Complex.I * (t : ℂ)) * scaledDefectOddExt ρ t
    have hφ_int : IntervalIntegrable φ volume (-1) 1 :=
      ((ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        hf_cont).intervalIntegrable_of_Icc (by norm_num))
    have hsplit : (∫ t in (-1 : ℝ)..1,
        fourier (T := (2 : ℝ)) (-n) (t : AddCircle (2 : ℝ)) • scaledDefectOddExt ρ t) =
        (∫ t in (-1 : ℝ)..0, φ t) + ∫ t in (0 : ℝ)..1, φ t := by
      have hcongr : (∫ t in (-1 : ℝ)..1,
          fourier (T := (2 : ℝ)) (-n) (t : AddCircle (2 : ℝ)) • scaledDefectOddExt ρ t) =
          ∫ t in (-1 : ℝ)..1, φ t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [smul_eq_mul, fourier_coe_apply]
        congr 2; push_cast; ring
      rw [hcongr]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hφ_int.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
        (hφ_int.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
    have hneg_int : (∫ t in (-1 : ℝ)..0, φ t) = ∫ t in (0 : ℝ)..1, φ (-t) := by
      simp
    have hφ_int01 : IntervalIntegrable φ volume 0 1 :=
      hφ_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left (by norm_num))
    have hφneg_int01 : IntervalIntegrable (fun t ↦ φ (-t)) volume 0 1 :=
      ((ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (hf_cont.comp continuous_neg.continuousOn fun t ht ↦
          ⟨by linarith [ht.2], by linarith [ht.1]⟩)).intervalIntegrable_of_Icc (by norm_num))
    rw [hsplit, hneg_int, ← intervalIntegral.integral_add hφneg_int01 hφ_int01]
    have hcomb : (∫ t in (0 : ℝ)..1, φ (-t) + φ t) =
        (-2 * Complex.I) * ∫ t in (0 : ℝ)..1,
          (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [φ]
      rw [scaledDefectOddExt_neg, Complex.ofReal_neg]
      have hexp1 : Complex.exp (-(n : ℂ) * Real.pi * Complex.I * -(t : ℂ)) =
          Complex.exp (((((n : ℝ) * Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      have hexp2 : Complex.exp (-(n : ℂ) * Real.pi * Complex.I * (t : ℂ)) =
          Complex.exp (((-((n : ℝ) * Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp1, hexp2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [hcomb]
    ring
  refine ⟨fun k ↦ ?_, fun l ↦ ?_, fun n ↦ ?_⟩
  · rw [hcoeff_eq (2 * k)]
    let ψ : ℝ → ℂ := fun t ↦
      (Real.sin ((2 * (k : ℝ)) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t
    have hψ_int : IntervalIntegrable ψ volume 0 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))).intervalIntegrable_of_Icc
        (by norm_num)
    have hsplit : (∫ t in (0 : ℝ)..1,
        (Real.sin (((2 * k : ℤ) : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ t) + ∫ t in (1 / 2 : ℝ)..1, ψ t := by
      have hlhs : (∫ t in (0 : ℝ)..1,
          (Real.sin (((2 * k : ℤ) : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t) =
          ∫ t in (0 : ℝ)..1, ψ t :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [ψ]; push_cast; ring_nf
      rw [hlhs]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hψ_int.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_right (by norm_num)))
        (hψ_int.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_left (by norm_num)))).symm
    have hsub : (∫ t in (1 / 2 : ℝ)..1, ψ t) = -∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ t := by
      have h := intervalIntegral.integral_comp_sub_left ψ 1 (a := (1 / 2 : ℝ)) (b := 1)
      rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      rw [← h, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      dsimp [ψ]
      have hxt : scaledDefectOddExt ρ (1 - t) = scaledDefectOddExt ρ t := by
        dsimp [scaledDefectOddExt]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith [ht.2])),
          ite_eq_left_of_eq_true _ _ (eq_true (by linarith [ht.1])), scaledDefectEvenHalf_one_sub]
      have hsin : Real.sin (2 * (k : ℝ) * Real.pi * (1 - t)) =
          -Real.sin (2 * (k : ℝ) * Real.pi * t) := by
        rw [show 2 * (k : ℝ) * Real.pi * (1 - t) =
            -(2 * (k : ℝ) * Real.pi * t) + (k : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [hxt, hsin, Complex.ofReal_neg]; ring
    rw [hsplit, hsub, add_neg_cancel, mul_zero]
  · rw [hcoeff_eq (2 * (l : ℤ) + 1)]
    let ψ : ℝ → ℂ := fun t ↦
      (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t
    have hψ_int : IntervalIntegrable ψ volume 0 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))).intervalIntegrable_of_Icc
        (by norm_num)
    have hsplit : (∫ t in (0 : ℝ)..1,
        (Real.sin (((2 * (l : ℤ) + 1 : ℤ) : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ t) + ∫ t in (1 / 2 : ℝ)..1, ψ t := by
      have hlhs : (∫ t in (0 : ℝ)..1,
          (Real.sin (((2 * (l : ℤ) + 1 : ℤ) : ℝ) * Real.pi * t) : ℂ) *
            scaledDefectOddExt ρ t) =
          ∫ t in (0 : ℝ)..1, ψ t :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [ψ]; push_cast; ring_nf
      rw [hlhs]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hψ_int.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_right (by norm_num)))
        (hψ_int.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_left (by norm_num)))).symm
    have hsub : (∫ t in (1 / 2 : ℝ)..1, ψ t) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ t := by
      have h := intervalIntegral.integral_comp_sub_left ψ 1 (a := (1 / 2 : ℝ)) (b := 1)
      rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      dsimp [ψ]
      have hxt : scaledDefectOddExt ρ (1 - t) = scaledDefectOddExt ρ t := by
        dsimp [scaledDefectOddExt]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith [ht.2])),
          ite_eq_left_of_eq_true _ _ (eq_true (by linarith [ht.1])), scaledDefectEvenHalf_one_sub]
      have hsin : Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (1 - t)) =
          Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) := by
        rw [show (2 * (l : ℝ) + 1) * Real.pi * (1 - t) =
            (Real.pi - (2 * (l : ℝ) + 1) * Real.pi * t) + (l : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
      rw [hxt, hsin]
    have hmode : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ t) = modeIntegral ρ l := by
      rw [modeIntegral]
      refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      dsimp [ψ]
      rw [show scaledDefectOddExt ρ t = scaledDefect ρ t from by
          dsimp [scaledDefectOddExt, scaledDefectEvenHalf]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ht.1.le),
            ite_eq_left_of_eq_true _ _ (eq_true ht.2)],
        scaledDefect, ite_eq_left_of_eq_true _ _ (eq_true ht.1)]
      push_cast; ring
    rw [hsplit, hsub, hmode]; ring
  · rw [hcoeff_eq (-n), hcoeff_eq n]
    have hneg : (∫ t in (0 : ℝ)..1,
        (Real.sin (((-n : ℤ) : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t) =
        -∫ t in (0 : ℝ)..1,
          (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * scaledDefectOddExt ρ t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Int.cast_neg, neg_mul, neg_mul, Real.sin_neg, Complex.ofReal_neg, neg_mul]
    rw [hneg]; ring

private lemma exists_modeIntegral_ne_zero {ρ : ℂ} (hρ_re : ρ.re = 1 / 2) :
    ∃ l : ℕ, 1 ≤ l ∧ modeIntegral ρ l ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let fCircle : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIoc (2 : ℝ) (-1) (scaledDefectOddExt ρ)
  have hf_cont : Continuous fCircle :=
    AddCircle.liftIoc_continuous (by
      have h := scaledDefectOddExt_eq_zero_at_neg_one_and_one ρ
      rw [show (-1 : ℝ) + 2 = 1 by norm_num]
      exact h.1.trans h.2.symm)
      (by rw [show (-1 : ℝ) + 2 = 1 by norm_num]; exact continuousOn_scaledDefectOddExt hρ_re)
  let fC : C(AddCircle (2 : ℝ), ℂ) := ⟨fCircle, hf_cont⟩
  let fLp : Lp ℂ 2 (@AddCircle.haarAddCircle (2 : ℝ) _) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ fC
  obtain ⟨heven, hodd, hneg⟩ := fourierCoeff_scaledDefectCircle hρ_re
  have hvanish : ∀ n : ℤ, n ∉ ({1, -1} : Finset ℤ) → fourierCoeff fCircle n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact heven k
    · by_cases hk : 0 ≤ k
      · have hpos : 1 ≤ k.toNat := by omega
        have hn_eq : 2 * k + 1 = 2 * ((k.toNat : ℤ)) + 1 := by omega
        rw [hn_eq, hodd k.toNat, hnone k.toNat hpos, mul_zero]
      · have hpos : 1 ≤ (-k - 1).toNat := by omega
        have hn_eq : 2 * k + 1 = -(2 * (((-k - 1).toNat : ℤ)) + 1) := by omega
        rw [hn_eq, hneg, hodd (-k - 1).toNat, hnone (-k - 1).toNat hpos, mul_zero, neg_zero]
  have hcoeff_lp : ∀ n : ℤ, fourierCoeff fLp n = fourierCoeff fCircle n := fun n ↦
    congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2)
      (μ := @AddCircle.haarAddCircle (2 : ℝ) _) (𝕜 := ℂ) fC)) n
  have hhasSum := hasSum_fourier_series_L2 fLp
  have hlp_eq : fLp =
      fourierCoeff fCircle 1 • fourierLp (T := (2 : ℝ)) 2 1 +
        fourierCoeff fCircle (-1) • fourierLp (T := (2 : ℝ)) 2 (-1) := by
    have htsum := hhasSum.tsum_eq.symm
    rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ)) (fun n hn ↦ by
      rw [hcoeff_lp n, hvanish n hn, zero_smul])] at htsum
    rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1), hcoeff_lp 1, hcoeff_lp (-1)] at htsum
    exact htsum
  let c₁ : ℂ := fourierCoeff fCircle 1
  let hCircle : AddCircle (2 : ℝ) → ℂ := fun z ↦
    c₁ * fourier (T := (2 : ℝ)) 1 z - c₁ * fourier (T := (2 : ℝ)) (-1) z
  have hae_lhs : (fLp : AddCircle (2 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] fCircle :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := @AddCircle.haarAddCircle (2 : ℝ) _) (𝕜 := ℂ) fC
  have hae_rhs : ((fourierCoeff fCircle 1 • fourierLp (T := (2 : ℝ)) 2 1 +
        fourierCoeff fCircle (-1) • fourierLp (T := (2 : ℝ)) 2 (-1) :
          Lp ℂ 2 (@AddCircle.haarAddCircle (2 : ℝ) _)) : AddCircle (2 : ℝ) → ℂ) =ᵐ[
        AddCircle.haarAddCircle] hCircle := by
    have hadd := Lp.coeFn_add (fourierCoeff fCircle 1 • fourierLp (T := (2 : ℝ)) 2 1)
      (fourierCoeff fCircle (-1) • fourierLp (T := (2 : ℝ)) 2 (-1))
    have hsm1 := Lp.coeFn_smul (fourierCoeff fCircle 1) (fourierLp (T := (2 : ℝ)) 2 1)
    have hsm2 := Lp.coeFn_smul (fourierCoeff fCircle (-1)) (fourierLp (T := (2 : ℝ)) 2 (-1))
    have hf1 := coeFn_fourierLp (T := (2 : ℝ)) 2 1
    have hf2 := coeFn_fourierLp (T := (2 : ℝ)) 2 (-1)
    filter_upwards [hadd, hsm1, hsm2, hf1, hf2] with z hz h1 h2 h3 h4
    rw [hz, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4, smul_eq_mul, smul_eq_mul]
    have hcm : fourierCoeff fCircle (-1) = -c₁ := by simpa [c₁] using hneg 1
    dsimp [hCircle]
    rw [hcm]; ring
  have hae : fCircle =ᵐ[AddCircle.haarAddCircle] hCircle :=
    hae_lhs.symm.trans (hlp_eq ▸ hae_rhs)
  have hpt : fCircle = hCircle := MeasureTheory.Measure.eq_of_ae_eq hae hf_cont
    (((map_continuous (fourier (T := (2 : ℝ)) 1)).const_mul c₁).sub
      ((map_continuous (fourier (T := (2 : ℝ)) (-1))).const_mul c₁))
  have hbd_upper : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖scaledDefect ρ t‖ ≤ (2 * ‖c₁‖ * Real.pi) * t := by
    intro t ⟨ht0, ht1⟩
    have hval := congrFun hpt (t : AddCircle (2 : ℝ))
    have hmem : t ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := ⟨by linarith, by linarith⟩
    rw [show fCircle (t : AddCircle (2 : ℝ)) = scaledDefect ρ t by
      dsimp [fCircle]
      rw [AddCircle.liftIoc_coe_apply hmem]
      dsimp [scaledDefectOddExt, scaledDefectEvenHalf]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht0.le),
        ite_eq_left_of_eq_true _ _ (eq_true ht1)]] at hval
    dsimp only [hCircle] at hval
    rw [fourier_coe_apply, fourier_coe_apply] at hval
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ) /
          ((2 : ℝ) : ℂ)) =
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have hexp2 : Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) /
          ((2 : ℝ) : ℂ)) =
        Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp1, hexp2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
      Real.sin_neg] at hval
    have hsimp : scaledDefect ρ t = (2 * Complex.I * c₁) * (Real.sin (Real.pi * t) : ℂ) := by
      rw [hval]; push_cast; ring
    rw [hsimp, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsin : |Real.sin (Real.pi * t)| ≤ Real.pi * t := by
      simpa [abs_of_pos (mul_pos Real.pi_pos ht0)] using Real.abs_sin_le_abs (x := Real.pi * t)
    calc (2 * ‖c₁‖) * |Real.sin (Real.pi * t)| ≤ (2 * ‖c₁‖) * (Real.pi * t) := by gcongr
      _ = (2 * ‖c₁‖ * Real.pi) * t := by ring
  let δ : ℝ := Real.pi / (64 * (2 * ‖c₁‖ * Real.pi + 1))
  have hδ : 0 < δ := by positivity
  let t₀ : ℝ := min (1 / 2) (δ ^ 2)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (sq_pos_of_pos hδ)
  have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
  have hlo := norm_scaledDefect_lower hρ_re ht₀_pos ht₀_le
  have hhi := hbd_upper t₀ ⟨ht₀_pos, ht₀_le⟩
  have hsqrt : t₀ ^ (1 / 2 : ℝ) ≤ δ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt t₀ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = δ := Real.sqrt_sq hδ.le
  have hdiv : Real.pi / 32 ≤ (2 * ‖c₁‖ * Real.pi) * t₀ ^ (1 / 2 : ℝ) := by
    have hsq_t : t₀ = t₀ ^ (1 / 2 : ℝ) * t₀ ^ (1 / 2 : ℝ) := by
      symm; rw [← Real.rpow_add ht₀_pos]; norm_num
    have hcmp : Real.pi / 32 * t₀ ^ (1 / 2 : ℝ) ≤
        ((2 * ‖c₁‖ * Real.pi) * t₀ ^ (1 / 2 : ℝ)) * t₀ ^ (1 / 2 : ℝ) := by
      calc Real.pi / 32 * t₀ ^ (1 / 2 : ℝ) ≤ ‖scaledDefect ρ t₀‖ := hlo
        _ ≤ (2 * ‖c₁‖ * Real.pi) * t₀ := hhi
        _ = (2 * ‖c₁‖ * Real.pi) * (t₀ ^ (1 / 2 : ℝ) * t₀ ^ (1 / 2 : ℝ)) := by
            conv_lhs => rw [hsq_t]
        _ = ((2 * ‖c₁‖ * Real.pi) * t₀ ^ (1 / 2 : ℝ)) * t₀ ^ (1 / 2 : ℝ) := by ring
    exact le_of_mul_le_mul_right hcmp (Real.rpow_pos_of_pos ht₀_pos _)
  have hcontr : Real.pi / 32 < Real.pi / 64 := by
    have hne : (2 * ‖c₁‖ * Real.pi + 1) ≠ 0 := by positivity
    calc Real.pi / 32 ≤ (2 * ‖c₁‖ * Real.pi) * t₀ ^ (1 / 2 : ℝ) := hdiv
      _ ≤ (2 * ‖c₁‖ * Real.pi) * δ := by gcongr
      _ = Real.pi / 64 * ((2 * ‖c₁‖ * Real.pi) / (2 * ‖c₁‖ * Real.pi + 1)) := by
          dsimp [δ]; field_simp
      _ < Real.pi / 64 * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [div_lt_one (by positivity)]
          linarith
      _ = Real.pi / 64 := mul_one _
  linarith [Real.pi_pos]

/-! ### 4. Counterexample to the Unguarded Lemma 3.3 -/

/-- Counterexample to the literal unguarded statement of Lemma 3.3: for the
first critical-line zero $\rho_0 = \text{riemannZetaCriticalLineZero } 0$ (which satisfies
$\mathrm{Re}\,\rho_0 = 1/2$), there exists $l \ge 1$ such that the cotangent-defect integral
fails to be square-integrable on $(0, \infty)$. -/
theorem lem3_3_counterexample :
    let ρ : ℂ := riemannZetaCriticalLineZero 0
    IsNontrivialZetaZero ρ ∧ ρ.re = 1 / 2 ∧
    ∃ l : ℕ, 1 ≤ l ∧
      ¬ IntegrableOn (fun x : ℝ ↦
        ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ^ 2) (Set.Ioi 0) ∧
      ¬ MemLp (fun x : ℝ ↦
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) 2
        (volume.restrict (Set.Ioi 0)) := by
  let ρ : ℂ := riemannZetaCriticalLineZero 0
  have hρ : IsNontrivialZetaZero ρ := isNontrivialZetaZero_criticalLineZero_zero
  have hρ_re : ρ.re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  obtain ⟨l, hl1, hKl⟩ := exists_modeIntegral_ne_zero hρ_re
  have hm_ne : mellin liEta ρ ≠ 0 := mellin_liEta_criticalLineZero_ne_zero
  let A : ℂ := mellin liEta ρ * modeIntegral ρ l
  have hA_ne : A ≠ 0 := mul_ne_zero hm_ne hKl
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA_ne)
  obtain ⟨C_E, hCE0, hCE⟩ := counterexampleIntegral_error_bound hρ hρ_re l
  have hnot_int : ¬ IntegrableOn (fun x : ℝ ↦ ‖counterexampleIntegral ρ l x‖ ^ 2) (Set.Ioi 0) := by
    intro hInt
    have hIoc_int : IntegrableOn (fun x : ℝ ↦ ‖counterexampleIntegral ρ l x‖ ^ 2) (Set.Ioc 0 1) :=
      hInt.mono_set Set.Ioc_subset_Ioi_self
    have hdom_int : IntegrableOn
        (fun x : ℝ ↦ (2 / ‖A‖ ^ 2) * ‖counterexampleIntegral ρ l x‖ ^ 2 + 2 * C_E ^ 2 / ‖A‖ ^ 2)
        (Set.Ioc 0 1) :=
      (hIoc_int.const_mul (2 / ‖A‖ ^ 2)).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) := by
      refine hdom_int.mono' measurable_inv.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun x ⟨hx0, hx1⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
      have hsq_main : ‖A‖ ^ 2 * x⁻¹ = ‖A * (x : ℂ) ^ (-ρ)‖ ^ 2 := by
        calc ‖A‖ ^ 2 * x⁻¹ = ‖A‖ ^ 2 * ((x ^ (-(1 / 2 : ℝ))) ^ 2) := by
              congr 1
              rw [sq, ← Real.rpow_add hx0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
                Real.rpow_neg_one]
          _ = (‖A‖ * ‖(x : ℂ) ^ (-ρ)‖) ^ 2 := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re, hρ_re, mul_pow]
          _ = ‖A * (x : ℂ) ^ (-ρ)‖ ^ 2 := by
              dsimp [A]; simp only [norm_mul]
      have htri_sq : ∀ u v : ℂ, ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := fun u v ↦ by
        have h1 : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
          simpa using norm_sub_le u (u - v)
        nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖u - v‖)]
      have hbd := htri_sq (counterexampleIntegral ρ l x) (A * (x : ℂ) ^ (-ρ))
      have herr := hCE x ⟨hx0, hx1⟩
      have herr_sq : ‖counterexampleIntegral ρ l x - A * (x : ℂ) ^ (-ρ)‖ ^ 2 ≤ C_E ^ 2 := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        calc ‖counterexampleIntegral ρ l x - A * (x : ℂ) ^ (-ρ)‖ ^ 2
            ≤ (C_E * x ^ 2) ^ 2 := by gcongr
          _ = C_E ^ 2 * (x ^ 2) ^ 2 := by ring
          _ ≤ C_E ^ 2 * 1 ^ 2 := by gcongr
          _ = C_E ^ 2 := by ring
      have hmul : ‖A‖ ^ 2 * x⁻¹ ≤ 2 * ‖counterexampleIntegral ρ l x‖ ^ 2 + 2 * C_E ^ 2 := by
        linarith
      calc x⁻¹ = (‖A‖ ^ 2 * x⁻¹) / ‖A‖ ^ 2 := by field_simp [hA2_pos.ne']
        _ ≤ (2 * ‖counterexampleIntegral ρ l x‖ ^ 2 + 2 * C_E ^ 2) / ‖A‖ ^ 2 :=
            div_le_div_of_nonneg_right hmul hA2_pos.le
        _ = 2 / ‖A‖ ^ 2 * ‖counterexampleIntegral ρ l x‖ ^ 2 + 2 * C_E ^ 2 / ‖A‖ ^ 2 := by ring
    have hiv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hinv_int
    rw [intervalIntegrable_inv_iff] at hiv
    rcases hiv with h01 | hmem
    · norm_num at h01
    · exact hmem Set.left_mem_uIcc
  refine ⟨hρ, hρ_re, l, hl1, hnot_int, fun hMem ↦ hnot_int ?_⟩
  have hrpow := hMem.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hrpow.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [counterexampleIntegral, counterexampleIntegrand]
  rw [ENNReal.toReal_ofNat, Real.rpow_two]

end Papers.arxiv_2404_11902
