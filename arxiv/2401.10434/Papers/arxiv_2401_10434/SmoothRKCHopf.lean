module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.SmoothRKCFourier

import PaperLib.Analysis.HarmonicMapping.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2401_10434.BoundaryLimit

/-!
# Strict Interior Contraction and Hopf Boundary Estimate for Smooth Circle Extensions

This module establishes the first half of the smooth ($C^3$) Radó--Kneser--Choquet theorem for
the harmonic ($\alpha = 0$) Poisson extension `rkcPoisson θ` of $f(\varphi) = e^{i\theta(\varphi)}$
($\theta \in C^3(\mathbb{R})$, $\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$,
$\theta'(\varphi) > 0$), supporting `SmoothRKCJacobian.lean` and `SmoothRKC.lean`:

- `rkc_unitCircleParam_injOn_Ico`, `rkcBoundary_injOn_Ico`,
  and `rkc_exists_unitCircleParam_mem_Ico`: boundary injectivity of $e^{i\theta(\varphi)}$ on
  $[a, a + 2\pi)$ and shifted circle parametrization.
- `norm_rkcPoisson_lt_one` and `norm_rkcExt_le_one_closedBall`: strict interior contraction
  $|u(z)| < 1$ on $\mathbb{D}$ via positivity of the $\alpha = 0$ Poisson kernel.
- `complexJacobian_rkcPoisson_eq` and `rkc_hopf_inj_near_one`: exact formula for
  $J_u(z) = |h'(z)|^2 - |g'(z)|^2$, Hopf boundary derivative lower bound at $z = 1$, local
  injectivity of `rkcExt θ` on $\overline{\mathbb{D}} \cap B(1, \rho)$, and positive Jacobian
  near $r \to 1^-$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Monotonicity, Boundary Injectivity, and Harmonic Poisson Kernel Positivity -/

private lemma strictMono_of_deriv_pos' {θ : ℝ → ℝ}
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) : StrictMono θ :=
  strictMono_of_deriv_pos hθ_deriv

/-- `Complex.unitCircleParam` is injective on every half-open period `[a, a + 2 * π)`. -/
theorem rkc_unitCircleParam_injOn_Ico (a : ℝ) :
    Set.InjOn Complex.unitCircleParam (Set.Ico a (a + 2 * Real.pi)) := by
  intro φ₁ h₁ φ₂ h₂ heq
  by_contra hne
  wlog hlt : φ₁ < φ₂ generalizing φ₁ φ₂
  · exact this h₂ h₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def] at heq
  have hexp1 : Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) = 1 := by
    have hmul : Complex.exp (Complex.I * (φ₂ : ℂ)) =
        Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    have h1 : Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ₁ : ℂ)) * 1 := by
      rw [← hmul, ← heq, mul_one]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hk_real : φ₂ - φ₁ = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm] using him
  have hgt0 : 0 < φ₂ - φ₁ := sub_pos.mpr hlt
  have hlt2 : φ₂ - φ₁ < 2 * Real.pi := by linarith [h₁.1, h₂.2]
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
  have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; nlinarith [Real.two_pi_pos]
  have hk_gt_int : (0 : ℤ) < k := Int.cast_pos.mp hk_gt
  have hk_lt_int : k < 1 := Int.cast_lt.mp hk_lt
  omega

/-- `rkcBoundary θ` is injective on every half-open period `[a, a + 2 * π)`. -/
theorem rkcBoundary_injOn_Ico {θ : ℝ → ℝ}
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) (a : ℝ) :
    Set.InjOn (rkcBoundary θ) (Set.Ico a (a + 2 * Real.pi)) := by
  have hsm := strictMono_of_deriv_pos' hθ_deriv
  intro φ₁ h₁ φ₂ h₂ heq
  rw [rkcBoundary_apply, rkcBoundary_apply] at heq
  have hθ₁ : θ φ₁ ∈ Set.Ico (θ a) (θ a + 2 * Real.pi) := by
    refine ⟨hsm.monotone h₁.1, ?_⟩
    rw [← hθ_per a]
    exact hsm h₁.2
  have hθ₂ : θ φ₂ ∈ Set.Ico (θ a) (θ a + 2 * Real.pi) := by
    refine ⟨hsm.monotone h₂.1, ?_⟩
    rw [← hθ_per a]
    exact hsm h₂.2
  exact hsm.injective (rkc_unitCircleParam_injOn_Ico (θ a) hθ₁ hθ₂ heq)

/-- Every point on `Complex.unitCircleSet` is hit by `Complex.unitCircleParam` on
`[a, a + 2 * π)`. -/
theorem rkc_exists_unitCircleParam_mem_Ico {w : ℂ} (hw : ‖w‖ = 1) (a : ℝ) :
    ∃ φ ∈ Set.Ico a (a + 2 * Real.pi), Complex.unitCircleParam φ = w := by
  let φ := toIcoMod Real.two_pi_pos a w.arg
  refine ⟨φ, toIcoMod_mem_Ico Real.two_pi_pos a w.arg, ?_⟩
  have harg : Complex.unitCircleParam w.arg = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul, mul_comm] at h
    simpa only [Complex.unitCircleParam_def] using h
  rw [← harg]
  dsimp only [φ]
  have hsub := toIcoMod_sub_self Real.two_pi_pos a w.arg
  have hdiv : w.arg = toIcoMod Real.two_pi_pos a w.arg +
      ((toIcoDiv Real.two_pi_pos a w.arg : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hsub
    push_cast at hsub
    linarith
  conv_rhs => rw [hdiv]
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  have h2pi : Complex.I * (((toIcoDiv Real.two_pi_pos a w.arg : ℤ) : ℝ) * (2 * Real.pi) : ℝ) =
      (toIcoDiv Real.two_pi_pos a w.arg : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def pKernelReal (z : ℂ) (φ : ℝ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖1 - z * Complex.exp (-Complex.I * φ)‖ ^ 2

private lemma poissonKernelAlpha_zero_eq {w : ℂ} (hw : ‖w‖ < 1) :
    poissonKernelAlpha 0 w = (((1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
  have h1w : 0 < ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at h
    linarith
  rw [poissonKernelAlpha_apply, zero_add, Real.rpow_one, Complex.ofReal_one, Complex.cpow_one]
  have hden : (1 - w) * (1 - star w) = (((‖1 - w‖ ^ 2 : ℝ) : ℂ)) := by
    have hst : (1 - star w : ℂ) = (starRingEnd ℂ) (1 - w) := by simp
    rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hden, Complex.ofReal_div]

private lemma poissonKernelAlpha_zero_den_pos {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (φ : ℝ) :
    0 < ‖1 - z * Complex.exp (-Complex.I * φ)‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hwnorm : ‖z * Complex.exp (-Complex.I * φ)‖ = ‖z‖ := by
    rw [norm_mul, show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := norm_sub_norm_le (1 : ℂ) (z * Complex.exp (-Complex.I * φ))
  rw [norm_one, hwnorm] at h
  exact sq_pos_of_pos (by linarith)

private lemma poissonKernelAlpha_zero_pos {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (φ : ℝ) :
    0 < pKernelReal z φ := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hnum : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_pos hnum (poissonKernelAlpha_zero_den_pos hz φ)

private lemma poissonKernelAlpha_zero_val {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (φ : ℝ) :
    poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) = (pKernelReal z φ : ℂ) := by
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hwnorm : ‖z * Complex.exp (-Complex.I * φ)‖ = ‖z‖ := by
    rw [norm_mul, show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [poissonKernelAlpha_zero_eq (by rw [hwnorm]; exact hz1), hwnorm, pKernelReal]

private lemma poissonKernelAlpha_zero_continuous {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Continuous (pKernelReal z) := by
  refine Continuous.div continuous_const ?_ fun φ ↦ (poissonKernelAlpha_zero_den_pos hz φ).ne'
  exact ((continuous_const.sub (continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm).pow 2

private lemma poissonKernelAlpha_zero_integral_real {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), pKernelReal z φ = 1 := by
  have hc := poissonKernelAlpha_integral_eq_one (α := 0) (by norm_num) hz
  simp_rw [poissonKernelAlpha_zero_val hz] at hc
  have hcont := poissonKernelAlpha_zero_continuous hz
  have hint_c : IntervalIntegrable (fun φ : ℝ ↦ (pKernelReal z φ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp hcont).intervalIntegrable _ _
  have hre := congrArg Complex.re hc
  rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm hint_c, Complex.one_re] at hre
  simpa [Complex.reCLM_apply] using hre

/-! ### Step 1: Strict Interior Contraction $|u(z)| < 1$ on $\mathbb{D}$ -/

/-- Strict interior contraction: for $\theta \in C^3(\mathbb{R})$ with
$\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$ and $\theta'(\varphi) > 0$, the harmonic
Poisson integral `rkcPoisson θ` maps `Complex.openUnitDisk` into `Complex.openUnitDisk`. -/
theorem norm_rkcPoisson_lt_one {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    ‖rkcPoisson θ z‖ < 1 := by
  by_contra hge
  rw [not_lt] at hge
  have hw_pos : 0 < ‖rkcPoisson θ z‖ := by linarith
  let u₀ : ℂ := star (rkcPoisson θ z) / (‖rkcPoisson θ z‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      div_self hw_pos.ne']
  have hu₀_prod : (u₀ * rkcPoisson θ z).re = ‖rkcPoisson θ z‖ := by
    dsimp only [u₀]
    have hmul : star (rkcPoisson θ z) * rkcPoisson θ z =
        (((‖rkcPoisson θ z‖ ^ 2 : ℝ) : ℂ)) := by
      change (starRingEnd ℂ) (rkcPoisson θ z) * rkcPoisson θ z = _
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [div_mul_eq_mul_div, hmul, ← Complex.ofReal_div, Complex.ofReal_re, sq,
      mul_div_cancel_right₀ _ hw_pos.ne']
  let P : ℝ → ℝ := pKernelReal z
  have hP_pos : ∀ φ, 0 < P φ := fun φ ↦ poissonKernelAlpha_zero_pos hz φ
  have hP_int : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ = 1 :=
    poissonKernelAlpha_zero_integral_real hz
  have hP_eq : ∀ φ : ℝ, poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) = (P φ : ℂ) :=
    fun φ ↦ poissonKernelAlpha_zero_val hz φ
  have hP_cont : Continuous P := poissonKernelAlpha_zero_continuous hz
  have hbnd_cont : Continuous (rkcBoundary θ) := (rkcBoundary_contDiff hθ_c3).continuous
  let g : ℝ → ℝ := fun φ ↦ P φ * (1 - (u₀ * rkcBoundary θ φ).re)
  have hg_cont : Continuous g :=
    hP_cont.mul (continuous_const.sub
      (Complex.continuous_re.comp (continuous_const.mul hbnd_cont)))
  have hg_nn : ∀ φ, 0 ≤ g φ := by
    intro φ
    refine mul_nonneg (hP_pos φ).le (sub_nonneg.mpr ?_)
    have hnorm1 : ‖u₀ * rkcBoundary θ φ‖ = 1 := by
      rw [norm_mul, hu₀_norm, rkcBoundary_norm, mul_one]
    exact (Complex.re_le_norm _).trans_eq hnorm1
  have hintegrand_int : IntervalIntegrable
      (fun φ ↦ (P φ : ℂ) * rkcBoundary θ φ) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp hP_cont).mul hbnd_cont).intervalIntegrable _ _
  have hu_re_eq : (u₀ * rkcPoisson θ z).re =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ * (u₀ * rkcBoundary θ φ).re := by
    rw [rkcPoisson_apply]
    simp_rw [hP_eq]
    have hmul_int : u₀ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), u₀ * ((P φ : ℂ) * rkcBoundary θ φ) := by
      calc u₀ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ)
          = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (u₀ * ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ) := by ring
        _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), u₀ * ((P φ : ℂ) * rkcBoundary θ φ) := by
            rw [intervalIntegral.integral_const_mul]
    rw [hmul_int, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (hintegrand_int.const_mul u₀)]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [Complex.reCLM_apply,
      show u₀ * ((P φ : ℂ) * rkcBoundary θ φ) = (P φ : ℂ) * (u₀ * rkcBoundary θ φ) by ring,
      Complex.re_ofReal_mul]
  have hg_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = 0 := by
    have heq_sub : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), P φ) -
          ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ * (u₀ * rkcBoundary θ φ).re := by
      symm
      calc (∫ φ in (0 : ℝ)..(2 * Real.pi), P φ) -
            ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ * (u₀ * rkcBoundary θ φ).re
          = ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ - P φ * (u₀ * rkcBoundary θ φ).re) :=
            (intervalIntegral.integral_sub (hP_cont.intervalIntegrable _ _)
              ((hP_cont.mul (Complex.continuous_re.comp
                (continuous_const.mul hbnd_cont))).intervalIntegrable _ _)).symm
        _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
            refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [g]; ring
    have hnn_int : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ hg_nn φ
    have hmul_le : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ≤ 0 := by
      rw [heq_sub, mul_sub, hP_int, ← hu_re_eq, hu₀_prod]
      linarith
    have hle0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul_le (inv_pos.mpr Real.two_pi_pos)
    linarith
  have hg_zero : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g φ = 0 := by
    intro φ hφ
    by_contra hne
    have hpos : 0 < g φ := lt_of_le_of_ne (hg_nn φ) (Ne.symm hne)
    have hlt := intervalIntegral.integral_pos Real.two_pi_pos hg_cont.continuousOn
      (fun x _ ↦ hg_nn x) ⟨φ, hφ, hpos⟩
    linarith
  have hconst_val (φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
      rkcBoundary θ φ = star u₀ := by
    have hg0 : g φ = 0 := hg_zero φ hφ
    have hsub0 : 1 - (u₀ * rkcBoundary θ φ).re = 0 :=
      (mul_eq_zero.mp hg0).resolve_left (hP_pos φ).ne'
    have hre1 : (u₀ * rkcBoundary θ φ).re = 1 := by linarith
    have hnorm1 : ‖u₀ * rkcBoundary θ φ‖ = 1 := by
      rw [norm_mul, hu₀_norm, rkcBoundary_norm, mul_one]
    have him0 : (u₀ * rkcBoundary θ φ).im = 0 := by
      have hsq : (u₀ * rkcBoundary θ φ).re * (u₀ * rkcBoundary θ φ).re +
          (u₀ * rkcBoundary θ φ).im * (u₀ * rkcBoundary θ φ).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm1, one_pow]
      rw [hre1] at hsq
      nlinarith
    have hprod1 : u₀ * rkcBoundary θ φ = 1 := Complex.ext hre1 him0
    have hstar : star u₀ * u₀ = 1 := by
      change (starRingEnd ℂ) u₀ * u₀ = 1
      rw [Complex.conj_mul', hu₀_norm]
      norm_num
    calc rkcBoundary θ φ = (star u₀ * u₀) * rkcBoundary θ φ := by rw [hstar, one_mul]
      _ = star u₀ * (u₀ * rkcBoundary θ φ) := by ring
      _ = star u₀ * 1 := by rw [hprod1]
      _ = star u₀ := mul_one _
  have h0_pi : rkcBoundary θ 0 = rkcBoundary θ Real.pi := by
    rw [hconst_val 0 ⟨le_rfl, Real.two_pi_pos.le⟩,
      hconst_val Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
  have hpi_eq : (0 : ℝ) = Real.pi :=
    rkcBoundary_injOn_Ico hθ_per hθ_deriv 0 ⟨le_rfl, by simpa using Real.two_pi_pos⟩
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ h0_pi
  linarith [Real.pi_pos]

/-- Closed-disk bound `‖rkcExt θ z‖ ≤ 1` for all `z ∈ closedBall 0 1`. -/
theorem norm_rkcExt_le_one_closedBall {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖rkcExt θ z‖ ≤ 1 := by
  have hcont := (continuousOn_rkcExt_closedBall hθ_c3 hθ_per).2.2.1
  have hmem : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hz
  have : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hc : ContinuousWithinAt (fun w : ℂ ↦ ‖rkcExt θ w‖) (ball (0 : ℂ) 1) z :=
    (continuous_norm.continuousAt.comp_continuousWithinAt (hcont z hz)).mono ball_subset_closedBall
  refine le_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hw]
  exact (norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hw).le

/-! ### Step 2: Hopf Boundary Estimate and Local Injectivity Near $z = 1$ -/

private noncomputable def rkcDiffMap (θ : ℝ → ℝ) (z v : ℂ) : ℂ :=
  rkcHolDeriv θ z * v + star (rkcAntiDeriv θ z * v)

private lemma rkcDiffMap_add (θ : ℝ → ℝ) (z u v : ℂ) :
    rkcDiffMap θ z (u + v) = rkcDiffMap θ z u + rkcDiffMap θ z v := by
  simp only [rkcDiffMap, mul_add, star_add]
  ring

private lemma rkcDiffMap_sub (θ : ℝ → ℝ) (z u v : ℂ) :
    rkcDiffMap θ z (u - v) = rkcDiffMap θ z u - rkcDiffMap θ z v := by
  simp only [rkcDiffMap, mul_sub, star_sub]
  ring

private lemma rkcDiffMap_smul (θ : ℝ → ℝ) (z : ℂ) (t : ℝ) (v : ℂ) :
    rkcDiffMap θ z (t • v) = t • rkcDiffMap θ z v := by
  dsimp only [rkcDiffMap]
  rw [Complex.real_smul, Complex.real_smul, mul_left_comm (rkcAntiDeriv θ z) (t : ℂ) v, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

private lemma norm_rkcDiffMap_le (θ : ℝ → ℝ) (z v : ℂ) :
    ‖rkcDiffMap θ z v‖ ≤ (‖rkcHolDeriv θ z‖ + ‖rkcAntiDeriv θ z‖) * ‖v‖ := by
  calc ‖rkcDiffMap θ z v‖
      ≤ ‖rkcHolDeriv θ z * v‖ + ‖star (rkcAntiDeriv θ z * v)‖ := norm_add_le _ _
    _ = ‖rkcHolDeriv θ z‖ * ‖v‖ + ‖rkcAntiDeriv θ z‖ * ‖v‖ := by
        rw [norm_mul, norm_star, norm_mul]
    _ = (‖rkcHolDeriv θ z‖ + ‖rkcAntiDeriv θ z‖) * ‖v‖ := by ring

/-- Boundary value of `rkcExt θ` at `z = 1`. -/
theorem rkcExt_one_eq {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    rkcExt θ 1 = rkcBoundary θ 0 := by
  simpa [Complex.unitCircleParam_def] using rkcExt_unitCircleParam hθ_c3 hθ_per 0

private lemma rkcDiffMap_one_I {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    rkcDiffMap θ 1 Complex.I = Complex.I * ((deriv θ (0 : ℝ) : ℝ) : ℂ) * rkcBoundary θ 0 := by
  let γ : ℝ → ℂ := Complex.unitCircleParam
  let F : ℝ → ℂ := fun t ↦ rkcExt θ (γ t)
  have hF_eq : F = rkcBoundary θ := by
    ext t
    exact rkcExt_unitCircleParam hθ_c3 hθ_per t
  have hderiv_bnd :
      HasDerivAt F (Complex.I * ((deriv θ (0 : ℝ) : ℝ) : ℂ) * rkcBoundary θ 0) 0 := by
    have heq_bnd : F = fun t : ℝ ↦ Complex.exp (Complex.I * (θ t : ℂ)) := by
      ext t; rw [hF_eq, rkcBoundary_apply, Complex.unitCircleParam_def]
    rw [heq_bnd]
    have hθ_diff : DifferentiableAt ℝ θ 0 := (hθ_c3.differentiable (by decide)).differentiableAt
    have h_inner : HasDerivAt (fun t : ℝ ↦ Complex.I * (θ t : ℂ))
        (Complex.I * ((deriv θ (0 : ℝ) : ℝ) : ℂ)) 0 := by
      simpa using (hθ_diff.hasDerivAt.ofReal_comp).const_mul Complex.I
    have h_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (θ t : ℂ)))
        (Complex.exp (Complex.I * (θ 0 : ℂ)) * (Complex.I * ((deriv θ (0 : ℝ) : ℝ) : ℂ))) 0 :=
      h_inner.cexp
    refine h_exp.congr_deriv ?_
    rw [rkcBoundary_apply, Complex.unitCircleParam_def]; ring
  have hderiv_γ : HasDerivAt γ Complex.I 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I
    have heq : γ = fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) := by
      ext t; dsimp only [γ]; rw [Complex.unitCircleParam_def]
    rw [heq]
    simpa using h0.cexp
  have hderiv_diff : HasDerivAt F (rkcDiffMap θ 1 Complex.I) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let C_L : ℝ := 1 + ‖rkcHolDeriv θ 1‖ + ‖rkcAntiDeriv θ 1‖
    have hC_L : 0 < C_L := by positivity
    obtain ⟨δ₁, hδ₁, happrox⟩ := uniform_hasFDeriv_rkcExt_closedBall hθ_c3 hθ_per
      (ε / 2) (by positivity)
    have hγ_cont : ContinuousAt γ 0 := hderiv_γ.continuousAt
    have hγ_diff := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv_γ)
      (by positivity : 0 < ε / (2 * C_L))
    have hγ_ball : ∀ᶠ t : ℝ in 𝓝 0, ‖γ t - 1‖ < δ₁ := by
      have hγ0 : γ 0 = 1 := by simp [γ, Complex.unitCircleParam_def]
      have ht : Tendsto (fun t : ℝ ↦ ‖γ t - 1‖) (𝓝 0) (𝓝 0) := by
        simpa [hγ0] using ((hγ_cont.sub (continuousAt_const (y := (1 : ℂ)))).norm).tendsto
      exact ht.eventually (gt_mem_nhds hδ₁)
    filter_upwards [hγ_ball, hγ_diff] with t ht_ball ht_diff
    rw [zero_add] at ht_diff ⊢
    have ht_diff' : ‖γ t - 1 - t • Complex.I‖ ≤ (ε / (2 * C_L)) * ‖t‖ := by
      simpa [γ, Complex.unitCircleParam_def] using ht_diff
    have hγ_cb : γ t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; exact (Complex.norm_unitCircleParam t).le
    have h1_cb : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h_app := happrox 1 h1_cb (γ t) hγ_cb ht_ball
    have hγ_le_t : ‖γ t - 1‖ ≤ ‖t‖ := by
      let φ : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * Complex.I)
      have hexp_d (r : ℝ) : HasDerivAt φ (Complex.exp ((r : ℂ) * Complex.I) * Complex.I) r := by
        simpa using (((hasDerivAt_id r).ofReal_comp).mul_const Complex.I).cexp
      have h_mvt := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := 1)
        (fun s _ ↦ (hexp_d s).differentiableAt)
        (fun s _ ↦ by
          rw [(hexp_d s).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
        (Set.mem_univ 0) (Set.mem_univ t)
      have hsub : γ t - 1 = φ t - φ 0 := by
        simp [γ, φ, Complex.unitCircleParam_def, mul_comm]
      rw [hsub]
      simpa [sub_zero, one_mul] using h_mvt
    have h1 : ‖F t - F 0 - rkcDiffMap θ 1 (γ t - 1)‖ ≤ (ε / 2) * ‖t‖ := by
      have hF0 : F 0 = rkcExt θ 1 := by simp [F, γ, Complex.unitCircleParam_def]
      rw [hF0]
      exact h_app.trans (mul_le_mul_of_nonneg_left hγ_le_t (by positivity))
    have h2 : ‖rkcDiffMap θ 1 (γ t - 1) - t • rkcDiffMap θ 1 Complex.I‖ ≤ (ε / 2) * ‖t‖ := by
      rw [← rkcDiffMap_smul, ← rkcDiffMap_sub]
      calc ‖rkcDiffMap θ 1 (γ t - 1 - t • Complex.I)‖
          ≤ (‖rkcHolDeriv θ 1‖ + ‖rkcAntiDeriv θ 1‖) * ‖γ t - 1 - t • Complex.I‖ :=
            norm_rkcDiffMap_le θ 1 _
        _ ≤ C_L * ((ε / (2 * C_L)) * ‖t‖) := by
            gcongr
            dsimp only [C_L]; linarith
        _ = (ε / 2) * ‖t‖ := by field_simp [hC_L.ne']
    have htri : F t - F 0 - t • rkcDiffMap θ 1 Complex.I =
        (F t - F 0 - rkcDiffMap θ 1 (γ t - 1)) +
          (rkcDiffMap θ 1 (γ t - 1) - t • rkcDiffMap θ 1 Complex.I) := by ring
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith)
  exact (hderiv_diff.unique hderiv_bnd)

private lemma hopf_radial_re_pos {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) :
    0 < (star (rkcBoundary θ 0) * rkcDiffMap θ 1 1).re := by
  have hsm := strictMono_of_deriv_pos' hθ_deriv
  let w₁ := rkcBoundary θ 0
  have hw₁_norm : ‖w₁‖ = 1 := rkcBoundary_norm θ 0
  let K_θ : Set ℝ := Set.Icc (θ (Real.pi / 4) - θ 0) (θ (Real.pi / 2) - θ 0)
  have hK_ne : K_θ.Nonempty :=
    ⟨θ (Real.pi / 4) - θ 0, le_rfl, sub_le_sub_right (hsm.monotone (by linarith [Real.pi_pos])) _⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hK_ne
    (((continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).sub Real.continuous_cos).continuousOn)
  let m₀ : ℝ := 1 - Real.cos x₀
  have hx₀_pos : 0 < x₀ := by
    have hlt : θ 0 < θ (Real.pi / 4) := hsm (by positivity)
    linarith [hx₀_mem.1]
  have hx₀_lt : x₀ < 2 * Real.pi := by
    have hlt : θ (Real.pi / 2) < θ (0 + 2 * Real.pi) := hsm (by linarith [Real.pi_pos])
    rw [hθ_per] at hlt
    linarith [hx₀_mem.2]
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀]
    rw [sub_pos]
    have hle : Real.cos x₀ ≤ 1 := Real.cos_le_one x₀
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsin : Real.sin x₀ = 0 := by
      have hcs := Real.cos_sq_add_sin_sq x₀
      rw [heq, one_pow] at hcs
      nlinarith [sq_nonneg (Real.sin x₀)]
    have hexp : Complex.exp ((x₀ : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, heq, hsin]
      simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hk_real : x₀ = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm] using him
    have hk_gt_r : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.two_pi_pos]
    have hk_lt_r : (k : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; nlinarith [Real.two_pi_pos]
    have hk_gt : (0 : ℤ) < k := Int.cast_pos.mp hk_gt_r
    have hk_lt : k < 1 := Int.cast_lt.mp hk_lt_r
    omega
  have hlower : ∀ r : ℝ, r ∈ Set.Ico (1 / 2 : ℝ) 1 →
      (m₀ / 32) * (1 - r) ≤ 1 - (star w₁ * rkcExt θ (r : ℂ)).re := by
    intro r hr
    have hr_pos : 0 ≤ r := by linarith [hr.1]
    have hrc_disk : (r : ℂ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos]
      exact hr.2
    rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hrc_disk]
    let P : ℝ → ℝ := pKernelReal (r : ℂ)
    have hP_pos : ∀ φ, 0 < P φ := fun φ ↦ poissonKernelAlpha_zero_pos hrc_disk φ
    have hP_int : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ = 1 :=
      poissonKernelAlpha_zero_integral_real hrc_disk
    have hP_eq : ∀ φ : ℝ,
        poissonKernelAlpha 0 ((r : ℂ) * Complex.exp (-Complex.I * φ)) = (P φ : ℂ) :=
      fun φ ↦ poissonKernelAlpha_zero_val hrc_disk φ
    have hP_cont : Continuous P := poissonKernelAlpha_zero_continuous hrc_disk
    have hbnd_cont : Continuous (rkcBoundary θ) := (rkcBoundary_contDiff hθ_c3).continuous
    have hcos_eq (φ : ℝ) : (star w₁ * rkcBoundary θ φ).re = Real.cos (θ φ - θ 0) := by
      dsimp only [w₁]
      rw [rkcBoundary_apply, rkcBoundary_apply, Complex.star_unitCircleParam,
        Complex.unitCircleParam_def, Complex.unitCircleParam_def, ← Complex.exp_add,
        show Complex.I * ((-θ 0 : ℝ) : ℂ) + Complex.I * (θ φ : ℂ) =
          ((θ φ - θ 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    let g : ℝ → ℝ := fun φ ↦ P φ * (1 - Real.cos (θ φ - θ 0))
    have hg_cont : Continuous g :=
      hP_cont.mul (continuous_const.sub
        (Real.continuous_cos.comp (hθ_c3.continuous.sub continuous_const)))
    have hg_nn : ∀ φ, 0 ≤ g φ := fun φ ↦
      mul_nonneg (hP_pos φ).le (sub_nonneg.mpr (Real.cos_le_one _))
    have hre_eq : 1 - (star w₁ * rkcPoisson θ (r : ℂ)).re =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
      have hprod_int : IntervalIntegrable (fun φ : ℝ ↦ (star w₁) * ((P φ : ℂ) * rkcBoundary θ φ))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp hP_cont).mul
          hbnd_cont)).intervalIntegrable _ _
      have hu_re : (star w₁ * rkcPoisson θ (r : ℂ)).re =
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            P φ * Real.cos (θ φ - θ 0) := by
        rw [rkcPoisson_apply]
        simp_rw [hP_eq]
        have hmul_int : star w₁ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ) =
            (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), star w₁ * ((P φ : ℂ) * rkcBoundary θ φ) := by
          calc star w₁ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
                  ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ)
              = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
                  (star w₁ * ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ : ℂ) * rkcBoundary θ φ) := by
                  ring
            _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
                  ∫ φ in (0 : ℝ)..(2 * Real.pi), star w₁ * ((P φ : ℂ) * rkcBoundary θ φ) := by
                rw [intervalIntegral.integral_const_mul]
        rw [hmul_int, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
          ← Complex.reCLM.intervalIntegral_comp_comm hprod_int]
        congr 1
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        rw [Complex.reCLM_apply,
          show star w₁ * ((P φ : ℂ) * rkcBoundary θ φ) =
            (P φ : ℂ) * (star w₁ * rkcBoundary θ φ) by ring,
          Complex.re_ofReal_mul, hcos_eq]
      rw [hu_re, ← hP_int, ← mul_sub]
      congr 1
      calc (∫ φ in (0 : ℝ)..(2 * Real.pi), P φ) -
            ∫ φ in (0 : ℝ)..(2 * Real.pi), P φ * Real.cos (θ φ - θ 0)
          = ∫ φ in (0 : ℝ)..(2 * Real.pi), (P φ - P φ * Real.cos (θ φ - θ 0)) :=
            (intervalIntegral.integral_sub (hP_cont.intervalIntegrable _ _)
              ((hP_cont.mul (Real.continuous_cos.comp
                (hθ_c3.continuous.sub continuous_const))).intervalIntegrable _ _)).symm
        _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
            refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            dsimp only [g]; ring
    have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
    have hpi42 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi22 : Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 4))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 4) (2 * Real.pi))
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 4) (Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (2 * Real.pi))
    have h_i1 : 0 ≤ ∫ φ in (0 : ℝ)..(Real.pi / 4), g φ :=
      intervalIntegral.integral_nonneg hpi4 fun φ _ ↦ hg_nn φ
    have h_i3 : 0 ≤ ∫ φ in (Real.pi / 2)..(2 * Real.pi), g φ :=
      intervalIntegral.integral_nonneg hpi22 fun φ _ ↦ hg_nn φ
    have h_sub_ge : (∫ φ in (Real.pi / 4)..(Real.pi / 2), (m₀ * (1 - r) / 4 : ℝ)) ≤
        ∫ φ in (Real.pi / 4)..(Real.pi / 2), g φ := by
      refine intervalIntegral.integral_mono_on hpi42 (intervalIntegrable_const (μ := volume))
        (hg_cont.intervalIntegrable _ _) fun φ hφ ↦ ?_
      have hP_lb : (1 - r) / 4 ≤ P φ := by
        dsimp only [P, pKernelReal]
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos]
        have hnum : 1 - r ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have hden_le : ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖ ≤ 2 := by
          calc ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖
              ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (-Complex.I * φ)‖ := norm_sub_le _ _
            _ = 1 + r := by
                rw [norm_one, norm_mul,
                  show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                  Real.norm_of_nonneg hr_pos]
            _ ≤ 2 := by linarith [hr.2]
        have hden_sq : ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖ ^ 2 ≤ 4 := by
          calc ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖ ^ 2
              ≤ (2 : ℝ) ^ 2 := by gcongr
            _ = 4 := by norm_num
        have hden_pos : 0 < ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖ ^ 2 :=
          poissonKernelAlpha_zero_den_pos hrc_disk φ
        calc (1 - r) / 4 ≤ (1 - r ^ 2) / 4 := div_le_div_of_nonneg_right hnum (by norm_num)
          _ ≤ (1 - r ^ 2) / ‖1 - (r : ℂ) * Complex.exp (-Complex.I * φ)‖ ^ 2 :=
              div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) hden_pos hden_sq
      have hcos_lb : m₀ ≤ 1 - Real.cos (θ φ - θ 0) := by
        refine hx₀_min ⟨sub_le_sub_right (hsm.monotone hφ.1) _,
          sub_le_sub_right (hsm.monotone hφ.2) _⟩
      have hm₀_nn : 0 ≤ m₀ := hm₀_pos.le
      have h1r_nn : 0 ≤ (1 - r) / 4 := by linarith [hr.2]
      calc m₀ * (1 - r) / 4 = ((1 - r) / 4) * m₀ := by ring
        _ ≤ P φ * (1 - Real.cos (θ φ - θ 0)) :=
            mul_le_mul hP_lb hcos_lb hm₀_nn (hP_pos φ).le
    have hconst_int : ∫ _ in (Real.pi / 4)..(Real.pi / 2), (m₀ * (1 - r) / 4 : ℝ) =
        (Real.pi / 4) * (m₀ * (1 - r) / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; ring
    rw [hre_eq]
    have h_int_ge : (Real.pi / 4) * (m₀ * (1 - r) / 4) ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
      linarith [h_split1, h_split2, h_i1, h_i3, h_sub_ge, hconst_int]
    calc (m₀ / 32) * (1 - r)
        = (2 * Real.pi)⁻¹ * ((Real.pi / 4) * (m₀ * (1 - r) / 4)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ :=
          mul_le_mul_of_nonneg_left h_int_ge (by positivity)
  obtain ⟨δ, hδ, happrox⟩ := uniform_hasFDeriv_rkcExt_closedBall hθ_c3 hθ_per
    (m₀ / 64) (by positivity)
  let r₀ : ℝ := max (1 / 2) (1 - min (δ / 2) (1 / 4))
  have hr₀_mem : r₀ ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_lt (by norm_num) ?_⟩
    have hm : 0 < min (δ / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
    linarith
  have hr₀_dist : ‖(r₀ : ℂ) - 1‖ < δ := by
    have hr₀_ge : 1 - min (δ / 2) (1 / 4) ≤ r₀ := le_max_right _ _
    have hr₀_lt : r₀ < 1 := hr₀_mem.2
    rw [show (r₀ : ℂ) - 1 = ((r₀ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
    have hle : 1 - r₀ ≤ min (δ / 2) (1 / 4) := by linarith
    exact lt_of_le_of_lt (hle.trans (min_le_left _ _)) (by linarith)
  have hr₀_cb : (r₀ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀_mem.1])]
    exact hr₀_mem.2.le
  have h_app := happrox 1 (by simp) (r₀ : ℂ) hr₀_cb hr₀_dist
  have h1r₀_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_mem.2
  have heq_lin : rkcDiffMap θ 1 ((r₀ : ℂ) - 1) = -(1 - r₀) • rkcDiffMap θ 1 1 := by
    rw [show (r₀ : ℂ) - 1 = (-(1 - r₀) : ℝ) • (1 : ℂ) by
      rw [Complex.real_smul, mul_one]; push_cast; ring, rkcDiffMap_smul]
  have hnorm_diff : ‖(r₀ : ℂ) - 1‖ = 1 - r₀ := by
    rw [show (r₀ : ℂ) - 1 = ((r₀ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
  change ‖rkcExt θ (r₀ : ℂ) - rkcExt θ 1 - rkcDiffMap θ 1 ((r₀ : ℂ) - 1)‖ ≤
    (m₀ / 64) * ‖(r₀ : ℂ) - 1‖ at h_app
  rw [heq_lin, hnorm_diff] at h_app
  have hre_app : (star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ))).re ≤
      (1 - r₀) * (star w₁ * rkcDiffMap θ 1 1).re + (m₀ / 64) * (1 - r₀) := by
    have hre_err : (star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ) -
        (1 - r₀) • rkcDiffMap θ 1 1)).re ≤ (m₀ / 64) * (1 - r₀) := by
      have h1 : ‖star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ) -
          (1 - r₀) • rkcDiffMap θ 1 1)‖ ≤ (m₀ / 64) * (1 - r₀) := by
        rw [norm_mul, norm_star, hw₁_norm, one_mul,
          show rkcExt θ 1 - rkcExt θ (r₀ : ℂ) - (1 - r₀) • rkcDiffMap θ 1 1 =
            -(rkcExt θ (r₀ : ℂ) - rkcExt θ 1 - -(1 - r₀) • rkcDiffMap θ 1 1) by
              simp only [neg_smul]; abel,
          norm_neg]
        exact h_app
      exact (Complex.re_le_norm _).trans h1
    have hsplit_re : (star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ) -
        (1 - r₀) • rkcDiffMap θ 1 1)).re =
        (star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ))).re -
          (1 - r₀) * (star w₁ * rkcDiffMap θ 1 1).re := by
      rw [mul_sub, Complex.sub_re, Complex.real_smul,
        show star w₁ * (((1 - r₀ : ℝ) : ℂ) * rkcDiffMap θ 1 1) =
          ((1 - r₀ : ℝ) : ℂ) * (star w₁ * rkcDiffMap θ 1 1) by ring,
        Complex.re_ofReal_mul]
    linarith
  have h1_eq : (star w₁ * (rkcExt θ 1 - rkcExt θ (r₀ : ℂ))).re =
      1 - (star w₁ * rkcExt θ (r₀ : ℂ)).re := by
    rw [rkcExt_one_eq hθ_c3 hθ_per]
    change (star w₁ * (w₁ - rkcExt θ (r₀ : ℂ))).re = _
    rw [mul_sub, Complex.sub_re]
    have hprod1 : star w₁ * w₁ = 1 := by
      change (starRingEnd ℂ) w₁ * w₁ = 1
      rw [Complex.conj_mul', hw₁_norm]
      norm_num
    rw [hprod1, Complex.one_re]
  have h_comb : (m₀ / 64) * (1 - r₀) ≤ (1 - r₀) * (star w₁ * rkcDiffMap θ 1 1).re := by
    have hlow := hlower r₀ hr₀_mem
    linarith [h1_eq, hre_app]
  have hle_div : m₀ / 64 ≤ (star w₁ * rkcDiffMap θ 1 1).re := by nlinarith
  linarith

private lemma det_add_conj (α β : ℂ) :
    (α + star β).re * (α * Complex.I + star (β * Complex.I)).im -
      (α + star β).im * (α * Complex.I + star (β * Complex.I)).re =
      ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Formula `Complex.complexJacobian (rkcPoisson θ) z = ‖rkcHolDeriv θ z‖^2 - ‖rkcAntiDeriv θ z‖^2`
on `Complex.openUnitDisk`. -/
theorem complexJacobian_rkcPoisson_eq {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    Complex.complexJacobian (rkcPoisson θ) z =
      ‖rkcHolDeriv θ z‖ ^ 2 - ‖rkcAntiDeriv θ z‖ ^ 2 := by
  have hev : rkcPoisson θ =ᶠ[𝓝 z] fun w ↦ rkcHol θ w + star (rkcAnti θ w) :=
    Filter.eventuallyEq_of_mem (Complex.isOpen_openUnitDisk.mem_nhds hz) fun w hw ↦ by
      rw [rkcPoisson_eq_rkcExt hθ_c3 hθ_per hw, rkcExt_apply]
  have hf_eq : fderiv ℝ (rkcPoisson θ) z =
      fderiv ℝ (fun w ↦ rkcHol θ w + star (rkcAnti θ w)) z := hev.fderiv_eq
  have hjac_eq : Complex.complexJacobian (rkcPoisson θ) z =
      Complex.complexJacobian (fun w ↦ rkcHol θ w + star (rkcAnti θ w)) z := by
    simp only [Complex.complexJacobian_apply, Complex.planarWirtingerDeriv_eq_fderiv,
      Complex.planarWirtingerDerivBar_eq_fderiv, hf_eq]
  have ha := analyticOnNhd_rkcHol_anti_ball hθ_c3 hθ_per
  have hdh := ha.2.2.1 z hz
  have hda := ha.2.2.2 z hz
  simp only [Complex.star_def] at hjac_eq
  rw [hjac_eq, Complex.complexJacobian_add_conj hdh.differentiableAt hda.differentiableAt,
    hdh.deriv, hda.deriv]

/-- Hopf boundary injectivity and positive radial Jacobian near `z = 1`:
`rkcExt θ` is injective on `closedBall 0 1 ∩ ball 1 ρ` for some `ρ > 0`, and there exists
`r ∈ (0, 1)` where `0 < Complex.complexJacobian (rkcPoisson θ) (r : ℂ)`. -/
theorem rkc_hopf_inj_near_one {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) :
    (∃ ρ > 0, Set.InjOn (rkcExt θ) (closedBall (0 : ℂ) 1 ∩ ball 1 ρ)) ∧
    (∃ r ∈ Set.Ioo (0 : ℝ) 1, 0 < Complex.complexJacobian (rkcPoisson θ) (r : ℂ)) := by
  let w₁ : ℂ := rkcBoundary θ 0
  have hw₁_norm : ‖w₁‖ = 1 := rkcBoundary_norm θ 0
  let a : ℝ := (star w₁ * rkcDiffMap θ 1 1).re
  let b : ℝ := (star w₁ * rkcDiffMap θ 1 1).im
  let d : ℝ := deriv θ 0
  have ha_pos : 0 < a := hopf_radial_re_pos hθ_c3 hθ_per hθ_deriv
  have hd_pos : 0 < d := hθ_deriv 0
  have hLI_eq : star w₁ * rkcDiffMap θ 1 Complex.I = Complex.I * (d : ℂ) := by
    rw [rkcDiffMap_one_I hθ_c3 hθ_per]
    have hprod1 : star w₁ * w₁ = 1 := by
      change (starRingEnd ℂ) w₁ * w₁ = 1
      rw [Complex.conj_mul', hw₁_norm]
      norm_num
    calc star w₁ * (Complex.I * ((d : ℝ) : ℂ) * w₁)
        = Complex.I * (d : ℂ) * (star w₁ * w₁) := by ring
      _ = Complex.I * (d : ℂ) := by rw [hprod1, mul_one]
  have hjac_one : 0 < ‖rkcHolDeriv θ 1‖ ^ 2 - ‖rkcAntiDeriv θ 1‖ ^ 2 := by
    let α : ℂ := star w₁ * rkcHolDeriv θ 1
    let β : ℂ := w₁ * rkcAntiDeriv θ 1
    have hnorm_α : ‖α‖ = ‖rkcHolDeriv θ 1‖ := by
      dsimp only [α]; rw [norm_mul, norm_star, hw₁_norm, one_mul]
    have hnorm_β : ‖β‖ = ‖rkcAntiDeriv θ 1‖ := by
      dsimp only [β]; rw [norm_mul, hw₁_norm, one_mul]
    have hdet := det_add_conj α β
    have hT1 : α + star β = star w₁ * rkcDiffMap θ 1 1 := by
      dsimp only [α, β, rkcDiffMap]
      rw [mul_one, mul_one, star_mul, mul_add]
      ring
    have hTI : α * Complex.I + star (β * Complex.I) = star w₁ * rkcDiffMap θ 1 Complex.I := by
      dsimp only [α, β, rkcDiffMap]
      rw [star_mul, star_mul]
      calc star w₁ * rkcHolDeriv θ 1 * Complex.I +
            star Complex.I * (star (rkcAntiDeriv θ 1) * star w₁)
          = star w₁ * (rkcHolDeriv θ 1 * Complex.I +
              star Complex.I * star (rkcAntiDeriv θ 1)) := by ring
        _ = star w₁ * (rkcHolDeriv θ 1 * Complex.I +
              star (rkcAntiDeriv θ 1 * Complex.I)) := by rw [← star_mul]
    rw [hnorm_α, hnorm_β, hT1, hTI, hLI_eq] at hdet
    have hLI_re : (Complex.I * (d : ℂ)).re = 0 := by simp
    have hLI_im : (Complex.I * (d : ℂ)).im = d := by simp
    rw [hLI_re, hLI_im] at hdet
    rw [← hdet]
    change a * d - b * 0 > 0
    nlinarith [mul_pos ha_pos hd_pos]
  have hcont := continuousOn_rkcExt_closedBall hθ_c3 hθ_per
  have hc_holD : ContinuousWithinAt (rkcHolDeriv θ) (closedBall (0 : ℂ) 1) 1 :=
    hcont.2.2.2.1 1 (by simp)
  have hc_antiD : ContinuousWithinAt (rkcAntiDeriv θ) (closedBall (0 : ℂ) 1) 1 :=
    hcont.2.2.2.2 1 (by simp)
  let c₀ : ℝ := (a * d) / (d + a + |b|)
  have hden_pos : 0 < d + a + |b| := by linarith [abs_nonneg b]
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos ha_pos hd_pos) hden_pos
  have hcoercive : ∀ v : ℂ, c₀ * ‖v‖ ≤ ‖rkcDiffMap θ 1 v‖ := by
    intro v
    have hv_eq : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hLv : star w₁ * rkcDiffMap θ 1 v =
        v.re • (star w₁ * rkcDiffMap θ 1 1) + v.im • (Complex.I * (d : ℂ)) := by
      conv_lhs => rw [hv_eq, rkcDiffMap_add, rkcDiffMap_smul, rkcDiffMap_smul]
      rw [mul_add, mul_smul_comm, mul_smul_comm, hLI_eq]
    have hre_Lv : (star w₁ * rkcDiffMap θ 1 v).re = a * v.re := by
      rw [hLv, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      simp [a]; ring
    have him_Lv : (star w₁ * rkcDiffMap θ 1 v).im = b * v.re + d * v.im := by
      rw [hLv, Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul]
      simp [b]; ring
    have hnorm_eq : ‖star w₁ * rkcDiffMap θ 1 v‖ = ‖rkcDiffMap θ 1 v‖ := by
      rw [norm_mul, norm_star, hw₁_norm, one_mul]
    have hv_re_bd : (a * d) * |v.re| ≤ d * ‖rkcDiffMap θ 1 v‖ := by
      have h1 : |a * v.re| ≤ ‖rkcDiffMap θ 1 v‖ := by
        rw [← hre_Lv, ← hnorm_eq]; exact Complex.abs_re_le_norm _
      rw [abs_mul, abs_of_pos ha_pos] at h1
      nlinarith
    have hv_im_bd : (a * d) * |v.im| ≤ (a + |b|) * ‖rkcDiffMap θ 1 v‖ := by
      have hre1 : a * |v.re| ≤ ‖rkcDiffMap θ 1 v‖ := by
        have h1 : |a * v.re| ≤ ‖rkcDiffMap θ 1 v‖ := by
          rw [← hre_Lv, ← hnorm_eq]; exact Complex.abs_re_le_norm _
        rwa [abs_mul, abs_of_pos ha_pos] at h1
      have him1 : |b * v.re + d * v.im| ≤ ‖rkcDiffMap θ 1 v‖ := by
        rw [← him_Lv, ← hnorm_eq]; exact Complex.abs_im_le_norm _
      have htri : d * |v.im| ≤ |b * v.re + d * v.im| + |b| * |v.re| := by
        have h := abs_add_le (b * v.re + d * v.im) (-(b * v.re))
        have heq : (b * v.re + d * v.im) + -(b * v.re) = d * v.im := by ring
        rw [heq, abs_neg, abs_mul, abs_mul, abs_of_pos hd_pos] at h
        exact h
      have htri2 := mul_le_mul_of_nonneg_left htri ha_pos.le
      have h1 := mul_le_mul_of_nonneg_left him1 ha_pos.le
      have h2 := mul_le_mul_of_nonneg_left hre1 (abs_nonneg b)
      linarith
    have hv_norm : ‖v‖ ≤ |v.re| + |v.im| := Complex.norm_le_abs_re_add_abs_im v
    have hmul_bd : (a * d) * ‖v‖ ≤ (d + a + |b|) * ‖rkcDiffMap θ 1 v‖ := by
      calc (a * d) * ‖v‖ ≤ (a * d) * |v.re| + (a * d) * |v.im| := by
            nlinarith [mul_pos ha_pos hd_pos]
        _ ≤ d * ‖rkcDiffMap θ 1 v‖ + (a + |b|) * ‖rkcDiffMap θ 1 v‖ := add_le_add hv_re_bd hv_im_bd
        _ = (d + a + |b|) * ‖rkcDiffMap θ 1 v‖ := by ring
    dsimp only [c₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [hmul_bd]
  obtain ⟨δ, hδ, happrox⟩ := uniform_hasFDeriv_rkcExt_closedBall hθ_c3 hθ_per
    (c₀ / 4) (div_pos hc₀_pos (by norm_num))
  have hhol_nhds : ∀ᶠ z in nhdsWithin 1 (closedBall (0 : ℂ) 1),
      ‖rkcHolDeriv θ z - rkcHolDeriv θ 1‖ < c₀ / 8 := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hc_holD.eventually (Metric.ball_mem_nhds (rkcHolDeriv θ 1) (div_pos hc₀_pos (by norm_num)))
  have hanti_nhds : ∀ᶠ z in nhdsWithin 1 (closedBall (0 : ℂ) 1),
      ‖rkcAntiDeriv θ z - rkcAntiDeriv θ 1‖ < c₀ / 8 := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hc_antiD.eventually (Metric.ball_mem_nhds (rkcAntiDeriv θ 1) (div_pos hc₀_pos (by norm_num)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hhol_nhds hanti_nhds
  obtain ⟨ρ₁, hρ₁, hρ₁_mem⟩ := hhol_nhds
  obtain ⟨ρ₂, hρ₂, hρ₂_mem⟩ := hanti_nhds
  let ρ : ℝ := min (δ / 2) (min ρ₁ ρ₂)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min hρ₁ hρ₂)
  refine ⟨⟨ρ, hρ_pos, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩, ?_⟩
  · by_contra hne
    have hdist12 : ‖z₂ - z₁‖ < δ := by
      have d1 : dist z₁ 1 < ρ := hz₁.2
      have d2 : dist z₂ 1 < ρ := hz₂.2
      calc ‖z₂ - z₁‖ = dist z₂ z₁ := (dist_eq_norm z₂ z₁).symm
        _ ≤ dist z₂ 1 + dist 1 z₁ := dist_triangle z₂ 1 z₁
        _ = dist z₂ 1 + dist z₁ 1 := by rw [dist_comm 1 z₁]
        _ < ρ + ρ := add_lt_add d2 d1
        _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = δ := by ring
    have h_app := happrox z₁ hz₁.1 z₂ hz₂.1 hdist12
    rw [heq, sub_self, zero_sub, norm_neg] at h_app
    have hdiff_err : ‖rkcDiffMap θ z₁ (z₂ - z₁) - rkcDiffMap θ 1 (z₂ - z₁)‖ ≤
        (c₀ / 4) * ‖z₂ - z₁‖ := by
      have hz1_ρ₁ : dist z₁ 1 < ρ₁ :=
        lt_of_lt_of_le hz₁.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hz1_ρ₂ : dist z₁ 1 < ρ₂ :=
        lt_of_lt_of_le hz₁.2 ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : ‖rkcHolDeriv θ z₁ - rkcHolDeriv θ 1‖ < c₀ / 8 := hρ₁_mem hz1_ρ₁ hz₁.1
      have h2 : ‖rkcAntiDeriv θ z₁ - rkcAntiDeriv θ 1‖ < c₀ / 8 := hρ₂_mem hz1_ρ₂ hz₁.1
      have hsub : rkcDiffMap θ z₁ (z₂ - z₁) - rkcDiffMap θ 1 (z₂ - z₁) =
          (rkcHolDeriv θ z₁ - rkcHolDeriv θ 1) * (z₂ - z₁) +
            star ((rkcAntiDeriv θ z₁ - rkcAntiDeriv θ 1) * (z₂ - z₁)) := by
        simp only [rkcDiffMap, sub_mul, star_sub]
        ring
      rw [hsub]
      calc ‖(rkcHolDeriv θ z₁ - rkcHolDeriv θ 1) * (z₂ - z₁) +
            star ((rkcAntiDeriv θ z₁ - rkcAntiDeriv θ 1) * (z₂ - z₁))‖
          ≤ ‖rkcHolDeriv θ z₁ - rkcHolDeriv θ 1‖ * ‖z₂ - z₁‖ +
            ‖rkcAntiDeriv θ z₁ - rkcAntiDeriv θ 1‖ * ‖z₂ - z₁‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_star, norm_mul]
        _ ≤ (c₀ / 8) * ‖z₂ - z₁‖ + (c₀ / 8) * ‖z₂ - z₁‖ := by gcongr
        _ = (c₀ / 4) * ‖z₂ - z₁‖ := by ring
    have hc_nz : c₀ * ‖z₂ - z₁‖ ≤ (c₀ / 2) * ‖z₂ - z₁‖ := by
      change ‖rkcDiffMap θ z₁ (z₂ - z₁)‖ ≤ (c₀ / 4) * ‖z₂ - z₁‖ at h_app
      have h1 := hcoercive (z₂ - z₁)
      have h2 : ‖rkcDiffMap θ 1 (z₂ - z₁)‖ ≤
          ‖rkcDiffMap θ z₁ (z₂ - z₁)‖ +
            ‖rkcDiffMap θ z₁ (z₂ - z₁) - rkcDiffMap θ 1 (z₂ - z₁)‖ := by
        calc ‖rkcDiffMap θ 1 (z₂ - z₁)‖
            = ‖rkcDiffMap θ z₁ (z₂ - z₁) -
                (rkcDiffMap θ z₁ (z₂ - z₁) - rkcDiffMap θ 1 (z₂ - z₁))‖ := by ring_nf
          _ ≤ ‖rkcDiffMap θ z₁ (z₂ - z₁)‖ +
                ‖rkcDiffMap θ z₁ (z₂ - z₁) - rkcDiffMap θ 1 (z₂ - z₁)‖ := norm_sub_le _ _
      linarith
    have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith
  · have hjac_cont : ContinuousWithinAt
        (fun z : ℂ ↦ ‖rkcHolDeriv θ z‖ ^ 2 - ‖rkcAntiDeriv θ z‖ ^ 2)
        (closedBall (0 : ℂ) 1) 1 :=
      ((continuous_norm.continuousAt.comp_continuousWithinAt hc_holD).pow 2).sub
        ((continuous_norm.continuousAt.comp_continuousWithinAt hc_antiD).pow 2)
    have hpos_nhds : ∀ᶠ z in nhdsWithin 1 (closedBall (0 : ℂ) 1),
        0 < ‖rkcHolDeriv θ z‖ ^ 2 - ‖rkcAntiDeriv θ z‖ ^ 2 :=
      hjac_cont.eventually (Ioi_mem_nhds hjac_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_nhds
    obtain ⟨η, hη, hη_mem⟩ := hpos_nhds
    let r : ℝ := max (1 / 2) (1 - min (η / 2) (1 / 4))
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
      have hm : 0 < min (η / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
      refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    have hr_cb : (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]
      exact hr_mem.2.le
    have hr_disk : (r : ℂ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]
      exact hr_mem.2
    have hr_dist : dist (r : ℂ) 1 < η := by
      rw [dist_eq_norm, show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonpos (by linarith [hr_mem.2]), neg_sub]
      have hle : 1 - r ≤ min (η / 2) (1 / 4) := by
        have := le_max_right (1 / 2 : ℝ) (1 - min (η / 2) (1 / 4))
        linarith
      exact lt_of_le_of_lt (hle.trans (min_le_left _ _)) (by linarith)
    refine ⟨r, hr_mem, ?_⟩
    rw [complexJacobian_rkcPoisson_eq hθ_c3 hθ_per hr_disk]
    exact hη_mem hr_dist hr_cb

end Papers.arxiv_2401_10434
