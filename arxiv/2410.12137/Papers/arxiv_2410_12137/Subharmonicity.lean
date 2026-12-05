module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Subharmonicity Radius and Global Subharmonic Examples (Theorem 1.4 and Proposition 1.5)

This module formalizes Section 1.3 and the corresponding proofs in Section 3 of Bo-Yong Long's
paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`):

1. **Theorem 1.4**: For $\alpha > -1$ and any circle-integrable boundary function
   $f(e^{it}) \ge 0$ on $[0, 2\pi]$, the $\alpha$-harmonic Poisson-type integral
   $u(z) = P_\alpha[f](z)$ is nonnegative on $\mathbb{D}$ and subharmonic on the disk
   $\mathbb{D}_{r_0(\alpha)}$, where
   $$r_0(\alpha) = \begin{cases}
     \dfrac{\sqrt{1+\alpha}-1}{\sqrt{1+\alpha}+1}, & \alpha > 0, \\[6pt]
     1, & \alpha = 0, \\[6pt]
     \dfrac{1-\sqrt{1+\alpha}}{\sqrt{1+\alpha}+1}, & \alpha \in (-1, 0),
   \end{cases}$$
   and the subharmonicity radius $r_0(\alpha)$ is optimal for every $\alpha > -1$.
2. **Proposition 1.5**: For every $\alpha > -1$, there exists a real-valued $\alpha$-harmonic
   function on $\mathbb{D}$ that is subharmonic on the entire unit disk $\mathbb{D}$, explicitly
   given by $u(z) = {}_2F_1(-\alpha/2, -\alpha/2; 1; \|z\|^2)$.

## Main declarations

* `Papers.arxiv_2410_12137.alphaPoissonIntegralReal_nonneg_of_nonneg`: nonnegativity of
  $P_\alpha[f]$ on $\mathbb{D}$ when $f \ge 0$.
* `Papers.arxiv_2410_12137.laplacian_alphaPoissonKernel_nonneg_on_subharmonicBall`:
  $\Delta K_\alpha(z) \ge 0$ on $\overline{\mathbb{D}_{r_0(\alpha)}} \cap \mathbb{D}$.
* `Papers.arxiv_2410_12137.subharmonicOn_alphaPoissonIntegralReal`,
  `Papers.arxiv_2410_12137.subharmonicRadius_optimal`,
  `Papers.arxiv_2410_12137.theorem_1_4`: Theorem 1.4 and sharpness of $r_0(\alpha)$.
* `Papers.arxiv_2410_12137.alphaRadialZeroMode`,
  `Papers.arxiv_2410_12137.isAlphaHarmonicReal_alphaRadialZeroMode`,
  `Papers.arxiv_2410_12137.subharmonicOn_alphaRadialZeroMode`,
  `Papers.arxiv_2410_12137.proposition_1_5`: Proposition 1.5 via
  ${}_2F_1(-\alpha/2, -\alpha/2; 1; \|z\|^2)$.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.3 & Section 3 (`\label{3.7}`–`\label{3.10}`):
  `subharmonicOn_alphaPoissonIntegralReal`, `subharmonicRadius_optimal`, `theorem_1_4`.
* Section 1.3 (`Proposition 1.5`) & Section 3 (`\label{3.11}`–`\label{3.13}`):
  `alphaRadialZeroMode`, `subharmonicOn_alphaRadialZeroMode`, `proposition_1_5`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Gradient Nat Real Topology

/-! ### Nonnegativity and subharmonicity of $K_\alpha$ and $P_\alpha[f]$ -/

/-- For $\alpha > -1$ and a circle-integrable boundary function $f$ with $f(e^{it}) \ge 0$ on
$[0, 2\pi]$, $P_\alpha[f](z) \ge 0$ for all $z \in \mathbb{D}$. -/
theorem alphaPoissonIntegralReal_nonneg_of_nonneg {α : ℝ} (hα : -1 < α) {f : ℂ → ℝ}
    (hf_nonneg : ∀ t ∈ Icc (0 : ℝ) (2 * π), 0 ≤ f (circleMap 0 1 t))
    {z : ℂ} (hz : z ∈ unitDisk) :
    0 ≤ alphaPoissonIntegralReal α f z := by
  rw [alphaPoissonIntegralReal_def, circleAverage_def, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_
  refine mul_nonneg ?_ (hf_nonneg t ht)
  refine (alphaPoissonKernel_pos hα ?_).le
  rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
  exact mem_unitDisk_iff.mp hz

private lemma re_div_one_sub_le {w : ℂ} (hw : ‖w‖ < 1) :
    (w / (1 - w)).re ≤ ‖w‖ / (1 - ‖w‖) := by
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hr1 : r < 1 := hw
  have h1w_ne : 1 - w ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by
      have := congrArg norm (sub_eq_zero.mp h)
      simpa using this.symm
    linarith
  have hnorm_sq : Complex.normSq (1 - w) = 1 - 2 * w.re + r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_mul]
    have hr2 : r ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hpos_nsq : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w_ne
  have hre_div : (w / (1 - w)).re = (w.re - r ^ 2) / Complex.normSq (1 - w) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, mul_neg]
    have hr2 : r ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf at hr2 ⊢
    rw [hr2]
    ring
  rw [hre_div, div_le_div_iff₀ hpos_nsq (sub_pos.mpr hr1), hnorm_sq]
  have hre_le : w.re ≤ r := Complex.re_le_norm w
  nlinarith [sq_nonneg (1 - r)]

private lemma neg_div_one_add_le_re_div_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    -(‖w‖ / (1 + ‖w‖)) ≤ (w / (1 - w)).re := by
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hr1 : r < 1 := hw
  have h1w_ne : 1 - w ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by
      have := congrArg norm (sub_eq_zero.mp h)
      simpa using this.symm
    linarith
  have hnorm_sq : Complex.normSq (1 - w) = 1 - 2 * w.re + r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_mul]
    have hr2 : r ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hpos_nsq : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w_ne
  have hre_div : (w / (1 - w)).re = (w.re - r ^ 2) / Complex.normSq (1 - w) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, mul_neg]
    have hr2 : r ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf at hr2 ⊢
    rw [hr2]
    ring
  rw [hre_div, ← neg_div, div_le_div_iff₀ (by linarith) hpos_nsq, hnorm_sq]
  have hneg_re : -r ≤ w.re := by
    have := Complex.abs_re_le_norm w
    exact (abs_le.mp this).1
  nlinarith

/-- Pointwise Laplacian nonnegativity of $K_\alpha$ on
$\overline{\mathbb{D}_{r_0(\alpha)}} \cap \mathbb{D}$
(eqs. (3.7)–(3.9)). -/
theorem laplacian_alphaPoissonKernel_nonneg_on_subharmonicBall {α : ℝ} (hα : -1 < α) {z : ℂ}
    (hz : z ∈ unitDisk) (hzr : ‖z‖ ≤ subharmonicRadius α) :
    0 ≤ Laplacian.laplacian (alphaPoissonKernel α) z := by
  have hlap_eq := laplacian_alphaPoissonKernel_eq α hz
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_unitDisk_iff] at hz
    nlinarith [norm_nonneg z]
  have hK_pos : 0 < alphaPoissonKernel α z := alphaPoissonKernel_pos hα hz
  suffices h : 0 ≤ (1 - ‖z‖ ^ 2) * Laplacian.laplacian (alphaPoissonKernel α) z from
    nonneg_of_mul_nonneg_right h h1r2
  rw [hlap_eq]
  refine mul_nonneg ?_ hK_pos.le
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_unitDisk_iff.mp hz
  set s : ℝ := Real.sqrt (1 + α)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hrad : subharmonicRadius α = (1 - s) / (s + 1) := subharmonicRadius_of_neg hα_neg
    rw [hrad] at hzr
    have hs_lt1 : s < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hre_ge : -(r / (1 + r)) ≤ (z / (1 - z)).re :=
      neg_div_one_add_le_re_div_one_sub (mem_unitDisk_iff.mp hz)
    have hquad : 0 ≤ α * (α * r ^ 2 + 2 * (α + 2) * r + α) := by
      have hfac : α * (α * r ^ 2 + 2 * (α + 2) * r + α) =
          (1 - s ^ 2) * ((1 - s) - (s + 1) * r) * ((s + 1) - (1 - s) * r) := by
        have hαs : α = s ^ 2 - 1 := by linarith
        rw [hαs]
        ring
      rw [hfac]
      have hf1 : 0 < 1 - s ^ 2 := by nlinarith
      have hf2 : 0 ≤ (1 - s) - (s + 1) * r := by
        have := (le_div_iff₀ (by linarith)).mp hzr
        linarith
      have hf3 : 0 < (s + 1) - (1 - s) * r := by nlinarith
      positivity
    have hbound : α * (α * r ^ 2 + 2 * (α + 2) * r + α) / (1 - r ^ 2) ≤
        α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) - 2 * (α + 2) * (z / (1 - z)).re) := by
      rw [div_le_iff₀ h1r2]
      have h1r_ne : 1 + r ≠ 0 := by linarith
      have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hmul := mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left hre_ge (by linarith : 0 ≤ 2 * (α + 2)))
        (by linarith : α ≤ 0)
      have hid : α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) -
          2 * (α + 2) * (-(r / (1 + r)))) * (1 - r ^ 2) =
          α * (α * r ^ 2 + 2 * (α + 2) * r + α) := by
        rw [h1r2_fac]
        field_simp [h1r_ne, sub_ne_zero.mpr hr1.ne']
        ring
      nlinarith
    exact le_trans (div_nonneg hquad h1r2.le) hbound
  · simp
  · have hrad : subharmonicRadius α = (s - 1) / (s + 1) := subharmonicRadius_of_pos hα_pos
    rw [hrad] at hzr
    have hs_gt1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hre_le : (z / (1 - z)).re ≤ r / (1 - r) :=
      re_div_one_sub_le (mem_unitDisk_iff.mp hz)
    have hquad : 0 ≤ α * (α * r ^ 2 - 2 * (α + 2) * r + α) := by
      have hfac : α * (α * r ^ 2 - 2 * (α + 2) * r + α) =
          α * ((s - 1) - (s + 1) * r) * ((s + 1) - (s - 1) * r) := by
        have hαs : α = s ^ 2 - 1 := by linarith
        rw [hαs]
        ring
      rw [hfac]
      have hf1 : 0 ≤ (s - 1) - (s + 1) * r := by
        have := (le_div_iff₀ (by linarith)).mp hzr
        linarith
      have hf2 : 0 < (s + 1) - (s - 1) * r := by nlinarith
      positivity
    have hbound : α * (α * r ^ 2 - 2 * (α + 2) * r + α) / (1 - r ^ 2) ≤
        α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) - 2 * (α + 2) * (z / (1 - z)).re) := by
      rw [div_le_iff₀ h1r2]
      have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hre_le (by linarith : 0 ≤ 2 * (α + 2)))
        hα_pos.le
      have hid : α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) -
          2 * (α + 2) * (r / (1 - r))) * (1 - r ^ 2) =
          α * (α * r ^ 2 - 2 * (α + 2) * r + α) := by
        rw [h1r2_fac]
        field_simp [h1r_ne, (by linarith : 1 + r ≠ 0)]
        ring
      nlinarith
    exact le_trans (div_nonneg hquad h1r2.le) hbound

private def mulUnitCircleLIE {ζ : ℂ} (hζ : ζ ∈ unitCircle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun w ↦ w * star ζ
      map_add' := fun x y ↦ add_mul x y (star ζ)
      map_smul' := fun c x ↦ by simp [Algebra.smul_def, mul_assoc]
      invFun := fun w ↦ w * ζ
      left_inv := fun w ↦ by
        have h1 : star ζ * ζ = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            mem_unitCircle_iff.mp hζ]
          norm_num
        dsimp only
        rw [mul_assoc, h1, mul_one]
      right_inv := fun w ↦ by
        have h1 : ζ * star ζ = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            mem_unitCircle_iff.mp hζ]
          norm_num
        dsimp only
        rw [mul_assoc, h1, mul_one] }
  norm_map' := fun w ↦ by
    simp [mem_unitCircle_iff.mp hζ]

/-- Rotational covariance of the Laplacian of $K_\alpha$: for $\zeta \in \mathbb{T}$,
$\Delta_z(K_\alpha(z \bar{\zeta})) = (\Delta K_\alpha)(z \bar{\zeta})$. -/
theorem laplacian_alphaPoissonKernel_mul_star (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ unitCircle) (z : ℂ) :
    Laplacian.laplacian (fun w ↦ alphaPoissonKernel α (w * star ζ)) z =
      Laplacian.laplacian (alphaPoissonKernel α) (z * star ζ) := by
  have hcomp : (fun w ↦ alphaPoissonKernel α (w * star ζ)) =
      alphaPoissonKernel α ∘ mulUnitCircleLIE hζ := rfl
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right]
  rfl

/-- Integral representation of $\Delta P_\alpha[f](z)$ on $\mathbb{D}$ (eq. (3.10)):
$$\Delta P_\alpha[f](z) = \frac{1}{2\pi}\int_0^{2\pi} \Delta_z\!\bigl(K_\alpha(z e^{-it})\bigr)
  f(e^{it})\,dt.$$ -/
theorem laplacian_alphaPoissonIntegralReal_eq {α : ℝ} {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) {z : ℂ} (hz : z ∈ unitDisk) :
    Laplacian.laplacian (alphaPoissonIntegralReal α f) z =
      circleAverage (fun ζ ↦
        Laplacian.laplacian (fun w ↦ alphaPoissonKernel α (w * star ζ)) z * f ζ) 0 1 := by
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_unitDisk_iff] at hz
    nlinarith [norm_nonneg z]
  have hu_harm := isAlphaHarmonicReal_alphaPoissonIntegral α hf
  have hK_harm : ∀ t : ℝ, IsAlphaHarmonicReal α
      (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) := fun t ↦
    ⟨fun w hw ↦ ((contDiffAt_alphaPoissonKernel α (by
        rw [mem_unitDisk_iff]
        change ‖w * star (circleMap 0 1 t)‖ < 1
        rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
        exact mem_unitDisk_iff.mp hw)).comp w
      (mulUnitCircleLIE
        (circleMap_mem_sphere 0 zero_le_one t)).contDiff.contDiffAt).contDiffWithinAt,
     fun w hw ↦ alphaOperatorReal_alphaPoissonKernel_mul_star_eq_zero α
       (circleMap_mem_sphere 0 zero_le_one t) hw⟩
  have hu_eq := (alphaOperatorReal_eq_zero_iff α (alphaPoissonIntegralReal α f) hz).mp
    (hu_harm.2 z hz)
  have hK_eq : ∀ t : ℝ,
      (1 - ‖z‖ ^ 2) * Laplacian.laplacian
        (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) z =
      α ^ 2 * alphaPoissonKernel α (z * star (circleMap 0 1 t)) -
        2 * α * fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) z z :=
    fun t ↦ (alphaOperatorReal_eq_zero_iff α _ hz).mp ((hK_harm t).2 z hz)
  set R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith [mem_unitDisk_iff.mp hz]
  set R' : ℝ := (R + 1) / 2
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'1 : R' < 1 := by dsimp only [R']; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith [mem_unitDisk_iff.mp hz]
  have hK_contOn : ContinuousOn (fderiv ℝ (alphaPoissonKernel α)) (Metric.closedBall 0 R) := by
    intro w hw
    have hw1 : w ∈ unitDisk := by
      rw [mem_unitDisk_iff]
      exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hR1
    exact ((contDiffAt_alphaPoissonKernel α hw1).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hK_contOn
  have hC₁_nonneg : 0 ≤ C₁ := le_trans (norm_nonneg _)
    (hC₁ 0 (Metric.mem_closedBall_self hR0.le))
  let mulStarCLM : ℂ → (ℂ →L[ℝ] ℂ) := fun ζ ↦ (ContinuousLinearMap.mul ℝ ℂ).flip (star ζ)
  have hfd_ball : ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasFDerivAt (alphaPoissonIntegralReal α f)
        ((2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f (circleMap 0 1 t) •
          fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) w) w := by
    intro w hw
    have hw_norm : ‖w‖ < 1 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw) hR1.le
    have hfun : alphaPoissonIntegralReal α f = fun y : ℂ ↦ (2 * π)⁻¹ •
        ∫ t in (0 : ℝ)..2 * π,
          f (circleMap 0 1 t) * alphaPoissonKernel α (y * star (circleMap 0 1 t)) := by
      ext y
      rw [alphaPoissonIntegralReal_def, circleAverage_def]
      refine congrArg ((2 * π)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
      ring
    rw [hfun]
    refine HasFDerivAt.const_smul ?_ ((2 * π)⁻¹)
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (y : ℂ) (t : ℝ) ↦
        f (circleMap 0 1 t) * alphaPoissonKernel α (y * star (circleMap 0 1 t)))
      (F' := fun (y : ℂ) (t : ℝ) ↦ f (circleMap 0 1 t) •
        fderiv ℝ (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) y)
      (bound := fun t : ℝ ↦ C₁ * ‖f (circleMap 0 1 t)‖)
      (x₀ := w)
      (hs := Metric.isOpen_ball.mem_nhds hw)
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun y hy ↦ by
        have hy_norm : ‖y‖ < 1 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hy) hR1.le
        have hcont_sphere : ContinuousOn (fun ζ : ℂ ↦ alphaPoissonKernel α (y * star ζ))
            (Metric.sphere (0 : ℂ) |1|) := by
          intro ζ hζ
          refine (contDiffAt_alphaPoissonKernel α ?_).continuousAt.comp_continuousWithinAt
            (by fun_prop)
          rw [mem_unitDisk_iff, norm_mul, norm_star, (by simpa using hζ : ‖ζ‖ = 1), mul_one]
          exact hy_norm
        rw [uIoc_of_le (by positivity)]
        exact (hf.mul_continuousOn hcont_sphere).aestronglyMeasurable)
      (by
        have hcont_sphere : ContinuousOn (fun ζ : ℂ ↦ alphaPoissonKernel α (w * star ζ))
            (Metric.sphere (0 : ℂ) |1|) := by
          intro ζ hζ
          refine (contDiffAt_alphaPoissonKernel α ?_).continuousAt.comp_continuousWithinAt
            (by fun_prop)
          rw [mem_unitDisk_iff, norm_mul, norm_star, (by simpa using hζ : ‖ζ‖ = 1), mul_one]
          exact hw_norm
        exact hf.mul_continuousOn hcont_sphere)
      (by
        have hrew : (fun t : ℝ ↦ f (circleMap 0 1 t) •
              fderiv ℝ (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) w) =
            fun t : ℝ ↦ f (circleMap 0 1 t) •
              ((fderiv ℝ (alphaPoissonKernel α) (w * star (circleMap 0 1 t))).comp
                (mulStarCLM (circleMap 0 1 t))) := by
          ext t v
          have h1 : (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) =
              alphaPoissonKernel α ∘ mulStarCLM (circleMap 0 1 t) := rfl
          rw [h1, fderiv_comp w
            ((contDiffAt_alphaPoissonKernel α (by
              rw [mem_unitDisk_iff]
              change ‖w * star (circleMap 0 1 t)‖ < 1
              rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
              exact hw_norm)).differentiableAt two_ne_zero)
            (mulStarCLM (circleMap 0 1 t)).differentiableAt, ContinuousLinearMap.fderiv]
          rfl
        rw [hrew]
        have hcont_sphere : ContinuousOn
            (fun ζ : ℂ ↦ (fderiv ℝ (alphaPoissonKernel α) (w * star ζ)).comp (mulStarCLM ζ))
            (Metric.sphere (0 : ℂ) |1|) := by
          refine ContinuousOn.clm_comp ?_ ?_
          · refine hK_contOn.comp (by fun_prop : Continuous fun ζ : ℂ ↦ w * star ζ).continuousOn
              fun ζ hζ ↦ ?_
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_star,
              (by simpa using hζ : ‖ζ‖ = 1), mul_one]
            exact (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
          · exact (by fun_prop : Continuous mulStarCLM).continuousOn
        rw [uIoc_of_le (by positivity)]
        exact (hf.smul_continuousOn hcont_sphere).aestronglyMeasurable)
      (Eventually.of_forall fun t _ (y : ℂ) hy ↦ by
        have h1 : (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) =
            alphaPoissonKernel α ∘ mulStarCLM (circleMap 0 1 t) := rfl
        have hy_norm : ‖y * star (circleMap 0 1 t)‖ ≤ R := by
          rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
          exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < R).le
        have hy_diff := (contDiffAt_alphaPoissonKernel α (by
          rw [mem_unitDisk_iff]; exact lt_of_le_of_lt hy_norm hR1)).differentiableAt two_ne_zero
        have hfd_eq : fderiv ℝ (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) y =
            (fderiv ℝ (alphaPoissonKernel α) (y * star (circleMap 0 1 t))).comp
              (mulStarCLM (circleMap 0 1 t)) := by
          rw [h1, fderiv_comp y hy_diff (mulStarCLM (circleMap 0 1 t)).differentiableAt,
            ContinuousLinearMap.fderiv]
          rfl
        rw [norm_smul, Real.norm_eq_abs, hfd_eq, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc ‖(fderiv ℝ (alphaPoissonKernel α) (y * star (circleMap 0 1 t))).comp
                (mulStarCLM (circleMap 0 1 t))‖
            ≤ ‖fderiv ℝ (alphaPoissonKernel α) (y * star (circleMap 0 1 t))‖ *
                ‖mulStarCLM (circleMap 0 1 t)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C₁ * 1 := by
              refine mul_le_mul
                (hC₁ _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm))
                ?_ (norm_nonneg _) hC₁_nonneg
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                change ‖v * star (circleMap 0 1 t)‖ ≤ 1 * ‖v‖
                rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one, one_mul]
          _ = C₁ := mul_one C₁)
      (hf.norm.const_mul C₁)
      (Eventually.of_forall fun t _ (y : ℂ) hy ↦ by
        have h1 : (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) =
            alphaPoissonKernel α ∘ mulStarCLM (circleMap 0 1 t) := rfl
        have hy_norm : ‖y * star (circleMap 0 1 t)‖ < 1 := by
          rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
          exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hy) hR1.le
        have hy_diff := (contDiffAt_alphaPoissonKernel α
          (mem_unitDisk_iff.mpr hy_norm)).differentiableAt two_ne_zero
        have hcomp_fd := hy_diff.hasFDerivAt.comp y (mulStarCLM (circleMap 0 1 t)).hasFDerivAt
        rw [← h1] at hcomp_fd
        have hfd_eq : fderiv ℝ (fun u : ℂ ↦ alphaPoissonKernel α (u * star (circleMap 0 1 t))) y =
            (fderiv ℝ (alphaPoissonKernel α) (y * star (circleMap 0 1 t))).comp
              (mulStarCLM (circleMap 0 1 t)) := hcomp_fd.fderiv
        rw [hfd_eq]
        exact hcomp_fd.const_mul (f (circleMap 0 1 t)))
    exact hfd_int
  have hfd_z : fderiv ℝ (alphaPoissonIntegralReal α f) z z =
      circleAverage (fun ζ ↦
        fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star ζ)) z z * f ζ) 0 1 := by
    have h1_int : IntervalIntegrable
        (fun t : ℝ ↦ f (circleMap 0 1 t) •
          fderiv ℝ (fun x ↦ alphaPoissonKernel α (x * star (circleMap 0 1 t))) z)
        volume 0 (2 * π) := by
      have hrew : (fun t : ℝ ↦ f (circleMap 0 1 t) •
            fderiv ℝ (fun x ↦ alphaPoissonKernel α (x * star (circleMap 0 1 t))) z) =
          fun t : ℝ ↦ f (circleMap 0 1 t) •
            ((fderiv ℝ (alphaPoissonKernel α) (z * star (circleMap 0 1 t))).comp
              (mulStarCLM (circleMap 0 1 t))) := by
        ext t x
        have h1 : (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) =
            alphaPoissonKernel α ∘ mulStarCLM (circleMap 0 1 t) := rfl
        rw [h1, fderiv_comp z
          ((contDiffAt_alphaPoissonKernel α (by
            rw [mem_unitDisk_iff]
            change ‖z * star (circleMap 0 1 t)‖ < 1
            rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
            exact mem_unitDisk_iff.mp hz)).differentiableAt two_ne_zero)
          (mulStarCLM (circleMap 0 1 t)).differentiableAt, ContinuousLinearMap.fderiv]
        rfl
      rw [hrew]
      have hcont_sphere : ContinuousOn
          (fun ζ : ℂ ↦ (fderiv ℝ (alphaPoissonKernel α) (z * star ζ)).comp (mulStarCLM ζ))
          (Metric.sphere (0 : ℂ) |1|) := by
        refine ContinuousOn.clm_comp ?_ ?_
        · refine hK_contOn.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z * star ζ).continuousOn
            fun ζ hζ ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_star,
            (by simpa using hζ : ‖ζ‖ = 1), mul_one]
          dsimp only [R]; linarith [mem_unitDisk_iff.mp hz]
        · exact (by fun_prop : Continuous mulStarCLM).continuousOn
      exact hf.smul_continuousOn hcont_sphere
    rw [(hfd_ball z hzR).fderiv, circleAverage_def, smul_apply, smul_eq_mul, smul_eq_mul,
      ContinuousLinearMap.intervalIntegral_apply h1_int z]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  apply mul_left_cancel₀ h1r2.ne'
  rw [hu_eq, hfd_z, alphaPoissonIntegralReal_def, circleAverage_def, circleAverage_def,
    circleAverage_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  have h0_int : IntervalIntegrable
      (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t))
      volume 0 (2 * π) := by
    have hcont0 : ContinuousOn (fun ζ : ℂ ↦ alphaPoissonKernel α (z * star ζ))
        (Metric.sphere (0 : ℂ) |1|) := by
      intro ζ hζ
      refine (contDiffAt_alphaPoissonKernel α ?_).continuousAt.comp_continuousWithinAt
        (by fun_prop)
      rw [mem_unitDisk_iff, norm_mul, norm_star, (by simpa using hζ : ‖ζ‖ = 1), mul_one]
      exact mem_unitDisk_iff.mp hz
    exact hf.continuousOn_mul hcont0
  have h1_z_int : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) z z *
        f (circleMap 0 1 t)) volume 0 (2 * π) := by
    have hrew : (fun t : ℝ ↦
          fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) z z *
            f (circleMap 0 1 t)) =
        fun t : ℝ ↦
          (fderiv ℝ (alphaPoissonKernel α) (z * star (circleMap 0 1 t)))
            (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t) := by
      ext t
      have h1 : (fun w ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) =
          alphaPoissonKernel α ∘ mulStarCLM (circleMap 0 1 t) := rfl
      rw [h1, fderiv_comp z
        ((contDiffAt_alphaPoissonKernel α (by
          rw [mem_unitDisk_iff]
          change ‖z * star (circleMap 0 1 t)‖ < 1
          rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
          exact mem_unitDisk_iff.mp hz)).differentiableAt two_ne_zero)
        (mulStarCLM (circleMap 0 1 t)).differentiableAt, ContinuousLinearMap.fderiv]
      rfl
    rw [hrew]
    have hcont1 : ContinuousOn
        (fun ζ : ℂ ↦ (fderiv ℝ (alphaPoissonKernel α) (z * star ζ)) (z * star ζ))
        (Metric.sphere (0 : ℂ) |1|) := by
      refine ContinuousOn.clm_apply ?_ (by fun_prop)
      refine hK_contOn.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z * star ζ).continuousOn
        fun ζ hζ ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_star,
        (by simpa using hζ : ‖ζ‖ = 1), mul_one]
      dsimp only [R]; linarith [mem_unitDisk_iff.mp hz]
    exact hf.continuousOn_mul hcont1
  rw [← intervalIntegral.integral_const_mul (r := α ^ 2),
    ← mul_assoc (2 * α),
    ← intervalIntegral.integral_const_mul (r := 2 * α * (2 * π)⁻¹),
    ← mul_assoc (1 - ‖z‖ ^ 2),
    ← intervalIntegral.integral_const_mul (r := (1 - ‖z‖ ^ 2) * (2 * π)⁻¹),
    ← intervalIntegral.integral_sub ((h0_int.const_mul (2 * π)⁻¹).const_mul (α ^ 2))
      (h1_z_int.const_mul (2 * α * (2 * π)⁻¹))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  linear_combination (2 * π)⁻¹ * f (circleMap 0 1 t) * (hK_eq t).symm

/-- **Theorem 1.4 (subharmonicity part)**: for every $\alpha > -1$ and every
circle-integrable boundary function $f : \mathbb{C} \to \mathbb{R}$ with $f(e^{it}) \ge 0$ on
$[0, 2\pi]$, the $\alpha$-harmonic Poisson-type integral $u = P_\alpha[f]$ is subharmonic on
$\mathbb{D}_{r_0(\alpha)}$. -/
theorem subharmonicOn_alphaPoissonIntegralReal {α : ℝ} (hα : -1 < α) {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1)
    (hf_nonneg : ∀ t ∈ Icc (0 : ℝ) (2 * π), 0 ≤ f (circleMap 0 1 t)) :
    TauCeti.SubharmonicOn (alphaPoissonIntegralReal α f) (Metric.ball 0 (subharmonicRadius α)) := by
  have hrad := subharmonicRadius_pos_and_le_one hα
  have hsub_disk : Metric.ball (0 : ℂ) (subharmonicRadius α) ⊆ unitDisk :=
    Metric.ball_subset_ball hrad.2
  refine subharmonicOn_of_contDiffOn_laplacian_nonneg Metric.isOpen_ball
    ((isAlphaHarmonicReal_alphaPoissonIntegral α hf).1.mono hsub_disk) fun z hz ↦ ?_
  rw [laplacian_alphaPoissonIntegralReal_eq hf (hsub_disk hz), circleAverage_def, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_
  refine mul_nonneg ?_ (hf_nonneg t ht)
  rw [laplacian_alphaPoissonKernel_mul_star α (circleMap_mem_sphere 0 zero_le_one t) z]
  refine laplacian_alphaPoissonKernel_nonneg_on_subharmonicBall hα ?_ ?_
  · rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
    exact mem_unitDisk_iff.mp (hsub_disk hz)
  · rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < subharmonicRadius α).le

/-- **Theorem 1.4 (optimality of $r_0(\alpha)$)**: for every $\alpha > -1$ and
every radius $R \in (r_0(\alpha), 1]$, there exists a continuous strictly positive boundary function
$f : \mathbb{C} \to \mathbb{R}$ on $\mathbb{T}$ such that $P_\alpha[f]$ fails to be subharmonic
on $\mathbb{D}_R$. -/
theorem subharmonicRadius_optimal {α : ℝ} (hα : -1 < α) {R : ℝ}
    (hR : subharmonicRadius α < R) (hR1 : R ≤ 1) :
    ∃ f : ℂ → ℝ, Continuous f ∧ (∀ ζ ∈ unitCircle, 0 < f ζ) ∧
      ¬ TauCeti.SubharmonicOn (alphaPoissonIntegralReal α f) (Metric.ball 0 R) := by
  have hrad := subharmonicRadius_pos_and_le_one hα
  have hα_ne : α ≠ 0 := by
    rintro rfl
    rw [subharmonicRadius_zero] at hR
    linarith
  have hrad_lt1 : subharmonicRadius α < 1 := lt_of_lt_of_le hR hR1
  set r : ℝ := (subharmonicRadius α + R) / 2
  have hr_gt : subharmonicRadius α < r := by dsimp only [r]; linarith
  have hr_lt_R : r < R := by dsimp only [r]; linarith
  have hr_lt1 : r < 1 := lt_of_lt_of_le hr_lt_R hR1
  have hr_pos : 0 < r := lt_trans hrad.1 hr_gt
  set z₀ : ℂ := if 0 < α then (r : ℂ) else -(r : ℂ)
  have hz₀_norm : ‖z₀‖ = r := by
    dsimp only [z₀]
    split_ifs <;> simp [abs_of_pos hr_pos]
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hz₀_norm]; exact hr_lt_R
  have hz₀_disk : z₀ ∈ unitDisk := Metric.ball_subset_ball hR1 hz₀_mem
  have hlap_neg : Laplacian.laplacian (alphaPoissonKernel α) z₀ < 0 := by
    have hlap_eq := laplacian_alphaPoissonKernel_eq α hz₀_disk
    have h1r2 : 0 < 1 - ‖z₀‖ ^ 2 := by rw [hz₀_norm]; nlinarith
    have hK_pos : 0 < alphaPoissonKernel α z₀ := alphaPoissonKernel_pos hα hz₀_disk
    suffices h : (1 - ‖z₀‖ ^ 2) * Laplacian.laplacian (alphaPoissonKernel α) z₀ < 0 from
      neg_of_mul_neg_right h h1r2.le
    rw [hlap_eq]
    refine mul_neg_of_neg_of_pos ?_ hK_pos
    set s : ℝ := Real.sqrt (1 + α)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · have hz₀_eq : z₀ = -(r : ℂ) := by
        dsimp only [z₀]
        split_ifs with h_if
        · linarith
        · rfl
      have hre_val : (z₀ / (1 - z₀)).re = -(r / (1 + r)) := by
        rw [hz₀_eq]
        have h1r_ne : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hcast : -(r : ℂ) / (1 - -(r : ℂ)) = ((-r / (1 + r) : ℝ) : ℂ) := by
          push_cast; field_simp [h1r_ne]; ring
        rw [hcast, Complex.ofReal_re]; ring
      rw [hz₀_norm, hre_val]
      have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hid : α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) -
          2 * (α + 2) * (-(r / (1 + r)))) =
          α * (α * r ^ 2 + 2 * (α + 2) * r + α) / (1 - r ^ 2) := by
        rw [h1r2_fac]
        field_simp [(by linarith : 1 + r ≠ 0), sub_ne_zero.mpr hr_lt1.ne']
        ring
      rw [hid, div_neg_iff]
      right
      refine ⟨?_, by nlinarith⟩
      have hfac : α * (α * r ^ 2 + 2 * (α + 2) * r + α) =
          (1 - s ^ 2) * ((1 - s) - (s + 1) * r) * ((s + 1) - (1 - s) * r) := by
        have hαs : α = s ^ 2 - 1 := by linarith
        rw [hαs]; ring
      rw [hfac, subharmonicRadius_of_neg hα_neg] at *
      have hs_lt1 : s < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have hf1 : 0 < 1 - s ^ 2 := by nlinarith
      have hf2 : (1 - s) - (s + 1) * r < 0 := by
        have := (div_lt_iff₀ (by linarith)).mp hr_gt
        linarith
      have hf3 : 0 < (s + 1) - (1 - s) * r := by nlinarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf1 hf2) hf3
    · have hz₀_eq : z₀ = (r : ℂ) := by
        dsimp only [z₀]
        split_ifs with h_if
        · rfl
        · linarith
      have hre_val : (z₀ / (1 - z₀)).re = r / (1 - r) := by
        rw [hz₀_eq]
        have h1r_ne : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hcast : (r : ℂ) / (1 - (r : ℂ)) = ((r / (1 - r) : ℝ) : ℂ) := by
          push_cast; field_simp [h1r_ne]
        rw [hcast, Complex.ofReal_re]
      rw [hz₀_norm, hre_val]
      have h1r2_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hid : α * (α + 4 * (α + 1) * (r ^ 2 / (1 - r ^ 2)) -
          2 * (α + 2) * (r / (1 - r))) =
          α * (α * r ^ 2 - 2 * (α + 2) * r + α) / (1 - r ^ 2) := by
        rw [h1r2_fac]
        field_simp [sub_ne_zero.mpr hr_lt1.ne', (by linarith : 1 + r ≠ 0)]
        ring
      rw [hid, div_neg_iff]
      right
      refine ⟨?_, by nlinarith⟩
      have hfac : α * (α * r ^ 2 - 2 * (α + 2) * r + α) =
          α * ((s - 1) - (s + 1) * r) * ((s + 1) - (s - 1) * r) := by
        have hαs : α = s ^ 2 - 1 := by linarith
        rw [hαs]; ring
      rw [hfac, subharmonicRadius_of_pos hα_pos] at *
      have hs_gt1 : 1 < s := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hf1 : (s - 1) - (s + 1) * r < 0 := by
        have := (div_lt_iff₀ (by linarith)).mp hr_gt
        linarith
      have hf2 : 0 < (s + 1) - (s - 1) * r := by nlinarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα_pos hf1) hf2
  let L : ℂ → ℝ := fun ζ ↦ Laplacian.laplacian (alphaPoissonKernel α) (z₀ * star ζ)
  have hL_contOn : ContinuousOn L unitCircle := by
    have hc2 : ContDiffOn ℝ 2 (alphaPoissonKernel α) (Metric.ball 0 ((r + 1) / 2)) := fun w hw ↦
      (contDiffAt_alphaPoissonKernel α (by
        rw [mem_unitDisk_iff]
        have : ‖w‖ < (r + 1) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        linarith)).contDiffWithinAt
    refine (hc2.continuousOn_laplacian Metric.isOpen_ball).comp
      (by fun_prop : Continuous fun ζ : ℂ ↦ z₀ * star ζ).continuousOn
      fun ζ hζ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_star,
      mem_unitCircle_iff.mp hζ, mul_one, hz₀_norm]
    linarith
  have hL1 : L 1 = Laplacian.laplacian (alphaPoissonKernel α) z₀ := by simp [L]
  have hL1_neg : L 1 < 0 := hL1 ▸ hlap_neg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hL_contOn 1 (by simp) (-L 1 / 2)
    (by linarith)
  obtain ⟨M_L, hM_L⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hL_contOn
  have hM_L_nonneg : 0 ≤ M_L := le_trans (norm_nonneg _) (hM_L 1 (by simp))
  let g : ℂ → ℝ := fun ζ ↦ max 0 (1 - ‖ζ - 1‖ ^ 2 / δ ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_nonneg : ∀ ζ : ℂ, 0 ≤ g ζ := fun _ ↦ le_max_left 0 _
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    norm_num
  have hLg_le : ∀ ζ ∈ unitCircle, L ζ * g ζ ≤ (L 1 / 2) * g ζ := by
    intro ζ hζ
    by_cases hdist : dist ζ 1 < δ
    · have hLζ := hδ ζ hζ hdist
      rw [Real.dist_eq, abs_lt] at hLζ
      exact mul_le_mul_of_nonneg_right (by linarith) (hg_nonneg ζ)
    · push Not at hdist
      have hg0 : g ζ = 0 := by
        dsimp only [g]
        rw [max_eq_left_iff, sub_nonpos, one_le_div (sq_pos_of_pos hδ_pos)]
        have hnorm_ge : δ ≤ ‖ζ - 1‖ := by simpa [dist_eq_norm] using hdist
        nlinarith
      simp [hg0]
  have hg_avg_pos : 0 < circleAverage g 0 1 := by
    rw [circleAverage_def, smul_eq_mul]
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos (by positivity) (by fun_prop)
      (fun t _ ↦ hg_nonneg _) ⟨0, ⟨le_rfl, by positivity⟩, by simp [circleMap, hg1]⟩
  have hL1_quarter_pos : 0 < (-L 1) / 4 := by linarith
  have hML_pos : 0 < M_L + 1 := by linarith
  set ε : ℝ := min 1 (((-L 1) / 4) * circleAverage g 0 1 / (M_L + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (mul_pos hL1_quarter_pos hg_avg_pos) hML_pos)
  have hε_le : ε * M_L ≤ ((-L 1) / 4) * circleAverage g 0 1 := by
    have h1 : ε ≤ ((-L 1) / 4) * circleAverage g 0 1 / (M_L + 1) := min_le_right _ _
    have h2 := (le_div_iff₀ hML_pos).mp h1
    nlinarith
  let f : ℂ → ℝ := fun ζ ↦ g ζ + ε
  have hf_cont : Continuous f := by fun_prop
  have hf_int : CircleIntegrable f 0 1 :=
    (hf_cont.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * π)
  have hg_int : CircleIntegrable g 0 1 :=
    (hg_cont.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * π)
  have hf_pos : ∀ ζ ∈ unitCircle, 0 < f ζ := fun ζ _ ↦ by
    dsimp only [f]; linarith [hg_nonneg ζ]
  refine ⟨f, hf_cont, hf_pos, ?_⟩
  refine not_subharmonicOn_of_laplacian_neg_at Metric.isOpen_ball
    ((isAlphaHarmonicReal_alphaPoissonIntegral α hf_int).1.mono
      (Metric.ball_subset_ball hR1)) hz₀_mem ?_
  rw [laplacian_alphaPoissonIntegralReal_eq hf_int hz₀_disk]
  have hL_int : CircleIntegrable L 0 1 :=
    (hL_contOn.comp (continuous_circleMap 0 1).continuousOn
      fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t).intervalIntegrable_of_Icc (by positivity)
  have hLg_int : CircleIntegrable (fun ζ ↦ L ζ * g ζ) 0 1 :=
    hL_int.mul_continuousOn hg_cont.continuousOn
  have havg_split :
      circleAverage (fun ζ ↦ Laplacian.laplacian (fun w ↦ alphaPoissonKernel α (w * star ζ)) z₀ *
        f ζ) 0 1 =
      circleAverage (fun ζ ↦ L ζ * g ζ) 0 1 + ε * circleAverage L 0 1 := by
    have hcongr : EqOn
        (fun ζ ↦ Laplacian.laplacian (fun w ↦ alphaPoissonKernel α (w * star ζ)) z₀ * f ζ)
        (fun ζ ↦ L ζ * g ζ + ε * L ζ) (Metric.sphere (0 : ℂ) |1|) := by
      intro ζ hζ
      dsimp only
      have hζ' : ζ ∈ unitCircle := by simpa [mem_unitCircle_iff] using hζ
      rw [laplacian_alphaPoissonKernel_mul_star α hζ' z₀]
      dsimp only [L, f]
      ring
    have hepsL_int : CircleIntegrable (fun ζ ↦ ε * L ζ) 0 1 :=
      ((hL_contOn.const_mul ε).comp (continuous_circleMap 0 1).continuousOn
        fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t).intervalIntegrable_of_Icc (by positivity)
    have hsmul_eq : circleAverage (fun ζ ↦ ε * L ζ) 0 1 = ε * circleAverage L 0 1 := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [circleAverage_congr_sphere hcongr]
    change circleAverage ((fun ζ ↦ L ζ * g ζ) + (fun ζ ↦ ε * L ζ)) 0 1 = _
    rw [circleAverage_add hLg_int hepsL_int, hsmul_eq]
  have havg_Lg_le : circleAverage (fun ζ ↦ L ζ * g ζ) 0 1 ≤ (L 1 / 2) * circleAverage g 0 1 := by
    have hhalf_int : CircleIntegrable (fun ζ ↦ (L 1 / 2) * g ζ) 0 1 :=
      ((hg_cont.const_mul (L 1 / 2)).comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * π)
    have hsmul_eq : circleAverage (fun ζ ↦ (L 1 / 2) * g ζ) 0 1 =
        (L 1 / 2) * circleAverage g 0 1 := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [← hsmul_eq]
    exact circleAverage_mono hLg_int hhalf_int fun ζ hζ ↦
      hLg_le ζ (by simpa [mem_unitCircle_iff] using hζ)
  have havg_L_le : circleAverage L 0 1 ≤ M_L := by
    have hconst : M_L = circleAverage (fun _ : ℂ ↦ M_L) 0 1 := (circleAverage_const M_L 0 1).symm
    rw [hconst]
    exact circleAverage_mono hL_int (circleIntegrable_const M_L 0 1) fun ζ hζ ↦
      le_trans (Real.le_norm_self _) (hM_L ζ (by simpa using hζ))
  rw [havg_split]
  nlinarith

/-- **Theorem 1.4**: for every $\alpha > -1$ and every circle-integrable
$f : \mathbb{C} \to \mathbb{R}$ with $f(e^{it}) \ge 0$ on $[0, 2\pi]$, $P_\alpha[f]$ is nonnegative
on $\mathbb{D}$ and subharmonic on $\mathbb{D}_{r_0(\alpha)}$, and $r_0(\alpha)$ is optimal. -/
theorem theorem_1_4 {α : ℝ} (hα : -1 < α) :
    (∀ {f : ℂ → ℝ}, CircleIntegrable f 0 1 →
      (∀ t ∈ Icc (0 : ℝ) (2 * π), 0 ≤ f (circleMap 0 1 t)) →
      (∀ z ∈ unitDisk, 0 ≤ alphaPoissonIntegralReal α f z) ∧
        TauCeti.SubharmonicOn (alphaPoissonIntegralReal α f)
          (Metric.ball 0 (subharmonicRadius α))) ∧
    (∀ {R : ℝ}, subharmonicRadius α < R → R ≤ 1 →
      ∃ f : ℂ → ℝ, Continuous f ∧ (∀ ζ ∈ unitCircle, 0 < f ζ) ∧
        ¬ TauCeti.SubharmonicOn (alphaPoissonIntegralReal α f) (Metric.ball 0 R)) :=
  ⟨fun hf hf_nonneg ↦ ⟨fun _ hz ↦ alphaPoissonIntegralReal_nonneg_of_nonneg hα hf_nonneg hz,
      subharmonicOn_alphaPoissonIntegralReal hα hf hf_nonneg⟩,
    fun hR hR1 ↦ subharmonicRadius_optimal hα hR hR1⟩

/-! ### Global subharmonic $\alpha$-harmonic functions on $\mathbb{D}$ (Proposition 1.5) -/

/-- The radial zero-mode $\alpha$-harmonic function
$u_0(z) = {}_2F_1(-\alpha/2, -\alpha/2; 1; \|z\|^2)$ used in the proof of Proposition 1.5. -/
def alphaRadialZeroMode (α : ℝ) (z : ℂ) : ℝ :=
  ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (‖z‖ ^ 2)

/-- Unfolding lemma for `alphaRadialZeroMode`. -/
theorem alphaRadialZeroMode_def (α : ℝ) (z : ℂ) :
    alphaRadialZeroMode α z = ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (‖z‖ ^ 2) :=
  rfl

/-- The radial zero-mode $u_0(z) = {}_2F_1(-\alpha/2, -\alpha/2; 1; \|z\|^2)$ is $C^2$ and
$\alpha$-harmonic on $\mathbb{D}$ for every $\alpha \in \mathbb{R}$, with Laplacian identity
(eqs. (3.11)–(3.12)):
$$4(1 - \|z\|^2)\Delta u_0(z) = \alpha^2 u_0(z) - 4\alpha \|z\|^2 F'(\|z\|^2).$$ -/
theorem isAlphaHarmonicReal_alphaRadialZeroMode (α : ℝ) :
    IsAlphaHarmonicReal α (alphaRadialZeroMode α) := by
  let F : ℝ → ℝ := ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1
  have hF_an : AnalyticOnNhd ℝ F (Metric.ball (0 : ℝ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) (-(α / 2)) 1
  let q : ℂ → ℝ := fun w ↦ ‖w‖ ^ 2
  have hF_cd : ∀ z ∈ unitDisk, ContDiffAt ℝ 2 F (q z) := by
    intro z hz
    have ht1 : q z < 1 := by
      have := mem_unitDisk_iff.mp hz
      dsimp only [q]
      nlinarith [norm_nonneg z]
    have hball : q z ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      exact ht1
    exact (hF_an _ hball).contDiffAt.of_le le_top
  have hq_cd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).of_le le_top
  have hgrad_q : ∀ z : ℂ, ‖∇ q z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    intro z
    have hgrad_eq : ∇ q z = (2 : ℝ) • z := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real]
      ring
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs]
    nlinarith [sq_abs (2 : ℝ)]
  have hlap_q : ∀ z : ℂ, Laplacian.laplacian q z = 4 := by
    intro z
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num
  have hlap_eq : ∀ z ∈ unitDisk,
      Laplacian.laplacian (alphaRadialZeroMode α) z =
        4 * ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) + 4 * deriv F (‖z‖ ^ 2) := by
    intro z hz
    have hcomp : alphaRadialZeroMode α = F ∘ q := rfl
    rw [hcomp, (hF_cd z hz).laplacian_comp (hq_cd.contDiffAt (x := z)), hgrad_q z, hlap_q z]
    dsimp only [q]
    ring
  have hc2 : ContDiffOn ℝ 2 (alphaRadialZeroMode α) unitDisk := by
    intro z hz
    have hcomp : alphaRadialZeroMode α = F ∘ q := rfl
    rw [hcomp]
    exact ((hF_cd z hz).comp z hq_cd.contDiffAt).contDiffWithinAt
  rw [isAlphaHarmonicReal_def]
  refine ⟨hc2, fun z hz ↦ ?_⟩
  rw [alphaOperatorReal_eq_zero_iff α (alphaRadialZeroMode α) hz, hlap_eq z hz]
  set t : ℝ := ‖z‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg ‖z‖
  have ht1 : t < 1 := by
    have := mem_unitDisk_iff.mp hz
    nlinarith [norm_nonneg z]
  have hfd_z : fderiv ℝ (alphaRadialZeroMode α) z z = 2 * t * deriv F t := by
    have hball_t : t ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, abs_of_nonneg ht0] using ht1
    have hF_diff : DifferentiableAt ℝ F t := (hF_an t hball_t).differentiableAt
    have hd := hF_diff.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hcomp : alphaRadialZeroMode α = F ∘ q := rfl
    rw [hcomp, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, t]
    ring
  rw [hfd_z]
  have hode := ordinaryHypergeometric_ode (-(α / 2)) (-(α / 2)) (c := (1 : ℝ))
    (fun n ↦ by positivity) (z := t) (by rwa [Real.norm_of_nonneg ht0])
  dsimp only [alphaRadialZeroMode, F, t] at hode ⊢
  linear_combination 4 * hode

/-- **Proposition 1.5 (subharmonicity on $\mathbb{D}$)**: for every $\alpha \in \mathbb{R}$,
the radial $\alpha$-harmonic function $u_0(z) = {}_2F_1(-\alpha/2, -\alpha/2; 1; \|z\|^2)$ is
subharmonic on the entire open unit disk $\mathbb{D}$. -/
theorem subharmonicOn_alphaRadialZeroMode (α : ℝ) :
    TauCeti.SubharmonicOn (alphaRadialZeroMode α) unitDisk := by
  let F : ℝ → ℝ := ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1
  have hF_an : AnalyticOnNhd ℝ F (Metric.ball (0 : ℝ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) (-(α / 2)) 1
  refine subharmonicOn_of_contDiffOn_laplacian_nonneg Metric.isOpen_ball
    (isAlphaHarmonicReal_alphaRadialZeroMode α).1 fun z hz ↦ ?_
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_unitDisk_iff] at hz
    nlinarith [norm_nonneg z]
  suffices h : 0 ≤ 4 * (1 - ‖z‖ ^ 2) * Laplacian.laplacian (alphaRadialZeroMode α) z from
    nonneg_of_mul_nonneg_right h (by linarith)
  have hop := (alphaOperatorReal_eq_zero_iff α (alphaRadialZeroMode α) hz).mp
    ((isAlphaHarmonicReal_alphaRadialZeroMode α).2 z hz)
  set t : ℝ := ‖z‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg ‖z‖
  have ht1 : t < 1 := by
    have := mem_unitDisk_iff.mp hz
    nlinarith [norm_nonneg z]
  have hfd_z : fderiv ℝ (alphaRadialZeroMode α) z z = 2 * t * deriv F t := by
    have hball_t : t ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, abs_of_nonneg ht0] using ht1
    have hF_diff : DifferentiableAt ℝ F t := (hF_an t hball_t).differentiableAt
    have hd := hF_diff.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hcomp : alphaRadialZeroMode α = F ∘ fun w : ℂ ↦ ‖w‖ ^ 2 := rfl
    rw [hcomp, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, t]
    ring
  have h312 : 4 * (1 - ‖z‖ ^ 2) * Laplacian.laplacian (alphaRadialZeroMode α) z =
      4 * α ^ 2 * F t - 16 * α * t * deriv F t := by
    dsimp only [alphaRadialZeroMode, F, t] at hop hfd_z ⊢
    linear_combination 4 * hop - 8 * α * hfd_z
  rw [h312]
  have hF_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < F x := by
    intro x hx
    dsimp only [F]
    rw [ordinaryHypergeometric_eq_tsum]
    have hsum := (hasSum_ordinaryHypergeometric (-(α / 2)) (-(α / 2)) (1 : ℝ)
      (by rw [Real.norm_of_nonneg hx.1]; exact hx.2)).summable
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (-(α / 2)) (-(α / 2)) 1 n *
        x ^ n := fun n ↦ by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
      have hsq : 0 ≤ ((ascPochhammer ℝ n).eval (-(α / 2)) / (n ! : ℝ)) ^ 2 := sq_nonneg _
      have heq : (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-(α / 2)) *
          (ascPochhammer ℝ n).eval (-(α / 2)) * (n ! : ℝ)⁻¹ =
          ((ascPochhammer ℝ n).eval (-(α / 2)) / (n ! : ℝ)) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg hsq (pow_nonneg hx.1 n)
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ordinaryHypergeometricCoefficient (-(α / 2)) (-(α / 2)) 1 0 * x ^ 0 := by
          simp [ordinaryHypergeometricCoefficient]
      _ ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient (-(α / 2)) (-(α / 2)) 1 n * x ^ n :=
          hsum.le_tsum 0 fun n _ ↦ hterm_nonneg n
  have hderiv_eq : ∀ x ∈ Ico (0 : ℝ) 1,
      deriv F x = (-(α / 2)) * (-(α / 2)) / 1 *
        ordinaryHypergeometric (-(α / 2) + 1) (-(α / 2) + 1) 2 x := fun x hx ↦ by
    simpa [one_add_one_eq_two] using
      deriv_ordinaryHypergeometric (-(α / 2)) (-(α / 2)) (c := (1 : ℝ))
        (fun n ↦ by positivity) (by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hderiv_nonneg : 0 ≤ deriv F t := by
    rw [hderiv_eq t ⟨ht0, ht1⟩, ordinaryHypergeometric_eq_tsum]
    refine mul_nonneg (div_nonneg (mul_self_nonneg _) zero_le_one) (tsum_nonneg fun n ↦ ?_)
    simp only [smul_eq_mul]
    have hc_pos : 0 < (ascPochhammer ℝ n).eval (2 : ℝ) := by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast]
        exact mul_pos ihm (by positivity)
    have hA_sq : 0 ≤ (ascPochhammer ℝ n).eval (-(α / 2) + 1) ^ 2 := sq_nonneg _
    have heq : (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-(α / 2) + 1) *
        (ascPochhammer ℝ n).eval (-(α / 2) + 1) * ((ascPochhammer ℝ n).eval (2 : ℝ))⁻¹ *
        t ^ n =
        (n ! : ℝ)⁻¹ * (((ascPochhammer ℝ n).eval (-(α / 2) + 1)) ^ 2 *
          ((ascPochhammer ℝ n).eval (2 : ℝ))⁻¹ * t ^ n) := by
      set A := (ascPochhammer ℝ n).eval (-(α / 2) + 1)
      set B := (ascPochhammer ℝ n).eval (2 : ℝ)
      ring
    rw [heq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg hA_sq (inv_nonneg.mpr hc_pos.le)) (pow_nonneg ht0 n))
  rcases le_or_gt α 0 with hα_le | hα_pos
  · have h1 : 0 ≤ 4 * α ^ 2 * F t := mul_nonneg (by positivity) (hF_pos t ⟨ht0, ht1⟩).le
    have h2 : 0 ≤ (-16 * α) * t * deriv F t := by
      have : 0 ≤ -16 * α := by linarith
      positivity
    linarith
  · by_cases hnat : ∃ k : ℕ, α / 2 = (k : ℝ)
    · rcases hnat with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; simp at hk; linarith
      have hk' : -(α / 2) = -(k : ℝ) := by linarith
      let s : ℕ → ℝ := fun n ↦ ordinaryHypergeometricCoefficient (-(k : ℝ)) (-(k : ℝ)) 1 n
      have hs_zero : ∀ n : ℕ, k < n → s n = 0 := by
        intro n hkn
        dsimp only [s, ordinaryHypergeometricCoefficient]
        have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (n := n) (k := k) hkn
        simp [h0]
      have hs_symm : ∀ n : ℕ, n ≤ k → s (k - n) = s n := by
        intro n hnk
        dsimp only [s, ordinaryHypergeometricCoefficient]
        simp only [ascPochhammer_eval_one]
        have heq : (ascPochhammer ℝ (k - n)).eval (-(k : ℝ)) / ((k - n)! : ℝ) =
            (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ)) := by
          rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) (k - n),
            ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) n,
            descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
            Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
            Nat.choose_symm hnk]
          have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
          have hkn_ne : ((k - n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - n).factorial_ne_zero
          push_cast; field_simp [hn_ne, hkn_ne]
          have hpow : (-1 : ℝ) ^ (k - n) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ n := by
            have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
              rw [← pow_add, ← two_mul]; simp
            calc (-1 : ℝ) ^ (k - n) = (-1 : ℝ) ^ (k - n) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
                  rw [h1, mul_one]
              _ = ((-1 : ℝ) ^ (k - n) * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ n := by ring
              _ = (-1 : ℝ) ^ (k - n + n) * (-1 : ℝ) ^ n := by rw [← pow_add]
              _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ n := by rw [Nat.sub_add_cancel hnk]
          rw [hpow]; ring
        have h1 : ((k - n)! : ℝ)⁻¹ * (ascPochhammer ℝ (k - n)).eval (-(k : ℝ)) *
            (ascPochhammer ℝ (k - n)).eval (-(k : ℝ)) * ((k - n)! : ℝ)⁻¹ =
            ((ascPochhammer ℝ (k - n)).eval (-(k : ℝ)) / ((k - n)! : ℝ)) ^ 2 := by ring
        have h2 : (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-(k : ℝ)) *
            (ascPochhammer ℝ n).eval (-(k : ℝ)) * (n ! : ℝ)⁻¹ =
            ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ)) ^ 2 := by ring
        rw [h1, h2, heq]
        have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc ((-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ))) ^ 2
            = ((-1 : ℝ) ^ k) ^ 2 * ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ)) ^ 2 := by ring
          _ = ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ)) ^ 2 := by rw [hneg1, one_mul]
      have hF_sum : F t = ∑ n ∈ Finset.range (k + 1), s n * t ^ n := by
        dsimp only [F, s]
        rw [hk', ordinaryHypergeometric_eq_tsum]
        dsimp only
        simp only [smul_eq_mul]
        rw [tsum_eq_sum (s := Finset.range (k + 1))]
        intro n hn
        have hkn : k < n := by rw [Finset.mem_range, not_lt] at hn; omega
        have h0 := hs_zero n hkn
        dsimp only [s, ordinaryHypergeometricCoefficient] at h0
        rw [h0, zero_mul]
      have htF'_sum : t * deriv F t = ∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n := by
        have hc2_all : ∀ m : ℕ, (ascPochhammer ℝ m).eval (2 : ℝ) = ((m + 1)! : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ j ihj =>
            rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast, ihj]
            have hfac : (j + 1 + 1)! = (j + 2) * (j + 1)! := by
              rw [show j + 1 + 1 = (j + 1) + 1 by ring, Nat.factorial_succ]
            rw [hfac]
            push_cast
            ring
        rw [hderiv_eq t ⟨ht0, ht1⟩, hk', ordinaryHypergeometric_eq_tsum]
        dsimp only
        simp only [smul_eq_mul]
        rw [← tsum_mul_left, tsum_eq_sum (s := Finset.range k)]
        · rw [Finset.mul_sum, Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hc2 := hc2_all m
          have hfac_m1 : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
          have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hp : (ascPochhammer ℝ (m + 1)).eval (-(k : ℝ)) =
              (-(k : ℝ)) * (ascPochhammer ℝ m).eval (-(k : ℝ) + 1) := by
            have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
                (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
            rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
              ascPochhammer_eval_comp]
            simp
          dsimp only [s, ordinaryHypergeometricCoefficient]
          simp only [ascPochhammer_eval_one]
          rw [hp, hc2, hfac_m1, pow_succ]
          set A := (ascPochhammer ℝ m).eval (-(k : ℝ) + 1)
          push_cast
          field_simp [hm1_ne, hm_ne]
        · intro n hn
          have hkn : k - 1 < n := by rw [Finset.mem_range, not_lt] at hn; omega
          have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (n := n) (k := k - 1) hkn
          have hk1 : -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hk_pos]; push_cast; ring
          simp [hk1, h0]
      have h2_bound : 2 * (t * deriv F t) ≤ (k : ℝ) * F t := by
        rw [htF'_sum, hF_sum]
        have hrefl : ∑ n ∈ Finset.range (k + 1), ((k - n : ℕ) : ℝ) * s (k - n) * t ^ (k - n) =
            ∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n :=
          Finset.sum_range_reflect (fun n ↦ (n : ℝ) * s n * t ^ n) (k + 1)
        have hrefl2 : ∑ n ∈ Finset.range (k + 1), s (k - n) * t ^ (k - n) =
            ∑ n ∈ Finset.range (k + 1), s n * t ^ n :=
          Finset.sum_range_reflect (fun n ↦ s n * t ^ n) (k + 1)
        have h2lhs : 2 * ∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n =
            ∑ n ∈ Finset.range (k + 1),
              s n * ((n : ℝ) * t ^ n + ((k - n : ℕ) : ℝ) * t ^ (k - n)) := by
          calc 2 * ∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n
              = (∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n) +
                  (∑ n ∈ Finset.range (k + 1), ((k - n : ℕ) : ℝ) * s (k - n) * t ^ (k - n)) := by
                rw [hrefl]; ring
            _ = ∑ n ∈ Finset.range (k + 1),
                  ((n : ℝ) * s n * t ^ n + ((k - n : ℕ) : ℝ) * s (k - n) * t ^ (k - n)) :=
                (Finset.sum_add_distrib).symm
            _ = _ := by
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [hs_symm n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
                ring
        have h2rhs : 2 * ∑ n ∈ Finset.range (k + 1), (k : ℝ) * (s n * t ^ n) =
            ∑ n ∈ Finset.range (k + 1), s n * ((k : ℝ) * (t ^ n + t ^ (k - n))) := by
          calc 2 * ∑ n ∈ Finset.range (k + 1), (k : ℝ) * (s n * t ^ n)
              = (k : ℝ) * ((∑ n ∈ Finset.range (k + 1), s n * t ^ n) +
                  (∑ n ∈ Finset.range (k + 1), s (k - n) * t ^ (k - n))) := by
                rw [hrefl2, ← Finset.mul_sum]; ring
            _ = ∑ n ∈ Finset.range (k + 1),
                  (k : ℝ) * (s n * t ^ n + s (k - n) * t ^ (k - n)) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
            _ = _ := by
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [hs_symm n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
                ring
        have h4 : 2 * (2 * ∑ n ∈ Finset.range (k + 1), (n : ℝ) * s n * t ^ n) ≤
            2 * ∑ n ∈ Finset.range (k + 1), (k : ℝ) * (s n * t ^ n) := by
          rw [h2lhs, h2rhs, Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          have hsn_nonneg : 0 ≤ s n := by
            dsimp only [s, ordinaryHypergeometricCoefficient]
            simp only [ascPochhammer_eval_one]
            have hsq : 0 ≤ ((ascPochhammer ℝ n).eval (-(k : ℝ)) / (n ! : ℝ)) ^ 2 := sq_nonneg _
            convert hsq using 1
            ring
          have hprod : 0 ≤ (((k : ℝ) - 2 * (n : ℝ)) * (t ^ n - t ^ (k - n))) := by
            rcases le_or_gt (2 * n) k with hle | hgt
            · have h1 : 0 ≤ (k : ℝ) - 2 * (n : ℝ) := by
                have : 2 * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
                linarith
              have h2 : 0 ≤ t ^ n - t ^ (k - n) := by
                have hle' : n ≤ k - n := by omega
                have : t ^ (k - n) ≤ t ^ n := pow_le_pow_of_le_one ht0 ht1.le hle'
                linarith
              exact mul_nonneg h1 h2
            · have h1 : (k : ℝ) - 2 * (n : ℝ) ≤ 0 := by
                have : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hgt.le
                linarith
              have h2 : t ^ n - t ^ (k - n) ≤ 0 := by
                have hle' : k - n ≤ n := by omega
                have : t ^ n ≤ t ^ (k - n) := pow_le_pow_of_le_one ht0 ht1.le hle'
                linarith
              exact mul_nonneg_of_nonpos_of_nonpos h1 h2
          have hprod_eq : (((k : ℝ) - 2 * (n : ℝ)) * (t ^ n - t ^ (k - n))) =
              (k : ℝ) * (t ^ n + t ^ (k - n)) -
                2 * ((n : ℝ) * t ^ n + ((k : ℝ) - (n : ℝ)) * t ^ (k - n)) := by ring
          simp only [Nat.cast_sub hnk]
          rw [hprod_eq] at hprod
          have hterm : 2 * ((n : ℝ) * t ^ n + ((k : ℝ) - (n : ℝ)) * t ^ (k - n)) ≤
              (k : ℝ) * (t ^ n + t ^ (k - n)) := by linarith
          calc 2 * (s n * ((n : ℝ) * t ^ n + ((k : ℝ) - (n : ℝ)) * t ^ (k - n)))
              = s n * (2 * ((n : ℝ) * t ^ n + ((k : ℝ) - (n : ℝ)) * t ^ (k - n))) := by ring
            _ ≤ s n * ((k : ℝ) * (t ^ n + t ^ (k - n))) :=
                mul_le_mul_of_nonneg_left hterm hsn_nonneg
        rw [← Finset.mul_sum] at h4
        linarith
      have hα_eq : α = 2 * (k : ℝ) := by linarith
      rw [hα_eq]
      nlinarith
    · push Not at hnat
      let s : ℕ → ℝ := fun n ↦ ordinaryHypergeometricCoefficient (-(α / 2)) (-(α / 2)) 1 n
      let r : ℕ → ℝ := fun n ↦ (n : ℝ) * s n
      have hs_pos : ∀ n : ℕ, 0 < s n := by
        intro n
        dsimp only [s, ordinaryHypergeometricCoefficient]
        simp only [ascPochhammer_eval_one]
        have hne : (ascPochhammer ℝ n).eval (-(α / 2)) ≠ 0 := by
          rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
          rintro ⟨k, _, hka⟩
          exact hnat k (by linarith)
        have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hsq : 0 < ((ascPochhammer ℝ n).eval (-(α / 2)) / (n ! : ℝ)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hne hn_ne)
        convert hsq using 1
        ring
      have hshift : ∀ (n : ℕ) (x : ℝ), r (n + 1) * x ^ (n + 1) =
          x * ((-(α / 2)) * (-(α / 2)) / 1) *
            (ordinaryHypergeometricCoefficient (-(α / 2) + 1) (-(α / 2) + 1) 2 n * x ^ n) := by
        intro n x
        dsimp only [r, s, ordinaryHypergeometricCoefficient]
        simp only [ascPochhammer_eval_one]
        have hc2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast, ihm]
            have hfac : (m + 1 + 1)! = (m + 2) * (m + 1)! := by
              rw [show m + 1 + 1 = (m + 1) + 1 by ring, Nat.factorial_succ]
            rw [hfac]
            push_cast
            ring
        have hfac_n1 : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hp : (ascPochhammer ℝ (n + 1)).eval (-(α / 2)) =
            (-(α / 2)) * (ascPochhammer ℝ n).eval (-(α / 2) + 1) := by
          have h1' : (Polynomial.X + 1 : Polynomial ℝ) =
              (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1',
            ascPochhammer_eval_comp]
          simp
        rw [hp, hc2, hfac_n1, pow_succ]
        set A := (ascPochhammer ℝ n).eval (-(α / 2) + 1)
        push_cast
        field_simp [hn1_ne, hn_ne]
      have hR_sum : ∀ x ∈ Ioo (0 : ℝ) 1,
          HasSum (fun n : ℕ ↦ r n * x ^ n) (x * deriv F x) := by
        intro x hx
        rw [hderiv_eq x ⟨hx.1.le, hx.2⟩]
        have h1 := ((hasSum_ordinaryHypergeometric (-(α / 2) + 1) (-(α / 2) + 1) (2 : ℝ)
          (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)).mul_left
            (x * ((-(α / 2)) * (-(α / 2)) / 1))).congr_fun fun n ↦ hshift n x
        rw [← hasSum_nat_add_iff' 1]
        simpa [r, ordinaryHypergeometric_eq_tsum, mul_assoc] using h1
      have hS_sum : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ s n * x ^ n) (F x) := by
        intro x hx
        simpa [F, s, ordinaryHypergeometric_eq_tsum] using
          hasSum_ordinaryHypergeometric (-(α / 2)) (-(α / 2)) (1 : ℝ)
            (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)
      have hr_conv : ∀ x : ℝ, |x| < 1 → Summable fun n : ℕ ↦ r n * x ^ n := by
        intro x hx
        rw [← summable_nat_add_iff 1]
        have hs1 := (hasSum_ordinaryHypergeometric (-(α / 2) + 1) (-(α / 2) + 1) (2 : ℝ)
          (by simpa using hx)).summable.mul_left (x * ((-(α / 2)) * (-(α / 2)) / 1))
        exact hs1.congr fun n ↦ (hshift n x).symm
      have hs_conv : ∀ x : ℝ, |x| < 1 → Summable fun n : ℕ ↦ s n * x ^ n := fun x hx ↦
        (hasSum_ordinaryHypergeometric (-(α / 2)) (-(α / 2)) (1 : ℝ)
          (by simpa using hx)).summable
      have hmono := powerSeries_div_strictMonoOn (r := 1) zero_lt_one hr_conv hs_conv hs_pos
        (monotone_nat_of_le_succ fun n ↦ by
          dsimp only [r]
          rw [mul_div_cancel_right₀ _ (hs_pos n).ne', mul_div_cancel_right₀ _ (hs_pos (n + 1)).ne']
          exact Nat.cast_le.mpr (Nat.le_succ n))
        ⟨1, by simp [r, (hs_pos 1).ne']⟩
      have hq_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
          (∑' n : ℕ, r n * x ^ n) / (∑' n : ℕ, s n * x ^ n) = x * deriv F x / F x :=
        fun x hx ↦ by rw [(hR_sum x hx).tsum_eq, (hS_sum x hx).tsum_eq]
      have hlim_num : Tendsto (fun x : ℝ ↦ x * deriv F x) (𝓝[<] 1)
          (𝓝 ((α ^ 2 / 4) * (Real.Gamma 2 * Real.Gamma α /
            (Real.Gamma (2 - (-(α / 2) + 1)) * Real.Gamma (2 - (-(α / 2) + 1)))))) := by
        have hlim1 := tendsto_ordinaryHypergeometric_one_of_sub_pos
          (a := -(α / 2) + 1) (b := -(α / 2) + 1) (c := (2 : ℝ))
          (by positivity) (by linarith) (by linarith) (by linarith)
        have hev_eq : (fun x : ℝ ↦ x * deriv F x) =ᶠ[𝓝[<] 1]
            fun x : ℝ ↦ x * ((-(α / 2)) * (-(α / 2)) / 1 *
              ordinaryHypergeometric (-(α / 2) + 1) (-(α / 2) + 1) 2 x) := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
          rw [hderiv_eq x ⟨hx.1.le, hx.2⟩]
        rw [tendsto_congr' hev_eq]
        convert (tendsto_id.mono_left nhdsWithin_le_nhds).mul
          (hlim1.const_mul ((-(α / 2)) * (-(α / 2)) / 1)) using 1
        · ext x; rfl
        · ring
      have hlim_den : Tendsto F (𝓝[<] 1)
          (𝓝 (Real.Gamma 1 * Real.Gamma (1 + α) /
            (Real.Gamma (1 - (-(α / 2))) * Real.Gamma (1 - (-(α / 2)))))) := by
        convert tendsto_ordinaryHypergeometric_one_of_sub_pos
          (a := -(α / 2)) (b := -(α / 2)) (c := (1 : ℝ))
          zero_lt_one (by linarith) (by linarith) (by linarith) using 2
        ring_nf
      have hden_pos : 0 < Real.Gamma 1 * Real.Gamma (1 + α) /
          (Real.Gamma (1 - (-(α / 2))) * Real.Gamma (1 - (-(α / 2)))) := by
        have hg1 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 + α)
        have hg2 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - -(α / 2))
        simp only [Real.Gamma_one, one_mul]
        positivity
      have hlim_quot : Tendsto (fun x : ℝ ↦ x * deriv F x / F x) (𝓝[<] 1) (𝓝 (α / 4)) := by
        convert hlim_num.div hlim_den hden_pos.ne' using 2
        have hg_eq : 2 - (-(α / 2) + 1) = 1 - -(α / 2) := by ring
        have hg2 : Real.Gamma 2 = 1 := by
          have : (2 : ℝ) = 1 + 1 := by norm_num
          rw [this, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
        have hg1a : Real.Gamma (1 + α) = α * Real.Gamma α := by
          rw [add_comm, Real.Gamma_add_one hα_pos.ne']
        have hg_ne : Real.Gamma (1 - -(α / 2)) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 - -(α / 2))).ne'
        have hga_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
        rw [hg_eq, hg2, Real.Gamma_one, hg1a]
        field_simp [hg_ne, hga_ne, hα_pos.ne']
        exact (mul_inv_cancel₀ (by convert hg_ne using 2; ring)).symm
      have hbound_t : t * deriv F t / F t ≤ α / 4 := by
        by_cases ht_zero : t = 0
        · rw [ht_zero]; simp; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          refine ge_of_tendsto hlim_quot ?_
          filter_upwards [Ioo_mem_nhdsLT ht1] with x hx
          have hlt := hmono ⟨ht_pos, ht1⟩ ⟨lt_trans ht_pos hx.1, hx.2⟩ hx.1
          dsimp only at hlt
          rw [hq_eq t ⟨ht_pos, ht1⟩, hq_eq x ⟨lt_trans ht_pos hx.1, hx.2⟩] at hlt
          exact hlt.le
      have hmul := (div_le_iff₀ (hF_pos t ⟨ht0, ht1⟩)).mp hbound_t
      nlinarith

/-- **Proposition 1.5**: for every $\alpha \in \mathbb{R}$ (in particular every $\alpha > -1$),
there exists a real-valued $\alpha$-harmonic function on $\mathbb{D}$ that is subharmonic on the
entire unit disk $\mathbb{D}$. -/
theorem proposition_1_5 (α : ℝ) :
    ∃ u : ℂ → ℝ, IsAlphaHarmonicReal α u ∧ TauCeti.SubharmonicOn u unitDisk :=
  ⟨alphaRadialZeroMode α, isAlphaHarmonicReal_alphaRadialZeroMode α,
    subharmonicOn_alphaRadialZeroMode α⟩

end Papers.arxiv_2410_12137

