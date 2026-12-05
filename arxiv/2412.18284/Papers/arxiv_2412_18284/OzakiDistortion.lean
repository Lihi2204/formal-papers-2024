module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   "Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions",
   arXiv:2412.18284, https://arxiv.org/abs/2412.18284v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18284.OzakiClasses
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Distortion, Growth, and Pre-Schwarzian Norm Estimates for Ozaki Close-to-Convex Functions

Formalizes the sharp derivative distortion and growth theorems under $f''(0) = 0$ (together with
unrestricted distortion bounds across all of $\mathcal{F}_0(\lambda)$), the sharp pre-Schwarzian
norm estimate $\|P_f\| \le 1 + 2\lambda$ under $f''(0) = 0$ and its convex specialization, the
extremal family $f_\lambda(z) = \int_0^z (1 - \xi^2)^{-(1+2\lambda)/2}\,d\xi$, and explicit
counterexamples via the half-plane map $z / (1 - z)$ when $f''(0) = 0$ is omitted, in Lean with
standard axioms.

## Main declarations

- **Distortion and growth theorems**:
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.norm_deriv_bounds_of_deriv_deriv_zero`,
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.norm_bounds_of_deriv_deriv_zero`, and
  unrestricted `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.norm_deriv_bounds`.
- **Pre-Schwarzian norm estimates**:
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.preSchwarzianNorm_le_of_deriv_deriv_zero`,
  `Papers.arxiv_2412_18284.preSchwarzianNorm_le_two_of_isConvexAnalytic_of_deriv_deriv_zero`,
  and `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.preSchwarzianNorm_le_two_mul`.
- **Extremal family and errata counterexamples**:
  `Papers.arxiv_2412_18284.ozakiExtremal`,
  `Papers.arxiv_2412_18284.preSchwarzianNorm_ozakiExtremal`,
  `Papers.arxiv_2412_18284.halfPlaneConvexMap`, and the four counterexample theorems when
  $f''(0) \neq 0$.

## Source correspondence

In `main.tex` (`arXiv:2412.18284v1`):
- Theorem 2.2 (`\label{Th-4.2}`, lines 270–332):
  `IsOzakiCloseToConvex.norm_deriv_bounds_of_deriv_deriv_zero`,
  `IsOzakiCloseToConvex.norm_bounds_of_deriv_deriv_zero`, and unrestricted
  `IsOzakiCloseToConvex.norm_deriv_bounds`.
- Theorem 2.3 (`\label{Th-4.3}`, lines 341–360), Corollary 2.3 (lines 362–380), and Remark 2.2
  (lines 381–386): `IsOzakiCloseToConvex.preSchwarzianNorm_le_of_deriv_deriv_zero`,
  `preSchwarzianNorm_le_two_of_isConvexAnalytic_of_deriv_deriv_zero`,
  `one_sub_norm_sq_mul_norm_preSchwarzian_le_two_mul_norm_of_isConvexAnalytic`,
  `ozakiExtremal`, `preSchwarzianNorm_ozakiExtremal`.

## Formalization Notes

In `arXiv:2412.18284v1`, Section 2 studies functions $f \in \mathcal{F}_0(\lambda)$ under the
vanishing second-derivative condition $f''(0) = 0$ (stated in the Abstract and in the prose at
lines 333 and 340), which is equivalent to $\phi(0) = 0$ in eq. (2.3). The formal statements of
Theorem 2.2, Theorem 2.3, Corollary 2.3, and Remark 2.2 omit the hypothesis $f''(0) = 0$ while
their proofs invoke $\phi(0) = 0$ (line 281 and line 349). Without $f''(0) = 0$, the convex
half-plane map $f(z) = z / (1 - z) \in \mathcal{C} \subseteq \mathcal{F}_0(\lambda)$ satisfies
$f''(0) = 2 \neq 0$ and violates the distortion inequalities of Theorem 2.2 across
$\lambda \in [1/2, 1]$, has $\|P_f\| = 4 > 1 + 2\lambda$ (violating Theorem 2.3 and Corollary 2.3),
and satisfies $(1 - |0|^2)|f''(0)/f'(0)| = 2 > 0$ (violating Remark 2.2).
-/

public section

namespace Papers.arxiv_2412_18284

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Section 5: Distortion and growth theorems for $\mathcal{F}_0(\lambda)$ -/

section DistortionAndGrowth

private lemma hasDerivAt_ofReal_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t :=
  (((hasDerivAt_id t).ofReal_comp).mul_const u).congr_deriv (one_mul u)

private lemma radial_unit_ray {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z ∧
      ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * (z / (‖z‖ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  refine ⟨hu, by field_simp [ofReal_ne_zero.mpr hr_pos.ne'], fun t ht ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu, mul_one]
  exact ht.2.trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_log_norm_deriv_of_isLocallyUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsLocallyUnivalent f) {u : ℂ} {ρ : ℝ}
    (hρu : (ρ : ℂ) * u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖)
      ((u * Complex.preSchwarzian f ((ρ : ℂ) * u)).re) ρ := by
  have han : AnalyticAt ℂ f ((ρ : ℂ) * u) :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hρu)
  have hd_ne : deriv f ((ρ : ℂ) * u) ≠ 0 := hf.deriv_ne_zero hρu
  have hdf : HasDerivAt (deriv f ∘ fun t : ℝ ↦ (t : ℂ) * u)
      (u • deriv (deriv f) ((ρ : ℂ) * u)) ρ :=
    (han.deriv.differentiableAt.hasDerivAt).scomp ρ (hasDerivAt_ofReal_mul u ρ)
  have hlog_sq : HasDerivAt (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2))
      (2 * inner ℝ (deriv f ((ρ : ℂ) * u)) (u • deriv (deriv f) ((ρ : ℂ) * u)) /
        ‖deriv f ((ρ : ℂ) * u)‖ ^ 2) ρ :=
    hdf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne))
  have hev : (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖) =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2) / 2) := by
    filter_upwards with t
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  refine (hlog_sq.div_const 2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [smul_eq_mul, Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.preSchwarzian_apply]
  have hdiv : u * (deriv (deriv f) ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u)) =
      (starRingEnd ℂ (deriv f ((ρ : ℂ) * u)) * (u * deriv (deriv f) ((ρ : ℂ) * u))) /
        (Complex.normSq (deriv f ((ρ : ℂ) * u)) : ℂ) := by
    rw [_root_.div_eq_mul_inv, Complex.inv_def, ofReal_inv]
    ring
  rw [hdiv, div_ofReal_re]
  have hns : Complex.normSq (deriv f ((ρ : ℂ) * u)) ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  field_simp [hns]

/-- Pointwise radial pre-Schwarzian bound for `IsOzakiCloseToConvex lam f` when
`deriv (deriv f) 0 = 0`:
`-(1 + 2 * lam) * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ (z * P_f(z)).re` and
`(z * P_f(z)).re ≤ (1 + 2 * lam) * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)`. -/
theorem IsOzakiCloseToConvex.re_mul_preSchwarzian_bounds_of_deriv_deriv_zero {lam : ℝ}
    {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -(1 + 2 * lam) * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ (z * Complex.preSchwarzian f z).re ∧
      (z * Complex.preSchwarzian f z).re ≤ (1 + 2 * lam) * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z4 : 0 < 1 - ‖z‖ ^ 4 := by
    have hz4 : ‖z‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
    linarith
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have hphi := hf.isOzakiClass.norm_ozakiReducedFunction_le_norm hd2 hz
  have hpre := hf.isOzakiClass.preSchwarzian_eq_ozakiReducedFunction hz
  have h1φ := hf.isOzakiClass.one_sub_mul_ozakiReducedFunction_ne_zero hz
  set φ : ℂ := ozakiReducedFunction lam f z
  have hp_mul : Complex.preSchwarzian f z =
      ((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) * φ := by
    have hid : (1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z =
        (1 + 2 * (lam : ℂ)) / (1 - z * φ) := by
      rw [hpre]
      field_simp [h1φ]
      ring
    rw [hid, hpre]
    ring
  have hp_sq :
      ‖Complex.preSchwarzian f z‖ ^ 2 ≤
        ‖z‖ ^ 2 * ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 := by
    calc ‖Complex.preSchwarzian f z‖ ^ 2
        = ‖((1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z) * φ‖ ^ 2 := by rw [← hp_mul]
      _ = ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 * ‖φ‖ ^ 2 := by
          rw [norm_mul, mul_pow]
      _ ≤ ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 * ‖z‖ ^ 2 := by gcongr
      _ = ‖z‖ ^ 2 * ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 := by ring
  have hden_expand :
      ‖(1 + 2 * (lam : ℂ)) + z * Complex.preSchwarzian f z‖ ^ 2 =
        (1 + 2 * lam) ^ 2 + 2 * (1 + 2 * lam) * (z * Complex.preSchwarzian f z).re +
          ‖z‖ ^ 2 * ‖Complex.preSchwarzian f z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hof : (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) := by push_cast; ring
    have hre2 : ((((1 + 2 * lam : ℝ) : ℂ)) * starRingEnd ℂ (z * Complex.preSchwarzian f z)).re =
        (1 + 2 * lam) * (z * Complex.preSchwarzian f z).re := by
      rw [re_ofReal_mul, conj_re]
    rw [hof, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg h1lam.le, hre2]
    ring
  rw [hden_expand] at hp_sq
  have h4 :
      (1 - ‖z‖ ^ 4) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
        (1 + 2 * lam) ^ 2 * ‖z‖ ^ 2 +
          2 * (1 + 2 * lam) * ‖z‖ ^ 2 * (z * Complex.preSchwarzian f z).re := by
    linarith
  set A : ℝ := 1 + 2 * lam
  set s : ℝ := 1 - ‖z‖ ^ 4
  set q : ℂ := z * Complex.preSchwarzian f z
  have hq_sq :
      ‖(s : ℂ) * q - ((A * ‖z‖ ^ 4 : ℝ) : ℂ)‖ ^ 2 ≤ (A * ‖z‖ ^ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, conj_ofReal]
    have hid_re : ((s : ℂ) * q * (A * ‖z‖ ^ 4 : ℝ)).re = s * (A * ‖z‖ ^ 4) * q.re := by
      have hmul : (s : ℂ) * q * ((A * ‖z‖ ^ 4 : ℝ) : ℂ) =
          ((s * (A * ‖z‖ ^ 4) : ℝ) : ℂ) * q := by
        push_cast; ring
      rw [hmul, re_ofReal_mul]
    rw [hid_re]
    have hmul : s * (‖z‖ ^ 2 * (s * ‖Complex.preSchwarzian f z‖ ^ 2)) ≤
        s * (‖z‖ ^ 2 * (A ^ 2 * ‖z‖ ^ 2 + 2 * A * ‖z‖ ^ 2 * q.re)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖z‖)) h1z4.le
    have hlin : s ^ 2 * (‖z‖ ^ 2 * ‖Complex.preSchwarzian f z‖ ^ 2) -
        2 * (s * (A * ‖z‖ ^ 4)) * q.re + (A * ‖z‖ ^ 4) ^ 2 ≤ (A * ‖z‖ ^ 2) ^ 2 := by
      have hid1 : (A * ‖z‖ ^ 2) ^ 2 - (A * ‖z‖ ^ 4) ^ 2 = s * (A ^ 2 * ‖z‖ ^ 4) := by
        dsimp [s]; ring
      linarith
    nlinarith
  have hq_norm : ‖(s : ℂ) * q - ((A * ‖z‖ ^ 4 : ℝ) : ℂ)‖ ≤ A * ‖z‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hq_sq
  have habs : |s * q.re - A * ‖z‖ ^ 4| ≤ A * ‖z‖ ^ 2 := by
    have hre := Complex.abs_re_le_norm ((s : ℂ) * q - ((A * ‖z‖ ^ 4 : ℝ) : ℂ))
    rw [sub_re, re_ofReal_mul, ofReal_re] at hre
    exact hre.trans hq_norm
  rw [abs_le] at habs
  have hs_fac : s = (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) := by dsimp [s]; ring
  have h1mz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1pz2 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  constructor
  · have hlo1 : (1 - ‖z‖ ^ 2) * (-A * ‖z‖ ^ 2) ≤ (1 - ‖z‖ ^ 2) * ((1 + ‖z‖ ^ 2) * q.re) := by
      nlinarith [habs.1, hs_fac]
    have hlo2 : -A * ‖z‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) * q.re :=
      le_of_mul_le_mul_left hlo1 h1mz2
    rwa [div_le_iff₀ h1pz2, mul_comm q.re]
  · have hhi1 : (1 + ‖z‖ ^ 2) * ((1 - ‖z‖ ^ 2) * q.re) ≤ (1 + ‖z‖ ^ 2) * (A * ‖z‖ ^ 2) := by
      nlinarith [habs.2, hs_fac]
    have hhi2 : (1 - ‖z‖ ^ 2) * q.re ≤ A * ‖z‖ ^ 2 :=
      le_of_mul_le_mul_left hhi1 h1pz2
    rwa [le_div_iff₀ h1mz2, mul_comm q.re]

/-- **Sharp derivative distortion theorem under `f''(0) = 0`**:
if `IsOzakiCloseToConvex lam f` and `deriv (deriv f) 0 = 0`, then for all
`z ∈ Metric.ball (0 : ℂ) 1`,
`(1 + ‖z‖ ^ 2) ^ (-((1 + 2 * lam) / 2)) ≤ ‖deriv f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-((1 + 2 * lam) / 2))`.
-/
theorem IsOzakiCloseToConvex.norm_deriv_bounds_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + ‖z‖ ^ 2) ^ (-((1 + 2 * lam) / 2)) ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.deriv_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  let u : ℂ := z / (r : ℂ)
  let L : ℝ → ℝ := fun t ↦ Real.log ‖deriv f ((t : ℂ) * u)‖
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt L ((u * Complex.preSchwarzian f ((t : ℂ) * u)).re) t :=
    fun t ht ↦ hasDerivAt_log_norm_deriv_of_isLocallyUnivalent hf.isLocallyUnivalent (hmem t ht)
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt
  have hL0 : L 0 = 0 := by simp [L, hf.isNormalizedAnalytic.deriv_zero]
  let a : ℝ := (1 + 2 * lam) / 2
  let B_up : ℝ → ℝ := fun t ↦ -a * Real.log (1 - t ^ 2)
  let B_low : ℝ → ℝ := fun t ↦ -a * Real.log (1 + t ^ 2)
  have hB_derivs : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt B_up ((1 + 2 * lam) * t / (1 - t ^ 2)) t ∧
        HasDerivAt B_low (-(1 + 2 * lam) * t / (1 + t ^ 2)) t := by
    intro t ht
    have h1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have h2 : 1 + t ^ 2 ≠ 0 := by positivity
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) ((-2 * t) / (1 - t ^ 2)) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * t ^ 1)) t :=
        ((hasDerivAt_pow 2 t).const_sub 1)
      exact (hp.log h1).congr_deriv (by ring)
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * t) / (1 + t ^ 2)) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t ^ 1) t :=
        ((hasDerivAt_pow 2 t).const_add 1)
      exact (hp.log h2).congr_deriv (by ring)
    refine ⟨(d1.const_mul (-a)).congr_deriv ?_, (d2.const_mul (-a)).congr_deriv ?_⟩
    · dsimp [a]; field_simp [h1]
    · dsimp [a]; field_simp [h2]
  have hre_bounds : ∀ t ∈ Ico (0 : ℝ) r,
      -(1 + 2 * lam) * t / (1 + t ^ 2) ≤ (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ∧
        (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ≤ (1 + 2 * lam) * t / (1 - t ^ 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hp0 : Complex.preSchwarzian f 0 = 0 := by
        rw [Complex.preSchwarzian_apply, hd2, zero_div]
      rw [ofReal_zero, zero_mul, hp0, mul_zero, show (u * 0).re = 0 by simp]
      norm_num
    · have htu_norm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      have hb := hf.re_mul_preSchwarzian_bounds_of_deriv_deriv_zero hd2
        (hmem t ⟨ht.1, ht.2.le⟩)
      rw [htu_norm, mul_assoc, Complex.re_ofReal_mul] at hb
      refine ⟨le_of_mul_le_mul_left ?_ ht_pos, le_of_mul_le_mul_left ?_ ht_pos⟩
      · calc t * (-(1 + 2 * lam) * t / (1 + t ^ 2))
            = -(1 + 2 * lam) * t ^ 2 / (1 + t ^ 2) := by ring
          _ ≤ t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re := hb.1
      · calc t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re
            ≤ (1 + 2 * lam) * t ^ 2 / (1 - t ^ 2) := hb.2
          _ = t * ((1 + 2 * lam) * t / (1 - t ^ 2)) := by ring
  have h_up := image_le_of_deriv_right_le_deriv_boundary hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [hL0, B_up])
    (fun t ht ↦ (hB_derivs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).2) ⟨hr_pos.le, le_rfl⟩
  have h_low := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hB_derivs t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt) (by simp [hL0, B_low]) hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).1) ⟨hr_pos.le, le_rfl⟩
  have hdfz_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.isLocallyUnivalent.deriv_ne_zero hz)
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  have hLr_val : L r = Real.log ‖deriv f z‖ := by dsimp [L, u, r]; rw [hru]
  rw [hLr_val] at h_up h_low
  have hBup_eq : B_up r = Real.log ((1 - r ^ 2) ^ (-a)) := by
    dsimp [B_up]
    rw [Real.log_rpow h1mr2]
  have hBlow_eq : B_low r = Real.log ((1 + r ^ 2) ^ (-a)) := by
    dsimp [B_low]
    rw [Real.log_rpow h1pr2]
  rw [hBup_eq] at h_up
  rw [hBlow_eq] at h_low
  exact ⟨(Real.log_le_log_iff (Real.rpow_pos_of_pos h1pr2 _) hdfz_pos).mp h_low,
    (Real.log_le_log_iff hdfz_pos (Real.rpow_pos_of_pos h1mr2 _)).mp h_up⟩

/-- Auxiliary continuity of radial integrand `(1 + ξ ^ 2) ^ (-a)` on `[0, r]`. -/
private lemma continuousOn_one_add_sq_rpow (a r : ℝ) :
    ContinuousOn (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-a)) (Icc 0 r) :=
  Continuous.continuousOn <|
    (continuous_const.add (continuous_pow 2)).rpow continuous_const fun x ↦
      Or.inl (by change 1 + x ^ 2 ≠ 0; positivity)

/-- Auxiliary continuity of radial integrand `(1 - ξ ^ 2) ^ (-a)` on `[0, r]` for `r < 1`. -/
private lemma continuousOn_one_sub_sq_rpow (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ (-a)) (Icc 0 r) := by
  refine (continuousOn_const.sub (continuousOn_pow 2)).rpow continuousOn_const fun ξ hξ ↦ ?_
  left
  have hle : ξ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hξ.1, hr0]) hξ.2
  have hpos : 0 < 1 - ξ ^ 2 := by nlinarith
  exact hpos.ne'

/-- **Sharp growth theorem under `f''(0) = 0`**: if `IsOzakiCloseToConvex lam f` and
`deriv (deriv f) 0 = 0`, then for all `z ∈ Metric.ball (0 : ℂ) 1`,
`∫ ξ in (0 : ℝ)..‖z‖, (1 + ξ ^ 2) ^ (-((1 + 2 * lam) / 2)) ≤ ‖f z‖` and
`‖f z‖ ≤ ∫ ξ in (0 : ℝ)..‖z‖, (1 - ξ ^ 2) ^ (-((1 + 2 * lam) / 2))`. -/
theorem IsOzakiCloseToConvex.norm_bounds_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∫ ξ in (0 : ℝ)..‖z‖, (1 + ξ ^ 2) ^ (-((1 + 2 * lam) / 2))) ≤ ‖f z‖ ∧
      ‖f z‖ ≤ ∫ ξ in (0 : ℝ)..‖z‖, (1 - ξ ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  set a : ℝ := (1 + 2 * lam) / 2
  constructor
  · have hf_schlicht : Complex.IsSchlicht f := hf.isSchlicht
    have hcomp_sphere : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
    have hne_sphere : (Metric.sphere (0 : ℂ) r).Nonempty :=
      ⟨z, mem_sphere_zero_iff_norm.mpr rfl⟩
    have hf_cont_cl : ContinuousOn f (Metric.closedBall 0 r) :=
      hf.isNormalizedAnalytic.differentiableOn.continuousOn.mono
        (Metric.closedBall_subset_ball hr_lt)
    have hf_cont_sp : ContinuousOn f (Metric.sphere (0 : ℂ) r) :=
      hf_cont_cl.mono Metric.sphere_subset_closedBall
    obtain ⟨z₀, hz₀_sp, hz₀_min⟩ :=
      hcomp_sphere.exists_isMinOn hne_sphere (continuous_norm.comp_continuousOn hf_cont_sp)
    have hz₀_norm : ‖z₀‖ = r := mem_sphere_zero_iff_norm.mp hz₀_sp
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₀_norm ▸ hr_lt)
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz₀_norm
      exact hr_pos.ne' hz₀_norm.symm
    let R : ℝ := ‖f z₀‖
    have hR_pos : 0 < R := by
      refine norm_pos_iff.mpr fun h0 ↦ hz₀_ne ?_
      exact hf_schlicht.injOn hz₀_ball (mem_ball_self one_pos)
        (h0.trans hf.isNormalizedAnalytic.map_zero.symm)
    have hR_le_fz : R ≤ ‖f z‖ := hz₀_min (mem_sphere_zero_iff_norm.mpr rfl)
    suffices h_lower : (∫ ξ in (0 : ℝ)..r, (1 + ξ ^ 2) ^ (-a)) ≤ R from h_lower.trans hR_le_fz
    have hball_sub : Metric.ball (0 : ℂ) R ⊆ f '' Metric.ball (0 : ℂ) r := by
      have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) r, R ≤ ‖f w - f 0‖ := fun w hw ↦ by
        rw [hf.isNormalizedAnalytic.map_zero, sub_zero]
        exact hz₀_min hw
      simpa [hf.isNormalizedAnalytic.map_zero] using
        Complex.ball_subset_image_ball_of_continuousOn_of_injOn hr_pos hf_cont_cl
          (hf_schlicht.injOn.mono (Metric.ball_subset_ball hr_lt.le)) hsphere
    have hseg : ∀ t ∈ Ico (0 : ℝ) 1, (t : ℂ) * f z₀ ∈ f '' Metric.ball (0 : ℂ) r :=
      fun t ht ↦ hball_sub <| by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_lt_of_lt_one_left hR_pos ht.2
    let β : ℝ → ℂ := fun t ↦ Function.invFunOn f (Metric.ball 0 r) ((t : ℂ) * f z₀)
    have hβ_mem : ∀ t ∈ Ico (0 : ℝ) 1, β t ∈ Metric.ball (0 : ℂ) r := fun t ht ↦
      Function.invFunOn_mem (hseg t ht)
    have hβ0 : β 0 = 0 := by
      simpa [β, hf.isNormalizedAnalytic.map_zero] using
        (hf_schlicht.injOn.mono (Metric.ball_subset_ball hr_lt.le)).leftInvOn_invFunOn
          (mem_ball_self hr_pos)
    have hβ_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt β (f z₀ * (deriv f (β t))⁻¹) t := fun t ht ↦ by
      have hmem_t := hβ_mem t ht
      have hf_diff_r : DifferentiableOn ℂ f (Metric.ball 0 r) :=
        hf.isNormalizedAnalytic.differentiableOn.mono (Metric.ball_subset_ball hr_lt.le)
      have hinv_at := TauCeti.hasDerivAt_invFunOn hf_diff_r isOpen_ball
        (hf_schlicht.injOn.mono (Metric.ball_subset_ball hr_lt.le)) hmem_t
      rw [Function.invFunOn_eq (hseg t ht)] at hinv_at
      exact (hinv_at.scomp t (hasDerivAt_ofReal_mul (f z₀) t)).congr_deriv (smul_eq_mul _ _)
    have hF_le_R : ∀ s ∈ Ico (0 : ℝ) 1, (∫ ξ in (0 : ℝ)..‖β s‖, (1 + ξ ^ 2) ^ (-a)) ≤ s * R := by
      intro s hs
      have ha_pos : 0 < a := by dsimp [a]; linarith [hf.half_le_lam]
      let F : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, (1 + ξ ^ 2) ^ (-a)
      let Φ : ℝ → ℝ := fun t ↦ F ‖β t‖
      have hg_cont : Continuous (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-a)) :=
        (continuous_const.add (continuous_pow 2)).rpow continuous_const fun x ↦
          Or.inl (by change 1 + x ^ 2 ≠ 0; positivity)
      have hF_cont : Continuous F :=
        intervalIntegral.continuous_primitive hg_cont.intervalIntegrable 0
      have hβ_cont_s : ContinuousOn β (Icc 0 s) := fun t ht ↦
        (hβ_deriv t ⟨ht.1, ht.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
      have hΦ_cont : ContinuousOn Φ (Icc 0 s) :=
        hF_cont.comp_continuousOn (continuous_norm.comp_continuousOn hβ_cont_s)
      have hΦ_zero : Φ 0 ≤ R * 0 := by simp [Φ, F, hβ0]
      have hB_cont : ContinuousOn (fun t : ℝ ↦ R * t) (Icc 0 s) :=
        continuousOn_const.mul continuousOn_id
      have hB_deriv : ∀ t ∈ Ico (0 : ℝ) s,
          HasDerivWithinAt (fun t : ℝ ↦ R * t) R (Ici t) t := fun t _ ↦
        (((hasDerivAt_id t).const_mul R).congr_deriv (mul_one _)).hasDerivWithinAt
      have hliminf : ∀ t ∈ Ico (0 : ℝ) s, ∀ bnd : ℝ, R < bnd →
          ∃ᶠ u in 𝓝[>] t, slope Φ t u < bnd := by
        intro t ht bnd hbnd
        have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs.2⟩
        have hmem_t : β t ∈ Metric.ball (0 : ℂ) r := hβ_mem t ht1
        have hmem_1 : β t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_lt.le hmem_t
        let c : ℝ := (1 + ‖β t‖ ^ 2) ^ (-a)
        have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
        have hnorm_v : ‖f z₀ * (deriv f (β t))⁻¹‖ ≤ R / c := by
          rw [norm_mul, norm_inv, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hc_pos
            (hf.norm_deriv_bounds_of_deriv_deriv_zero hd2 hmem_1).1
        have h_slope_norm :
            Tendsto (fun u : ℝ ↦ ‖slope β t u‖) (𝓝[>] t)
              (𝓝 ‖f z₀ * (deriv f (β t))⁻¹‖) :=
          ((hasDerivAt_iff_tendsto_slope.mp (hβ_deriv t ht1)).mono_left
            (nhdsWithin_mono t fun u hu ↦ ne_of_gt hu)).norm
        have hβ_contAt : ContinuousAt (fun u : ℝ ↦ ‖β u‖) t :=
          (hβ_deriv t ht1).continuousAt.norm
        have h_rpow_contAt : ContinuousAt (fun u : ℝ ↦ (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a)) t :=
          (continuousAt_const.add ((continuousAt_const.min hβ_contAt).pow 2)).rpow
            continuousAt_const (Or.inl (by change 1 + (min ‖β t‖ ‖β t‖) ^ 2 ≠ 0; positivity))
        have h_prod_lim :
            Tendsto (fun u : ℝ ↦ ‖slope β t u‖ * (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a))
              (𝓝[>] t) (𝓝 (‖f z₀ * (deriv f (β t))⁻¹‖ * c)) := by
          have hc_eq : (1 + (min ‖β t‖ ‖β t‖) ^ 2) ^ (-a) = c := by simp [c]
          exact h_slope_norm.mul (hc_eq ▸ h_rpow_contAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hprod_lt : ‖f z₀ * (deriv f (β t))⁻¹‖ * c < bnd := by
          have := mul_le_mul_of_nonneg_right hnorm_v hc_pos.le
          rw [div_mul_cancel₀ _ hc_pos.ne'] at this
          exact this.trans_lt hbnd
        refine Filter.Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin, h_prod_lim.eventually (gt_mem_nhds hprod_lt)] with
          u hu_gt hu_lt
        have hu_pos : 0 < u - t := sub_pos.mpr hu_gt
        rw [slope_def_field]
        by_cases htu : ‖β t‖ ≤ ‖β u‖
        · have h_adj : Φ u - Φ t = ∫ ξ in ‖β t‖..‖β u‖, (1 + ξ ^ 2) ^ (-a) := by
            dsimp [Φ, F]
            exact intervalIntegral.integral_interval_sub_left
              (hg_cont.intervalIntegrable 0 ‖β u‖) (hg_cont.intervalIntegrable 0 ‖β t‖)
          have hmono :
              (∫ ξ in ‖β t‖..‖β u‖, (1 + ξ ^ 2) ^ (-a)) ≤
                ∫ _ in ‖β t‖..‖β u‖, (1 + ‖β t‖ ^ 2) ^ (-a) := by
            refine intervalIntegral.integral_mono_on htu (hg_cont.intervalIntegrable _ _)
              intervalIntegrable_const fun ξ hξ ↦ ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity)
              (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hξ.1 2) _)
              (neg_nonpos.mpr ha_pos.le)
          have hΦ_diff : Φ u - Φ t ≤ (‖β u‖ - ‖β t‖) * (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a) := by
            rw [h_adj, min_eq_left htu]
            simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
          have hdiv_le : (‖β u‖ - ‖β t‖) / (u - t) ≤ ‖slope β t u‖ := by
            rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
              div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.mpr hu_pos.le)
          calc (Φ u - Φ t) / (u - t)
              ≤ ((‖β u‖ - ‖β t‖) * (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a)) / (u - t) :=
                div_le_div_of_nonneg_right hΦ_diff hu_pos.le
            _ = ((‖β u‖ - ‖β t‖) / (u - t)) * (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a) := by ring
            _ ≤ ‖slope β t u‖ * (1 + (min ‖β t‖ ‖β u‖) ^ 2) ^ (-a) :=
                mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg (by positivity) _)
            _ < bnd := hu_lt
        · have hut : ‖β u‖ ≤ ‖β t‖ := le_of_not_ge htu
          have hsub_le : Φ u - Φ t ≤ 0 := by
            dsimp [Φ, F]
            rw [sub_nonpos]
            exact intervalIntegral.integral_mono_interval (le_refl 0) (norm_nonneg _) hut
              (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)
              (hg_cont.intervalIntegrable 0 ‖β t‖)
          have hslope_le : (Φ u - Φ t) / (u - t) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hsub_le hu_pos.le
          exact hslope_le.trans_lt (hR_pos.trans hbnd)
      have hres := image_le_of_liminf_slope_right_le_deriv_boundary hΦ_cont hΦ_zero hB_cont
        hB_deriv hliminf (right_mem_Icc.mpr hs.1)
      simpa [Φ, F, mul_comm R s] using hres
    by_contra hlt_contra
    push Not at hlt_contra
    have ha_pos : 0 < a := by dsimp [a]; linarith [hf.half_le_lam]
    let F : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, (1 + ξ ^ 2) ^ (-a)
    have hg_cont : Continuous (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-a)) :=
      (continuous_const.add (continuous_pow 2)).rpow continuous_const fun x ↦
        Or.inl (by change 1 + x ^ 2 ≠ 0; positivity)
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_primitive hg_cont.intervalIntegrable 0
    have hF0 : F 0 = 0 := by simp [F]
    have hFr : R < F r := hlt_contra
    have hR_mem : R ∈ Icc (F 0) (F r) := ⟨by rw [hF0]; exact hR_pos.le, hFr.le⟩
    obtain ⟨ρ, hρ_mem, hFρ⟩ := intermediate_value_Icc hr_pos.le hF_cont.continuousOn hR_mem
    have hρ_lt : ρ < r := by
      refine lt_of_le_of_ne hρ_mem.2 fun hEq ↦ ?_
      rw [hEq] at hFρ
      linarith
    have hF_mono : StrictMonoOn F (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hF_cont.continuousOn fun x _ ↦ ?_
      have hderiv : HasDerivAt F ((1 + x ^ 2) ^ (-a)) x :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      rw [hderiv.deriv]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hβ_le_ρ : ∀ s ∈ Ico (0 : ℝ) 1, ‖β s‖ ≤ ρ := by
      intro s hs
      have hs_bound : F ‖β s‖ ≤ s * R := hF_le_R s hs
      have hsR : s * R ≤ R := mul_le_of_le_one_left hR_pos.le hs.2.le
      have hF_le : F ‖β s‖ ≤ F ρ := hs_bound.trans (hsR.trans hFρ.symm.le)
      exact (hF_mono.le_iff_le (norm_nonneg _) hρ_mem.1).mp hF_le
    let sSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hsSeq_mem : ∀ n : ℕ, sSeq n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hdiv1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      exact ⟨by linarith, by linarith⟩
    have hβSeq_mem : ∀ n : ℕ, β (sSeq n) ∈ Metric.closedBall (0 : ℂ) ρ := fun n ↦ by
      rw [mem_closedBall_zero_iff]
      exact hβ_le_ρ (sSeq n) (hsSeq_mem n)
    obtain ⟨w, hw_cl, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).tendsto_subseq hβSeq_mem
    have hs_lim : Tendsto (fun n : ℕ ↦ sSeq (φ n)) atTop (𝓝 1) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun n : ℕ ↦ (φ n : ℝ)) atTop atTop :=
        ht1.comp hφ_mono.tendsto_atTop
      have ht3 : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 ht2)
      simpa [sSeq] using tendsto_const_nhds.sub ht3
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.mp hw_cl).trans_lt (hρ_lt.trans hr_lt)
    have hfw_eq_fz0 : f w = f z₀ := by
      have hf_cont_w : ContinuousAt f w :=
        hf.isNormalizedAnalytic.differentiableOn.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hw_ball)
      have hf_lim1 : Tendsto (fun n : ℕ ↦ f (β (sSeq (φ n)))) atTop (𝓝 (f w)) :=
        hf_cont_w.tendsto.comp hφ_lim
      have hf_eq_seq : (fun n : ℕ ↦ f (β (sSeq (φ n)))) = fun n ↦ (sSeq (φ n) : ℂ) * f z₀ :=
        funext fun n ↦ Function.invFunOn_eq (hseg (sSeq (φ n)) (hsSeq_mem (φ n)))
      have hf_lim2 : Tendsto (fun n : ℕ ↦ (sSeq (φ n) : ℂ) * f z₀) atTop (𝓝 (f z₀)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hs_lim).mul_const (f z₀)
      rw [hf_eq_seq] at hf_lim1
      exact tendsto_nhds_unique hf_lim1 hf_lim2
    have hw_ne_z0 : w ≠ z₀ := fun hEq ↦ by
      have hw_norm : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.mp hw_cl
      rw [hEq, hz₀_norm] at hw_norm
      linarith
    exact hw_ne_z0 (hf_schlicht.injOn hw_ball hz₀_ball hfw_eq_fz0)
  · obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
    let u : ℂ := z / (r : ℂ)
    let γ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * u)
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt γ (u • deriv f ((t : ℂ) * u)) t := fun t ht ↦
      ((hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).scomp t (hasDerivAt_ofReal_mul u t)
    have hftc : f z = ∫ t in (0 : ℝ)..r, u * deriv f ((t : ℂ) * u) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ u * deriv f ((t : ℂ) * u)) (Icc 0 r) := by
        have hc : ContinuousOn (fun w : ℂ ↦ deriv f w) (Metric.ball 0 1) :=
          (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn
        have hray : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * u) (Icc 0 r) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        exact continuousOn_const.mul (hc.comp hray fun t ht ↦ hmem t ht)
      have hint : IntervalIntegrable (fun t : ℝ ↦ u * deriv f ((t : ℂ) * u)) volume 0 r :=
        hcont.intervalIntegrable_of_Icc hr_pos.le
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ (hγ_deriv t (by simpa [uIcc_of_le hr_pos.le] using ht)).congr_deriv
          (smul_eq_mul _ _)) hint
      have hval' : ∫ t in (0 : ℝ)..r, u * deriv f ((t : ℂ) * u) = f z := by
        rw [hval]
        simp only [γ, ofReal_zero, zero_mul, hf.isNormalizedAnalytic.map_zero, sub_zero]
        exact congrArg f hru
      exact hval'.symm
    have hnorm_le : ‖f z‖ ≤ ∫ t in (0 : ℝ)..r, ‖u * deriv f ((t : ℂ) * u)‖ := by
      rw [hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hr_pos.le
    refine hnorm_le.trans (intervalIntegral.integral_mono_on hr_pos.le ?_ ?_ fun t ht ↦ ?_)
    · have hcont : ContinuousOn (fun t : ℝ ↦ ‖u * deriv f ((t : ℂ) * u)‖) (Icc 0 r) := by
        have hc : ContinuousOn (fun w : ℂ ↦ deriv f w) (Metric.ball 0 1) :=
          (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn
        have hray : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * u) (Icc 0 r) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        exact continuous_norm.comp_continuousOn
          (continuousOn_const.mul (hc.comp hray fun t ht ↦ hmem t ht))
      exact hcont.intervalIntegrable_of_Icc hr_pos.le
    · exact (continuousOn_one_sub_sq_rpow a hr_pos.le hr_lt).intervalIntegrable_of_Icc hr_pos.le
    · have htn : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
      have hbd := (hf.norm_deriv_bounds_of_deriv_deriv_zero hd2 (hmem t ht)).2
      rw [htn] at hbd
      rw [norm_mul, hu_norm, one_mul]
      exact hbd

/-- **Unrestricted radial pre-Schwarzian bounds on $\mathcal{F}_0(\lambda)$** (without assuming
`f''(0) = 0`):
`-(1 + 2 * lam) * ‖z‖ / (1 + ‖z‖) ≤ (z * P_f(z)).re ≤ (1 + 2 * lam) * ‖z‖ / (1 - ‖z‖)`. -/
theorem IsOzakiCloseToConvex.re_mul_preSchwarzian_bounds {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -(1 + 2 * lam) * ‖z‖ / (1 + ‖z‖) ≤ (z * Complex.preSchwarzian f z).re ∧
      (z * Complex.preSchwarzian f z).re ≤ (1 + 2 * lam) * ‖z‖ / (1 - ‖z‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1pz : 0 < 1 + ‖z‖ := by positivity
  have hnorm := hf.norm_one_sub_norm_sq_mul_preSchwarzian_sub_le hz
  have habs :
      |(1 - ‖z‖ ^ 2) * (z * Complex.preSchwarzian f z).re -
          (1 + 2 * lam) * ‖z‖ ^ 2| ≤
        (1 + 2 * lam) * ‖z‖ := by
    have hmul :
        z * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
            (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z) =
          (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (z * Complex.preSchwarzian f z)) -
            (1 + 2 * (lam : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have hzc : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
      linear_combination -(1 + 2 * (lam : ℂ)) * hzc
    have hre := Complex.abs_re_le_norm
      (z * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
        (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z))
    have hre_eq :
        (z * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
          (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z)).re =
          (1 - ‖z‖ ^ 2) * (z * Complex.preSchwarzian f z).re -
            (1 + 2 * lam) * ‖z‖ ^ 2 := by
      rw [hmul, sub_re, re_ofReal_mul]
      have h2 : ((1 + 2 * (lam : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = (1 + 2 * lam) * ‖z‖ ^ 2 := by
        have : (1 + 2 * (lam : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) =
            (((1 + 2 * lam) * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, ofReal_re]
      rw [h2]
    rw [hre_eq, norm_mul] at hre
    exact hre.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg z) |>.trans_eq (by ring))
  rw [abs_le] at habs
  have hs_fac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  constructor
  · have hlo : (1 - ‖z‖) * (-(1 + 2 * lam) * ‖z‖) ≤
        (1 - ‖z‖) * ((1 + ‖z‖) * (z * Complex.preSchwarzian f z).re) := by
      nlinarith [habs.1, hs_fac]
    have hlo2 : -(1 + 2 * lam) * ‖z‖ ≤ (1 + ‖z‖) * (z * Complex.preSchwarzian f z).re :=
      le_of_mul_le_mul_left hlo h1mz
    rwa [div_le_iff₀ h1pz, mul_comm (z * Complex.preSchwarzian f z).re]
  · have hhi : (1 + ‖z‖) * ((1 - ‖z‖) * (z * Complex.preSchwarzian f z).re) ≤
        (1 + ‖z‖) * ((1 + 2 * lam) * ‖z‖) := by
      nlinarith [habs.2, hs_fac]
    have hhi2 : (1 - ‖z‖) * (z * Complex.preSchwarzian f z).re ≤ (1 + 2 * lam) * ‖z‖ :=
      le_of_mul_le_mul_left hhi h1pz
    rwa [le_div_iff₀ h1mz, mul_comm (z * Complex.preSchwarzian f z).re]

/-- **Unrestricted derivative distortion theorem on $\mathcal{F}_0(\lambda)$** (valid for every
`f ∈ IsOzakiCloseToConvex lam` without assuming `f''(0) = 0`):
`(1 + ‖z‖) ^ (-(1 + 2 * lam)) ≤ ‖deriv f z‖ ≤ (1 - ‖z‖) ^ (-(1 + 2 * lam))`. -/
theorem IsOzakiCloseToConvex.norm_deriv_bounds {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + ‖z‖) ^ (-(1 + 2 * lam)) ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 - ‖z‖) ^ (-(1 + 2 * lam)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.deriv_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  let u : ℂ := z / (r : ℂ)
  let L : ℝ → ℝ := fun t ↦ Real.log ‖deriv f ((t : ℂ) * u)‖
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt L ((u * Complex.preSchwarzian f ((t : ℂ) * u)).re) t :=
    fun t ht ↦ hasDerivAt_log_norm_deriv_of_isLocallyUnivalent hf.isLocallyUnivalent (hmem t ht)
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt
  have hL0 : L 0 = 0 := by simp [L, hf.isNormalizedAnalytic.deriv_zero]
  let A : ℝ := 1 + 2 * lam
  let B_up : ℝ → ℝ := fun t ↦ -A * Real.log (1 - t)
  let B_low : ℝ → ℝ := fun t ↦ -A * Real.log (1 + t)
  have hB_derivs : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt B_up (A / (1 - t)) t ∧ HasDerivAt B_low (-A / (1 + t)) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : 1 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log h1
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h2
    exact ⟨(d1.const_mul (-A)).congr_deriv (by ring),
      (d2.const_mul (-A)).congr_deriv (by ring)⟩
  have hre_bounds : ∀ t ∈ Ico (0 : ℝ) r,
      -A / (1 + t) ≤ (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ∧
        (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ≤ A / (1 - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := hf.norm_one_sub_norm_sq_mul_preSchwarzian_sub_le (mem_ball_self one_pos)
      simp only [norm_zero, sq, mul_zero, sub_zero, one_mul, ofReal_one, map_zero] at h0
      have hre : |(u * Complex.preSchwarzian f 0).re| ≤ A := by
        have h1 := Complex.abs_re_le_norm (u * Complex.preSchwarzian f 0)
        rw [norm_mul, hu_norm, one_mul] at h1
        exact h1.trans (by simpa [A] using h0)
      rw [abs_le] at hre
      simpa using hre
    · have htu_norm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      have hb := hf.re_mul_preSchwarzian_bounds (hmem t ⟨ht.1, ht.2.le⟩)
      rw [htu_norm, mul_assoc, Complex.re_ofReal_mul] at hb
      refine ⟨le_of_mul_le_mul_left ?_ ht_pos, le_of_mul_le_mul_left ?_ ht_pos⟩
      · calc t * (-A / (1 + t)) = -A * t / (1 + t) := by ring
          _ ≤ t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re := hb.1
      · calc t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re
            ≤ A * t / (1 - t) := hb.2
          _ = t * (A / (1 - t)) := by ring
  have h_up := image_le_of_deriv_right_le_deriv_boundary hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [hL0, B_up])
    (fun t ht ↦ (hB_derivs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).2) ⟨hr_pos.le, le_rfl⟩
  have h_low := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hB_derivs t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt) (by simp [hL0, B_low]) hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).1) ⟨hr_pos.le, le_rfl⟩
  have hdfz_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.isLocallyUnivalent.deriv_ne_zero hz)
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have hLr_val : L r = Real.log ‖deriv f z‖ := by dsimp [L, u, r]; rw [hru]
  rw [hLr_val] at h_up h_low
  have hBup_eq : B_up r = Real.log ((1 - r) ^ (-A)) := by
    dsimp [B_up]
    rw [Real.log_rpow h1mr]
  have hBlow_eq : B_low r = Real.log ((1 + r) ^ (-A)) := by
    dsimp [B_low]
    rw [Real.log_rpow h1pr]
  rw [hBup_eq] at h_up
  rw [hBlow_eq] at h_low
  exact ⟨(Real.log_le_log_iff (Real.rpow_pos_of_pos h1pr _) hdfz_pos).mp h_low,
    (Real.log_le_log_iff hdfz_pos (Real.rpow_pos_of_pos h1mr _)).mp h_up⟩

end DistortionAndGrowth

/-! ### Section 6: Pre-Schwarzian norm estimates for $\mathcal{F}_0(\lambda)$ and $\mathcal{C}$ -/

section PreSchwarzianNormEstimates

/-- **Sharp pre-Schwarzian norm bound for $\mathcal{F}_0(\lambda)$ under `f''(0) = 0`**:
if `IsOzakiCloseToConvex lam f` and `deriv (deriv f) 0 = 0`, then for every
`z ∈ Metric.ball (0 : ℂ) 1`, `(1 - ‖z‖ ^ 2) * ‖P_f(z)‖ ≤ (1 + 2 * lam) * ‖z‖ ≤ 1 + 2 * lam`. -/
theorem IsOzakiCloseToConvex.one_sub_norm_sq_mul_norm_preSchwarzian_le_of_deriv_deriv_zero
    {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ≤ (1 + 2 * lam) * ‖z‖ := by
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hphi := hf.isOzakiClass.norm_ozakiReducedFunction_le_norm hd2 hz
  have hpre := hf.isOzakiClass.preSchwarzian_eq_ozakiReducedFunction hz
  have hden_ge : 1 - ‖z‖ ^ 2 ≤ ‖1 - z * ozakiReducedFunction lam f z‖ := by
    have hmul_le : ‖z * ozakiReducedFunction lam f z‖ ≤ ‖z‖ ^ 2 := by
      rw [norm_mul]
      calc ‖z‖ * ‖ozakiReducedFunction lam f z‖
          ≤ ‖z‖ * ‖z‖ := mul_le_mul_of_nonneg_left hphi (norm_nonneg z)
        _ = ‖z‖ ^ 2 := by ring
    have hrev : 1 - ‖z * ozakiReducedFunction lam f z‖ ≤
        ‖1 - z * ozakiReducedFunction lam f z‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (z * ozakiReducedFunction lam f z)
    linarith
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hpre, norm_div, norm_mul, show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1lam.le]
  calc (1 - ‖z‖ ^ 2) * ((1 + 2 * lam) * ‖ozakiReducedFunction lam f z‖ /
          ‖1 - z * ozakiReducedFunction lam f z‖)
      ≤ (1 - ‖z‖ ^ 2) * ((1 + 2 * lam) * ‖z‖ / (1 - ‖z‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ h1z2_pos.le
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hphi h1lam.le)
          h1z2_pos hden_ge
    _ = (1 + 2 * lam) * ‖z‖ := by field_simp [h1z2_pos.ne']

/-- Pointwise pre-Schwarzian boundedness under `f''(0) = 0`:
`IsPreSchwarzianBoundedBy f (1 + 2 * lam)`. -/
theorem IsOzakiCloseToConvex.isPreSchwarzianBoundedBy_of_deriv_deriv_zero
    {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) :
    Complex.IsPreSchwarzianBoundedBy f (1 + 2 * lam) := fun z hz ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  calc (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖
      ≤ (1 + 2 * lam) * ‖z‖ :=
        hf.one_sub_norm_sq_mul_norm_preSchwarzian_le_of_deriv_deriv_zero hd2 hz
    _ ≤ (1 + 2 * lam) * 1 := mul_le_mul_of_nonneg_left hz1.le h1lam.le
    _ = 1 + 2 * lam := mul_one _

/-- **Sharp pre-Schwarzian norm theorem for $\mathcal{F}_0(\lambda)$ under `f''(0) = 0`**:
`Complex.preSchwarzianNorm f ≤ 1 + 2 * lam`. -/
theorem IsOzakiCloseToConvex.preSchwarzianNorm_le_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) :
    Complex.preSchwarzianNorm f ≤ 1 + 2 * lam :=
  (hf.isPreSchwarzianBoundedBy_of_deriv_deriv_zero hd2).preSchwarzianNorm_le

/-- Specialization to convex functions with `f''(0) = 0`: `Complex.preSchwarzianNorm f ≤ 2`. -/
theorem preSchwarzianNorm_le_two_of_isConvexAnalytic_of_deriv_deriv_zero {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) (hd2 : deriv (deriv f) 0 = 0) :
    Complex.preSchwarzianNorm f ≤ 2 := by
  have hf_oz := isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf
  have h := hf_oz.preSchwarzianNorm_le_of_deriv_deriv_zero hd2
  norm_num at h
  exact h

/-- Pointwise radial bound for convex functions with `f''(0) = 0`:
`(1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ 2 * ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_norm_sq_mul_norm_preSchwarzian_le_two_mul_norm_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) (hd2 : deriv (deriv f) 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ≤ 2 * ‖z‖ := by
  have hf_oz := isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf
  have h := hf_oz.one_sub_norm_sq_mul_norm_preSchwarzian_le_of_deriv_deriv_zero hd2 hz
  rw [show (1 + 2 * (1 / 2 : ℝ)) = 2 by norm_num] at h
  exact h

/-- Unrestricted pre-Schwarzian bound across all of $\mathcal{F}_0(\lambda)$ (without assuming
`f''(0) = 0`): `IsPreSchwarzianBoundedBy f (2 * (1 + 2 * lam))`, hence
`Complex.preSchwarzianNorm f ≤ 2 * (1 + 2 * lam)`. -/
theorem IsOzakiCloseToConvex.isPreSchwarzianBoundedBy_two_mul {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    Complex.IsPreSchwarzianBoundedBy f (2 * (1 + 2 * lam)) := fun z hz ↦ by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have h := hf.norm_one_sub_norm_sq_mul_preSchwarzian_sub_le hz
  have htri :
      ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z‖ ≤
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
            (1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ +
          ‖(1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ :=
    norm_le_norm_sub_add _ _
  have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z2] at htri
  have h2 : ‖(1 + 2 * (lam : ℂ)) * starRingEnd ℂ z‖ ≤ 1 + 2 * lam := by
    rw [norm_mul, norm_conj, show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1lam.le]
    nlinarith [norm_nonneg z]
  linarith

/-- Unrestricted pre-Schwarzian norm bound on $\mathcal{F}_0(\lambda)$:
`Complex.preSchwarzianNorm f ≤ 2 * (1 + 2 * lam)`. -/
theorem IsOzakiCloseToConvex.preSchwarzianNorm_le_two_mul {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    Complex.preSchwarzianNorm f ≤ 2 * (1 + 2 * lam) :=
  hf.isPreSchwarzianBoundedBy_two_mul.preSchwarzianNorm_le

end PreSchwarzianNormEstimates

/-! ### Section 7: Extremal functions and counterexamples when $f''(0) \neq 0$ -/

section ExtremalAndCounterexamples

/-- The extremal function $f_\lambda(z) = \int_0^z (1 - \xi^2)^{-(1 + 2\lambda)/2}\,d\xi$
for the Ozaki close-to-convex class $\mathcal{F}_0(\lambda)$ with $f_\lambda''(0) = 0$, defined
on `Metric.ball (0 : ℂ) 1` via the radial segment integral from `0` to `z`. -/
@[expose] noncomputable def ozakiExtremal (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    z * (1 - (t : ℂ) ^ 2 * z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))

/-- Definitional formula for `ozakiExtremal`. -/
theorem ozakiExtremal_def (lam : ℝ) :
    ozakiExtremal lam = fun z ↦
      ∫ t in (0 : ℝ)..1,
        z * (1 - (t : ℂ) ^ 2 * z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ)) :=
  rfl

/-- At `z = 0`, `ozakiExtremal lam 0 = 0`. -/
@[simp]
theorem ozakiExtremal_zero (lam : ℝ) : ozakiExtremal lam 0 = 0 := by
  simp [ozakiExtremal_def]

private lemma one_sub_sq_mem_slitPlane {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hre : (w ^ 2).re ≤ ‖w‖ ^ 2 := (Complex.re_le_norm (w ^ 2)).trans_eq (norm_pow w 2)
  rw [sub_re, one_re]
  nlinarith [norm_nonneg w]

private lemma differentiableOn_ozakiExtremal_integrand (lam : ℝ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))) (Metric.ball 0 1) :=
  ((differentiableOn_const 1).sub (differentiableOn_pow 2)).cpow_const
    fun _ hw ↦ one_sub_sq_mem_slitPlane hw

/-- On `Metric.ball (0 : ℂ) 1`, `ozakiExtremal lam` has derivative
`(1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))`. -/
theorem hasDerivAt_ozakiExtremal (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiExtremal lam)
      ((1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))) z := by
  let g : ℂ → ℂ := fun w ↦ (1 - w ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))
  obtain ⟨H, hH⟩ := (differentiableOn_ozakiExtremal_integrand lam).isExactOn_ball
  have h_eq : Set.EqOn (ozakiExtremal lam) (fun w ↦ H w - H 0) (Metric.ball 0 1) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw_lt
    have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ H ((s : ℂ) * w)) (w * g ((t : ℂ) * w)) t := fun t ht ↦ by
      have hHt := (hH ((t : ℂ) * w) (hmem_t t ht)).scomp t (hasDerivAt_ofReal_mul w t)
      exact hHt.congr_deriv (smul_eq_mul _ _)
    have hcont : ContinuousOn (fun t : ℝ ↦ w * g ((t : ℂ) * w)) (Icc 0 1) := by
      have hc : ContinuousOn g (Metric.ball 0 1) :=
        (differentiableOn_ozakiExtremal_integrand lam).continuousOn
      have hray : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (Icc 0 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      exact continuousOn_const.mul (hc.comp hray fun t ht ↦ hmem_t t ht)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hcomp_deriv t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    have h_ing_eq :
        (fun t : ℝ ↦ w * (1 - (t : ℂ) ^ 2 * w ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ))) =
          fun t : ℝ ↦ w * g ((t : ℂ) * w) := by
      ext t
      dsimp [g]
      ring_nf
    rw [ozakiExtremal, h_ing_eq, hval]
    simp
  exact ((hH z hz).sub_const (H 0)).congr_of_eventuallyEq
    (h_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

/-- Pointwise formula for the first derivative of `ozakiExtremal lam` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_ozakiExtremal (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiExtremal lam) z = (1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ)) :=
  (hasDerivAt_ozakiExtremal lam hz).deriv

/-- Pointwise formula for the pre-Schwarzian derivative of `ozakiExtremal lam` on
`Metric.ball (0 : ℂ) 1`:
`preSchwarzian (ozakiExtremal lam) z = (1 + 2 * lam) * z / (1 - z ^ 2)`. -/
theorem preSchwarzian_ozakiExtremal (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (ozakiExtremal lam) z = (1 + 2 * (lam : ℂ)) * z / (1 - z ^ 2) := by
  have hev : deriv (ozakiExtremal lam) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 - w ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using deriv_ozakiExtremal lam hw
  have h1w : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z ^ 1)) z :=
    (hasDerivAt_pow 2 z).const_sub 1
  have hcp := h1w.cpow_const (one_sub_sq_mem_slitPlane hz)
    (c := -(((1 + 2 * lam) / 2 : ℝ) : ℂ))
  have hne : (1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)))
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)
  rw [Complex.preSchwarzian_apply, hev.deriv_eq, hcp.deriv, deriv_ozakiExtremal lam hz]
  have hpow_sub :
      (1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ) - 1) =
        (1 - z ^ 2) ^ (-(((1 + 2 * lam) / 2 : ℝ) : ℂ)) / (1 - z ^ 2) := by
    rw [Complex.cpow_sub _ _ h1mz2_ne, Complex.cpow_one]
  rw [hpow_sub]
  push_cast
  field_simp [hne, h1mz2_ne]

/-- The extremal function `ozakiExtremal lam` satisfies `f''(0) = 0`. -/
theorem deriv_deriv_ozakiExtremal_zero (lam : ℝ) : deriv (deriv (ozakiExtremal lam)) 0 = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp := preSchwarzian_ozakiExtremal lam h0
  rw [Complex.preSchwarzian_apply, deriv_ozakiExtremal lam h0] at hp
  simpa using hp

/-- For `1 / 2 ≤ lam ≤ 1`, `ozakiExtremal lam` belongs to `IsOzakiCloseToConvex lam`. -/
theorem isOzakiCloseToConvex_ozakiExtremal {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    IsOzakiCloseToConvex lam (ozakiExtremal lam) := by
  refine ⟨hlo, hhi, by linarith, hhi, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨fun z hz ↦ (hasDerivAt_ozakiExtremal lam hz).differentiableAt.differentiableWithinAt,
      ozakiExtremal_zero lam, ?_⟩
    rw [deriv_ozakiExtremal lam (mem_ball_self one_pos)]
    simp
  · rw [Complex.isLocallyUnivalent_iff]
    refine ⟨fun z hz ↦ (hasDerivAt_ozakiExtremal lam hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ ?_⟩
    rw [deriv_ozakiExtremal lam hz]
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)))
  · rw [preSchwarzian_ozakiExtremal lam hz]
    have h1mz2 : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hz)
    have hmem_z2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hid : 1 + z * ((1 + 2 * (lam : ℂ)) * z / (1 - z ^ 2)) = ozakiDominant lam (z ^ 2) := by
      rw [ozakiDominant_apply]
      field_simp [h1mz2]
      ring
    rw [hid, ozakiDominant_re_eq hmem_z2]
    have hz4 : 0 < 1 - ‖z ^ 2‖ ^ 2 := by
      have : ‖z ^ 2‖ < 1 := mem_ball_zero_iff.mp hmem_z2
      nlinarith [norm_nonneg (z ^ 2)]
    have h1z2_pos : 0 < ‖1 - z ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mz2)
    have hterm : 0 < (1 / 2 + lam) * (1 - ‖z ^ 2‖ ^ 2) / ‖1 - z ^ 2‖ ^ 2 := by
      exact div_pos (mul_pos (by linarith) hz4) h1z2_pos
    linarith

/-- Sharpness of the pre-Schwarzian norm bound on `IsOzakiCloseToConvex lam` under vanishing
second derivative at the origin: for `1 / 2 ≤ lam ≤ 1`,
`Complex.preSchwarzianNorm (ozakiExtremal lam) = 1 + 2 * lam`. -/
theorem preSchwarzianNorm_ozakiExtremal {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    Complex.preSchwarzianNorm (ozakiExtremal lam) = 1 + 2 * lam := by
  have hf := isOzakiCloseToConvex_ozakiExtremal hlo hhi
  refine le_antisymm
    (hf.preSchwarzianNorm_le_of_deriv_deriv_zero (deriv_deriv_ozakiExtremal_zero lam)) ?_
  have hbdd :=
    (hf.isPreSchwarzianBoundedBy_of_deriv_deriv_zero
      (deriv_deriv_ozakiExtremal_zero lam)).hasFinitePreSchwarzianNorm
  have h1lam : 0 < 1 + 2 * lam := by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min (ε / (1 + 2 * lam)) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε h1lam) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_leε : δ ≤ ε / (1 + 2 * lam) := min_le_left _ _
  set r : ℝ := 1 - δ
  have hr_nonneg : 0 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    exact hr_lt1
  have hmem :
      (1 - ‖(r : ℂ)‖ ^ 2) * ‖Complex.preSchwarzian (ozakiExtremal lam) (r : ℂ)‖ ≤
        Complex.preSchwarzianNorm (ozakiExtremal lam) := by
    rw [Complex.preSchwarzianNorm_def]
    exact le_csSup hbdd ⟨(r : ℂ), hz, rfl⟩
  have heval :
      (1 - ‖(r : ℂ)‖ ^ 2) * ‖Complex.preSchwarzian (ozakiExtremal lam) (r : ℂ)‖ =
        (1 + 2 * lam) * r := by
    rw [preSchwarzian_ozakiExtremal lam hz]
    have hnormr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hden : ‖1 - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
      have : (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg h1mr2.le]
    have hnum : ‖(1 + 2 * (lam : ℂ)) * (r : ℂ)‖ = (1 + 2 * lam) * r := by
      have : (1 + 2 * (lam : ℂ)) * (r : ℂ) = (((1 + 2 * lam) * r : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1lam.le hr_nonneg)]
    rw [hnormr, norm_div, hden, hnum]
    field_simp [h1mr2.ne']
  rw [heval] at hmem
  have hprod : (1 + 2 * lam) * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hδ_leε h1lam.le
    rwa [mul_div_cancel₀ _ h1lam.ne'] at this
  have hgoal : 1 + 2 * lam ≤ (1 + 2 * lam) * r + ε := by
    dsimp [r]
    nlinarith
  exact hgoal.trans (by linarith)

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h0
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [hz1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- At `lam = 1 / 2`, `ozakiExtremal (1 / 2) z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))`
throughout `Metric.ball (0 : ℂ) 1`. -/
theorem ozakiExtremal_half_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ozakiExtremal (1 / 2) z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by
  let h : ℂ → ℂ := fun w ↦ (1 / 2 : ℂ) * Complex.log ((1 + w) / (1 - w))
  have hh_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h ((1 - w ^ 2)⁻¹) w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1pw : 1 + w ≠ 0 := by
      intro h0
      have : w = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hw1
      exact lt_irrefl 1 hw1
    have h1mw : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
    have h1mw2 : 1 - w ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_sq_mem_slitPlane hw)
    have hre : 0 < ((1 + w) / (1 - w)).re := by
      rw [div_re]
      have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
        ring
      rw [← add_div, hnum]
      exact div_pos (by nlinarith [norm_nonneg w]) (Complex.normSq_pos.mpr h1mw)
    have hslit : (1 + w) / (1 - w) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have hd_num : HasDerivAt (fun x : ℂ ↦ 1 + x) 1 w := by
      simpa using (hasDerivAt_id' w).const_add 1
    have hd_den : HasDerivAt (fun x : ℂ ↦ 1 - x) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub 1
    have hq := hd_num.div hd_den h1mw
    have hlog := (HasDerivAt.clog hq hslit).const_mul (1 / 2 : ℂ)
    refine hlog.congr_deriv ?_
    dsimp [id]
    field_simp [h1pw, h1mw, h1mw2]
    ring
  have hdiff0 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun x ↦ ozakiExtremal (1 / 2) x - h x) 0 w := fun w hw ↦ by
    have ho := hasDerivAt_ozakiExtremal (1 / 2) hw
    have ho' : HasDerivAt (ozakiExtremal (1 / 2)) ((1 - w ^ 2)⁻¹) w := by
      convert ho using 1
      norm_num [Complex.cpow_neg_one]
    exact (ho'.sub (hh_deriv w hw)).congr_deriv (sub_self _)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hdiff0 w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hdiff0 w hw).deriv) hz (mem_ball_self one_pos)
  have h0 : ozakiExtremal (1 / 2) 0 - h 0 = 0 := by simp [h]
  rw [h0] at hconst
  exact sub_eq_zero.mp hconst

/-- The canonical convex half-plane mapping `z ↦ z / (1 - z)` (`= -((-z) / (1 + (-z)))`), which
lies in `Complex.IsConvexAnalytic` and hence in `IsOzakiCloseToConvex lam` for every
`1 / 2 ≤ lam ≤ 1`, with nonzero second derivative `f''(0) = 2`. -/
@[expose] noncomputable def halfPlaneConvexMap (z : ℂ) : ℂ := z / (1 - z)

/-- Definitional formula for `halfPlaneConvexMap`. -/
theorem halfPlaneConvexMap_def : halfPlaneConvexMap = fun z : ℂ ↦ z / (1 - z) := rfl

/-- Pointwise evaluation formula for `halfPlaneConvexMap`. -/
@[simp, grind =]
theorem halfPlaneConvexMap_apply (z : ℂ) : halfPlaneConvexMap z = z / (1 - z) := rfl

private lemma hasDerivAt_halfPlaneConvexMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt halfPlaneConvexMap ((1 - z) ^ 2)⁻¹ z := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  exact ((hasDerivAt_id' z).div hd h1z).congr_deriv (by field_simp [h1z]; ring)

/-- `halfPlaneConvexMap` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_halfPlaneConvexMap : Complex.IsConvexAnalytic halfPlaneConvexMap := by
  rw [Complex.isConvexAnalytic_iff, Complex.isNormalizedAnalytic_iff]
  refine ⟨⟨fun z hz ↦ (hasDerivAt_halfPlaneConvexMap hz).differentiableAt.differentiableWithinAt,
      by simp, (hasDerivAt_halfPlaneConvexMap (mem_ball_self one_pos)).deriv.trans (by norm_num)⟩,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(hasDerivAt_halfPlaneConvexMap hz).deriv]
    exact inv_ne_zero (pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hz))
  · have hev : deriv halfPlaneConvexMap =ᶠ[𝓝 z] fun w ↦ ((1 - w) ^ 2)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hasDerivAt_halfPlaneConvexMap hw).deriv
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-(2 * (1 - z) ^ 1)) z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub 1
      exact (hd1.pow 2).congr_deriv (by ring)
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have hd2 : HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹)
        (-(-(2 * (1 - z) ^ 1)) / ((1 - z) ^ 2) ^ 2) z :=
      hpow.inv (pow_ne_zero 2 h1z)
    rw [hev.deriv_eq, hd2.deriv, (hasDerivAt_halfPlaneConvexMap hz).deriv]
    have hid : 1 + z * (-(-(2 * (1 - z) ^ 1)) / ((1 - z) ^ 2) ^ 2) / ((1 - z) ^ 2)⁻¹ =
        (1 + z) / (1 - z) := by
      field_simp [h1z]
      ring
    rw [hid]
    have hre : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
      have h := ozakiDominant_re_eq (lam := 1 / 2) hz
      rw [ozakiDominant_apply] at h
      have hid2 : (1 + 2 * ((1 / 2 : ℝ) : ℂ) * z) / (1 - z) = (1 + z) / (1 - z) := by
        push_cast; ring
      rw [hid2] at h
      rw [h]
      ring
    rw [hre]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr h1z))

/-- For every `1 / 2 ≤ lam ≤ 1`, `halfPlaneConvexMap` belongs to `IsOzakiCloseToConvex lam`. -/
theorem isOzakiCloseToConvex_halfPlaneConvexMap {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam)
    (hhi : lam ≤ 1) : IsOzakiCloseToConvex lam halfPlaneConvexMap :=
  isOzakiCloseToConvex_of_isConvexAnalytic hlo hhi isConvexAnalytic_halfPlaneConvexMap

/-- Pointwise pre-Schwarzian derivative of `halfPlaneConvexMap`:
`Complex.preSchwarzian halfPlaneConvexMap z = 2 / (1 - z)`. -/
theorem preSchwarzian_halfPlaneConvexMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian halfPlaneConvexMap z = 2 / (1 - z) := by
  have hev : deriv halfPlaneConvexMap =ᶠ[𝓝 z] fun w ↦ ((1 - w) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_halfPlaneConvexMap hw).deriv
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-(2 * (1 - z) ^ 1)) z := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    exact (hd1.pow 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹)
      (-(-(2 * (1 - z) ^ 1)) / ((1 - z) ^ 2) ^ 2) z :=
    hpow.inv (pow_ne_zero 2 h1z)
  rw [Complex.preSchwarzian_apply, hev.deriv_eq, hd2.deriv,
    (hasDerivAt_halfPlaneConvexMap hz).deriv]
  field_simp [h1z]

/-- `halfPlaneConvexMap` has pre-Schwarzian norm equal to `4`. -/
theorem preSchwarzianNorm_halfPlaneConvexMap :
    Complex.preSchwarzianNorm halfPlaneConvexMap = 4 := by
  have hbound : Complex.IsPreSchwarzianBoundedBy halfPlaneConvexMap 4 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hrev : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) z
    have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    rw [preSchwarzian_halfPlaneConvexMap hz, norm_div, Complex.norm_ofNat]
    calc (1 - ‖z‖ ^ 2) * (2 / ‖1 - z‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 / (1 - ‖z‖)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hpos1 hrev)
            (by nlinarith [norm_nonneg z])
      _ = 2 * (1 + ‖z‖) := by
          have hid : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
          rw [hid]
          field_simp [hpos1.ne']
      _ ≤ 4 := by linarith
  refine le_antisymm hbound.preSchwarzianNorm_le ?_
  have hbdd := hbound.hasFinitePreSchwarzianNorm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_leε : δ ≤ ε / 2 := min_le_left _ _
  set r : ℝ := 1 - δ
  have hr_nonneg : 0 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    exact hr_lt1
  have hmem :
      (1 - ‖(r : ℂ)‖ ^ 2) * ‖Complex.preSchwarzian halfPlaneConvexMap (r : ℂ)‖ ≤
        Complex.preSchwarzianNorm halfPlaneConvexMap := by
    rw [Complex.preSchwarzianNorm_def]
    exact le_csSup hbdd ⟨(r : ℂ), hz, rfl⟩
  have hval :
      (1 - ‖(r : ℂ)‖ ^ 2) * ‖Complex.preSchwarzian halfPlaneConvexMap (r : ℂ)‖ = 2 * (1 + r) := by
    rw [preSchwarzian_halfPlaneConvexMap hz]
    have hnormr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hden : ‖1 - (r : ℂ)‖ = 1 - r := by
      have : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg h1mr.le]
    rw [hnormr, norm_div, Complex.norm_ofNat, hden]
    have hid : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [hid]
    field_simp [h1mr.ne']
  rw [hval] at hmem
  linarith

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the `1 + 2 * lam`
pre-Schwarzian norm bound: `halfPlaneConvexMap` lies in `IsOzakiCloseToConvex lam` for all
`1 / 2 ≤ lam ≤ 1`, yet `1 + 2 * lam < Complex.preSchwarzianNorm halfPlaneConvexMap`. -/
theorem not_preSchwarzianNorm_le_of_isOzakiCloseToConvex_halfPlaneConvexMap
    {lam : ℝ} (hhi : lam ≤ 1) :
    1 + 2 * lam < Complex.preSchwarzianNorm halfPlaneConvexMap := by
  rw [preSchwarzianNorm_halfPlaneConvexMap]
  linarith

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the radial convex
pre-Schwarzian estimate `(1 - ‖z‖ ^ 2) * ‖P_f(z)‖ ≤ 2 * ‖z‖`: at `z = 0`, `halfPlaneConvexMap`
satisfies `(1 - ‖0‖ ^ 2) * ‖preSchwarzian halfPlaneConvexMap 0‖ = 2 > 0`. -/
theorem not_one_sub_norm_sq_mul_norm_preSchwarzian_le_two_mul_norm_halfPlaneConvexMap :
    2 * ‖(0 : ℂ)‖ <
      (1 - ‖(0 : ℂ)‖ ^ 2) * ‖Complex.preSchwarzian halfPlaneConvexMap 0‖ := by
  rw [preSchwarzian_halfPlaneConvexMap (mem_ball_self one_pos)]
  norm_num

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the `(1 - ‖z‖ ^ 2)`
derivative distortion upper bound on `IsOzakiCloseToConvex lam` across `1 / 2 ≤ lam ≤ 1`: at
`z = 1 / 2`, `halfPlaneConvexMap` has `‖deriv halfPlaneConvexMap (1 / 2)‖ = 4`. -/
theorem halfPlaneConvexMap_violates_deriv_upper_bound {lam : ℝ} (hhi : lam ≤ 1) :
    (1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ (-((1 + 2 * lam) / 2)) <
      ‖deriv halfPlaneConvexMap (1 / 2)‖ := by
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hderiv : ‖deriv halfPlaneConvexMap (1 / 2)‖ = 4 := by
    rw [(hasDerivAt_halfPlaneConvexMap hz).deriv]
    norm_num
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hderiv, hnorm]
  have hexp : -(3 / 2 : ℝ) ≤ -((1 + 2 * lam) / 2) := by linarith
  have hle : (1 - (1 / 2 : ℝ) ^ 2) ^ (-((1 + 2 * lam) / 2)) ≤ (3 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hbase : 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
    rw [hbase]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  have hlt : (3 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) < 4 := by
    rw [Real.rpow_neg (by norm_num),
      inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
    have hsq : ((4 : ℝ)⁻¹ ^ (2 : ℕ)) < ((3 / 4 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg (by norm_num) _) hsq
  exact hle.trans_lt hlt

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the `(1 + ‖z‖ ^ 2)`
derivative distortion lower bound on `IsOzakiCloseToConvex lam` across `1 / 2 ≤ lam ≤ 1`: at
`z = -1 / 2`, `halfPlaneConvexMap` has `‖deriv halfPlaneConvexMap (-1 / 2)‖ = 4 / 9`. -/
theorem halfPlaneConvexMap_violates_deriv_lower_bound {lam : ℝ} (hhi : lam ≤ 1) :
    ‖deriv halfPlaneConvexMap (-1 / 2)‖ <
      (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
  have hz : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hderiv : ‖deriv halfPlaneConvexMap (-1 / 2)‖ = 4 / 9 := by
    rw [(hasDerivAt_halfPlaneConvexMap hz).deriv]
    norm_num
  have hnorm : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hderiv, hnorm]
  have hexp : -(3 / 2 : ℝ) ≤ -((1 + 2 * lam) / 2) := by linarith
  have hle : (5 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 + (1 / 2 : ℝ) ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
    have hbase : 1 + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
    rw [hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hlt : (4 / 9 : ℝ) < (5 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num),
      lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
    have hsq : ((5 / 4 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < ((4 / 9 : ℝ)⁻¹ ^ (2 : ℕ)) := by
      rw [← Real.rpow_natCast ((5 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  exact hlt.trans_le hle

/-- `halfPlaneConvexMap` satisfies `deriv (deriv halfPlaneConvexMap) 0 = 2 ≠ 0`. -/
theorem deriv_deriv_halfPlaneConvexMap_zero :
    deriv (deriv halfPlaneConvexMap) 0 = 2 := by
  have hp := preSchwarzian_halfPlaneConvexMap (mem_ball_self one_pos)
  rw [Complex.preSchwarzian_apply, (hasDerivAt_halfPlaneConvexMap (mem_ball_self one_pos)).deriv]
    at hp
  simpa using hp

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the `(1 - ξ ^ 2)`
integral growth upper bound on `IsOzakiCloseToConvex lam` across `1 / 2 ≤ lam ≤ 1`: at `z = 1 / 2`,
`halfPlaneConvexMap` gives `‖halfPlaneConvexMap (1 / 2)‖ = 1`, whereas
`∫ ξ in (0 : ℝ)..(1 / 2), (1 - ξ ^ 2) ^ (-((1 + 2 * lam) / 2)) < 1`. -/
theorem halfPlaneConvexMap_violates_growth_upper_bound {lam : ℝ} (hhi : lam ≤ 1) :
    (∫ ξ in (0 : ℝ)..‖(1 / 2 : ℂ)‖, (1 - ξ ^ 2) ^ (-((1 + 2 * lam) / 2))) <
      ‖halfPlaneConvexMap (1 / 2)‖ := by
  have hval : ‖halfPlaneConvexMap (1 / 2)‖ = 1 := by
    rw [halfPlaneConvexMap_apply]
    norm_num
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hval, hnorm]
  have ha_le : (1 + 2 * lam) / 2 ≤ 3 / 2 := by linarith
  have hmono :
      (∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 - ξ ^ 2) ^ (-((1 + 2 * lam) / 2))) ≤
        ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 - ξ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have h1 := continuousOn_one_sub_sq_rpow ((1 + 2 * lam) / 2) (r := 1 / 2)
      (by norm_num) (by norm_num)
    have h2 := continuousOn_one_sub_sq_rpow (3 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
    refine intervalIntegral.integral_mono_on (by norm_num)
      (h1.intervalIntegrable_of_Icc (by norm_num))
      (h2.intervalIntegrable_of_Icc (by norm_num)) fun ξ hξ ↦ ?_
    have hbase_pos : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hbase_le : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le (by linarith)
  have heval :
      (∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 - ξ ^ 2) ^ (-(3 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    let G : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
    have hG : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt G ((1 - x ^ 2) ^ (-(3 / 2 : ℝ))) x := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_sub 1
      have hd_rpow := hd1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
      have hd := (hasDerivAt_id x).mul hd_rpow
      refine hd.congr_deriv ?_
      have hmul : (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 - x ^ 2) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := by
        calc (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
            = (1 - x ^ 2) ^ (1 + -(3 / 2 : ℝ)) := by norm_num
          _ = (1 - x ^ 2) ^ (1 : ℝ) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add hpos 1 _
          _ = (1 - x ^ 2) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      have hid_exp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hid_exp]
      dsimp [id]
      calc 1 * (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) +
            x * (-(2 * x ^ 1) * -(1 / 2 : ℝ) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)))
          = (1 - x ^ 2) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) +
              x ^ 2 * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [hmul]; ring
        _ = (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (-(3 / 2 : ℝ))) volume 0 (1 / 2) :=
      (continuousOn_one_sub_sq_rpow (3 / 2) (r := 1 / 2)
        (by norm_num) (by norm_num)).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    simpa [G] using hftc
  have hlt1 : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 4 by norm_num, Real.rpow_neg (by norm_num)]
    have hp : 0 < (3 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← div_eq_mul_inv, div_lt_one hp]
    have hsq : ((1 / 2 : ℝ) ^ (2 : ℕ)) < ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg (by norm_num) _) hsq
  exact (hmono.trans_eq heval).trans_lt hlt1

/-- Counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from the `(1 + ξ ^ 2)`
integral growth lower bound on `IsOzakiCloseToConvex lam` across `1 / 2 ≤ lam ≤ 1`: at
`z = -1 / 2`, `halfPlaneConvexMap` gives `‖halfPlaneConvexMap (-1 / 2)‖ = 1 / 3`, whereas
`1 / 3 < ∫ ξ in (0 : ℝ)..(1 / 2), (1 + ξ ^ 2) ^ (-((1 + 2 * lam) / 2))`. -/
theorem halfPlaneConvexMap_violates_growth_lower_bound {lam : ℝ} (hhi : lam ≤ 1) :
    ‖halfPlaneConvexMap (-1 / 2)‖ <
      ∫ ξ in (0 : ℝ)..‖(-1 / 2 : ℂ)‖, (1 + ξ ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
  have hval : ‖halfPlaneConvexMap (-1 / 2)‖ = 1 / 3 := by
    rw [halfPlaneConvexMap_apply]
    norm_num
  have hnorm : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hval, hnorm]
  have ha_le : (1 + 2 * lam) / 2 ≤ 3 / 2 := by linarith
  have hmono :
      (∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ))) ≤
        ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 + ξ ^ 2) ^ (-((1 + 2 * lam) / 2)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuousOn_one_add_sq_rpow (3 / 2) (1 / 2)).intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_one_add_sq_rpow ((1 + 2 * lam) / 2) (1 / 2)).intervalIntegrable_of_Icc
        (by norm_num))
      fun ξ hξ ↦ ?_
    have hbase_ge : 1 ≤ 1 + ξ ^ 2 := by linarith [sq_nonneg ξ]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge (by linarith)
  have heval :
      (∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    let G : ℝ → ℝ := fun x ↦ x * (1 + x ^ 2) ^ (-(1 / 2 : ℝ))
    have hG : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt G ((1 + x ^ 2) ^ (-(3 / 2 : ℝ))) x := by
      intro x _
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x ^ 1) x :=
        (hasDerivAt_pow 2 x).const_add 1
      have hd_rpow := hd1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
      have hd := (hasDerivAt_id x).mul hd_rpow
      refine hd.congr_deriv ?_
      have hmul : (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 + x ^ 2) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by
        calc (1 + x ^ 2) ^ (-(1 / 2 : ℝ))
            = (1 + x ^ 2) ^ (1 + -(3 / 2 : ℝ)) := by norm_num
          _ = (1 + x ^ 2) ^ (1 : ℝ) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_add hpos 1 _
          _ = (1 + x ^ 2) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      have hid_exp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hid_exp]
      dsimp [id]
      calc 1 * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) +
            x * (2 * x ^ 1 * -(1 / 2 : ℝ) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)))
          = (1 + x ^ 2) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) -
              x ^ 2 * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [hmul]; ring
        _ = (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 2 : ℝ))) volume 0 (1 / 2) :=
      (continuousOn_one_add_sq_rpow (3 / 2) (1 / 2)).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    simpa [G] using hftc
  have hlt1 : (1 / 3 : ℝ) < (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 + (1 / 2 : ℝ) ^ 2 : ℝ) = 5 / 4 by norm_num, Real.rpow_neg (by norm_num)]
    have hp : 0 < (5 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← div_eq_mul_inv, lt_div_iff₀ hp]
    have hsq : ((5 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((5 / 4 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt32 : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  exact hlt1.trans_le (heval.symm.trans_le hmono)

end ExtremalAndCounterexamples

end Papers.arxiv_2412_18284

