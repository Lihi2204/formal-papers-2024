module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import PaperLib.Geometry.Convex.InnerParallel.LambdaLens

import PaperLib.Geometry.SpaceForm.RadialCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Touching-Arc Ratio Calculus, Four-Big-Angles Dichotomy, and Planar Radial Profile

Analytic estimates for the touching-arc ratio $H_r(\phi)$, explicit stability constants
$C(r), D(r), \tilde{C}(r), \tilde{D}(r)$, integral-kernel monotonicity and convexity on
$[0, \pi / 2]$, small- and big-angle deficit estimates, the four-big-angles theorem, planar unit
circle integration, and uniform $1$-Lipschitz bounds for `SpaceForm.radialLen 0 1 r`, verified
under standard Lean axioms.

## Source correspondence

- `Stability_Lambda_convex_final.tex`: Section 4.2
  (`\label{SSec:UnderAss}`, lines 756–896: `\label{Eq:Bound}`, `\label{Eq:Sum}`,
  `\label{Eq:Alternative}`, `\label{Eq:Side1}`, `\label{Eq:Side2}`, `\label{Eq:BS1}`,
  `\label{Eq:BS2}`, the four-big-angles cardinality proof, and radial sector calculus).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

/-! ### 1. Touching-Arc Ratio and Explicit Stability Constants -/

/-- Ratio $H_r(\phi)$ of the length of a unit-circle arc touching $\overline{B}(o, r)$ and
subtended by central angle $\phi$ to the length $r \phi$ of its radial projection on
$\partial B(o, r)$, extended continuously by $H_r(0) = 1$. -/
def touchingArcRatio (r φ : ℝ) : ℝ :=
  if φ = 0 then 1 else 1 / r - Real.arcsin ((1 - r) * Real.sin φ) / (r * φ)

/-- Definitional expansion of `touchingArcRatio`. -/
theorem touchingArcRatio_def (r φ : ℝ) :
    touchingArcRatio r φ =
      if φ = 0 then 1 else 1 / r - Real.arcsin ((1 - r) * Real.sin φ) / (r * φ) := by rfl

/-- Value of `touchingArcRatio` at $\phi = 0$. -/
@[simp, grind =]
theorem touchingArcRatio_zero (r : ℝ) : touchingArcRatio r 0 = 1 := by simp [touchingArcRatio]

/-- Formula for `touchingArcRatio` away from $\phi = 0$. -/
theorem touchingArcRatio_of_ne_zero (r : ℝ) {φ : ℝ} (hφ : φ ≠ 0) :
    touchingArcRatio r φ = 1 / r - Real.arcsin ((1 - r) * Real.sin φ) / (r * φ) := by
  simp [touchingArcRatio, hφ]

/-- Evaluation of `touchingArcRatio r (Real.pi / 2)` in terms of `Real.arccos (1 - r)`. -/
theorem touchingArcRatio_pi_div_two {r : ℝ} (hr : r ≠ 0) :
    touchingArcRatio r (Real.pi / 2) = 2 * Real.arccos (1 - r) / (Real.pi * r) := by
  rw [touchingArcRatio_of_ne_zero r (by positivity), Real.sin_pi_div_two, mul_one,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [hr, Real.pi_ne_zero]

/-- Explicit small-angle gap constant $C(r)$ for the touching-arc ratio. -/
def sideConstC (r : ℝ) : ℝ :=
  (Real.pi / 2) * (r / (3 * Real.arcsin ((1 - r) / 2) - Real.arcsin (1 - r)))

/-- Definitional expansion of `sideConstC`. -/
theorem sideConstC_def (r : ℝ) :
    sideConstC r =
      (Real.pi / 2) * (r / (3 * Real.arcsin ((1 - r) / 2) - Real.arcsin (1 - r))) := by rfl

/-- Explicit secant-slope constant $D(r)$ for the touching-arc ratio. -/
def sideConstD (r : ℝ) : ℝ :=
  Real.pi ^ 2 * r / (2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)))

/-- Definitional expansion of `sideConstD`. -/
theorem sideConstD_def (r : ℝ) :
    sideConstD r = Real.pi ^ 2 * r / (2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r))) := by rfl

/-- Rescaled small-angle stability constant $\tilde{C}(r) = 4 \arccos(1 - r) C(r) / r$. -/
def tildeConstC (r : ℝ) : ℝ :=
  2 * Real.pi * Real.arccos (1 - r) / (3 * Real.arcsin ((1 - r) / 2) - Real.arcsin (1 - r))

/-- Definitional expansion of `tildeConstC`. -/
theorem tildeConstC_def (r : ℝ) :
    tildeConstC r =
      2 * Real.pi * Real.arccos (1 - r) /
        (3 * Real.arcsin ((1 - r) / 2) - Real.arcsin (1 - r)) := by rfl

/-- Algebraic relation $\tilde{C}(r) = 4 \arccos(1 - r) C(r) / r$. -/
theorem tildeConstC_eq_mul_sideConstC {r : ℝ} (hr : r ≠ 0) :
    tildeConstC r = 4 * Real.arccos (1 - r) * (sideConstC r / r) := by
  rw [tildeConstC_def, sideConstC_def]; field_simp [hr]; ring

/-- Rescaled big-angle stability constant $\tilde{D}(r) = 24 \arccos(1 - r) D(r) / (\pi r)$. -/
def tildeConstD (r : ℝ) : ℝ :=
  12 * Real.pi * Real.arccos (1 - r) / (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r))

/-- Definitional expansion of `tildeConstD`. -/
theorem tildeConstD_def (r : ℝ) :
    tildeConstD r =
      12 * Real.pi * Real.arccos (1 - r) / (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)) := by rfl

/-- Algebraic relation $\tilde{D}(r) = 24 \arccos(1 - r) D(r) / (\pi r)$. -/
theorem tildeConstD_eq_mul_sideConstD {r : ℝ} (hr : r ≠ 0) :
    tildeConstD r = sideConstD r * (24 * Real.arccos (1 - r) / (Real.pi * r)) := by
  rw [tildeConstD_def, sideConstD_def]; field_simp [hr, Real.pi_ne_zero]; ring

/-! ### 2. Integral-Kernel Monotonicity, Convexity, and Constant Bounds -/

/-- Smooth angular kernel $k_r(\theta)$ whose average over $[0, \phi]$ equals $H_r(\phi)$. -/
def touchingKernel (r θ : ℝ) : ℝ :=
  (1 / r) * (1 - (1 - r) * Real.cos θ / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2))

/-- Definitional expansion of `touchingKernel`. -/
theorem touchingKernel_def (r θ : ℝ) :
    touchingKernel r θ =
      (1 / r) * (1 - (1 - r) * Real.cos θ / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2)) := by
  rfl

/-- Positivity of the radicand $1 - (1 - r)^2 \sin^2 \theta$ for $r \in (0, 1)$. -/
theorem rad_touchingKernel_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (θ : ℝ) :
    0 < 1 - (1 - r) ^ 2 * Real.sin θ ^ 2 := by
  have hsq : (1 - r) ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]

/-- Continuity of $\theta \mapsto k_r(\theta)$ for $r \in (0, 1)$. -/
theorem continuous_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Continuous (touchingKernel r) := by
  unfold touchingKernel
  exact continuous_const.mul (continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop)
    fun θ ↦ (Real.sqrt_pos.mpr (rad_touchingKernel_pos hr θ)).ne'))

/-- Fundamental theorem of calculus evaluation of $\int_0^\phi k_r(\theta)\,d\theta$. -/
theorem integral_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..φ, touchingKernel r θ =
      (φ - Real.arcsin ((1 - r) * Real.sin φ)) / r := by
  have ha0 : 0 ≤ 1 - r := (sub_pos.mpr hr.2).le
  let F : ℝ → ℝ := fun θ ↦ (θ - Real.arcsin ((1 - r) * Real.sin θ)) / r
  have hderiv : ∀ θ : ℝ, HasDerivAt F (touchingKernel r θ) θ := fun θ ↦ by
    have habs : |(1 - r) * Real.sin θ| < 1 := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact (mul_le_of_le_one_right ha0 (Real.abs_sin_le_one θ)).trans_lt (by linarith [hr.1])
    have hlt := abs_lt.mp habs
    have hd_asin := (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp θ
      ((Real.hasDerivAt_sin θ).const_mul (1 - r))
    refine (((hasDerivAt_id θ).sub hd_asin).div_const r).congr_deriv ?_
    unfold touchingKernel
    rw [show 1 - ((1 - r) * Real.sin θ) ^ 2 = 1 - (1 - r) ^ 2 * Real.sin θ ^ 2 by ring]
    field_simp [hr.1.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    ((continuous_touchingKernel hr).intervalIntegrable 0 φ)]
  simp [F]

/-- Arc-length integral identity $\int_0^\phi r k_r(\theta)\,d\theta = r \phi H_r(\phi)$. -/
theorem integral_mul_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..φ, r * touchingKernel r θ = r * φ * touchingArcRatio r φ := by
  rw [intervalIntegral.integral_const_mul, integral_touchingKernel hr φ]
  by_cases hφ : φ = 0
  · subst hφ; simp
  · rw [touchingArcRatio_of_ne_zero r hφ]; field_simp [hr.1.ne', hφ]

private lemma touchingArcRatio_eq_integral_kernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (φ : ℝ) :
    touchingArcRatio r φ = ∫ t in (0 : ℝ)..1, touchingKernel r (t * φ) := by
  by_cases hφ : φ = 0
  · subst hφ
    have hk0 : touchingKernel r 0 = 1 := by unfold touchingKernel; simp; field_simp [hr.1.ne']
    simp [hk0]
  · rw [intervalIntegral.integral_comp_mul_right (touchingKernel r) hφ, zero_mul, one_mul,
      smul_eq_mul, integral_touchingKernel hr φ, touchingArcRatio_of_ne_zero r hφ]
    field_simp [hr.1.ne', hφ]

private lemma hasDerivAt_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (θ : ℝ) :
    HasDerivAt (touchingKernel r)
      (((1 - r) * (1 - (1 - r) ^ 2) / r) *
        (Real.sin θ / ((1 - (1 - r) ^ 2 * Real.sin θ ^ 2) *
          Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2)))) θ := by
  let u : ℝ → ℝ := fun x ↦ 1 - (1 - r) ^ 2 * Real.sin x ^ 2
  have hu_pos : 0 < u θ := rad_touchingKernel_pos hr θ
  have hrt_pos : 0 < Real.sqrt (u θ) := Real.sqrt_pos.mpr hu_pos
  have hdu : HasDerivAt u (-(2 * (1 - r) ^ 2 * Real.sin θ * Real.cos θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub
      (((Real.hasDerivAt_sin θ).pow 2).const_mul ((1 - r) ^ 2))).congr_deriv (by ring)
  have hdrt : HasDerivAt (fun x ↦ Real.sqrt (u x))
      (-((1 - r) ^ 2 * Real.sin θ * Real.cos θ) / Real.sqrt (u θ)) θ :=
    ((Real.hasDerivAt_sqrt hu_pos.ne').comp θ hdu).congr_deriv (by field_simp [hrt_pos.ne'])
  have hdnum : HasDerivAt (fun x ↦ (1 - r) * Real.cos x) (-((1 - r) * Real.sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (1 - r)).congr_deriv (by ring)
  refine (((hasDerivAt_const θ (1 : ℝ)).sub (hdnum.div hdrt hrt_pos.ne')).const_mul
    (1 / r)).congr_deriv ?_
  rw [Real.sq_sqrt hu_pos.le]; dsimp only [u] at hu_pos hrt_pos ⊢
  field_simp [hr.1.ne', hu_pos.ne', hrt_pos.ne']; rw [Real.sq_sqrt hu_pos.le]
  linear_combination -((1 - r) ^ 3 * Real.sin θ * Real.sin_sq_add_cos_sq θ)

private lemma strictMonoOn_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    StrictMonoOn (touchingKernel r) (Set.Icc 0 (Real.pi / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuous_touchingKernel hr).continuousOn fun θ hθ ↦ by
      rw [interior_Icc] at hθ; rw [(hasDerivAt_touchingKernel hr θ).deriv]
      have hr0 : 0 < r := hr.1
      have ha : 0 < 1 - r := sub_pos.mpr hr.2
      have hb : 0 < 1 - (1 - r) ^ 2 := by nlinarith [hr.1]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hu := rad_touchingKernel_pos hr θ
      positivity

private lemma convexOn_touchingKernel {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ConvexOn ℝ (Set.Icc 0 (Real.pi / 2)) (touchingKernel r) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 (Real.pi / 2))
    (continuous_touchingKernel hr).continuousOn
    (fun θ _ ↦ (hasDerivAt_touchingKernel hr θ).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]; intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [(hasDerivAt_touchingKernel hr θ₁).deriv, (hasDerivAt_touchingKernel hr θ₂).deriv]
  have hr0 : 0 < r := hr.1
  have ha : 0 < 1 - r := sub_pos.mpr hr.2
  have hb : 0 < 1 - (1 - r) ^ 2 := by nlinarith [hr.1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsin1 := Real.sin_pos_of_pos_of_lt_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₁.1, Real.pi_pos])
    hθ₂.2.le hle
  have hu2 := rad_touchingKernel_pos hr θ₂
  have hu_le : 1 - (1 - r) ^ 2 * Real.sin θ₂ ^ 2 ≤ 1 - (1 - r) ^ 2 * Real.sin θ₁ ^ 2 := by
    nlinarith [pow_le_pow_left₀ hsin1.le hsin_le 2, sq_pos_of_pos ha]
  exact div_le_div₀ (hsin1.trans_le hsin_le).le hsin_le (mul_pos hu2 (Real.sqrt_pos.mpr hu2))
    (mul_le_mul hu_le (Real.sqrt_le_sqrt hu_le) (Real.sqrt_nonneg _) (hu2.le.trans hu_le))

private lemma continuous_touchingKernel_mul {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (φ : ℝ) :
    Continuous (fun t : ℝ ↦ touchingKernel r (t * φ)) :=
  (continuous_touchingKernel hr).comp (continuous_id.mul continuous_const)

/-- Strict monotonicity of $H_r(\phi)$ on $[0, \pi / 2]$ for $r \in (0, 1)$. -/
theorem strictMonoOn_touchingArcRatio {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    StrictMonoOn (touchingArcRatio r) (Set.Icc 0 (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rw [touchingArcRatio_eq_integral_kernel hr φ₁, touchingArcRatio_eq_integral_kernel hr φ₂,
    ← sub_pos, ← intervalIntegral.integral_sub
      ((continuous_touchingKernel_mul hr φ₂).intervalIntegrable 0 1)
      ((continuous_touchingKernel_mul hr φ₁).intervalIntegrable 0 1)]
  have hsm := strictMonoOn_touchingKernel hr
  exact intervalIntegral.integral_pos zero_lt_one
    ((continuous_touchingKernel_mul hr φ₂).sub (continuous_touchingKernel_mul hr φ₁)).continuousOn
    (fun t ht ↦ sub_nonneg.mpr <| hsm.monotoneOn
      ⟨mul_nonneg ht.1.le hφ₁.1, (mul_le_of_le_one_left hφ₁.1 ht.2).trans hφ₁.2⟩
      ⟨mul_nonneg ht.1.le hφ₂.1, (mul_le_of_le_one_left hφ₂.1 ht.2).trans hφ₂.2⟩
      (mul_le_mul_of_nonneg_left hlt.le ht.1.le))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, sub_pos.mpr <| hsm
      ⟨by linarith [hφ₁.1], by linarith [hφ₁.1, hφ₁.2]⟩
      ⟨by linarith [hφ₂.1], by linarith [hφ₂.1, hφ₂.2]⟩ (by linarith)⟩

/-- Convexity of $H_r(\phi)$ on $[0, \pi / 2]$ for $r \in (0, 1)$. -/
theorem convexOn_touchingArcRatio {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ConvexOn ℝ (Set.Icc 0 (Real.pi / 2)) (touchingArcRatio r) := by
  refine ⟨convex_Icc 0 (Real.pi / 2), fun φ₁ hφ₁ φ₂ hφ₂ u v hu hv huv ↦ ?_⟩
  rw [touchingArcRatio_eq_integral_kernel hr, touchingArcRatio_eq_integral_kernel hr φ₁,
    touchingArcRatio_eq_integral_kernel hr φ₂]; simp only [smul_eq_mul]
  have hi1 := ((continuous_touchingKernel_mul hr φ₁).const_mul u).intervalIntegrable
    (μ := volume) 0 1
  have hi2 := ((continuous_touchingKernel_mul hr φ₂).const_mul v).intervalIntegrable
    (μ := volume) 0 1
  rw [← intervalIntegral.integral_const_mul u, ← intervalIntegral.integral_const_mul v,
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_touchingKernel_mul hr (u * φ₁ + v * φ₂)).intervalIntegrable 0 1)
    (hi1.add hi2) fun t ht ↦ ?_
  rw [show t * (u * φ₁ + v * φ₂) = u * (t * φ₁) + v * (t * φ₂) by ring]
  exact (convexOn_touchingKernel hr).2
    ⟨mul_nonneg ht.1 hφ₁.1, (mul_le_of_le_one_left hφ₁.1 ht.2).trans hφ₁.2⟩
    ⟨mul_nonneg ht.1 hφ₂.1, (mul_le_of_le_one_left hφ₂.1 ht.2).trans hφ₂.2⟩ hu hv huv

/-- Upper bound $H_r(\phi) \le H_r(\pi / 2)$ on $[0, \pi / 2]$ for $r \in (0, 1)$. -/
theorem touchingArcRatio_le_pi_div_two {r φ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    touchingArcRatio r φ ≤ touchingArcRatio r (Real.pi / 2) :=
  (strictMonoOn_touchingArcRatio hr).monotoneOn hφ ⟨by positivity, le_rfl⟩ hφ.2

private lemma three_arcsin_half_sub_arcsin_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < 3 * Real.arcsin (x / 2) - Real.arcsin x := by
  have hr : 1 - x ∈ Set.Ioo 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hlt := strictMonoOn_touchingArcRatio hr ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, le_rfl⟩ (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 2)
  rw [touchingArcRatio_of_ne_zero (1 - x) (by positivity),
    touchingArcRatio_of_ne_zero (1 - x) (by positivity), Real.sin_pi_div_six,
    Real.sin_pi_div_two, mul_one, show 1 - (1 - x) = x by ring,
    show x * (1 / 2) = x / 2 by ring] at hlt
  have hmul := mul_pos (mul_pos hr.1 (half_pos Real.pi_pos)) (by linarith :
    0 < Real.arcsin (x / 2) / ((1 - x) * (Real.pi / 6)) -
      Real.arcsin x / ((1 - x) * (Real.pi / 2)))
  rwa [show (1 - x) * (Real.pi / 2) * (Real.arcsin (x / 2) / ((1 - x) * (Real.pi / 6)) -
      Real.arcsin x / ((1 - x) * (Real.pi / 2))) = 3 * Real.arcsin (x / 2) - Real.arcsin x by
    field_simp [hr.1.ne', Real.pi_ne_zero]; ring] at hmul

private lemma pi_mul_sub_two_arcsin_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < Real.pi * x - 2 * Real.arcsin x := by
  have hr : 1 - x ∈ Set.Ioo 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hlt := strictMonoOn_touchingArcRatio hr ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
    (half_pos Real.pi_pos)
  rw [touchingArcRatio_zero, touchingArcRatio_of_ne_zero (1 - x) (by positivity),
    Real.sin_pi_div_two, mul_one, show 1 - (1 - x) = x by ring] at hlt
  have hmul := mul_pos (mul_pos hr.1 Real.pi_pos) (sub_pos.mpr hlt)
  rwa [show (1 - x) * Real.pi * (1 / (1 - x) - Real.arcsin x / ((1 - x) * (Real.pi / 2)) - 1) =
      Real.pi * x - 2 * Real.arcsin x by field_simp [hr.1.ne', Real.pi_ne_zero]; ring] at hmul

/-- Positivity of $C(r)$ for $r \in (0, 1)$. -/
theorem sideConstC_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 0 < sideConstC r := by
  rw [sideConstC_def]
  exact mul_pos (half_pos Real.pi_pos) (div_pos hr.1
    (three_arcsin_half_sub_arcsin_pos ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩))

/-- Positivity of $D(r)$ for $r \in (0, 1)$. -/
theorem sideConstD_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 0 < sideConstD r := by
  rw [sideConstD_def]
  have hden := pi_mul_sub_two_arcsin_pos (x := 1 - r) ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
  exact div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hr.1) (by positivity)

/-- Small-angle lower bound $H_r(\pi / 2) - H_r(\phi) \ge 1 / C(r)$ for $\phi \in [0, \pi / 6]$. -/
theorem touchingArcRatio_gap_ge_inv_sideConstC {r φ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 6)) :
    1 / sideConstC r ≤ touchingArcRatio r (Real.pi / 2) - touchingArcRatio r φ := by
  have hle := (strictMonoOn_touchingArcRatio hr).monotoneOn
    ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hφ.2
  have hden := (three_arcsin_half_sub_arcsin_pos (x := 1 - r)
    ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩).ne'
  have heq : touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (Real.pi / 6) =
      1 / sideConstC r := by
    rw [touchingArcRatio_of_ne_zero r (by positivity),
      touchingArcRatio_of_ne_zero r (by positivity), Real.sin_pi_div_two, Real.sin_pi_div_six,
      mul_one, show (1 - r) * (1 / 2) = (1 - r) / 2 by ring, sideConstC_def]
    field_simp [hr.1.ne', Real.pi_ne_zero, hden]; ring
  linarith

/-- Secant upper bound on $H_r(\phi)$ over $[0, \pi / 2]$ by convexity. -/
theorem touchingArcRatio_le_secant {r φ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    touchingArcRatio r φ ≤
      2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)) / (Real.pi ^ 2 * r) * φ + 1 := by
  set t : ℝ := φ / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg hφ.1 (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hφ.2
  have hcomb : (1 - t) * 0 + t * (Real.pi / 2) = φ := by
    dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
  have hconv := (convexOn_touchingArcRatio hr).2 ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb, touchingArcRatio_zero] at hconv
  refine hconv.trans_eq ?_
  rw [touchingArcRatio_of_ne_zero r (by positivity), Real.sin_pi_div_two, mul_one]
  dsimp only [t]; field_simp [hr.1.ne', Real.pi_ne_zero]; ring

/-- Big-angle gap bound $\pi / 2 - \phi \le (H_r(\pi / 2) - H_r(\phi)) \cdot D(r)$ on
$[0, \pi / 2]$. -/
theorem pi_div_two_sub_le_mul_sideConstD {r φ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.pi / 2 - φ ≤
      (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r φ) * sideConstD r := by
  have hsec := touchingArcRatio_le_secant hr hφ
  have hpi2 : touchingArcRatio r (Real.pi / 2) =
      2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)) / (Real.pi ^ 2 * r) * (Real.pi / 2) +
        1 := by
    rw [touchingArcRatio_of_ne_zero r (by positivity), Real.sin_pi_div_two, mul_one]
    field_simp [hr.1.ne', Real.pi_ne_zero]; ring
  have hinv : 2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)) / (Real.pi ^ 2 * r) *
      sideConstD r = 1 := by
    have hden := (pi_mul_sub_two_arcsin_pos (x := 1 - r)
      ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩).ne'
    rw [sideConstD_def]; field_simp [hr.1.ne', Real.pi_ne_zero, hden]
  have hmul := mul_le_mul_of_nonneg_right (by linarith :
    2 * (Real.pi * (1 - r) - 2 * Real.arcsin (1 - r)) / (Real.pi ^ 2 * r) * (Real.pi / 2 - φ) ≤
      touchingArcRatio r (Real.pi / 2) - touchingArcRatio r φ) (sideConstD_pos hr).le
  rwa [mul_right_comm, hinv, one_mul] at hmul

private lemma nonneg_of_end_zero_deriv_zero_second_anti {b : ℝ} (_hb : 0 < b)
    {f f' f'' w : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf0 : f 0 = 0) (hfb : f b = 0) (hf'0 : f' 0 = 0)
    (hf_deriv : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ico 0 b, HasDerivAt f' (f'' x) x)
    (hw_pos : ∀ x ∈ Set.Ioo 0 b, 0 < w x)
    (hanti : AntitoneOn (fun x ↦ w x * f'' x) (Set.Ioo 0 b)) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  intro x₀ hx₀
  rcases hx₀.1.eq_or_lt with rfl | hx0_pos; · simp [hf0]
  rcases hx₀.2.eq_or_lt with rfl | hx0_lt; · simp [hfb]
  by_contra hlt; push Not at hlt
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope f f' hx0_pos
    (hf_cont.mono (Set.Icc_subset_Icc le_rfl hx0_lt.le))
    (fun x hx ↦ hf_deriv x ⟨hx.1, hx.2.trans hx0_lt⟩)
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope f f' hx0_lt
    (hf_cont.mono (Set.Icc_subset_Icc hx0_pos.le le_rfl))
    (fun x hx ↦ hf_deriv x ⟨hx0_pos.trans hx.1, hx.2⟩)
  have hfc₁ : f' c₁ < 0 := by
    rw [hc₁_eq, hf0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hlt hx0_pos
  have hfc₂ : 0 < f' c₂ := by
    rw [hc₂_eq, hfb, zero_sub]; exact div_pos (neg_pos.mpr hlt) (sub_pos.mpr hx0_lt)
  have hf'_cont : ContinuousOn f' (Set.Icc 0 c₂) := fun x hx ↦
    (hf'_deriv x ⟨hx.1, hx.2.trans_lt hc₂.2⟩).continuousAt.continuousWithinAt
  have hc₁_lt_b : c₁ < b := hc₁.2.trans (hc₂.1.trans hc₂.2)
  obtain ⟨d₁, hd₁, hd₁_eq⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁.1
    (hf'_cont.mono (Set.Icc_subset_Icc le_rfl (hc₁.2.trans hc₂.1).le))
    (fun x hx ↦ hf'_deriv x ⟨hx.1.le, hx.2.trans hc₁_lt_b⟩)
  obtain ⟨d₂, hd₂, hd₂_eq⟩ := exists_hasDerivAt_eq_slope f' f'' (hc₁.2.trans hc₂.1)
    (hf'_cont.mono (Set.Icc_subset_Icc hc₁.1.le le_rfl))
    (fun x hx ↦ hf'_deriv x ⟨(hc₁.1.trans hx.1).le, hx.2.trans hc₂.2⟩)
  have hfd₁ : f'' d₁ < 0 := by
    rw [hd₁_eq, hf'0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hfc₁ hc₁.1
  have hfd₂ : 0 < f'' d₂ := by
    rw [hd₂_eq]; exact div_pos (by linarith) (sub_pos.mpr (hc₁.2.trans hc₂.1))
  have hd₁_mem : d₁ ∈ Set.Ioo 0 b := ⟨hd₁.1, hd₁.2.trans hc₁_lt_b⟩
  have hd₂_mem : d₂ ∈ Set.Ioo 0 b := ⟨hc₁.1.trans hd₂.1, hd₂.2.trans hc₂.2⟩
  linarith [mul_neg_of_pos_of_neg (hw_pos d₁ hd₁_mem) hfd₁,
    mul_pos (hw_pos d₂ hd₂_mem) hfd₂, hanti hd₁_mem hd₂_mem (hd₁.2.trans hd₂.1).le]

/-- Explicit upper bound $\tilde{C}(r) \le 2\pi^2 / \sqrt{\varepsilon'}$ for
$r \in (0, 1 - \sqrt{\varepsilon'}]$. -/
theorem tildeConstC_le {r ε' : ℝ} (hε' : 0 < ε') (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε')) :
    tildeConstC r ≤ 2 * Real.pi ^ 2 / Real.sqrt ε' := by
  set x := 1 - r
  have hrt_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε'
  have hx_ge : Real.sqrt ε' ≤ x := by dsimp only [x]; linarith [hr.2]
  have hx : x ∈ Set.Ioo 0 1 := ⟨hrt_pos.trans_le hx_ge, by dsimp only [x]; linarith [hr.1]⟩
  suffices hmul : x * tildeConstC (1 - x) ≤ 2 * Real.pi ^ 2 by
    have h1 : tildeConstC (1 - x) ≤ 2 * Real.pi ^ 2 / x := (le_div_iff₀ hx.1).mpr (by linarith)
    rw [show 1 - x = r by dsimp only [x]; ring] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hrt_pos hx_ge)
  let f : ℝ → ℝ := fun t ↦
    3 * Real.pi * Real.arcsin (t / 2) - (Real.pi - t) * Real.arcsin t - (Real.pi / 2) * t
  let f' : ℝ → ℝ := fun t ↦
    (3 * Real.pi / 2) / Real.sqrt (1 - t ^ 2 / 4) + Real.arcsin t -
      (Real.pi - t) / Real.sqrt (1 - t ^ 2) - Real.pi / 2
  let f'' : ℝ → ℝ := fun t ↦
    (3 * Real.pi * t / 8) / ((1 - t ^ 2 / 4) * Real.sqrt (1 - t ^ 2 / 4)) +
      (2 - t ^ 2 - Real.pi * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
  let w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)
  have hasin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hf_deriv : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hd1 := ((Real.hasDerivAt_arcsin (x := t / 2) (by linarith [ht.1])
      (by linarith [ht.2])).comp t ((hasDerivAt_id t).div_const 2)).const_mul (3 * Real.pi)
    have hd2 := ((hasDerivAt_id t).const_sub Real.pi).mul
      (Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1]) ht.2.ne)
    refine ((hd1.sub hd2).sub ((hasDerivAt_id t).const_mul (Real.pi / 2))).congr_deriv ?_
    dsimp only [f', Function.comp_apply, id_eq]
    rw [show 1 - (t / 2) ^ 2 = 1 - t ^ 2 / 4 by ring]
    have hrt1 := (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2 / 4)).ne'
    have hrt2 := (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2)).ne'
    field_simp [hrt1, hrt2]; ring
  have hf'_deriv : ∀ t ∈ Set.Ico 0 1, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have hu1_pos : 0 < 1 - t ^ 2 / 4 := by nlinarith [ht.1, ht.2]
    have hu2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hrt1 : 0 < Real.sqrt (1 - t ^ 2 / 4) := Real.sqrt_pos.mpr hu1_pos
    have hrt2 : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hu2_pos
    have hdu1 : HasDerivAt (fun s ↦ 1 - s ^ 2 / 4) (-(t / 2)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 4)).congr_deriv (by ring)
    have hdu2 : HasDerivAt (fun s ↦ 1 - s ^ 2) (-(2 * t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd1 := (hasDerivAt_const t (3 * Real.pi / 2)).div
      ((Real.hasDerivAt_sqrt hu1_pos.ne').comp t hdu1) hrt1.ne'
    have hd3 := ((hasDerivAt_id t).const_sub Real.pi).div
      ((Real.hasDerivAt_sqrt hu2_pos.ne').comp t hdu2) hrt2.ne'
    refine (((hd1.add (Real.hasDerivAt_arcsin (by linarith [ht.1]) ht.2.ne)).sub hd3).sub
      (hasDerivAt_const t (Real.pi / 2))).congr_deriv ?_
    dsimp only [f'', Function.comp_apply, id_eq]
    rw [Real.sq_sqrt hu1_pos.le, Real.sq_sqrt hu2_pos.le]
    field_simp [hu1_pos.ne', hu2_pos.ne', hrt1.ne', hrt2.ne']
    rw [Real.sq_sqrt hu2_pos.le]; ring
  have hanti : AntitoneOn (fun t ↦ w t * f'' t) (Set.Ioo 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hform : ∀ t ∈ Set.Ioo 0 1, w t * f'' t = 2 - t ^ 2 - Real.pi * t *
        (1 - (3 / 8) * ((1 - t ^ 2) / (1 - t ^ 2 / 4)) *
          Real.sqrt ((1 - t ^ 2) / (1 - t ^ 2 / 4))) := fun t ht ↦ by
      have hu1 : 0 < 1 - t ^ 2 / 4 := by nlinarith [ht.1, ht.2]
      have hu2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp only [w, f'']; rw [Real.sqrt_div hu2.le]
      field_simp [hu1.ne', hu2.ne', (Real.sqrt_pos.mpr hu1).ne', (Real.sqrt_pos.mpr hu2).ne']; ring
    dsimp only; rw [hform t₁ ht₁, hform t₂ ht₂]
    set q₁ := (1 - t₁ ^ 2) / (1 - t₁ ^ 2 / 4)
    set q₂ := (1 - t₂ ^ 2) / (1 - t₂ ^ 2 / 4)
    have hq₂_pos : 0 < q₂ := div_pos (by nlinarith [ht₂.1, ht₂.2]) (by nlinarith [ht₂.1, ht₂.2])
    have hq₁_le_one : q₁ ≤ 1 := (div_le_one (by nlinarith [ht₁.1, ht₁.2])).mpr (by nlinarith)
    have hsq_le : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ ht₁.1.le hle 2
    have hq_le : q₂ ≤ q₁ := by
      rw [div_le_div_iff₀ (by nlinarith [ht₂.1, ht₂.2]) (by nlinarith [ht₁.1, ht₁.2])]; nlinarith
    have hqrt_le : q₂ * Real.sqrt q₂ ≤ q₁ * Real.sqrt q₁ :=
      mul_le_mul hq_le (Real.sqrt_le_sqrt hq_le) (Real.sqrt_nonneg _) (hq₂_pos.le.trans hq_le)
    have hqrt_one : q₁ * Real.sqrt q₁ ≤ 1 :=
      (mul_le_mul hq₁_le_one (Real.sqrt_le_sqrt hq₁_le_one) (Real.sqrt_nonneg _) zero_le_one).trans
        (by simp)
    have hbr_pos : 0 ≤ 1 - (3 / 8) * q₁ * Real.sqrt q₁ := by linarith
    have ht₂0 : 0 < t₂ := ht₂.1
    have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
      (by linarith : 1 - (3 / 8) * q₁ * Real.sqrt q₁ ≤ 1 - (3 / 8) * q₂ * Real.sqrt q₂)
      hbr_pos (by positivity)
    linarith
  have hfx_nn : 0 ≤ f x := nonneg_of_end_zero_deriv_zero_second_anti zero_lt_one
    (by dsimp only [f]; fun_prop) (by simp [f])
    (by dsimp only [f]; rw [hasin_half, Real.arcsin_one]; ring) (by dsimp only [f']; simp; ring)
    hf_deriv hf'_deriv
    (fun t ht ↦ mul_pos (by nlinarith [ht.1, ht.2]) (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])))
    hanti x ⟨hx.1.le, hx.2.le⟩
  rw [tildeConstC_def, show 1 - (1 - x) = x by ring, mul_div_assoc',
    div_le_iff₀ (three_arcsin_half_sub_arcsin_pos hx), Real.arccos_eq_pi_div_two_sub_arcsin]
  dsimp only [f] at hfx_nn; nlinarith [Real.pi_pos, hfx_nn]

/-- Explicit upper bound $\tilde{D}(r) \le \frac{6\pi^2}{\pi - 2} / \sqrt{\varepsilon'}$ for
$r \in (0, 1 - \sqrt{\varepsilon'}]$. -/
theorem tildeConstD_le {r ε' : ℝ} (hε' : 0 < ε') (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε')) :
    tildeConstD r ≤ (6 * Real.pi ^ 2 / (Real.pi - 2)) / Real.sqrt ε' := by
  set x := 1 - r
  have hrt_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε'
  have hx_ge : Real.sqrt ε' ≤ x := by dsimp only [x]; linarith [hr.2]
  have hx : x ∈ Set.Ioo 0 1 := ⟨hrt_pos.trans_le hx_ge, by dsimp only [x]; linarith [hr.1]⟩
  have hpi2 : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  suffices hmul : x * tildeConstD (1 - x) ≤ 6 * Real.pi ^ 2 / (Real.pi - 2) by
    have h1 : tildeConstD (1 - x) ≤ (6 * Real.pi ^ 2 / (Real.pi - 2)) / x :=
      (le_div_iff₀ hx.1).mpr (by linarith)
    rw [show 1 - x = r by dsimp only [x]; ring] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hrt_pos hx_ge)
  let g : ℝ → ℝ := fun θ ↦ ((Real.pi - 2) * θ + Real.pi) * Real.sin θ - Real.pi * θ
  let g' : ℝ → ℝ := fun θ ↦
    (Real.pi - 2) * Real.sin θ + ((Real.pi - 2) * θ + Real.pi) * Real.cos θ - Real.pi
  let g'' : ℝ → ℝ := fun θ ↦
    2 * (Real.pi - 2) * Real.cos θ - ((Real.pi - 2) * θ + Real.pi) * Real.sin θ
  let w : ℝ → ℝ := fun θ ↦ 1 / Real.cos θ
  have hg_deriv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt g (g' θ) θ := fun θ _ ↦
    (((((hasDerivAt_id θ).const_mul (Real.pi - 2)).add (hasDerivAt_const θ Real.pi)).mul
      (Real.hasDerivAt_sin θ)).sub ((hasDerivAt_id θ).const_mul Real.pi)).congr_deriv
      (by dsimp only [g', id_eq, Pi.add_apply]; ring)
  have hg'_deriv : ∀ θ ∈ Set.Ico 0 (Real.pi / 2), HasDerivAt g' (g'' θ) θ := fun θ _ ↦
    ((((Real.hasDerivAt_sin θ).const_mul (Real.pi - 2)).add
      ((((hasDerivAt_id θ).const_mul (Real.pi - 2)).add (hasDerivAt_const θ Real.pi)).mul
        (Real.hasDerivAt_cos θ))).sub (hasDerivAt_const θ Real.pi)).congr_deriv
      (by dsimp only [g'', id_eq, Pi.add_apply]; ring)
  have hanti : AntitoneOn (fun θ ↦ w θ * g'' θ) (Set.Ioo 0 (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hform : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), w θ * g'' θ =
        2 * (Real.pi - 2) - ((Real.pi - 2) * θ + Real.pi) * Real.tan θ := fun θ hθ ↦ by
      have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
      dsimp only [w, g'']; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
    dsimp only; rw [hform θ₁ hθ₁, hform θ₂ hθ₂]
    have htan1 := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₁.1 hθ₁.2
    have htan_le := Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ hle
    have hmul_le := mul_le_mul (by nlinarith : (Real.pi - 2) * θ₁ + Real.pi ≤
        (Real.pi - 2) * θ₂ + Real.pi) htan_le htan1.le (by nlinarith [hθ₂.1, Real.pi_pos])
    linarith
  set θ := Real.arcsin x
  have hθ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arcsin_pos.mpr hx.1, Real.arcsin_lt_pi_div_two.mpr hx.2⟩
  have hgx_nn : 0 ≤ g θ := nonneg_of_end_zero_deriv_zero_second_anti (half_pos Real.pi_pos)
    (by dsimp only [g]; fun_prop) (by simp [g])
    (by dsimp only [g]; rw [Real.sin_pi_div_two]; ring) (by dsimp only [g']; simp)
    hg_deriv hg'_deriv (fun t ht ↦ one_div_pos.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩))
    hanti θ ⟨hθ_mem.1.le, hθ_mem.2.le⟩
  rw [tildeConstD_def, show 1 - (1 - x) = x by ring, mul_div_assoc',
    div_le_div_iff₀ (pi_mul_sub_two_arcsin_pos hx) hpi2, Real.arccos_eq_pi_div_two_sub_arcsin]
  dsimp only [g, θ] at hgx_nn
  rw [Real.sin_arcsin (by linarith [hx.1]) hx.2.le] at hgx_nn
  nlinarith [Real.pi_pos, hgx_nn]

/-! ### 3. Finite-Sum Angle Dichotomy and the Four-Big-Angles Theorem -/

/-- Small-angle sum bound $\sum_{\phi_i \le \pi / 6} \phi_i \le 2\pi^2 \sqrt{\varepsilon'}$ and
individual small-angle bound under the touching-arc deficit inequality. -/
theorem sum_small_angles_le {N : ℕ} {φ : Fin N → ℝ} {r ε' : ℝ}
    (hε' : 0 < ε') (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε'))
    (hφ : ∀ i, φ i ∈ Set.Ioc 0 (Real.pi / 2))
    (hdeficit : ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 4 * Real.arccos (1 - r) / r) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ φ i ≤ Real.pi / 6), φ i ≤
      2 * Real.pi ^ 2 * Real.sqrt ε' ∧
      ∀ i, φ i ≤ Real.pi / 6 → φ i ≤ 2 * Real.pi ^ 2 * Real.sqrt ε' := by
  have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr.1, by linarith [hr.2, Real.sqrt_pos.mpr hε']⟩
  have hC_pos := sideConstC_pos hr_oo
  set S := Finset.univ.filter (fun i : Fin N ↦ φ i ≤ Real.pi / 6)
  have hnn : ∀ i : Fin N,
      0 ≤ φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) := fun i ↦
    mul_nonneg (hφ i).1.le (sub_nonneg.mpr
      (touchingArcRatio_le_pi_div_two hr_oo ⟨(hφ i).1.le, (hφ i).2⟩))
  have hsum_ge : (∑ i ∈ S, φ i) * (1 / sideConstC r) ≤
      ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (touchingArcRatio_gap_ge_inv_sideConstC hr_oo ⟨(hφ i).1.le, (Finset.mem_filter.mp hi).2⟩)
      (hφ i).1.le).trans (Finset.sum_le_univ_sum_of_nonneg hnn)
  have hsum_tilde : ∑ i ∈ S, φ i ≤ ε' * tildeConstC r := by
    have hmul := mul_le_mul_of_nonneg_right (hsum_ge.trans hdeficit) hC_pos.le
    rw [mul_assoc, one_div_mul_cancel hC_pos.ne', mul_one] at hmul
    exact hmul.trans_eq (by rw [tildeConstC_eq_mul_sideConstC hr_oo.1.ne']; ring)
  have hsum_main : ∑ i ∈ S, φ i ≤ 2 * Real.pi ^ 2 * Real.sqrt ε' := by
    refine (hsum_tilde.trans (mul_le_mul_of_nonneg_left (tildeConstC_le hε' hr) hε'.le)).trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr hε').ne']; rw [Real.sq_sqrt hε'.le]
  exact ⟨hsum_main, fun i hi ↦ (Finset.single_le_sum (fun j _ ↦ (hφ j).1.le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).trans hsum_main⟩

/-- Big-angle deficit sum bound and individual big-angle lower bound
$\phi_i \ge \pi / 2 - \frac{6\pi^2}{\pi - 2} \sqrt{\varepsilon'}$. -/
theorem big_angle_ge {N : ℕ} {φ : Fin N → ℝ} {r ε' : ℝ}
    (hε' : 0 < ε') (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε'))
    (hφ : ∀ i, φ i ∈ Set.Ioc 0 (Real.pi / 2))
    (hdeficit : ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 4 * Real.arccos (1 - r) / r) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ Real.pi / 6 ≤ φ i),
        (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 24 * Real.arccos (1 - r) / (Real.pi * r) ∧
      ∀ i, Real.pi / 6 ≤ φ i →
        Real.pi / 2 - (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' ≤ φ i := by
  have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr.1, by linarith [hr.2, Real.sqrt_pos.mpr hε']⟩
  set B := Finset.univ.filter (fun i : Fin N ↦ Real.pi / 6 ≤ φ i)
  have hgap_nn : ∀ i : Fin N, 0 ≤ touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i) :=
    fun i ↦ sub_nonneg.mpr (touchingArcRatio_le_pi_div_two hr_oo ⟨(hφ i).1.le, (hφ i).2⟩)
  have hsum_ge : (Real.pi / 6) *
      (∑ i ∈ B, (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i))) ≤
      ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (hgap_nn i)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hφ i).1.le (hgap_nn i))
  have hsum_big : ∑ i ∈ B, (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 24 * Real.arccos (1 - r) / (Real.pi * r) := by
    have hmul := mul_le_mul_of_nonneg_left (hsum_ge.trans hdeficit)
      (by positivity : 0 ≤ 6 / Real.pi)
    rwa [show (6 / Real.pi) * ((Real.pi / 6) *
        ∑ i ∈ B, (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i))) =
        ∑ i ∈ B, (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) by
          field_simp [Real.pi_ne_zero],
      show (6 / Real.pi) * (ε' * 4 * Real.arccos (1 - r) / r) =
        ε' * 24 * Real.arccos (1 - r) / (Real.pi * r) by
          field_simp [Real.pi_ne_zero, hr_oo.1.ne']; ring] at hmul
  refine ⟨hsum_big, fun i hi ↦ ?_⟩
  have hgap_i := (Finset.single_le_sum (fun j _ ↦ hgap_nn j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).trans hsum_big
  have hsub := (pi_div_two_sub_le_mul_sideConstD hr_oo ⟨(hφ i).1.le, (hφ i).2⟩).trans
    (mul_le_mul_of_nonneg_right hgap_i (sideConstD_pos hr_oo).le)
  rw [show (ε' * 24 * Real.arccos (1 - r) / (Real.pi * r)) * sideConstD r =
    ε' * tildeConstD r by rw [tildeConstD_eq_mul_sideConstD hr_oo.1.ne']; ring] at hsub
  have hle_D : Real.pi / 2 - φ i ≤ (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' := by
    refine (hsub.trans (mul_le_mul_of_nonneg_left (tildeConstD_le hε' hr) hε'.le)).trans_eq ?_
    have hpi2 : Real.pi - 2 ≠ 0 := (by linarith [Real.pi_gt_three] : 0 < Real.pi - 2).ne'
    field_simp [(Real.sqrt_pos.mpr hε').ne', hpi2]; rw [Real.sq_sqrt hε'.le]
  linarith

/-- Angle small-or-big dichotomy: with $\tilde{T} = \frac{6\pi^2}{\pi - 2} > 1$, each angle
satisfies either $\phi_i \le \tilde{T}\sqrt{\varepsilon'}$ or
$\phi_i \ge \pi / 2 - \tilde{T}\sqrt{\varepsilon'}$. -/
theorem angle_small_or_big {N : ℕ} {φ : Fin N → ℝ} {r ε' : ℝ}
    (hε' : 0 < ε') (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε'))
    (hφ : ∀ i, φ i ∈ Set.Ioc 0 (Real.pi / 2))
    (hdeficit : ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 4 * Real.arccos (1 - r) / r) (i : Fin N) :
    φ i ≤ (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' ∨
      Real.pi / 2 - (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' ≤ φ i := by
  rcases le_or_gt (φ i) (Real.pi / 6) with hsm | hbg
  · left
    have hpi_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
    have h2 : 2 * Real.pi ^ 2 ≤ 6 * Real.pi ^ 2 / (Real.pi - 2) := by
      rw [le_div_iff₀ hpi_pos]; nlinarith [Real.pi_lt_four, sq_pos_of_pos Real.pi_pos]
    exact ((sum_small_angles_le hε' hr hφ hdeficit).2 i hsm).trans
      (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  · exact Or.inr ((big_angle_ge hε' hr hφ hdeficit).2 i hbg.le)

/-- **Four-Big-Angles Theorem**: for $\varepsilon' \in (0, (\pi - 2)^2 / (10000 \pi^4)]$, any
tuple of angles $\phi_i \in (0, \pi / 2]$ summing to $2\pi$ and satisfying the touching-arc
deficit bound has exactly four angles exceeding $\pi / 6$. -/
theorem card_big_angles_eq_four {N : ℕ} {φ : Fin N → ℝ} {r ε' : ℝ}
    (hε' : ε' ∈ Set.Ioc 0 ((Real.pi - 2) ^ 2 / (10000 * Real.pi ^ 4)))
    (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε'))
    (hφ : ∀ i, φ i ∈ Set.Ioc 0 (Real.pi / 2))
    (hsum : ∑ i, φ i = 2 * Real.pi)
    (hdeficit : ∑ i, φ i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ i)) ≤
      ε' * 4 * Real.arccos (1 - r) / r) :
    (Finset.univ.filter (fun i : Fin N ↦ Real.pi / 6 < φ i)).card = 4 := by
  set S := Finset.univ.filter (fun i : Fin N ↦ φ i ≤ Real.pi / 6)
  set B := Finset.univ.filter (fun i : Fin N ↦ Real.pi / 6 < φ i)
  have hdisj : Disjoint S B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  have hunion : S ∪ B = Finset.univ := by
    ext i; simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_or_gt (φ i) (Real.pi / 6)
  have hsplit : ∑ i ∈ S, φ i + ∑ i ∈ B, φ i = 2 * Real.pi := by
    rw [← Finset.sum_union hdisj, hunion, hsum]
  have hpi_pos : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hrt_le : Real.sqrt ε' ≤ (Real.pi - 2) / (100 * Real.pi ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.pi - 2) / (100 * Real.pi ^ 2)),
      show ((Real.pi - 2) / (100 * Real.pi ^ 2)) ^ 2 =
        (Real.pi - 2) ^ 2 / (10000 * Real.pi ^ 4) by ring]
    exact Real.sqrt_le_sqrt hε'.2
  have hbig_err : (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' ≤ 6 / 100 :=
    (mul_le_mul_of_nonneg_left hrt_le (by positivity)).trans_eq
      (by field_simp [hpi_pos.ne', Real.pi_ne_zero])
  have hle_const : 2 * Real.pi ^ 2 ≤ 6 * Real.pi ^ 2 / (Real.pi - 2) := by
    rw [le_div_iff₀ hpi_pos]; nlinarith [Real.pi_lt_four, sq_pos_of_pos Real.pi_pos]
  have hS_le : ∑ i ∈ S, φ i ≤ 6 / 100 :=
    (sum_small_angles_le hε'.1 hr hφ hdeficit).1.trans
      ((mul_le_mul_of_nonneg_right hle_const (Real.sqrt_nonneg _)).trans hbig_err)
  have hB_hi : ∑ i ∈ B, φ i ≤ (B.card : ℝ) * (Real.pi / 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i _ ↦ (hφ i).2
  have hB_lo : (B.card : ℝ) * (Real.pi / 2 - 6 / 100) ≤ ∑ i ∈ B, φ i := by
    have hbig := (big_angle_ge hε'.1 hr hφ hdeficit).2
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦
      (by linarith [hbig_err] : Real.pi / 2 - 6 / 100 ≤
        Real.pi / 2 - (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε').trans
        (hbig i (Finset.mem_filter.mp hi).2.le)
  have hS_nn : 0 ≤ ∑ i ∈ S, φ i := Finset.sum_nonneg fun i _ ↦ (hφ i).1.le
  have hgt3 := Real.pi_gt_three
  have hge4 : 4 ≤ B.card := by
    by_contra hlt4
    have : (B.card : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hlt4)
    nlinarith
  have hle4 : B.card ≤ 4 := by
    by_contra hgt4
    have : (5 : ℝ) ≤ B.card := by exact_mod_cast not_le.mp hgt4
    nlinarith
  omega

/-! ### 4. Planar Unit Circle Parametrization and Uniform $1$-Lipschitz Radial Profile -/

section PlanarRadialProfile

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Unit circle parametrization $\alpha \mapsto (\cos \alpha, \sin \alpha)$ in
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def planarUnitVec (α : ℝ) : S₁ :=
  ⟨Real.cos α • EuclideanSpace.single 0 (1 : ℝ) + Real.sin α • EuclideanSpace.single 1 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]⟩

/-- Definitional expansion of `planarUnitVec` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarUnitVec_def (α : ℝ) :
    (planarUnitVec α : E₂) =
      Real.cos α • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin α • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- First coordinate of `planarUnitVec α`. -/
@[simp, grind =]
theorem planarUnitVec_apply_zero (α : ℝ) : (planarUnitVec α : E₂) 0 = Real.cos α := by
  simp [planarUnitVec_def]

/-- Second coordinate of `planarUnitVec α`. -/
@[simp, grind =]
theorem planarUnitVec_apply_one (α : ℝ) : (planarUnitVec α : E₂) 1 = Real.sin α := by
  simp [planarUnitVec_def]

/-- Continuity of `planarUnitVec`. -/
theorem continuous_planarUnitVec : Continuous planarUnitVec := by
  unfold planarUnitVec; fun_prop

/-- $2\pi$-periodicity of `planarUnitVec`. -/
theorem planarUnitVec_add_two_pi (α : ℝ) :
    planarUnitVec (α + 2 * Real.pi) = planarUnitVec α := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Antipodal $\pi$-shift identity for `planarUnitVec`. -/
theorem planarUnitVec_add_pi (α : ℝ) : planarUnitVec (α + Real.pi) = -planarUnitVec α := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Inner product of two unit circle vectors in terms of angle difference. -/
theorem inner_planarUnitVec (α β : ℝ) :
    ⟪(planarUnitVec α : E₂), (planarUnitVec β : E₂)⟫ = Real.cos (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]; simp [mul_comm]

/-- Spherical distance between `planarUnitVec α` and `planarUnitVec β` when
$|\alpha - \beta| \le \pi$. -/
theorem sphericalDist_planarUnitVec {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    Metric.sphericalDist (planarUnitVec α) (planarUnitVec β) = |α - β| := by
  rw [Metric.sphericalDist_def, inner_planarUnitVec, ← Real.cos_abs (α - β),
    Real.arccos_cos (abs_nonneg _) h]

/-- Global $1$-Lipschitz bound on spherical distance along `planarUnitVec`. -/
theorem sphericalDist_planarUnitVec_le (α β : ℝ) :
    Metric.sphericalDist (planarUnitVec α) (planarUnitVec β) ≤ |α - β| := by
  rcases le_or_gt |α - β| Real.pi with h | h
  · exact (sphericalDist_planarUnitVec h).le
  · exact (Metric.sphericalDist_le_pi _ _).trans h.le

/-- Triangle-inequality $1$-Lipschitz bound for `Metric.antipodalDist`. -/
theorem abs_antipodalDist_sub_le (e ω₁ ω₂ : S₁) :
    |Metric.antipodalDist e ω₁ - Metric.antipodalDist e ω₂| ≤ Metric.sphericalDist ω₁ ω₂ := by
  have hle : ∀ a b : S₁,
      Metric.antipodalDist e a ≤ Metric.sphericalDist a b + Metric.antipodalDist e b :=
    fun a b ↦ by
      rw [Metric.antipodalDist_eq_min, Metric.antipodalDist_eq_min, ← min_add_add_left]
      exact min_le_min (Metric.sphericalDist_triangle a b e)
        (Metric.sphericalDist_triangle a b (-e))
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle ω₁ ω₂], by linarith [hle ω₂ ω₁, Metric.sphericalDist_comm ω₁ ω₂]⟩

private lemma norm_planarUnitVec_sub_le (α β : ℝ) :
    ‖(planarUnitVec α : E₂) - (planarUnitVec β : E₂)‖ ≤ |α - β| := by
  have hsq : ‖(planarUnitVec α : E₂) - (planarUnitVec β : E₂)‖ ^ 2 ≤ |α - β| ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_planarUnitVec]
    have hcos : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      conv_lhs => rw [show α - β = 2 * ((α - β) / 2) by ring, Real.cos_two_mul, Real.cos_sq']
      ring
    have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hsin
    have hsin2 := pow_le_pow_left₀ (by positivity)
      (by linarith : 2 * |Real.sin ((α - β) / 2)| ≤ |α - β|) 2
    rw [mul_pow, sq_abs] at hsin2; linarith
  exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2

private lemma coord_sq_sum_of_sphere (u : S₁) : ((u : E₂) 0) ^ 2 + ((u : E₂) 1) ^ 2 = 1 := by
  have h2 : ‖(u : E₂)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

/-- Principal polar angle $\theta(u) \in [0, 2\pi)$ of a unit vector $u \in \mathbb{S}^1$. -/
def angleOf (u : S₁) : ℝ :=
  if 0 ≤ (u : E₂) 1 then Real.arccos ((u : E₂) 0) else 2 * Real.pi - Real.arccos ((u : E₂) 0)

/-- Definitional expansion of `angleOf`. -/
theorem angleOf_def (u : S₁) :
    angleOf u =
      if 0 ≤ (u : E₂) 1 then Real.arccos ((u : E₂) 0)
      else 2 * Real.pi - Real.arccos ((u : E₂) 0) := by rfl

/-- Range `angleOf u ∈ [0, 2π)`. -/
theorem angleOf_mem_Ico (u : S₁) : angleOf u ∈ Set.Ico 0 (2 * Real.pi) := by
  have hsq := coord_sq_sum_of_sphere u
  unfold angleOf; split_ifs with h1
  · exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · push Not at h1
    have hpos := Real.arccos_pos.mpr (by nlinarith [sq_pos_of_neg h1] : (u : E₂) 0 < 1)
    exact ⟨by linarith [Real.arccos_le_pi ((u : E₂) 0)], by linarith⟩

/-- Right-inverse identity `planarUnitVec (angleOf u) = u`. -/
@[simp, grind =]
theorem planarUnitVec_angleOf (u : S₁) : planarUnitVec (angleOf u) = u := by
  have hsq := coord_sq_sum_of_sphere u
  have h0 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr
    (by nlinarith [sq_nonneg ((u : E₂) 1)] : (u : E₂) 0 * (u : E₂) 0 ≤ 1))
  have h1_abs : Real.sqrt (1 - ((u : E₂) 0) ^ 2) = |(u : E₂) 1| := by
    rw [show 1 - ((u : E₂) 0) ^ 2 = ((u : E₂) 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  apply Subtype.ext; ext i; unfold angleOf; split_ifs with h1
  · fin_cases i
    · simp [Real.cos_arccos h0.1 h0.2]
    · simp [Real.sin_arccos, h1_abs, abs_of_nonneg h1]
  · push Not at h1
    fin_cases i
    · rw [sub_eq_neg_add]; simp [Real.cos_add_two_pi, Real.cos_arccos h0.1 h0.2]
    · rw [sub_eq_neg_add]
      simp [Real.sin_add_two_pi, Real.sin_arccos, h1_abs, abs_of_neg h1]

/-- Injectivity of `angleOf`. -/
theorem angleOf_injective : Function.Injective angleOf := fun u v huv ↦ by
  rw [← planarUnitVec_angleOf u, ← planarUnitVec_angleOf v, huv]

private lemma integral_toSphere_planarUnitVec_zero {f : S₁ → ℝ} (hf : Continuous f) :
    ∫ ω : S₁, f ω ∂(volume : Measure E₂).toSphere =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (planarUnitVec α) := by
  let e₁ : S₁ := planarUnitVec 0
  have he₁_0 : (e₁ : E₂) 0 = 1 := by simp [e₁]
  have he₁_1 : (e₁ : E₂) 1 = 0 := by simp [e₁]
  let W := (ℝ ∙ (e₁ : E₂))ᗮ
  let e₂_W : W := ⟨EuclideanSpace.single 1 (1 : ℝ),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [he₁_0, he₁_1]⟩
  let θp : Metric.sphere (0 : W) 1 := ⟨e₂_W, by
    rw [mem_sphere_zero_iff_norm]; change ‖(e₂_W : E₂)‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [e₂_W]⟩
  have hθ_dich : ∀ θ : Metric.sphere (0 : W) 1, θ = θp ∨ θ = -θp := fun θ ↦ by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp θ.1.2
    rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
    have horth0 : (θ.1 : E₂) 0 = 0 := by simpa [he₁_0, he₁_1] using horth
    have hnorm : ‖(θ.1 : E₂)‖ ^ 2 = 1 := by
      change ‖(θ : W)‖ ^ 2 = 1; rw [norm_eq_of_mem_sphere θ, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hnorm
    have hnorm1 : (θ.1 : E₂) 1 = 1 ∨ (θ.1 : E₂) 1 = -1 := by
      simpa [Real.norm_eq_abs, sq_abs, horth0] using hnorm
    rcases hnorm1 with h1 | h1
    · left; apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i <;> simp [θp, e₂_W, horth0, h1]
    · right; apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i <;> simp [θp, e₂_W, horth0, h1]
  have hθ_ne : θp ≠ -θp := fun h ↦ by
    have h1 := congr_arg (fun q : Metric.sphere (0 : W) 1 ↦ (q.1 : E₂) 1) h
    simp [θp, e₂_W] at h1; norm_num at h1
  let σW := (volume : Measure W).toSphere
  have huniv_W : (Set.univ : Set (Metric.sphere (0 : W) 1)) = {θp, -θp} := by
    ext θ; simp [hθ_dich θ]
  have hfin_W : Finite (Metric.sphere (0 : W) 1) :=
    Set.finite_univ_iff.mp (huniv_W ▸ (Set.finite_singleton _).insert _)
  have hdisc_W : DiscreteTopology (Metric.sphere (0 : W) 1) := Finite.instDiscreteTopology
  have hmeas_eq : σW {-θp} = σW {θp} := by
    let negW : W ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.neg ℝ
    have hmap := LinearIsometryEquiv.map_toSphere negW (volume : Measure W)
    rw [negW.measurePreserving.map_eq] at hmap
    let negS : Metric.sphere (0 : W) 1 → Metric.sphere (0 : W) 1 :=
      Subtype.map negW fun x hx ↦ by simpa using hx
    have hnegS : ∀ θ, negS θ = -θ := fun _ ↦ by apply Subtype.ext; rfl
    have hpre : negS ⁻¹' ({-θp} : Set (Metric.sphere (0 : W) 1)) = {θp} := by
      ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, hnegS, neg_inj]
    calc σW {-θp} = (Measure.map negS σW) {-θp} := by dsimp only [σW]; rw [hmap]
      _ = σW (negS ⁻¹' {-θp}) :=
          Measure.map_apply (continuous_neg.measurable.subtype_map _) (measurableSet_singleton _)
      _ = σW {θp} := by rw [hpre]
  have hσW_one : σW.real {θp} = 1 ∧ σW.real {-θp} = 1 := by
    have hd : 2 ≤ Module.finrank ℝ E₂ := by rw [finrank_euclideanSpace_fin]
    have hvol1 := Metric.integral_toSphere_eq_integral_polar hd e₁ (f := fun _ ↦ (1 : ℝ))
      (integrable_const 1)
    have hlhs : ∫ _ω : S₁, (1 : ℝ) ∂(volume : Measure E₂).toSphere = 2 * Real.pi := by
      have hant := Metric.integral_antipodalDist_eq hd e₁ (monotoneOn_const (c := (1 : ℝ)))
      have hs0 : TauCeti.roundSphereVolume 0 = 2 := by
        rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_zero, zero_add,
          Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
        exact mul_div_cancel_right₀ 2 (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      rw [finrank_euclideanSpace_fin, show 2 - 2 = 0 from rfl, hs0] at hant
      simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hant
      exact hant.trans (by ring)
    have hrhs : (∫ _θ : Metric.sphere (0 : W) 1,
        ∫ t in Set.Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (Module.finrank ℝ E₂ - 2) • (1 : ℝ) ∂volume ∂σW) =
        σW.real Set.univ * Real.pi := by
      rw [finrank_euclideanSpace_fin, show 2 - 2 = 0 from rfl]
      simp only [pow_zero, smul_eq_mul, mul_one, integral_const]; simp_rw [Measure.real]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hlhs, hrhs] at hvol1
    have huniv2 : σW.real Set.univ = 2 := by nlinarith [Real.pi_pos]
    have htop : σW Set.univ ≠ ⊤ := fun h ↦ by simp [Measure.real, h] at huniv2
    have hadd : σW.real Set.univ = σW.real {θp} + σW.real {-θp} := by
      rw [huniv_W, Set.insert_eq, Measure.real,
        measure_union (Set.disjoint_singleton.mpr hθ_ne) (measurableSet_singleton _),
        ENNReal.toReal_add (ne_top_of_le_ne_top htop (measure_mono (Set.subset_univ _)))
          (ne_top_of_le_ne_top htop (measure_mono (Set.subset_univ _))),
        ← Measure.real, ← Measure.real]
    have heq_r : σW.real {-θp} = σW.real {θp} := by simp only [Measure.real, hmeas_eq]
    exact ⟨by linarith, by linarith⟩
  have hint_W : ∀ g : Metric.sphere (0 : W) 1 → ℝ, ∫ θ, g θ ∂σW = g θp + g (-θp) := fun g ↦ by
    have hg : Integrable g σW := continuous_of_discreteTopology.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [← setIntegral_univ, huniv_W, Set.insert_eq,
      setIntegral_union (Set.disjoint_singleton.mpr hθ_ne) (measurableSet_singleton _)
        hg.integrableOn hg.integrableOn,
      integral_singleton, integral_singleton, hσW_one.1, hσW_one.2, one_smul, one_smul]
  have hd : 2 ≤ Module.finrank ℝ E₂ := by rw [finrank_euclideanSpace_fin]
  rw [Metric.integral_toSphere_eq_integral_polar hd e₁
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hint_W]
  rw [finrank_euclideanSpace_fin, show 2 - 2 = 0 from rfl]; simp only [pow_zero, one_smul]
  have hpol_pos : ∀ t : ℝ, Metric.polarSphere e₁ (θp, t) = planarUnitVec t := fun t ↦ by
    apply Subtype.ext; ext i; fin_cases i <;> simp [Metric.coe_polarSphere, e₁, θp, e₂_W]
  have hpol_neg : ∀ t : ℝ, Metric.polarSphere e₁ (-θp, t) = planarUnitVec (2 * Real.pi - t) :=
    fun t ↦ by
      have hc : Real.cos (2 * Real.pi - t) = Real.cos t := by
        rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
      have hs : Real.sin (2 * Real.pi - t) = -Real.sin t := by
        rw [sub_eq_neg_add, Real.sin_add_two_pi, Real.sin_neg]
      apply Subtype.ext; ext i; fin_cases i <;> simp [Metric.coe_polarSphere, e₁, θp, e₂_W, hc, hs]
  simp_rw [hpol_pos, hpol_neg, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hc_fun : Continuous (fun u ↦ f (planarUnitVec u)) := hf.comp continuous_planarUnitVec
  have hsub : (∫ t in (0 : ℝ)..Real.pi, f (planarUnitVec (2 * Real.pi - t))) =
      ∫ u in Real.pi..(2 * Real.pi), f (planarUnitVec u) := by
    simpa only [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ f (planarUnitVec u)) (2 * Real.pi)
        (a := 0) (b := Real.pi)
  rw [hsub, intervalIntegral.integral_add_adjacent_intervals
    (hc_fun.intervalIntegrable (μ := volume) 0 Real.pi)
    (hc_fun.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))]

/-- Change of variables from `volume.toSphere` on $\mathbb{S}^1 \subseteq \mathbb{R}^2$ to angular
integration over $[\alpha_0, \alpha_0 + 2\pi]$. -/
theorem integral_toSphere_planarUnitVec {f : S₁ → ℝ} (hf : Continuous f)
    {α₀ : ℝ} (_hα₀ : α₀ ∈ Set.Icc 0 (2 * Real.pi)) :
    ∫ ω : S₁, f ω ∂(volume : Measure E₂).toSphere =
      ∫ α in α₀..(α₀ + 2 * Real.pi), f (planarUnitVec α) := by
  rw [integral_toSphere_planarUnitVec_zero hf]
  have hc : Continuous (fun α ↦ f (planarUnitVec α)) := hf.comp continuous_planarUnitVec
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 α₀)
    (hc.intervalIntegrable (μ := volume) α₀ (2 * Real.pi))).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) α₀ (2 * Real.pi))
    (hc.intervalIntegrable (μ := volume) (2 * Real.pi) (α₀ + 2 * Real.pi))).symm
  have hper : (∫ α in (0 : ℝ)..α₀, f (planarUnitVec α)) =
      ∫ α in (2 * Real.pi)..(α₀ + 2 * Real.pi), f (planarUnitVec α) := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun α ↦ f (planarUnitVec α))
      (2 * Real.pi) (a := 0) (b := α₀)
    simp only [zero_add, planarUnitVec_add_two_pi] at hcomp; exact hcomp
  linarith

private lemma hasDerivAt_radialLen_zero_one {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (θ : ℝ) :
    HasDerivAt (SpaceForm.radialLen 0 1 r)
      ((1 - r) * Real.sin θ *
        (1 - (1 - r) * Real.cos θ / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2))) θ := by
  have hform : ∀ x : ℝ, SpaceForm.radialLen 0 1 r x =
      Real.sqrt (1 - (1 - r) ^ 2 * Real.sin x ^ 2) - (1 - r) * Real.cos x := fun x ↦ by
    simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def]
  have hu_pos := rad_touchingKernel_pos hr θ
  have hrt_pos := Real.sqrt_pos.mpr hu_pos
  have hdu : HasDerivAt (fun x ↦ 1 - (1 - r) ^ 2 * Real.sin x ^ 2)
      (-(2 * (1 - r) ^ 2 * Real.sin θ * Real.cos θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub
      (((Real.hasDerivAt_sin θ).pow 2).const_mul ((1 - r) ^ 2))).congr_deriv (by ring)
  refine ((((Real.hasDerivAt_sqrt hu_pos.ne').comp θ hdu).sub
    ((Real.hasDerivAt_cos θ).const_mul (1 - r))).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hform)
  field_simp [hrt_pos.ne']; ring

/-- Monotonicity of `SpaceForm.radialLen 0 1 r` on $[0, \pi]$ for $r \in (0, 1]$. -/
theorem monoOn_radialLen_Icc_pi {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    MonotoneOn (SpaceForm.radialLen 0 1 r) (Set.Icc 0 Real.pi) := by
  rcases hr.2.eq_or_lt with rfl | hr_lt
  · intro a _ b _ _; simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def]
  · have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr.1, hr_lt⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (continuous_iff_continuousAt.mpr fun θ ↦
        (hasDerivAt_radialLen_zero_one hr_oo θ).continuousAt).continuousOn
      (fun θ _ ↦ (hasDerivAt_radialLen_zero_one hr_oo θ).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ; rw [(hasDerivAt_radialLen_zero_one hr_oo θ).deriv]
    have hq_le : (1 - r) * Real.cos θ / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (rad_touchingKernel_pos hr_oo θ))]
      have hsq : ((1 - r) * Real.cos θ) ^ 2 ≤ 1 - (1 - r) ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, hr.1, hr_lt]
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _) ▸ Real.sqrt_le_sqrt hsq)
    exact mul_nonneg (mul_nonneg (sub_pos.mpr hr_lt).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)) (by linarith)

/-- Uniform $1$-Lipschitz bound and $[r, 1]$ range for `SpaceForm.radialLen 0 1 r` on
$[0, \pi / 2]$ across all $r \in (0, 1]$. -/
theorem abs_radialLen_sub_le {r θ₁ θ₂ : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2)) :
    |SpaceForm.radialLen 0 1 r θ₁ - SpaceForm.radialLen 0 1 r θ₂| ≤ |θ₁ - θ₂| ∧
      SpaceForm.radialLen 0 1 r θ₁ ∈ Set.Icc r 1 := by
  have hform : ∀ θ : ℝ, SpaceForm.radialLen 0 1 r θ =
      Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ ^ 2) - (1 - r) * Real.cos θ := fun θ ↦ by
    simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def]
  have hmono := monoOn_radialLen_Icc_pi hr
  have hlo : r ≤ SpaceForm.radialLen 0 1 r θ₁ :=
    calc r = SpaceForm.radialLen 0 1 r 0 := by rw [hform]; simp
      _ ≤ SpaceForm.radialLen 0 1 r θ₁ :=
        hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩ hθ₁.1
  have hhi : SpaceForm.radialLen 0 1 r θ₁ ≤ 1 := by
    rw [hform]
    have hcos0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
    have hrt1 : Real.sqrt (1 - (1 - r) ^ 2 * Real.sin θ₁ ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ((1 - r) * Real.sin θ₁)])
    nlinarith [hr.2]
  refine ⟨?_, ⟨hlo, hhi⟩⟩
  rcases hr.2.eq_or_lt with rfl | hr_lt
  · simp [hform]
  · have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr.1, hr_lt⟩
    have hlip_le : ∀ a b : ℝ, a ∈ Set.Icc 0 (Real.pi / 2) → b ∈ Set.Icc 0 (Real.pi / 2) →
        a ≤ b → SpaceForm.radialLen 0 1 r b - SpaceForm.radialLen 0 1 r a ≤ b - a := by
      intro a b ha hb hab
      rcases hab.eq_or_lt with rfl | hlt; · simp
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (SpaceForm.radialLen 0 1 r) _ hlt
        (continuous_iff_continuousAt.mpr fun θ ↦
          (hasDerivAt_radialLen_zero_one hr_oo θ).continuousAt).continuousOn
        (fun x _ ↦ hasDerivAt_radialLen_zero_one hr_oo x)
      have ha0 : 0 < 1 - r := sub_pos.mpr hr_lt
      have hcos0 := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ha.1, hc.1, Real.pi_pos], hc.2.le.trans hb.2⟩
      have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi (ha.1.trans hc.1.le)
        (by linarith [hc.2, hb.2, Real.pi_pos])
      have hq_nn : 0 ≤ (1 - r) * Real.cos c / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin c ^ 2) :=
        div_nonneg (mul_nonneg ha0.le hcos0) (Real.sqrt_nonneg _)
      have hsin1 : (1 - r) * Real.sin c ≤ 1 :=
        (mul_le_of_le_one_right ha0.le (Real.sin_le_one c)).trans (by linarith [hr.1])
      have hdc_le : (1 - r) * Real.sin c *
          (1 - (1 - r) * Real.cos c / Real.sqrt (1 - (1 - r) ^ 2 * Real.sin c ^ 2)) ≤ 1 :=
        (mul_le_of_le_one_right (mul_nonneg ha0.le hsin0) (by linarith)).trans hsin1
      have hm := mul_le_mul_of_nonneg_right (hc_eq ▸ hdc_le) (sub_pos.mpr hlt).le
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', one_mul] at hm
    rcases le_total θ₁ θ₂ with h | h
    · have hm := hmono ⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩
        ⟨hθ₂.1, by linarith [hθ₂.2, Real.pi_pos]⟩ h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm),
        abs_sub_comm θ₁ θ₂, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlip_le θ₁ θ₂ hθ₁ hθ₂ h
    · have hm := hmono ⟨hθ₂.1, by linarith [hθ₂.2, Real.pi_pos]⟩
        ⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩ h
      rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlip_le θ₂ θ₁ hθ₂ hθ₁ h

/-- Uniform Euclidean distance bound between two radial-profile points along rays `planarUnitVec α₁`
and `planarUnitVec α₂`. -/
theorem dist_ray_radialLen_le {r t θ₁ θ₂ α₁ α₂ : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (ht : t ∈ Set.Icc 0 1) (hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2)) :
    dist ((t * SpaceForm.radialLen 0 1 r θ₁) • (planarUnitVec α₁ : E₂))
      ((t * SpaceForm.radialLen 0 1 r θ₂) • (planarUnitVec α₂ : E₂)) ≤
      |θ₁ - θ₂| + |α₁ - α₂| := by
  obtain ⟨hlip, _⟩ := abs_radialLen_sub_le hr hθ₁ hθ₂
  obtain ⟨_, hmem₂⟩ := abs_radialLen_sub_le hr hθ₂ hθ₂
  set ℓ₁ := SpaceForm.radialLen 0 1 r θ₁
  set ℓ₂ := SpaceForm.radialLen 0 1 r θ₂
  rw [dist_eq_norm,
    show (t * ℓ₁) • (planarUnitVec α₁ : E₂) - (t * ℓ₂) • (planarUnitVec α₂ : E₂) =
      t • ((ℓ₁ - ℓ₂) • (planarUnitVec α₁ : E₂) +
        ℓ₂ • ((planarUnitVec α₁ : E₂) - (planarUnitVec α₂ : E₂))) by module,
    norm_smul, Real.norm_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
  calc ‖(ℓ₁ - ℓ₂) • (planarUnitVec α₁ : E₂) +
          ℓ₂ • ((planarUnitVec α₁ : E₂) - (planarUnitVec α₂ : E₂))‖
      ≤ ‖(ℓ₁ - ℓ₂) • (planarUnitVec α₁ : E₂)‖ +
          ‖ℓ₂ • ((planarUnitVec α₁ : E₂) - (planarUnitVec α₂ : E₂))‖ := norm_add_le _ _
    _ = |ℓ₁ - ℓ₂| + ℓ₂ * ‖(planarUnitVec α₁ : E₂) - (planarUnitVec α₂ : E₂)‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
          norm_smul, Real.norm_of_nonneg (hr.1.le.trans hmem₂.1)]
    _ ≤ |θ₁ - θ₂| + 1 * |α₁ - α₂| :=
        add_le_add hlip (mul_le_mul hmem₂.2 (norm_planarUnitVec_sub_le α₁ α₂)
          (norm_nonneg _) zero_le_one)
    _ = |θ₁ - θ₂| + |α₁ - α₂| := by ring

end PlanarRadialProfile

end Papers.arxiv_2410_06096
