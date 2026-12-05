module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Brown, Shawn D. Ryan,
   Mykhailo Potomkin, "Boundary accumulations of active rods in microchannels with elliptical
   cross-section", arXiv:2409.04950 (v1), https://arxiv.org/abs/2409.04950v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Elliptic Lake Frenet Geometry and Stationary Wall Distribution

Formalization of Section 4 (elliptic lake without wall torque) and Supplementary Information
Section 3.1 (together with the Frenet normal derivative in eq. (SI-22)) of Chase Brown,
Shawn D. Ryan, and Mykhailo Potomkin, *Boundary accumulations of active rods in microchannels
with elliptical cross-section* (`arXiv:2409.04950v1`), under standard Lean axioms.

For a quiescent elliptic lake $\Omega = \{x^2/a^2 + y^2/b^2 < 1\}$ ($a, b > 0$) without flow,
rotational diffusion, or wall torque, pushing forward a uniform initial rod orientation angle
$\varphi$ along the alignment condition $\boldsymbol{p}(\varphi) = \boldsymbol{n}(\alpha)$ yields
the stationary boundary density
$f(\alpha) = \frac{ab}{2\pi(b^2\cos^2\alpha + a^2\sin^2\alpha)}$.

## Main declarations

* `ellipseWallPoint`, `ellipseSpeed`, `ellipseTangent`, `ellipseNormal`, `ellipseCurvature`:
  boundary parameterization, speed factor $J(\alpha)$, unit Frenet frame, and curvature.
* `norm_ellipseTangent`, `norm_ellipseNormal`, `inner_ellipseTangent_ellipseNormal`,
  `hasDerivAt_ellipseNormal`: unit orthonormal Frenet frame and angular derivative eq. (SI-22).
* `ellipseCurvature_ge_min`, `ellipseCurvature_le_max`: curvature extrema $b/a^2 \le \kappa(\alpha)
  \le a/b^2$ for $a > b > 0$ attained at $\alpha \in \{0, \pi/2, \pi, 3\pi/2\}$.
* `normalAngleMap`, `cos_normalAngleMap`, `sin_normalAngleMap`, `unitDir_normalAngleMap`,
  `normalAngleMap_eq_arccos`, `hasDerivAt_normalAngleMap`: outward normal angle map
  $\varphi(\alpha)$ and its derivative $\varphi'(\alpha) = ab / J(\alpha)^2$.
* `lakeWallDensity`, `integral_lakeWallDensity_Ioc`, `integral_lakeWallDensity_zero_two_pi`,
  `integral_lakeWallDensity_neg_pi_pi`, `lakeWallDensity_ge_min`, `lakeWallDensity_le_max`,
  `lakeWallDensity_max_div_min`: stationary density `\eqref{eqn:distribution}`, cumulative integral,
  normalization, global extrema, and ratio $(a/b)^2$.

## Source correspondence

* `main.tex` (Section 4, lines 421–430; SI Section 3.1,
  lines 637–696; eq. (SI-22), line 760):
  - Boundary frame (`main.tex:641-666`): `ellipseWallPoint`, `ellipseSpeed`, `ellipseTangent`,
    `ellipseNormal`, `ellipseCurvature`, `norm_ellipseTangent`, `norm_ellipseNormal`,
    `inner_ellipseTangent_ellipseNormal`, `hasDerivAt_ellipseWallPoint`.
  - Frenet normal derivative eq. (SI-22) (`main.tex:760`): `hasDerivAt_ellipseNormal`.
  - Curvature extrema (`main.tex:430`): `ellipseCurvature_ge_min`, `ellipseCurvature_pi_div_two`,
    `ellipseCurvature_three_pi_div_two`, `ellipseCurvature_le_max`, `ellipseCurvature_zero`,
    `ellipseCurvature_pi`.
  - Normal alignment `\eqref{p_equals_n}` and $\arccos$ branch (`main.tex:670-680`):
    `normalAngleMap`, `cos_normalAngleMap`, `sin_normalAngleMap`, `unitDir_normalAngleMap`,
    `normalAngleMap_eq_arccos`, `hasDerivAt_normalAngleMap`.
  - Stationary density `\eqref{eqn:distribution}` (`main.tex:427, 682-695`): `lakeWallDensity`,
    `lakeWallDensity_pos`, `lakeWallDensity_two_pi_sub`, `integral_lakeWallDensity_Ioc`,
    `integral_lakeWallDensity_zero_two_pi`, `integral_lakeWallDensity_neg_pi_pi`,
    `lakeWallDensity_ge_min`, `lakeWallDensity_pi_div_two`, `lakeWallDensity_three_pi_div_two`,
    `lakeWallDensity_le_max`, `lakeWallDensity_zero`, `lakeWallDensity_pi`,
    `lakeWallDensity_max_div_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04950

open MeasureTheory Set
open scoped InnerProductSpace Real

/-! ### Section 1: Elliptic Boundary Parameterization and Frenet Frame -/

section EllipseFrenet

private lemma planarPoint_eq_add_smul (x y : ℝ) :
    EuclideanGeometry.planarPoint x y =
      x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num

private lemma hasDerivAt_planarPoint {f g : ℝ → ℝ} {f' g' α : ℝ}
    (hf : HasDerivAt f f' α) (hg : HasDerivAt g g' α) :
    HasDerivAt (fun t ↦ EuclideanGeometry.planarPoint (f t) (g t))
      (EuclideanGeometry.planarPoint f' g') α := by
  have hd := (hf.smul_const (EuclideanGeometry.planarPoint 1 0)).add
    (hg.smul_const (EuclideanGeometry.planarPoint 0 1))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t ↦ planarPoint_eq_add_smul (f t) (g t))).congr_deriv (planarPoint_eq_add_smul f' g').symm

private lemma inner_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪EuclideanGeometry.planarPoint x₁ y₁, EuclideanGeometry.planarPoint x₂ y₂⟫_ℝ =
      x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_planarPoint_eq_one_of_sq_add_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖EuclideanGeometry.planarPoint x y‖ = 1 := by
  have hsq : ‖EuclideanGeometry.planarPoint x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_planarPoint]
    linarith
  nlinarith [norm_nonneg (EuclideanGeometry.planarPoint x y)]

/-- Boundary parameterization $(a \cos\alpha, b \sin\alpha)$ of the ellipse with semi-axes
`a` and `b` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ellipseWallPoint (a b α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint (a * Real.cos α) (b * Real.sin α)

/-- Definitional unfolding of `ellipseWallPoint`. -/
theorem ellipseWallPoint_def (a b α : ℝ) :
    ellipseWallPoint a b α = EuclideanGeometry.planarPoint (a * Real.cos α) (b * Real.sin α) := by
  rfl

/-- First coordinate of `ellipseWallPoint`. -/
@[simp]
theorem ellipseWallPoint_apply_zero (a b α : ℝ) : ellipseWallPoint a b α 0 = a * Real.cos α := by
  simp [ellipseWallPoint_def]

/-- Second coordinate of `ellipseWallPoint`. -/
@[simp]
theorem ellipseWallPoint_apply_one (a b α : ℝ) : ellipseWallPoint a b α 1 = b * Real.sin α := by
  simp [ellipseWallPoint_def]

/-- Every point `ellipseWallPoint a b α` satisfies $x^2/a^2 + y^2/b^2 = 1$. -/
theorem ellipseWallPoint_mem_ellipse {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (α : ℝ) :
    (ellipseWallPoint a b α 0) ^ 2 / a ^ 2 + (ellipseWallPoint a b α 1) ^ 2 / b ^ 2 = 1 := by
  simp only [ellipseWallPoint_apply_zero, ellipseWallPoint_apply_one]
  rw [show (a * Real.cos α) ^ 2 / a ^ 2 = Real.cos α ^ 2 by field_simp [ha],
    show (b * Real.sin α) ^ 2 / b ^ 2 = Real.sin α ^ 2 by field_simp [hb],
    Real.cos_sq_add_sin_sq]

/-- Speed factor $J(\alpha) = \sqrt{b^2 \cos^2\alpha + a^2 \sin^2\alpha}$ along the ellipse. -/
noncomputable def ellipseSpeed (a b α : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)

/-- Definitional unfolding of `ellipseSpeed`. -/
theorem ellipseSpeed_def (a b α : ℝ) :
    ellipseSpeed a b α = Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) := by
  rfl

/-- Nonnegativity of `ellipseSpeed`. -/
theorem ellipseSpeed_nonneg (a b α : ℝ) : 0 ≤ ellipseSpeed a b α :=
  Real.sqrt_nonneg _

/-- Squared speed factor $J(\alpha)^2 = b^2 \cos^2\alpha + a^2 \sin^2\alpha$. -/
theorem ellipseSpeed_sq (a b α : ℝ) :
    ellipseSpeed a b α ^ 2 = b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma speed_radicand_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  rcases eq_or_lt_of_le (sq_nonneg (Real.cos α)) with hc0 | _
  · have hs1 : Real.sin α ^ 2 = 1 := by linarith
    nlinarith
  · nlinarith [sq_nonneg (Real.sin α)]

/-- Strict positivity of `ellipseSpeed` for `a > 0` and `b > 0`. -/
theorem ellipseSpeed_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < ellipseSpeed a b α :=
  Real.sqrt_pos.mpr (speed_radicand_pos ha hb α)

/-- Nonvanishing of `ellipseSpeed` for `a > 0` and `b > 0`. -/
theorem ellipseSpeed_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    ellipseSpeed a b α ≠ 0 :=
  (ellipseSpeed_pos ha hb α).ne'

/-- On a circle $a = b = R \ge 0$, `ellipseSpeed R R α = R`. -/
theorem ellipseSpeed_circle {R : ℝ} (hR : 0 ≤ R) (α : ℝ) : ellipseSpeed R R α = R := by
  rw [ellipseSpeed_def, show R ^ 2 * Real.cos α ^ 2 + R ^ 2 * Real.sin α ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq α, Real.sqrt_sq hR]

private lemma speed_radicand_zero (a b : ℝ) :
    b ^ 2 * Real.cos 0 ^ 2 + a ^ 2 * Real.sin 0 ^ 2 = b ^ 2 := by simp

private lemma speed_radicand_pi (a b : ℝ) :
    b ^ 2 * Real.cos Real.pi ^ 2 + a ^ 2 * Real.sin Real.pi ^ 2 = b ^ 2 := by simp

private lemma speed_radicand_pi_div_two (a b : ℝ) :
    b ^ 2 * Real.cos (Real.pi / 2) ^ 2 + a ^ 2 * Real.sin (Real.pi / 2) ^ 2 = a ^ 2 := by simp

private lemma speed_radicand_three_pi_div_two (a b : ℝ) :
    b ^ 2 * Real.cos (3 * Real.pi / 2) ^ 2 + a ^ 2 * Real.sin (3 * Real.pi / 2) ^ 2 = a ^ 2 := by
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hcos, hsin]; ring

/-- Derivative of `ellipseSpeed a b`:
$\partial_\alpha J(\alpha) = \frac{(a^2 - b^2)\sin\alpha\cos\alpha}{J(\alpha)}$. -/
theorem hasDerivAt_ellipseSpeed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    HasDerivAt (ellipseSpeed a b)
      ((a ^ 2 - b ^ 2) * Real.sin α * Real.cos α / ellipseSpeed a b α) α := by
  have hcos2 : HasDerivAt (fun t ↦ Real.cos t ^ 2) (2 * Real.cos α * (-Real.sin α)) α := by
    convert (Real.hasDerivAt_cos α).mul (Real.hasDerivAt_cos α) using 1
    · ext t; simp [sq]
    · ring
  have hsin2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin α * Real.cos α) α := by
    convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α) using 1
    · ext t; simp [sq]
    · ring
  have hrad : HasDerivAt (fun t ↦ b ^ 2 * Real.cos t ^ 2 + a ^ 2 * Real.sin t ^ 2)
      (b ^ 2 * (2 * Real.cos α * (-Real.sin α)) + a ^ 2 * (2 * Real.sin α * Real.cos α)) α :=
    (hcos2.const_mul (b ^ 2)).add (hsin2.const_mul (a ^ 2))
  have hsqrt := hrad.sqrt (speed_radicand_pos ha hb α).ne'
  change HasDerivAt (fun t ↦ Real.sqrt (b ^ 2 * Real.cos t ^ 2 + a ^ 2 * Real.sin t ^ 2)) _ α
  refine hsqrt.congr_deriv ?_
  rw [← ellipseSpeed_def]
  field_simp [ellipseSpeed_ne_zero ha hb α]
  ring

/-- Counterclockwise unit tangent $\boldsymbol{\tau}(\alpha) =
\frac{1}{J(\alpha)}(-a\sin\alpha, b\cos\alpha)^T$. -/
noncomputable def ellipseTangent (a b α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint
    (-a * Real.sin α / ellipseSpeed a b α)
    (b * Real.cos α / ellipseSpeed a b α)

/-- Definitional unfolding of `ellipseTangent`. -/
theorem ellipseTangent_def (a b α : ℝ) :
    ellipseTangent a b α =
      EuclideanGeometry.planarPoint
        (-a * Real.sin α / ellipseSpeed a b α)
        (b * Real.cos α / ellipseSpeed a b α) := by
  rfl

/-- First coordinate of `ellipseTangent`. -/
@[simp]
theorem ellipseTangent_apply_zero (a b α : ℝ) :
    ellipseTangent a b α 0 = -a * Real.sin α / ellipseSpeed a b α := by
  simp [ellipseTangent_def]

/-- Second coordinate of `ellipseTangent`. -/
@[simp]
theorem ellipseTangent_apply_one (a b α : ℝ) :
    ellipseTangent a b α 1 = b * Real.cos α / ellipseSpeed a b α := by
  simp [ellipseTangent_def]

/-- `ellipseTangent a b α` has unit Euclidean norm for `a > 0` and `b > 0`. -/
theorem norm_ellipseTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    ‖ellipseTangent a b α‖ = 1 := by
  rw [ellipseTangent_def]
  apply norm_planarPoint_eq_one_of_sq_add_sq
  have hJ : ellipseSpeed a b α ≠ 0 := ellipseSpeed_ne_zero ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  field_simp [hJ]
  linarith

/-- Derivative of `ellipseWallPoint a b`:
$\partial_\alpha (a\cos\alpha, b\sin\alpha)^T = J(\alpha)\boldsymbol{\tau}(\alpha)$. -/
theorem hasDerivAt_ellipseWallPoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    HasDerivAt (ellipseWallPoint a b) (ellipseSpeed a b α • ellipseTangent a b α) α := by
  have hx : HasDerivAt (fun t ↦ a * Real.cos t) (-a * Real.sin α) α := by
    simpa [mul_neg] using (Real.hasDerivAt_cos α).const_mul a
  have hy : HasDerivAt (fun t ↦ b * Real.sin t) (b * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul b
  have hJ : ellipseSpeed a b α ≠ 0 := ellipseSpeed_ne_zero ha hb α
  refine (hasDerivAt_planarPoint hx hy).congr_deriv ?_
  ext i
  fin_cases i
  · simp [mul_div_cancel₀ _ hJ]
  · simp [mul_div_cancel₀ _ hJ]

/-- Unit outward normal $\boldsymbol{n}(\alpha) =
\frac{1}{J(\alpha)}(b\cos\alpha, a\sin\alpha)^T$. -/
noncomputable def ellipseNormal (a b α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint
    (b * Real.cos α / ellipseSpeed a b α)
    (a * Real.sin α / ellipseSpeed a b α)

/-- Definitional unfolding of `ellipseNormal`. -/
theorem ellipseNormal_def (a b α : ℝ) :
    ellipseNormal a b α =
      EuclideanGeometry.planarPoint
        (b * Real.cos α / ellipseSpeed a b α)
        (a * Real.sin α / ellipseSpeed a b α) := by
  rfl

/-- First coordinate of `ellipseNormal`. -/
@[simp]
theorem ellipseNormal_apply_zero (a b α : ℝ) :
    ellipseNormal a b α 0 = b * Real.cos α / ellipseSpeed a b α := by
  simp [ellipseNormal_def]

/-- Second coordinate of `ellipseNormal`. -/
@[simp]
theorem ellipseNormal_apply_one (a b α : ℝ) :
    ellipseNormal a b α 1 = a * Real.sin α / ellipseSpeed a b α := by
  simp [ellipseNormal_def]

/-- `ellipseNormal a b α` has unit Euclidean norm for `a > 0` and `b > 0`. -/
theorem norm_ellipseNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    ‖ellipseNormal a b α‖ = 1 := by
  rw [ellipseNormal_def]
  apply norm_planarPoint_eq_one_of_sq_add_sq
  have hJ : ellipseSpeed a b α ≠ 0 := ellipseSpeed_ne_zero ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  field_simp [hJ]
  linarith

/-- Orthogonality $\langle \boldsymbol{\tau}(\alpha), \boldsymbol{n}(\alpha) \rangle = 0$. -/
theorem inner_ellipseTangent_ellipseNormal (a b α : ℝ) :
    ⟪ellipseTangent a b α, ellipseNormal a b α⟫_ℝ = 0 := by
  rw [ellipseTangent_def, ellipseNormal_def, inner_planarPoint]
  ring

/-- Frenet angular derivative of the outward normal (eq. (SI-22)):
$\partial_\alpha \boldsymbol{n}(\alpha) = \frac{ab}{J(\alpha)^2}\boldsymbol{\tau}(\alpha)$. -/
theorem hasDerivAt_ellipseNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    HasDerivAt (ellipseNormal a b)
      ((a * b / ellipseSpeed a b α ^ 2) • ellipseTangent a b α) α := by
  have hJ : ellipseSpeed a b α ≠ 0 := ellipseSpeed_ne_zero ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  have hcs := Real.cos_sq_add_sin_sq α
  have hdJ := hasDerivAt_ellipseSpeed ha hb α
  have hnum0 : HasDerivAt (fun t ↦ b * Real.cos t) (-b * Real.sin α) α := by
    simpa [mul_neg] using (Real.hasDerivAt_cos α).const_mul b
  have hnum1 : HasDerivAt (fun t ↦ a * Real.sin t) (a * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul a
  have hpt := hasDerivAt_planarPoint (hnum0.div hdJ hJ) (hnum1.div hdJ hJ)
  change HasDerivAt (fun t ↦ EuclideanGeometry.planarPoint
    (b * Real.cos t / ellipseSpeed a b t) (a * Real.sin t / ellipseSpeed a b t)) _ α
  convert hpt using 1
  ext i
  fin_cases i
  · change (a * b / ellipseSpeed a b α ^ 2) * ellipseTangent a b α 0 =
      EuclideanGeometry.planarPoint _ _ 0
    rw [ellipseTangent_apply_zero, EuclideanGeometry.planarPoint_apply_zero]
    field_simp [hJ]; rw [hJ2]; linear_combination a ^ 2 * Real.sin α * hcs
  · change (a * b / ellipseSpeed a b α ^ 2) * ellipseTangent a b α 1 =
      EuclideanGeometry.planarPoint _ _ 1
    rw [ellipseTangent_apply_one, EuclideanGeometry.planarPoint_apply_one]
    field_simp [hJ]; rw [hJ2]; linear_combination -b ^ 2 * Real.cos α * hcs

/-- Signed curvature $\kappa(\alpha) = \frac{ab}{J(\alpha)^3}$ of the ellipse boundary. -/
noncomputable def ellipseCurvature (a b α : ℝ) : ℝ :=
  a * b / ellipseSpeed a b α ^ 3

/-- Definitional unfolding of `ellipseCurvature`. -/
theorem ellipseCurvature_def (a b α : ℝ) :
    ellipseCurvature a b α = a * b / ellipseSpeed a b α ^ 3 := by
  rfl

/-- Strict positivity of `ellipseCurvature` for `a > 0` and `b > 0`. -/
theorem ellipseCurvature_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < ellipseCurvature a b α :=
  div_pos (mul_pos ha hb) (pow_pos (ellipseSpeed_pos ha hb α) 3)

/-- On a circle $a = b = R > 0$, `ellipseCurvature R R α = R⁻¹`. -/
theorem ellipseCurvature_circle {R : ℝ} (hR : 0 < R) (α : ℝ) :
    ellipseCurvature R R α = R⁻¹ := by
  rw [ellipseCurvature_def, ellipseSpeed_circle hR.le α]
  field_simp [hR.ne']

private lemma speed_sq_bounds {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    b ^ 2 ≤ b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 ∧
      b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 ≤ a ^ 2 := by
  have ha : 0 < a := lt_trans hb hba
  have hab2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hcs := Real.cos_sq_add_sin_sq α
  have hc2 : 0 ≤ Real.cos α ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ Real.sin α ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma ellipseSpeed_bounds {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    b ≤ ellipseSpeed a b α ∧ ellipseSpeed a b α ≤ a := by
  have ha : 0 < a := lt_trans hb hba
  obtain ⟨hlo, hhi⟩ := speed_sq_bounds hb hba α
  exact ⟨(Real.sqrt_sq hb.le).symm.trans_le (Real.sqrt_le_sqrt hlo),
    (Real.sqrt_le_sqrt hhi).trans_eq (Real.sqrt_sq ha.le)⟩

/-- Lower bound $b / a^2 \le \kappa(\alpha)$ on the ellipse curvature for $a > b > 0$. -/
theorem ellipseCurvature_ge_min {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    b / a ^ 2 ≤ ellipseCurvature a b α := by
  have ha : 0 < a := lt_trans hb hba
  have hJpos := ellipseSpeed_pos ha hb α
  have hJ3 : ellipseSpeed a b α ^ 3 ≤ a ^ 3 :=
    pow_le_pow_left₀ hJpos.le (ellipseSpeed_bounds hb hba α).2 3
  have hdiv := div_le_div_of_nonneg_left (mul_pos ha hb).le (pow_pos hJpos 3) hJ3
  have heq : a * b / a ^ 3 = b / a ^ 2 := by field_simp [ha.ne']
  rw [ellipseCurvature_def]; linarith

/-- Minimum curvature $\kappa(\pi/2) = b / a^2$ at the co-vertex $\alpha = \pi/2$. -/
theorem ellipseCurvature_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseCurvature a b (Real.pi / 2) = b / a ^ 2 := by
  rw [ellipseCurvature_def, ellipseSpeed_def, speed_radicand_pi_div_two, Real.sqrt_sq ha.le]
  field_simp [ha.ne']

/-- Minimum curvature $\kappa(3\pi/2) = b / a^2$ at the co-vertex $\alpha = 3\pi/2$. -/
theorem ellipseCurvature_three_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseCurvature a b (3 * Real.pi / 2) = b / a ^ 2 := by
  rw [ellipseCurvature_def, ellipseSpeed_def, speed_radicand_three_pi_div_two, Real.sqrt_sq ha.le]
  field_simp [ha.ne']

/-- Upper bound $\kappa(\alpha) \le a / b^2$ on the ellipse curvature for $a > b > 0$. -/
theorem ellipseCurvature_le_max {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    ellipseCurvature a b α ≤ a / b ^ 2 := by
  have ha : 0 < a := lt_trans hb hba
  have hJ3 : b ^ 3 ≤ ellipseSpeed a b α ^ 3 :=
    pow_le_pow_left₀ hb.le (ellipseSpeed_bounds hb hba α).1 3
  have hdiv := div_le_div_of_nonneg_left (mul_pos ha hb).le (pow_pos hb 3) hJ3
  have heq : a * b / b ^ 3 = a / b ^ 2 := by field_simp [hb.ne']
  rw [ellipseCurvature_def]; linarith

/-- Maximum curvature $\kappa(0) = a / b^2$ at the vertex $\alpha = 0$. -/
theorem ellipseCurvature_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseCurvature a b 0 = a / b ^ 2 := by
  rw [ellipseCurvature_def, ellipseSpeed_def, speed_radicand_zero, Real.sqrt_sq hb.le]
  field_simp [hb.ne']

/-- Maximum curvature $\kappa(\pi) = a / b^2$ at the vertex $\alpha = \pi$. -/
theorem ellipseCurvature_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseCurvature a b Real.pi = a / b ^ 2 := by
  rw [ellipseCurvature_def, ellipseSpeed_def, speed_radicand_pi, Real.sqrt_sq hb.le]
  field_simp [hb.ne']

end EllipseFrenet

/-! ### Section 2: Outward Normal Angle Map -/

section NormalAngle

/-- Four-quadrant angle $\varphi(\alpha) = \mathrm{arctan2}(a \sin\alpha, b \cos\alpha) \in
(-\pi, \pi]$ of the outward normal $\boldsymbol{n}(\alpha)$. -/
noncomputable def normalAngleMap (a b α : ℝ) : ℝ :=
  Real.arctan2 (a * Real.sin α) (b * Real.cos α)

/-- Definitional unfolding of `normalAngleMap`. -/
theorem normalAngleMap_def (a b α : ℝ) :
    normalAngleMap a b α = Real.arctan2 (a * Real.sin α) (b * Real.cos α) := by
  rfl

private lemma sqrt_scaled_sq_eq_ellipseSpeed (a b α : ℝ) :
    Real.sqrt ((b * Real.cos α) ^ 2 + (a * Real.sin α) ^ 2) = ellipseSpeed a b α := by
  rw [ellipseSpeed_def]; congr 1; ring

/-- Horizontal alignment $\cos\varphi(\alpha) = b\cos\alpha / J(\alpha)$ (`\eqref{p_equals_n}`). -/
theorem cos_normalAngleMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    Real.cos (normalAngleMap a b α) = b * Real.cos α / ellipseSpeed a b α := by
  have hmul := Real.norm_mul_cos_arctan2 (a * Real.sin α) (b * Real.cos α)
  rw [sqrt_scaled_sq_eq_ellipseSpeed, ← normalAngleMap_def] at hmul
  exact eq_div_of_mul_eq (ellipseSpeed_ne_zero ha hb α)
    (by linarith [mul_comm (ellipseSpeed a b α) (Real.cos (normalAngleMap a b α))])

/-- Vertical alignment $\sin\varphi(\alpha) = a\sin\alpha / J(\alpha)$ (`\eqref{p_equals_n}`). -/
theorem sin_normalAngleMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    Real.sin (normalAngleMap a b α) = a * Real.sin α / ellipseSpeed a b α := by
  have hmul := Real.norm_mul_sin_arctan2 (a * Real.sin α) (b * Real.cos α)
  rw [sqrt_scaled_sq_eq_ellipseSpeed, ← normalAngleMap_def] at hmul
  exact eq_div_of_mul_eq (ellipseSpeed_ne_zero ha hb α)
    (by linarith [mul_comm (ellipseSpeed a b α) (Real.sin (normalAngleMap a b α))])

/-- Vector alignment $\boldsymbol{p}(\varphi(\alpha)) = \boldsymbol{n}(\alpha)$
(`\eqref{p_equals_n}`). -/
theorem unitDir_normalAngleMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    EuclideanGeometry.unitDir (normalAngleMap a b α) = ellipseNormal a b α := by
  rw [EuclideanGeometry.unitDir_def, ellipseNormal_def, cos_normalAngleMap ha hb α,
    sin_normalAngleMap ha hb α]

/-- On `(0, π]`, `normalAngleMap` coincides with the inverse-cosine branch
$\varphi(\alpha) = \arccos(b\cos\alpha / J(\alpha))$. -/
theorem normalAngleMap_eq_arccos {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : α ∈ Icc 0 Real.pi) :
    normalAngleMap a b α = Real.arccos (b * Real.cos α / ellipseSpeed a b α) := by
  have hlo : 0 ≤ normalAngleMap a b α :=
    Real.arctan2_nonneg_iff.mpr (mul_nonneg ha.le (Real.sin_nonneg_of_mem_Icc hα))
  rw [← cos_normalAngleMap ha hb α, Real.arccos_cos hlo (Real.arctan2_le_pi _ _)]

/-- On the lower half-circle `(-π, 0]`, `normalAngleMap a b` takes values
`-arccos(b cos α / J(α))`, with `normalAngleMap a b (-π) = π`. -/
theorem normalAngleMap_eq_neg_arccos {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Ioc (-Real.pi) 0) :
    normalAngleMap a b α = -Real.arccos (b * Real.cos α / ellipseSpeed a b α) := by
  have hle : normalAngleMap a b α ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hsin_nonneg : 0 ≤ a * Real.sin α := Real.arctan2_nonneg_iff.mp hlt.le
    have hsin_pos : 0 ≤ Real.sin α := nonneg_of_mul_nonneg_right hsin_nonneg ha
    rcases lt_or_eq_of_le hα.2 with hneg | rfl
    · have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hneg hα.1
      linarith
    · rw [normalAngleMap_def] at hlt
      simp only [Real.sin_zero, mul_zero, Real.cos_zero, mul_one] at hlt
      rw [Real.arctan2_of_pos hb, zero_div, Real.arctan_zero] at hlt
      exact (lt_irrefl 0) hlt
  have hgt : -Real.pi < normalAngleMap a b α := Real.neg_pi_lt_arctan2 _ _
  rw [← cos_normalAngleMap ha hb α, ← Real.cos_neg,
    Real.arccos_cos (by linarith) (by linarith), neg_neg]

private lemma hasDerivAt_cos_normal_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    HasDerivAt (fun t ↦ b * Real.cos t / ellipseSpeed a b t)
      (-a ^ 2 * b * Real.sin α / ellipseSpeed a b α ^ 3) α := by
  have hJ := ellipseSpeed_ne_zero ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  have hcs := Real.cos_sq_add_sin_sq α
  have hnum : HasDerivAt (fun t ↦ b * Real.cos t) (-b * Real.sin α) α := by
    simpa [mul_neg] using (Real.hasDerivAt_cos α).const_mul b
  convert hnum.div (hasDerivAt_ellipseSpeed ha hb α) hJ using 1
  field_simp [hJ]; rw [hJ2]; linear_combination a ^ 2 * Real.sin α * hcs

private lemma hasDerivAt_arccos_normal_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {α : ℝ}
    (hsin : Real.sin α ≠ 0) :
    HasDerivAt (fun t ↦ Real.arccos (b * Real.cos t / ellipseSpeed a b t))
      (a * b * Real.sin α /
        (|Real.sin α| * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))) α := by
  have hJ := ellipseSpeed_ne_zero ha hb α
  have hJpos := ellipseSpeed_pos ha hb α
  have hJ2 := ellipseSpeed_sq a b α
  have h1sub : 1 - (b * Real.cos α / ellipseSpeed a b α) ^ 2 =
      (a * Real.sin α / ellipseSpeed a b α) ^ 2 := by
    field_simp [hJ]; rw [hJ2]; ring
  have hpos1 : 0 < 1 - (b * Real.cos α / ellipseSpeed a b α) ^ 2 := by
    rw [h1sub]; exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero ha.ne' hsin) hJ)
  have hne1 : b * Real.cos α / ellipseSpeed a b α ≠ 1 := by
    intro h1; rw [h1] at hpos1; norm_num at hpos1
  have hnem1 : b * Real.cos α / ellipseSpeed a b α ≠ -1 := by
    intro h1; rw [h1] at hpos1; norm_num at hpos1
  have hcomp := (Real.hasDerivAt_arccos hnem1 hne1).comp α (hasDerivAt_cos_normal_ratio ha hb α)
  have hsqrt : Real.sqrt (1 - (b * Real.cos α / ellipseSpeed a b α) ^ 2) =
      a * |Real.sin α| / ellipseSpeed a b α := by
    rw [h1sub, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hJpos]
  simpa only [Function.comp_def] using hcomp.congr_deriv (by
    rw [hsqrt, ← hJ2]
    field_simp [hJ, abs_ne_zero.mpr hsin])

/-- Smooth angular derivative $\varphi'(\alpha) = \frac{ab}{b^2\cos^2\alpha + a^2\sin^2\alpha}$
away from the $\mathrm{arctan2}$ branch cut $\cos\alpha = -1$. -/
theorem hasDerivAt_normalAngleMap {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : Real.cos α ≠ -1) :
    HasDerivAt (normalAngleMap a b)
      (a * b / (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)) α := by
  by_cases hsin : Real.sin α = 0
  · have hcos_sq : Real.cos α ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq α; rw [hsin] at this; linarith
    have hcos_pos : 0 < Real.cos α := by
      rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
      · linarith
      · exact False.elim (hα hm1)
    have hn : HasDerivAt (fun t ↦ a * Real.sin t) (a * Real.cos α) α :=
      (Real.hasDerivAt_sin α).const_mul a
    have hd : HasDerivAt (fun t ↦ b * Real.cos t) (-b * Real.sin α) α := by
      simpa [mul_neg] using (Real.hasDerivAt_cos α).const_mul b
    have hrat := hn.div hd (mul_pos hb hcos_pos).ne'
    have harctan := (Real.hasDerivAt_arctan (a * Real.sin α / (b * Real.cos α))).comp α hrat
    have hev : (fun t ↦ Real.arctan (a * Real.sin t / (b * Real.cos t))) =ᶠ[nhds α]
        normalAngleMap a b := by
      have hopen : IsOpen {t : ℝ | 0 < Real.cos t} := isOpen_lt continuous_const Real.continuous_cos
      filter_upwards [hopen.mem_nhds hcos_pos] with t ht
      rw [normalAngleMap_def, Real.arctan2_of_pos (mul_pos hb ht)]
    have harctan' : HasDerivAt (fun t ↦ Real.arctan (a * Real.sin t / (b * Real.cos t)))
        (a * b / (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)) α := by
      have hcos1 : Real.cos α = 1 := by nlinarith
      simpa only [Function.comp_def, Pi.div_apply] using harctan.congr_deriv (by
        rw [hsin, hcos1]
        field_simp [hb.ne']
        ring)
    exact harctan'.congr_of_eventuallyEq hev.symm
  · rcases lt_or_gt_of_ne hsin with hsneg | hspos
    · have hev : (fun t ↦ -Real.arccos (b * Real.cos t / ellipseSpeed a b t)) =ᶠ[nhds α]
          normalAngleMap a b := by
        have hopen : IsOpen {t : ℝ | Real.sin t < 0} :=
          isOpen_lt Real.continuous_sin continuous_const
        filter_upwards [hopen.mem_nhds hsneg] with t ht
        have hlt0 : normalAngleMap a b t < 0 := by
          rw [normalAngleMap_def, ← not_le, Real.arctan2_nonneg_iff]
          exact not_le.mpr (mul_neg_of_pos_of_neg ha ht)
        have hgt : -Real.pi < normalAngleMap a b t :=
          Real.neg_pi_lt_arctan2 (a * Real.sin t) (b * Real.cos t)
        rw [← cos_normalAngleMap ha hb t, ← Real.cos_neg,
          Real.arccos_cos (by linarith) (by linarith), neg_neg]
      have hd : HasDerivAt (fun t ↦ -Real.arccos (b * Real.cos t / ellipseSpeed a b t))
          (a * b / (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)) α := by
        have hd0 := (hasDerivAt_arccos_normal_ratio ha hb hsin).neg
        refine hd0.congr_deriv ?_
        rw [abs_of_neg hsneg]
        field_simp [hsneg.ne]
      exact hd.congr_of_eventuallyEq hev.symm
    · have hev : (fun t ↦ Real.arccos (b * Real.cos t / ellipseSpeed a b t)) =ᶠ[nhds α]
          normalAngleMap a b := by
        have hopen : IsOpen {t : ℝ | 0 < Real.sin t} :=
          isOpen_lt continuous_const Real.continuous_sin
        filter_upwards [hopen.mem_nhds hspos] with t ht
        have hge0 : 0 ≤ normalAngleMap a b t :=
          Real.arctan2_nonneg_iff.mpr (mul_nonneg ha.le ht.le)
        rw [← cos_normalAngleMap ha hb t, Real.arccos_cos hge0 (Real.arctan2_le_pi _ _)]
      have hd : HasDerivAt (fun t ↦ Real.arccos (b * Real.cos t / ellipseSpeed a b t))
          (a * b / (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)) α := by
        have hd0 := hasDerivAt_arccos_normal_ratio ha hb hsin
        refine hd0.congr_deriv ?_
        rw [abs_of_pos hspos]
        field_simp [hspos.ne']
      exact hd.congr_of_eventuallyEq hev.symm

private lemma cos_ne_neg_one_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (-Real.pi) Real.pi) :
    Real.cos α ≠ -1 := by
  intro hc
  rcases Real.cos_eq_neg_one_iff.mp hc with ⟨k, hk⟩
  have hlo : (-Real.pi : ℝ) < Real.pi + (k : ℝ) * (2 * Real.pi) := hk ▸ hα.1
  have hhi : Real.pi + (k : ℝ) * (2 * Real.pi) < Real.pi := hk ▸ hα.2
  have hk_gt : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
  have hk_lt : k < 0 := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 0)
  omega

/-- Strict monotonicity of `normalAngleMap a b` on `(-π, π]`, bijecting `(-π, π]` onto itself
with `normalAngleMap a b π = π`. -/
theorem strictMonoOn_normalAngleMap_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (normalAngleMap a b) (Ioc (-Real.pi) Real.pi) := by
  have hpi : normalAngleMap a b Real.pi = Real.pi := by
    rw [normalAngleMap_def, Real.arctan2_eq_pi_iff]
    exact ⟨by simp [hb], by simp⟩
  have hopen : ContinuousOn (normalAngleMap a b) (Ioo (-Real.pi) Real.pi) := fun α hα ↦
    (hasDerivAt_normalAngleMap ha hb (cos_ne_neg_one_of_mem_Ioo hα)).continuousAt.continuousWithinAt
  have hmono_oo : StrictMonoOn (normalAngleMap a b) (Ioo (-Real.pi) Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-Real.pi) Real.pi) hopen ?_
    intro α hα
    rw [interior_Ioo] at hα
    rw [(hasDerivAt_normalAngleMap ha hb (cos_ne_neg_one_of_mem_Ioo hα)).deriv]
    exact div_pos (mul_pos ha hb) (speed_radicand_pos ha hb α)
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · have hlt : normalAngleMap a b x < Real.pi := by
      refine lt_of_le_of_ne (Real.arctan2_le_pi _ _) ?_
      intro heq
      rw [normalAngleMap_def, Real.arctan2_eq_pi_iff] at heq
      have hsin0 : Real.sin x = 0 := (mul_eq_zero.mp heq.2).resolve_left ha.ne'
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
      have hlo : (-Real.pi : ℝ) < (k : ℝ) * Real.pi := hk ▸ hx.1
      have hhi : (k : ℝ) * Real.pi < Real.pi := hk ▸ hxy
      have hk_gt : (-1 : ℤ) < k := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
      have hk_lt : k < 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      rw [← hk, Real.cos_zero] at heq
      linarith [heq.1]
    rwa [hpi]
  · exact hmono_oo ⟨hx.1, lt_trans hxy hy_lt⟩ ⟨hy.1, hy_lt⟩ hxy

end NormalAngle

/-! ### Section 3: Stationary Wall Distribution and Extrema -/

section StationaryDensity

/-- Stationary wall boundary angle probability density
$f(\alpha) = \frac{ab}{2\pi(b^2 \cos^2\alpha + a^2 \sin^2\alpha)}$
(`\eqref{eqn:distribution}`). -/
noncomputable def lakeWallDensity (a b α : ℝ) : ℝ :=
  a * b / (2 * Real.pi * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))

/-- Definitional unfolding of `lakeWallDensity`. -/
theorem lakeWallDensity_def (a b α : ℝ) :
    lakeWallDensity a b α =
      a * b / (2 * Real.pi * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)) := by
  rfl

/-- Strict positivity of `lakeWallDensity` for `a > 0` and `b > 0`. -/
theorem lakeWallDensity_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < lakeWallDensity a b α :=
  div_pos (mul_pos ha hb) (mul_pos Real.two_pi_pos (speed_radicand_pos ha hb α))

/-- Reflection symmetry $f(2\pi - \alpha) = f(\alpha)$ of the wall density. -/
theorem lakeWallDensity_two_pi_sub (a b α : ℝ) :
    lakeWallDensity a b (2 * Real.pi - α) = lakeWallDensity a b α := by
  simp only [lakeWallDensity_def, Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_sq]

/-- Periodicity $f(\alpha + 2\pi) = f(\alpha)$ of the wall density. -/
theorem lakeWallDensity_periodic (a b : ℝ) :
    Function.Periodic (lakeWallDensity a b) (2 * Real.pi) := by
  intro α
  simp only [lakeWallDensity_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Pushforward relation $\partial_\alpha(\varphi(\alpha)/(2\pi)) = f(\alpha)$ away from
$\cos\alpha = -1$. -/
theorem hasDerivAt_normalAngleMap_div_two_pi {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : Real.cos α ≠ -1) :
    HasDerivAt (fun t ↦ normalAngleMap a b t / (2 * Real.pi)) (lakeWallDensity a b α) α := by
  refine ((hasDerivAt_normalAngleMap ha hb hα).div_const (2 * Real.pi)).congr_deriv ?_
  rw [lakeWallDensity_def]
  field_simp [Real.pi_ne_zero, (speed_radicand_pos ha hb α).ne']

private lemma continuous_speed_radicand (a b : ℝ) :
    Continuous (fun α ↦ b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) :=
  (continuous_const.mul (Real.continuous_cos.pow 2)).add
    (continuous_const.mul (Real.continuous_sin.pow 2))

private lemma continuous_lakeWallDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (lakeWallDensity a b) := by
  change Continuous
    (fun α ↦ a * b / (2 * Real.pi * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2)))
  exact continuous_const.div (continuous_const.mul (continuous_speed_radicand a b))
    fun α ↦ (mul_pos Real.two_pi_pos (speed_radicand_pos ha hb α)).ne'

private lemma continuous_arccos_normal_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun α ↦ Real.arccos (b * Real.cos α / ellipseSpeed a b α) / (2 * Real.pi)) := by
  have hJ : Continuous (ellipseSpeed a b) := by
    change Continuous (fun α ↦ Real.sqrt (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))
    exact (continuous_speed_radicand a b).sqrt
  exact ((continuous_const.mul Real.continuous_cos).div hJ
    (ellipseSpeed_ne_zero ha hb)).arccos.div_const (2 * Real.pi)

/-- Cumulative pushforward probability integral on $[0, \hat{\alpha}]$ for
$\hat{\alpha} \in [0, \pi]$:
$\int_0^{\hat{\alpha}} f(\alpha)\,d\alpha =
\frac{1}{2\pi}\arccos\!\left(\frac{b\cos\hat{\alpha}}{J(\hat{\alpha})}\right)$. -/
theorem integral_lakeWallDensity_Ioc {a b αHat : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hαHat : αHat ∈ Icc 0 Real.pi) :
    ∫ α in (0)..αHat, lakeWallDensity a b α =
      Real.arccos (b * Real.cos αHat / ellipseSpeed a b αHat) / (2 * Real.pi) := by
  let F : ℝ → ℝ := fun α ↦ Real.arccos (b * Real.cos α / ellipseSpeed a b α) / (2 * Real.pi)
  have hF_deriv : ∀ α ∈ Ioo 0 αHat, HasDerivAt F (lakeWallDensity a b α) α := by
    intro α hα
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hα.1 (lt_of_lt_of_le hα.2 hαHat.2)).ne'
    have hspos := Real.sin_pos_of_pos_of_lt_pi hα.1 (lt_of_lt_of_le hα.2 hαHat.2)
    convert (hasDerivAt_arccos_normal_ratio ha hb hsin).div_const (2 * Real.pi) using 1
    rw [lakeWallDensity_def, abs_of_pos hspos]
    field_simp [Real.pi_ne_zero, hspos.ne', (speed_radicand_pos ha hb α).ne']
  have hint : IntervalIntegrable (lakeWallDensity a b) (volume : Measure ℝ) 0 αHat :=
    (continuous_lakeWallDensity ha hb).intervalIntegrable 0 αHat
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [ellipseSpeed_def, speed_radicand_zero, Real.sqrt_sq hb.le, Real.cos_zero, mul_one,
      div_self hb.ne', Real.arccos_one, zero_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαHat.1
    (continuous_arccos_normal_ratio ha hb).continuousOn hF_deriv hint]
  change F αHat - F 0 = F αHat
  rw [hF0, sub_zero]

/-- Half-period integral $\int_0^\pi f(\alpha)\,d\alpha = 1/2$. -/
theorem integral_lakeWallDensity_zero_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (0)..Real.pi, lakeWallDensity a b α = 1 / 2 := by
  rw [integral_lakeWallDensity_Ioc ha hb (right_mem_Icc.mpr Real.pi_pos.le),
    ellipseSpeed_def, speed_radicand_pi, Real.sqrt_sq hb.le, Real.cos_pi, mul_neg_one, neg_div,
    div_self hb.ne', Real.arccos_neg_one]
  field_simp [Real.pi_ne_zero]

/-- Total probability normalization $\int_0^{2\pi} f(\alpha)\,d\alpha = 1$. -/
theorem integral_lakeWallDensity_zero_two_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (0)..(2 * Real.pi), lakeWallDensity a b α = 1 := by
  have hint1 : IntervalIntegrable (lakeWallDensity a b) (volume : Measure ℝ) 0 Real.pi :=
    (continuous_lakeWallDensity ha hb).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (lakeWallDensity a b) (volume : Measure ℝ) Real.pi
      (2 * Real.pi) :=
    (continuous_lakeWallDensity ha hb).intervalIntegrable Real.pi (2 * Real.pi)
  have hsecond : ∫ α in Real.pi..(2 * Real.pi), lakeWallDensity a b α = 1 / 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := lakeWallDensity a b)
      (a := 0) (b := Real.pi) (2 * Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hcomp
    simp_rw [lakeWallDensity_two_pi_sub] at hcomp
    rw [← hcomp, integral_lakeWallDensity_zero_pi ha hb]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_lakeWallDensity_zero_pi ha hb, hsecond]
  norm_num

/-- Total probability normalization $\int_{-\pi}^{\pi} f(\alpha)\,d\alpha = 1$. -/
theorem integral_lakeWallDensity_neg_pi_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (-Real.pi)..Real.pi, lakeWallDensity a b α = 1 := by
  have hper := (lakeWallDensity_periodic a b).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
  rw [hper, integral_lakeWallDensity_zero_two_pi ha hb]

/-- Global lower bound $b / (2\pi a) \le f(\alpha)$ for $a > b > 0$. -/
theorem lakeWallDensity_ge_min {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    b / (2 * Real.pi * a) ≤ lakeWallDensity a b α := by
  have ha : 0 < a := lt_trans hb hba
  have hhi := (speed_sq_bounds hb hba α).2
  have hdiv := div_le_div_of_nonneg_left (mul_pos ha hb).le
    (mul_pos Real.two_pi_pos (speed_radicand_pos ha hb α))
    (by nlinarith [Real.two_pi_pos] :
      2 * Real.pi * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) ≤ 2 * Real.pi * a ^ 2)
  have heq : a * b / (2 * Real.pi * a ^ 2) = b / (2 * Real.pi * a) := by
    field_simp [ha.ne', Real.pi_ne_zero]
  rw [lakeWallDensity_def]; linarith

/-- Minimum density $f(\pi/2) = b / (2\pi a)$ at the co-vertex $\alpha = \pi/2$. -/
theorem lakeWallDensity_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lakeWallDensity a b (Real.pi / 2) = b / (2 * Real.pi * a) := by
  rw [lakeWallDensity_def, speed_radicand_pi_div_two]; field_simp [ha.ne', Real.pi_ne_zero]

/-- Minimum density $f(3\pi/2) = b / (2\pi a)$ at the co-vertex $\alpha = 3\pi/2$. -/
theorem lakeWallDensity_three_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lakeWallDensity a b (3 * Real.pi / 2) = b / (2 * Real.pi * a) := by
  rw [lakeWallDensity_def, speed_radicand_three_pi_div_two]; field_simp [ha.ne', Real.pi_ne_zero]

/-- Global upper bound $f(\alpha) \le a / (2\pi b)$ for $a > b > 0$. -/
theorem lakeWallDensity_le_max {a b : ℝ} (hb : 0 < b) (hba : b < a) (α : ℝ) :
    lakeWallDensity a b α ≤ a / (2 * Real.pi * b) := by
  have ha : 0 < a := lt_trans hb hba
  have hlo := (speed_sq_bounds hb hba α).1
  have hdiv := div_le_div_of_nonneg_left (mul_pos ha hb).le
    (mul_pos Real.two_pi_pos (sq_pos_of_pos hb))
    (by nlinarith [Real.two_pi_pos] :
      2 * Real.pi * b ^ 2 ≤ 2 * Real.pi * (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2))
  have heq : a * b / (2 * Real.pi * b ^ 2) = a / (2 * Real.pi * b) := by
    field_simp [hb.ne', Real.pi_ne_zero]
  rw [lakeWallDensity_def]; linarith

/-- Maximum density $f(0) = a / (2\pi b)$ at the vertex $\alpha = 0$. -/
theorem lakeWallDensity_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lakeWallDensity a b 0 = a / (2 * Real.pi * b) := by
  rw [lakeWallDensity_def, speed_radicand_zero]; field_simp [hb.ne', Real.pi_ne_zero]

/-- Maximum density $f(\pi) = a / (2\pi b)$ at the vertex $\alpha = \pi$. -/
theorem lakeWallDensity_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lakeWallDensity a b Real.pi = a / (2 * Real.pi * b) := by
  rw [lakeWallDensity_def, speed_radicand_pi]; field_simp [hb.ne', Real.pi_ne_zero]

/-- Ratio $f(0) / f(\pi/2) = (a / b)^2$ of the maximum to minimum wall accumulation density. -/
theorem lakeWallDensity_max_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lakeWallDensity a b 0 / lakeWallDensity a b (Real.pi / 2) = (a / b) ^ 2 := by
  rw [lakeWallDensity_zero ha hb, lakeWallDensity_pi_div_two ha hb]
  field_simp [ha.ne', hb.ne', Real.pi_ne_zero]

end StationaryDensity

end Papers.arxiv_2409_04950
