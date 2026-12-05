module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Symmetry Reduction, Integral Conservation Laws, and Weak Contour Balance Laws

This module formalizes the radial symmetry reduction, integral conservation laws, and weak contour
integral balance laws of Kunik, Kolb, Müller, and Thein (`arXiv:2402.12857v1`, Section 2 and
Section 4.1), under standard Lean axioms.

## Main declarations

* `radialUnitNormal`, `radialPressure`, `radialVelocityField`,
  `continuousAt_radialVelocityField_zero_iff`: the radially symmetric multi-dimensional ansatz
  `p̃(t, x) = p(t, ‖x‖)`, `u(t, x) = (u(t, ‖x‖) / ‖x‖) x`, outer radial unit normal `n = x / ‖x‖`,
  and equivalence between continuity of `u(t, ·)` at the origin and `lim_{r ↘ 0} u(t, r) = 0`.
* `IsClassicalRadialEulerOn`, `IsTransformedRadialEulerOn`,
  `isClassicalRadialEulerOn_iff_transformed`, `isClassicalRadialEulerOn_two_iff`,
  `isClassicalEulerSolutionOn_radial_iff`: the quasi-1D radial Euler equations in general space
  dimension `d`, equivalence with the transformed `(a, b, c)` system, specialization to `d = 2`,
  and equivalence between smooth multi-dimensional radial Euler solutions and quasi-1D solutions.
* `polar_full_circle_integral`, `polar_upper_semicircle_sin_integral`,
  `integral_energy_conservation`, `integral_momentum_conservation`,
  `radialEuler_of_integral_conservation`: polar angular identities, integral energy and momentum
  conservation laws on disks and upper half-disks, and recovery of the PDE system by
  differentiating with respect to `R > 0`.
* `contourFormIntegral`, `eulerEnergyContourIntegral`, `eulerMomentumContourIntegral`,
  `verticallySimpleDomain`, `verticallySimpleBoundaryIntegral`, `weak_contour_energy_balance`,
  `weak_contour_momentum_balance`, `stationary_isClassicalRadialEulerOn`: weak contour balance
  laws on vertically simple domains and non-degenerate stationary solution instantiation.

## Source correspondence

* `introduction_eq.tex` `\eqref{rad}`, `\eqref{zeroboundary}` (lines 83–106) and `num_res.tex`
  lines 78–86: `radialUnitNormal`, `radialPressure`, `radialVelocityField`,
  `norm_sq_radialVelocityField`, `inner_radialVelocityField_radialUnitNormal`,
  `continuousAt_radialVelocityField_zero_iff`.
* `introduction_eq.tex` `\eqref{energy_int}`, `\eqref{momentum_int}`, `\eqref{ultra_rad1}`
  (lines 110–171) and `num_res.tex` `\eqref{radsys}` (lines 18–54): `IsClassicalRadialEulerOn`,
  `IsTransformedRadialEulerOn`, `isClassicalRadialEulerOn_iff_transformed`,
  `isClassicalRadialEulerOn_two_iff`, `isClassicalEulerSolutionOn_radial_iff`,
  `integral_energy_conservation`, `integral_momentum_conservation`,
  `radialEuler_of_integral_conservation`.
* `introduction_eq.tex` `\eqref{weak_contour}` (lines 206–218): `contourFormIntegral`,
  `eulerEnergyContourIntegral`, `eulerMomentumContourIntegral`, `verticallySimpleDomain`,
  `verticallySimpleBoundaryIntegral`, `verticallySimpleBoundaryIntegral_eq_double_integral`,
  `weak_contour_energy_balance`, `weak_contour_momentum_balance`,
  `stationary_weak_contour_momentum_value`.
-/

public section

namespace Papers.arxiv_2402_12857

open Set Filter MeasureTheory
open scoped Topology Interval

/-! ### 1. Radially symmetric ansatz and origin boundary condition -/

/-- Outer unit normal vector field `n(x) = ‖x‖⁻¹ • x` on spheres centered at the origin. -/
noncomputable def radialUnitNormal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x

lemma radialUnitNormal_def {d : ℕ} :
    radialUnitNormal (d := d) = fun x ↦ ‖x‖⁻¹ • x := by rfl

@[simp] lemma radialUnitNormal_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialUnitNormal x = ‖x‖⁻¹ • x := by rfl

lemma radialUnitNormal_zero {d : ℕ} :
    radialUnitNormal (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [radialUnitNormal_apply]

/-- For `x ≠ 0`, `radialUnitNormal x` has unit Euclidean norm. -/
theorem norm_radialUnitNormal {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialUnitNormal x‖ = 1 := by
  rw [radialUnitNormal_apply, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Radially symmetric multi-dimensional pressure field `p̃(t, x) = p(t, ‖x‖)`. -/
noncomputable def radialPressure {d : ℕ} (p : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := p t ‖x‖

lemma radialPressure_def {d : ℕ} (p : ℝ → ℝ → ℝ) :
    radialPressure (d := d) p = fun t x ↦ p t ‖x‖ := by rfl

@[simp] lemma radialPressure_apply {d : ℕ} (p : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : radialPressure p t x = p t ‖x‖ := by rfl

/-- Radially symmetric multi-dimensional spatial four-velocity field
`u(t, x) = (u(t, ‖x‖) / ‖x‖) • x`. -/
noncomputable def radialVelocityField {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (u t ‖x‖ / ‖x‖) • x

lemma radialVelocityField_def {d : ℕ} (u : ℝ → ℝ → ℝ) :
    radialVelocityField (d := d) u = fun t x ↦ (u t ‖x‖ / ‖x‖) • x := by rfl

@[simp] lemma radialVelocityField_apply {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : radialVelocityField u t x = (u t ‖x‖ / ‖x‖) • x := by rfl

lemma radialVelocityField_zero {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ) :
    radialVelocityField u t (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [radialVelocityField_apply]

theorem radialVelocityField_eq_smul_radialUnitNormal {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField u t x = u t ‖x‖ • radialUnitNormal x := by
  rw [radialVelocityField_apply, radialUnitNormal_apply, smul_smul, div_eq_mul_inv]

/-- Representation of the radially symmetric spatial four-velocity in terms of the bounded
radial three-velocity `v(t, r)`. -/
theorem radialVelocityField_unboundedVelocity {d : ℕ} (v : ℝ → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun τ r ↦ unboundedVelocity (v τ r)) t x =
      (v t ‖x‖ / Real.sqrt (1 - (v t ‖x‖) ^ 2) / ‖x‖) • x := by
  rw [radialVelocityField_apply, unboundedVelocity_apply]

/-- For `x ≠ 0`, `‖radialVelocityField u t x‖ = |u t ‖x‖|`. -/
theorem norm_radialVelocityField {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialVelocityField u t x‖ = |u t ‖x‖| := by
  rw [radialVelocityField_eq_smul_radialUnitNormal, norm_smul, norm_radialUnitNormal hx,
    Real.norm_eq_abs, mul_one]

/-- For `x ≠ 0`, `‖radialVelocityField u t x‖² = u(t, ‖x‖)²`. -/
theorem norm_sq_radialVelocityField {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialVelocityField u t x‖ ^ 2 = (u t ‖x‖) ^ 2 := by
  rw [norm_radialVelocityField u t hx, sq_abs]

/-- For `x ≠ 0`, the inner product of `radialVelocityField u t x` with `radialUnitNormal x`
recovers the scalar radial profile `u(t, ‖x‖)`. -/
theorem inner_radialVelocityField_radialUnitNormal {d : ℕ} (u : ℝ → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    @inner ℝ _ _ (radialVelocityField u t x) (radialUnitNormal x) = u t ‖x‖ := by
  rw [radialVelocityField_eq_smul_radialUnitNormal, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_radialUnitNormal hx]
  ring

/-- Continuity of the radial velocity vector field at the origin `x = 0` in dimension `d ≥ 1` is
equivalent to the one-sided origin boundary condition `lim_{r ↘ 0} u(t, r) = 0`. -/
theorem continuousAt_radialVelocityField_zero_iff {d : ℕ} [NeZero d] (u : ℝ → ℝ → ℝ) (t : ℝ) :
    ContinuousAt (radialVelocityField (d := d) u t) 0 ↔ Tendsto (u t) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hcont
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h1 : Continuous (fun r : ℝ ↦ r • e₀) := continuous_id.smul continuous_const
    have hcurve : Tendsto (fun r : ℝ ↦ r • e₀) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun r : ℝ ↦ @inner ℝ _ _ (radialVelocityField u t (r • e₀)) e₀)
        (𝓝[>] 0) (𝓝 0) := by
      have hci : ContinuousAt (fun x ↦ @inner ℝ _ _ (radialVelocityField u t x) e₀) 0 :=
        hcont.inner continuousAt_const
      simpa [Function.comp_def] using hci.tendsto.comp hcurve
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hnr : ‖r • e₀‖ = r := by rw [norm_smul, he₀, Real.norm_of_nonneg hr.le, mul_one]
    simp only [radialVelocityField_apply, hnr, smul_smul, div_mul_cancel₀ _ hr.ne',
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
  · intro htend
    rw [ContinuousAt, radialVelocityField_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_lt := hball hpos
        (by simpa [Real.dist_eq, abs_of_pos hpos, dist_zero_right] using hx)
      rw [dist_zero_right, norm_radialVelocityField u t hx0]
      simpa [Real.dist_eq] using hu_lt

/-- When `r ↦ u(t, r)` is continuous at `0`, `radialVelocityField u t` is continuous at `0` if
and only if `u(t, 0) = 0`. -/
theorem continuousAt_radialVelocityField_zero_iff_eq_zero {d : ℕ} [NeZero d] (u : ℝ → ℝ → ℝ)
    (t : ℝ) (hu0 : ContinuousAt (u t) 0) :
    ContinuousAt (radialVelocityField (d := d) u t) 0 ↔ u t 0 = 0 := by
  rw [continuousAt_radialVelocityField_zero_iff]
  exact ⟨tendsto_nhds_unique (hu0.tendsto.mono_left nhdsWithin_le_nhds),
    fun h0 ↦ by simpa [h0] using hu0.tendsto.mono_left nhdsWithin_le_nhds⟩

/-! ### 2. Quasi-1D radial Euler PDE and smooth multi-D equivalence -/

/-- Classical solution of the quasi-1D radially symmetric ultra-relativistic Euler system in space
dimension `d` on a region `Q ⊆ ℝ × ℝ` in primitive variables `(p, u)`. -/
def IsClassicalRadialEulerOn (d : ℕ) (Q : Set (ℝ × ℝ)) (p u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, (t, x) ∈ Q →
    0 < x ∧ 0 < p t x ∧
    DifferentiableAt ℝ (fun τ ↦ p τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ p t ξ) x ∧
    DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ u t ξ) x ∧
    deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * (p τ x * (3 + 4 * (u τ x) ^ 2))) t +
      deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (4 * p t ξ * u t ξ * Real.sqrt (1 + (u t ξ) ^ 2))) x =
        0 ∧
    deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * (4 * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2))) t +
      deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p t ξ * (1 + 4 * (u t ξ) ^ 2))) x =
        ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * p t x

@[simp]
lemma isClassicalRadialEulerOn_iff {d : ℕ} {Q : Set (ℝ × ℝ)} {p u : ℝ → ℝ → ℝ} :
    IsClassicalRadialEulerOn d Q p u ↔
      ∀ t x, (t, x) ∈ Q →
        0 < x ∧ 0 < p t x ∧
        DifferentiableAt ℝ (fun τ ↦ p τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ p t ξ) x ∧
        DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ u t ξ) x ∧
        deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * (p τ x * (3 + 4 * (u τ x) ^ 2))) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) *
            (4 * p t ξ * u t ξ * Real.sqrt (1 + (u t ξ) ^ 2))) x = 0 ∧
        deriv (fun τ ↦ x ^ ((d : ℤ) - 1) *
          (4 * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2))) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p t ξ * (1 + 4 * (u t ξ) ^ 2))) x =
            ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * p t x := Iff.rfl

/-- Classical solution of the transformed quasi-1D radially symmetric Euler system in variables
`(a, b)` with `|b| < a` and auxiliary flux `c(a, b) = auxFlux a b`. -/
def IsTransformedRadialEulerOn (d : ℕ) (Q : Set (ℝ × ℝ)) (a b : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, (t, x) ∈ Q →
    0 < x ∧ |b t x| < a t x ∧
    DifferentiableAt ℝ (fun τ ↦ a τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ a t ξ) x ∧
    DifferentiableAt ℝ (fun τ ↦ b τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ b t ξ) x ∧
    deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * a τ x) t +
      deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * b t ξ) x = 0 ∧
    deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * b τ x) t +
      deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * auxFlux (a t ξ) (b t ξ)) x =
        ((d : ℝ) - 1) / 2 * x ^ ((d : ℤ) - 2) * (a t x - auxFlux (a t x) (b t x))

@[simp]
lemma isTransformedRadialEulerOn_iff {d : ℕ} {Q : Set (ℝ × ℝ)} {a b : ℝ → ℝ → ℝ} :
    IsTransformedRadialEulerOn d Q a b ↔
      ∀ t x, (t, x) ∈ Q →
        0 < x ∧ |b t x| < a t x ∧
        DifferentiableAt ℝ (fun τ ↦ a τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ a t ξ) x ∧
        DifferentiableAt ℝ (fun τ ↦ b τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ b t ξ) x ∧
        deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * a τ x) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * b t ξ) x = 0 ∧
        deriv (fun τ ↦ x ^ ((d : ℤ) - 1) * b τ x) t +
          deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * auxFlux (a t ξ) (b t ξ)) x =
            ((d : ℝ) - 1) / 2 * x ^ ((d : ℤ) - 2) * (a t x - auxFlux (a t x) (b t x)) := Iff.rfl

/-- At `d = 2`, `IsClassicalRadialEulerOn 2 Q p u` agrees identically with the 2D radial system
`∂_t(x p (3 + 4u²)) + ∂_x(4 x p u √(1 + u²)) = 0` and
`∂_t(4 x p u √(1 + u²)) + ∂_x(x p (1 + 4u²)) = p`. -/
theorem isClassicalRadialEulerOn_two_iff {Q : Set (ℝ × ℝ)} {p u : ℝ → ℝ → ℝ} :
    IsClassicalRadialEulerOn 2 Q p u ↔
      ∀ t x, (t, x) ∈ Q →
        0 < x ∧ 0 < p t x ∧
        DifferentiableAt ℝ (fun τ ↦ p τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ p t ξ) x ∧
        DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ u t ξ) x ∧
        deriv (fun τ ↦ x * p τ x * (3 + 4 * (u τ x) ^ 2)) t +
          deriv (fun ξ ↦ 4 * ξ * p t ξ * u t ξ * Real.sqrt (1 + (u t ξ) ^ 2)) x = 0 ∧
        deriv (fun τ ↦ 4 * x * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2)) t +
          deriv (fun ξ ↦ ξ * p t ξ * (1 + 4 * (u t ξ) ^ 2)) x = p t x := by
  rw [isClassicalRadialEulerOn_iff]
  refine forall₂_congr fun t x ↦ imp_congr_right fun _ ↦ ?_
  have he1 : (fun τ ↦ x ^ (((2 : ℕ) : ℤ) - 1) * (p τ x * (3 + 4 * (u τ x) ^ 2))) =
      fun τ ↦ x * p τ x * (3 + 4 * (u τ x) ^ 2) := by ext τ; norm_num; ring
  have he2 : (fun ξ ↦ ξ ^ (((2 : ℕ) : ℤ) - 1) *
      (4 * p t ξ * u t ξ * Real.sqrt (1 + (u t ξ) ^ 2))) =
      fun ξ ↦ 4 * ξ * p t ξ * u t ξ * Real.sqrt (1 + (u t ξ) ^ 2) := by ext ξ; norm_num; ring
  have hm1 : (fun τ ↦ x ^ (((2 : ℕ) : ℤ) - 1) *
      (4 * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2))) =
      fun τ ↦ 4 * x * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2) := by ext τ; norm_num; ring
  have hm2 : (fun ξ ↦ ξ ^ (((2 : ℕ) : ℤ) - 1) * (p t ξ * (1 + 4 * (u t ξ) ^ 2))) =
      fun ξ ↦ ξ * p t ξ * (1 + 4 * (u t ξ) ^ 2) := by ext ξ; norm_num; ring
  have hrhs : (((2 : ℕ) : ℝ) - 1) * x ^ (((2 : ℕ) : ℤ) - 2) * p t x = p t x := by norm_num
  rw [he1, he2, hm1, hm2, hrhs]

private lemma differentiableAt_stateTransform_1 {p u : ℝ → ℝ} {s : ℝ}
    (hp : DifferentiableAt ℝ p s) (hu : DifferentiableAt ℝ u s) :
    DifferentiableAt ℝ (fun τ ↦ (stateTransform (p τ) (u τ)).1) s := by
  simp only [stateTransform_fst]
  exact hp.fun_mul ((differentiableAt_const 3).fun_add
    ((differentiableAt_const 4).fun_mul (hu.fun_pow 2)))

private lemma differentiableAt_stateTransform_2 {p u : ℝ → ℝ} {s : ℝ}
    (hp : DifferentiableAt ℝ p s) (hu : DifferentiableAt ℝ u s) :
    DifferentiableAt ℝ (fun τ ↦ (stateTransform (p τ) (u τ)).2) s := by
  simp only [stateTransform_snd]
  have hrad : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (1 + (u τ) ^ 2)) s :=
    ((differentiableAt_const 1).fun_add (hu.fun_pow 2)).sqrt (by positivity : (0 : ℝ) < _).ne'
  exact (((differentiableAt_const 4).fun_mul hp).fun_mul hu).fun_mul hrad

private lemma differentiableAt_invStatePressure {a b : ℝ → ℝ} {s : ℝ}
    (hab : |b s| < a s) (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) :
    DifferentiableAt ℝ (fun τ ↦ invStatePressure (a τ) (b τ)) s := by
  simp only [invStatePressure_apply]
  have hdisc : DifferentiableAt ℝ (fun τ ↦ 4 * (a τ) ^ 2 - 3 * (b τ) ^ 2) s :=
    ((differentiableAt_const 4).fun_mul (ha.fun_pow 2)).fun_sub
      ((differentiableAt_const 3).fun_mul (hb.fun_pow 2))
  exact ((hdisc.sqrt (four_sq_sub_three_sq_pos hab).ne').fun_sub ha).div_const 3

private lemma differentiableAt_invStateVelocity {a b : ℝ → ℝ} {s : ℝ}
    (hab : |b s| < a s) (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) :
    DifferentiableAt ℝ (fun τ ↦ invStateVelocity (a τ) (b τ)) s := by
  simp only [invStateVelocity_apply]
  have hp := differentiableAt_invStatePressure hab ha hb
  have hden_pos := four_mul_invStatePressure_pos hab
  have hden : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (4 * invStatePressure (a τ) (b τ) *
      (invStatePressure (a τ) (b τ) + a τ))) s :=
    (((differentiableAt_const 4).fun_mul hp).fun_mul (hp.fun_add ha)).sqrt hden_pos.ne'
  exact hb.fun_div hden (Real.sqrt_pos.mpr hden_pos).ne'

/-- Equivalence between primitive and transformed classical quasi-1D radial Euler solutions on any
open spacetime domain `Q ⊆ ℝ × ℝ`. -/
theorem isClassicalRadialEulerOn_iff_transformed (d : ℕ) {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q)
    (p u : ℝ → ℝ → ℝ) :
    IsClassicalRadialEulerOn d Q p u ↔
      IsTransformedRadialEulerOn d Q (fun t x ↦ (stateTransform (p t x) (u t x)).1)
        (fun t x ↦ (stateTransform (p t x) (u t x)).2) := by
  constructor
  · intro h t x htx
    obtain ⟨hx, hp, hpt, hpx, hut, hux, he, hm⟩ := h t x htx
    have hab : |(stateTransform (p t x) (u t x)).2| < (stateTransform (p t x) (u t x)).1 :=
      mem_transformedStateSpace_iff.mp (stateTransform_mem_transformedStateSpace (u := u t x) hp)
    have hnhds_x : (fun ξ ↦ (t, ξ)) ⁻¹' Q ∈ 𝓝 x :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
    have hflux_eq : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) *
        auxFlux ((stateTransform (p t ξ) (u t ξ)).1) ((stateTransform (p t ξ) (u t ξ)).2)) =ᶠ[𝓝 x]
        (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p t ξ * (1 + 4 * (u t ξ) ^ 2))) := by
      filter_upwards [hnhds_x] with ξ hξ; rw [auxFlux_stateTransform (h t ξ hξ).2.1]
    have hsrc : ((d : ℝ) - 1) / 2 * x ^ ((d : ℤ) - 2) *
        ((stateTransform (p t x) (u t x)).1 -
          auxFlux (stateTransform (p t x) (u t x)).1 (stateTransform (p t x) (u t x)).2) =
        ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * p t x := by
      linarith [congrArg (((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * ·)
        (half_sub_auxFlux_stateTransform (u := u t x) hp)]
    refine ⟨hx, hab, differentiableAt_stateTransform_1 hpt hut,
      differentiableAt_stateTransform_1 hpx hux, differentiableAt_stateTransform_2 hpt hut,
      differentiableAt_stateTransform_2 hpx hux, ?_, ?_⟩
    · simp only [stateTransform_fst, stateTransform_snd]; exact he
    · dsimp only; rw [hflux_eq.deriv_eq, hsrc]; simp only [stateTransform_snd]; exact hm
  · intro h t x htx
    obtain ⟨hx, hab, hat, hax, hbt, hbx, he, hm⟩ := h t x htx
    dsimp only at hab hat hax hbt hbx he hm
    have hp_all : ∀ τ ξ, (τ, ξ) ∈ Q → 0 < p τ ξ := fun τ ξ hτξ ↦ by
      have hab' : |(stateTransform (p τ ξ) (u τ ξ)).2| < (stateTransform (p τ ξ) (u τ ξ)).1 :=
        (h τ ξ hτξ).2.1
      rw [stateTransform_fst] at hab'
      nlinarith [(abs_nonneg _).trans_lt hab', (by positivity : (0 : ℝ) < 3 + 4 * (u τ ξ) ^ 2)]
    have hp : 0 < p t x := hp_all t x htx
    have hnhds_t : (fun τ ↦ (τ, x)) ⁻¹' Q ∈ 𝓝 t :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
    have hnhds_x : (fun ξ ↦ (t, ξ)) ⁻¹' Q ∈ 𝓝 x :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
    have hinv_p : ∀ {p₀ u₀ : ℝ}, 0 < p₀ →
        invStatePressure (stateTransform p₀ u₀).1 (stateTransform p₀ u₀).2 = p₀ :=
      fun {p₀ u₀} hp₀ ↦ by
        simpa only [invStateTransform_fst] using
          congrArg Prod.fst (invStateTransform_stateTransform (u := u₀) hp₀)
    have hinv_u : ∀ {p₀ u₀ : ℝ}, 0 < p₀ →
        invStateVelocity (stateTransform p₀ u₀).1 (stateTransform p₀ u₀).2 = u₀ :=
      fun {p₀ u₀} hp₀ ↦ by
        simpa only [invStateTransform_snd] using
          congrArg Prod.snd (invStateTransform_stateTransform (u := u₀) hp₀)
    have hpt_eq : (fun τ ↦ invStatePressure ((stateTransform (p τ x) (u τ x)).1)
        ((stateTransform (p τ x) (u τ x)).2)) =ᶠ[𝓝 t] (fun τ ↦ p τ x) :=
      eventually_of_mem hnhds_t fun τ hτ ↦ hinv_p (hp_all τ x hτ)
    have hut_eq : (fun τ ↦ invStateVelocity ((stateTransform (p τ x) (u τ x)).1)
        ((stateTransform (p τ x) (u τ x)).2)) =ᶠ[𝓝 t] (fun τ ↦ u τ x) :=
      eventually_of_mem hnhds_t fun τ hτ ↦ hinv_u (hp_all τ x hτ)
    have hpx_eq : (fun ξ ↦ invStatePressure ((stateTransform (p t ξ) (u t ξ)).1)
        ((stateTransform (p t ξ) (u t ξ)).2)) =ᶠ[𝓝 x] (fun ξ ↦ p t ξ) :=
      eventually_of_mem hnhds_x fun ξ hξ ↦ hinv_p (hp_all t ξ hξ)
    have hux_eq : (fun ξ ↦ invStateVelocity ((stateTransform (p t ξ) (u t ξ)).1)
        ((stateTransform (p t ξ) (u t ξ)).2)) =ᶠ[𝓝 x] (fun ξ ↦ u t ξ) :=
      eventually_of_mem hnhds_x fun ξ hξ ↦ hinv_u (hp_all t ξ hξ)
    have hflux_eq : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) *
        auxFlux ((stateTransform (p t ξ) (u t ξ)).1) ((stateTransform (p t ξ) (u t ξ)).2)) =ᶠ[𝓝 x]
        (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p t ξ * (1 + 4 * (u t ξ) ^ 2))) :=
      eventually_of_mem hnhds_x fun ξ hξ ↦ by
        dsimp only; rw [auxFlux_stateTransform (u := u t ξ) (hp_all t ξ hξ)]
    have hsrc : ((d : ℝ) - 1) / 2 * x ^ ((d : ℤ) - 2) *
        ((stateTransform (p t x) (u t x)).1 -
          auxFlux (stateTransform (p t x) (u t x)).1 (stateTransform (p t x) (u t x)).2) =
        ((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * p t x := by
      linarith [congrArg (((d : ℝ) - 1) * x ^ ((d : ℤ) - 2) * ·)
        (half_sub_auxFlux_stateTransform (u := u t x) hp)]
    refine ⟨hx, hp,
      (differentiableAt_invStatePressure hab hat hbt).congr_of_eventuallyEq hpt_eq.symm,
      (differentiableAt_invStatePressure hab hax hbx).congr_of_eventuallyEq hpx_eq.symm,
      (differentiableAt_invStateVelocity hab hat hbt).congr_of_eventuallyEq hut_eq.symm,
      (differentiableAt_invStateVelocity hab hax hbx).congr_of_eventuallyEq hux_eq.symm, ?_, ?_⟩
    · simp only [stateTransform_fst, stateTransform_snd] at he; exact he
    · rw [← hflux_eq.deriv_eq, ← hsrc]; simpa only [stateTransform_snd] using hm

/-- Any solution `(a, b)` of `IsTransformedRadialEulerOn d Q a b` on an open set `Q` maps via
`invStateTransform` to a solution of `IsClassicalRadialEulerOn d Q`. -/
theorem IsTransformedRadialEulerOn.invStateTransform {d : ℕ} {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q)
    {a b : ℝ → ℝ → ℝ} (h : IsTransformedRadialEulerOn d Q a b) :
    IsClassicalRadialEulerOn d Q (fun t x ↦ invStatePressure (a t x) (b t x))
      (fun t x ↦ invStateVelocity (a t x) (b t x)) := by
  rw [isClassicalRadialEulerOn_iff_transformed d hQ]
  intro t x htx
  obtain ⟨hx, hab, hat, hax, hbt, hbx, he, hm⟩ := h t x htx
  have hnhds_t : (fun τ ↦ (τ, x)) ⁻¹' Q ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
  have hnhds_x : (fun ξ ↦ (t, ξ)) ⁻¹' Q ∈ 𝓝 x :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
  have heq_xy := stateTransform_invStateTransform hab
  have ha_t : (fun τ ↦ (stateTransform (invStatePressure (a τ x) (b τ x))
      (invStateVelocity (a τ x) (b τ x))).1) =ᶠ[𝓝 t] (fun τ ↦ a τ x) :=
    eventually_of_mem hnhds_t fun τ hτ ↦
      congrArg Prod.fst (stateTransform_invStateTransform (h τ x hτ).2.1)
  have hb_t : (fun τ ↦ (stateTransform (invStatePressure (a τ x) (b τ x))
      (invStateVelocity (a τ x) (b τ x))).2) =ᶠ[𝓝 t] (fun τ ↦ b τ x) :=
    eventually_of_mem hnhds_t fun τ hτ ↦
      congrArg Prod.snd (stateTransform_invStateTransform (h τ x hτ).2.1)
  have ha_x : (fun ξ ↦ (stateTransform (invStatePressure (a t ξ) (b t ξ))
      (invStateVelocity (a t ξ) (b t ξ))).1) =ᶠ[𝓝 x] (fun ξ ↦ a t ξ) :=
    eventually_of_mem hnhds_x fun ξ hξ ↦
      congrArg Prod.fst (stateTransform_invStateTransform (h t ξ hξ).2.1)
  have hb_x : (fun ξ ↦ (stateTransform (invStatePressure (a t ξ) (b t ξ))
      (invStateVelocity (a t ξ) (b t ξ))).2) =ᶠ[𝓝 x] (fun ξ ↦ b t ξ) :=
    eventually_of_mem hnhds_x fun ξ hξ ↦
      congrArg Prod.snd (stateTransform_invStateTransform (h t ξ hξ).2.1)
  have he_t : (fun τ ↦ x ^ ((d : ℤ) - 1) * (stateTransform (invStatePressure (a τ x) (b τ x))
      (invStateVelocity (a τ x) (b τ x))).1) =ᶠ[𝓝 t] (fun τ ↦ x ^ ((d : ℤ) - 1) * a τ x) :=
    EventuallyEq.fun_mul EventuallyEq.rfl ha_t
  have he_x : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (stateTransform (invStatePressure (a t ξ) (b t ξ))
      (invStateVelocity (a t ξ) (b t ξ))).2) =ᶠ[𝓝 x] (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * b t ξ) :=
    EventuallyEq.fun_mul EventuallyEq.rfl hb_x
  have hm_t : (fun τ ↦ x ^ ((d : ℤ) - 1) * (stateTransform (invStatePressure (a τ x) (b τ x))
      (invStateVelocity (a τ x) (b τ x))).2) =ᶠ[𝓝 t] (fun τ ↦ x ^ ((d : ℤ) - 1) * b τ x) :=
    EventuallyEq.fun_mul EventuallyEq.rfl hb_t
  have hm_x : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * auxFlux
      (stateTransform (invStatePressure (a t ξ) (b t ξ)) (invStateVelocity (a t ξ) (b t ξ))).1
      (stateTransform (invStatePressure (a t ξ) (b t ξ)) (invStateVelocity (a t ξ) (b t ξ))).2)
      =ᶠ[𝓝 x] (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * auxFlux (a t ξ) (b t ξ)) :=
    (ha_x.and hb_x).mono fun ξ ⟨hξa, hξb⟩ ↦
      congrArg (ξ ^ ((d : ℤ) - 1) * ·) (congrArg₂ auxFlux hξa hξb)
  refine ⟨hx, by dsimp only; rw [heq_xy]; exact hab, hat.congr_of_eventuallyEq ha_t,
    hax.congr_of_eventuallyEq ha_x, hbt.congr_of_eventuallyEq hb_t,
    hbx.congr_of_eventuallyEq hb_x, ?_, ?_⟩
  · dsimp only; rw [he_t.deriv_eq, he_x.deriv_eq]; exact he
  · dsimp only; rw [hm_t.deriv_eq, hm_x.deriv_eq, heq_xy]; exact hm

private lemma euclidean_norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ k : Fin d, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma hasDerivAt_coordLine_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k j : Fin d)
    (s : ℝ) : HasDerivAt (fun τ ↦ coordLine x k τ j) (if j = k then 1 else 0) s := by
  by_cases hjk : j = k
  · subst hjk; simpa [coordLine_apply_same] using hasDerivAt_id' s
  · simpa [coordLine_apply_ne x hjk, hjk] using hasDerivAt_const s (x j)

private lemma hasDerivAt_norm_coordLine {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (k : Fin d) : HasDerivAt (fun s ↦ ‖coordLine x k s‖) (x k / ‖x‖) (x k) := by
  have hself : coordLine x k (x k) = x := coordLine_self x k
  have hc : HasDerivAt (coordLine x k) (EuclideanSpace.single k 1) (x k) := by
    simpa using (hasFDerivAt_coordLine x k (x k)).hasDerivAt
  have hnsq := hc.norm_sq
  have hinner : @inner ℝ _ _ (coordLine x k (x k)) (EuclideanSpace.single k 1) = x k := by
    rw [hself]; simp [EuclideanSpace.inner_single_right]
  rw [hinner] at hnsq
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt := hnsq.sqrt (by rw [hself]; exact pow_ne_zero 2 hr_pos.ne')
  have hval : 2 * x k / (2 * ‖x‖) = x k / ‖x‖ := by field_simp [hr_pos.ne']
  rw [hself, Real.sqrt_sq hr_pos.le, hval] at hsqrt
  exact hsqrt.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (coordLine x k s))).symm)

private lemma radial_zpow_deriv_identity {d : ℕ} {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g r) :
    deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * g ξ) r =
      r ^ ((d : ℤ) - 1) * (deriv g r + ((d : ℝ) - 1) * g r / r) := by
  have hz := hasDerivAt_zpow ((d : ℤ) - 1) r (Or.inl hr.ne')
  rw [(hz.fun_mul hg.hasDerivAt).deriv, zpow_sub_one₀ hr.ne']
  push_cast; field_simp [hr.ne']; ring

private lemma differentiableAt_partials_of_contDiffOn {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) U) {t x : ℝ} (htx : (t, x) ∈ U) :
    DifferentiableAt ℝ (fun τ ↦ f τ x) t ∧ DifferentiableAt ℝ (fun ξ ↦ f t ξ) x := by
  have hfd : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (hf.contDiffAt (hU.mem_nhds htx)).differentiableAt one_ne_zero
  have ht' := (hfd.hasFDerivAt.comp t
    ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt)).differentiableAt
  have hx' := (hfd.hasFDerivAt.comp x
    ((hasDerivAt_const x t).hasFDerivAt.prodMk (hasDerivAt_id' x).hasFDerivAt)).differentiableAt
  exact ⟨ht', hx'⟩

/-- Smooth radially symmetric fields `(radialPressure p, radialVelocityField u)` solve the
multi-dimensional ultra-relativistic Euler system on
`U = {(t, x) : x ≠ 0 ∧ (t, ‖x‖) ∈ Q}` if and only if `(p, u)` solves the quasi-1D radial Euler
system `IsClassicalRadialEulerOn d Q p u` (`d ≥ 1`). -/
theorem isClassicalEulerSolutionOn_radial_iff {d : ℕ} (hd : 1 ≤ d) {Q : Set (ℝ × ℝ)}
    (hQ_open : IsOpen Q) (hQ_pos : ∀ q ∈ Q, 0 < q.2) {p u : ℝ → ℝ → ℝ}
    (hp_c1 : ContDiffOn ℝ 1 (Function.uncurry p) Q)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) Q) (hp_pos : ∀ q ∈ Q, 0 < p q.1 q.2) :
    IsClassicalEulerSolutionOn
        {q : ℝ × EuclideanSpace ℝ (Fin d) | q.2 ≠ 0 ∧ (q.1, ‖q.2‖) ∈ Q}
        (radialPressure p) (radialVelocityField u) ↔ IsClassicalRadialEulerOn d Q p u := by
  let A : ℝ → ℝ → ℝ := fun τ ξ ↦ p τ ξ * (3 + 4 * (u τ ξ) ^ 2)
  let B : ℝ → ℝ → ℝ := fun τ ξ ↦ 4 * p τ ξ * u τ ξ * Real.sqrt (1 + (u τ ξ) ^ 2)
  let C : ℝ → ℝ → ℝ := fun τ ξ ↦ p τ ξ * (1 + 4 * (u τ ξ) ^ 2)
  let D : ℝ → ℝ → ℝ := fun τ ξ ↦ 4 * p τ ξ * (u τ ξ) ^ 2
  have hpointwise : ∀ t (x : EuclideanSpace ℝ (Fin d)), x ≠ 0 → (t, ‖x‖) ∈ Q →
      let r := ‖x‖
      (DifferentiableAt ℝ (fun τ ↦ energyDensity (radialPressure p τ x)
          (radialVelocityField u τ x)) t ∧
        (∀ k : Fin d, DifferentiableAt ℝ (fun s ↦ energyFlux
          (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) k) (x k)) ∧
        deriv (fun τ ↦ energyDensity (radialPressure p τ x) (radialVelocityField u τ x)) t +
          ∑ k : Fin d, deriv (fun s ↦ energyFlux (radialPressure p t (coordLine x k s))
            (radialVelocityField u t (coordLine x k s)) k) (x k) =
          r ^ (1 - (d : ℤ)) * (deriv (fun τ ↦ r ^ ((d : ℤ) - 1) * A τ r) t +
            deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * B t ξ) r)) ∧
      (∀ j : Fin d,
        DifferentiableAt ℝ (fun τ ↦ momentumDensity (radialPressure p τ x)
          (radialVelocityField u τ x) j) t ∧
        (∀ k : Fin d, DifferentiableAt ℝ (fun s ↦ momentumFlux
          (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) j k) (x k)) ∧
        deriv (fun τ ↦ momentumDensity (radialPressure p τ x) (radialVelocityField u τ x) j) t +
          ∑ k : Fin d, deriv (fun s ↦ momentumFlux (radialPressure p t (coordLine x k s))
            (radialVelocityField u t (coordLine x k s)) j k) (x k) =
          (x j / r) * r ^ (1 - (d : ℤ)) * (deriv (fun τ ↦ r ^ ((d : ℤ) - 1) * B τ r) t +
            deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * C t ξ) r -
            ((d : ℝ) - 1) * r ^ ((d : ℤ) - 2) * p t r)) := by
    intro t x hx htx
    set r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    have hr_ne : r ≠ 0 := hr.ne'
    have hsum_sq : ∑ k : Fin d, (x k) ^ 2 = r ^ 2 := (euclidean_norm_sq_eq_sum x).symm
    obtain ⟨hpt, hpr⟩ := differentiableAt_partials_of_contDiffOn hQ_open hp_c1 htx
    obtain ⟨hut, hur⟩ := differentiableAt_partials_of_contDiffOn hQ_open hu_c1 htx
    have hAt : DifferentiableAt ℝ (fun τ ↦ A τ r) t := by
      simpa only [stateTransform_fst] using differentiableAt_stateTransform_1 hpt hut
    have hBt : DifferentiableAt ℝ (fun τ ↦ B τ r) t := by
      simpa only [stateTransform_snd] using differentiableAt_stateTransform_2 hpt hut
    have hBr : DifferentiableAt ℝ (fun ξ ↦ B t ξ) r := by
      simpa only [stateTransform_snd] using differentiableAt_stateTransform_2 hpr hur
    have hDr : DifferentiableAt ℝ (fun ξ ↦ D t ξ) r :=
      ((differentiableAt_const 4).fun_mul hpr).fun_mul (hur.fun_pow 2)
    have hCr : DifferentiableAt ℝ (fun ξ ↦ C t ξ) r :=
      hpr.fun_mul ((differentiableAt_const 1).fun_add
        ((differentiableAt_const 4).fun_mul (hur.fun_pow 2)))
    have hderiv_C : deriv (fun ξ ↦ C t ξ) r =
        deriv (fun ξ ↦ p t ξ) r + deriv (fun ξ ↦ D t ξ) r := by
      rw [show (fun ξ ↦ C t ξ) = fun ξ ↦ p t ξ + D t ξ by ext ξ; simp only [C, D]; ring]
      exact deriv_add hpr hDr
    have hz_inv : r ^ (1 - (d : ℤ)) * r ^ ((d : ℤ) - 1) = 1 := by
      rw [← zpow_add₀ hr_ne]; norm_num
    have hz_m2 : r ^ (1 - (d : ℤ)) * r ^ ((d : ℤ) - 2) = r⁻¹ := by
      rw [← zpow_add₀ hr_ne, show (1 - (d : ℤ)) + ((d : ℤ) - 2) = -1 by ring, zpow_neg_one]
    have he_time_eq : (fun τ ↦ energyDensity (radialPressure p τ x)
        (radialVelocityField u τ x)) = fun τ ↦ A τ r := by
      ext τ; simp only [energyDensity_apply, radialPressure_apply,
        norm_sq_radialVelocityField u τ hx, A, r]; ring
    have he_space : ∀ k : Fin d,
        HasDerivAt (fun s ↦ energyFlux (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) k)
          (((deriv (fun ξ ↦ B t ξ) r * r - B t r) / r ^ 2) * (x k / r) * x k + B t r / r)
          (x k) := fun k ↦ by
      have hself := coordLine_self x k
      have hnorm_self : ‖coordLine x k (x k)‖ = r := by rw [hself]
      have hg : HasDerivAt (fun ξ ↦ B t ξ / ξ)
          ((deriv (fun ξ ↦ B t ξ) r * r - B t r * 1) / r ^ 2) ‖coordLine x k (x k)‖ := by
        rw [hnorm_self]; exact hBr.hasDerivAt.fun_div (hasDerivAt_id' r) hr_ne
      have hmul := (hg.comp (x k) (hasDerivAt_norm_coordLine hx k)).fun_mul (hasDerivAt_id' (x k))
      dsimp only [Function.comp_def] at hmul; rw [hnorm_self] at hmul
      have hne_nhds := (hasFDerivAt_coordLine x k (x k)).continuousAt.eventually_ne
        (by rw [hself]; exact hx)
      refine (hmul.congr_of_eventuallyEq ?_) |> fun h ↦ by convert h using 1; ring
      filter_upwards [hne_nhds] with s hs
      rw [energyFlux_apply, norm_sq_radialVelocityField u t hs]
      simp only [radialPressure_apply, radialVelocityField_apply, PiLp.smul_apply, smul_eq_mul,
        coordLine_apply_same, B]; ring
    have hm_time_eq : ∀ j : Fin d,
        (fun τ ↦ momentumDensity (radialPressure p τ x) (radialVelocityField u τ x) j) =
          fun τ ↦ (x j / r) * B τ r := fun j ↦ by
      ext τ; rw [momentumDensity_apply, norm_sq_radialVelocityField u τ hx]
      simp only [radialPressure_apply, radialVelocityField_apply, PiLp.smul_apply, smul_eq_mul,
        B, r]; ring
    have hm_space : ∀ j k : Fin d,
        HasDerivAt (fun s ↦ momentumFlux (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) j k)
          ((if j = k then deriv (fun ξ ↦ p t ξ) r * (x k / r) else 0) +
            ((deriv (fun ξ ↦ D t ξ) r * r ^ 2 - D t r * (2 * r)) / (r ^ 2) ^ 2) * (x k / r) *
              (x j * x k) +
            (D t r / r ^ 2) * ((if j = k then 1 else 0) * x k + x j)) (x k) := fun j k ↦ by
      have hself := coordLine_self x k
      have hnorm_self : ‖coordLine x k (x k)‖ = r := by rw [hself]
      have hφ : HasDerivAt (fun s ↦ ‖coordLine x k s‖) (x k / r) (x k) :=
        hasDerivAt_norm_coordLine hx k
      have hp_part : HasDerivAt (fun s ↦ if j = k then p t ‖coordLine x k s‖ else 0)
          (if j = k then deriv (fun ξ ↦ p t ξ) r * (x k / r) else 0) (x k) := by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]
          exact (show HasDerivAt (fun ξ ↦ p t ξ) _ ‖coordLine x k (x k)‖ by
            rw [hnorm_self]; exact hpr.hasDerivAt).comp (x k) hφ
        · simp only [hjk, ↓reduceIte]; exact hasDerivAt_const (x k) 0
      have hh : HasDerivAt (fun ξ ↦ D t ξ / ξ ^ 2)
          ((deriv (fun ξ ↦ D t ξ) r * r ^ 2 - D t r * (2 * r)) / (r ^ 2) ^ 2)
          ‖coordLine x k (x k)‖ := by
        rw [hnorm_self]
        convert hDr.hasDerivAt.fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr_ne) using 1; ring
      have hjk_prod : HasDerivAt (fun s ↦ coordLine x k s j * coordLine x k s k)
          ((if j = k then 1 else 0) * x k + x j) (x k) := by
        have hk_coord : HasDerivAt (fun s ↦ coordLine x k s k) 1 (x k) := by
          simpa [coordLine_apply_same] using hasDerivAt_id' (x k)
        have hm := (hasDerivAt_coordLine_apply x k j (x k)).fun_mul hk_coord
        rw [hself] at hm; convert hm using 1; ring
      have hd_part := (hh.comp (x k) hφ).fun_mul hjk_prod
      dsimp only [Function.comp_def] at hd_part; rw [hself] at hd_part
      have hne_nhds := (hasFDerivAt_coordLine x k (x k)).continuousAt.eventually_ne
        (by rw [hself]; exact hx)
      refine ((hp_part.fun_add hd_part).congr_of_eventuallyEq ?_) |> fun h ↦ by
        convert h using 1; ring
      filter_upwards [hne_nhds] with s hs
      simp only [momentumFlux_apply, radialPressure_apply, radialVelocityField_apply,
        PiLp.smul_apply, smul_eq_mul, D]; ring
    constructor
    · refine ⟨by rw [he_time_eq]; exact hAt, fun k ↦ (he_space k).differentiableAt, ?_⟩
      rw [he_time_eq]
      have hsum_e : (∑ k : Fin d, deriv (fun s ↦ energyFlux (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) k) (x k)) =
          deriv (fun ξ ↦ B t ξ) r + ((d : ℝ) - 1) * B t r / r := by
        have h1 : (∑ k : Fin d, deriv (fun s ↦ energyFlux (radialPressure p t (coordLine x k s))
            (radialVelocityField u t (coordLine x k s)) k) (x k)) =
            ∑ k : Fin d,
              ((((deriv (fun ξ ↦ B t ξ) r * r - B t r) / r ^ 3) * (x k) ^ 2) + B t r / r) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [(he_space k).deriv]; field_simp [hr_ne]
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hr_ne]; ring
      rw [hsum_e, deriv_const_mul _ hAt, radial_zpow_deriv_identity hr hBr]
      calc deriv (fun τ ↦ A τ r) t + (deriv (fun ξ ↦ B t ξ) r + ((d : ℝ) - 1) * B t r / r)
          = (r ^ (1 - (d : ℤ)) * r ^ ((d : ℤ) - 1)) * (deriv (fun τ ↦ A τ r) t +
              (deriv (fun ξ ↦ B t ξ) r + ((d : ℝ) - 1) * B t r / r)) := by rw [hz_inv, one_mul]
        _ = r ^ (1 - (d : ℤ)) * (r ^ ((d : ℤ) - 1) * deriv (fun τ ↦ A τ r) t +
              r ^ ((d : ℤ) - 1) * (deriv (fun ξ ↦ B t ξ) r + ((d : ℝ) - 1) * B t r / r)) := by
            ring
    · intro j
      refine ⟨by rw [hm_time_eq j]; exact hBt.const_mul (x j / r),
        fun k ↦ (hm_space j k).differentiableAt, ?_⟩
      rw [hm_time_eq j, deriv_const_mul _ hBt]
      have hsum_m : (∑ k : Fin d, deriv (fun s ↦ momentumFlux
          (radialPressure p t (coordLine x k s))
          (radialVelocityField u t (coordLine x k s)) j k) (x k)) =
          (x j / r) * (deriv (fun ξ ↦ p t ξ) r + deriv (fun ξ ↦ D t ξ) r +
            ((d : ℝ) - 1) * D t r / r) := by
        have h1 : (∑ k : Fin d, deriv (fun s ↦ momentumFlux
            (radialPressure p t (coordLine x k s))
            (radialVelocityField u t (coordLine x k s)) j k) (x k)) =
            (∑ k : Fin d, if j = k then deriv (fun ξ ↦ p t ξ) r * (x k / r) else 0) +
            (∑ k : Fin d, ((deriv (fun ξ ↦ D t ξ) r * r ^ 2 - D t r * (2 * r)) * x j / r ^ 5) *
              (x k) ^ 2) +
            (∑ k : Fin d, if j = k then (D t r / r ^ 2) * x k else 0) +
            (∑ _k : Fin d, (D t r / r ^ 2) * x j) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(hm_space j k).deriv]; split_ifs <;> field_simp [hr_ne] <;> ring
        rw [h1]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hr_ne]; ring
      rw [hsum_m, deriv_const_mul _ hBt, radial_zpow_deriv_identity hr hCr, hderiv_C,
        show C t r = p t r + D t r by simp only [C, D]; ring]
      calc (x j / r) * deriv (fun τ ↦ B τ r) t + (x j / r) *
              (deriv (fun ξ ↦ p t ξ) r + deriv (fun ξ ↦ D t ξ) r + ((d : ℝ) - 1) * D t r / r)
          = (x j / r) * (1 * (deriv (fun τ ↦ B τ r) t + deriv (fun ξ ↦ p t ξ) r +
              deriv (fun ξ ↦ D t ξ) r + ((d : ℝ) - 1) * (p t r + D t r) / r) -
              ((d : ℝ) - 1) * r⁻¹ * p t r) := by field_simp [hr_ne]; ring
        _ = (x j / r) * ((r ^ (1 - (d : ℤ)) * r ^ ((d : ℤ) - 1)) *
              (deriv (fun τ ↦ B τ r) t + deriv (fun ξ ↦ p t ξ) r +
              deriv (fun ξ ↦ D t ξ) r + ((d : ℝ) - 1) * (p t r + D t r) / r) -
              ((d : ℝ) - 1) * (r ^ (1 - (d : ℤ)) * r ^ ((d : ℤ) - 2)) * p t r) := by
            rw [hz_inv, hz_m2]
        _ = (x j / r) * r ^ (1 - (d : ℤ)) * (r ^ ((d : ℤ) - 1) * deriv (fun τ ↦ B τ r) t +
              r ^ ((d : ℤ) - 1) * (deriv (fun ξ ↦ p t ξ) r + deriv (fun ξ ↦ D t ξ) r +
                ((d : ℝ) - 1) * (p t r + D t r) / r) -
              ((d : ℝ) - 1) * r ^ ((d : ℤ) - 2) * p t r) := by ring
  constructor
  · intro hE t r htr
    have hr : 0 < r := hQ_pos (t, r) htr
    let i₀ : Fin d := ⟨0, hd⟩
    let x : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single i₀ 1
    have hx_norm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr.le]
    have hx_ne : x ≠ 0 := fun h0 ↦ hr.ne' (by rw [← hx_norm, h0, norm_zero])
    have hx_i₀ : x i₀ = r := by simp [x]
    obtain ⟨heE, hmE⟩ := (isClassicalEulerSolutionOn_iff.mp hE) t x
      ⟨hx_ne, by simpa [hx_norm] using htr⟩
    obtain ⟨heP, hmP⟩ := hpointwise t x hx_ne (by simpa [hx_norm] using htr)
    obtain ⟨hpt, hpr⟩ := differentiableAt_partials_of_contDiffOn hQ_open hp_c1 htr
    obtain ⟨hut, hur⟩ := differentiableAt_partials_of_contDiffOn hQ_open hu_c1 htr
    have hz_ne : r ^ (1 - (d : ℤ)) ≠ 0 := zpow_ne_zero _ hr.ne'
    have h0e : r ^ (1 - (d : ℤ)) * (deriv (fun τ ↦ r ^ ((d : ℤ) - 1) * A τ r) t +
        deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * B t ξ) r) = 0 := by
      simpa [hx_norm] using heP.2.2.symm.trans heE.2.2
    have h0m : (x i₀ / r) * r ^ (1 - (d : ℤ)) * (deriv (fun τ ↦ r ^ ((d : ℤ) - 1) * B τ r) t +
        deriv (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * C t ξ) r -
        ((d : ℝ) - 1) * r ^ ((d : ℤ) - 2) * p t r) = 0 := by
      simpa [hx_norm] using (hmP i₀).2.2.symm.trans (hmE i₀).2.2
    rw [hx_i₀, div_self hr.ne', one_mul] at h0m
    exact ⟨hr, hp_pos (t, r) htr, hpt, hpr, hut, hur, (mul_eq_zero.mp h0e).resolve_left hz_ne,
      by linarith [(mul_eq_zero.mp h0m).resolve_left hz_ne]⟩
  · intro hR
    rw [isClassicalEulerSolutionOn_iff]
    intro t x ⟨hx_ne, htx⟩
    obtain ⟨heP, hmP⟩ := hpointwise t x hx_ne htx
    obtain ⟨_, _, _, _, _, _, heR, hmR⟩ := hR t ‖x‖ htx
    exact ⟨⟨heP.1, heP.2.1, by rw [heP.2.2, heR, mul_zero]⟩,
      fun j ↦ ⟨(hmP j).1, (hmP j).2.1, by rw [(hmP j).2.2, hmR, sub_self, mul_zero]⟩⟩

/-! ### 3. Polar-coordinate angular identities and 2D integral conservation laws -/

/-- Full-circle angular integral `∫_0^{2π} 1 dφ = 2π` used in the 2D energy balance on `B_R`. -/
theorem polar_full_circle_integral : ∫ _φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
  simp

/-- Upper-semicircle angular integral `∫_0^π sin φ dφ = 2` used in the 2D momentum balance on the
upper half-ball `B_R^+`. -/
theorem polar_upper_semicircle_sin_integral : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

private lemma contDiffOn_energyDensity_radial {S : Set (ℝ × ℝ)} {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) S) (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    ContDiffOn ℝ 1 (Function.uncurry fun τ r ↦ (3 * p τ r + 4 * p τ r * (u τ r) ^ 2) * r) S :=
  ((contDiffOn_const.mul hp).add ((contDiffOn_const.mul hp).mul (hu.pow 2))).mul
    contDiff_snd.contDiffOn

private lemma contDiffOn_momentumDensity_radial {S : Set (ℝ × ℝ)} {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) S) (hu : ContDiffOn ℝ 1 (Function.uncurry u) S) :
    ContDiffOn ℝ 1 (Function.uncurry fun τ r ↦
      4 * p τ r * u τ r * r * Real.sqrt (1 + (u τ r) ^ 2)) S :=
  ((((contDiffOn_const.mul hp).mul hu).mul contDiff_snd.contDiffOn).mul
    ((contDiffOn_const.add (hu.pow 2)).sqrt fun _ _ ↦ (by positivity : (0 : ℝ) < _).ne'))

private lemma continuousOn_deriv_fst_of_contDiffOn {f : ℝ → ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) {t a b : ℝ} (ht : t ∈ V)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (V ×ˢ [[a, b]])) :
    ContinuousOn (fun r ↦ deriv (fun τ ↦ f τ r) t) [[a, b]] := by
  have hcf : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (fun τ ↦ f τ q.2) q.1) (V ×ˢ [[a, b]]) :=
    (hf.fderiv_left hV (n := 0)).continuousOn
  have hslice : ContinuousOn (fun r ↦ fderiv ℝ (fun τ ↦ f τ r) t) [[a, b]] :=
    hcf.comp (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦ ⟨ht, hr⟩
  have hev : ContinuousOn (fun r ↦ fderiv ℝ (fun τ ↦ f τ r) t 1) [[a, b]] :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hslice
  exact hev.congr fun r _ ↦ (fderiv_apply_one_eq_deriv).symm

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {f : ℝ → ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) {t a b : ℝ} (ht : t ∈ V)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (V ×ˢ [[a, b]])) :
    HasDerivAt (fun τ ↦ ∫ r in a..b, f τ r) (∫ r in a..b, deriv (fun τ ↦ f τ r) t) t := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hV.mem_nhds ht) hf
  have hcf : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (fun τ ↦ f τ q.2) q.1) (V ×ˢ [[a, b]]) :=
    (hf.fderiv_left hV (n := 0)).continuousOn
  have hint : IntervalIntegrable (fun r ↦ fderiv ℝ (fun τ ↦ f τ r) t) volume a b :=
    (hcf.comp (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦ ⟨ht, hr⟩)
      |>.intervalIntegrable
  have hd := hfd.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hint 1] at hd
  simpa only [fderiv_apply_one_eq_deriv] using hd

/-- Integral conservation of energy in `d = 2` on `[0, R]` (`R > 0`) for any `C¹` radial solution
of the 2D ultra-relativistic Euler system. -/
theorem integral_energy_conservation {t₀ t₁ R : ℝ} (hR : 0 < R) {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Ioo t₀ t₁ ×ˢ Icc 0 R))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ Icc 0 R))
    (hsol : IsClassicalRadialEulerOn 2 (Ioo t₀ t₁ ×ˢ Ioo 0 R) p u)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    deriv (fun τ ↦ ∫ r in (0 : ℝ)..R, (3 * p τ r + 4 * p τ r * (u τ r) ^ 2) * r) t +
      4 * p t R * u t R * R * Real.sqrt (1 + (u t R) ^ 2) = 0 := by
  have huIcc : ([[ (0 : ℝ), R ]] : Set ℝ) = Icc 0 R := uIcc_of_le hR.le
  let E : ℝ → ℝ → ℝ := fun τ r ↦ (3 * p τ r + 4 * p τ r * (u τ r) ^ 2) * r
  let F : ℝ → ℝ → ℝ := fun τ r ↦ 4 * r * p τ r * u τ r * Real.sqrt (1 + (u τ r) ^ 2)
  have hE_c1 : ContDiffOn ℝ 1 (Function.uncurry E) (Ioo t₀ t₁ ×ˢ [[0, R]]) := by
    rw [huIcc]; exact contDiffOn_energyDensity_radial hp hu
  have hF_c1 : ContDiffOn ℝ 1 (Function.uncurry F) (Ioo t₀ t₁ ×ˢ Icc 0 R) :=
    ((((contDiffOn_const.mul contDiff_snd.contDiffOn).mul hp).mul hu).mul
      ((contDiffOn_const.add (hu.pow 2)).sqrt fun _ _ ↦ (by positivity : (0 : ℝ) < _).ne'))
  have hd_int := (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioo ht hE_c1).deriv
  have hcont_Et := continuousOn_deriv_fst_of_contDiffOn isOpen_Ioo ht hE_c1
  have hF_cont : ContinuousOn (F t) (Icc 0 R) :=
    hF_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨ht, hr⟩
  have hF_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt (F t) (-deriv (fun τ ↦ E τ r) t) r := fun r hr ↦ by
    obtain ⟨_, _, _, hpr, _, hur, he, _⟩ :=
      (isClassicalRadialEulerOn_two_iff.mp hsol) t r ⟨ht, hr⟩
    have hFr : DifferentiableAt ℝ (F t) r := by
      have heq : F t = fun ξ ↦ ξ * (stateTransform (p t ξ) (u t ξ)).2 := by
        ext ξ; simp only [F, stateTransform_snd]; ring
      rw [heq]; exact differentiableAt_id.fun_mul (differentiableAt_stateTransform_2 hpr hur)
    have hE_eq : (fun τ ↦ E τ r) = fun τ ↦ r * p τ r * (3 + 4 * (u τ r) ^ 2) := by
      ext τ; simp only [E]; ring
    exact (show deriv (F t) r = -deriv (fun τ ↦ E τ r) t by rw [hE_eq]; linarith [he]) ▸
      hFr.hasDerivAt
  have hint_neg : IntervalIntegrable (fun r ↦ -deriv (fun τ ↦ E τ r) t) volume 0 R :=
    hcont_Et.neg.intervalIntegrable
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv hint_neg
  rw [intervalIntegral.integral_neg] at hftc
  have hF0 : F t 0 = 0 := by simp [F]
  have hFR : F t R = 4 * p t R * u t R * R * Real.sqrt (1 + (u t R) ^ 2) := by simp only [F]; ring
  rw [hd_int]; linarith

/-- Integral conservation of vertical momentum in `d = 2` on `[0, R]` (`R > 0`) for any `C¹`
radial solution of the 2D ultra-relativistic Euler system. -/
theorem integral_momentum_conservation {t₀ t₁ R : ℝ} (hR : 0 < R) {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Ioo t₀ t₁ ×ˢ Icc 0 R))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ Icc 0 R))
    (hsol : IsClassicalRadialEulerOn 2 (Ioo t₀ t₁ ×ˢ Ioo 0 R) p u)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    2 * deriv (fun τ ↦ ∫ r in (0 : ℝ)..R, 4 * p τ r * u τ r * r * Real.sqrt (1 + (u τ r) ^ 2)) t +
      2 * R * (4 * p t R * (u t R) ^ 2 + p t R) - 2 * (∫ r in (0 : ℝ)..R, p t r) = 0 := by
  have huIcc : ([[ (0 : ℝ), R ]] : Set ℝ) = Icc 0 R := uIcc_of_le hR.le
  let M : ℝ → ℝ → ℝ := fun τ r ↦ 4 * p τ r * u τ r * r * Real.sqrt (1 + (u τ r) ^ 2)
  let G : ℝ → ℝ → ℝ := fun τ r ↦ r * p τ r * (1 + 4 * (u τ r) ^ 2)
  have hM_c1 : ContDiffOn ℝ 1 (Function.uncurry M) (Ioo t₀ t₁ ×ˢ [[0, R]]) := by
    rw [huIcc]; exact contDiffOn_momentumDensity_radial hp hu
  have hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (Ioo t₀ t₁ ×ˢ Icc 0 R) :=
    (contDiff_snd.contDiffOn.mul hp).mul (contDiffOn_const.add (contDiffOn_const.mul (hu.pow 2)))
  have hd_int := (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioo ht hM_c1).deriv
  have hcont_Mt := continuousOn_deriv_fst_of_contDiffOn isOpen_Ioo ht hM_c1
  have hp_cont_uIcc : ContinuousOn (p t) [[0, R]] := by
    rw [huIcc]
    exact hp.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨ht, hr⟩
  have hG_cont : ContinuousOn (G t) (Icc 0 R) :=
    hG_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨ht, hr⟩
  have hG_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt (G t) (p t r - deriv (fun τ ↦ M τ r) t) r :=
    fun r hr ↦ by
      obtain ⟨_, _, _, hpr, _, hur, _, hm⟩ :=
        (isClassicalRadialEulerOn_two_iff.mp hsol) t r ⟨ht, hr⟩
      have hGr : DifferentiableAt ℝ (G t) r :=
        (differentiableAt_id.fun_mul hpr).fun_mul ((differentiableAt_const 1).fun_add
          ((differentiableAt_const 4).fun_mul (hur.fun_pow 2)))
      have hM_eq : (fun τ ↦ M τ r) =
          fun τ ↦ 4 * r * p τ r * u τ r * Real.sqrt (1 + (u τ r) ^ 2) := by
        ext τ; simp only [M]; ring
      exact (show deriv (G t) r = p t r - deriv (fun τ ↦ M τ r) t by rw [hM_eq]; linarith [hm]) ▸
        hGr.hasDerivAt
  have hint_Mt : IntervalIntegrable (fun r ↦ deriv (fun τ ↦ M τ r) t) volume 0 R :=
    hcont_Mt.intervalIntegrable
  have hint_p : IntervalIntegrable (p t) volume 0 R := hp_cont_uIcc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG_cont hG_deriv
    (hint_p.sub hint_Mt)
  rw [intervalIntegral.integral_sub hint_p hint_Mt] at hftc
  have hG0 : G t 0 = 0 := by simp [G]
  have hGR : G t R = R * (4 * p t R * (u t R) ^ 2 + p t R) := by simp only [G]; ring
  rw [hd_int]; linarith

/-- Converse of the integral conservation laws: differentiating `\eqref{energy_int}` and
`\eqref{momentum_int}` with respect to `R > 0` recovers the quasi-1D radial Euler PDE system
`IsClassicalRadialEulerOn 2 (Ioo t₀ t₁ ×ˢ Ioo 0 R_max) p u`. -/
theorem radialEuler_of_integral_conservation {t₀ t₁ R_max : ℝ} {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Ioo t₀ t₁ ×ˢ Ico 0 R_max))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ Ico 0 R_max))
    (hp_pos : ∀ t ∈ Ioo t₀ t₁, ∀ r ∈ Ioo 0 R_max, 0 < p t r)
    (henergy : ∀ t ∈ Ioo t₀ t₁, ∀ R ∈ Ioo 0 R_max,
      deriv (fun τ ↦ ∫ r in (0 : ℝ)..R, (3 * p τ r + 4 * p τ r * (u τ r) ^ 2) * r) t +
        4 * p t R * u t R * R * Real.sqrt (1 + (u t R) ^ 2) = 0)
    (hmomentum : ∀ t ∈ Ioo t₀ t₁, ∀ R ∈ Ioo 0 R_max,
      2 * deriv (fun τ ↦ ∫ r in (0 : ℝ)..R,
        4 * p τ r * u τ r * r * Real.sqrt (1 + (u τ r) ^ 2)) t +
        2 * R * (4 * p t R * (u t R) ^ 2 + p t R) - 2 * (∫ r in (0 : ℝ)..R, p t r) = 0) :
    IsClassicalRadialEulerOn 2 (Ioo t₀ t₁ ×ˢ Ioo 0 R_max) p u := by
  rw [isClassicalRadialEulerOn_two_iff]
  rintro t x ⟨ht, hx⟩
  have hQ_open : IsOpen (Ioo t₀ t₁ ×ˢ Ioo 0 R_max) := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ioo t₀ t₁ ×ˢ Ioo 0 R_max ⊆ Ioo t₀ t₁ ×ˢ Ico 0 R_max :=
    prod_mono_right Ioo_subset_Ico_self
  obtain ⟨hpt, hpx⟩ := differentiableAt_partials_of_contDiffOn hQ_open (hp.mono hsub) ⟨ht, hx⟩
  obtain ⟨hut, hux⟩ := differentiableAt_partials_of_contDiffOn hQ_open (hu.mono hsub) ⟨ht, hx⟩
  obtain ⟨R₁, hxR₁, hR₁_lt⟩ := exists_between hx.2
  have hR₁_pos : 0 < R₁ := hx.1.trans hxR₁
  have hIcc_sub : Ioo t₀ t₁ ×ˢ Icc 0 R₁ ⊆ Ioo t₀ t₁ ×ˢ Ico 0 R_max :=
    prod_mono_right fun r hr ↦ ⟨hr.1, hr.2.trans_lt hR₁_lt⟩
  let E : ℝ → ℝ → ℝ := fun τ r ↦ (3 * p τ r + 4 * p τ r * (u τ r) ^ 2) * r
  let F : ℝ → ℝ → ℝ := fun τ r ↦ 4 * r * p τ r * u τ r * Real.sqrt (1 + (u τ r) ^ 2)
  let M : ℝ → ℝ → ℝ := fun τ r ↦ 4 * p τ r * u τ r * r * Real.sqrt (1 + (u τ r) ^ 2)
  let G : ℝ → ℝ → ℝ := fun τ r ↦ r * p τ r * (1 + 4 * (u τ r) ^ 2)
  have hE_c1 := contDiffOn_energyDensity_radial (hp.mono hIcc_sub) (hu.mono hIcc_sub)
  have hM_c1 := contDiffOn_momentumDensity_radial (hp.mono hIcc_sub) (hu.mono hIcc_sub)
  have hftc_right : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 R₁) →
      HasDerivAt (fun R ↦ ∫ r in (0 : ℝ)..R, g r) (g x) x := fun g hg ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc_right hxR₁.le)).intervalIntegrable_of_Icc hx.1.le)
      ⟨Ioo 0 R₁, isOpen_Ioo.mem_nhds ⟨hx.1, hxR₁⟩,
        (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hg.continuousAt (Icc_mem_nhds hx.1 hxR₁))
  have hEt_cont : ContinuousOn (fun r ↦ deriv (fun τ ↦ E τ r) t) (Icc 0 R₁) := by
    simpa only [uIcc_of_le hR₁_pos.le] using continuousOn_deriv_fst_of_contDiffOn isOpen_Ioo ht
      (by rwa [uIcc_of_le hR₁_pos.le] : ContDiffOn ℝ 1 (Function.uncurry E)
        (Ioo t₀ t₁ ×ˢ [[0, R₁]]))
  have hMt_cont : ContinuousOn (fun r ↦ deriv (fun τ ↦ M τ r) t) (Icc 0 R₁) := by
    simpa only [uIcc_of_le hR₁_pos.le] using continuousOn_deriv_fst_of_contDiffOn isOpen_Ioo ht
      (by rwa [uIcc_of_le hR₁_pos.le] : ContDiffOn ℝ 1 (Function.uncurry M)
        (Ioo t₀ t₁ ×ˢ [[0, R₁]]))
  have hp_cont : ContinuousOn (p t) (Icc 0 R₁) :=
    (hp.mono hIcc_sub).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨ht, hr⟩
  have hnhds_x : Ioo 0 R₁ ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨hx.1, hxR₁⟩
  have hF_ev : F t =ᶠ[𝓝 x] fun R ↦ -∫ r in (0 : ℝ)..R, deriv (fun τ ↦ E τ r) t :=
    eventually_of_mem hnhds_x fun R hR ↦ by
      have hE_R : ContDiffOn ℝ 1 (Function.uncurry E) (Ioo t₀ t₁ ×ˢ [[0, R]]) := by
        rw [uIcc_of_le hR.1.le]
        exact hE_c1.mono (Set.prod_mono_right (Icc_subset_Icc_right hR.2.le))
      have hid := henergy t ht R ⟨hR.1, hR.2.trans hR₁_lt⟩
      rw [(hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioo ht hE_R).deriv] at hid
      dsimp only [F]; linarith
  have hG_ev : G t =ᶠ[𝓝 x] fun R ↦
      (∫ r in (0 : ℝ)..R, p t r) - ∫ r in (0 : ℝ)..R, deriv (fun τ ↦ M τ r) t :=
    eventually_of_mem hnhds_x fun R hR ↦ by
      have hM_R : ContDiffOn ℝ 1 (Function.uncurry M) (Ioo t₀ t₁ ×ˢ [[0, R]]) := by
        rw [uIcc_of_le hR.1.le]
        exact hM_c1.mono (Set.prod_mono_right (Icc_subset_Icc_right hR.2.le))
      have hid := hmomentum t ht R ⟨hR.1, hR.2.trans hR₁_lt⟩
      rw [(hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioo ht hM_R).deriv] at hid
      dsimp only [G]; linarith
  have hdF : deriv (F t) x = -deriv (fun τ ↦ E τ x) t :=
    ((hftc_right _ hEt_cont).neg.congr_of_eventuallyEq hF_ev).deriv
  have hdG : deriv (G t) x = p t x - deriv (fun τ ↦ M τ x) t :=
    (((hftc_right _ hp_cont).sub (hftc_right _ hMt_cont)).congr_of_eventuallyEq hG_ev).deriv
  have hE_eq : (fun τ ↦ E τ x) = fun τ ↦ x * p τ x * (3 + 4 * (u τ x) ^ 2) := by
    ext τ; simp only [E]; ring
  have hM_eq : (fun τ ↦ M τ x) =
      fun τ ↦ 4 * x * p τ x * u τ x * Real.sqrt (1 + (u τ x) ^ 2) := by
    ext τ; simp only [M]; ring
  refine ⟨hx.1, hp_pos t ht x hx, hpt, hpx, hut, hux, ?_, ?_⟩
  · rw [← hE_eq]; dsimp only [F] at hdF; linarith
  · rw [← hM_eq]; dsimp only [G] at hdG; linarith

/-! ### 4. Weak contour integral balance laws and non-vacuity -/

/-- Line integral of a differential 1-form `P(t, x) dt + Q(t, x) dx` along a parameterized curve
`γ : ℝ → ℝ × ℝ` over `[s₀, s₁]`. -/
noncomputable def contourFormIntegral (P Q : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ s₁ : ℝ) : ℝ :=
  ∫ s in s₀..s₁,
    (P (γ s).1 (γ s).2 * deriv (Prod.fst ∘ γ) s + Q (γ s).1 (γ s).2 * deriv (Prod.snd ∘ γ) s)

lemma contourFormIntegral_def (P Q : ℝ → ℝ → ℝ) :
    contourFormIntegral P Q = fun γ s₀ s₁ ↦ ∫ s in s₀..s₁,
      (P (γ s).1 (γ s).2 * deriv (Prod.fst ∘ γ) s +
        Q (γ s).1 (γ s).2 * deriv (Prod.snd ∘ γ) s) := by rfl

@[simp] lemma contourFormIntegral_apply (P Q : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ s₁ : ℝ) :
    contourFormIntegral P Q γ s₀ s₁ = ∫ s in s₀..s₁,
      (P (γ s).1 (γ s).2 * deriv (Prod.fst ∘ γ) s +
        Q (γ s).1 (γ s).2 * deriv (Prod.snd ∘ γ) s) := by rfl

/-- Contour integral `∫_γ x a(t, x) dx - x b(t, x) dt` for the 2D radial energy equation. -/
noncomputable def eulerEnergyContourIntegral (a b : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ)
    (s₀ s₁ : ℝ) : ℝ :=
  contourFormIntegral (fun t x ↦ -x * b t x) (fun t x ↦ x * a t x) γ s₀ s₁

@[simp] lemma eulerEnergyContourIntegral_apply (a b : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ s₁ : ℝ) :
    eulerEnergyContourIntegral a b γ s₀ s₁ =
      contourFormIntegral (fun t x ↦ -x * b t x) (fun t x ↦ x * a t x) γ s₀ s₁ := by rfl

/-- Contour integral `∫_γ x b(t, x) dx - x c(a(t, x), b(t, x)) dt` for the 2D radial momentum
equation. -/
noncomputable def eulerMomentumContourIntegral (a b : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ)
    (s₀ s₁ : ℝ) : ℝ :=
  contourFormIntegral (fun t x ↦ -x * auxFlux (a t x) (b t x)) (fun t x ↦ x * b t x) γ s₀ s₁

@[simp] lemma eulerMomentumContourIntegral_apply (a b : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (s₀ s₁ : ℝ) :
    eulerMomentumContourIntegral a b γ s₀ s₁ =
      contourFormIntegral (fun t x ↦ -x * auxFlux (a t x) (b t x))
        (fun t x ↦ x * b t x) γ s₀ s₁ := by rfl

/-- Vertically simple spacetime domain
`Ω = {(t, x) ∈ ℝ² : t₁ ≤ t ≤ t₂ ∧ xLow t ≤ x ≤ xHigh t}`. -/
def verticallySimpleDomain (t₁ t₂ : ℝ) (xLow xHigh : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc t₁ t₂ ∧ q.2 ∈ Icc (xLow q.1) (xHigh q.1)}

lemma verticallySimpleDomain_def (t₁ t₂ : ℝ) (xLow xHigh : ℝ → ℝ) :
    verticallySimpleDomain t₁ t₂ xLow xHigh =
      {q | q.1 ∈ Icc t₁ t₂ ∧ q.2 ∈ Icc (xLow q.1) (xHigh q.1)} := by rfl

@[simp] lemma mem_verticallySimpleDomain_iff {t₁ t₂ : ℝ} {xLow xHigh : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ verticallySimpleDomain t₁ t₂ xLow xHigh ↔
      q.1 ∈ Icc t₁ t₂ ∧ q.2 ∈ Icc (xLow q.1) (xHigh q.1) := Iff.rfl

/-- Positively oriented (counterclockwise in the `(t, x)`-plane) piecewise-smooth boundary contour
integral of `P dt + Q dx` around `verticallySimpleDomain t₁ t₂ xLow xHigh`. -/
noncomputable def verticallySimpleBoundaryIntegral (P Q : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ)
    (xLow xHigh : ℝ → ℝ) : ℝ :=
  contourFormIntegral P Q (fun t ↦ (t, xLow t)) t₁ t₂ +
  contourFormIntegral P Q (fun x ↦ (t₂, x)) (xLow t₂) (xHigh t₂) +
  contourFormIntegral P Q (fun t ↦ (t, xHigh t)) t₂ t₁ +
  contourFormIntegral P Q (fun x ↦ (t₁, x)) (xHigh t₁) (xLow t₁)

lemma verticallySimpleBoundaryIntegral_def (P Q : ℝ → ℝ → ℝ) :
    verticallySimpleBoundaryIntegral P Q = fun t₁ t₂ xLow xHigh ↦
      contourFormIntegral P Q (fun t ↦ (t, xLow t)) t₁ t₂ +
      contourFormIntegral P Q (fun x ↦ (t₂, x)) (xLow t₂) (xHigh t₂) +
      contourFormIntegral P Q (fun t ↦ (t, xHigh t)) t₂ t₁ +
      contourFormIntegral P Q (fun x ↦ (t₁, x)) (xHigh t₁) (xLow t₁) := by rfl

@[simp] lemma verticallySimpleBoundaryIntegral_apply (P Q : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ)
    (xLow xHigh : ℝ → ℝ) :
    verticallySimpleBoundaryIntegral P Q t₁ t₂ xLow xHigh =
      contourFormIntegral P Q (fun t ↦ (t, xLow t)) t₁ t₂ +
      contourFormIntegral P Q (fun x ↦ (t₂, x)) (xLow t₂) (xHigh t₂) +
      contourFormIntegral P Q (fun t ↦ (t, xHigh t)) t₂ t₁ +
      contourFormIntegral P Q (fun x ↦ (t₁, x)) (xHigh t₁) (xLow t₁) := by rfl

private lemma exists_local_open_box_of_slice {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t₀ a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (hslice : ({t₀} : Set ℝ) ×ˢ Icc a₀ b₀ ⊆ U) :
    ∃ r₁ > 0, ∃ c₀ d₀ : ℝ,
      c₀ < a₀ ∧ b₀ < d₀ ∧ Icc (t₀ - r₁) (t₀ + r₁) ×ˢ Icc c₀ d₀ ⊆ U := by
  obtain ⟨V, W, hV, hW, htV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hslice
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV t₀ (htV rfl)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hW a₀ (hKW ⟨le_rfl, hab⟩)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp hW b₀ (hKW ⟨hab, le_rfl⟩)
  let δ := min ε₁ ε₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ < ε₁ := by dsimp [δ]; linarith [min_le_left ε₁ ε₂]
  have hδ₂ : δ < ε₂ := by dsimp [δ]; linarith [min_le_right ε₁ ε₂]
  refine ⟨r / 2, by positivity, a₀ - δ, b₀ + δ, by linarith, by linarith,
    (Set.prod_mono ?_ ?_).trans hVW⟩
  · intro t ht; apply hrV; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro x hx
    rcases lt_or_ge x a₀ with hxa | hax
    · apply hb₁; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]
    · rcases le_or_gt x b₀ with hxb | hbx
      · exact hKW ⟨hax, hxb⟩
      · apply hb₂; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]

private lemma continuousOn_partial_snd {U : Set (ℝ × ℝ)} (hU : IsOpen U) {P : ℝ → ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 (Function.uncurry P) U) :
    ContinuousOn (Function.uncurry fun t x ↦ deriv (fun ξ ↦ P t ξ) x) U := by
  have hcf := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mp hP).2.2.continuousOn
  refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    hcf).congr fun q hq ↦ ?_
  have hdiff := (hP.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero
  have hdir := (hasDerivAt_const q.2 q.1).hasFDerivAt.prodMk (hasDerivAt_id' q.2).hasFDerivAt
  have hc : HasDerivAt (fun ξ ↦ P q.1 ξ) (fderiv ℝ (Function.uncurry P) q (0, 1)) q.2 := by
    simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp q.2 hdir).hasDerivAt
  exact hc.deriv

private lemma continuousOn_partial_fst {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Q : ℝ → ℝ → ℝ}
    (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) U) :
    ContinuousOn (Function.uncurry fun t x ↦ deriv (fun τ ↦ Q τ x) t) U := by
  have hcf := ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mp hQ).2.2.continuousOn
  refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    hcf).congr fun q hq ↦ ?_
  have hdiff := (hQ.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero
  have hdir := (hasDerivAt_id' q.1).hasFDerivAt.prodMk (hasDerivAt_const q.1 q.2).hasFDerivAt
  have hc : HasDerivAt (fun τ ↦ Q τ q.2) (fderiv ℝ (Function.uncurry Q) q (1, 0)) q.1 := by
    simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp q.1 hdir).hasDerivAt
  exact hc.deriv

private lemma continuousWithinAt_moving_intervalIntegral {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Q : ℝ → ℝ → ℝ} (hQ_cont : ContinuousOn (Function.uncurry Q) U)
    {S : Set ℝ} {t₀ : ℝ} {xLow xHigh : ℝ → ℝ} (hx_le : xLow t₀ ≤ xHigh t₀)
    (hslice : ({t₀} : Set ℝ) ×ˢ Icc (xLow t₀) (xHigh t₀) ⊆ U)
    (hLow_cont : ContinuousWithinAt xLow S t₀) (hHigh_cont : ContinuousWithinAt xHigh S t₀) :
    ContinuousWithinAt (fun t ↦ ∫ x in xLow t..xHigh t, Q t x) S t₀ := by
  obtain ⟨r₁, hr₁, c₀, d₀, hc₀, hd₀, hK_sub⟩ := exists_local_open_box_of_slice hU hx_le hslice
  have hQ_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hQ_cont.mono hK_sub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hQ_cont.mono hK_sub)
  let M₁ := max M 0
  have hden_pos : 0 < d₀ - c₀ + 1 := by linarith
  have ht_mem : Icc (t₀ - r₁) (t₀ + r₁) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hc_m : c₀ ∈ Icc c₀ d₀ := ⟨le_rfl, (hc₀.trans_le hx_le).le.trans hd₀.le⟩
  have hprim : ∀ g : ℝ → ℝ, g t₀ ∈ Ioo c₀ d₀ → ContinuousWithinAt g S t₀ →
      ContinuousWithinAt (fun t ↦ ∫ x in c₀..g t, Q t x) S t₀ := fun g hg₀ hgc ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ_u, hδ_u, huc⟩ := Metric.uniformContinuousOn_iff.mp hQ_uc
      (ε / 2 / (d₀ - c₀ + 1)) (by positivity)
    have hc_at : ContinuousWithinAt (fun t ↦ M₁ * |g t - g t₀|) S t₀ :=
      continuousWithinAt_const.mul ((hgc.sub continuousWithinAt_const).abs)
    have hc : Tendsto (fun t ↦ M₁ * |g t - g t₀|) (𝓝[S] t₀) (𝓝 0) := by
      simpa using hc_at.tendsto
    filter_upwards [nhdsWithin_le_nhds ht_mem,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ_u),
      hgc.tendsto.eventually (isOpen_Ioo.mem_nhds hg₀),
      hc.eventually (Iio_mem_nhds (half_pos hε))] with t ht_Icc hδu_lt hgt hge
    have ht₀_Icc : t₀ ∈ Icc (t₀ - r₁) (t₀ + r₁) := ⟨by linarith, by linarith⟩
    have hint : ∀ s ∈ Icc (t₀ - r₁) (t₀ + r₁), ∀ a ∈ Icc c₀ d₀, ∀ b ∈ Icc c₀ d₀,
        IntervalIntegrable (Q s) volume a b := fun s hs a ha b hb ↦
      (((hQ_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hg0_m := Ioo_subset_Icc_self hg₀; have hgt_m := Ioo_subset_Icc_self hgt
    have hsplit : (∫ x in c₀..g t, Q t x) - (∫ x in c₀..g t₀, Q t₀ x) =
        (∫ x in c₀..g t₀, (Q t x - Q t₀ x)) + ∫ x in g t₀..g t, Q t x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint t ht_Icc _ hc_m _ hg0_m)
          (hint t ht_Icc _ hg0_m _ hgt_m),
        intervalIntegral.integral_sub (hint t ht_Icc _ hc_m _ hg0_m)
          (hint t₀ ht₀_Icc _ hc_m _ hg0_m)]; ring
    have hb1 : ‖∫ x in c₀..g t₀, (Q t x - Q t₀ x)‖ ≤ (ε / 2 / (d₀ - c₀ + 1)) * |g t₀ - c₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        have hxm := uIcc_subset_Icc hc_m hg0_m (Ioc_subset_Icc_self hx)
        rw [← dist_eq_norm]
        exact (huc (t, x) ⟨ht_Icc, hxm⟩ (t₀, x) ⟨ht₀_Icc, hxm⟩
          (by simpa [Prod.dist_eq] using hδu_lt)).le
    have hp_lt := mul_lt_mul_of_pos_left
      (show |g t₀ - c₀| < d₀ - c₀ + 1 by rw [abs_of_pos (sub_pos.mpr hg₀.1)]; linarith [hg₀.2])
      (by positivity : 0 < ε / 2 / (d₀ - c₀ + 1))
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hp_lt
    have hb2 : ‖∫ x in g t₀..g t, Q t x‖ ≤ M₁ * |g t - g t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        (hM (t, x) ⟨ht_Icc, uIcc_subset_Icc hg0_m hgt_m (Ioc_subset_Icc_self hx)⟩).trans
          (le_max_left _ _)
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsplit]
    exact (norm_add_le _ _).trans_lt
      (by linarith [hb1.trans_lt hp_lt, (show M₁ * |g t - g t₀| < ε / 2 from hge)])
  have hsub_c := (hprim xHigh ⟨hc₀.trans_le hx_le, hd₀⟩ hHigh_cont).sub
    (hprim xLow ⟨hc₀, hx_le.trans_lt hd₀⟩ hLow_cont)
  refine hsub_c.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ht_mem,
      hLow_cont.tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hc₀, hx_le.trans_lt hd₀⟩),
      hHigh_cont.tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hc₀.trans_le hx_le, hd₀⟩)]
      with t ht_Icc hLt hHt
    have hQt : ContinuousOn (Q t) (Icc c₀ d₀) :=
      (hQ_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht_Icc, hx⟩
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      ((hQt.mono (uIcc_subset_Icc hc_m (Ioo_subset_Icc_self hHt))).intervalIntegrable)
      ((hQt.mono (uIcc_subset_Icc hc_m (Ioo_subset_Icc_self hLt))).intervalIntegrable)).symm
  · have hQt₀ : ContinuousOn (Q t₀) (Icc c₀ d₀) :=
      (hQ_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨⟨by linarith, by linarith⟩, hx⟩
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      ((hQt₀.mono (uIcc_subset_Icc hc_m ⟨hc₀.le.trans hx_le, hd₀.le⟩)).intervalIntegrable)
      ((hQt₀.mono (uIcc_subset_Icc hc_m ⟨hc₀.le, hx_le.trans hd₀.le⟩)).intervalIntegrable)).symm

private lemma hasDerivAt_moving_intervalIntegral {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r₁ c₀ d₀ t₀ : ℝ} (hr₁ : 0 < r₁) (hbox_U : Icc (t₀ - r₁) (t₀ + r₁) ×ˢ Icc c₀ d₀ ⊆ U)
    {Q : ℝ → ℝ → ℝ} (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) U)
    {xLow xHigh : ℝ → ℝ} (hLow_in : xLow t₀ ∈ Ioo c₀ d₀) (hHigh_in : xHigh t₀ ∈ Ioo c₀ d₀)
    (hLow_diff : DifferentiableAt ℝ xLow t₀) (hHigh_diff : DifferentiableAt ℝ xHigh t₀) :
    HasDerivAt (fun t ↦ ∫ x in xLow t..xHigh t, Q t x)
      ((∫ x in xLow t₀..xHigh t₀, deriv (fun τ ↦ Q τ x) t₀) +
        Q t₀ (xHigh t₀) * deriv xHigh t₀ - Q t₀ (xLow t₀) * deriv xLow t₀) t₀ := by
  let V := Ioo (t₀ - r₁) (t₀ + r₁)
  have ht₀ : t₀ ∈ V := ⟨by linarith, by linarith⟩
  have hV_box : V ×ˢ Icc c₀ d₀ ⊆ U := (Set.prod_mono_left Ioo_subset_Icc_self).trans hbox_U
  have huIcc_sub : [[xLow t₀, xHigh t₀]] ⊆ Icc c₀ d₀ :=
    uIcc_subset_Icc (Ioo_subset_Icc_self hLow_in) (Ioo_subset_Icc_self hHigh_in)
  have hfixed := hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioo ht₀
    (hQ.mono ((Set.prod_mono_right huIcc_sub).trans hV_box))
  have hQt₀_cont : ContinuousOn (Q t₀) (Icc c₀ d₀) :=
    (hQ.mono hV_box).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht₀, hx⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_partial_fst hU hQ).mono hbox_U)
  let M₁ := max M 0
  have hmv : ∀ t ∈ Icc (t₀ - r₁) (t₀ + r₁), ∀ x ∈ Icc c₀ d₀,
      ‖Q t x - Q t₀ x‖ ≤ M₁ * ‖t - t₀‖ := fun t ht x hx ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (differentiableAt_partials_of_contDiffOn hU hQ (hbox_U ⟨hτ, hx⟩)).1
        |>.hasDerivAt.hasDerivWithinAt)
      (fun τ hτ ↦ (hM (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _))
      (convex_Icc _ _) ⟨by linarith, by linarith⟩ ht
  have hend : ∀ g : ℝ → ℝ, g t₀ ∈ Ioo c₀ d₀ → DifferentiableAt ℝ g t₀ →
      HasDerivAt (fun t ↦ (∫ x in g t₀..g t, Q t₀ x) + ∫ x in g t₀..g t, (Q t x - Q t₀ x))
        (Q t₀ (g t₀) * deriv g t₀ + 0) t₀ := fun g hg_in hg_d ↦ by
    refine ((intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      ⟨Ioo c₀ d₀, isOpen_Ioo.mem_nhds hg_in,
        (hQt₀_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hQt₀_cont.continuousAt (Icc_mem_nhds hg_in.1 hg_in.2))).comp t₀ hg_d.hasDerivAt).fun_add ?_
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hgc : ContinuousAt (fun h ↦ g (t₀ + h)) 0 :=
      (by simpa using hg_d.continuousAt : ContinuousAt g (t₀ + 0)).comp
        (continuousAt_const.add continuousAt_id)
    have hIcc_n : Icc (t₀ - r₁) (t₀ + r₁) ∈ 𝓝 (t₀ + 0) := by
      rw [add_zero]; exact Icc_mem_nhds (by linarith) (by linarith)
    have hIoo_n : Ioo c₀ d₀ ∈ 𝓝 (g (t₀ + 0)) := by rw [add_zero]; exact isOpen_Ioo.mem_nhds hg_in
    have hlim_at : ContinuousAt (fun h ↦ M₁ * |g (t₀ + h) - g t₀|) 0 :=
      continuousAt_const.mul ((hgc.sub continuousAt_const).abs)
    have hlim : Tendsto (fun h ↦ M₁ * |g (t₀ + h) - g t₀|) (𝓝 0) (𝓝 0) := by
      simpa using hlim_at.tendsto
    filter_upwards [(continuousAt_const.add continuousAt_id).tendsto.eventually hIcc_n,
      hgc.tendsto.eventually hIoo_n, hlim.eventually (Iic_mem_nhds hε)] with h hh1 hh2 hh3
    have hbnd : ‖∫ x in g t₀..g (t₀ + h), (Q (t₀ + h) x - Q t₀ x)‖ ≤
        (M₁ * ‖h‖) * |g (t₀ + h) - g t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        have hxm := uIcc_subset_Icc (Ioo_subset_Icc_self hg_in) (Ioo_subset_Icc_self hh2)
          (Ioc_subset_Icc_self hx)
        simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmv (t₀ + h) hh1 x hxm
    simp only [sub_self, intervalIntegral.integral_zero, sub_zero, smul_zero]
    exact (by linarith : _ ≤ (M₁ * |g (t₀ + h) - g t₀|) * ‖h‖).trans
      (mul_le_mul_of_nonneg_right hh3 (norm_nonneg h))
  have hcomb := (hfixed.fun_add (hend xHigh hHigh_in hHigh_diff)).fun_sub
    (hend xLow hLow_in hLow_diff)
  rw [add_zero, add_zero] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀,
    hLow_diff.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hLow_in),
    hHigh_diff.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hHigh_in)] with t htV htL htH
  have hQt_c : ContinuousOn (Q t) (Icc c₀ d₀) :=
    (hQ.mono hV_box).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨htV, hx⟩
  have hi_t : ∀ a ∈ Icc c₀ d₀, ∀ b ∈ Icc c₀ d₀, IntervalIntegrable (Q t) volume a b :=
    fun a ha b hb ↦ (hQt_c.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hi_0 : ∀ a ∈ Icc c₀ d₀, ∀ b ∈ Icc c₀ d₀, IntervalIntegrable (Q t₀) volume a b :=
    fun a ha b hb ↦ (hQt₀_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hL0 := Ioo_subset_Icc_self hLow_in; have hH0 := Ioo_subset_Icc_self hHigh_in
  have hLt := Ioo_subset_Icc_self htL; have hHt := Ioo_subset_Icc_self htH
  change ∫ x in xLow t..xHigh t, Q t x = (∫ r in xLow t₀..xHigh t₀, Q t r) +
      ((∫ x in xHigh t₀..xHigh t, Q t₀ x) + ∫ x in xHigh t₀..xHigh t, (Q t x - Q t₀ x)) -
      ((∫ x in xLow t₀..xLow t, Q t₀ x) + ∫ x in xLow t₀..xLow t, (Q t x - Q t₀ x))
  rw [intervalIntegral.integral_sub (hi_t _ hH0 _ hHt) (hi_0 _ hH0 _ hHt),
    intervalIntegral.integral_sub (hi_t _ hL0 _ hLt) (hi_0 _ hL0 _ hLt),
    ← intervalIntegral.integral_add_adjacent_intervals (hi_t _ hLt _ hH0) (hi_t _ hH0 _ hHt),
    ← intervalIntegral.integral_add_adjacent_intervals (hi_t _ hLt _ hL0) (hi_t _ hL0 _ hH0),
    intervalIntegral.integral_symm (xLow t₀) (xLow t)]; ring

/-- Green's theorem on vertically simple domains: for `C¹` fields `P, Q` on an open neighborhood
`U` of `Ω = verticallySimpleDomain t₁ t₂ xLow xHigh` with `C¹` boundary graphs `xLow ≤ xHigh`,
`∮_{∂Ω} (P dt + Q dx) = ∫_{t₁}^{t₂} ∫_{xLow t}^{xHigh t} (∂_t Q - ∂_x P) dx dt`. -/
theorem verticallySimpleBoundaryIntegral_eq_double_integral {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {P Q : ℝ → ℝ → ℝ} (hP : ContDiffOn ℝ 1 (Function.uncurry P) U)
    (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) U)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {xLow xHigh : ℝ → ℝ}
    (hx_le : ∀ t ∈ Icc t₁ t₂, xLow t ≤ xHigh t)
    (hsub : verticallySimpleDomain t₁ t₂ xLow xHigh ⊆ U)
    (hLow_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xLow t)
    (hHigh_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xHigh t)
    (hLow_cont : ContinuousOn xLow (Icc t₁ t₂)) (hHigh_cont : ContinuousOn xHigh (Icc t₁ t₂))
    (hdLow_cont : ContinuousOn (deriv xLow) (Icc t₁ t₂))
    (hdHigh_cont : ContinuousOn (deriv xHigh) (Icc t₁ t₂)) :
    verticallySimpleBoundaryIntegral P Q t₁ t₂ xLow xHigh =
      ∫ t in t₁..t₂, ∫ x in xLow t..xHigh t,
        (deriv (fun τ ↦ Q τ x) t - deriv (fun ξ ↦ P t ξ) x) := by
  have hseg_bot : contourFormIntegral P Q (fun t ↦ (t, xLow t)) t₁ t₂ =
      ∫ t in t₁..t₂, (P t (xLow t) + Q t (xLow t) * deriv xLow t) := by
    simp [contourFormIntegral_apply, Function.comp_def]
  have hseg_top : contourFormIntegral P Q (fun t ↦ (t, xHigh t)) t₂ t₁ =
      -∫ t in t₁..t₂, (P t (xHigh t) + Q t (xHigh t) * deriv xHigh t) := by
    rw [contourFormIntegral_apply, intervalIntegral.integral_symm]; simp [Function.comp_def]
  have hseg_right : contourFormIntegral P Q (fun x ↦ (t₂, x)) (xLow t₂) (xHigh t₂) =
      ∫ x in xLow t₂..xHigh t₂, Q t₂ x := by simp [contourFormIntegral_apply, Function.comp_def]
  have hseg_left : contourFormIntegral P Q (fun x ↦ (t₁, x)) (xHigh t₁) (xLow t₁) =
      -∫ x in xLow t₁..xHigh t₁, Q t₁ x := by
    rw [contourFormIntegral_apply, intervalIntegral.integral_symm]; simp [Function.comp_def]
  rw [verticallySimpleBoundaryIntegral_apply, hseg_bot, hseg_right, hseg_top, hseg_left]
  rcases ht.eq_or_lt with rfl | ht_lt
  · simp
  have hPx_cont := continuousOn_partial_snd hU hP
  have hQt_cont := continuousOn_partial_fst hU hQ
  have hslice_sub : ∀ t ∈ Icc t₁ t₂, ({t} : Set ℝ) ×ˢ Icc (xLow t) (xHigh t) ⊆ U :=
    fun t htm q ⟨hq1, hq2⟩ ↦ by
      have hqt : q.1 = t := hq1
      exact hsub ⟨hqt ▸ htm, hqt.symm ▸ hq2⟩
  have hmov_cont : ∀ F : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry F) U →
      ContinuousOn (fun t ↦ ∫ x in xLow t..xHigh t, F t x) (Icc t₁ t₂) :=
    fun F hFc t₀ ht₀ ↦ continuousWithinAt_moving_intervalIntegral hU hFc (hx_le t₀ ht₀)
      (hslice_sub t₀ ht₀) (hLow_cont t₀ ht₀) (hHigh_cont t₀ ht₀)
  have hLow_U : MapsTo (fun t ↦ (t, xLow t)) (Icc t₁ t₂) U :=
    fun t htm ↦ hsub ⟨htm, le_rfl, hx_le t htm⟩
  have hHigh_U : MapsTo (fun t ↦ (t, xHigh t)) (Icc t₁ t₂) U :=
    fun t htm ↦ hsub ⟨htm, hx_le t htm, le_rfl⟩
  have hint_Qt : IntervalIntegrable (fun t ↦ ∫ x in xLow t..xHigh t, deriv (fun τ ↦ Q τ x) t)
      volume t₁ t₂ := (hmov_cont _ hQt_cont).intervalIntegrable_of_Icc ht_lt.le
  have hint_Px : IntervalIntegrable (fun t ↦ ∫ x in xLow t..xHigh t, deriv (fun ξ ↦ P t ξ) x)
      volume t₁ t₂ := (hmov_cont _ hPx_cont).intervalIntegrable_of_Icc ht_lt.le
  have hint_PLow : IntervalIntegrable (fun t ↦ P t (xLow t)) volume t₁ t₂ :=
    (hP.continuousOn.comp (continuousOn_id.prodMk hLow_cont) hLow_U).intervalIntegrable_of_Icc
      ht_lt.le
  have hint_PHigh : IntervalIntegrable (fun t ↦ P t (xHigh t)) volume t₁ t₂ :=
    (hP.continuousOn.comp (continuousOn_id.prodMk hHigh_cont) hHigh_U).intervalIntegrable_of_Icc
      ht_lt.le
  have hint_QLow : IntervalIntegrable (fun t ↦ Q t (xLow t) * deriv xLow t) volume t₁ t₂ :=
    ((hQ.continuousOn.comp (continuousOn_id.prodMk hLow_cont) hLow_U).mul
      hdLow_cont).intervalIntegrable_of_Icc ht_lt.le
  have hint_QHigh : IntervalIntegrable (fun t ↦ Q t (xHigh t) * deriv xHigh t) volume t₁ t₂ :=
    ((hQ.continuousOn.comp (continuousOn_id.prodMk hHigh_cont) hHigh_U).mul
      hdHigh_cont).intervalIntegrable_of_Icc ht_lt.le
  have hP_inner : ∀ t ∈ Icc t₁ t₂,
      ∫ x in xLow t..xHigh t, deriv (fun ξ ↦ P t ξ) x = P t (xHigh t) - P t (xLow t) := by
    intro t htm
    have hsu : ∀ x ∈ [[xLow t, xHigh t]], (t, x) ∈ U := by
      rw [uIcc_of_le (hx_le t htm)]; exact fun x hx ↦ hsub ⟨htm, hx⟩
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x hx ↦ (differentiableAt_partials_of_contDiffOn hU hP (hsu x hx)).2)
      (hPx_cont.comp (continuous_const.prodMk continuous_id).continuousOn hsu).intervalIntegrable
  have hΦ_deriv : ∀ t ∈ Ioo t₁ t₂,
      HasDerivAt (fun τ ↦ ∫ x in xLow τ..xHigh τ, Q τ x)
        ((∫ x in xLow t..xHigh t, deriv (fun τ ↦ Q τ x) t) +
          Q t (xHigh t) * deriv xHigh t - Q t (xLow t) * deriv xLow t) t := by
    intro t hti
    have htm := Ioo_subset_Icc_self hti
    obtain ⟨r₁, hr₁, c₀, d₀, hc₀, hd₀, hbox⟩ :=
      exists_local_open_box_of_slice hU (hx_le t htm) (hslice_sub t htm)
    exact hasDerivAt_moving_intervalIntegral hU hr₁ hbox hQ
      ⟨hc₀, (hx_le t htm).trans_lt hd₀⟩ ⟨hc₀.trans_le (hx_le t htm), hd₀⟩
      (hLow_diff t hti) (hHigh_diff t hti)
  have hftc_Φ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_lt.le
    (hmov_cont Q hQ.continuousOn) hΦ_deriv ((hint_Qt.add hint_QHigh).sub hint_QLow)
  rw [intervalIntegral.integral_sub (hint_Qt.add hint_QHigh) hint_QLow,
    intervalIntegral.integral_add hint_Qt hint_QHigh] at hftc_Φ
  have hsplit_double : (∫ t in t₁..t₂, ∫ x in xLow t..xHigh t,
      (deriv (fun τ ↦ Q τ x) t - deriv (fun ξ ↦ P t ξ) x)) =
      (∫ t in t₁..t₂, ∫ x in xLow t..xHigh t, deriv (fun τ ↦ Q τ x) t) -
      (∫ t in t₁..t₂, ∫ x in xLow t..xHigh t, deriv (fun ξ ↦ P t ξ) x) := by
    have hcongr : EqOn
        (fun t ↦ ∫ x in xLow t..xHigh t, (deriv (fun τ ↦ Q τ x) t - deriv (fun ξ ↦ P t ξ) x))
        (fun t ↦ (∫ x in xLow t..xHigh t, deriv (fun τ ↦ Q τ x) t) -
          (∫ x in xLow t..xHigh t, deriv (fun ξ ↦ P t ξ) x)) [[t₁, t₂]] := by
      rw [uIcc_of_le ht_lt.le]
      intro t htm
      have hsu : ∀ x ∈ [[xLow t, xHigh t]], (t, x) ∈ U := by
        rw [uIcc_of_le (hx_le t htm)]; exact fun x hx ↦ hsub ⟨htm, hx⟩
      have hcp : ContinuousOn (fun x : ℝ ↦ (t, x)) [[xLow t, xHigh t]] :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact intervalIntegral.integral_sub
        (hQt_cont.comp hcp hsu).intervalIntegrable (hPx_cont.comp hcp hsu).intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint_Qt hint_Px]
  have hP_outer : (∫ t in t₁..t₂, ∫ x in xLow t..xHigh t, deriv (fun ξ ↦ P t ξ) x) =
      (∫ t in t₁..t₂, P t (xHigh t)) - (∫ t in t₁..t₂, P t (xLow t)) := by
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le ht_lt.le]),
      intervalIntegral.integral_sub hint_PHigh hint_PLow]
  rw [intervalIntegral.integral_add hint_PLow hint_QLow,
    intervalIntegral.integral_add hint_PHigh hint_QHigh, hsplit_double, hP_outer]; linarith

private lemma contDiffOn_auxFlux_comp {U : Set (ℝ × ℝ)} {a b : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) U) (hb : ContDiffOn ℝ 1 (Function.uncurry b) U)
    (hab : ∀ q ∈ U, |b q.1 q.2| < a q.1 q.2) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ auxFlux (a t x) (b t x)) U := by
  have hdisc : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ 4 * (Function.uncurry a q) ^ 2 - 3 * (Function.uncurry b q) ^ 2) U :=
    (contDiffOn_const.mul (ha.pow 2)).sub (contDiffOn_const.mul (hb.pow 2))
  have haux := (contDiffOn_const (c := (5 / 3 : ℝ)).mul ha).sub
    (contDiffOn_const (c := (2 / 3 : ℝ)).mul
      (hdisc.sqrt fun q hq ↦ (four_sq_sub_three_sq_pos (hab q hq)).ne'))
  exact haux.congr fun q _ ↦ by simp [Function.uncurry, auxFlux_apply]

/-- Weak contour energy balance law `\eqref{weak_contour}` (`∮_{∂Ω} (x a dx - x b dt) = 0`) for
any `C¹` solution `(a, b)` of `IsTransformedRadialEulerOn 2 Q a b` on a vertically simple domain
`Ω ⊆ Q` with `C¹` boundary curves. -/
theorem weak_contour_energy_balance {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) {a b : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) Q) (hb : ContDiffOn ℝ 1 (Function.uncurry b) Q)
    (hsol : IsTransformedRadialEulerOn 2 Q a b) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {xLow xHigh : ℝ → ℝ}
    (hx_le : ∀ t ∈ Icc t₁ t₂, xLow t ≤ xHigh t)
    (hsub : verticallySimpleDomain t₁ t₂ xLow xHigh ⊆ Q)
    (hLow_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xLow t)
    (hHigh_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xHigh t)
    (hLow_cont : ContinuousOn xLow (Icc t₁ t₂)) (hHigh_cont : ContinuousOn xHigh (Icc t₁ t₂))
    (hdLow_cont : ContinuousOn (deriv xLow) (Icc t₁ t₂))
    (hdHigh_cont : ContinuousOn (deriv xHigh) (Icc t₁ t₂)) :
    verticallySimpleBoundaryIntegral (fun t x ↦ -x * b t x) (fun t x ↦ x * a t x)
        t₁ t₂ xLow xHigh = 0 := by
  have hx_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2) Q := contDiff_snd.contDiffOn
  have hP_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ -x * b t x) Q := hx_c1.neg.mul hb
  have hQ_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ x * a t x) Q := hx_c1.mul ha
  rw [verticallySimpleBoundaryIntegral_eq_double_integral hQ hP_c1 hQ_c1
    ht hx_le hsub hLow_diff hHigh_diff hLow_cont hHigh_cont hdLow_cont hdHigh_cont]
  have hzero : EqOn (fun t ↦ ∫ x in xLow t..xHigh t,
      (deriv (fun τ ↦ x * a τ x) t - deriv (fun ξ ↦ -ξ * b t ξ) x)) (fun _ ↦ 0) [[t₁, t₂]] := by
    rw [uIcc_of_le ht]; intro t htm; dsimp only
    have hinner : EqOn (fun x ↦ deriv (fun τ ↦ x * a τ x) t - deriv (fun ξ ↦ -ξ * b t ξ) x)
        (fun _ ↦ 0) [[xLow t, xHigh t]] := by
      rw [uIcc_of_le (hx_le t htm)]; intro x hxm; dsimp only
      obtain ⟨_, _, _, _, _, _, he, _⟩ := hsol t x (hsub ⟨htm, hxm⟩)
      have h1 : (fun τ ↦ x ^ (((2 : ℕ) : ℤ) - 1) * a τ x) = fun τ ↦ x * a τ x := by
        ext τ; norm_num
      have h2 : (fun ξ ↦ -ξ * b t ξ) = -(fun ξ ↦ ξ ^ (((2 : ℕ) : ℤ) - 1) * b t ξ) := by
        ext ξ; simp
      rw [h1] at he; rw [h2, deriv.neg, sub_neg_eq_add]; exact he
    rw [intervalIntegral.integral_congr hinner]; simp
  rw [intervalIntegral.integral_congr hzero]; simp

/-- Weak contour momentum balance law `\eqref{weak_contour}`
(`∮_{∂Ω} (x b dx - x c dt) = (1/2) ∬_Ω (a - c) dx dt`) for any `C¹` solution `(a, b)` of
`IsTransformedRadialEulerOn 2 Q a b` on a vertically simple domain `Ω ⊆ Q`. -/
theorem weak_contour_momentum_balance {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) {a b : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) Q) (hb : ContDiffOn ℝ 1 (Function.uncurry b) Q)
    (hsol : IsTransformedRadialEulerOn 2 Q a b) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {xLow xHigh : ℝ → ℝ}
    (hx_le : ∀ t ∈ Icc t₁ t₂, xLow t ≤ xHigh t)
    (hsub : verticallySimpleDomain t₁ t₂ xLow xHigh ⊆ Q)
    (hLow_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xLow t)
    (hHigh_diff : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ xHigh t)
    (hLow_cont : ContinuousOn xLow (Icc t₁ t₂)) (hHigh_cont : ContinuousOn xHigh (Icc t₁ t₂))
    (hdLow_cont : ContinuousOn (deriv xLow) (Icc t₁ t₂))
    (hdHigh_cont : ContinuousOn (deriv xHigh) (Icc t₁ t₂)) :
    verticallySimpleBoundaryIntegral (fun t x ↦ -x * auxFlux (a t x) (b t x))
        (fun t x ↦ x * b t x) t₁ t₂ xLow xHigh =
      (1 / 2 : ℝ) * ∫ t in t₁..t₂, ∫ x in xLow t..xHigh t,
        (a t x - auxFlux (a t x) (b t x)) := by
  have hx_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2) Q := contDiff_snd.contDiffOn
  have hc_c1 := contDiffOn_auxFlux_comp ha hb fun q hq ↦ (hsol q.1 q.2 hq).2.1
  have hP_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ -x * auxFlux (a t x) (b t x)) Q :=
    hx_c1.neg.mul hc_c1
  have hQ_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ x * b t x) Q := hx_c1.mul hb
  rw [verticallySimpleBoundaryIntegral_eq_double_integral hQ hP_c1 hQ_c1
    ht hx_le hsub hLow_diff hHigh_diff hLow_cont hHigh_cont hdLow_cont hdHigh_cont,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ht]; intro t htm; dsimp only; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (hx_le t htm)]; intro x hxm; dsimp only
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := hsol t x (hsub ⟨htm, hxm⟩)
  have h1 : (fun τ ↦ x ^ (((2 : ℕ) : ℤ) - 1) * b τ x) = fun τ ↦ x * b τ x := by ext τ; norm_num
  have h2 : (fun ξ ↦ -ξ * auxFlux (a t ξ) (b t ξ)) =
      -(fun ξ ↦ ξ ^ (((2 : ℕ) : ℤ) - 1) * auxFlux (a t ξ) (b t ξ)) := by ext ξ; simp
  have hrhs : (((2 : ℕ) : ℝ) - 1) / 2 * x ^ (((2 : ℕ) : ℤ) - 2) *
      (a t x - auxFlux (a t x) (b t x)) =
      (1 / 2 : ℝ) * (a t x - auxFlux (a t x) (b t x)) := by norm_num
  rw [h1, hrhs] at hm; rw [h2, deriv.neg, sub_neg_eq_add]; exact hm

/-- Non-vacuity witness: for any constant positive pressure `p₀ > 0`, the stationary state
`(p(t, x), u(t, x)) = (p₀, 0)` solves `IsClassicalRadialEulerOn d Q` on `Q = ℝ × (0, ∞)` in every
dimension `d`. -/
theorem stationary_isClassicalRadialEulerOn (d : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    IsClassicalRadialEulerOn d (univ ×ˢ Ioi 0) (fun _ _ ↦ p₀) (fun _ _ ↦ 0) := by
  intro t x ⟨_, hx⟩
  refine ⟨hx, hp₀, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
  · have h1 : (fun _ : ℝ ↦ x ^ ((d : ℤ) - 1) * (p₀ * (3 + 4 * (0 : ℝ) ^ 2))) =
        fun _ ↦ x ^ ((d : ℤ) - 1) * (3 * p₀) := by ext; ring
    have h2 : (fun ξ : ℝ ↦ ξ ^ ((d : ℤ) - 1) * (4 * p₀ * 0 * Real.sqrt (1 + (0 : ℝ) ^ 2))) =
        fun _ ↦ 0 := by ext; ring
    rw [h1, h2, deriv_const, deriv_const, add_zero]
  · have h1 : (fun _ : ℝ ↦ x ^ ((d : ℤ) - 1) * (4 * p₀ * 0 * Real.sqrt (1 + (0 : ℝ) ^ 2))) =
        fun _ ↦ 0 := by ext; ring
    have h2 : (fun ξ : ℝ ↦ ξ ^ ((d : ℤ) - 1) * (p₀ * (1 + 4 * (0 : ℝ) ^ 2))) =
        fun ξ ↦ ξ ^ ((d : ℤ) - 1) * p₀ := by ext; ring
    rw [h1, h2, deriv_const, zero_add,
      deriv_mul_const (differentiableAt_zpow.mpr (Or.inl hx.ne')), deriv_zpow,
      show ((d : ℤ) - 1) - 1 = (d : ℤ) - 2 by ring]
    push_cast; ring

/-- Corresponding transformed stationary state `(a, b) = (3 p₀, 0)` solving
`IsTransformedRadialEulerOn d (univ ×ˢ Ioi 0)` for `p₀ > 0`. -/
theorem stationary_isTransformedRadialEulerOn (d : ℕ) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    IsTransformedRadialEulerOn d (univ ×ˢ Ioi 0) (fun _ _ ↦ 3 * p₀) (fun _ _ ↦ 0) := by
  have h := (isClassicalRadialEulerOn_iff_transformed d (isOpen_univ.prod isOpen_Ioi)
    (fun _ _ ↦ p₀) (fun _ _ ↦ 0)).mp (stationary_isClassicalRadialEulerOn d hp₀)
  simpa [stateTransform_zero_right] using h

/-- Concrete non-zero evaluation of the weak momentum contour integral on `[t₁, t₂] × [x₁, x₂]`
(`0 < x₁ < x₂`, `t₁ < t₂`) for the stationary solution `(a, b) = (3 p₀, 0)` (`p₀ > 0`), yielding
`p₀ (t₂ - t₁) (x₂ - x₁) > 0`. -/
theorem stationary_weak_contour_momentum_value {p₀ t₁ t₂ x₁ x₂ : ℝ} (hp₀ : 0 < p₀)
    (ht : t₁ < t₂) (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    verticallySimpleBoundaryIntegral
        (fun t x ↦ -x * auxFlux ((fun _ _ ↦ 3 * p₀) t x) ((fun _ _ ↦ 0) t x))
        (fun t x ↦ x * (fun _ _ ↦ 0) t x)
        t₁ t₂ (fun _ ↦ x₁) (fun _ ↦ x₂) =
      p₀ * (t₂ - t₁) * (x₂ - x₁) := by
  have hsub : verticallySimpleDomain t₁ t₂ (fun _ ↦ x₁) (fun _ ↦ x₂) ⊆ univ ×ˢ Ioi 0 :=
    fun q hq ↦ ⟨trivial, hx₁.trans_le hq.2.1⟩
  have hbal := weak_contour_momentum_balance (isOpen_univ.prod isOpen_Ioi)
    contDiffOn_const contDiffOn_const (stationary_isTransformedRadialEulerOn 2 hp₀)
    ht.le (fun _ _ ↦ hx.le) hsub
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    continuousOn_const continuousOn_const
    (by simp only [deriv_const']; exact continuousOn_const)
    (by simp only [deriv_const']; exact continuousOn_const)
  rw [hbal, auxFlux_three_mul_zero hp₀.le]
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

end Papers.arxiv_2402_12857
