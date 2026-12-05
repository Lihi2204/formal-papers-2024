module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import Papers.arxiv_2407_00593.TimelikeFrame
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Timelike Quasi-Local Energy, Mass Density, and Optimal Embedding Equation

This module formalizes the new quasi-local energy `QLE^{new}`, surface mass density `ρ^{new}`,
tangential current `j^{new}`, optimal embedding equation `div j^{new} = 0`, and mass nonnegativity
for closed 2-surfaces with timelike mean curvature vector, following Sections 3.1 and 3.2 of
Zhao, Yau, and Andersson (`arXiv:2407.00593v1`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `referenceGaugeAngle`, `timelikeSurfaceAngle`, `tildeRho1`, `tildeRho2`, `timelikeMassDensity`,
  `timelikeCurrent`, `timelikeQLE`, `timelikeQLM`: definitions of the canonical gauge angles,
  auxiliary densities, mass surface density `ρ^{new}`, current `j^{new}`, `QLE^{new}`, and
  `QLM^{new}`.
* `timelikeMassDensity_eq_sqrt`, `timelikeSurfaceAngle_sub_referenceGaugeAngle`,
  `timelikeCurrent_eq_tildeRho1_add_mgradient_arsinh`: algebraic square-root and hyperbolic
  boost-angle identities for `ρ^{new}` and `j^{new}`.
* `timelikeMassDensity_nonneg`, `timelikeMassDensity_pos`, `timelikeQLM_nonneg`: nonnegativity
  and pointwise strict positivity of `ρ^{new}` and `QLM^{new}`.
* `contMDiff_referenceGaugeAngle`, `contMDiff_timelikeSurfaceAngle`,
  `contMDiff_timelikeMassDensity`, `contMDiff_timelikeCurrent`: smoothness of the gauge angles,
  mass density, and current.
* `timelikeQLE_eq_integral_massDensity_add_inner_current`,
  `timelikeQLE_eq_timelikeQLM_of_divergence_eq_zero`: decomposition
  `QLE^{new} = (1 / (8π)) ∫ (ρ^{new} + ⟪j^{new}, ∇τ⟫)` and reduction `QLE^{new} = QLM^{new}`
  under `div j^{new} = 0`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Sections 3.1
and 3.2 (lines 242–296): Definition 3.1 (`\eqref{eq:QLE_timelike}`), tangential current `j^{new}`,
mass density `ρ^{new}`, identity `QLE^{new} = (1 / (8π)) ∫ (ρ^{new} + ⟪j^{new}, ∇τ⟫)`, optimal
embedding equation `div j^{new} = 0`, and nonnegativity of `ρ^{new}` and `QLM^{new}`.

## Formalization notes

None.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2407_00593

/-! ### Quasi-Local Energy, Mass Density, Current, and Optimal Embedding -/

section TimelikeQuasiLocalEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The hyperbolic boost angle `θ₀ = arsinh(-Δτ / (|H₀| √(1 + |∇τ|²)))` of the canonical normal
frame for the reference isometric embedding in Minkowski space. -/
def referenceGaugeAngle (absH0 : M → ℝ) (τ : M → ℝ) (x : M) : ℝ :=
  Real.arsinh (-TauCeti.Manifold.laplaceBeltrami I τ x /
    (absH0 x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)))

/-- Definitional unfolding of `referenceGaugeAngle`. -/
theorem referenceGaugeAngle_def (absH0 : M → ℝ) (τ : M → ℝ) (x : M) :
    referenceGaugeAngle I absH0 τ x =
      Real.arsinh (-TauCeti.Manifold.laplaceBeltrami I τ x /
        (absH0 x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))) :=
  rfl

variable (I) in
/-- The hyperbolic boost angle `θ = arsinh(Δτ / (|H| √(1 - |∇τ|²)))` of the canonical normal
frame for a surface with timelike mean curvature vector. -/
def timelikeSurfaceAngle (absH : M → ℝ) (τ : M → ℝ) (x : M) : ℝ :=
  timelikeGaugeAngle (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
    (TauCeti.Manifold.laplaceBeltrami I τ x)

/-- Definitional unfolding of `timelikeSurfaceAngle`. -/
theorem timelikeSurfaceAngle_def (absH : M → ℝ) (τ : M → ℝ) (x : M) :
    timelikeSurfaceAngle I absH τ x =
      timelikeGaugeAngle (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I τ x) :=
  rfl

variable (I) in
/-- The auxiliary density difference `ρ̃₁` appearing in the timelike optimal embedding current
`j^{new}`. -/
def tildeRho1 (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (absH0 x ^ 2 +
      TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 / (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
    Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) -
  Real.sqrt (absH x ^ 2 +
      TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 / (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
    Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)

/-- Definitional unfolding of `tildeRho1`. -/
theorem tildeRho1_def (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) :
    tildeRho1 I absH0 absH τ x =
      Real.sqrt (absH0 x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) -
      Real.sqrt (absH x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
  rfl

variable (I) in
/-- The auxiliary density sum `ρ̃₂` appearing in the hyperbolic-angle difference formula for
`j^{new}`. -/
def tildeRho2 (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) : ℝ :=
  Real.sqrt (absH0 x ^ 2 +
      TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 / (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
    Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) +
  Real.sqrt (absH x ^ 2 +
      TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 / (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
    Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)

/-- Definitional unfolding of `tildeRho2`. -/
theorem tildeRho2_def (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) :
    tildeRho2 I absH0 absH τ x =
      Real.sqrt (absH0 x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) +
      Real.sqrt (absH x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
  rfl

variable (I) in
/-- The new surface mass density `ρ^{new}` for a surface with timelike mean curvature vector. -/
def timelikeMassDensity (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) : ℝ :=
  absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x) /
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) +
    absH x * Real.cosh (timelikeSurfaceAngle I absH τ x) /
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)

/-- Definitional unfolding of `timelikeMassDensity`. -/
theorem timelikeMassDensity_def (absH0 absH : M → ℝ) (τ : M → ℝ) (x : M) :
    timelikeMassDensity I absH0 absH τ x =
      absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x) /
          Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) +
        absH x * Real.cosh (timelikeSurfaceAngle I absH τ x) /
          Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
  rfl

variable (I) in
/-- The new tangential current vector field `j^{new}` whose divergence-free condition
`div j^{new} = 0` is the optimal embedding equation for timelike mean curvature. -/
def timelikeCurrent (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x)
    (τ : M → ℝ) (x : M) : TangentSpace I x :=
  let θ₀ := referenceGaugeAngle I absH0 τ
  let θ := timelikeSurfaceAngle I absH τ
  ((absH0 x * Real.cosh (θ₀ x)) / Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
      TauCeti.Manifold.mgradient I τ x -
    ((absH x * Real.cosh (θ x)) / Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
      TauCeti.Manifold.mgradient I τ x -
    TauCeti.Manifold.mgradient I (fun y ↦ θ₀ y - θ y) x -
    αH0 x + αJ x

/-- Definitional unfolding of `timelikeCurrent`. -/
theorem timelikeCurrent_def (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x)
    (τ : M → ℝ) (x : M) :
    timelikeCurrent I absH0 absH αH0 αJ τ x =
      ((absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x)) /
          Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
        TauCeti.Manifold.mgradient I τ x -
      ((absH x * Real.cosh (timelikeSurfaceAngle I absH τ x)) /
          Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
        TauCeti.Manifold.mgradient I τ x -
      TauCeti.Manifold.mgradient I
        (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) x -
      αH0 x + αJ x :=
  rfl

section VolumeDefinitions

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The new quasi-local energy `QLE^{new}` for a closed surface with timelike mean curvature
vector, with reference mean curvature norm `absH0`, physical mean curvature norm `absH`,
reference and physical normal-connection vector fields `αH0` and `αJ`, and time function `τ`. -/
def timelikeQLE (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x)
    (τ : M → ℝ) : ℝ :=
  let θ₀ := referenceGaugeAngle I absH0 τ
  let θ := timelikeSurfaceAngle I absH τ
  (1 / (8 * Real.pi)) *
    ∫ x, ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (θ₀ x) * absH0 x +
        θ₀ x * TauCeti.Manifold.laplaceBeltrami I τ x -
        inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x)) -
      (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (θ x) * absH x -
        inner ℝ (TauCeti.Manifold.mgradient I θ x) (TauCeti.Manifold.mgradient I τ x) -
        inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x)))
      ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `timelikeQLE`. -/
theorem timelikeQLE_def (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x)
    (τ : M → ℝ) :
    timelikeQLE I absH0 absH αH0 αJ τ =
      (1 / (8 * Real.pi)) *
        ∫ x, ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
            referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
            inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x)) -
          (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
              Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x -
            inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) x)
              (TauCeti.Manifold.mgradient I τ x) -
            inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x)))
          ∂TauCeti.riemannianVolume I M :=
  rfl

variable (I) in
/-- The new quasi-local mass `QLM^{new} = (1 / (8π)) ∫ ρ^{new} dV` for a closed surface with
timelike mean curvature vector. -/
def timelikeQLM (absH0 absH : M → ℝ) (τ : M → ℝ) : ℝ :=
  (1 / (8 * Real.pi)) *
    ∫ x, timelikeMassDensity I absH0 absH τ x ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `timelikeQLM`. -/
theorem timelikeQLM_def (absH0 absH : M → ℝ) (τ : M → ℝ) :
    timelikeQLM I absH0 absH τ =
      (1 / (8 * Real.pi)) *
        ∫ x, timelikeMassDensity I absH0 absH τ x ∂TauCeti.riemannianVolume I M :=
  rfl

end VolumeDefinitions

private lemma abs_mul_cosh_arsinh_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    a * Real.cosh (Real.arsinh (y / (a * b))) = Real.sqrt (a ^ 2 + y ^ 2 / b ^ 2) := by
  calc a * Real.cosh (Real.arsinh (y / (a * b)))
      = Real.sqrt (a ^ 2) * Real.sqrt (1 + (y / (a * b)) ^ 2) := by
          rw [Real.sqrt_sq ha.le, Real.cosh_arsinh]
    _ = Real.sqrt (a ^ 2 * (1 + (y / (a * b)) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a ^ 2 + y ^ 2 / b ^ 2) := by
          congr 1; field_simp [ha.ne', hb.ne']

private lemma absH0_mul_cosh_referenceGaugeAngle (absH0 τ : M → ℝ) {x : M}
    (habsH0 : 0 < absH0 x) :
    absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x) =
      Real.sqrt (absH0 x ^ 2 +
        TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) := by
  have hb : 0 < Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [referenceGaugeAngle_def, abs_mul_cosh_arsinh_div habsH0 hb, neg_sq,
    Real.sq_sqrt (by positivity)]

private lemma absH_mul_cosh_timelikeSurfaceAngle (absH τ : M → ℝ) {x : M}
    (habsH : 0 < absH x) (hgrad : ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    absH x * Real.cosh (timelikeSurfaceAngle I absH τ x) =
      Real.sqrt (absH x ^ 2 +
        TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
          (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) := by
  have hsub : 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hb : 0 < Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    Real.sqrt_pos.mpr hsub
  rw [timelikeSurfaceAngle_def, timelikeGaugeAngle_def, abs_mul_cosh_arsinh_div habsH hb,
    Real.sq_sqrt hsub.le]

/-- **(a) Equivalence of cosh and square-root formulas for `ρ^{new}`.** When `0 < |H₀|`,
`0 < |H|`, and `‖∇τ‖ < 1`, `timelikeMassDensity` equals the explicit square-root expression. -/
theorem timelikeMassDensity_eq_sqrt (absH0 absH τ : M → ℝ) {x : M}
    (habsH0 : 0 < absH0 x) (habsH : 0 < absH x)
    (hgrad : ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    timelikeMassDensity I absH0 absH τ x =
      Real.sqrt (absH0 x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) +
      Real.sqrt (absH x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) /
        Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) := by
  rw [timelikeMassDensity_def, absH0_mul_cosh_referenceGaugeAngle absH0 τ habsH0,
    absH_mul_cosh_timelikeSurfaceAngle absH τ habsH hgrad]

/-- **(b1) Hyperbolic boost-angle difference identity:** when `0 < |H₀|`, `0 < |H|`, and
`‖∇τ‖ < 1`, `θ - θ₀ = arsinh(ρ̃₂ · Δτ / (|H| · |H₀|))`. -/
theorem timelikeSurfaceAngle_sub_referenceGaugeAngle (absH0 absH τ : M → ℝ) {x : M}
    (habsH0 : 0 < absH0 x) (habsH : 0 < absH x)
    (hgrad : ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    timelikeSurfaceAngle I absH τ x - referenceGaugeAngle I absH0 τ x =
      Real.arsinh (tildeRho2 I absH0 absH τ x * TauCeti.Manifold.laplaceBeltrami I τ x /
        (absH x * absH0 x)) := by
  have hsub : 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hs1 : 0 < Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    Real.sqrt_pos.mpr hsub
  have hsinh_θ : Real.sinh (timelikeSurfaceAngle I absH τ x) =
      TauCeti.Manifold.laplaceBeltrami I τ x /
        (absH x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) := by
    rw [timelikeSurfaceAngle_def, timelikeGaugeAngle_def, Real.sinh_arsinh]
  have hsinh_θ₀ : Real.sinh (referenceGaugeAngle I absH0 τ x) =
      -TauCeti.Manifold.laplaceBeltrami I τ x /
        (absH0 x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) := by
    rw [referenceGaugeAngle_def, Real.sinh_arsinh]
  have hcosh_θ : Real.cosh (timelikeSurfaceAngle I absH τ x) =
      Real.sqrt (absH x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) / absH x := by
    rw [eq_div_iff habsH.ne', mul_comm, absH_mul_cosh_timelikeSurfaceAngle absH τ habsH hgrad]
  have hcosh_θ₀ : Real.cosh (referenceGaugeAngle I absH0 τ x) =
      Real.sqrt (absH0 x ^ 2 +
          TauCeti.Manifold.laplaceBeltrami I τ x ^ 2 /
            (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) / absH0 x := by
    rw [eq_div_iff habsH0.ne', mul_comm, absH0_mul_cosh_referenceGaugeAngle absH0 τ habsH0]
  rw [← Real.arsinh_sinh (timelikeSurfaceAngle I absH τ x - referenceGaugeAngle I absH0 τ x),
    Real.sinh_sub, hsinh_θ, hcosh_θ₀, hcosh_θ, hsinh_θ₀, tildeRho2_def]
  congr 1
  field_simp [habsH0.ne', habsH.ne', hs1.ne', hs2.ne']
  ring

/-- **(b2) Equivalent `ρ̃₁`/`ρ̃₂` expansion of the tangential current `j^{new}`.** When `0 < |H₀|`,
`0 < |H|`, and `‖∇τ‖ < 1` everywhere,
`j^{new} = ρ̃₁ ∇τ + ∇ arsinh(ρ̃₂ Δτ / (|H| |H₀|)) - α_{H₀} + α_J`. -/
theorem timelikeCurrent_eq_tildeRho1_add_mgradient_arsinh
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (τ : M → ℝ)
    (habsH0 : ∀ y, 0 < absH0 y) (habsH : ∀ y, 0 < absH y)
    (hgrad : ∀ y, ‖TauCeti.Manifold.mgradient I τ y‖ < 1) (x : M) :
    timelikeCurrent I absH0 absH αH0 αJ τ x =
      tildeRho1 I absH0 absH τ x • TauCeti.Manifold.mgradient I τ x +
        TauCeti.Manifold.mgradient I
          (fun y ↦ Real.arsinh (tildeRho2 I absH0 absH τ y *
            TauCeti.Manifold.laplaceBeltrami I τ y / (absH y * absH0 y))) x -
        αH0 x + αJ x := by
  have hfun : (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) =
      -(fun y ↦ Real.arsinh (tildeRho2 I absH0 absH τ y *
        TauCeti.Manifold.laplaceBeltrami I τ y / (absH y * absH0 y))) := by
    funext y
    rw [Pi.neg_apply, ← timelikeSurfaceAngle_sub_referenceGaugeAngle absH0 absH τ
      (habsH0 y) (habsH y) (hgrad y)]
    ring
  rw [timelikeCurrent_def, hfun, TauCeti.Manifold.mgradient_neg, sub_neg_eq_add,
    absH0_mul_cosh_referenceGaugeAngle absH0 τ (habsH0 x),
    absH_mul_cosh_timelikeSurfaceAngle absH τ (habsH x) (hgrad x),
    tildeRho1_def, sub_smul]

/-- For a constant time function `τ = c`, `referenceGaugeAngle` vanishes. -/
@[simp]
theorem referenceGaugeAngle_const (absH0 : M → ℝ) (c : ℝ) (x : M) :
    referenceGaugeAngle I absH0 (fun _ ↦ c) x = 0 := by
  simp [referenceGaugeAngle_def, TauCeti.Manifold.laplaceBeltrami_const]

/-- For a constant time function `τ = c`, `timelikeSurfaceAngle` vanishes. -/
@[simp]
theorem timelikeSurfaceAngle_const (absH : M → ℝ) (c : ℝ) (x : M) :
    timelikeSurfaceAngle I absH (fun _ ↦ c) x = 0 := by
  simp [timelikeSurfaceAngle_def, TauCeti.Manifold.laplaceBeltrami_const]

/-- For a constant time function `τ = c`, `timelikeMassDensity` reduces to `|H₀| + |H|`. -/
theorem timelikeMassDensity_const (absH0 absH : M → ℝ) (c : ℝ) (x : M) :
    timelikeMassDensity I absH0 absH (fun _ ↦ c) x = absH0 x + absH x := by
  simp [timelikeMassDensity_def, TauCeti.Manifold.mgradient_const]

/-- For a constant time function `τ = c`, `timelikeCurrent` reduces to `-α_{H₀} + α_J`. -/
theorem timelikeCurrent_const (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x)
    (c : ℝ) (x : M) :
    timelikeCurrent I absH0 absH αH0 αJ (fun _ ↦ c) x = -αH0 x + αJ x := by
  simp [timelikeCurrent_def, TauCeti.Manifold.mgradient_const]

/-- Evaluating `timelikeQLE` at a constant time function `τ = c` yields
`(1 / 8π) ∫_M (|H₀| + |H|) dV`. -/
theorem timelikeQLE_const_eq [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (c : ℝ) :
    timelikeQLE I absH0 absH αH0 αJ (fun _ ↦ c) =
      (1 / (8 * Real.pi)) * ∫ x, (absH0 x + absH x) ∂TauCeti.riemannianVolume I M := by
  simp only [timelikeQLE_def, TauCeti.Manifold.mgradient_const, Pi.zero_apply,
    inner_zero_right, referenceGaugeAngle_const, timelikeSurfaceAngle_const,
    TauCeti.Manifold.laplaceBeltrami_const, Real.cosh_zero, norm_zero]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  norm_num

/-- **(f1) Nonnegativity of `ρ^{new}`:** whenever `0 ≤ |H₀|` and `0 ≤ |H|`, `0 ≤ ρ^{new}`. -/
theorem timelikeMassDensity_nonneg (absH0 absH τ : M → ℝ) {x : M}
    (habsH0 : 0 ≤ absH0 x) (habsH : 0 ≤ absH x) :
    0 ≤ timelikeMassDensity I absH0 absH τ x := by
  rw [timelikeMassDensity_def]
  exact add_nonneg
    (div_nonneg (mul_nonneg habsH0 (Real.cosh_pos _).le) (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg habsH (Real.cosh_pos _).le) (Real.sqrt_nonneg _))

/-- **(f2) Strict positivity of `ρ^{new}`:** whenever `0 < |H₀|` and `0 ≤ |H|`, `0 < ρ^{new}`. -/
theorem timelikeMassDensity_pos (absH0 absH τ : M → ℝ) {x : M}
    (habsH0 : 0 < absH0 x) (habsH : 0 ≤ absH x) :
    0 < timelikeMassDensity I absH0 absH τ x := by
  rw [timelikeMassDensity_def]
  have h1 : 0 < absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x) /
      Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    div_pos (mul_pos habsH0 (Real.cosh_pos _)) (Real.sqrt_pos.mpr (by positivity))
  have h2 : 0 ≤ absH x * Real.cosh (timelikeSurfaceAngle I absH τ x) /
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) :=
    div_nonneg (mul_nonneg habsH (Real.cosh_pos _).le) (Real.sqrt_nonneg _)
  linarith

/-- **(f3) Nonnegativity of `QLM^{new}`:** whenever `0 ≤ |H₀|` and `0 ≤ |H|` everywhere,
`0 ≤ QLM^{new}`. -/
theorem timelikeQLM_nonneg [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (absH0 absH τ : M → ℝ)
    (habsH0 : ∀ x, 0 ≤ absH0 x) (habsH : ∀ x, 0 ≤ absH x) :
    0 ≤ timelikeQLM I absH0 absH τ := by
  rw [timelikeQLM_def]
  exact mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ timelikeMassDensity_nonneg absH0 absH τ (habsH0 x) (habsH x))

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
lemma contMDiff_sqrt_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (f x)) := by
  have hs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ Real.sqrt (Set.Ioi 0) :=
    ((contDiffOn_id (s := Set.Ioi (0 : ℝ))).sqrt fun x hx ↦
      (Set.mem_Ioi.mp hx).ne').contMDiffOn
  exact hs.comp_contMDiff hf fun x ↦ hf_pos x

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_div_ne_zero {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hg_ne : ∀ x, g x ≠ 0) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f x / g x) :=
  (hf.mul (hg.inv₀ hg_ne)).congr fun x ↦ (div_eq_mul_inv (f x) (g x)).symm

end TimelikeQuasiLocalEnergy

section SmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

lemma contMDiff_mgradient_inf {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (T% (TauCeti.Manifold.mgradient I f)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by decide)
  exact TauCeti.Manifold.contMDiff_mgradient (n := ∞) (hf.of_le (by decide))

lemma contMDiff_norm_sq_mgradient_inf {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by decide)
  exact TauCeti.Manifold.contMDiff_norm_sq_mgradient (n := ∞) (hf.of_le (by decide))

lemma contMDiff_laplaceBeltrami_inf {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (TauCeti.Manifold.laplaceBeltrami I f) := by
  exact TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
    (by decide) (by decide) (hf.of_le (by decide))

lemma contMDiff_referenceGaugeAngle {absH0 τ : M → ℝ}
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) :
    ContMDiff I 𝓘(ℝ) ∞ (referenceGaugeAngle I absH0 τ) := by
  have hΔ := contMDiff_laplaceBeltrami_inf hτ
  have hgn := contMDiff_norm_sq_mgradient_inf hτ
  have hsqrt := contMDiff_sqrt_pos (contMDiff_const.add hgn) (fun x ↦
    (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))
  have hden := habsH0.mul hsqrt
  have hden_ne : ∀ x, absH0 x * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
    fun x ↦ (mul_pos (habsH0_pos x) (Real.sqrt_pos.mpr
      (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))).ne'
  exact (Real.contDiff_arsinh.comp_contMDiff
    (contMDiff_div_ne_zero hΔ.neg hden hden_ne)).congr fun x ↦ by
      simp [referenceGaugeAngle_def]

lemma contMDiff_timelikeSurfaceAngle {absH τ : M → ℝ}
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    ContMDiff I 𝓘(ℝ) ∞ (timelikeSurfaceAngle I absH τ) := by
  have hΔ := contMDiff_laplaceBeltrami_inf hτ
  have hgn := contMDiff_norm_sq_mgradient_inf hτ
  have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hsqrt := contMDiff_sqrt_pos (contMDiff_const.sub hgn) hsub_pos
  have hden := habsH.mul hsqrt
  have hden_ne : ∀ x, absH x * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
    fun x ↦ (mul_pos (habsH_pos x) (Real.sqrt_pos.mpr (hsub_pos x))).ne'
  exact (Real.contDiff_arsinh.comp_contMDiff
    (contMDiff_div_ne_zero hΔ hden hden_ne)).congr fun x ↦ by
      simp [timelikeSurfaceAngle_def, timelikeGaugeAngle_def]

lemma contMDiff_timelikeMassDensity {absH0 absH τ : M → ℝ}
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    ContMDiff I 𝓘(ℝ) ∞ (timelikeMassDensity I absH0 absH τ) := by
  have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hgn := contMDiff_norm_sq_mgradient_inf hτ
  have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have h1 := contMDiff_div_ne_zero
    (habsH0.mul (Real.contDiff_cosh.comp_contMDiff hθ₀))
    (contMDiff_sqrt_pos (contMDiff_const.add hgn) (fun x ↦
      (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)))
    fun x ↦ (Real.sqrt_pos.mpr
      (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)).ne'
  have h2 := contMDiff_div_ne_zero
    (habsH.mul (Real.contDiff_cosh.comp_contMDiff hθ))
    (contMDiff_sqrt_pos (contMDiff_const.sub hgn) hsub_pos)
    fun x ↦ (Real.sqrt_pos.mpr (hsub_pos x)).ne'
  exact (h1.add h2).congr fun x ↦ (timelikeMassDensity_def absH0 absH τ x).symm

lemma contMDiff_timelikeCurrent {absH0 absH : M → ℝ}
    {αH0 αJ : (x : M) → TangentSpace I x} {τ : M → ℝ}
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0)) (hαJ : ContMDiff I I.tangent ∞ (T% αJ))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    ContMDiff I I.tangent ∞ (T% (timelikeCurrent I absH0 absH αH0 αJ τ)) := by
  have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have hgrad_dθ := contMDiff_mgradient_inf (hθ₀.sub hθ)
  have hgn := contMDiff_norm_sq_mgradient_inf hτ
  have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hc₀ := contMDiff_div_ne_zero
    (habsH0.mul (Real.contDiff_cosh.comp_contMDiff hθ₀))
    (contMDiff_sqrt_pos (contMDiff_const.add hgn) (fun x ↦
      (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)))
    fun x ↦ (Real.sqrt_pos.mpr
      (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)).ne'
  have hc := contMDiff_div_ne_zero
    (habsH.mul (Real.contDiff_cosh.comp_contMDiff hθ))
    (contMDiff_sqrt_pos (contMDiff_const.sub hgn) hsub_pos)
    fun x ↦ (Real.sqrt_pos.mpr (hsub_pos x)).ne'
  have heq : (T% (timelikeCurrent I absH0 absH αH0 αJ τ)) =
      fun x ↦ TotalSpace.mk' E x
        (((absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x)) /
            Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x -
        ((absH x * Real.cosh (timelikeSurfaceAngle I absH τ x)) /
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x -
        TauCeti.Manifold.mgradient I
          (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) x -
        αH0 x + αJ x) := by
    funext x
    exact congrArg (TotalSpace.mk' E x) (timelikeCurrent_def absH0 absH αH0 αJ τ x)
  rw [heq]
  exact ((((hc₀.smul_section hgrad_τ).sub_section (hc.smul_section hgrad_τ)).sub_section
    hgrad_dθ).sub_section hαH0).add_section hαJ

section ClosedManifoldTheorems

variable [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_inner_tangent
    {X Y : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : Continuous (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (X x) (Y x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hX hY

lemma integral_inner_mgradient_eq_neg_mul_laplace {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∫ x, inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I g x)
        ∂TauCeti.riemannianVolume I M =
      -∫ x, f x * TauCeti.Manifold.laplaceBeltrami I g x ∂TauCeti.riemannianVolume I M := by
  rw [TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
    (hf.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) (hg.of_le (by norm_num)),
    neg_neg]

/-- **Decomposition of `QLE^{new}` into mass density and current pairing.** On a closed smooth
Riemannian manifold with `0 < |H₀|`, `0 < |H|`, and `‖∇τ‖ < 1`,
`QLE^{new} = (1 / (8π)) ∫ (ρ^{new} + ⟪j^{new}, ∇τ⟫) dV`. -/
theorem timelikeQLE_eq_integral_massDensity_add_inner_current
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (τ : M → ℝ)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0)) (hαJ : ContMDiff I I.tangent ∞ (T% αJ))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    timelikeQLE I absH0 absH αH0 αJ τ =
      (1 / (8 * Real.pi)) *
        ∫ x, (timelikeMassDensity I absH0 absH τ x +
            inner ℝ (timelikeCurrent I absH0 absH αH0 αJ τ x)
              (TauCeti.Manifold.mgradient I τ x))
          ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
  have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have hgrad_θ₀ := contMDiff_mgradient_inf hθ₀
  have hΔτ := contMDiff_laplaceBeltrami_inf hτ
  have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
    nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
  have hpt : (fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle I absH0 τ x) * absH0 x +
        referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x -
        inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x)) -
      (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) *
          Real.cosh (timelikeSurfaceAngle I absH τ x) * absH x -
        inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) x)
          (TauCeti.Manifold.mgradient I τ x) -
        inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x))) =
      fun x ↦ (timelikeMassDensity I absH0 absH τ x +
          inner ℝ (timelikeCurrent I absH0 absH αH0 αJ τ x)
            (TauCeti.Manifold.mgradient I τ x)) +
        (referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x +
          inner ℝ (TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) x)
            (TauCeti.Manifold.mgradient I τ x)) := by
    funext x
    have hgrad_sub : TauCeti.Manifold.mgradient I
          (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) x =
        TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) x -
          TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τ) x := by
      have hd1 := (hθ₀.of_le (by norm_num)).mdifferentiable one_ne_zero
      have hd2 := (hθ.of_le (by norm_num)).mdifferentiable one_ne_zero
      have hsub_eq : (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) =
          referenceGaugeAngle I absH0 τ + (-timelikeSurfaceAngle I absH τ) := by
        funext y; simp [sub_eq_add_neg]
      rw [hsub_eq, TauCeti.Manifold.mgradient_add hd1 hd2.neg, Pi.add_apply,
        TauCeti.Manifold.mgradient_neg, sub_eq_add_neg]
    have hs1_sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
    have hs2_sq := Real.sq_sqrt (hsub_pos x).le
    have hs1_ne : Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2_ne : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (hsub_pos x)).ne'
    rw [timelikeMassDensity_def, timelikeCurrent_def, hgrad_sub]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hs1_ne, hs2_ne]
    linear_combination
      (absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x) *
        Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) * hs1_sq +
      (absH x * Real.cosh (timelikeSurfaceAngle I absH τ x) *
        Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) * hs2_sq
  have hint1 : Integrable (fun x ↦
      timelikeMassDensity I absH0 absH τ x +
        inner ℝ (timelikeCurrent I absH0 absH αH0 αJ τ x)
          (TauCeti.Manifold.mgradient I τ x)) μ :=
    ((contMDiff_timelikeMassDensity habsH0 habsH0_pos habsH habsH_pos hτ hgrad).continuous.add
      (continuous_inner_tangent
        (contMDiff_timelikeCurrent habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ hgrad).continuous
        hgrad_τ.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2_1 : Integrable (fun x ↦
      referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x) μ :=
    (hθ₀.continuous.mul hΔτ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2_2 : Integrable (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) x)
        (TauCeti.Manifold.mgradient I τ x)) μ :=
    (continuous_inner_tangent hgrad_θ₀.continuous hgrad_τ.continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦
      referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x +
        inner ℝ (TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) x)
          (TauCeti.Manifold.mgradient I τ x)) μ :=
    hint2_1.fun_add hint2_2
  have hint2_zero : ∫ x, (referenceGaugeAngle I absH0 τ x * TauCeti.Manifold.laplaceBeltrami I τ x +
        inner ℝ (TauCeti.Manifold.mgradient I (referenceGaugeAngle I absH0 τ) x)
          (TauCeti.Manifold.mgradient I τ x)) ∂μ = 0 := by
    rw [integral_add hint2_1 hint2_2, integral_inner_mgradient_eq_neg_mul_laplace hθ₀ hτ,
      add_neg_cancel]
  rw [timelikeQLE_def, hpt, integral_add hint1 hint2, hint2_zero, add_zero]

/-- **(d) Optimal embedding reduction:** when `div j^{new} = 0` everywhere on the closed
manifold `M`, `QLE^{new} = QLM^{new}`. -/
theorem timelikeQLE_eq_timelikeQLM_of_divergence_eq_zero
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (τ : M → ℝ)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0)) (hαJ : ContMDiff I I.tangent ∞ (T% αJ))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1)
    (hdiv : ∀ x, TauCeti.Manifold.divergence I (timelikeCurrent I absH0 absH αH0 αJ τ) x = 0) :
    timelikeQLE I absH0 absH αH0 αJ τ = timelikeQLM I absH0 absH τ := by
  let μ := TauCeti.riemannianVolume I M
  let j := timelikeCurrent I absH0 absH αH0 αJ τ
  have hj := contMDiff_timelikeCurrent habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ hgrad
  have hρ_cont :=
    (contMDiff_timelikeMassDensity habsH0 habsH0_pos habsH habsH_pos hτ hgrad).continuous
  have hinner_cont := continuous_inner_tangent hj.continuous (contMDiff_mgradient_inf hτ).continuous
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := I) (hτ.of_le (by norm_num))
    (HasCompactSupport.of_compactSpace τ) (hj.of_le (by norm_num))
  have hinner_zero : ∫ x, inner ℝ (j x) (TauCeti.Manifold.mgradient I τ x) ∂μ = 0 := by
    have hdiv0 : ∫ x, τ x * TauCeti.Manifold.divergence I j x ∂μ = 0 := by
      dsimp only [j]
      simp only [hdiv, mul_zero]
      exact MeasureTheory.integral_zero M ℝ
    rw [hdiv0] at hibp
    have h0 : ∫ x, (mvfderiv I τ x) (j x) ∂μ = 0 := neg_eq_zero.mp hibp.symm
    simp_rw [← TauCeti.Manifold.inner_mgradient, real_inner_comm] at h0
    exact h0
  rw [timelikeQLE_eq_integral_massDensity_add_inner_current absH0 absH αH0 αJ τ
      habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ hgrad,
    integral_add
      (hρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hinner_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hinner_zero, add_zero, timelikeQLM_def]

end ClosedManifoldTheorems

end SmoothHelpers

end Papers.arxiv_2407_00593
end
