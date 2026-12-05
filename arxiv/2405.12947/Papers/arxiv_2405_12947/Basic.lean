module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Geometry.MinimalSurface.PolarCover
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Hanging Chain Problem with Respect to a Circle: Carriers, Frenet Frame, and Energies

This module develops the geometric, differential-geometric, variational, and phase-plane
foundations for the planar hanging chain problem with respect to the unit circle in Lean with
standard axioms:

1. **Planar circle, rays, distances, and polar curves**: the reference circle `unitCircle`
   ($\mathbb{S}^1 \subset \mathbb{R}^2$), its open right semicircle `unitCircleRight`
   ($\mathbb{S}^1_+$), closed rays `rayFromOrigin`, exact Euclidean distance formulas
   `infDist_unitCircle_eq_abs_norm_sub_one`, `infDist_polarCoords_unitCircle`, and
   `infDist_polarCoords_rayFromOrigin`, and general / nonparametric polar curves `polarCurve`
   and `nonparamCurve` together with their derivatives and arc-length speeds.
2. **Nonparametric polar Frenet apparatus and curvature**: unit tangent `polarUnitTangent`,
   counterclockwise unit normal `polarUnitNormal` via `EuclideanSpace.rotQuarterFinTwoₗᵢ`,
   normal-to-opposite-position angle `polarNormalNegAngle`, signed polar curvature
   `polarCurvature`, inner product and cosine identities, and the Frenet derivative equation
   `hasDerivAt_polarUnitTangent`.
3. **Potential energy functionals and polar bridges**: the classical catenary energy
   `classicalCatenaryEnergy`, intrinsic circle and power-distance energies `circleEnergy` and
   `circlePowerEnergy`, polar and nonparametric radial-graph energies `polarCircleEnergy`,
   `nonparamCircleEnergy`, and `nonparamPowerEnergy`, and integral bridge identities on intervals.
4. **Variational extremals, Euler--Lagrange ODEs, IVPs, and phase-plane vector fields**:
   first-variation critical-point predicates `IsCircleCatenaryPolar`, `IsPowerExtremal`, and
   `IsCircleCatenary`, second-order differential equations `IsCatenaryODE` and
   `IsPowerCatenaryODE`, symmetric initial-value problems `IsCatenaryIVP` and
   `IsPowerCatenaryIVP`, the phase space `phaseDomain`, autonomous vector fields
   `powerPhaseField` and `catenaryPhaseField` with smoothness and local Lipschitz regularity,
   equilibrium characterizations, and constant-radius circular benchmark solutions.

## Main declarations

- `Papers.arxiv_2405_12947.unitCircle`, `Papers.arxiv_2405_12947.unitCircleRight`,
  `Papers.arxiv_2405_12947.rayFromOrigin`,
  `Papers.arxiv_2405_12947.infDist_unitCircle_eq_abs_norm_sub_one`,
  `Papers.arxiv_2405_12947.infDist_polarCoords_unitCircle`,
  `Papers.arxiv_2405_12947.infDist_polarCoords_rayFromOrigin`
- `Papers.arxiv_2405_12947.polarCurve`, `Papers.arxiv_2405_12947.nonparamCurve`,
  `Papers.arxiv_2405_12947.norm_deriv_polarCurve`,
  `Papers.arxiv_2405_12947.norm_deriv_nonparamCurve`
- `Papers.arxiv_2405_12947.polarUnitTangent`, `Papers.arxiv_2405_12947.polarUnitNormal`,
  `Papers.arxiv_2405_12947.polarNormalNegAngle`, `Papers.arxiv_2405_12947.polarCurvature`,
  `Papers.arxiv_2405_12947.inner_polarUnitNormal_nonparamCurve`,
  `Papers.arxiv_2405_12947.cos_polarNormalNegAngle`,
  `Papers.arxiv_2405_12947.hasDerivAt_polarUnitTangent`
- `Papers.arxiv_2405_12947.classicalCatenaryEnergy`, `Papers.arxiv_2405_12947.circleEnergy`,
  `Papers.arxiv_2405_12947.circlePowerEnergy`, `Papers.arxiv_2405_12947.polarCircleEnergy`,
  `Papers.arxiv_2405_12947.nonparamCircleEnergy`, `Papers.arxiv_2405_12947.nonparamPowerEnergy`,
  `Papers.arxiv_2405_12947.circleEnergy_polarCurve_eq`,
  `Papers.arxiv_2405_12947.circleEnergy_nonparamCurve_eq`,
  `Papers.arxiv_2405_12947.circlePowerEnergy_nonparamCurve_eq`
- `Papers.arxiv_2405_12947.IsCircleCatenaryPolar`, `Papers.arxiv_2405_12947.IsPowerExtremal`,
  `Papers.arxiv_2405_12947.IsCircleCatenary`, `Papers.arxiv_2405_12947.IsCatenaryODE`,
  `Papers.arxiv_2405_12947.IsPowerCatenaryODE`, `Papers.arxiv_2405_12947.IsCatenaryIVP`,
  `Papers.arxiv_2405_12947.IsPowerCatenaryIVP`, `Papers.arxiv_2405_12947.phaseDomain`,
  `Papers.arxiv_2405_12947.powerPhaseField`, `Papers.arxiv_2405_12947.catenaryPhaseField`,
  `Papers.arxiv_2405_12947.contDiffOn_powerPhaseField`,
  `Papers.arxiv_2405_12947.locallyLipschitzOn_powerPhaseField`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*):
- Section `\label{s1}` (`\eqref{e0}`, `\eqref{ee0}`): `unitCircle`, `polarCurve`,
  `infDist_unitCircle_eq_abs_norm_sub_one`, `infDist_polarCoords_unitCircle`,
  `classicalCatenaryEnergy`, `circleEnergy`, `polarCircleEnergy`, `circleEnergy_polarCurve_eq`,
  `IsCircleCatenaryPolar`.
- Section `\label{s2}` (`\eqref{eq2}`, `\eqref{ee}`, `\eqref{nn}`, `\eqref{ini}`, `\eqref{eqs}`):
  `nonparamCurve`, `unitCircleRight`, `rayFromOrigin`, `infDist_polarCoords_rayFromOrigin`,
  `polarUnitTangent`, `polarUnitNormal`, `polarNormalNegAngle`, `polarCurvature`,
  `inner_polarUnitNormal_nonparamCurve`, `cos_polarNormalNegAngle`,
  `hasDerivAt_polarUnitTangent`, `nonparamCircleEnergy`, `IsCircleCatenary`, `IsCatenaryODE`,
  `IsCatenaryIVP`, `phaseDomain`, `catenaryPhaseField`, `isCatenaryODE_const_half`,
  `polarCurvature_const_half`.
- Section `\label{s3}` (`\eqref{e2}`, `\eqref{sol2}`, `\eqref{eqs2}`): `circlePowerEnergy`,
  `nonparamPowerEnergy`, `circlePowerEnergy_nonparamCurve_eq`, `IsPowerExtremal`,
  `IsPowerCatenaryODE`, `IsPowerCatenaryIVP`, `powerPhaseField`,
  `contDiffOn_powerPhaseField`, `locallyLipschitzOn_powerPhaseField`.

## Formalization Notes

In `arXiv:2405.12947v1` (Section 2, line 148), after computing
$\langle N, \gamma \rangle = -r^2 / \sqrt{r^2 + r'^2}$, the proof writes
$\cos\varphi = -r / \sqrt{r^2 + r'^2}$ with an extraneous minus sign before concluding
$\kappa = \cos\varphi / (r - 1)$ from $\kappa = r / ((r - 1)\sqrt{r^2 + r'^2})$. Because
$\varphi$ is defined as the angle between $N$ and the opposite vector $-\gamma$, we have
$\langle N, -\gamma \rangle = r^2 / \sqrt{r^2 + r'^2}$ and hence
$\cos\varphi = r / \sqrt{r^2 + r'^2}$ (`cos_polarNormalNegAngle`), which directly reconciles the
two curvature formulas.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2405_12947

/-! ### 1. Planar Circle, Rays, Euclidean Distances, and Polar Curves -/

/-- The unit circle $\mathbb{S}^1 = \{p \in \mathbb{R}^2 \mid \|p\| = 1\}$ centered at the origin
in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

/-- Unfolding identity for `unitCircle`. -/
theorem unitCircle_def : unitCircle = Metric.sphere 0 1 := by rfl

/-- Membership characterization for `unitCircle` in terms of the Euclidean norm. -/
@[simp, grind =]
theorem mem_unitCircle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitCircle ↔ ‖p‖ = 1 := by
  simp [unitCircle]

/-- Coordinate equation $p_0^2 + p_1^2 = 1$ characterizing membership in `unitCircle`. -/
theorem mem_unitCircle_iff_coords {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitCircle ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [mem_unitCircle_iff, ← sq_eq_sq₀ (norm_nonneg p) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]

/-- Every unit-radius polar point `MinimalSurface.polarCoords 1 θ` lies on `unitCircle`. -/
theorem polarCoords_mem_unitCircle (θ : ℝ) :
    MinimalSurface.polarCoords 1 θ ∈ unitCircle := by
  simp

/-- The unit circle `unitCircle` is nonempty. -/
theorem unitCircle_nonempty : unitCircle.Nonempty :=
  ⟨MinimalSurface.polarCoords 1 0, polarCoords_mem_unitCircle 0⟩

/-- The unit circle `unitCircle` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitCircle : IsCompact unitCircle := isCompact_sphere 0 1

/-- The unit circle `unitCircle` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitCircle : IsClosed unitCircle := Metric.isClosed_sphere

/-- The open right semicircle $\mathbb{S}^1_+ = \{p \in \mathbb{S}^1 \mid p_0 > 0\}$. -/
def unitCircleRight : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ unitCircle | 0 < p 0}

/-- Unfolding identity for `unitCircleRight`. -/
theorem unitCircleRight_def : unitCircleRight = {p ∈ unitCircle | 0 < p 0} := by rfl

/-- Membership characterization for `unitCircleRight`. -/
@[simp, grind =]
theorem mem_unitCircleRight_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitCircleRight ↔ ‖p‖ = 1 ∧ 0 < p 0 := by
  simp [unitCircleRight]

/-- The open right semicircle `unitCircleRight` is contained in `unitCircle`. -/
theorem unitCircleRight_subset_unitCircle : unitCircleRight ⊆ unitCircle :=
  fun _ hp ↦ hp.1

/-- For any angle $\theta \in (-\pi/2, \pi/2)$, `MinimalSurface.polarCoords 1 θ` belongs to
`unitCircleRight`. -/
theorem polarCoords_mem_unitCircleRight {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    MinimalSurface.polarCoords 1 θ ∈ unitCircleRight := by
  rw [mem_unitCircleRight_iff]
  exact ⟨by simp, by simpa using Real.cos_pos_of_mem_Ioo hθ⟩

/-- The open right semicircle `unitCircleRight` is nonempty. -/
theorem unitCircleRight_nonempty : unitCircleRight.Nonempty := by
  refine ⟨MinimalSurface.polarCoords 1 0, polarCoords_mem_unitCircleRight ⟨?_, ?_⟩⟩ <;>
    linarith [Real.pi_pos]

/-- Closed ray $\{r (\cos\theta, \sin\theta) \mid r \ge 0\}$ from the origin in `ℝ²` at angle
`θ`. -/
def rayFromOrigin (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ r ≥ 0, p = MinimalSurface.polarCoords r θ}

/-- Unfolding identity for `rayFromOrigin`. -/
theorem rayFromOrigin_def (θ : ℝ) :
    rayFromOrigin θ = {p | ∃ r ≥ 0, p = MinimalSurface.polarCoords r θ} := by rfl

/-- Membership characterization for `rayFromOrigin θ`. -/
@[simp, grind =]
theorem mem_rayFromOrigin_iff {θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rayFromOrigin θ ↔ ∃ r ≥ 0, p = MinimalSurface.polarCoords r θ := by rfl

/-- The origin belongs to `rayFromOrigin θ` for every angle `θ`. -/
theorem zero_mem_rayFromOrigin (θ : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rayFromOrigin θ :=
  ⟨0, le_rfl, (MinimalSurface.polarCoords_zero_left θ).symm⟩

/-- Every polar point with nonnegative radius `0 ≤ r` at angle `θ` belongs to `rayFromOrigin θ`. -/
theorem polarCoords_mem_rayFromOrigin {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    MinimalSurface.polarCoords r θ ∈ rayFromOrigin θ :=
  ⟨r, hr, rfl⟩

/-- Every ray `rayFromOrigin θ` is nonempty. -/
theorem rayFromOrigin_nonempty (θ : ℝ) : (rayFromOrigin θ).Nonempty :=
  ⟨0, zero_mem_rayFromOrigin θ⟩

/-- Periodicity of `rayFromOrigin θ` under shifting the angle by `2π`. -/
@[simp]
theorem rayFromOrigin_add_two_pi (θ : ℝ) :
    rayFromOrigin (θ + 2 * Real.pi) = rayFromOrigin θ := by
  ext p
  simp

/-- The Euclidean distance `Metric.infDist x unitCircle` from any point $x \in \mathbb{R}^2$ to the
unit circle $\mathbb{S}^1$ equals $|\|x\| - 1|$. -/
theorem infDist_unitCircle_eq_abs_norm_sub_one (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x unitCircle = |‖x‖ - 1| := by
  refine le_antisymm ?_ ?_
  · by_cases hx : x = 0
    · subst hx
      have hmem : MinimalSurface.polarCoords 1 0 ∈ unitCircle := polarCoords_mem_unitCircle 0
      calc
        Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) unitCircle
            ≤ dist 0 (MinimalSurface.polarCoords 1 0) := Metric.infDist_le_dist_of_mem hmem
        _ = |‖(0 : EuclideanSpace ℝ (Fin 2))‖ - 1| := by simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y₀ : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hy₀_norm : ‖y₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hy₀ : y₀ ∈ unitCircle := mem_unitCircle_iff.mpr hy₀_norm
      have hx_eq : x = ‖x‖ • y₀ := by
        simp [y₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      have hxy₀ : x - y₀ = (‖x‖ - 1) • y₀ := by
        rw [sub_smul, one_smul, ← hx_eq]
      have hdist : dist x y₀ = |‖x‖ - 1| := by
        rw [dist_eq_norm, hxy₀, norm_smul, Real.norm_eq_abs, hy₀_norm, mul_one]
      exact (Metric.infDist_le_dist_of_mem hy₀).trans_eq hdist
  · rw [Metric.le_infDist unitCircle_nonempty]
    intro y hy
    rw [mem_unitCircle_iff] at hy
    rw [dist_eq_norm, ← hy]
    exact abs_norm_sub_norm_le x y

/-- For `0 ≤ r`, the Euclidean distance from `MinimalSurface.polarCoords r θ` to `unitCircle` is
`|r - 1|`. -/
theorem infDist_polarCoords_unitCircle {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    Metric.infDist (MinimalSurface.polarCoords r θ) unitCircle = |r - 1| := by
  rw [infDist_unitCircle_eq_abs_norm_sub_one, MinimalSurface.norm_polarCoords_of_nonneg hr]

/-- Squared Euclidean distance between two points in polar coordinates, expressed via angular
difference $\theta_1 - \theta_2$. -/
theorem dist_sq_polarCoords (r₁ θ₁ r₂ θ₂ : ℝ) :
    dist (MinimalSurface.polarCoords r₁ θ₁) (MinimalSurface.polarCoords r₂ θ₂) ^ 2 =
      (r₁ * Real.cos (θ₁ - θ₂) - r₂) ^ 2 + (r₁ * Real.sin (θ₁ - θ₂)) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, MinimalSurface.polarCoords_apply_zero,
    MinimalSurface.polarCoords_apply_one]
  calc
    (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2
        = r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) -
            2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) +
            r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) := by ring
    _ = r₁ ^ 2 * 1 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) + r₂ ^ 2 * 1 := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, Real.cos_sub]
    _ = r₁ ^ 2 * (Real.cos (θ₁ - θ₂) ^ 2 + Real.sin (θ₁ - θ₂) ^ 2) -
            2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) + r₂ ^ 2 := by
          rw [Real.cos_sq_add_sin_sq]; ring
    _ = (r₁ * Real.cos (θ₁ - θ₂) - r₂) ^ 2 + (r₁ * Real.sin (θ₁ - θ₂)) ^ 2 := by ring

/-- When $r \ge 0$ and $\cos(\varphi - \theta) \ge 0$, the Euclidean distance from
`MinimalSurface.polarCoords r φ` to `rayFromOrigin θ` equals $r |\sin(\varphi - \theta)|$. -/
theorem infDist_polarCoords_rayFromOrigin {r θ φ : ℝ} (hr : 0 ≤ r)
    (hcos : 0 ≤ Real.cos (φ - θ)) :
    Metric.infDist (MinimalSurface.polarCoords r φ) (rayFromOrigin θ) =
      r * |Real.sin (φ - θ)| := by
  have hr_sin_nonneg : 0 ≤ r * |Real.sin (φ - θ)| := mul_nonneg hr (abs_nonneg _)
  refine le_antisymm ?_ ?_
  · have ht₀ : 0 ≤ r * Real.cos (φ - θ) := mul_nonneg hr hcos
    have hp₀ : MinimalSurface.polarCoords (r * Real.cos (φ - θ)) θ ∈ rayFromOrigin θ :=
      polarCoords_mem_rayFromOrigin ht₀ θ
    have hdist :
        dist (MinimalSurface.polarCoords r φ)
          (MinimalSurface.polarCoords (r * Real.cos (φ - θ)) θ) = r * |Real.sin (φ - θ)| := by
      refine (sq_eq_sq₀ dist_nonneg hr_sin_nonneg).mp ?_
      rw [dist_sq_polarCoords, sub_self, mul_pow, mul_pow, sq_abs]
      ring
    exact (Metric.infDist_le_dist_of_mem hp₀).trans_eq hdist
  · rw [Metric.le_infDist (rayFromOrigin_nonempty θ)]
    rintro p ⟨t, _, rfl⟩
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [dist_sq_polarCoords, mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg (r * Real.cos (φ - θ) - t)]

/-- Planar curve $\gamma(s) = (r(s) \cos \theta(s), r(s) \sin \theta(s))$ parameterized in polar
coordinates by radial function `r` and angular function `θ`. -/
noncomputable def polarCurve (r θ : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  MinimalSurface.polarCoords (r s) (θ s)

/-- Unfolding identity for `polarCurve`. -/
theorem polarCurve_def (r θ : ℝ → ℝ) :
    polarCurve r θ = fun s ↦ MinimalSurface.polarCoords (r s) (θ s) := by rfl

/-- Pointwise evaluation of `polarCurve` via `MinimalSurface.polarCoords`. -/
@[simp, grind =]
theorem polarCurve_apply (r θ : ℝ → ℝ) (s : ℝ) :
    polarCurve r θ s = MinimalSurface.polarCoords (r s) (θ s) := by rfl

/-- First Cartesian coordinate of `polarCurve r θ s`. -/
theorem polarCurve_apply_zero (r θ : ℝ → ℝ) (s : ℝ) :
    polarCurve r θ s 0 = r s * Real.cos (θ s) := by
  simp

/-- Second Cartesian coordinate of `polarCurve r θ s`. -/
theorem polarCurve_apply_one (r θ : ℝ → ℝ) (s : ℝ) :
    polarCurve r θ s 1 = r s * Real.sin (θ s) := by
  simp

/-- Nonparametric radial-graph polar curve $\gamma(s) = (r(s) \cos s, r(s) \sin s)$ parameterized
directly by the polar angle $s$. -/
noncomputable def nonparamCurve (r : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  MinimalSurface.polarCoords (r s) s

/-- Unfolding identity for `nonparamCurve`. -/
theorem nonparamCurve_def (r : ℝ → ℝ) :
    nonparamCurve r = fun s ↦ MinimalSurface.polarCoords (r s) s := by rfl

/-- Pointwise evaluation of `nonparamCurve` via `MinimalSurface.polarCoords`. -/
@[simp, grind =]
theorem nonparamCurve_apply (r : ℝ → ℝ) (s : ℝ) :
    nonparamCurve r s = MinimalSurface.polarCoords (r s) s := by rfl

/-- First Cartesian coordinate of `nonparamCurve r s`. -/
theorem nonparamCurve_apply_zero (r : ℝ → ℝ) (s : ℝ) :
    nonparamCurve r s 0 = r s * Real.cos s := by
  simp

/-- Second Cartesian coordinate of `nonparamCurve r s`. -/
theorem nonparamCurve_apply_one (r : ℝ → ℝ) (s : ℝ) :
    nonparamCurve r s 1 = r s * Real.sin s := by
  simp

/-- `nonparamCurve r` is the specialization of `polarCurve r θ` to `θ = id`. -/
theorem nonparamCurve_eq_polarCurve_id (r : ℝ → ℝ) :
    nonparamCurve r = polarCurve r id := by rfl

private lemma hasDerivAt_euclidean_fin_two {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (v 0) s)
    (h1 : HasDerivAt (fun t ↦ f t 1) (v 1) s) :
    HasDerivAt f v s := by
  have hfeq : (fun t ↦ f t 0 • EuclideanSpace.single 0 (1 : ℝ) +
      f t 1 • EuclideanSpace.single 1 (1 : ℝ)) = f := by
    ext t i; fin_cases i <;> simp
  have hveq : v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) = v := by
    ext i; fin_cases i <;> simp
  rw [← hfeq, ← hveq]
  exact (h0.smul_const _).add (h1.smul_const _)

/-- Derivative of `polarCurve r θ` at `s` when `HasDerivAt r r' s` and `HasDerivAt θ θ' s`. -/
theorem hasDerivAt_polarCurve {r θ : ℝ → ℝ} {r' θ' s : ℝ}
    (hr : HasDerivAt r r' s) (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (polarCurve r θ)
      (WithLp.toLp 2 ![r' * Real.cos (θ s) - r s * Real.sin (θ s) * θ',
        r' * Real.sin (θ s) + r s * Real.cos (θ s) * θ']) s := by
  refine hasDerivAt_euclidean_fin_two ?_ ?_
  · have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ s) * θ') s :=
      (Real.hasDerivAt_cos (θ s)).comp s hθ
    have hmul : HasDerivAt (fun t ↦ polarCurve r θ t 0)
        (r' * Real.cos (θ s) + r s * (-Real.sin (θ s) * θ')) s := by
      simp_rw [polarCurve_apply_zero]
      exact hr.fun_mul hcos
    refine hmul.congr_deriv ?_
    change r' * Real.cos (θ s) + r s * (-Real.sin (θ s) * θ') =
      r' * Real.cos (θ s) - r s * Real.sin (θ s) * θ'
    ring
  · have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ s) * θ') s :=
      (Real.hasDerivAt_sin (θ s)).comp s hθ
    have hmul : HasDerivAt (fun t ↦ polarCurve r θ t 1)
        (r' * Real.sin (θ s) + r s * (Real.cos (θ s) * θ')) s := by
      simp_rw [polarCurve_apply_one]
      exact hr.fun_mul hsin
    refine hmul.congr_deriv ?_
    change r' * Real.sin (θ s) + r s * (Real.cos (θ s) * θ') =
      r' * Real.sin (θ s) + r s * Real.cos (θ s) * θ'
    ring

/-- Explicit formula for `deriv (polarCurve r θ) s` when `r` and `θ` are differentiable at `s`. -/
theorem deriv_polarCurve {r θ : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hθ : DifferentiableAt ℝ θ s) :
    deriv (polarCurve r θ) s =
      WithLp.toLp 2 ![deriv r s * Real.cos (θ s) - r s * Real.sin (θ s) * deriv θ s,
        deriv r s * Real.sin (θ s) + r s * Real.cos (θ s) * deriv θ s] :=
  (hasDerivAt_polarCurve hr.hasDerivAt hθ.hasDerivAt).deriv

/-- Speed formula $\|\gamma'(s)\| = \sqrt{r(s)^2 \theta'(s)^2 + r'(s)^2}$ for `polarCurve r θ`. -/
theorem norm_deriv_polarCurve {r θ : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hθ : DifferentiableAt ℝ θ s) :
    ‖deriv (polarCurve r θ) s‖ = √(r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) := by
  rw [deriv_polarCurve hr hθ, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (deriv r s * Real.cos (θ s) - r s * Real.sin (θ s) * deriv θ s) ^ 2 +
      (deriv r s * Real.sin (θ s) + r s * Real.cos (θ s) * deriv θ s) ^ 2 =
    r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2
  linear_combination (r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) * Real.cos_sq_add_sin_sq (θ s)

/-- Derivative of `nonparamCurve r` at `s` when `HasDerivAt r r' s`. -/
theorem hasDerivAt_nonparamCurve {r : ℝ → ℝ} {r' s : ℝ} (hr : HasDerivAt r r' s) :
    HasDerivAt (nonparamCurve r)
      (WithLp.toLp 2 ![r' * Real.cos s - r s * Real.sin s,
        r' * Real.sin s + r s * Real.cos s]) s := by
  simpa [nonparamCurve_eq_polarCurve_id] using hasDerivAt_polarCurve hr (hasDerivAt_id s)

/-- Explicit formula for `deriv (nonparamCurve r) s` when `r` is differentiable at `s`. -/
theorem deriv_nonparamCurve {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    deriv (nonparamCurve r) s =
      WithLp.toLp 2 ![deriv r s * Real.cos s - r s * Real.sin s,
        deriv r s * Real.sin s + r s * Real.cos s] :=
  (hasDerivAt_nonparamCurve hr.hasDerivAt).deriv

/-- First coordinate of `deriv (nonparamCurve r) s` when `r` is differentiable at `s`. -/
theorem deriv_nonparamCurve_apply_zero {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    deriv (nonparamCurve r) s 0 = deriv r s * Real.cos s - r s * Real.sin s := by
  rw [deriv_nonparamCurve hr]; rfl

/-- Second coordinate of `deriv (nonparamCurve r) s` when `r` is differentiable at `s`. -/
theorem deriv_nonparamCurve_apply_one {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    deriv (nonparamCurve r) s 1 = deriv r s * Real.sin s + r s * Real.cos s := by
  rw [deriv_nonparamCurve hr]; rfl

/-- Speed formula $\|\gamma'(s)\| = \sqrt{r(s)^2 + r'(s)^2}$ for `nonparamCurve r`. -/
theorem norm_deriv_nonparamCurve {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    ‖deriv (nonparamCurve r) s‖ = √(r s ^ 2 + deriv r s ^ 2) := by
  simpa [nonparamCurve_eq_polarCurve_id] using norm_deriv_polarCurve hr differentiableAt_id

/-! ### 2. Frenet Apparatus and Polar Curvature -/

/-- Unit tangent vector $T(s) = (r(s)^2 + r'(s)^2)^{-1/2} \gamma'(s)$ of `nonparamCurve r`. -/
noncomputable def polarUnitTangent (r : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (√(r s ^ 2 + deriv r s ^ 2))⁻¹ • deriv (nonparamCurve r) s

/-- Unfolding identity for `polarUnitTangent`. -/
theorem polarUnitTangent_def (r : ℝ → ℝ) (s : ℝ) :
    polarUnitTangent r s = (√(r s ^ 2 + deriv r s ^ 2))⁻¹ • deriv (nonparamCurve r) s := by rfl

/-- Counterclockwise unit normal vector $N(s) = J(T(s))$ of `nonparamCurve r`, obtained by applying
`EuclideanSpace.rotQuarterFinTwoₗᵢ` to `polarUnitTangent r s`. -/
noncomputable def polarUnitNormal (r : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (polarUnitTangent r s)

/-- Unfolding identity for `polarUnitNormal`. -/
theorem polarUnitNormal_def (r : ℝ → ℝ) (s : ℝ) :
    polarUnitNormal r s = EuclideanSpace.rotQuarterFinTwoₗᵢ (polarUnitTangent r s) := by rfl

/-- Unoriented Euclidean angle $\varphi(s) \in [0, \pi]$ between `polarUnitNormal r s` and the
opposite position vector `-nonparamCurve r s`. -/
noncomputable def polarNormalNegAngle (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  InnerProductGeometry.angle (polarUnitNormal r s) (-nonparamCurve r s)

/-- Unfolding identity for `polarNormalNegAngle`. -/
theorem polarNormalNegAngle_def (r : ℝ → ℝ) (s : ℝ) :
    polarNormalNegAngle r s =
      InnerProductGeometry.angle (polarUnitNormal r s) (-nonparamCurve r s) := by rfl

/-- Signed planar curvature
$\kappa(s) = (2 r'(s)^2 + r(s)^2 - r(s) r''(s)) / (r(s)^2 + r'(s)^2)^{3/2}$ of `nonparamCurve r`
in polar coordinates. -/
noncomputable def polarCurvature (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * deriv r s ^ 2 + r s ^ 2 - r s * deriv (deriv r) s) /
    (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2)

/-- Unfolding identity for `polarCurvature`. -/
theorem polarCurvature_def (r : ℝ → ℝ) (s : ℝ) :
    polarCurvature r s =
      (2 * deriv r s ^ 2 + r s ^ 2 - r s * deriv (deriv r) s) /
        (r s ^ 2 + deriv r s ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- First coordinate of `polarUnitTangent r s` when `r` is differentiable at `s`. -/
theorem polarUnitTangent_apply_zero {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    polarUnitTangent r s 0 =
      (deriv r s * Real.cos s - r s * Real.sin s) / √(r s ^ 2 + deriv r s ^ 2) := by
  rw [polarUnitTangent_def, PiLp.smul_apply, smul_eq_mul, deriv_nonparamCurve_apply_zero hr,
    inv_mul_eq_div]

/-- Second coordinate of `polarUnitTangent r s` when `r` is differentiable at `s`. -/
theorem polarUnitTangent_apply_one {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    polarUnitTangent r s 1 =
      (deriv r s * Real.sin s + r s * Real.cos s) / √(r s ^ 2 + deriv r s ^ 2) := by
  rw [polarUnitTangent_def, PiLp.smul_apply, smul_eq_mul, deriv_nonparamCurve_apply_one hr,
    inv_mul_eq_div]

/-- First coordinate of `polarUnitNormal r s` when `r` is differentiable at `s`. -/
theorem polarUnitNormal_apply_zero {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    polarUnitNormal r s 0 =
      (-deriv r s * Real.sin s - r s * Real.cos s) / √(r s ^ 2 + deriv r s ^ 2) := by
  rw [polarUnitNormal_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    polarUnitTangent_apply_one hr, ← neg_div]
  ring

/-- Second coordinate of `polarUnitNormal r s` when `r` is differentiable at `s`. -/
theorem polarUnitNormal_apply_one {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    polarUnitNormal r s 1 =
      (deriv r s * Real.cos s - r s * Real.sin s) / √(r s ^ 2 + deriv r s ^ 2) := by
  rw [polarUnitNormal_def, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
    polarUnitTangent_apply_zero hr]

/-- When `r` is differentiable at `s` and $r(s)^2 + r'(s)^2 \ne 0$, `polarUnitTangent r s` has
Euclidean norm `1`. -/
theorem norm_polarUnitTangent {r : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hne : r s ^ 2 + deriv r s ^ 2 ≠ 0) :
    ‖polarUnitTangent r s‖ = 1 := by
  have hpos : 0 < r s ^ 2 + deriv r s ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  have hsqrt_pos : 0 < √(r s ^ 2 + deriv r s ^ 2) := Real.sqrt_pos.mpr hpos
  rw [polarUnitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos,
    norm_deriv_nonparamCurve hr, inv_mul_cancel₀ hsqrt_pos.ne']

/-- When `r` is differentiable at `s` and $r(s)^2 + r'(s)^2 \ne 0$, `polarUnitNormal r s` has
Euclidean norm `1`. -/
theorem norm_polarUnitNormal {r : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hne : r s ^ 2 + deriv r s ^ 2 ≠ 0) :
    ‖polarUnitNormal r s‖ = 1 := by
  rw [polarUnitNormal_def, LinearIsometryEquiv.norm_map, norm_polarUnitTangent hr hne]

/-- Orthogonality $\langle T(s), N(s) \rangle = 0$ between `polarUnitTangent` and
`polarUnitNormal`. -/
@[simp, grind =]
theorem inner_polarUnitTangent_polarUnitNormal (r : ℝ → ℝ) (s : ℝ) :
    ⟪polarUnitTangent r s, polarUnitNormal r s⟫_ℝ = 0 :=
  EuclideanSpace.inner_self_rotQuarterFinTwoₗᵢ (polarUnitTangent r s)

/-- Orthogonality $\langle N(s), T(s) \rangle = 0$ between `polarUnitNormal` and
`polarUnitTangent`. -/
@[simp, grind =]
theorem inner_polarUnitNormal_polarUnitTangent (r : ℝ → ℝ) (s : ℝ) :
    ⟪polarUnitNormal r s, polarUnitTangent r s⟫_ℝ = 0 :=
  EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self (polarUnitTangent r s)

/-- Euclidean inner product $\langle N(s), \gamma(s) \rangle = -r(s)^2 / \sqrt{r(s)^2 + r'(s)^2}$
when `r` is differentiable at `s`. -/
theorem inner_polarUnitNormal_nonparamCurve {r : ℝ → ℝ} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    ⟪polarUnitNormal r s, nonparamCurve r s⟫_ℝ =
      -(r s ^ 2) / √(r s ^ 2 + deriv r s ^ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, polarUnitNormal_apply_zero hr,
    polarUnitNormal_apply_one hr, nonparamCurve_apply, MinimalSurface.polarCoords_apply_zero,
    MinimalSurface.polarCoords_apply_one]
  calc
    r s * Real.cos s * ((-deriv r s * Real.sin s - r s * Real.cos s) /
          √(r s ^ 2 + deriv r s ^ 2)) +
        r s * Real.sin s * ((deriv r s * Real.cos s - r s * Real.sin s) /
          √(r s ^ 2 + deriv r s ^ 2))
      = -(r s ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2)) / √(r s ^ 2 + deriv r s ^ 2) := by ring
    _ = -(r s ^ 2) / √(r s ^ 2 + deriv r s ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Cosine identity $\cos\varphi(s) = r(s) / \sqrt{r(s)^2 + r'(s)^2}$ for the angle
`polarNormalNegAngle r s` between `polarUnitNormal r s` and `-nonparamCurve r s` when `r` is
differentiable at `s` and $r(s) > 0$. -/
theorem cos_polarNormalNegAngle {r : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hr_pos : 0 < r s) :
    Real.cos (polarNormalNegAngle r s) = r s / √(r s ^ 2 + deriv r s ^ 2) := by
  have hpos : 0 < r s ^ 2 + deriv r s ^ 2 := by positivity
  have hsqrt_ne : √(r s ^ 2 + deriv r s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [polarNormalNegAngle_def, InnerProductGeometry.cos_angle, inner_neg_right,
    inner_polarUnitNormal_nonparamCurve hr, norm_polarUnitNormal hr hpos.ne', norm_neg,
    nonparamCurve_apply, MinimalSurface.norm_polarCoords_of_nonneg hr_pos.le]
  have hr_ne : r s ≠ 0 := hr_pos.ne'
  field_simp [hr_ne, hsqrt_ne]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma frenet_quotient_eq {u' u d' K n D S : ℝ}
    (hS : S ≠ 0) (hD : D ≠ 0) (hS2 : S ^ 2 = D)
    (hpoly : u' * D - u * d' = K * n) :
    (u' * S - u * (d' / S)) / S ^ 2 = K / (D * S) * S * (n / S) := by
  have hDS : D * S ≠ 0 := mul_ne_zero hD hS
  have hLHS : (u' * S - u * (d' / S)) / S ^ 2 = (u' * D - u * d') / (D * S) := by
    rw [hS2, div_eq_div_iff hD hDS]
    calc
      (u' * S - u * (d' / S)) * (D * S)
          = u' * S ^ 2 * D - u * (d' / S * S) * D := by ring
      _ = (u' * D - u * d') * D := by rw [hS2, div_mul_cancel₀ _ hS]; ring
  have hRHS : K / (D * S) * S * (n / S) = K * n / (D * S) := by
    calc
      K / (D * S) * S * (n / S) = K * n / (D * S) * (S / S) := by ring
      _ = K * n / (D * S) := by rw [div_self hS, mul_one]
  rw [hLHS, hRHS, hpoly]

private lemma differentiableAt_deriv_of_contDiffAt_two {r : ℝ → ℝ} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) : DifferentiableAt ℝ (deriv r) s := by
  have hr' : ContDiffAt ℝ ((1 : ℕ) + 1) r s := hr
  obtain ⟨f', ⟨u, hu, hfd⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hr'
  have heq : deriv r =ᶠ[𝓝 s] fun t ↦ f' t 1 := by
    filter_upwards [hu] with t ht using (hfd t ht).hasDerivAt.deriv
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s
    hf').differentiableAt one_ne_zero).congr_of_eventuallyEq heq

/-- Frenet derivative equation $T'(s) = \kappa(s) \sqrt{r(s)^2 + r'(s)^2}\, N(s)$ for
`polarUnitTangent r` when `r` is differentiable on a neighborhood of `s`, `deriv r` is
differentiable at `s`, and $r(s)^2 + r'(s)^2 \ne 0$. -/
theorem hasDerivAt_polarUnitTangent {r : ℝ → ℝ} {s : ℝ}
    (hr : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ r t)
    (hdr : DifferentiableAt ℝ (deriv r) s)
    (hne : r s ^ 2 + deriv r s ^ 2 ≠ 0) :
    HasDerivAt (polarUnitTangent r)
      ((polarCurvature r s * √(r s ^ 2 + deriv r s ^ 2)) • polarUnitNormal r s) s := by
  have hrs : DifferentiableAt ℝ r s := hr.self_of_nhds
  set D : ℝ := r s ^ 2 + deriv r s ^ 2
  have hD_pos : 0 < D := lt_of_le_of_ne (by positivity) hne.symm
  have hsqrt_pos : 0 < √D := Real.sqrt_pos.mpr hD_pos
  have hsq : HasDerivAt (fun t ↦ r t ^ 2 + deriv r t ^ 2)
      (2 * r s * deriv r s + 2 * deriv r s * deriv (deriv r) s) s := by
    have h1 : HasDerivAt (fun t ↦ r t ^ 2) (2 * r s * deriv r s) s := by
      simp_rw [sq]
      exact (hrs.hasDerivAt.fun_mul hrs.hasDerivAt).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ deriv r t ^ 2) (2 * deriv r s * deriv (deriv r) s) s := by
      simp_rw [sq]
      exact (hdr.hasDerivAt.fun_mul hdr.hasDerivAt).congr_deriv (by ring)
    exact h1.add h2
  have hsqrt : HasDerivAt (fun t ↦ √(r t ^ 2 + deriv r t ^ 2))
      ((r s * deriv r s + deriv r s * deriv (deriv r) s) / √D) s := by
    refine (hsq.sqrt hne).congr_deriv ?_
    have hs_ne : √D ≠ 0 := hsqrt_pos.ne'
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_ne) hs_ne]
    ring
  let u₀ : ℝ → ℝ := fun t ↦ deriv r t * Real.cos t - r t * Real.sin t
  let u₁ : ℝ → ℝ := fun t ↦ deriv r t * Real.sin t + r t * Real.cos t
  have hu₀ : HasDerivAt u₀
      (deriv (deriv r) s * Real.cos s + deriv r s * (-Real.sin s) -
        (deriv r s * Real.sin s + r s * Real.cos s)) s :=
    (hdr.hasDerivAt.fun_mul (Real.hasDerivAt_cos s)).sub
      (hrs.hasDerivAt.fun_mul (Real.hasDerivAt_sin s))
  have hu₁ : HasDerivAt u₁
      (deriv (deriv r) s * Real.sin s + deriv r s * Real.cos s +
        (deriv r s * Real.cos s + r s * (-Real.sin s))) s :=
    (hdr.hasDerivAt.fun_mul (Real.hasDerivAt_sin s)).add
      (hrs.hasDerivAt.fun_mul (Real.hasDerivAt_cos s))
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![u₀ t / √(r t ^ 2 + deriv r t ^ 2), u₁ t / √(r t ^ 2 + deriv r t ^ 2)]
  have hFeq : polarUnitTangent r =ᶠ[𝓝 s] F := by
    filter_upwards [hr] with t ht
    ext i
    fin_cases i
    · exact polarUnitTangent_apply_zero ht
    · exact polarUnitTangent_apply_one ht
  have hF : HasDerivAt F
      ((polarCurvature r s * √D) • polarUnitNormal r s) s := by
    refine hasDerivAt_euclidean_fin_two ?_ ?_
    · refine (hu₀.div hsqrt hsqrt_pos.ne').congr_deriv ?_
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitNormal_apply_zero hrs, polarCurvature_def,
        rpow_three_halves_eq_mul_sqrt hD_pos]
      exact frenet_quotient_eq hsqrt_pos.ne' hD_pos.ne' (Real.sq_sqrt hD_pos.le)
        (by dsimp only [u₀, D]; ring)
    · refine (hu₁.div hsqrt hsqrt_pos.ne').congr_deriv ?_
      rw [PiLp.smul_apply, smul_eq_mul, polarUnitNormal_apply_one hrs, polarCurvature_def,
        rpow_three_halves_eq_mul_sqrt hD_pos]
      exact frenet_quotient_eq hsqrt_pos.ne' hD_pos.ne' (Real.sq_sqrt hD_pos.le)
        (by dsimp only [u₁, D]; ring)
  exact hF.congr_of_eventuallyEq hFeq

/-- Specialization of `hasDerivAt_polarUnitTangent` when `r` is $C^2$ at `s`. -/
theorem hasDerivAt_polarUnitTangent_of_contDiffAt {r : ℝ → ℝ} {s : ℝ}
    (hr : ContDiffAt ℝ 2 r s) (hne : r s ^ 2 + deriv r s ^ 2 ≠ 0) :
    HasDerivAt (polarUnitTangent r)
      ((polarCurvature r s * √(r s ^ 2 + deriv r s ^ 2)) • polarUnitNormal r s) s := by
  have hev : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 r t := hr.eventually (by simp)
  exact hasDerivAt_polarUnitTangent
    (hev.mono fun _ ht ↦ ht.differentiableAt (by decide))
    (differentiableAt_deriv_of_contDiffAt_two hr) hne

/-! ### 3. Energy Functionals and Intrinsic-to-Polar Bridges -/

/-- Classical hanging-chain gravitational potential energy
$\int_a^b y(x) \sqrt{1 + y'(x)^2}\, dx$ of a Cartesian graph $y = y(x)$ over $[a, b]$. -/
noncomputable def classicalCatenaryEnergy (a b : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, y x * √(1 + deriv y x ^ 2)

/-- Unfolding identity for `classicalCatenaryEnergy`. -/
theorem classicalCatenaryEnergy_def (a b : ℝ) (y : ℝ → ℝ) :
    classicalCatenaryEnergy a b y = ∫ x in a..b, y x * √(1 + deriv y x ^ 2) := by rfl

/-- Intrinsic circle-distance potential energy
$E[\gamma] = \int_{s_1}^{s_2} \mathrm{dist}(\gamma(s), \mathbb{S}^1)\, \|\gamma'(s)\|\, ds$
of a planar curve $\gamma \colon \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def circleEnergy (s₁ s₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in s₁..s₂, Metric.infDist (γ s) unitCircle * ‖deriv γ s‖

/-- Unfolding identity for `circleEnergy`. -/
theorem circleEnergy_def (s₁ s₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    circleEnergy s₁ s₂ γ = ∫ s in s₁..s₂, Metric.infDist (γ s) unitCircle * ‖deriv γ s‖ := by rfl

/-- Intrinsic $\alpha$-power circle-distance potential energy
$E_\alpha[\gamma] = \int_{s_1}^{s_2} \mathrm{dist}(\gamma(s), \mathbb{S}^1)^\alpha
\|\gamma'(s)\|\, ds$ of a planar curve $\gamma \colon \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def circlePowerEnergy (α s₁ s₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in s₁..s₂, Metric.infDist (γ s) unitCircle ^ α * ‖deriv γ s‖

/-- Unfolding identity for `circlePowerEnergy`. -/
theorem circlePowerEnergy_def (α s₁ s₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    circlePowerEnergy α s₁ s₂ γ =
      ∫ s in s₁..s₂, Metric.infDist (γ s) unitCircle ^ α * ‖deriv γ s‖ := by rfl

/-- Polar circle-distance potential energy
$\int_{s_1}^{s_2} |r(s) - 1| \sqrt{r(s)^2 \theta'(s)^2 + r'(s)^2}\, ds$. -/
noncomputable def polarCircleEnergy (s₁ s₂ : ℝ) (r θ : ℝ → ℝ) : ℝ :=
  ∫ s in s₁..s₂, |r s - 1| * √(r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2)

/-- Unfolding identity for `polarCircleEnergy`. -/
theorem polarCircleEnergy_def (s₁ s₂ : ℝ) (r θ : ℝ → ℝ) :
    polarCircleEnergy s₁ s₂ r θ =
      ∫ s in s₁..s₂, |r s - 1| * √(r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) := by rfl

/-- Nonparametric radial-graph circle-distance potential energy
$\int_{s_1}^{s_2} |r(s) - 1| \sqrt{r(s)^2 + r'(s)^2}\, ds$. -/
noncomputable def nonparamCircleEnergy (s₁ s₂ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ s in s₁..s₂, |r s - 1| * √(r s ^ 2 + deriv r s ^ 2)

/-- Unfolding identity for `nonparamCircleEnergy`. -/
theorem nonparamCircleEnergy_def (s₁ s₂ : ℝ) (r : ℝ → ℝ) :
    nonparamCircleEnergy s₁ s₂ r =
      ∫ s in s₁..s₂, |r s - 1| * √(r s ^ 2 + deriv r s ^ 2) := by rfl

/-- Nonparametric radial-graph $\alpha$-power circle-distance potential energy
$E_\alpha[r] = \int_{s_1}^{s_2} |r(s) - 1|^\alpha \sqrt{r(s)^2 + r'(s)^2}\, ds$. -/
noncomputable def nonparamPowerEnergy (α s₁ s₂ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ s in s₁..s₂, |r s - 1| ^ α * √(r s ^ 2 + deriv r s ^ 2)

/-- Unfolding identity for `nonparamPowerEnergy`. -/
theorem nonparamPowerEnergy_def (α s₁ s₂ : ℝ) (r : ℝ → ℝ) :
    nonparamPowerEnergy α s₁ s₂ r =
      ∫ s in s₁..s₂, |r s - 1| ^ α * √(r s ^ 2 + deriv r s ^ 2) := by rfl

/-- At exponent $\alpha = 1$, `nonparamPowerEnergy` reduces to `nonparamCircleEnergy`. -/
@[simp, grind =]
theorem nonparamPowerEnergy_one_eq (s₁ s₂ : ℝ) (r : ℝ → ℝ) :
    nonparamPowerEnergy 1 s₁ s₂ r = nonparamCircleEnergy s₁ s₂ r := by
  simp [nonparamPowerEnergy, nonparamCircleEnergy]

/-- At exponent $\alpha = 1$, `circlePowerEnergy` reduces to `circleEnergy`. -/
@[simp, grind =]
theorem circlePowerEnergy_one_eq (s₁ s₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    circlePowerEnergy 1 s₁ s₂ γ = circleEnergy s₁ s₂ γ := by
  simp [circlePowerEnergy, circleEnergy]

/-- Specializing `polarCircleEnergy` to the identity angle `θ = id` gives
`nonparamCircleEnergy`. -/
theorem polarCircleEnergy_id_eq (s₁ s₂ : ℝ) (r : ℝ → ℝ) :
    polarCircleEnergy s₁ s₂ r id = nonparamCircleEnergy s₁ s₂ r := by
  simp [polarCircleEnergy, nonparamCircleEnergy]

/-- Intrinsic-to-polar energy identity: for any polar curve `polarCurve r θ` with $r(s) \ge 0$ and
differentiable coordinates on `Set.uIcc s₁ s₂`, `circleEnergy` agrees with `polarCircleEnergy`. -/
theorem circleEnergy_polarCurve_eq {s₁ s₂ : ℝ} {r θ : ℝ → ℝ}
    (h : ∀ s ∈ Set.uIcc s₁ s₂, 0 ≤ r s ∧ DifferentiableAt ℝ r s ∧ DifferentiableAt ℝ θ s) :
    circleEnergy s₁ s₂ (polarCurve r θ) = polarCircleEnergy s₁ s₂ r θ := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  obtain ⟨hr0, hr, hθ⟩ := h s hs
  rw [polarCurve_apply, infDist_polarCoords_unitCircle hr0, norm_deriv_polarCurve hr hθ]

/-- Intrinsic-to-nonparametric energy identity: for any radial graph `nonparamCurve r` with
$r(s) \ge 0$ and `DifferentiableAt ℝ r s` on `Set.uIcc s₁ s₂`, `circleEnergy` agrees with
`nonparamCircleEnergy`. -/
theorem circleEnergy_nonparamCurve_eq {s₁ s₂ : ℝ} {r : ℝ → ℝ}
    (h : ∀ s ∈ Set.uIcc s₁ s₂, 0 ≤ r s ∧ DifferentiableAt ℝ r s) :
    circleEnergy s₁ s₂ (nonparamCurve r) = nonparamCircleEnergy s₁ s₂ r := by
  rw [nonparamCurve_eq_polarCurve_id,
    circleEnergy_polarCurve_eq fun s hs ↦ ⟨(h s hs).1, (h s hs).2, differentiableAt_id⟩,
    polarCircleEnergy_id_eq]

/-- Intrinsic-to-nonparametric $\alpha$-power energy identity: for any radial graph
`nonparamCurve r` with $r(s) \ge 0$ and `DifferentiableAt ℝ r s` on `Set.uIcc s₁ s₂`,
`circlePowerEnergy α` agrees with `nonparamPowerEnergy α`. -/
theorem circlePowerEnergy_nonparamCurve_eq (α : ℝ) {s₁ s₂ : ℝ} {r : ℝ → ℝ}
    (h : ∀ s ∈ Set.uIcc s₁ s₂, 0 ≤ r s ∧ DifferentiableAt ℝ r s) :
    circlePowerEnergy α s₁ s₂ (nonparamCurve r) = nonparamPowerEnergy α s₁ s₂ r := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  obtain ⟨hr0, hr⟩ := h s hs
  rw [nonparamCurve_apply, infDist_polarCoords_unitCircle hr0, norm_deriv_nonparamCurve hr]

/-! ### 4. Variational Extremals, Euler--Lagrange ODEs, IVPs, and Phase-Plane Fields -/

/-- A regular $C^2$ polar curve $(r, \theta)$ on an open interval/set $I \subseteq \mathbb{R}$ with
$r > 0$ is a catenary with respect to $\mathbb{S}^1$ (`IsCircleCatenaryPolar`) if its first
variation of `polarCircleEnergy` vanishes for all compactly endpoint-vanishing $C^2$ variations
$(\eta_r, \eta_\theta)$ on every closed subinterval $[s_1, s_2] \subseteq I$. -/
def IsCircleCatenaryPolar (I : Set ℝ) (r θ : ℝ → ℝ) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ ContDiffOn ℝ 2 θ I ∧
    (∀ s ∈ I, 0 < r s ∧ 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) ∧
    ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
      ∀ ηr ηθ : ℝ → ℝ, ContDiff ℝ 2 ηr → ContDiff ℝ 2 ηθ →
        ηr s₁ = 0 → ηr s₂ = 0 → ηθ s₁ = 0 → ηθ s₂ = 0 →
        HasDerivAt
          (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s)
            (fun s ↦ θ s + ε * ηθ s))
          0 0

/-- Unfolding identity for `IsCircleCatenaryPolar`. -/
theorem isCircleCatenaryPolar_def (I : Set ℝ) (r θ : ℝ → ℝ) :
    IsCircleCatenaryPolar I r θ =
      (IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ ContDiffOn ℝ 2 θ I ∧
        (∀ s ∈ I, 0 < r s ∧ 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ ηr ηθ : ℝ → ℝ, ContDiff ℝ 2 ηr → ContDiff ℝ 2 ηθ →
            ηr s₁ = 0 → ηr s₂ = 0 → ηθ s₁ = 0 → ηθ s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s)
                (fun s ↦ θ s + ε * ηθ s))
              0 0) := by rfl

/-- Equivalence characterization for `IsCircleCatenaryPolar`. -/
@[grind =]
theorem isCircleCatenaryPolar_iff {I : Set ℝ} {r θ : ℝ → ℝ} :
    IsCircleCatenaryPolar I r θ ↔
      IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ ContDiffOn ℝ 2 θ I ∧
        (∀ s ∈ I, 0 < r s ∧ 0 < r s ^ 2 * deriv θ s ^ 2 + deriv r s ^ 2) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ ηr ηθ : ℝ → ℝ, ContDiff ℝ 2 ηr → ContDiff ℝ 2 ηθ →
            ηr s₁ = 0 → ηr s₂ = 0 → ηθ s₁ = 0 → ηθ s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ polarCircleEnergy s₁ s₂ (fun s ↦ r s + ε * ηr s)
                (fun s ↦ θ s + ε * ηθ s))
              0 0 := by rfl

/-- A $C^2$ radial function $r \colon \mathbb{R} \to \mathbb{R}$ with $r(s) > 0$ and $r(s) \ne 1$ on
an open set $I$ is an extremal of the $\alpha$-power circle energy (`IsPowerExtremal`) if the first
variation of `nonparamPowerEnergy α` vanishes for all endpoint-vanishing $C^2$ variations on every
closed subinterval $[s_1, s_2] \subseteq I$. -/
def IsPowerExtremal (α : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s ∧ r s ≠ 1) ∧
    ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
        HasDerivAt
          (fun ε : ℝ ↦ nonparamPowerEnergy α s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0

/-- Unfolding identity for `IsPowerExtremal`. -/
theorem isPowerExtremal_def (α : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsPowerExtremal α I r =
      (IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s ∧ r s ≠ 1) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ nonparamPowerEnergy α s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0) := by rfl

/-- Equivalence characterization for `IsPowerExtremal`. -/
@[grind =]
theorem isPowerExtremal_iff {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ} :
    IsPowerExtremal α I r ↔
      IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s ∧ r s ≠ 1) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ nonparamPowerEnergy α s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0 := by rfl

/-- A $C^2$ radial function $r \colon \mathbb{R} \to \mathbb{R}$ with $r(s) > 0$ on an open set $I$
is a nonparametric circle catenary (`IsCircleCatenary`) if the first variation of
`nonparamCircleEnergy` vanishes for all endpoint-vanishing $C^2$ variations on every closed
subinterval $[s_1, s_2] \subseteq I$. -/
def IsCircleCatenary (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s) ∧
    ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
        HasDerivAt
          (fun ε : ℝ ↦ nonparamCircleEnergy s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0

/-- Unfolding identity for `IsCircleCatenary`. -/
theorem isCircleCatenary_def (I : Set ℝ) (r : ℝ → ℝ) :
    IsCircleCatenary I r =
      (IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ nonparamCircleEnergy s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0) := by rfl

/-- Equivalence characterization for `IsCircleCatenary`. -/
@[grind =]
theorem isCircleCatenary_iff {I : Set ℝ} {r : ℝ → ℝ} :
    IsCircleCatenary I r ↔
      IsOpen I ∧ ContDiffOn ℝ 2 r I ∧ (∀ s ∈ I, 0 < r s) ∧
        ∀ s₁ s₂ : ℝ, s₁ < s₂ → Set.Icc s₁ s₂ ⊆ I →
          ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η s₁ = 0 → η s₂ = 0 →
            HasDerivAt
              (fun ε : ℝ ↦ nonparamCircleEnergy s₁ s₂ (fun s ↦ r s + ε * η s)) 0 0 := by rfl

/-- Away from the unit circle ($r(s) \ne 1$ on $I$), `IsPowerExtremal 1 I r` coincides with
`IsCircleCatenary I r`. -/
theorem isPowerExtremal_one_iff_of_ne_one {I : Set ℝ} {r : ℝ → ℝ}
    (hr1 : ∀ s ∈ I, r s ≠ 1) :
    IsPowerExtremal 1 I r ↔ IsCircleCatenary I r := by
  simp only [IsPowerExtremal, IsCircleCatenary, nonparamPowerEnergy_one_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h s hs ↦ (h s hs).1, fun h s hs ↦ ⟨h s hs, hr1 s hs⟩⟩

/-- Second-order Euler--Lagrange differential equation
$r(r - 1) r'' + r'^2 (2 - 3 r) + r^2 (1 - 2 r) = 0$ for nonparametric circle catenaries on $I$. -/
def IsCatenaryODE (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
    r s * (r s - 1) * deriv (deriv r) s + deriv r s ^ 2 * (2 - 3 * r s) +
      r s ^ 2 * (1 - 2 * r s) = 0

/-- Unfolding identity for `IsCatenaryODE`. -/
theorem isCatenaryODE_def (I : Set ℝ) (r : ℝ → ℝ) :
    IsCatenaryODE I r =
      (ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
        r s * (r s - 1) * deriv (deriv r) s + deriv r s ^ 2 * (2 - 3 * r s) +
          r s ^ 2 * (1 - 2 * r s) = 0) := by rfl

/-- Equivalence characterization for `IsCatenaryODE`. -/
@[grind =]
theorem isCatenaryODE_iff {I : Set ℝ} {r : ℝ → ℝ} :
    IsCatenaryODE I r ↔
      ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
        r s * (r s - 1) * deriv (deriv r) s + deriv r s ^ 2 * (2 - 3 * r s) +
          r s ^ 2 * (1 - 2 * r s) = 0 := by rfl

/-- Second-order Euler--Lagrange differential equation
$r(r - 1) r'' = ((\alpha + 2) r - 2) r'^2 + ((\alpha + 1) r - 1) r^2$ for $\alpha$-power circle
catenaries on $I$. -/
def IsPowerCatenaryODE (α : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
    r s * (r s - 1) * deriv (deriv r) s =
      ((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2

/-- Unfolding identity for `IsPowerCatenaryODE`. -/
theorem isPowerCatenaryODE_def (α : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsPowerCatenaryODE α I r =
      (ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
        r s * (r s - 1) * deriv (deriv r) s =
          ((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2) := by rfl

/-- Equivalence characterization for `IsPowerCatenaryODE`. -/
@[grind =]
theorem isPowerCatenaryODE_iff {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ} :
    IsPowerCatenaryODE α I r ↔
      ContDiffOn ℝ 2 r I ∧ ∀ s ∈ I,
        r s * (r s - 1) * deriv (deriv r) s =
          ((α + 2) * r s - 2) * deriv r s ^ 2 + ((α + 1) * r s - 1) * r s ^ 2 := by rfl

/-- At exponent $\alpha = 1$, `IsPowerCatenaryODE` is equivalent to `IsCatenaryODE`. -/
@[simp, grind =]
theorem isPowerCatenaryODE_one_iff {I : Set ℝ} {r : ℝ → ℝ} :
    IsPowerCatenaryODE 1 I r ↔ IsCatenaryODE I r := by
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Symmetric initial-value problem for `IsPowerCatenaryODE α` on $I \ni 0$ with $r(0) = r_0$,
$r'(0) = 0$, and $r(s) \in (0, 1) \cup (1, \infty)$ on $I$. -/
def IsPowerCatenaryIVP (α r₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ IsPowerCatenaryODE α I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
    ∀ s ∈ I, 0 < r s ∧ r s ≠ 1

/-- Unfolding identity for `IsPowerCatenaryIVP`. -/
theorem isPowerCatenaryIVP_def (α r₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsPowerCatenaryIVP α r₀ I r =
      (0 ∈ I ∧ IsPowerCatenaryODE α I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
        ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) := by rfl

/-- Equivalence characterization for `IsPowerCatenaryIVP`. -/
@[grind =]
theorem isPowerCatenaryIVP_iff {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ} :
    IsPowerCatenaryIVP α r₀ I r ↔
      0 ∈ I ∧ IsPowerCatenaryODE α I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
        ∀ s ∈ I, 0 < r s ∧ r s ≠ 1 := by rfl

/-- Symmetric initial-value problem for `IsCatenaryODE` on $I \ni 0$ with $r(0) = r_0$,
$r'(0) = 0$, and $r(s) \in (0, 1) \cup (1, \infty)$ on $I$. -/
def IsCatenaryIVP (r₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ IsCatenaryODE I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
    ∀ s ∈ I, 0 < r s ∧ r s ≠ 1

/-- Unfolding identity for `IsCatenaryIVP`. -/
theorem isCatenaryIVP_def (r₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsCatenaryIVP r₀ I r =
      (0 ∈ I ∧ IsCatenaryODE I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
        ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) := by rfl

/-- Equivalence characterization for `IsCatenaryIVP`. -/
@[grind =]
theorem isCatenaryIVP_iff {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ} :
    IsCatenaryIVP r₀ I r ↔
      0 ∈ I ∧ IsCatenaryODE I r ∧ r 0 = r₀ ∧ deriv r 0 = 0 ∧
        ∀ s ∈ I, 0 < r s ∧ r s ≠ 1 := by rfl

/-- At exponent $\alpha = 1$, `IsPowerCatenaryIVP` is equivalent to `IsCatenaryIVP`. -/
@[simp, grind =]
theorem isPowerCatenaryIVP_one_iff {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ} :
    IsPowerCatenaryIVP 1 r₀ I r ↔ IsCatenaryIVP r₀ I r := by
  simp [IsPowerCatenaryIVP, IsCatenaryIVP]

/-- Phase-plane domain $A = \{((u, v) \in \mathbb{R} \times \mathbb{R}) \mid u \in (0, 1) \cup
(1, \infty)\}$ of nonsingular radial states $(u, v) = (r, r')$. -/
def phaseDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1) ∨ 1 < p.1}

/-- Unfolding identity for `phaseDomain`. -/
theorem phaseDomain_def :
    phaseDomain = {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1) ∨ 1 < p.1} := by rfl

/-- Membership characterization for `phaseDomain`: $p \in A \iff 0 < p_1 \land p_1 \ne 1$. -/
@[simp, grind =]
theorem mem_phaseDomain_iff {p : ℝ × ℝ} :
    p ∈ phaseDomain ↔ 0 < p.1 ∧ p.1 ≠ 1 := by
  change (0 < p.1 ∧ p.1 < 1) ∨ 1 < p.1 ↔ 0 < p.1 ∧ p.1 ≠ 1
  constructor
  · rintro (⟨h0, h1⟩ | h1)
    · exact ⟨h0, h1.ne⟩
    · exact ⟨by linarith, h1.ne'⟩
  · rintro ⟨h0, hne⟩
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr h1

/-- The phase-plane domain `phaseDomain` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_phaseDomain : IsOpen phaseDomain :=
  ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).union
    (isOpen_lt continuous_const continuous_fst)

/-- First-order autonomous phase-plane vector field
$(u, v) \mapsto \bigl(v,\, \frac{u((\alpha + 1) u - 1)}{u - 1} +
\frac{(\alpha + 2) u - 2}{u(u - 1)} v^2\bigr)$ associated to `IsPowerCatenaryODE α`. -/
noncomputable def powerPhaseField (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1) +
    ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2)

/-- Unfolding identity for `powerPhaseField`. -/
theorem powerPhaseField_def (α : ℝ) (p : ℝ × ℝ) :
    powerPhaseField α p =
      (p.2, p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1) +
        ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2) := by rfl

/-- First-order autonomous phase-plane vector field
$(u, v) \mapsto \bigl(v,\, \frac{u(2 u - 1)}{u - 1} + \frac{3 u - 2}{u(u - 1)} v^2\bigr)$
associated to `IsCatenaryODE`. -/
noncomputable def catenaryPhaseField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 * (2 * p.1 - 1) / (p.1 - 1) + (3 * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2)

/-- Unfolding identity for `catenaryPhaseField`. -/
theorem catenaryPhaseField_def (p : ℝ × ℝ) :
    catenaryPhaseField p =
      (p.2, p.1 * (2 * p.1 - 1) / (p.1 - 1) +
        (3 * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2) := by rfl

/-- At exponent $\alpha = 1$, `powerPhaseField 1` equals `catenaryPhaseField`. -/
@[simp, grind =]
theorem powerPhaseField_one_eq : powerPhaseField 1 = catenaryPhaseField := by
  ext p <;> norm_num [powerPhaseField, catenaryPhaseField]

/-- First coordinate of `catenaryPhaseField p`. -/
@[simp, grind =]
theorem catenaryPhaseField_fst (p : ℝ × ℝ) : (catenaryPhaseField p).1 = p.2 := by rfl

/-- Second coordinate of `catenaryPhaseField p`. -/
@[simp, grind =]
theorem catenaryPhaseField_snd (p : ℝ × ℝ) :
    (catenaryPhaseField p).2 =
      p.1 * (2 * p.1 - 1) / (p.1 - 1) + (3 * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2 := by rfl

/-- First coordinate of `powerPhaseField α p`. -/
@[simp, grind =]
theorem powerPhaseField_fst (α : ℝ) (p : ℝ × ℝ) : (powerPhaseField α p).1 = p.2 := by rfl

/-- Second coordinate of `powerPhaseField α p`. -/
@[simp, grind =]
theorem powerPhaseField_snd (α : ℝ) (p : ℝ × ℝ) :
    (powerPhaseField α p).2 =
      p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1) +
        ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2 := by rfl

/-- Smoothness (`ContDiffOn ℝ n` for all orders `n`) of `powerPhaseField α` on `phaseDomain`. -/
theorem contDiffOn_powerPhaseField {α : ℝ} (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (powerPhaseField α) phaseDomain := by
  refine contDiffOn_snd.prodMk ?_
  have hsub_ne : ∀ p ∈ phaseDomain, p.1 - 1 ≠ 0 :=
    fun p hp ↦ sub_ne_zero.mpr (mem_phaseDomain_iff.mp hp).2
  have hmul_ne : ∀ p ∈ phaseDomain, p.1 * (p.1 - 1) ≠ 0 :=
    fun p hp ↦ mul_ne_zero (mem_phaseDomain_iff.mp hp).1.ne' (hsub_ne p hp)
  have hterm1 : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ p.1 * ((α + 1) * p.1 - 1) / (p.1 - 1)) phaseDomain :=
    (contDiffOn_fst.mul ((contDiffOn_const.mul contDiffOn_fst).sub contDiffOn_const)).div
      (contDiffOn_fst.sub contDiffOn_const) hsub_ne
  have hterm2 : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ ((α + 2) * p.1 - 2) / (p.1 * (p.1 - 1)) * p.2 ^ 2) phaseDomain :=
    (((contDiffOn_const.mul contDiffOn_fst).sub contDiffOn_const).div
      (contDiffOn_fst.mul (contDiffOn_fst.sub contDiffOn_const)) hmul_ne).mul
      (contDiffOn_snd.pow 2)
  exact hterm1.add hterm2

/-- Smoothness (`ContDiffOn ℝ n` for all orders `n`) of `catenaryPhaseField` on `phaseDomain`. -/
theorem contDiffOn_catenaryPhaseField (n : WithTop ℕ∞) :
    ContDiffOn ℝ n catenaryPhaseField phaseDomain := by
  rw [← powerPhaseField_one_eq]
  exact contDiffOn_powerPhaseField n

/-- Local Lipschitz continuity of `powerPhaseField α` on `phaseDomain`, guaranteeing local
existence and uniqueness of phase trajectories. -/
theorem locallyLipschitzOn_powerPhaseField (α : ℝ) :
    LocallyLipschitzOn phaseDomain (powerPhaseField α) := by
  intro p hp
  have hcd : ContDiffAt ℝ 1 (powerPhaseField α) p :=
    (contDiffOn_powerPhaseField 1).contDiffAt (isOpen_phaseDomain.mem_nhds hp)
  obtain ⟨K, t, ht, hLip⟩ := hcd.exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

/-- Local Lipschitz continuity of `catenaryPhaseField` on `phaseDomain`. -/
theorem locallyLipschitzOn_catenaryPhaseField :
    LocallyLipschitzOn phaseDomain catenaryPhaseField := by
  rw [← powerPhaseField_one_eq]
  exact locallyLipschitzOn_powerPhaseField 1

/-- Any solution of `IsPowerCatenaryODE α I r` on an open set `I` taking values in
`(0, 1) ∪ (1, ∞)` lifts to an integral curve `s ↦ (r s, deriv r s)` of `powerPhaseField α`. -/
theorem hasDerivAt_pair_powerPhaseField {α : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI : IsOpen I) (hode : IsPowerCatenaryODE α I r)
    {s : ℝ} (hs : s ∈ I) (hr0 : 0 < r s) (hr1 : r s ≠ 1) :
    HasDerivAt (fun t ↦ (r t, deriv r t)) (powerPhaseField α (r s, deriv r s)) s := by
  have hcd : ContDiffAt ℝ 2 r s := hode.1.contDiffAt (hI.mem_nhds hs)
  have hr_d : HasDerivAt r (deriv r s) s :=
    (hcd.differentiableAt (by decide)).hasDerivAt
  have hdr_d : HasDerivAt (deriv r) (deriv (deriv r) s) s :=
    (differentiableAt_deriv_of_contDiffAt_two hcd).hasDerivAt
  refine hr_d.prodMk (hdr_d.congr_deriv ?_)
  have hsub : r s - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have heq := hode.2 s hs
  rw [powerPhaseField_snd]
  have hr_ne : r s ≠ 0 := hr0.ne'
  field_simp [hr_ne, hsub]
  linarith

/-! ### 5. Benchmark Circular Solutions and Equilibrium Sanity Checks -/

/-- The constant radial function $r(s) = 1/2$ satisfies `IsCatenaryODE` on `Set.univ`. -/
theorem isCatenaryODE_const_half : IsCatenaryODE Set.univ (fun _ ↦ (1 / 2 : ℝ)) := by
  refine ⟨contDiffOn_const, fun s _ ↦ ?_⟩
  simp only [deriv_const', deriv_const]
  norm_num

/-- The constant radial function $r(s) = 1/2$ solves `IsCatenaryIVP (1 / 2)` on `Set.univ`. -/
theorem isCatenaryIVP_const_half : IsCatenaryIVP (1 / 2) Set.univ (fun _ ↦ (1 / 2 : ℝ)) :=
  ⟨Set.mem_univ 0, isCatenaryODE_const_half, rfl, deriv_const 0 (1 / 2), fun _ _ ↦ by norm_num⟩

/-- For every $\alpha \ne -1$, the constant radial function $r(s) = (\alpha + 1)^{-1}$ satisfies
`IsPowerCatenaryODE α` on `Set.univ`. -/
theorem isPowerCatenaryODE_const_inv_add_one {α : ℝ} (hα : α + 1 ≠ 0) :
    IsPowerCatenaryODE α Set.univ (fun _ ↦ (α + 1)⁻¹) := by
  refine ⟨contDiffOn_const, fun s _ ↦ ?_⟩
  simp [deriv_const', mul_inv_cancel₀ hα]

/-- For every $c > 0$, the constant radial curve $r(s) = c$ (circle of radius $c$) has constant
polar curvature $c^{-1}$. -/
theorem polarCurvature_const {c : ℝ} (hc : 0 < c) (s : ℝ) :
    polarCurvature (fun _ ↦ c) s = c⁻¹ := by
  rw [polarCurvature_def]
  simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, add_zero, sub_zero]
  rw [rpow_three_halves_eq_mul_sqrt (sq_pos_of_pos hc), Real.sqrt_sq hc.le]
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hc_ne]

/-- The benchmark catenary circle $r(s) = 1/2$ has constant polar curvature `2`. -/
theorem polarCurvature_const_half (s : ℝ) :
    polarCurvature (fun _ ↦ (1 / 2 : ℝ)) s = 2 := by
  simpa using polarCurvature_const (by norm_num : (0 : ℝ) < 1 / 2) s

/-- Unique equilibrium point of `catenaryPhaseField` in `phaseDomain`: a state $p \in A$ satisfies
`catenaryPhaseField p = (0, 0)` if and only if $p = (1/2, 0)$. -/
theorem catenaryPhaseField_eq_zero_iff {p : ℝ × ℝ} :
    p ∈ phaseDomain ∧ catenaryPhaseField p = (0, 0) ↔ p = (1 / 2, 0) := by
  constructor
  · rintro ⟨hp, h0⟩
    rw [mem_phaseDomain_iff] at hp
    rw [Prod.ext_iff, catenaryPhaseField_fst, catenaryPhaseField_snd] at h0
    rcases h0 with ⟨hp2, hp1⟩
    have hsub : p.1 - 1 ≠ 0 := sub_ne_zero.mpr hp.2
    rw [hp2, zero_pow two_ne_zero, mul_zero, add_zero, div_eq_zero_iff] at hp1
    rcases hp1 with hmul | hcontra
    · rcases mul_eq_zero.mp hmul with hp10 | h2p1
      · linarith [hp.1]
      · exact Prod.ext (by linarith) hp2
    · exact absurd hcontra hsub
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [mem_phaseDomain_iff]; norm_num
    · ext <;> norm_num [catenaryPhaseField]

end Papers.arxiv_2405_12947
