module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional Brownian motion with
   dependent components: turning angle analysis", arXiv:2407.06374 (v4),
   https://arxiv.org/abs/2407.06374, DOI: https://doi.org/10.1063/5.0227369. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2407_06374.PolarAngles

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Turning Angles and Analytic Convolution Densities for Correlated 2D Brownian Motion

Formalizes Section 3.2 (`\label{ssec:turning_angles}`, equations (12)–(18)) of Balcerek,
Pacheco-Pozo, Wyłomanska, Burnecki, and Krapf (`arXiv:2407.06374v4`) under standard Lean axioms:
1. The unoriented turning angle `turningAngle u v = InnerProductGeometry.angle v u` in `[0, π]`
   between consecutive increments (eq. (12)), its process specializations `bmTurningAngle` and
   `unitTurningAngle`, exact invariance under planar frame rotations `EuclideanGeometry.planarRot`,
   the piecewise relation to increment polar-angle differences `polarAngle v - polarAngle u`
   (eq. (13)), and the modulo-`π` reduction `modTurningAngle` (eq. (14)).
2. The reflected density `negPolarAnglePDF`, the exact convolution density `diffDensity` of
   `α_{t+1}^Δ - α_t^Δ` on `(-2π, 2π)`, its equal-diffusivity specialization `diffDensity_eq_self`
   (eq. (16)), and the folded turning-angle density `turningAngleExplicit` / `turningAnglePDF` on
   `(0, π)` (eq. (17)) together with its reflection symmetry about `π / 2`.
3. A strict counterexample (`paperLiteralDiffDensity_lt_diffDensity`) showing that the literal sign
   `- 2 ρ sin(θ - x) cos(θ - x)` in eq. (15) differs from the true
   convolution `(p_α * p_{-α})(θ)` and from eq. (16) at `(D₁, D₂, ρ, θ) = (1, 1, 1/2, π)`.
4. Closed-form triangular pre-modulo density (`diffDensity_isotropic`, eq. (18)) and uniform
   turning-angle density `1 / π` on `(0, π)` (`turningAngleExplicit_isotropic`) in the isotropic
   case `D₁ = D₂ = D > 0, ρ = 0`.

## Main declarations
- `turningAngle`, `bmTurningAngle`, `unitTurningAngle`, `modPi`, `modTurningAngle`
- `cos_turningAngle`, `cos_unitTurningAngle`, `turningAngle_planarRot`, `unitTurningAngle_planarRot`
- `turningAngle_eq_piecewise`, `unitTurningAngle_eq_piecewise`,
  `turningAngle_eq_modPi_of_mem`, `turningAngle_eq_pi_sub_modPi_of_mem`
- `negPolarAngleExplicit`, `negPolarAnglePDF`, `negPolarAngleExplicit_eq_self`
- `diffDensity`, `diffDensity_eq_full_convolution`, `diffDensity_eq_self`
- `paperLiteralDiffDensity`, `paperLiteralDiffDensity_lt_diffDensity`
- `turningAngleExplicit`, `turningAnglePDF`, `diffDensity_neg`, `turningAngleExplicit_pi_sub`,
  `turningAngleExplicit_eq_two_mul_integral`, `continuous_diffDensity`, `measurable_turningAnglePDF`
- `diffDensity_isotropic`, `turningAngleExplicit_isotropic`, `turningAnglePDF_isotropic`

## Source correspondence
Corresponds to `_2025-01-29_article_revised_nored.tex`,
Section 3.2.

## Formalization Notes
In eq. (15) (`\label{eq:convolution}`, line 344), the second denominator writes
`- 2 ρ sin(θ - x) cos(θ - x)` instead of `+ 2 ρ sin(θ - x) cos(θ - x)` (equivalently
`- 2 ρ sin(x - θ) cos(x - θ)`), inconsistent with `p_{-α}(θ - x) = p_α(x - θ)` and with eq. (16)
(line 352). Formalized via `paperLiteralDiffDensity` and `paperLiteralDiffDensity_lt_diffDensity`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_06374

/-! ### 1. Core Definitions (Section 3.2) -/

section Defs

/-- Unoriented turning angle `ϕ ∈ [0, π]` from step vector `u` to subsequent step vector `v`
(eq. (12), `eq:angle_def`). -/
def turningAngle (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  InnerProductGeometry.angle v u

/-- Turning angle `ϕ_t^δ` between consecutive lag-`δ` increments `Δ^δ R(t)` and `Δ^δ R(t + δ)`. -/
def bmTurningAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0)
    (ω : Ω) : ℝ :=
  turningAngle (bmIncrement R δ t ω) (bmIncrement R δ (t + δ) ω)

/-- Unit-step turning angle `ϕ_t` between consecutive increments `Δ¹ R(t)` and `Δ¹ R(t + 1)`
(Section 3.2, line 301). -/
def unitTurningAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  bmTurningAngle R 1 t ω

/-- Real modulo-`π` representative `x - π ⌊x / π⌋ ∈ [0, π)`. -/
def modPi (x : ℝ) : ℝ :=
  x - Real.pi * ↑⌊x / Real.pi⌋

/-- Auxiliary modulo-`π` turning angle `ϕ̂_t ≡ α_{t+1}^Δ - α_t^Δ (mod π)` (eq. (14),
`eq:angle_mod`). -/
def modTurningAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  modPi (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω)

/-- Explicit formula `p_α(-θ)` for the negated polar angle density on `(-2π, 0)` (line 354). -/
def negPolarAngleExplicit (D₁ D₂ ρ θ : ℝ) : ℝ :=
  polarAngleExplicit D₁ D₂ ρ (-θ)

/-- Probability density function `p_{-α}(θ)` of `-α` on `ℝ`, supported on `(-2π, 0)`. -/
def negPolarAnglePDF (D₁ D₂ ρ θ : ℝ) : ℝ :=
  polarAnglePDF D₁ D₂ ρ (-θ)

/-- True convolution density `g_{ϕ̂}(θ) = (p_α * p_{-α})(θ)` of the polar-angle difference
`α_{t+1}^Δ - α_t^Δ` (corrected eq. (15) and eq. (16)). -/
def diffDensity (D₁ D₂ ρ θ : ℝ) : ℝ :=
  ∫ x in Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)),
    polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ)

/-- Literal formula written in eq. (15) (`\label{eq:convolution}`, line 344) with
`- 2 ρ sin(θ - x) cos(θ - x)` in the second factor. -/
def paperLiteralDiffDensity (D₁ D₂ ρ θ : ℝ) : ℝ :=
  ∫ x in Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)),
    polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (θ - x)

/-- Folded turning-angle density formula `p_{ϕ̂}(θ)` (eq. (17), `eq:angle_mod_final`). -/
def turningAngleExplicit (D₁ D₂ ρ θ : ℝ) : ℝ :=
  diffDensity D₁ D₂ ρ θ + diffDensity D₁ D₂ ρ (θ + Real.pi) +
    diffDensity D₁ D₂ ρ (θ - Real.pi) + diffDensity D₁ D₂ ρ (θ - 2 * Real.pi)

/-- Turning-angle probability density function on `ℝ`, equal to `turningAngleExplicit D₁ D₂ ρ θ`
on `(0, π)` and `0` elsewhere. -/
def turningAnglePDF (D₁ D₂ ρ θ : ℝ) : ℝ :=
  if θ ∈ Set.Ioo 0 Real.pi then turningAngleExplicit D₁ D₂ ρ θ else 0

end Defs

/-! ### 2. Turning Angle Geometry, Rotation Invariance, and Modulo-π Reduction -/

section TurningAngleGeometry

/-- Definitional unfolding of `turningAngle`. -/
theorem turningAngle_def (u v : EuclideanSpace ℝ (Fin 2)) :
    turningAngle u v = InnerProductGeometry.angle v u := by rfl

/-- Definitional unfolding of `bmTurningAngle`. -/
theorem bmTurningAngle_def {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) :
    bmTurningAngle R δ t =
      fun ω ↦ turningAngle (bmIncrement R δ t ω) (bmIncrement R δ (t + δ) ω) := by rfl

@[simp]
theorem bmTurningAngle_apply {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0)
    (ω : Ω) :
    bmTurningAngle R δ t ω = turningAngle (bmIncrement R δ t ω) (bmIncrement R δ (t + δ) ω) := by
  rfl

/-- Definitional unfolding of `unitTurningAngle`. -/
theorem unitTurningAngle_def {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    unitTurningAngle R t = fun ω ↦ bmTurningAngle R 1 t ω := by rfl

@[simp]
theorem unitTurningAngle_apply {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) :
    unitTurningAngle R t ω = turningAngle (unitIncrement R t ω) (unitIncrement R (t + 1) ω) := by
  rfl

/-- Relation between `unitTurningAngle` and `bmTurningAngle` at lag `δ = 1`. -/
theorem unitTurningAngle_eq_bmTurningAngle {Ω : Type*}
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    unitTurningAngle R t ω = bmTurningAngle R 1 t ω := by rfl

/-- Definitional unfolding of `modPi`. -/
theorem modPi_def (x : ℝ) : modPi x = x - Real.pi * ↑⌊x / Real.pi⌋ := by rfl

/-- Definitional unfolding of `modTurningAngle`. -/
theorem modTurningAngle_def {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    modTurningAngle R t =
      fun ω ↦ modPi (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω) := by
  rfl

@[simp]
theorem modTurningAngle_apply {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) :
    modTurningAngle R t ω =
      modPi (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω) := by
  rfl

/-- Symmetry of the unoriented turning angle: `turningAngle u v = turningAngle v u`. -/
theorem turningAngle_comm (u v : EuclideanSpace ℝ (Fin 2)) :
    turningAngle u v = turningAngle v u :=
  InnerProductGeometry.angle_comm v u

/-- Nonnegativity `0 ≤ turningAngle u v`. -/
theorem turningAngle_nonneg (u v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ turningAngle u v :=
  InnerProductGeometry.angle_nonneg v u

/-- Upper bound `turningAngle u v ≤ π`. -/
theorem turningAngle_le_pi (u v : EuclideanSpace ℝ (Fin 2)) : turningAngle u v ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi v u

/-- `turningAngle u v` lies in `[0, π]`. -/
theorem turningAngle_mem_Icc (u v : EuclideanSpace ℝ (Fin 2)) :
    turningAngle u v ∈ Set.Icc 0 Real.pi :=
  ⟨turningAngle_nonneg u v, turningAngle_le_pi u v⟩

/-- Joint Borel measurability of `turningAngle`. -/
theorem measurable_turningAngle : Measurable (Function.uncurry turningAngle) := by
  have heq : Function.uncurry turningAngle =
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.arccos (⟪p.2, p.1⟫_ℝ / (‖p.2‖ * ‖p.1‖)) := by
    ext ⟨u, v⟩
    rfl
  rw [heq]
  have hinner : Measurable
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ⟪p.2, p.1⟫_ℝ :=
    (continuous_snd.inner continuous_fst).measurable
  exact Real.continuous_arccos.measurable.comp
    (hinner.div (measurable_snd.norm.mul measurable_fst.norm))

/-- Cosine formula for `turningAngle` (eq. (12), `eq:angle_def`):
`cos (turningAngle u v) = ⟪v, u⟫_ℝ / (‖v‖ * ‖u‖)`. -/
theorem cos_turningAngle (u v : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (turningAngle u v) = ⟪v, u⟫_ℝ / (‖v‖ * ‖u‖) :=
  InnerProductGeometry.cos_angle v u

/-- Cosine formula for unit-step turning angles `ϕ_t` (eq. (12), `eq:angle_def`). -/
theorem cos_unitTurningAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) :
    Real.cos (unitTurningAngle R t ω) =
      ⟪unitIncrement R (t + 1) ω, unitIncrement R t ω⟫_ℝ /
        (‖unitIncrement R (t + 1) ω‖ * ‖unitIncrement R t ω‖) :=
  cos_turningAngle (unitIncrement R t ω) (unitIncrement R (t + 1) ω)

/-- Invariance of `turningAngle` under planar rotation `EuclideanGeometry.planarRot ϑ`. -/
theorem turningAngle_planarRot (ϑ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    turningAngle (EuclideanGeometry.planarRot ϑ u) (EuclideanGeometry.planarRot ϑ v) =
      turningAngle u v :=
  (EuclideanGeometry.planarRot ϑ).toLinearIsometry.angle_map v u

/-- Frame-rotation invariance of `bmTurningAngle` (Section 3.2, line 298). -/
theorem bmTurningAngle_planarRot {Ω : Type*} (ϑ : ℝ)
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) (ω : Ω) :
    bmTurningAngle (fun s ω' ↦ EuclideanGeometry.planarRot ϑ (R s ω')) δ t ω =
      bmTurningAngle R δ t ω := by
  simp only [bmTurningAngle_apply, bmIncrement_apply, ← map_sub]
  exact turningAngle_planarRot ϑ _ _

/-- Frame-rotation invariance of `unitTurningAngle` (Section 3.2, line 298). -/
theorem unitTurningAngle_planarRot {Ω : Type*} (ϑ : ℝ)
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    unitTurningAngle (fun s ω' ↦ EuclideanGeometry.planarRot ϑ (R s ω')) t ω =
      unitTurningAngle R t ω :=
  bmTurningAngle_planarRot ϑ R 1 t ω

private lemma cos_turningAngle_eq_cos_sub {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (turningAngle u v) = Real.cos (polarAngle v - polarAngle u) := by
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hang : turningAngle u v =
      InnerProductGeometry.angle (EuclideanGeometry.unitDir (polarAngle v))
        (EuclideanGeometry.unitDir (polarAngle u)) := by
    rw [turningAngle_def]
    conv_lhs =>
      rw [norm_smul_unitDir_polarAngle v, norm_smul_unitDir_polarAngle u]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hv_norm,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hu_norm]
  rw [hang, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
    (EuclideanGeometry.norm_unitDir _) (EuclideanGeometry.norm_unitDir _),
    EuclideanGeometry.inner_unitDir_unitDir]

/-- Piecewise relation between `turningAngle u v` and `d = polarAngle v - polarAngle u` for
nonzero vectors `u, v` (eq. (13), `eq:angle_diff`). -/
theorem turningAngle_eq_piecewise {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (polarAngle v - polarAngle u ∈ Set.Icc (-Real.pi) Real.pi →
      turningAngle u v = |polarAngle v - polarAngle u|) ∧
    (polarAngle v - polarAngle u ∈ Set.Ioo Real.pi (2 * Real.pi) →
      turningAngle u v = 2 * Real.pi - (polarAngle v - polarAngle u)) ∧
    (polarAngle v - polarAngle u ∈ Set.Ioo (-2 * Real.pi) (-Real.pi) →
      turningAngle u v = 2 * Real.pi + (polarAngle v - polarAngle u)) := by
  set d := polarAngle v - polarAngle u
  have hcos : Real.cos (turningAngle u v) = Real.cos d := cos_turningAngle_eq_cos_sub hu hv
  have hmem : turningAngle u v ∈ Set.Icc 0 Real.pi := turningAngle_mem_Icc u v
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have habs_mem : |d| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg d, abs_le.mpr ⟨hd.1, hd.2⟩⟩
    exact Real.injOn_cos hmem habs_mem (hcos.trans (Real.cos_abs d).symm)
  · have h2_mem : 2 * Real.pi - d ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have hcos2 : Real.cos (2 * Real.pi - d) = Real.cos d := by
      rw [show 2 * Real.pi - d = (-d) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
    exact Real.injOn_cos hmem h2_mem (hcos.trans hcos2.symm)
  · have h2_mem : 2 * Real.pi + d ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hcos2 : Real.cos (2 * Real.pi + d) = Real.cos d := by
      rw [add_comm, Real.cos_add_two_pi]
    exact Real.injOn_cos hmem h2_mem (hcos.trans hcos2.symm)

/-- Piecewise formula for unit-step turning angles `ϕ_t` in terms of
`α_{t+1}^Δ - α_t^Δ` (eq. (13), `eq:angle_diff`). -/
theorem unitTurningAngle_eq_piecewise {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
    (t : ℝ≥0) {ω : Ω} (h0 : unitIncrement R t ω ≠ 0) (h1 : unitIncrement R (t + 1) ω ≠ 0) :
    (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω ∈
        Set.Icc (-Real.pi) Real.pi →
      unitTurningAngle R t ω =
        |unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω|) ∧
    (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω ∈
        Set.Ioo Real.pi (2 * Real.pi) →
      unitTurningAngle R t ω =
        2 * Real.pi - (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω)) ∧
    (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω ∈
        Set.Ioo (-2 * Real.pi) (-Real.pi) →
      unitTurningAngle R t ω =
        2 * Real.pi + (unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω)) := by
  simpa only [unitTurningAngle_apply, unitIncrementPolarAngle_apply] using
    turningAngle_eq_piecewise h0 h1

/-- Borel measurability of `modPi`. -/
theorem measurable_modPi : Measurable modPi := by
  change Measurable fun x : ℝ ↦ x - Real.pi * ↑⌊x / Real.pi⌋
  exact measurable_id.sub
    (measurable_const.mul
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp (measurable_id.div_const _))))

/-- `modPi x` always lies in `[0, π)`. -/
theorem modPi_mem_Ico (x : ℝ) : modPi x ∈ Set.Ico 0 Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le (x / Real.pi)
  have hhi : x / Real.pi < (⌊x / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / Real.pi)
  rw [modPi_def, Set.mem_Ico]
  constructor
  · have h1 := (le_div_iff₀ hpi).mp hlo
    linarith
  · have h2 := (div_lt_iff₀ hpi).mp hhi
    linarith

/-- On `[0, π)`, `modPi x = x`. -/
theorem modPi_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 Real.pi) : modPi x = x := by
  have hfl : ⌊x / Real.pi⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1 Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr hx.2⟩
  simp [modPi_def, hfl]

/-- On `[π, 2π)`, `modPi x = x - π`. -/
theorem modPi_of_mem_Ico_pi_two_pi {x : ℝ} (hx : x ∈ Set.Ico Real.pi (2 * Real.pi)) :
    modPi x = x - Real.pi := by
  have hfl : ⌊x / Real.pi⌋ = 1 := by
    rw [Int.floor_eq_iff, Int.cast_one]
    exact ⟨(one_le_div Real.pi_pos).mpr hx.1, (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hx.2])⟩
  simp [modPi_def, hfl]

/-- On `[-π, 0)`, `modPi x = x + π`. -/
theorem modPi_of_mem_Ico_neg_pi_zero {x : ℝ} (hx : x ∈ Set.Ico (-Real.pi) 0) :
    modPi x = x + Real.pi := by
  have hfl : ⌊x / Real.pi⌋ = -1 := by
    rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
    exact ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith [hx.1]),
      div_neg_of_neg_of_pos hx.2 Real.pi_pos⟩
  rw [modPi_def, hfl]
  push_cast
  ring

/-- On `[-2π, -π)`, `modPi x = x + 2π`. -/
theorem modPi_of_mem_Ico_neg_two_pi_neg_pi {x : ℝ}
    (hx : x ∈ Set.Ico (-2 * Real.pi) (-Real.pi)) :
    modPi x = x + 2 * Real.pi := by
  have hfl : ⌊x / Real.pi⌋ = -2 := by
    rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_ofNat]
    exact ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith [hx.1]),
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hx.2])⟩
  rw [modPi_def, hfl]
  push_cast
  ring

/-- When `d = polarAngle v - polarAngle u ∈ (-2π, -π) ∪ (0, π)`, `turningAngle u v = modPi d`
(eq. (14), `eq:angle_mod`). -/
theorem turningAngle_eq_modPi_of_mem {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : polarAngle v - polarAngle u ∈ Set.Ioo (-2 * Real.pi) (-Real.pi) ∪ Set.Ioo 0 Real.pi) :
    turningAngle u v = modPi (polarAngle v - polarAngle u) := by
  set d := polarAngle v - polarAngle u
  rcases hd with h1 | h2
  · rw [(turningAngle_eq_piecewise hu hv).2.2 h1,
      modPi_of_mem_Ico_neg_two_pi_neg_pi (Set.Ioo_subset_Ico_self h1), add_comm]
  · have hIcc : d ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
    rw [(turningAngle_eq_piecewise hu hv).1 hIcc, abs_of_pos h2.1,
      modPi_of_mem_Ico (Set.Ioo_subset_Ico_self h2)]

/-- When `d = polarAngle v - polarAngle u ∈ (-π, 0) ∪ (π, 2π)`, `turningAngle u v = π - modPi d`
(the complementary branch giving the `π - θ` symmetry in Section 3.2, line 320). -/
theorem turningAngle_eq_pi_sub_modPi_of_mem {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : polarAngle v - polarAngle u ∈ Set.Ioo (-Real.pi) 0 ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    turningAngle u v = Real.pi - modPi (polarAngle v - polarAngle u) := by
  set d := polarAngle v - polarAngle u
  rcases hd with h1 | h2
  · have hIcc : d ∈ Set.Icc (-Real.pi) Real.pi := ⟨h1.1.le, by linarith [Real.pi_pos, h1.2]⟩
    rw [(turningAngle_eq_piecewise hu hv).1 hIcc, abs_of_neg h1.2,
      modPi_of_mem_Ico_neg_pi_zero (Set.Ioo_subset_Ico_self h1)]
    ring
  · rw [(turningAngle_eq_piecewise hu hv).2.1 h2,
      modPi_of_mem_Ico_pi_two_pi (Set.Ioo_subset_Ico_self h2)]
    ring

/-- Process specialization of `turningAngle_eq_modPi_of_mem` connecting `unitTurningAngle` and
`modTurningAngle` when `α_{t+1}^Δ - α_t^Δ ∈ (-2π, -π) ∪ (0, π)`. -/
theorem unitTurningAngle_eq_modTurningAngle_of_mem {Ω : Type*}
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) {ω : Ω}
    (h0 : unitIncrement R t ω ≠ 0) (h1 : unitIncrement R (t + 1) ω ≠ 0)
    (hd : unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω ∈
      Set.Ioo (-2 * Real.pi) (-Real.pi) ∪ Set.Ioo 0 Real.pi) :
    unitTurningAngle R t ω = modTurningAngle R t ω := by
  simp only [unitTurningAngle_apply, modTurningAngle_apply, unitIncrementPolarAngle_apply] at hd ⊢
  exact turningAngle_eq_modPi_of_mem h0 h1 hd

/-- Process specialization of `turningAngle_eq_pi_sub_modPi_of_mem` connecting `unitTurningAngle`
and `π - modTurningAngle` when `α_{t+1}^Δ - α_t^Δ ∈ (-π, 0) ∪ (π, 2π)`. -/
theorem unitTurningAngle_eq_pi_sub_modTurningAngle_of_mem {Ω : Type*}
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) {ω : Ω}
    (h0 : unitIncrement R t ω ≠ 0) (h1 : unitIncrement R (t + 1) ω ≠ 0)
    (hd : unitIncrementPolarAngle R (t + 1) ω - unitIncrementPolarAngle R t ω ∈
      Set.Ioo (-Real.pi) 0 ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    unitTurningAngle R t ω = Real.pi - modTurningAngle R t ω := by
  simp only [unitTurningAngle_apply, modTurningAngle_apply, unitIncrementPolarAngle_apply] at hd ⊢
  exact turningAngle_eq_pi_sub_modPi_of_mem h0 h1 hd

end TurningAngleGeometry

/-! ### 3. Convolution Density of Increment Angle Differences (eqs. (15)–(16)) -/

section ConvolutionDensities

/-- Definitional unfolding of `negPolarAngleExplicit`. -/
theorem negPolarAngleExplicit_def (D₁ D₂ ρ θ : ℝ) :
    negPolarAngleExplicit D₁ D₂ ρ θ = polarAngleExplicit D₁ D₂ ρ (-θ) := by rfl

/-- Definitional unfolding of `negPolarAnglePDF`. -/
theorem negPolarAnglePDF_def (D₁ D₂ ρ : ℝ) :
    negPolarAnglePDF D₁ D₂ ρ = fun θ ↦ polarAnglePDF D₁ D₂ ρ (-θ) := by rfl

/-- Evaluation of `negPolarAnglePDF` on its support `(-2π, 0)`. -/
theorem negPolarAnglePDF_of_mem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) :
    negPolarAnglePDF D₁ D₂ ρ θ = negPolarAngleExplicit D₁ D₂ ρ θ := by
  have hneg : -θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  exact polarAnglePDF_of_mem hneg

/-- Evaluation of `negPolarAnglePDF` outside `(-2π, 0)`. -/
theorem negPolarAnglePDF_of_notMem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∉ Set.Ioo (-2 * Real.pi) 0) :
    negPolarAnglePDF D₁ D₂ ρ θ = 0 := by
  have hneg : -θ ∉ Set.Ioo 0 (2 * Real.pi) := fun h ↦ hθ ⟨by linarith [h.2], by linarith [h.1]⟩
  exact polarAnglePDF_of_notMem hneg

/-- Equal-diffusivity formula `p_{-α}(θ) = √(1 - ρ²) / (2π (1 + ρ sin(2θ)))` for `D₁ = D₂ = D > 0`
(Section 3.2, line 356). -/
theorem negPolarAngleExplicit_eq_self {D : ℝ} (hD : 0 < D) (ρ θ : ℝ) :
    negPolarAngleExplicit D D ρ θ =
      Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) / (1 + ρ * Real.sin (2 * θ)) := by
  rw [negPolarAngleExplicit_def, polarAngleExplicit_eq_self hD]
  congr 1
  rw [show 2 * -θ = -(2 * θ) by ring, Real.sin_neg]
  ring

/-- Nonnegativity of `negPolarAngleExplicit`. -/
theorem negPolarAngleExplicit_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ negPolarAngleExplicit D₁ D₂ ρ θ :=
  polarAngleExplicit_nonneg hD₁ hD₂ hρ (-θ)

/-- Nonnegativity of `negPolarAnglePDF`. -/
theorem negPolarAnglePDF_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ negPolarAnglePDF D₁ D₂ ρ θ :=
  polarAnglePDF_nonneg hD₁ hD₂ hρ (-θ)

/-- Continuity of `negPolarAngleExplicit D₁ D₂ ρ`. -/
theorem continuous_negPolarAngleExplicit {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Continuous (negPolarAngleExplicit D₁ D₂ ρ) :=
  (continuous_polarAngleExplicit hD₁ hD₂ hρ).comp continuous_neg

/-- Borel measurability of `negPolarAnglePDF`. -/
theorem measurable_negPolarAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Measurable (negPolarAnglePDF D₁ D₂ ρ) :=
  (measurable_polarAnglePDF hD₁ hD₂ hρ).comp measurable_neg

/-- Definitional unfolding of `diffDensity`. -/
theorem diffDensity_def (D₁ D₂ ρ θ : ℝ) :
    diffDensity D₁ D₂ ρ θ =
      ∫ x in Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)),
        polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) := by rfl

/-- Definitional unfolding of `paperLiteralDiffDensity`. -/
theorem paperLiteralDiffDensity_def (D₁ D₂ ρ θ : ℝ) :
    paperLiteralDiffDensity D₁ D₂ ρ θ =
      ∫ x in Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)),
        polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (θ - x) := by rfl

/-- Outside `(-2π, 2π)`, `diffDensity D₁ D₂ ρ θ = 0`. -/
theorem diffDensity_eq_zero_of_notMem {D₁ D₂ ρ θ : ℝ}
    (hθ : θ ∉ Set.Ioo (-2 * Real.pi) (2 * Real.pi)) :
    diffDensity D₁ D₂ ρ θ = 0 := by
  rw [diffDensity_def]
  have hempty : Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)) = ∅ := by
    rw [Set.Ioo_eq_empty_iff]
    intro hlt
    apply hθ
    refine ⟨?_, ?_⟩
    · have h1 : 0 < 2 * Real.pi + θ :=
        lt_of_le_of_lt (le_max_left 0 θ) (lt_of_lt_of_le hlt (min_le_right _ _))
      linarith
    · exact lt_of_le_of_lt (le_max_right 0 θ) (lt_of_lt_of_le hlt (min_le_left _ _))
  rw [hempty, setIntegral_empty]

/-- Full-line convolution identity `(p_α * p_{-α})(θ) = diffDensity D₁ D₂ ρ θ` for all `θ : ℝ`
(eq. (15), `eq:convolution`). -/
theorem diffDensity_eq_full_convolution (D₁ D₂ ρ θ : ℝ) :
    diffDensity D₁ D₂ ρ θ =
      ∫ x : ℝ, polarAnglePDF D₁ D₂ ρ x * negPolarAnglePDF D₁ D₂ ρ (θ - x) ∂volume := by
  rw [diffDensity_def, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext x
  have hmem_iff : x ∈ Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)) ↔
      x ∈ Set.Ioo 0 (2 * Real.pi) ∧ θ - x ∈ Set.Ioo (-2 * Real.pi) 0 := by
    simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h4, h2⟩⟩
      exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
  by_cases hx : x ∈ Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ))
  · obtain ⟨hx1, hx2⟩ := hmem_iff.mp hx
    rw [Set.indicator_of_mem hx, polarAnglePDF_of_mem hx1, negPolarAnglePDF_of_mem hx2,
      negPolarAngleExplicit_def]
    congr 2
    ring
  · rw [Set.indicator_of_notMem hx]
    by_cases hx1 : x ∈ Set.Ioo 0 (2 * Real.pi)
    · have hx2 : θ - x ∉ Set.Ioo (-2 * Real.pi) 0 := fun h ↦ hx (hmem_iff.mpr ⟨hx1, h⟩)
      rw [negPolarAnglePDF_of_notMem hx2, mul_zero]
    · rw [polarAnglePDF_of_notMem hx1, zero_mul]

/-- Equal-diffusivity convolution formula for `D₁ = D₂ = D > 0` and `ρ ∈ (-1, 1)`
(eq. (16), `eq:convolution_special`). -/
theorem diffDensity_eq_self {D : ℝ} (hD : 0 < D) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    diffDensity D D ρ θ =
      ((1 - ρ ^ 2) / (4 * Real.pi ^ 2)) *
        ∫ x in Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)),
          (1 / (1 - ρ * Real.sin (2 * x))) * (1 / (1 + ρ * Real.sin (2 * (θ - x)))) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [diffDensity_def]
  have hcongr : Set.EqOn
      (fun x ↦ polarAngleExplicit D D ρ x * polarAngleExplicit D D ρ (x - θ))
      (fun x ↦ ((1 - ρ ^ 2) / (4 * Real.pi ^ 2)) *
        ((1 / (1 - ρ * Real.sin (2 * x))) * (1 / (1 + ρ * Real.sin (2 * (θ - x))))))
      (Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ))) := by
    intro x _
    dsimp only
    rw [polarAngleExplicit_eq_self hD ρ x, polarAngleExplicit_eq_self hD ρ (x - θ)]
    have hsin : Real.sin (2 * (x - θ)) = -Real.sin (2 * (θ - x)) := by
      rw [show 2 * (x - θ) = -(2 * (θ - x)) by ring, Real.sin_neg]
    rw [hsin]
    have hsq : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
      Real.mul_self_sqrt h1ρ
    calc
      Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) / (1 - ρ * Real.sin (2 * x)) *
          (Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) / (1 - ρ * -Real.sin (2 * (θ - x))))
        = ((Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) / (4 * Real.pi ^ 2)) *
            ((1 / (1 - ρ * Real.sin (2 * x))) * (1 / (1 + ρ * Real.sin (2 * (θ - x))))) := by
          ring
      _ = ((1 - ρ ^ 2) / (4 * Real.pi ^ 2)) *
            ((1 / (1 - ρ * Real.sin (2 * x))) * (1 / (1 + ρ * Real.sin (2 * (θ - x))))) := by
          rw [hsq]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]

/-- Errata counterexample for eq. (15) (`\label{eq:convolution}`, line 344): under the standing
assumptions `D₁ = D₂ = 1 > 0` and `ρ = 1 / 2 ∈ (-1, 1)`, at `θ = π ∈ (-2π, 2π)` the literal
formula `paperLiteralDiffDensity` is strictly less than the true convolution `diffDensity`
(and hence disagrees with eq. (16)). -/
theorem paperLiteralDiffDensity_lt_diffDensity :
    paperLiteralDiffDensity 1 1 (1 / 2) Real.pi < diffDensity 1 1 (1 / 2) Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdom : Set.Ioo (max 0 Real.pi) (min (2 * Real.pi) (2 * Real.pi + Real.pi)) =
      Set.Ioo Real.pi (2 * Real.pi) := by
    rw [max_eq_right hpi.le, min_eq_left (by linarith)]
  let c : ℝ := (3 / 4 : ℝ) / (4 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  have hsqrt : Real.sqrt (3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hden_ne : ∀ x : ℝ, 1 - (1 / 2) * Real.sin (2 * x) ≠ 0 ∧
      1 + (1 / 2) * Real.sin (2 * x) ≠ 0 ∧ 1 - (1 / 4) * Real.sin (2 * x) ^ 2 ≠ 0 := by
    intro x
    have hs1 : -1 ≤ Real.sin (2 * x) := Real.neg_one_le_sin (2 * x)
    have hs2 : Real.sin (2 * x) ≤ 1 := Real.sin_le_one (2 * x)
    have hsq : Real.sin (2 * x) ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩
  have htrue : diffDensity 1 1 (1 / 2) Real.pi =
      c * ∫ x in Real.pi..(2 * Real.pi), 1 / (1 - (1 / 2) * Real.sin (2 * x)) ^ 2 := by
    rw [diffDensity_def, hdom, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcongr : ∀ x : ℝ,
        polarAngleExplicit 1 1 (1 / 2) x * polarAngleExplicit 1 1 (1 / 2) (x - Real.pi) =
          c * (1 / (1 - (1 / 2) * Real.sin (2 * x)) ^ 2) := by
      intro x
      obtain ⟨hd1, _, _⟩ := hden_ne x
      rw [polarAngleExplicit_eq_self zero_lt_one, polarAngleExplicit_eq_self zero_lt_one]
      have hsin : Real.sin (2 * (x - Real.pi)) = Real.sin (2 * x) := by
        rw [show 2 * (x - Real.pi) = 2 * x - 2 * Real.pi by ring, Real.sin_sub_two_pi]
      rw [hsin]
      have hnum : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
      rw [hnum]
      dsimp only [c]
      field_simp [hd1, Real.pi_pos.ne']
      rw [hsqrt]
      norm_num
    simp_rw [hcongr]
    exact intervalIntegral.integral_const_mul c _
  have hlit : paperLiteralDiffDensity 1 1 (1 / 2) Real.pi =
      c * ∫ x in Real.pi..(2 * Real.pi),
        1 / ((1 - (1 / 2) * Real.sin (2 * x)) * (1 + (1 / 2) * Real.sin (2 * x))) := by
    rw [paperLiteralDiffDensity_def, hdom, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcongr : ∀ x : ℝ,
        polarAngleExplicit 1 1 (1 / 2) x * polarAngleExplicit 1 1 (1 / 2) (Real.pi - x) =
          c * (1 / ((1 - (1 / 2) * Real.sin (2 * x)) * (1 + (1 / 2) * Real.sin (2 * x)))) := by
      intro x
      obtain ⟨hd1, hd2, _⟩ := hden_ne x
      rw [polarAngleExplicit_eq_self zero_lt_one, polarAngleExplicit_eq_self zero_lt_one]
      have hsin : Real.sin (2 * (Real.pi - x)) = -Real.sin (2 * x) := by
        rw [show 2 * (Real.pi - x) = 2 * Real.pi - 2 * x by ring, Real.sin_two_pi_sub]
      rw [hsin]
      have hnum : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num
      rw [hnum]
      dsimp only [c]
      field_simp [hd1, hd2, Real.pi_pos.ne']
      rw [hsqrt]
      ring
    simp_rw [hcongr]
    exact intervalIntegral.integral_const_mul c _
  let f : ℝ → ℝ := fun x ↦ 1 / (1 - (1 / 2) * Real.sin (2 * x)) ^ 2
  let g : ℝ → ℝ := fun x ↦
    1 / ((1 - (1 / 2) * Real.sin (2 * x)) * (1 + (1 / 2) * Real.sin (2 * x)))
  let h : ℝ → ℝ := fun x ↦ Real.sin (2 * x) ^ 2 / (1 - (1 / 4) * Real.sin (2 * x) ^ 2) ^ 2
  have hf_cont : Continuous f := by
    refine continuous_const.div ?_ fun x ↦ pow_ne_zero 2 (hden_ne x).1
    fun_prop
  have hg_cont : Continuous g := by
    refine continuous_const.div ?_ fun x ↦ mul_ne_zero (hden_ne x).1 (hden_ne x).2.1
    fun_prop
  have hh_cont : Continuous h := by
    refine Continuous.div ?_ ?_ fun x ↦ pow_ne_zero 2 (hden_ne x).2.2
    · fun_prop
    · fun_prop
  have hshift_cont : Continuous (fun x : ℝ ↦ x + Real.pi / 2) := by fun_prop
  have hfold_f : (∫ x in Real.pi..(2 * Real.pi), f x) =
      ∫ x in Real.pi..(3 * Real.pi / 2), (f x + f (x + Real.pi / 2)) := by
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hf_cont.intervalIntegrable Real.pi (3 * Real.pi / 2))
      ((hf_cont.comp hshift_cont).intervalIntegrable Real.pi (3 * Real.pi / 2))
    dsimp only [Function.comp_def] at hadd
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable Real.pi (3 * Real.pi / 2))
      (hf_cont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)), hadd]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right f (Real.pi / 2)
      (a := Real.pi) (b := 3 * Real.pi / 2)
    have ha : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
    have hb : 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi := by ring
    rw [ha, hb] at hshift
    exact hshift.symm
  have hfold_g : (∫ x in Real.pi..(2 * Real.pi), g x) =
      ∫ x in Real.pi..(3 * Real.pi / 2), (g x + g (x + Real.pi / 2)) := by
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hg_cont.intervalIntegrable Real.pi (3 * Real.pi / 2))
      ((hg_cont.comp hshift_cont).intervalIntegrable Real.pi (3 * Real.pi / 2))
    dsimp only [Function.comp_def] at hadd
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable Real.pi (3 * Real.pi / 2))
      (hg_cont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)), hadd]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right g (Real.pi / 2)
      (a := Real.pi) (b := 3 * Real.pi / 2)
    have ha : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
    have hb : 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi := by ring
    rw [ha, hb] at hshift
    exact hshift.symm
  have hpoint : ∀ x : ℝ, (f x + f (x + Real.pi / 2)) - (g x + g (x + Real.pi / 2)) = h x := by
    intro x
    obtain ⟨hd1, hd2, hd3⟩ := hden_ne x
    have hsin : Real.sin (2 * (x + Real.pi / 2)) = -Real.sin (2 * x) := by
      rw [show 2 * (x + Real.pi / 2) = 2 * x + Real.pi by ring, Real.sin_add_pi]
    simp only [f, g, h, hsin, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    have ha : (1 - 1 / 2 * Real.sin (2 * x)) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
    have hb : (1 + 1 / 2 * Real.sin (2 * x)) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
    have hc2 : (1 - 1 / 4 * Real.sin (2 * x) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd3
    have hprod : (1 - 1 / 2 * Real.sin (2 * x)) ^ 2 * (1 + 1 / 2 * Real.sin (2 * x)) ^ 2 =
        (1 - 1 / 4 * Real.sin (2 * x) ^ 2) ^ 2 := by ring
    have hsum :
        1 / (1 - 1 / 2 * Real.sin (2 * x)) ^ 2 + 1 / (1 + 1 / 2 * Real.sin (2 * x)) ^ 2 =
          (2 + 1 / 2 * Real.sin (2 * x) ^ 2) / (1 - 1 / 4 * Real.sin (2 * x) ^ 2) ^ 2 := by
      rw [div_add_div _ _ ha hb, hprod]
      congr 1
      ring
    have hsum2 :
        1 / ((1 - 1 / 2 * Real.sin (2 * x)) * (1 + 1 / 2 * Real.sin (2 * x))) +
            1 / ((1 + 1 / 2 * Real.sin (2 * x)) * (1 - 1 / 2 * Real.sin (2 * x))) =
          2 / (1 - 1 / 4 * Real.sin (2 * x) ^ 2) := by
      have hp1 : (1 - 1 / 2 * Real.sin (2 * x)) * (1 + 1 / 2 * Real.sin (2 * x)) =
          1 - 1 / 4 * Real.sin (2 * x) ^ 2 := by ring
      have hp2 : (1 + 1 / 2 * Real.sin (2 * x)) * (1 - 1 / 2 * Real.sin (2 * x)) =
          1 - 1 / 4 * Real.sin (2 * x) ^ 2 := by ring
      rw [hp1, hp2, ← add_div]
      norm_num
    rw [hsum, hsum2]
    field_simp [hc2, hd3]
    ring
  have hdiff : diffDensity 1 1 (1 / 2) Real.pi - paperLiteralDiffDensity 1 1 (1 / 2) Real.pi =
      c * ∫ x in Real.pi..(3 * Real.pi / 2), h x := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hf_cont.add (hf_cont.comp hshift_cont)).intervalIntegrable Real.pi (3 * Real.pi / 2))
      ((hg_cont.add (hg_cont.comp hshift_cont)).intervalIntegrable Real.pi (3 * Real.pi / 2))
    dsimp only [Pi.add_apply, Function.comp_def] at hsub
    rw [htrue, hlit, ← mul_sub, hfold_f, hfold_g, ← hsub]
    simp_rw [hpoint]
  have hint_pos : 0 < ∫ x in Real.pi..(3 * Real.pi / 2), h x := by
    refine intervalIntegral.integral_pos (by linarith) hh_cont.continuousOn
      (fun x _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hsin54 : Real.sin (2 * (5 * Real.pi / 4)) = 1 := by
      rw [show 2 * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_div_two]
    simp [h, hsin54]
    norm_num
  have hsub_pos :
      0 < diffDensity 1 1 (1 / 2) Real.pi - paperLiteralDiffDensity 1 1 (1 / 2) Real.pi := by
    rw [hdiff]
    exact mul_pos hc_pos hint_pos
  linarith

/-- Non-equality corollary disproving literal eq. (15) at `(D₁, D₂, ρ, θ) = (1, 1, 1/2, π)`. -/
theorem paperLiteralDiffDensity_ne_diffDensity :
    paperLiteralDiffDensity 1 1 (1 / 2) Real.pi ≠ diffDensity 1 1 (1 / 2) Real.pi :=
  ne_of_lt paperLiteralDiffDensity_lt_diffDensity

end ConvolutionDensities

/-! ### 4. Folded Turning-Angle Density, Regularity, and Isotropic Case (eqs. (17)–(18)) -/

section TurningAngleDensities

private lemma setIntegral_Ioo_add_right (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in Set.Ioo a b, f (x + c) ∂volume) = ∫ y in Set.Ioo (a + c) (b + c), f y ∂volume := by
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Ioo (a + c) (b + c) = Set.Ioo a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hpre_meas : MeasurableSet ((fun x : ℝ ↦ x + c) ⁻¹' Set.Ioo (a + c) (b + c)) :=
    measurableSet_Ioo.preimage (measurable_add_const c)
  rw [← hpre, ← integral_indicator hpre_meas, ← integral_indicator measurableSet_Ioo]
  exact MeasureTheory.integral_add_right_eq_self ((Set.Ioo (a + c) (b + c)).indicator f) c

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ x in Set.Ioo a c, f x ∂volume) =
      (∫ x in Set.Ioo a b, f x ∂volume) + (∫ x in Set.Ioo b c, f x ∂volume) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]

/-- Definitional unfolding of `turningAngleExplicit`. -/
theorem turningAngleExplicit_def (D₁ D₂ ρ θ : ℝ) :
    turningAngleExplicit D₁ D₂ ρ θ =
      diffDensity D₁ D₂ ρ θ + diffDensity D₁ D₂ ρ (θ + Real.pi) +
        diffDensity D₁ D₂ ρ (θ - Real.pi) + diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) := by rfl

/-- Definitional unfolding of `turningAnglePDF`. -/
theorem turningAnglePDF_def (D₁ D₂ ρ : ℝ) :
    turningAnglePDF D₁ D₂ ρ =
      fun θ ↦ if θ ∈ Set.Ioo 0 Real.pi then turningAngleExplicit D₁ D₂ ρ θ else 0 := by rfl

@[simp]
theorem turningAnglePDF_of_mem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    turningAnglePDF D₁ D₂ ρ θ = turningAngleExplicit D₁ D₂ ρ θ :=
  ite_eq_left_iff.mpr fun h ↦ (h hθ).elim

@[simp]
theorem turningAnglePDF_of_notMem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∉ Set.Ioo 0 Real.pi) :
    turningAnglePDF D₁ D₂ ρ θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (hθ h).elim

/-- Nonnegativity of `diffDensity`. -/
theorem diffDensity_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ diffDensity D₁ D₂ ρ θ := by
  rw [diffDensity_def]
  exact setIntegral_nonneg measurableSet_Ioo fun x _ ↦
    mul_nonneg (polarAngleExplicit_nonneg hD₁ hD₂ hρ x)
      (polarAngleExplicit_nonneg hD₁ hD₂ hρ (x - θ))

/-- Evenness of the pre-modulo difference density:
`diffDensity D₁ D₂ ρ (-θ) = diffDensity D₁ D₂ ρ θ`. -/
theorem diffDensity_neg (D₁ D₂ ρ θ : ℝ) :
    diffDensity D₁ D₂ ρ (-θ) = diffDensity D₁ D₂ ρ θ := by
  rw [diffDensity_def, diffDensity_def]
  have hcongr : Set.EqOn
      (fun x ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - -θ))
      (fun x ↦ polarAngleExplicit D₁ D₂ ρ (x + θ) * polarAngleExplicit D₁ D₂ ρ ((x + θ) - θ))
      (Set.Ioo (max 0 (-θ)) (min (2 * Real.pi) (2 * Real.pi + -θ))) := by
    intro x _
    dsimp only
    rw [add_sub_cancel_right, sub_neg_eq_add, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_Ioo_add_right
      (fun y ↦ polarAngleExplicit D₁ D₂ ρ y * polarAngleExplicit D₁ D₂ ρ (y - θ))]
  congr 2
  rw [← max_add_add_right, zero_add, neg_add_cancel, max_comm, ← min_add_add_right]
  have h1 : 2 * Real.pi + -θ + θ = 2 * Real.pi := by ring
  rw [h1, min_comm]

/-- Reflection symmetry about `π / 2` of `turningAngleExplicit` (Section 3.2, line 320):
`turningAngleExplicit D₁ D₂ ρ (π - θ) = turningAngleExplicit D₁ D₂ ρ θ`. -/
theorem turningAngleExplicit_pi_sub (D₁ D₂ ρ θ : ℝ) :
    turningAngleExplicit D₁ D₂ ρ (Real.pi - θ) = turningAngleExplicit D₁ D₂ ρ θ := by
  simp only [turningAngleExplicit_def]
  have h1 : diffDensity D₁ D₂ ρ (Real.pi - θ) = diffDensity D₁ D₂ ρ (θ - Real.pi) := by
    rw [← diffDensity_neg D₁ D₂ ρ (Real.pi - θ), neg_sub]
  have h2 : diffDensity D₁ D₂ ρ (Real.pi - θ + Real.pi) =
      diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) := by
    rw [← diffDensity_neg D₁ D₂ ρ (Real.pi - θ + Real.pi)]
    congr 1
    ring
  have h3 : diffDensity D₁ D₂ ρ (Real.pi - θ - Real.pi) = diffDensity D₁ D₂ ρ θ := by
    rw [← diffDensity_neg D₁ D₂ ρ (Real.pi - θ - Real.pi)]
    congr 1
    ring
  have h4 : diffDensity D₁ D₂ ρ (Real.pi - θ - 2 * Real.pi) =
      diffDensity D₁ D₂ ρ (θ + Real.pi) := by
    rw [← diffDensity_neg D₁ D₂ ρ (Real.pi - θ - 2 * Real.pi)]
    congr 1
    ring
  rw [h1, h2, h3, h4]
  ring

/-- Reflection symmetry about `π / 2` of `turningAnglePDF`. -/
theorem turningAnglePDF_pi_sub (D₁ D₂ ρ θ : ℝ) :
    turningAnglePDF D₁ D₂ ρ (Real.pi - θ) = turningAnglePDF D₁ D₂ ρ θ := by
  have hiff : Real.pi - θ ∈ Set.Ioo 0 Real.pi ↔ θ ∈ Set.Ioo 0 Real.pi := by
    simp only [Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · rw [turningAnglePDF_of_mem (hiff.mpr hθ), turningAnglePDF_of_mem hθ,
      turningAngleExplicit_pi_sub]
  · rw [turningAnglePDF_of_notMem (mt hiff.mp hθ), turningAnglePDF_of_notMem hθ]

/-- Folding identity on `θ ∈ (0, π)`:
`turningAngleExplicit D₁ D₂ ρ θ = 2 * ∫ x in Set.Ioo 0 (2 * π), p_α(x) p_α(x - θ)`. -/
theorem turningAngleExplicit_eq_two_mul_integral {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    turningAngleExplicit D₁ D₂ ρ θ =
      2 * ∫ x in Set.Ioo 0 (2 * Real.pi),
        polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun x ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ)
  have hf_cont : Continuous f :=
    (continuous_polarAngleExplicit hD₁ hD₂ hρ).mul
      ((continuous_polarAngleExplicit hD₁ hD₂ hρ).comp (continuous_id.sub continuous_const))
  have h0 : diffDensity D₁ D₂ ρ θ = ∫ x in Set.Ioo θ (2 * Real.pi), f x := by
    rw [diffDensity_def, max_eq_right hθ.1.le, min_eq_left (by linarith [hθ.1])]
  have h1 : diffDensity D₁ D₂ ρ (θ + Real.pi) = ∫ x in Set.Ioo θ Real.pi, f x := by
    rw [diffDensity_def, max_eq_right (by linarith [hθ.1]), min_eq_left (by linarith [hθ.1])]
    have hcongr : Set.EqOn
        (fun x ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - (θ + Real.pi)))
        (fun x ↦ f (x + (-Real.pi)))
        (Set.Ioo (θ + Real.pi) (2 * Real.pi)) := by
      intro x _
      have h1' : polarAngleExplicit D₁ D₂ ρ (x + -Real.pi) = polarAngleExplicit D₁ D₂ ρ x := by
        have h := polarAngleExplicit_add_pi D₁ D₂ ρ (x + -Real.pi)
        rw [neg_add_cancel_right] at h
        exact h.symm
      dsimp only [f]
      rw [h1']
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_Ioo_add_right]
    have ha : θ + Real.pi + -Real.pi = θ := by ring
    have hb : 2 * Real.pi + -Real.pi = Real.pi := by ring
    rw [ha, hb]
  have h3 : diffDensity D₁ D₂ ρ (θ - 2 * Real.pi) = ∫ x in Set.Ioo 0 θ, f x := by
    rw [diffDensity_def, max_eq_left (by linarith [hθ.2]), min_eq_right (by linarith [hθ.2])]
    have hmin : 2 * Real.pi + (θ - 2 * Real.pi) = θ := by ring
    rw [hmin]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    dsimp only [f]
    congr 1
    have h := polarAngleExplicit_add_two_pi D₁ D₂ ρ (x - θ)
    rw [show x - θ + 2 * Real.pi = x - (θ - 2 * Real.pi) by ring] at h
    exact h
  have h2 : diffDensity D₁ D₂ ρ (θ - Real.pi) =
      (∫ x in Set.Ioo Real.pi (2 * Real.pi), f x) + (∫ x in Set.Ioo 0 θ, f x) := by
    rw [diffDensity_def, max_eq_left (by linarith [hθ.2]), min_eq_right (by linarith [hθ.2])]
    have hmin : 2 * Real.pi + (θ - Real.pi) = Real.pi + θ := by ring
    rw [hmin]
    have hcongr : Set.EqOn
        (fun x ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - (θ - Real.pi)))
        (fun x ↦ f (x + Real.pi))
        (Set.Ioo 0 (Real.pi + θ)) := by
      intro x _
      dsimp only [f]
      rw [polarAngleExplicit_add_pi]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_Ioo_add_right]
    have ha : 0 + Real.pi = Real.pi := zero_add Real.pi
    have hb : Real.pi + θ + Real.pi = 2 * Real.pi + θ := by ring
    rw [ha, hb, setIntegral_Ioo_split hf_cont (a := Real.pi) (b := 2 * Real.pi)
      (c := 2 * Real.pi + θ) (by linarith) (by linarith [hθ.1])]
    congr 1
    have hcongr2 : Set.EqOn f (fun x ↦ f (x + (-2 * Real.pi)))
        (Set.Ioo (2 * Real.pi) (2 * Real.pi + θ)) := by
      intro x _
      dsimp only [f]
      have ha1 : polarAngleExplicit D₁ D₂ ρ (x + -2 * Real.pi) =
          polarAngleExplicit D₁ D₂ ρ x := by
        have h := polarAngleExplicit_add_two_pi D₁ D₂ ρ (x + -2 * Real.pi)
        rw [show x + -2 * Real.pi + 2 * Real.pi = x by ring] at h
        exact h.symm
      have ha2 : polarAngleExplicit D₁ D₂ ρ (x + -2 * Real.pi - θ) =
          polarAngleExplicit D₁ D₂ ρ (x - θ) := by
        have h := polarAngleExplicit_add_two_pi D₁ D₂ ρ (x + -2 * Real.pi - θ)
        rw [show x + -2 * Real.pi - θ + 2 * Real.pi = x - θ by ring] at h
        exact h.symm
      rw [ha1, ha2]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr2, setIntegral_Ioo_add_right]
    have ha' : 2 * Real.pi + -2 * Real.pi = 0 := by ring
    have hb' : 2 * Real.pi + θ + -2 * Real.pi = θ := by ring
    rw [ha', hb']
  have hsplit_θ : (∫ x in Set.Ioo 0 (2 * Real.pi), f x) =
      (∫ x in Set.Ioo 0 θ, f x) + (∫ x in Set.Ioo θ (2 * Real.pi), f x) :=
    setIntegral_Ioo_split hf_cont hθ.1.le (by linarith [hθ.2])
  have hsplit_pi : (∫ x in Set.Ioo θ (2 * Real.pi), f x) =
      (∫ x in Set.Ioo θ Real.pi, f x) + (∫ x in Set.Ioo Real.pi (2 * Real.pi), f x) :=
    setIntegral_Ioo_split hf_cont hθ.2.le (by linarith)
  rw [turningAngleExplicit_def, h0, h1, h2, h3, hsplit_θ, hsplit_pi]
  ring

/-- Continuity of `diffDensity D₁ D₂ ρ` on `ℝ` for `0 < D₁`, `0 < D₂`, and `ρ ∈ (-1, 1)`. -/
theorem continuous_diffDensity {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Continuous (diffDensity D₁ D₂ ρ) := by
  have hp_cont : Continuous (polarAngleExplicit D₁ D₂ ρ) :=
    continuous_polarAngleExplicit hD₁ hD₂ hρ
  have hp_meas : Measurable (polarAngleExplicit D₁ D₂ ρ) := hp_cont.measurable
  rw [continuous_iff_continuousAt]
  intro θ₀
  let F : ℝ → ℝ → ℝ := fun θ x ↦
    (Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ))).indicator
      (fun y ↦ polarAngleExplicit D₁ D₂ ρ y * polarAngleExplicit D₁ D₂ ρ (y - θ)) x
  have hFeq : diffDensity D₁ D₂ ρ = fun θ ↦ ∫ x : ℝ, F θ x ∂volume := by
    ext θ
    rw [diffDensity_def, ← integral_indicator measurableSet_Ioo]
  rw [hFeq]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp_cont.continuousOn (s := Set.Icc (-(2 * Real.pi + |θ₀| + 1)) (2 * Real.pi + |θ₀| + 1)))
  let C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  let bound : ℝ → ℝ := (Set.Ioo 0 (2 * Real.pi)).indicator (fun _ ↦ C * C)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) volume := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    exact (Measurable.indicator
      (hp_meas.mul (hp_meas.comp (measurable_id.sub measurable_const)))
      measurableSet_Ioo).aestronglyMeasurable
  have h_bound : ∀ᶠ θ in 𝓝 θ₀, ∀ᵐ x ∂volume, ‖F θ x‖ ≤ bound x := by
    filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - 1 < θ₀) (by linarith : θ₀ < θ₀ + 1)] with
      θ hθ
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [F, bound]
    by_cases hx : x ∈ Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ))
    · have hx0 : x ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨lt_of_le_of_lt (le_max_left 0 θ) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
      have hθ_abs : |θ| ≤ |θ₀| + 1 := by
        rw [abs_le]
        have habs := abs_le.mp (le_refl |θ₀|)
        constructor <;> linarith [hθ.1, hθ.2, habs.1, habs.2]
      have hx_mem : x ∈ Set.Icc (-(2 * Real.pi + |θ₀| + 1)) (2 * Real.pi + |θ₀| + 1) :=
        ⟨by linarith [hx0.1, Real.pi_pos, abs_nonneg θ₀], by linarith [hx0.2, abs_nonneg θ₀]⟩
      have hsub_mem : x - θ ∈ Set.Icc (-(2 * Real.pi + |θ₀| + 1)) (2 * Real.pi + |θ₀| + 1) := by
        have hθ_b := abs_le.mp hθ_abs
        exact ⟨by linarith [hx0.1, hθ_b.2, Real.pi_pos], by linarith [hx0.2, hθ_b.1]⟩
      have hb1 : ‖polarAngleExplicit D₁ D₂ ρ x‖ ≤ C := (hM x hx_mem).trans (le_max_left M 0)
      have hb2 : ‖polarAngleExplicit D₁ D₂ ρ (x - θ)‖ ≤ C :=
        (hM (x - θ) hsub_mem).trans (le_max_left M 0)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0, norm_mul]
      exact mul_le_mul hb1 hb2 (norm_nonneg _) hC_nn
    · rw [Set.indicator_of_notMem hx, norm_zero]
      by_cases hx0 : x ∈ Set.Ioo 0 (2 * Real.pi)
      · rw [Set.indicator_of_mem hx0]
        exact mul_nonneg hC_nn hC_nn
      · rw [Set.indicator_of_notMem hx0]
  have h_lim : ∀ᵐ x ∂volume, ContinuousAt (fun θ ↦ F θ x) θ₀ := by
    let S : Set ℝ := {0, θ₀, 2 * Real.pi, 2 * Real.pi + θ₀}
    have hS_count : S.Countable :=
      (((Set.finite_singleton (2 * Real.pi + θ₀)).insert (2 * Real.pi)).insert θ₀).insert 0
        |>.countable
    have hS : ∀ᵐ x ∂volume, x ∉ S := hS_count.ae_notMem volume
    filter_upwards [hS] with x hxS
    have hx_ne : x ≠ 0 ∧ x ≠ θ₀ ∧ x ≠ 2 * Real.pi ∧ x ≠ 2 * Real.pi + θ₀ := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxS
      exact ⟨hxS.1, hxS.2.1, hxS.2.2.1, hxS.2.2.2⟩
    by_cases hmem0 : x ∈ Set.Ioo (max 0 θ₀) (min (2 * Real.pi) (2 * Real.pi + θ₀))
    · obtain ⟨⟨hx_gt0, hx_gtθ⟩, ⟨hx_lt2π, hx_lt2πθ⟩⟩ := by
        simpa only [Set.mem_Ioo, max_lt_iff, lt_min_iff] using hmem0
      let δ : ℝ := min (x - θ₀) (2 * Real.pi + θ₀ - x)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hx_gtθ) (sub_pos.mpr hx_lt2πθ)
      have hev : (fun θ ↦ F θ x) =ᶠ[𝓝 θ₀]
          fun θ ↦ polarAngleExplicit D₁ D₂ ρ x * polarAngleExplicit D₁ D₂ ρ (x - θ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)] with
          θ hθ
        have hδ1 : δ ≤ x - θ₀ := min_le_left _ _
        have hδ2 : δ ≤ 2 * Real.pi + θ₀ - x := min_le_right _ _
        have hmemθ : x ∈ Set.Ioo (max 0 θ) (min (2 * Real.pi) (2 * Real.pi + θ)) := by
          simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff]
          exact ⟨⟨hx_gt0, by linarith [hθ.2]⟩, ⟨hx_lt2π, by linarith [hθ.1]⟩⟩
        exact Set.indicator_of_mem hmemθ _
      refine ContinuousAt.congr ?_ hev.symm
      exact (continuous_const.mul (hp_cont.comp (continuous_const.sub continuous_id))).continuousAt
    · have hcases : x < 0 ∨ x < θ₀ ∨ 2 * Real.pi < x ∨ 2 * Real.pi + θ₀ < x := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        apply hmem0
        simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff]
        exact ⟨⟨lt_of_le_of_ne h1 hx_ne.1.symm, lt_of_le_of_ne h2 hx_ne.2.1.symm⟩,
          ⟨lt_of_le_of_ne h3 hx_ne.2.2.1, lt_of_le_of_ne h4 hx_ne.2.2.2⟩⟩
      have hev : (fun θ ↦ F θ x) =ᶠ[𝓝 θ₀] fun _ ↦ (0 : ℝ) := by
        rcases hcases with h1 | h2 | h3 | h4
        · refine Filter.Eventually.of_forall fun θ ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
          linarith [lt_of_le_of_lt (le_max_left 0 θ) hm.1]
        · filter_upwards [Ioo_mem_nhds h2 (by linarith : θ₀ < θ₀ + 1)] with θ hθ
          refine Set.indicator_of_notMem (fun hm ↦ ?_) _
          linarith [lt_of_le_of_lt (le_max_right 0 θ) hm.1, hθ.1]
        · refine Filter.Eventually.of_forall fun θ ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
          linarith [lt_of_lt_of_le hm.2 (min_le_left (2 * Real.pi) (2 * Real.pi + θ))]
        · filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - 1 < θ₀)
              (by linarith : θ₀ < x - 2 * Real.pi)] with θ hθ
          refine Set.indicator_of_notMem (fun hm ↦ ?_) _
          linarith [lt_of_lt_of_le hm.2 (min_le_right (2 * Real.pi) (2 * Real.pi + θ)), hθ.2]
      exact continuousAt_const.congr hev.symm
  exact MeasureTheory.continuousAt_of_dominated hF_meas h_bound hbound_int h_lim

/-- Borel measurability of `diffDensity`. -/
theorem measurable_diffDensity {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Measurable (diffDensity D₁ D₂ ρ) :=
  (continuous_diffDensity hD₁ hD₂ hρ).measurable

/-- Continuity of `turningAngleExplicit D₁ D₂ ρ` on `ℝ`. -/
theorem continuous_turningAngleExplicit {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Continuous (turningAngleExplicit D₁ D₂ ρ) := by
  have hc := continuous_diffDensity hD₁ hD₂ hρ
  change Continuous fun θ ↦
    diffDensity D₁ D₂ ρ θ + diffDensity D₁ D₂ ρ (θ + Real.pi) +
      diffDensity D₁ D₂ ρ (θ - Real.pi) + diffDensity D₁ D₂ ρ (θ - 2 * Real.pi)
  exact ((hc.add (hc.comp (continuous_id.add continuous_const))).add
    (hc.comp (continuous_id.sub continuous_const))).add
    (hc.comp (continuous_id.sub continuous_const))

/-- Borel measurability of `turningAnglePDF`. -/
theorem measurable_turningAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Measurable (turningAnglePDF D₁ D₂ ρ) := by
  change Measurable fun θ ↦
    if θ ∈ Set.Ioo 0 Real.pi then turningAngleExplicit D₁ D₂ ρ θ else 0
  exact Measurable.ite measurableSet_Ioo
    (continuous_turningAngleExplicit hD₁ hD₂ hρ).measurable measurable_const

/-- Isotropic polar angle density `p_α(θ) = 1 / (2π)` for `D₁ = D₂ = D > 0` and `ρ = 0`
(Section 3.2, line 370). -/
theorem polarAngleExplicit_isotropic {D : ℝ} (hD : 0 < D) (θ : ℝ) :
    polarAngleExplicit D D 0 θ = 1 / (2 * Real.pi) := by
  rw [polarAngleExplicit_eq_self hD]
  simp

/-- Triangular pre-modulo difference density on `(-2π, 0)` in the isotropic case
`D₁ = D₂ = D > 0, ρ = 0` (eq. (18), `eq:g_isotropic`, first branch). -/
theorem diffDensity_isotropic_of_mem_Ioo_neg {D : ℝ} (hD : 0 < D) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-2 * Real.pi) 0) :
    diffDensity D D 0 θ = θ / (2 * Real.pi) ^ 2 + 1 / (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [diffDensity_def, max_eq_left hθ.2.le, min_eq_right (by linarith [hθ.2])]
  have hcongr : Set.EqOn
      (fun x ↦ polarAngleExplicit D D 0 x * polarAngleExplicit D D 0 (x - θ))
      (fun _ ↦ 1 / (2 * Real.pi) ^ 2)
      (Set.Ioo 0 (2 * Real.pi + θ)) := by
    intro x _
    dsimp only
    rw [polarAngleExplicit_isotropic hD, polarAngleExplicit_isotropic hD]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hθ.1]), smul_eq_mul]
  field_simp [hpi.ne']
  ring

/-- Triangular pre-modulo difference density on `[0, 2π)` in the isotropic case
`D₁ = D₂ = D > 0, ρ = 0` (eq. (18), `eq:g_isotropic`, second branch). -/
theorem diffDensity_isotropic_of_mem_Ico_nonneg {D : ℝ} (hD : 0 < D) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    diffDensity D D 0 θ = -θ / (2 * Real.pi) ^ 2 + 1 / (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [diffDensity_def, max_eq_right hθ.1, min_eq_left (by linarith [hθ.1])]
  have hcongr : Set.EqOn
      (fun x ↦ polarAngleExplicit D D 0 x * polarAngleExplicit D D 0 (x - θ))
      (fun _ ↦ 1 / (2 * Real.pi) ^ 2)
      (Set.Ioo θ (2 * Real.pi)) := by
    intro x _
    dsimp only
    rw [polarAngleExplicit_isotropic hD, polarAngleExplicit_isotropic hD]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hθ.2]), smul_eq_mul]
  field_simp [hpi.ne']
  ring

/-- Complete piecewise isotropic pre-modulo difference density (eq. (18), `eq:g_isotropic`). -/
theorem diffDensity_isotropic {D : ℝ} (hD : 0 < D) (θ : ℝ) :
    diffDensity D D 0 θ =
      if θ ∈ Set.Ioo (-2 * Real.pi) 0 then θ / (2 * Real.pi) ^ 2 + 1 / (2 * Real.pi)
      else if θ ∈ Set.Ico 0 (2 * Real.pi) then -θ / (2 * Real.pi) ^ 2 + 1 / (2 * Real.pi)
      else 0 := by
  split_ifs with h1 h2
  · exact diffDensity_isotropic_of_mem_Ioo_neg hD h1
  · exact diffDensity_isotropic_of_mem_Ico_nonneg hD h2
  · apply diffDensity_eq_zero_of_notMem
    intro hmem
    by_cases hneg : θ < 0
    · exact h1 ⟨hmem.1, hneg⟩
    · exact h2 ⟨not_lt.mp hneg, hmem.2⟩

/-- Uniform turning-angle density `p_{ϕ̂}(θ) = 1 / π` on `θ ∈ (0, π)` in the isotropic case
`D₁ = D₂ = D > 0, ρ = 0` (Section 3.2, lines 383–387). -/
theorem turningAngleExplicit_isotropic {D : ℝ} (hD : 0 < D) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    turningAngleExplicit D D 0 θ = 1 / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨hθ.1.le, by linarith [hθ.2]⟩
  have h1 : θ + Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 : θ - Real.pi ∈ Set.Ioo (-2 * Real.pi) 0 :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h3 : θ - 2 * Real.pi ∈ Set.Ioo (-2 * Real.pi) 0 :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [turningAngleExplicit_def,
    diffDensity_isotropic_of_mem_Ico_nonneg hD h0,
    diffDensity_isotropic_of_mem_Ico_nonneg hD h1,
    diffDensity_isotropic_of_mem_Ioo_neg hD h2,
    diffDensity_isotropic_of_mem_Ioo_neg hD h3]
  field_simp [hpi.ne']
  ring

/-- Uniform turning-angle PDF on `ℝ` in the isotropic case `D₁ = D₂ = D > 0, ρ = 0`. -/
theorem turningAnglePDF_isotropic {D : ℝ} (hD : 0 < D) (θ : ℝ) :
    turningAnglePDF D D 0 θ = if θ ∈ Set.Ioo 0 Real.pi then 1 / Real.pi else 0 := by
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · rw [turningAnglePDF_of_mem hθ, turningAngleExplicit_isotropic hD hθ,
      ite_eq_left_iff.mpr fun h ↦ (h hθ).elim]
  · rw [turningAnglePDF_of_notMem hθ, ite_eq_right_iff.mpr fun h ↦ (hθ h).elim]

end TurningAngleDensities

end Papers.arxiv_2407_06374

end
