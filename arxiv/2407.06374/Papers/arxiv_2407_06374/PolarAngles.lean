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

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Papers.arxiv_2407_06374.Model
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Density

/-!
# Polar Representation and Polar Angle Distribution of Correlated 2D Brownian Motion

Formalizes Section 3.1 (`\label{sseq:angles}`, equations (9)–(11)) of Balcerek, Pacheco-Pozo,
Wyłomanska, Burnecki, and Krapf (`arXiv:2407.06374v4`) under standard Lean axioms:
1. The polar angle `polarAngle : EuclideanSpace ℝ (Fin 2) → ℝ` taking values in `[0, 2π)` with
   `v = ‖v‖ • EuclideanGeometry.unitDir (polarAngle v)` and process specializations
   `bmPolarAngle`, `incrementPolarAngle`, and `unitIncrementPolarAngle`.
2. The matrix form `polarAngleMatrixDensity` (eq. (9)), explicit form `polarAngleExplicit`
   (eq. (10)), and density `polarAnglePDF` supported on `(0, 2π)`, together with time-independence
   `polarAngleMatrixDensity_eq_polarAngleExplicit`, the equal-diffusivity specialization
   `polarAngleExplicit_eq_self` (eq. (11)), positivity, continuity, and `π`-periodicity.
3. Full polar-coordinate integration `hasLaw_polarAngle` showing that any centered 2D Gaussian
   vector with covariance `timeCovMatrix D₁ D₂ ρ t` (`0 < D₁, 0 < D₂, ρ ∈ (-1, 1), 0 < t`)
   has polar angle distributed with density `polarAnglePDF D₁ D₂ ρ`, yielding normalization
   (`lintegral_polarAnglePDF_eq_one`, `integral_polarAnglePDF_eq_one`), `HasLaw`/`HasPDF` for
   `bmPolarAngle` and `incrementPolarAngle`, independence of disjoint increment angles, and
   mutual independence `iIndepFun_unitIncrementPolarAngle` of unit-step increment angles.

## Main declarations
- `polarAngle`, `bmPolarAngle`, `incrementPolarAngle`, `unitIncrementPolarAngle`
- `polarAngleMatrixDensity`, `polarAngleExplicit`, `polarAnglePDF`
- `polarAngleMatrixDensity_eq_polarAngleExplicit`, `polarAngleExplicit_eq_self`,
  `polarAngleExplicit_add_pi`
- `hasLaw_polarAngle`, `hasPDF_polarAngle`, `pdf_polarAngle_eq`,
  `lintegral_polarAnglePDF_eq_one`, `integral_polarAnglePDF_eq_one`
- `hasLaw_bmPolarAngle`, `hasLaw_incrementPolarAngle`, `indepFun_incrementPolarAngle_of_le`,
  `iIndepFun_unitIncrementPolarAngle`

## Source correspondence
Corresponds to `_2025-01-29_article_revised_nored.tex`,
Section 3.1.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_06374

/-! ### 1. Core Definitions -/

section Defs

/-- Polar angle in `[0, 2π)` measured counter-clockwise from the positive horizontal axis,
defined via `Real.arctan2 (v 1) (v 0)` shifted by `2π` on the lower half-plane. -/
def polarAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ Real.arctan2 (v 1) (v 0) then Real.arctan2 (v 1) (v 0)
  else Real.arctan2 (v 1) (v 0) + 2 * Real.pi

/-- Polar angle `α_t` of a two-dimensional stochastic process `R` at time `t`. -/
def bmPolarAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  polarAngle (R t ω)

/-- Polar angle `α_t^δ` of the lag-`δ` increment `Δ^δ R(t) = R(t + δ) - R(t)`. -/
def incrementPolarAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0)
    (ω : Ω) : ℝ :=
  polarAngle (bmIncrement R δ t ω)

/-- Polar angle `α_t^Δ` of the unit-step increment `Δ¹ R(t) = R(t + 1) - R(t)`. -/
def unitIncrementPolarAngle {Ω : Type*} (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  polarAngle (unitIncrement R t ω)

/-- General matrix form of the polar angle PDF at time `t` (eq. (9), `eq:angles_general`). -/
def polarAngleMatrixDensity (D₁ D₂ ρ t θ : ℝ) : ℝ :=
  1 / (2 * Real.pi * Real.sqrt (timeCovMatrix D₁ D₂ ρ t).det *
    ⟪EuclideanGeometry.unitDir θ,
      (timeCovMatrix D₁ D₂ ρ t)⁻¹.toEuclideanLin (EuclideanGeometry.unitDir θ)⟫_ℝ)

/-- Explicit time-independent formula for the polar angle PDF (eq. (10), `eq:angle_explicit`). -/
def polarAngleExplicit (D₁ D₂ ρ θ : ℝ) : ℝ :=
  Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) /
    (Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) +
      Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
      2 * ρ * Real.sin θ * Real.cos θ)

/-- Polar angle probability density function on `ℝ`, equal to `polarAngleExplicit D₁ D₂ ρ θ`
on `(0, 2π)` and `0` elsewhere. -/
def polarAnglePDF (D₁ D₂ ρ θ : ℝ) : ℝ :=
  if θ ∈ Set.Ioo 0 (2 * Real.pi) then polarAngleExplicit D₁ D₂ ρ θ else 0

end Defs

/-! ### 2. Polar Angle Geometry, Bounds, and Process API -/

section PolarAngleGeometry

/-- Definitional unfolding of `polarAngle`. -/
theorem polarAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v =
      if 0 ≤ Real.arctan2 (v 1) (v 0) then Real.arctan2 (v 1) (v 0)
      else Real.arctan2 (v 1) (v 0) + 2 * Real.pi := by rfl

/-- Nonnegativity `0 ≤ polarAngle v`. -/
theorem polarAngle_nonneg (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polarAngle v := by
  rw [polarAngle_def]
  split_ifs with h
  · exact h
  · linarith [Real.neg_pi_lt_arctan2 (v 1) (v 0), Real.pi_pos]

/-- Strict upper bound `polarAngle v < 2 * π`. -/
theorem polarAngle_lt_two_pi (v : EuclideanSpace ℝ (Fin 2)) : polarAngle v < 2 * Real.pi := by
  rw [polarAngle_def]
  split_ifs with h
  · linarith [Real.arctan2_le_pi (v 1) (v 0), Real.pi_pos]
  · linarith [not_le.mp h]

/-- `polarAngle v` lies in the half-open interval `[0, 2π)`. -/
theorem polarAngle_mem_Ico (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨polarAngle_nonneg v, polarAngle_lt_two_pi v⟩

/-- `polarAngle v = 0` if and only if `v` lies on the nonnegative horizontal ray. -/
theorem polarAngle_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v = 0 ↔ 0 ≤ v 0 ∧ v 1 = 0 := by
  rw [polarAngle_def]
  split_ifs with h
  · exact Real.arctan2_eq_zero_iff
  · have hpos : 0 < Real.arctan2 (v 1) (v 0) + 2 * Real.pi := by
      linarith [Real.neg_pi_lt_arctan2 (v 1) (v 0), Real.pi_pos]
    constructor
    · intro heq
      linarith
    · rintro ⟨hx, hy⟩
      have h0 : Real.arctan2 (v 1) (v 0) = 0 := Real.arctan2_eq_zero_iff.mpr ⟨hx, hy⟩
      linarith

/-- Off the nonnegative horizontal ray, `polarAngle v` lies strictly in `(0, 2π)`. -/
theorem polarAngle_mem_Ioo {v : EuclideanSpace ℝ (Fin 2)} (hv : ¬ (0 ≤ v 0 ∧ v 1 = 0)) :
    polarAngle v ∈ Set.Ioo 0 (2 * Real.pi) :=
  ⟨lt_of_le_of_ne (polarAngle_nonneg v) (Ne.symm (mt (polarAngle_eq_zero_iff v).mp hv)),
    polarAngle_lt_two_pi v⟩

/-- Evaluation of `polarAngle` along `EuclideanGeometry.unitDir θ` for `θ ∈ [0, 2π)`. -/
theorem polarAngle_unitDir_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    polarAngle (EuclideanGeometry.unitDir θ) = θ := by
  rw [polarAngle_def]
  by_cases hle : θ ≤ Real.pi
  · have hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hθ.1], hle⟩
    rw [EuclideanGeometry.arctan2_unitDir_of_mem_Ioc hIoc]
    exact ite_eq_left_iff.mpr fun h ↦ (h hθ.1).elim
  · have hgt : Real.pi < θ := not_le.mp hle
    have hIoc : θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
    have hud : EuclideanGeometry.unitDir θ = EuclideanGeometry.unitDir (θ - 2 * Real.pi) :=
      (EuclideanGeometry.unitDir_sub_two_pi θ).symm
    rw [hud, EuclideanGeometry.arctan2_unitDir_of_mem_Ioc hIoc]
    have hneg : ¬ (0 ≤ θ - 2 * Real.pi) := by linarith [hθ.2]
    rw [ite_eq_right_iff.mpr fun h ↦ (hneg h).elim]
    ring

/-- Evaluation of `polarAngle` on a positively scaled unit direction vector `r • unitDir θ`. -/
theorem polarAngle_smul_unitDir {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    polarAngle (r • EuclideanGeometry.unitDir θ) = θ := by
  rw [polarAngle_def]
  by_cases hle : θ ≤ Real.pi
  · have hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hθ.1], hle⟩
    have hat : Real.arctan2 ((r • EuclideanGeometry.unitDir θ) 1)
        ((r • EuclideanGeometry.unitDir θ) 0) = θ := by
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one,
        EuclideanGeometry.unitDir_apply_zero]
      exact Real.arctan2_mul_sin_cos hr hIoc
    rw [hat, ite_eq_left_iff.mpr fun h ↦ (h hθ.1).elim]
  · have hgt : Real.pi < θ := not_le.mp hle
    have hIoc : θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
    have hat : Real.arctan2 ((r • EuclideanGeometry.unitDir θ) 1)
        ((r • EuclideanGeometry.unitDir θ) 0) = θ - 2 * Real.pi := by
      rw [← EuclideanGeometry.unitDir_sub_two_pi θ]
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one,
        EuclideanGeometry.unitDir_apply_zero]
      exact Real.arctan2_mul_sin_cos hr hIoc
    rw [hat, ite_eq_right_iff.mpr fun h ↦ by linarith [hθ.2]]
    ring

/-- Cosine of `polarAngle v` equals cosine of `Real.arctan2 (v 1) (v 0)`. -/
theorem cos_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (polarAngle v) = Real.cos (Real.arctan2 (v 1) (v 0)) := by
  rw [polarAngle_def]
  split_ifs
  · rfl
  · exact Real.cos_add_two_pi _

/-- Sine of `polarAngle v` equals sine of `Real.arctan2 (v 1) (v 0)`. -/
theorem sin_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (polarAngle v) = Real.sin (Real.arctan2 (v 1) (v 0)) := by
  rw [polarAngle_def]
  split_ifs
  · rfl
  · exact Real.sin_add_two_pi _

/-- Unit direction vector at `polarAngle v` coincides with that at `Real.arctan2 (v 1) (v 0)`. -/
theorem unitDir_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.unitDir (polarAngle v) =
      EuclideanGeometry.unitDir (Real.arctan2 (v 1) (v 0)) := by
  rw [polarAngle_def]
  split_ifs
  · rfl
  · exact EuclideanGeometry.unitDir_add_two_pi _

private lemma norm_eq_sqrt_sq_add_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Radial--cosine recovery `‖v‖ * cos (polarAngle v) = v 0`. -/
theorem norm_mul_cos_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ * Real.cos (polarAngle v) = v 0 := by
  rw [cos_polarAngle, norm_eq_sqrt_sq_add_sq, Real.norm_mul_cos_arctan2]

/-- Radial--sine recovery `‖v‖ * sin (polarAngle v) = v 1`. -/
theorem norm_mul_sin_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ * Real.sin (polarAngle v) = v 1 := by
  rw [sin_polarAngle, norm_eq_sqrt_sq_add_sq, Real.norm_mul_sin_arctan2]

/-- Polar decomposition `v = ‖v‖ • unitDir (polarAngle v)` in `ℝ²`. -/
theorem norm_smul_unitDir_polarAngle (v : EuclideanSpace ℝ (Fin 2)) :
    v = ‖v‖ • EuclideanGeometry.unitDir (polarAngle v) := by
  ext i
  fin_cases i
  · simp [norm_mul_cos_polarAngle]
  · simp [norm_mul_sin_polarAngle]

/-- Unit normalization `‖v‖⁻¹ • v = unitDir (polarAngle v)` for nonzero `v`. -/
theorem div_norm_eq_unitDir_polarAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v = EuclideanGeometry.unitDir (polarAngle v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  calc
    ‖v‖⁻¹ • v = ‖v‖⁻¹ • (‖v‖ • EuclideanGeometry.unitDir (polarAngle v)) :=
      congrArg (‖v‖⁻¹ • ·) (norm_smul_unitDir_polarAngle v)
    _ = EuclideanGeometry.unitDir (polarAngle v) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Coordinatewise cosine identity `v 0 / ‖v‖ = cos (polarAngle v)` for `v ≠ 0`. -/
theorem coord_div_norm_eq_cos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    v 0 / ‖v‖ = Real.cos (polarAngle v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [← norm_mul_cos_polarAngle v, mul_div_cancel_left₀ _ hn]

/-- Coordinatewise sine identity `v 1 / ‖v‖ = sin (polarAngle v)` for `v ≠ 0`. -/
theorem coord_div_norm_eq_sin {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    v 1 / ‖v‖ = Real.sin (polarAngle v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [← norm_mul_sin_polarAngle v, mul_div_cancel_left₀ _ hn]

/-- Borel measurability of `polarAngle`. -/
theorem measurable_polarAngle : Measurable polarAngle := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
      (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have hat : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan2 (v 1) (v 0) := by
    simp_rw [Real.arctan2_def]
    exact Complex.measurable_arg.comp hc.measurable
  have hset : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ Real.arctan2 (v 1) (v 0)} :=
    hat measurableSet_Ici
  exact Measurable.ite hset hat (hat.add_const (2 * Real.pi))

section ProcessPolarAPI

variable {Ω : Type*}

/-- Definitional unfolding of `bmPolarAngle`. -/
theorem bmPolarAngle_def (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    bmPolarAngle R t = fun ω ↦ polarAngle (R t ω) := by rfl

@[simp]
theorem bmPolarAngle_apply (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    bmPolarAngle R t ω = polarAngle (R t ω) := by rfl

/-- Definitional unfolding of `incrementPolarAngle`. -/
theorem incrementPolarAngle_def (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) :
    incrementPolarAngle R δ t = fun ω ↦ polarAngle (bmIncrement R δ t ω) := by rfl

@[simp]
theorem incrementPolarAngle_apply (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (δ t : ℝ≥0) (ω : Ω) :
    incrementPolarAngle R δ t ω = polarAngle (bmIncrement R δ t ω) := by rfl

/-- Definitional unfolding of `unitIncrementPolarAngle`. -/
theorem unitIncrementPolarAngle_def (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    unitIncrementPolarAngle R t = fun ω ↦ polarAngle (unitIncrement R t ω) := by rfl

@[simp]
theorem unitIncrementPolarAngle_apply (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    unitIncrementPolarAngle R t ω = polarAngle (unitIncrement R t ω) := by rfl

/-- Relation between `unitIncrementPolarAngle` and `incrementPolarAngle` at lag `δ = 1`. -/
theorem unitIncrementPolarAngle_eq_incrementPolarAngle
    (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    unitIncrementPolarAngle R t ω = incrementPolarAngle R 1 t ω := by rfl

/-- Polar decomposition of `R t ω` via `bmPolarAngle` (eq. before (9)). -/
theorem bm_eq_norm_smul_unitDir (R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    R t ω = ‖R t ω‖ • EuclideanGeometry.unitDir (bmPolarAngle R t ω) :=
  norm_smul_unitDir_polarAngle (R t ω)

/-- Normalized vector `R(t) / ‖R(t)‖ = (cos α_t, sin α_t)ᵀ` when `R t ω ≠ 0`
(Section 3.1, line 265). -/
theorem bm_div_norm_eq_unitDir {R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {t : ℝ≥0} {ω : Ω}
    (hR : R t ω ≠ 0) :
    WithLp.toLp 2 (fun i : Fin 2 ↦ R t ω i / ‖R t ω‖) =
      EuclideanGeometry.unitDir (bmPolarAngle R t ω) := by
  ext i
  fin_cases i
  · simp [coord_div_norm_eq_cos hR]
  · simp [coord_div_norm_eq_sin hR]

end ProcessPolarAPI

end PolarAngleGeometry

/-! ### 3. Polar Angle Density Formulas and Basic Properties (eqs. (9)–(11)) -/

section PolarDensities

/-- Definitional unfolding of `polarAngleMatrixDensity`. -/
theorem polarAngleMatrixDensity_def (D₁ D₂ ρ t θ : ℝ) :
    polarAngleMatrixDensity D₁ D₂ ρ t θ =
      1 / (2 * Real.pi * Real.sqrt (timeCovMatrix D₁ D₂ ρ t).det *
        ⟪EuclideanGeometry.unitDir θ,
          (timeCovMatrix D₁ D₂ ρ t)⁻¹.toEuclideanLin (EuclideanGeometry.unitDir θ)⟫_ℝ) := by rfl

/-- Definitional unfolding of `polarAngleExplicit`. -/
theorem polarAngleExplicit_def (D₁ D₂ ρ θ : ℝ) :
    polarAngleExplicit D₁ D₂ ρ θ =
      Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) /
        (Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) +
          Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
          2 * ρ * Real.sin θ * Real.cos θ) := by rfl

/-- Definitional unfolding of `polarAnglePDF`. -/
theorem polarAnglePDF_def (D₁ D₂ ρ : ℝ) :
    polarAnglePDF D₁ D₂ ρ =
      fun θ ↦ if θ ∈ Set.Ioo 0 (2 * Real.pi) then polarAngleExplicit D₁ D₂ ρ θ else 0 := by rfl

@[simp]
theorem polarAnglePDF_of_mem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    polarAnglePDF D₁ D₂ ρ θ = polarAngleExplicit D₁ D₂ ρ θ := by
  exact ite_eq_left_iff.mpr fun h ↦ (h hθ).elim

@[simp]
theorem polarAnglePDF_of_notMem {D₁ D₂ ρ θ : ℝ} (hθ : θ ∉ Set.Ioo 0 (2 * Real.pi)) :
    polarAnglePDF D₁ D₂ ρ θ = 0 := by
  exact ite_eq_right_iff.mpr fun h ↦ (hθ h).elim

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

private lemma sqrt_div_eq_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) = a / Real.sqrt (a * b) := by
  have hsq12 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_div ha.le, hsq12, div_eq_div_iff hsqb.ne' (mul_ne_zero hsqa.ne' hsqb.ne'),
    mul_left_comm, ← mul_assoc, Real.mul_self_sqrt ha.le, mul_comm]

private lemma polarAngleDenom_ge {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    (1 - |ρ|) * min D₁ D₂ / Real.sqrt (D₁ * D₂) ≤
      Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) + Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
        2 * ρ * Real.sin θ * Real.cos θ := by
  have hsq12 : Real.sqrt (D₁ * D₂) = Real.sqrt D₁ * Real.sqrt D₂ := Real.sqrt_mul hD₁.le D₂
  have hsq12_pos : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
  have h1 : Real.sqrt (D₂ / D₁) = D₂ / Real.sqrt (D₁ * D₂) := by
    rw [sqrt_div_eq_div_sqrt_mul hD₂ hD₁, mul_comm D₂ D₁]
  have h2 : Real.sqrt (D₁ / D₂) = D₁ / Real.sqrt (D₁ * D₂) :=
    sqrt_div_eq_div_sqrt_mul hD₁ hD₂
  rw [h1, h2]
  have hnum : (1 - |ρ|) * min D₁ D₂ ≤
      D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2 -
        2 * ρ * Real.sqrt (D₁ * D₂) * Real.sin θ * Real.cos θ := by
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hmin1 : min D₁ D₂ ≤ D₁ := min_le_left D₁ D₂
    have hmin2 : min D₁ D₂ ≤ D₂ := min_le_right D₁ D₂
    have habs_le : 1 - |ρ| > 0 := sub_pos.mpr (abs_lt.mpr ⟨hρ.1, hρ.2⟩)
    have hlow : (1 - |ρ|) * min D₁ D₂ ≤
        (1 - |ρ|) * (D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ habs_le.le
      calc
        min D₁ D₂ = min D₁ D₂ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [htrig, mul_one]
        _ = min D₁ D₂ * Real.cos θ ^ 2 + min D₁ D₂ * Real.sin θ ^ 2 := by ring
        _ ≤ D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2 := by
          gcongr
    have hcross : 0 ≤ |ρ| * (D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2) -
        2 * ρ * Real.sqrt (D₁ * D₂) * Real.sin θ * Real.cos θ := by
      by_cases hρ0 : 0 ≤ ρ
      · rw [abs_of_nonneg hρ0]
        have hsq : 0 ≤ ρ * (Real.sqrt D₂ * Real.cos θ - Real.sqrt D₁ * Real.sin θ) ^ 2 :=
          mul_nonneg hρ0 (sq_nonneg _)
        have hid : ρ * (Real.sqrt D₂ * Real.cos θ - Real.sqrt D₁ * Real.sin θ) ^ 2 =
            ρ * (D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2) -
              2 * ρ * Real.sqrt (D₁ * D₂) * Real.sin θ * Real.cos θ := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hD₂.le, Real.sq_sqrt hD₁.le, hsq12]
          ring
        linarith
      · have hρneg : ρ < 0 := not_le.mp hρ0
        rw [abs_of_neg hρneg]
        have hsq : 0 ≤ (-ρ) * (Real.sqrt D₂ * Real.cos θ + Real.sqrt D₁ * Real.sin θ) ^ 2 :=
          mul_nonneg (neg_nonneg.mpr hρneg.le) (sq_nonneg _)
        have hid : (-ρ) * (Real.sqrt D₂ * Real.cos θ + Real.sqrt D₁ * Real.sin θ) ^ 2 =
            (-ρ) * (D₂ * Real.cos θ ^ 2 + D₁ * Real.sin θ ^ 2) -
              2 * ρ * Real.sqrt (D₁ * D₂) * Real.sin θ * Real.cos θ := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hD₂.le, Real.sq_sqrt hD₁.le, hsq12]
          ring
        linarith
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hsq12_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hsq12_pos.ne']

private lemma polarAngleDenom_pos {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    0 < Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) + Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
      2 * ρ * Real.sin θ * Real.cos θ := by
  have hlb : 0 < (1 - |ρ|) * min D₁ D₂ / Real.sqrt (D₁ * D₂) := by
    have h1 : 0 < 1 - |ρ| := sub_pos.mpr (abs_lt.mpr ⟨hρ.1, hρ.2⟩)
    have h2 : 0 < min D₁ D₂ := lt_min hD₁ hD₂
    have h3 : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
    positivity
  exact lt_of_lt_of_le hlb (polarAngleDenom_ge hD₁ hD₂ hρ θ)

private lemma inner_unitDir_inv_timeCovMatrix {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) (θ : ℝ) :
    ⟪EuclideanGeometry.unitDir θ,
      (timeCovMatrix D₁ D₂ ρ t)⁻¹.toEuclideanLin (EuclideanGeometry.unitDir θ)⟫_ℝ =
      (Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) + Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
        2 * ρ * Real.sin θ * Real.cos θ) /
        (2 * t * Real.sqrt (D₁ * D₂) * (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have h1 : Real.sqrt (D₂ / D₁) = D₂ / Real.sqrt (D₁ * D₂) := by
    rw [sqrt_div_eq_div_sqrt_mul hD₂ hD₁, mul_comm D₂ D₁]
  have h2 : Real.sqrt (D₁ / D₂) = D₁ / Real.sqrt (D₁ * D₂) :=
    sqrt_div_eq_div_sqrt_mul hD₁ hD₂
  rw [timeCovMatrix_inv_eq hD₁ hD₂ hρ ht, EuclideanSpace.inner_eq_star_dotProduct,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (t⁻¹ • invCovMatrix D₁ D₂ ρ))
      (EuclideanGeometry.unitDir θ)).ofLp ⬝ᵥ star (EuclideanGeometry.unitDir θ).ofLp = _
  rw [Matrix.ofLp_toEuclideanCLM, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
    invCovMatrix_zero_zero, invCovMatrix_zero_one, invCovMatrix_one_zero, invCovMatrix_one_one]
  rw [h1, h2]
  have hsq12_pos : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
  have hsq_sq : Real.sqrt (D₁ * D₂) ^ 2 = D₁ * D₂ := Real.sq_sqrt (mul_nonneg hD₁.le hD₂.le)
  field_simp [hD₁.ne', hD₂.ne', h1ρ.ne', ht.ne', hsq12_pos.ne']
  rw [mul_comm D₂ D₁, hsq_sq]
  ring

private lemma sqrt_det_timeCovMatrix {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    Real.sqrt (timeCovMatrix D₁ D₂ ρ t).det =
      2 * t * Real.sqrt (D₁ * D₂) * Real.sqrt (1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  rw [det_timeCovMatrix hD₁.le hD₂.le]
  have hrew : 4 * t ^ 2 * D₁ * D₂ * (1 - ρ ^ 2) =
      (2 * t) ^ 2 * ((D₁ * D₂) * (1 - ρ ^ 2)) := by ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
    Real.sqrt_mul (mul_nonneg hD₁.le hD₂.le), mul_assoc]
  ring

/-- Positivity of the quadratic form `u(θ)ᵀ Σ(t)⁻¹ u(θ)` for `D₁, D₂, t > 0` and `ρ ∈ (-1, 1)`. -/
private lemma inner_unitDir_inv_timeCovMatrix_pos {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) (θ : ℝ) :
    0 < ⟪EuclideanGeometry.unitDir θ,
      (timeCovMatrix D₁ D₂ ρ t)⁻¹.toEuclideanLin (EuclideanGeometry.unitDir θ)⟫_ℝ := by
  rw [inner_unitDir_inv_timeCovMatrix hD₁ hD₂ hρ ht θ]
  have hnum := polarAngleDenom_pos hD₁ hD₂ hρ θ
  have h1ρ := one_sub_sq_pos hρ
  have hsq : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
  positivity

/-- Equivalence between the matrix density (eq. (9)) and explicit time-independent density
(eq. (10)) for `0 < D₁`, `0 < D₂`, `ρ ∈ (-1, 1)`, and `0 < t`. -/
theorem polarAngleMatrixDensity_eq_polarAngleExplicit {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) (θ : ℝ) :
    polarAngleMatrixDensity D₁ D₂ ρ t θ = polarAngleExplicit D₁ D₂ ρ θ := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsq1ρ : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
  have hsq12 : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)
  have hdenom : 0 < Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) +
      Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) - 2 * ρ * Real.sin θ * Real.cos θ :=
    polarAngleDenom_pos hD₁ hD₂ hρ θ
  rw [polarAngleMatrixDensity_def, polarAngleExplicit_def,
    sqrt_det_timeCovMatrix hD₁ hD₂ hρ ht, inner_unitDir_inv_timeCovMatrix hD₁ hD₂ hρ ht θ]
  have hsq_eq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  field_simp [ht.ne', hsq12.ne', h1ρ.ne', hsq1ρ.ne', hdenom.ne', Real.pi_pos.ne']
  rw [hsq_eq]

/-- Equal-diffusivity specialization `D₁ = D₂ = D > 0` (eq. (11)):
`p_α(θ) = √(1 - ρ²) / (2π (1 - ρ sin(2θ)))`. -/
theorem polarAngleExplicit_eq_self {D : ℝ} (hD : 0 < D) (ρ θ : ℝ) :
    polarAngleExplicit D D ρ θ =
      Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) / (1 - ρ * Real.sin (2 * θ)) := by
  rw [polarAngleExplicit_def, div_self hD.ne', Real.sqrt_one, mul_one, mul_one]
  congr 1
  calc
    Real.cos θ ^ 2 + Real.sin θ ^ 2 - 2 * ρ * Real.sin θ * Real.cos θ
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) - ρ * (2 * Real.sin θ * Real.cos θ) := by ring
    _ = 1 - ρ * Real.sin (2 * θ) := by
      rw [Real.cos_sq_add_sin_sq θ, Real.sin_two_mul θ]

/-- Equal-diffusivity specialization for `polarAnglePDF` on `(0, 2π)`. -/
theorem polarAnglePDF_eq_self_of_mem {D : ℝ} (hD : 0 < D) (ρ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    polarAnglePDF D D ρ θ =
      Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) / (1 - ρ * Real.sin (2 * θ)) := by
  rw [polarAnglePDF_of_mem hθ, polarAngleExplicit_eq_self hD]

/-- Strict positivity of `polarAngleExplicit` on `ℝ`. -/
theorem polarAngleExplicit_pos {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 < polarAngleExplicit D₁ D₂ ρ θ := by
  rw [polarAngleExplicit_def]
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hden := polarAngleDenom_pos hD₁ hD₂ hρ θ
  positivity

/-- Nonnegativity of `polarAngleExplicit`. -/
theorem polarAngleExplicit_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ polarAngleExplicit D₁ D₂ ρ θ :=
  (polarAngleExplicit_pos hD₁ hD₂ hρ θ).le

/-- Nonnegativity of `polarAnglePDF`. -/
theorem polarAnglePDF_nonneg {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) : 0 ≤ polarAnglePDF D₁ D₂ ρ θ := by
  by_cases hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)
  · rw [polarAnglePDF_of_mem hθ]
    exact polarAngleExplicit_nonneg hD₁ hD₂ hρ θ
  · rw [polarAnglePDF_of_notMem hθ]

/-- Strict positivity of `polarAnglePDF` on `(0, 2π)`. -/
theorem polarAnglePDF_pos_of_mem {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < polarAnglePDF D₁ D₂ ρ θ := by
  rw [polarAnglePDF_of_mem hθ]
  exact polarAngleExplicit_pos hD₁ hD₂ hρ θ

/-- Continuity of `polarAngleExplicit D₁ D₂ ρ` on `ℝ`. -/
theorem continuous_polarAngleExplicit {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Continuous (polarAngleExplicit D₁ D₂ ρ) := by
  change Continuous fun θ ↦
    Real.sqrt (1 - ρ ^ 2) / (2 * Real.pi) /
      (Real.cos θ ^ 2 * Real.sqrt (D₂ / D₁) + Real.sin θ ^ 2 * Real.sqrt (D₁ / D₂) -
        2 * ρ * Real.sin θ * Real.cos θ)
  refine continuous_const.div ?_ fun θ ↦ (polarAngleDenom_pos hD₁ hD₂ hρ θ).ne'
  fun_prop

/-- Borel measurability of `polarAngleExplicit`. -/
theorem measurable_polarAngleExplicit {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Measurable (polarAngleExplicit D₁ D₂ ρ) :=
  (continuous_polarAngleExplicit hD₁ hD₂ hρ).measurable

/-- Borel measurability of `polarAnglePDF`. -/
theorem measurable_polarAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Measurable (polarAnglePDF D₁ D₂ ρ) := by
  change Measurable fun θ ↦
    if θ ∈ Set.Ioo 0 (2 * Real.pi) then polarAngleExplicit D₁ D₂ ρ θ else 0
  exact Measurable.ite measurableSet_Ioo (measurable_polarAngleExplicit hD₁ hD₂ hρ) measurable_const

/-- `π`-periodicity of `polarAngleExplicit`: `p_α(θ + π) = p_α(θ)`. -/
theorem polarAngleExplicit_add_pi (D₁ D₂ ρ θ : ℝ) :
    polarAngleExplicit D₁ D₂ ρ (θ + Real.pi) = polarAngleExplicit D₁ D₂ ρ θ := by
  simp only [polarAngleExplicit_def, Real.cos_add_pi, Real.sin_add_pi, neg_sq, mul_neg, neg_mul,
    neg_neg]

/-- `polarAngleExplicit D₁ D₂ ρ` is `π`-periodic. -/
theorem polarAngleExplicit_periodic (D₁ D₂ ρ : ℝ) :
    Function.Periodic (polarAngleExplicit D₁ D₂ ρ) Real.pi :=
  polarAngleExplicit_add_pi D₁ D₂ ρ

/-- `2π`-periodicity of `polarAngleExplicit`: `p_α(θ + 2π) = p_α(θ)`. -/
theorem polarAngleExplicit_add_two_pi (D₁ D₂ ρ θ : ℝ) :
    polarAngleExplicit D₁ D₂ ρ (θ + 2 * Real.pi) = polarAngleExplicit D₁ D₂ ρ θ := by
  rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring,
    polarAngleExplicit_add_pi, polarAngleExplicit_add_pi]

/-- `polarAngleExplicit D₁ D₂ ρ (θ - 2π) = p_α(θ)`. -/
theorem polarAngleExplicit_sub_two_pi (D₁ D₂ ρ θ : ℝ) :
    polarAngleExplicit D₁ D₂ ρ (θ - 2 * Real.pi) = polarAngleExplicit D₁ D₂ ρ θ := by
  have h := polarAngleExplicit_add_two_pi D₁ D₂ ρ (θ - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

end PolarDensities

/-! ### 4. Polar Integration, Law of Polar Angle, and Normalization -/

section PolarIntegration

private lemma setIntegral_Ioi_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r ^ 2)) (Set.Ioi 0) volume ∧
      ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-a * r ^ 2) = (2 * a)⁻¹ := by
  let g : ℝ → ℝ := fun r ↦ -(2 * a)⁻¹ * Real.exp (-a * r ^ 2)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (r * Real.exp (-a * r ^ 2)) r := by
    intro r _
    have hpow : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-a * (2 * r)) r :=
      ((hasDerivAt_pow 2 r).const_mul (-a)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
        (Real.exp (-a * r ^ 2) * (-a * (2 * r))) r := hpow.exp
    refine (hexp.const_mul (-(2 * a)⁻¹)).congr_deriv ?_
    field_simp [ha.ne']
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * Real.exp (-a * r ^ 2) := fun r hr ↦
    mul_nonneg hr.out.le (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hneg : Tendsto (fun r : ℝ ↦ -a * r ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-a * r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [g] using hexp.const_mul (-(2 * a)⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  simp [g]

private lemma setLIntegral_Ioi_ofReal_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-a * r ^ 2)) ∂volume =
      ENNReal.ofReal (2 * a)⁻¹ := by
  rcases setIntegral_Ioi_mul_exp_neg_mul_sq ha with ⟨hint, heq⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun r : ℝ ↦ r * Real.exp (-a * r ^ 2) := by
    change ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ r * Real.exp (-a * r ^ 2)
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun r hr ↦ mul_nonneg hr.out.le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heq]

private lemma multivariateGaussianPDF_smul_unitDir {D₁ D₂ ρ t r ψ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    TauCeti.Probability.multivariateGaussianPDF 0 (timeCovMatrix D₁ D₂ ρ t)
        (r • EuclideanGeometry.unitDir ψ) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (Real.sqrt (timeCovMatrix D₁ D₂ ρ t).det)⁻¹ *
        Real.exp (-((⟪EuclideanGeometry.unitDir ψ,
          (timeCovMatrix D₁ D₂ ρ t)⁻¹.toEuclideanLin (EuclideanGeometry.unitDir ψ)⟫_ℝ / 2) *
          r ^ 2))) := by
  have hdet : 0 < (timeCovMatrix D₁ D₂ ρ t).det := det_timeCovMatrix_pos hD₁ hD₂ hρ ht
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]
  have hp1 : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hp2 : (timeCovMatrix D₁ D₂ ρ t).det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (timeCovMatrix D₁ D₂ ρ t).det)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hdet.le,
      ← Real.sqrt_eq_rpow]
  rw [hp1, hp2]
  congr 2
  ring_nf

/-- Pushforward of `multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)` under `polarAngle` equals
the measure with density `polarAnglePDF D₁ D₂ ρ`. -/
theorem map_polarAngle_multivariateGaussian {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    Measure.map polarAngle (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ)) := by
  classical
  let S := timeCovMatrix D₁ D₂ ρ t
  have hS_pd : S.PosDef := posDef_timeCovMatrix hD₁ hD₂ hρ ht
  have hS_det : 0 < S.det := det_timeCovMatrix_pos hD₁ hD₂ hρ ht
  have hmeas_dens : Measurable fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
    ENNReal.measurable_ofReal.comp (measurable_polarAnglePDF hD₁ hD₂ hρ)
  ext s hs
  rw [Measure.map_apply measurable_polarAngle hs,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd 0,
    withDensity_apply _ (hs.preimage measurable_polarAngle),
    ← lintegral_indicator (hs.preimage measurable_polarAngle),
    withDensity_apply _ hs]
  have he : MeasurePreserving EuclideanGeometry.planarMeasurableEquiv volume volume := by
    simpa only [← Measure.volume_eq_prod] using
      EuclideanGeometry.volume_preserving_planarMeasurableEquiv
  rw [← he.symm.lintegral_comp_emb EuclideanGeometry.planarMeasurableEquiv.symm.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm]
  have hsymm_eq : ∀ r ψ : ℝ,
      EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm (r, ψ)) =
        r • EuclideanGeometry.unitDir ψ := fun r ψ ↦ by
    ext i
    fin_cases i <;>
      simp [polarCoord_symm_apply, EuclideanGeometry.unitDir_apply_zero,
        EuclideanGeometry.unitDir_apply_one]
  let q : ℝ → ℝ := fun ψ ↦
    ⟪EuclideanGeometry.unitDir ψ, S⁻¹.toEuclideanLin (EuclideanGeometry.unitDir ψ)⟫_ℝ
  let c : ℝ := (2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹
  let θmap : ℝ → ℝ := fun ψ ↦ if 0 ≤ ψ then ψ else ψ + 2 * Real.pi
  have hθ_meas : Measurable θmap :=
    Measurable.ite measurableSet_Ici measurable_id (measurable_id.add_const (2 * Real.pi))
  have htarget_eq : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext ⟨r, ψ⟩
    simp [polarCoord]
  have hq_cont : Continuous q := by
    have hud : Continuous fun ψ : ℝ ↦ EuclideanGeometry.unitDir ψ :=
      EuclideanGeometry.continuous_planarPoint.comp (Real.continuous_cos.prodMk Real.continuous_sin)
    exact Continuous.inner hud (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hud)
  have hc_pos : 0 < c := by positivity
  have hintegrand : Set.EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (polarAngle ⁻¹' s).indicator (TauCeti.Probability.multivariateGaussianPDF 0 S)
          (EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm p)))
      (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (θmap p.2) *
        (ENNReal.ofReal c * ENNReal.ofReal (p.1 * Real.exp (-(q p.2 / 2) * p.1 ^ 2))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, ψ⟩ ⟨hr : 0 < r, hψ : ψ ∈ Set.Ioo (-Real.pi) Real.pi⟩
    have hpt : EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm (r, ψ)) =
        r • EuclideanGeometry.unitDir ψ := hsymm_eq r ψ
    have hat : Real.arctan2 ((r • EuclideanGeometry.unitDir ψ) 1)
        ((r • EuclideanGeometry.unitDir ψ) 0) = ψ := by
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one,
        EuclideanGeometry.unitDir_apply_zero]
      exact Real.arctan2_mul_sin_cos hr (Set.Ioo_subset_Ioc_self hψ)
    have hpol : polarAngle (r • EuclideanGeometry.unitDir ψ) = θmap ψ := by
      rw [polarAngle_def, hat]
    have hpdf := multivariateGaussianPDF_smul_unitDir hD₁ hD₂ hρ ht (r := r) (ψ := ψ)
    have hr_nn : 0 ≤ r := hr.le
    have hmul_c : ENNReal.ofReal r *
        ENNReal.ofReal (c * Real.exp (-(q ψ / 2) * r ^ 2)) =
        ENNReal.ofReal c * ENNReal.ofReal (r * Real.exp (-(q ψ / 2) * r ^ 2)) := by
      rw [← ENNReal.ofReal_mul hr_nn, ← ENNReal.ofReal_mul hc_pos.le]
      congr 1
      ring
    dsimp only
    rw [hpt, smul_eq_mul]
    by_cases hmem : θmap ψ ∈ s
    · have hpre : r • EuclideanGeometry.unitDir ψ ∈ polarAngle ⁻¹' s := by
        simpa [Set.mem_preimage, hpol] using hmem
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem, Pi.one_apply, one_mul, hpdf]
      simpa [c, q] using hmul_c
    · have hpre : r • EuclideanGeometry.unitDir ψ ∉ polarAngle ⁻¹' s := by
        simpa [Set.mem_preimage, hpol] using hmem
      rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem, mul_zero, zero_mul]
  rw [htarget_eq, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hintegrand]
  have hF_meas : Measurable fun p : ℝ × ℝ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) (θmap p.2) *
        (ENNReal.ofReal c * ENNReal.ofReal (p.1 * Real.exp (-(q p.2 / 2) * p.1 ^ 2))) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (θmap p.2) :=
      (measurable_const.indicator hs).comp (hθ_meas.comp measurable_snd)
    have h2 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 * Real.exp (-(q p.2 / 2) * p.1 ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_fst.mul
        (Real.continuous_exp.measurable.comp
          (((hq_cont.measurable.comp measurable_snd).div_const 2).neg.mul
            (measurable_fst.pow_const 2)))
    exact h1.mul (measurable_const.mul h2)
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hF_meas.aemeasurable]
  have hinner : Set.EqOn
      (fun ψ : ℝ ↦ ∫⁻ r in Set.Ioi (0 : ℝ), s.indicator (1 : ℝ → ℝ≥0∞) (θmap ψ) *
        (ENNReal.ofReal c * ENNReal.ofReal (r * Real.exp (-(q ψ / 2) * r ^ 2))) ∂volume)
      (fun ψ : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (θmap ψ) *
        ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ ψ))
      (Set.Ioo (-Real.pi) Real.pi) := by
    intro ψ _
    dsimp only
    have hq_pos : 0 < q ψ := inner_unitDir_inv_timeCovMatrix_pos hD₁ hD₂ hρ ht ψ
    have ha_pos : 0 < q ψ / 2 := half_pos hq_pos
    have hr_meas : Measurable fun r : ℝ ↦
        ENNReal.ofReal (r * Real.exp (-(q ψ / 2) * r ^ 2)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_const_mul _ (hr_meas.const_mul _),
      lintegral_const_mul _ hr_meas,
      setLIntegral_Ioi_ofReal_mul_exp_neg_mul_sq ha_pos,
      ← ENNReal.ofReal_mul hc_pos.le,
      ← polarAngleMatrixDensity_eq_polarAngleExplicit hD₁ hD₂ hρ ht ψ,
      polarAngleMatrixDensity_def]
    congr 2
    have h2 : 2 * (q ψ / 2) = q ψ := by ring
    rw [h2]
    simp only [c, S, q]
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hsplit_domain : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi := by
    have hdiff : Set.Ioo (-Real.pi) Real.pi \ {0} =
        Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, h2.trans Real.pi_pos⟩, h2.ne⟩
        · exact ⟨⟨(neg_lt_zero.mpr Real.pi_pos).trans h1, h2⟩, h1.ne'⟩
    rw [← hdiff]
    exact (sdiff_null_ae_eq_self Real.volume_singleton).symm
  have hdisj1 : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ lt_asymm hx1.2 hx2.1
  rw [setLIntegral_congr hsplit_domain,
    lintegral_union measurableSet_Ioo hdisj1]
  have hneg_branch :
      (∫⁻ ψ in Set.Ioo (-Real.pi) 0,
        s.indicator (1 : ℝ → ℝ≥0∞) (θmap ψ) *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ ψ) ∂volume) =
      ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi),
        s.indicator (1 : ℝ → ℝ≥0∞) θ *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ θ) ∂volume := by
    have hcongr_neg : Set.EqOn
        (fun ψ : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (θmap ψ) *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ ψ))
        (fun ψ : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (ψ + 2 * Real.pi) *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ (ψ + 2 * Real.pi)))
        (Set.Ioo (-Real.pi) 0) := by
      intro ψ hψ
      have hnot : ¬ (0 ≤ ψ) := not_le.mpr hψ.2
      simp only [θmap, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, polarAngleExplicit_add_two_pi]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_neg]
    let g : ℝ → ℝ≥0∞ := fun θ ↦
      s.indicator (1 : ℝ → ℝ≥0∞) θ * ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ θ)
    have hg_meas : Measurable g :=
      (measurable_const.indicator hs).mul
        (ENNReal.measurable_ofReal.comp (measurable_polarAngleExplicit hD₁ hD₂ hρ))
    have hpre : (fun ψ : ℝ ↦ ψ + 2 * Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi) =
        Set.Ioo (-Real.pi) 0 := by
      ext ψ
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun ψ : ℝ ↦ ψ + 2 * Real.pi) volume volume :=
      measurePreserving_add_right volume (2 * Real.pi)
    have hpre_meas :
        MeasurableSet ((fun ψ : ℝ ↦ ψ + 2 * Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi)) :=
      measurableSet_Ioo.preimage (measurable_add_const _)
    have hind_comp :
        (((fun ψ : ℝ ↦ ψ + 2 * Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi)).indicator
          fun ψ ↦ g (ψ + 2 * Real.pi)) =
        fun ψ ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator g (ψ + 2 * Real.pi) := by rfl
    rw [← hpre, ← lintegral_indicator hpre_meas]
    change (∫⁻ a : ℝ,
        (((fun ψ : ℝ ↦ ψ + 2 * Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi)).indicator
          fun ψ ↦ g (ψ + 2 * Real.pi)) a ∂volume) = _
    rw [hind_comp, hmp.lintegral_comp (hg_meas.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo]
  have hpos_branch :
      (∫⁻ ψ in Set.Ioo 0 Real.pi,
        s.indicator (1 : ℝ → ℝ≥0∞) (θmap ψ) *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ ψ) ∂volume) =
      ∫⁻ θ in Set.Ioo 0 Real.pi,
        s.indicator (1 : ℝ → ℝ≥0∞) θ *
          ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ θ) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ ↦ ?_
    simp [θmap, hψ.1.le]
  rw [hneg_branch, hpos_branch]
  have hdisj2 : Disjoint (Set.Ioo Real.pi (2 * Real.pi)) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ lt_asymm hx1.1 hx2.2
  rw [← lintegral_union measurableSet_Ioo hdisj2]
  have hsplit_Ioo : Set.Ioo Real.pi (2 * Real.pi) ∪ Set.Ioo 0 Real.pi =ᵐ[volume]
      Set.Ioo 0 (2 * Real.pi) := by
    have hdiff : Set.Ioo 0 (2 * Real.pi) \ {Real.pi} =
        Set.Ioo Real.pi (2 * Real.pi) ∪ Set.Ioo 0 Real.pi := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hx | hx
        · exact Or.inr ⟨h1, hx⟩
        · exact Or.inl ⟨hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨Real.pi_pos.trans h1, h2⟩, h1.ne'⟩
        · exact ⟨⟨h1, h2.trans (by linarith [Real.pi_pos])⟩, h2.ne⟩
    rw [← hdiff]
    exact sdiff_null_ae_eq_self Real.volume_singleton
  rw [setLIntegral_congr hsplit_Ioo]
  have hind_Ioo :
      (∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
        s.indicator (1 : ℝ → ℝ≥0∞) θ * ENNReal.ofReal (polarAngleExplicit D₁ D₂ ρ θ) ∂volume) =
      ∫⁻ θ in s, ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hs]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo 0 (2 * Real.pi) <;> by_cases hsθ : θ ∈ s <;>
      simp [hθ, hsθ, polarAnglePDF_of_mem, polarAnglePDF_of_notMem]
  exact hind_Ioo

/-- For any centered 2D Gaussian vector `X` with covariance `timeCovMatrix D₁ D₂ ρ t`
(`0 < D₁`, `0 < D₂`, `ρ ∈ (-1, 1)`, `0 < t`), `polarAngle ∘ X` has density `polarAnglePDF`. -/
theorem hasLaw_polarAngle {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t)
    (hX : HasLaw X (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)) P) :
    HasLaw (fun ω ↦ polarAngle (X ω))
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P where
  aemeasurable := measurable_polarAngle.comp_aemeasurable hX.aemeasurable
  map_eq := by
    have hcomp : (fun ω ↦ polarAngle (X ω)) = polarAngle ∘ X := rfl
    rw [hcomp, ← measurable_polarAngle.aemeasurable.map_map_of_aemeasurable hX.aemeasurable,
      hX.map_eq, map_polarAngle_multivariateGaussian hD₁ hD₂ hρ ht]

/-- `polarAngle ∘ X` has a probability density function with respect to Lebesgue measure on `ℝ`. -/
theorem hasPDF_polarAngle {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t)
    (hX : HasLaw X (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)) P) :
    HasPDF (fun ω ↦ polarAngle (X ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_polarAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_polarAngle hD₁ hD₂ hρ ht hX)

/-- Almost-everywhere identification of the Lebesgue PDF of `polarAngle ∘ X` with
`ENNReal.ofReal ∘ polarAnglePDF`. -/
theorem pdf_polarAngle_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {D₁ D₂ ρ t : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t)
    (hX : HasLaw X (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ t)) P) :
    pdf (fun ω ↦ polarAngle (X ω)) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_polarAnglePDF hD₁ hD₂ hρ)).aemeasurable
    (hasLaw_polarAngle hD₁ hD₂ hρ ht hX)

/-- Normalization of the extended-real polar angle density: `∫⁻ θ, ENNReal.ofReal (p_α(θ)) = 1`. -/
theorem lintegral_polarAnglePDF_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) ∂volume = 1 := by
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ polarAngle x)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ)))
      (multivariateGaussian 0 (timeCovMatrix D₁ D₂ ρ 1)) :=
    hasLaw_polarAngle hD₁ hD₂ hρ zero_lt_one HasLaw.id
  have hmeas : (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ)))
      Set.univ = 1 := by
    rw [← hlaw.map_eq, Measure.map_apply measurable_polarAngle MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  simpa [withDensity_apply _ MeasurableSet.univ] using hmeas

/-- Integrability of `polarAnglePDF D₁ D₂ ρ` on `ℝ`. -/
theorem integrable_polarAnglePDF {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (polarAnglePDF D₁ D₂ ρ) volume := by
  have hfin : IsFiniteMeasure
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_polarAnglePDF_eq_one hD₁ hD₂ hρ]
      exact ENNReal.one_lt_top⟩
  exact TauCeti.Probability.integrable_of_eq_withDensity rfl
    (measurable_polarAnglePDF hD₁ hD₂ hρ).aemeasurable
    (Filter.Eventually.of_forall (polarAnglePDF_nonneg hD₁ hD₂ hρ))

/-- Bochner normalization of `polarAnglePDF` on `ℝ`: `∫ θ, polarAnglePDF D₁ D₂ ρ θ = 1`. -/
theorem integral_polarAnglePDF_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ : ℝ, polarAnglePDF D₁ D₂ ρ θ ∂volume = 1 := by
  have hof : ENNReal.ofReal (∫ θ : ℝ, polarAnglePDF D₁ D₂ ρ θ ∂volume) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_polarAnglePDF hD₁ hD₂ hρ)
        (Filter.Eventually.of_forall (polarAnglePDF_nonneg hD₁ hD₂ hρ)),
      lintegral_polarAnglePDF_eq_one hD₁ hD₂ hρ]
  have hnn : 0 ≤ ∫ θ : ℝ, polarAnglePDF D₁ D₂ ρ θ ∂volume :=
    integral_nonneg (polarAnglePDF_nonneg hD₁ hD₂ hρ)
  have h1 := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal hnn] using h1

/-- Normalization of `polarAngleExplicit` on `(0, 2π)`:
`∫ θ in Set.Ioo 0 (2 * π), polarAngleExplicit D₁ D₂ ρ θ = 1`. -/
theorem setIntegral_polarAngleExplicit_Ioo_eq_one {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ θ in Set.Ioo 0 (2 * Real.pi), polarAngleExplicit D₁ D₂ ρ θ ∂volume = 1 := by
  have hind : (Set.Ioo 0 (2 * Real.pi)).indicator (polarAngleExplicit D₁ D₂ ρ) =
      polarAnglePDF D₁ D₂ ρ := by
    ext θ
    by_cases hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)
    · simp [hθ, polarAnglePDF_of_mem]
    · simp [hθ, polarAnglePDF_of_notMem]
  rw [← integral_indicator measurableSet_Ioo, hind]
  exact integral_polarAnglePDF_eq_one hD₁ hD₂ hρ

end PolarIntegration

/-! ### 5. Polar Angle Laws and Independence for Correlated Brownian Motion -/

section CorrelatedBMPolarAngles

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}

/-- Law of the position polar angle `α_t = polarAngle (R(t))` at any time `t > 0` (eqs. (9)–(10)).
The distribution is independent of `t`. -/
theorem hasLaw_bmPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (bmPolarAngle (correlatedBM D₁ D₂ ρ W) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P := by
  change HasLaw (fun ω ↦ polarAngle (correlatedBM D₁ D₂ ρ W t ω)) _ P
  exact hasLaw_polarAngle hD₁ hD₂ hρ (show (0 : ℝ) < (t : ℝ) from ht)
    (hasLaw_correlatedBM hW hD₁ hD₂ hρ t)

/-- `bmPolarAngle (correlatedBM D₁ D₂ ρ W) t` has a Lebesgue PDF at `t > 0`. -/
theorem hasPDF_bmPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    HasPDF (bmPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume :=
  hasPDF_polarAngle hD₁ hD₂ hρ (show (0 : ℝ) < (t : ℝ) from ht)
    (hasLaw_correlatedBM hW hD₁ hD₂ hρ t)

/-- Almost-everywhere PDF equality for `bmPolarAngle (correlatedBM D₁ D₂ ρ W) t` at `t > 0`. -/
theorem pdf_bmPolarAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    pdf (bmPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
  pdf_polarAngle_eq hD₁ hD₂ hρ (show (0 : ℝ) < (t : ℝ) from ht)
    (hasLaw_correlatedBM hW hD₁ hD₂ hρ t)

/-- Law of the increment polar angle `α_t^δ = polarAngle (Δ^δ R(t))` for any `δ > 0` and
`t ≥ 0` (Section 3.1, line 291): independent of both `t` and lag `δ`. -/
theorem hasLaw_incrementPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    HasLaw (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P := by
  change HasLaw (fun ω ↦ polarAngle (bmIncrement (correlatedBM D₁ D₂ ρ W) δ t ω)) _ P
  exact hasLaw_polarAngle hD₁ hD₂ hρ (show (0 : ℝ) < (δ : ℝ) from hδ)
    (hasLaw_bmIncrement hW hD₁ hD₂ hρ t δ)

/-- `incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t` has a Lebesgue PDF for `δ > 0`. -/
theorem hasPDF_incrementPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    HasPDF (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t) P volume :=
  hasPDF_polarAngle hD₁ hD₂ hρ (show (0 : ℝ) < (δ : ℝ) from hδ)
    (hasLaw_bmIncrement hW hD₁ hD₂ hρ t δ)

/-- Almost-everywhere PDF equality for `incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t`. -/
theorem pdf_incrementPolarAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    pdf (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
  pdf_polarAngle_eq hD₁ hD₂ hρ (show (0 : ℝ) < (δ : ℝ) from hδ)
    (hasLaw_bmIncrement hW hD₁ hD₂ hρ t δ)

/-- Law of the unit-step increment polar angle `α_t^Δ` (`δ = 1`). -/
theorem hasLaw_unitIncrementPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasLaw (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t)
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ))) P :=
  hasLaw_incrementPolarAngle hW hD₁ hD₂ hρ t zero_lt_one

/-- `unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t` has a Lebesgue PDF. -/
theorem hasPDF_unitIncrementPolarAngle (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    HasPDF (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume :=
  hasPDF_incrementPolarAngle hW hD₁ hD₂ hρ t zero_lt_one

/-- Almost-everywhere PDF equality for `unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t`. -/
theorem pdf_unitIncrementPolarAngle_eq (hW : IsIndepPreBrownian W P) {D₁ D₂ ρ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    pdf (unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) t) P volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (polarAnglePDF D₁ D₂ ρ θ) :=
  pdf_incrementPolarAngle_eq hW hD₁ hD₂ hρ t zero_lt_one

/-- Disjoint-interval increment angles `α_t^δ` and `α_{t+h}^δ` (`δ ≤ h`) are independent
(Section 3.1, line 291). -/
theorem indepFun_incrementPolarAngle_of_le (hW : IsIndepPreBrownian W P) (D₁ D₂ ρ : ℝ)
    {t δ h : ℝ≥0} (hle : δ ≤ h) :
    IndepFun (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ t)
      (incrementPolarAngle (correlatedBM D₁ D₂ ρ W) δ (t + h)) P :=
  (indepFun_bmIncrement_of_le hW D₁ D₂ ρ hle).comp measurable_polarAngle measurable_polarAngle

private lemma iIndepFun_prod_of_indepFun_measurable {ι Ξ X' : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace X']
    {ξSeq : ι → Ω → Ξ} {ηSeq : ι → Ω → X'}
    (hξ_m : ∀ i, Measurable (ξSeq i)) (hη_m : ∀ i, Measurable (ηSeq i))
    (hξ : iIndepFun ξSeq P) (hη : iIndepFun ηSeq P)
    (hind : IndepFun (fun ω i ↦ ξSeq i ω) (fun ω i ↦ ηSeq i ω) P) :
    iIndepFun (fun i ω ↦ (ξSeq i ω, ηSeq i ω)) P := by
  classical
  let Z : ι → Ω → Ξ × X' := fun i ω ↦ (ξSeq i ω, ηSeq i ω)
  let piSys : ι → Set (Set Ω) := fun i ↦
    {s : Set Ω | ∃ (A : Set Ξ) (B : Set X'),
      MeasurableSet A ∧ MeasurableSet B ∧ Z i ⁻¹' (A ×ˢ B) = s}
  have h_le : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) ≤ mΩ :=
    fun i ↦ ((hξ_m i).prodMk (hη_m i)).comap_le
  have h_pi : ∀ i, IsPiSystem (piSys i) := by
    intro i s₁ hs₁ s₂ hs₂ _
    obtain ⟨A₁, B₁, hA₁, hB₁, rfl⟩ := hs₁
    obtain ⟨A₂, B₂, hA₂, hB₂, rfl⟩ := hs₂
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    rw [← Set.preimage_inter, Set.prod_inter_prod]
  have h_gen : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) =
      MeasurableSpace.generateFrom (piSys i) := by
    intro i
    rw [generateFrom_prod.symm, MeasurableSpace.comap_generateFrom]
    refine congrArg MeasurableSpace.generateFrom ?_
    ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, piSys]
    constructor
    · rintro ⟨t, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩
      exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  have h_ind : iIndepSets piSys P := by
    rw [iIndepSets_iff]
    intro S f hf
    choose! A B hA_m hB_m hf_eq using fun i (hi : i ∈ S) ↦ hf i hi
    let A' : ι → Set Ξ := fun i ↦ if hi : i ∈ S then A i else Set.univ
    let B' : ι → Set X' := fun i ↦ if hi : i ∈ S then B i else Set.univ
    have hA'_m : ∀ i, MeasurableSet (A' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [A', hi, hA_m]
    have hB'_m : ∀ i, MeasurableSet (B' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [B', hi, hB_m]
    have hf_eq' : ∀ i ∈ S, f i = ξSeq i ⁻¹' A' i ∩ ηSeq i ⁻¹' B' i := by
      intro i hi
      have hA' : A' i = A i := by simp [A', hi]
      have hB' : B' i = B i := by simp [B', hi]
      rw [hA', hB', ← hf_eq i hi]
      rfl
    have hU_eq : (fun ω i ↦ ξSeq i ω) ⁻¹' Set.pi (S : Set ι) A' =
        ⋂ i ∈ S, ξSeq i ⁻¹' A' i := by
      ext ω; simp
    have hV_eq : (fun ω i ↦ ηSeq i ω) ⁻¹' Set.pi (S : Set ι) B' =
        ⋂ i ∈ S, ηSeq i ⁻¹' B' i := by
      ext ω; simp
    have hinter_eq : (⋂ i ∈ S, f i) =
        ((fun ω i ↦ ξSeq i ω) ⁻¹' Set.pi (S : Set ι) A') ∩
          ((fun ω i ↦ ηSeq i ω) ⁻¹' Set.pi (S : Set ι) B') := by
      rw [hU_eq, hV_eq]
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).1,
          fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).2⟩
      · rintro ⟨h1, h2⟩ i hi
        rw [hf_eq' i hi]
        exact ⟨h1 i hi, h2 i hi⟩
    have hSU : MeasurableSet (Set.pi (S : Set ι) A') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hA'_m i
    have hSV : MeasurableSet (Set.pi (S : Set ι) B') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hB'_m i
    rw [hinter_eq, hind.measure_inter_preimage_eq_mul _ _ hSU hSV, hU_eq, hV_eq,
      hξ.measure_inter_preimage_eq_mul S (fun i _ ↦ hA'_m i),
      hη.measure_inter_preimage_eq_mul S (fun i _ ↦ hB'_m i),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hind_i : (ξSeq i) ⟂ᵢ[P] (ηSeq i) :=
      hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
    rw [← hind_i.measure_inter_preimage_eq_mul _ _ (hA'_m i) (hB'_m i), hf_eq' i hi]
  rw [iIndepFun_iff_iIndep]
  exact iIndepSets.iIndep h_le piSys h_pi h_gen h_ind

private lemma iIndepFun_prod_of_indepFun_aemeasurable {ι Ξ X' : Type*} [Countable ι]
    [MeasurableSpace Ξ] [MeasurableSpace X']
    {ξSeq : ι → Ω → Ξ} {ηSeq : ι → Ω → X'}
    (hξ_ae : ∀ i, AEMeasurable (ξSeq i) P) (hη_ae : ∀ i, AEMeasurable (ηSeq i) P)
    (hξ : iIndepFun ξSeq P) (hη : iIndepFun ηSeq P)
    (hind : IndepFun (fun ω i ↦ ξSeq i ω) (fun ω i ↦ ηSeq i ω) P) :
    iIndepFun (fun i ω ↦ (ξSeq i ω, ηSeq i ω)) P := by
  let ξ' : ι → Ω → Ξ := fun i ↦ (hξ_ae i).mk (ξSeq i)
  let η' : ι → Ω → X' := fun i ↦ (hη_ae i).mk (ηSeq i)
  have hξ_eq : ∀ i, ξSeq i =ᵐ[P] ξ' i := fun i ↦ (hξ_ae i).ae_eq_mk
  have hη_eq : ∀ i, ηSeq i =ᵐ[P] η' i := fun i ↦ (hη_ae i).ae_eq_mk
  have hξ_path : (fun ω i ↦ ξSeq i ω) =ᵐ[P] (fun ω i ↦ ξ' i ω) := by
    filter_upwards [ae_all_iff.mpr hξ_eq] with ω hω
    exact funext hω
  have hη_path : (fun ω i ↦ ηSeq i ω) =ᵐ[P] (fun ω i ↦ η' i ω) := by
    filter_upwards [ae_all_iff.mpr hη_eq] with ω hω
    exact funext hω
  have hZ' : iIndepFun (fun i ω ↦ (ξ' i ω, η' i ω)) P :=
    iIndepFun_prod_of_indepFun_measurable
      (fun i ↦ (hξ_ae i).measurable_mk) (fun i ↦ (hη_ae i).measurable_mk)
      (hξ.congr hξ_eq) (hη.congr hη_eq) (hind.congr hξ_path hη_path)
  refine hZ'.congr fun i ↦ ?_
  filter_upwards [hξ_eq i, hη_eq i] with ω h1 h2
  exact Prod.ext h1.symm h2.symm

/-- The correlated 2D Brownian motion `correlatedBM D₁ D₂ ρ W` has independent increments. -/
theorem hasIndepIncrements_correlatedBM (hW : IsIndepPreBrownian W P) (D₁ D₂ ρ : ℝ) :
    HasIndepIncrements (correlatedBM D₁ D₂ ρ W) P := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        match i with
        | 0 => Real.sqrt (2 * D₁) * p.1
        | 1 => Real.sqrt (2 * D₂) * (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      cont := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i <;> fun_prop }
  have hpair : HasIndepIncrements (fun t ω ↦ (W 0 t ω, W 1 t ω)) P := by
    intro n t ht
    let ξ : Fin n → Ω → ℝ := fun k ω ↦ W 0 (t k.succ) ω - W 0 (t k.castSucc) ω
    let η : Fin n → Ω → ℝ := fun k ω ↦ W 1 (t k.succ) ω - W 1 (t k.castSucc) ω
    have hξ_ae : ∀ k, AEMeasurable (ξ k) P := fun k ↦
      ((hW.coord 0).aemeasurable _).sub ((hW.coord 0).aemeasurable _)
    have hη_ae : ∀ k, AEMeasurable (η k) P := fun k ↦
      ((hW.coord 1).aemeasurable _).sub ((hW.coord 1).aemeasurable _)
    have hξ_ind : iIndepFun ξ P := (hW.coord 0).hasIndepIncrements n t ht
    have hη_ind : iIndepFun η P := (hW.coord 1).hasIndepIncrements n t ht
    have h01 : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ η k ω) P := by
      have hm : Measurable fun (f : ℝ≥0 → ℝ) (k : Fin n) ↦
          f (t k.succ) - f (t k.castSucc) :=
        measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply (t k.succ)).sub (measurable_pi_apply (t k.castSucc))
      exact (hW.iIndepFun.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp hm hm
    exact iIndepFun_prod_of_indepFun_aemeasurable hξ_ae hη_ae hξ_ind hη_ind h01
  have hmap : (fun t ω ↦ L (W 0 t ω, W 1 t ω)) = correlatedBM D₁ D₂ ρ W := by
    ext t ω i
    fin_cases i <;> simp [L]
  simpa [hmap] using hpair.map L

/-- Mutual independence of the unit-step increments `n ↦ Δ¹ R(n)` for `n : ℕ`. -/
theorem iIndepFun_unitIncrement (hW : IsIndepPreBrownian W P) (D₁ D₂ ρ : ℝ) :
    iIndepFun (fun n : ℕ ↦ unitIncrement (correlatedBM D₁ D₂ ρ W) (n : ℝ≥0)) P := by
  have hnat := (hasIndepIncrements_correlatedBM hW D₁ D₂ ρ).nat
    (t := fun n : ℕ ↦ (n : ℝ≥0)) (fun a b hab ↦ Nat.cast_le.mpr hab)
  simpa [unitIncrement_def, bmIncrement_def, Nat.cast_add, Nat.cast_one] using hnat

/-- Mutual independence of the unit-step increment polar angles `n ↦ α_n^Δ` for `n : ℕ`
(Section 3.1, line 291; Section 3.2, line 300). -/
theorem iIndepFun_unitIncrementPolarAngle (hW : IsIndepPreBrownian W P) (D₁ D₂ ρ : ℝ) :
    iIndepFun (fun n : ℕ ↦ unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (n : ℝ≥0)) P :=
  (iIndepFun_unitIncrement hW D₁ D₂ ρ).comp (fun _ ↦ polarAngle) (fun _ ↦ measurable_polarAngle)

/-- Shifted mutual independence of unit-step increment polar angles `n ↦ α_{t + n}^Δ` for
any starting time `t : ℝ≥0` and `n : ℕ`. -/
theorem iIndepFun_unitIncrementPolarAngle_shift (hW : IsIndepPreBrownian W P)
    (D₁ D₂ ρ : ℝ) (t : ℝ≥0) :
    iIndepFun
      (fun n : ℕ ↦ unitIncrementPolarAngle (correlatedBM D₁ D₂ ρ W) (t + (n : ℝ≥0))) P := by
  have hnat := (hasIndepIncrements_correlatedBM hW D₁ D₂ ρ).nat
    (t := fun n : ℕ ↦ t + (n : ℝ≥0))
    (fun a b hab ↦ add_le_add_right (Nat.cast_le.mpr hab) t)
  have hinc : iIndepFun
      (fun n : ℕ ↦ unitIncrement (correlatedBM D₁ D₂ ρ W) (t + (n : ℝ≥0))) P := by
    simpa [unitIncrement_def, bmIncrement_def, Nat.cast_add, Nat.cast_one, add_assoc] using hnat
  exact hinc.comp (fun _ ↦ polarAngle) (fun _ ↦ measurable_polarAngle)

end CorrelatedBMPolarAngles

end Papers.arxiv_2407_06374

end
