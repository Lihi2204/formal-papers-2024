/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Carfora, Francesca Familiari, "How
   Dark is Dark Energy?", arXiv:2401.04293 (v1), https://arxiv.org/abs/2401.04293v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Celestial Sphere Comparison Functional in Late-Epoch Cosmology

Formalizes the geometric comparison framework between the physical observer's celestial sphere
`(ℂ𝕊_z, h_{(z)})` and the reference Friedmann-Lemaître-Robertson-Walker (FLRW) observer's
celestial sphere `(ℂ𝕊̂_{ẑ}, ĥ_{(ẑ)})` from Sections 2 and 3 of Carfora and Familiari
(`arXiv:2401.04293v1`).

## Main declarations

* `Papers.arxiv_2401_04293.CelestialSphere`: the unit celestial sphere `Metric.sphere (0 : E) 1`
  in the observer's three-dimensional local rest space `E`.
* `Papers.arxiv_2401_04293.celestialMeasure`: the canonical solid angle surface measure
  `(volume : Measure E).toSphere` on `CelestialSphere E`, with total solid angle `4π`.
* `Papers.arxiv_2401_04293.lorentzAberration`: the relativistic Lorentz boost aberration map
  `ζ_β : CelestialSphere E → CelestialSphere E` (`Eq. 1`, Figs. 2 and 5) relating the FLRW
  observer's celestial sphere to the physical observer's celestial sphere.
* `Papers.arxiv_2401_04293.flrwCelestialMeasure`,
  `Papers.arxiv_2401_04293.physCelestialMeasure`: the area measures induced by the FLRW and
  physical area distances `D̂` and `D`.
* `Papers.arxiv_2401_04293.flrwCelestialArea`, `Papers.arxiv_2401_04293.physCelestialArea`:
  the total surface areas `A(ℂ𝕊̂_{ẑ}) = 4π D̂²` and `A(ℂ𝕊_z) = ∫ D² dμ_{𝕊²}`.
* `Papers.arxiv_2401_04293.conformalFactor`: the conformal factor `Φ(ζ)(y) = D(ζ(y)) / D̂`
  relating the pulled-back physical area element to the FLRW area element.
* `Papers.arxiv_2401_04293.comparisonFunctional`: the scale-dependent comparison functional
  `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z}[ζ]` (`Eq. 2`).
* `Papers.arxiv_2401_04293.infComparisonFunctional`: the infimum comparison functional
  `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} = inf_ζ E[ζ]` over an admissible class of aberration maps.

## Source correspondence

* `Carfora_Familiari_Dark.tex`: Section 2 (`Eq. 1`, aberration map),
  Section 3 (`Eq. 2`, area elements, conformal factor, and vanishing/isometry
  characterization), and Figs. 2, 3, and 5.

## Formalization Notes

* In `Eq. 1` (line 155 of `Carfora_Familiari_Dark.tex`), the redshift subscripts on the domain and
  codomain of the aberration map are swapped
  (`\widehat{\mathbb{CS}}_z \to \mathbb{CS}_{\widehat{z}}` instead of
  `\widehat{\mathbb{CS}}_{\widehat{z}} \to \mathbb{CS}_z` as in lines 153, 157, 175, 181, and
  Fig. 5). The formalization follows the intended map from `ℂ𝕊̂_{ẑ}` to `ℂ𝕊_z`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04293

open MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

section CelestialGeometry

/-- The **unit celestial sphere** `𝕊²` of unit spatial directions in the observer's
three-dimensional local rest space `E`. -/
abbrev CelestialSphere (E : Type*) [NormedAddCommGroup E] : Type _ :=
  Metric.sphere (0 : E) 1

section LorentzFactor

variable {E : Type*} [NormedAddCommGroup E]

/-- The **Lorentz factor** `γ(β) = (1 - ‖β‖²)⁻¹/²` associated with a relative observer velocity
`β ∈ E` (in units `c = 1`). -/
@[expose]
def lorentzFactor (β : E) : ℝ :=
  (Real.sqrt (1 - ‖β‖ ^ 2))⁻¹

theorem lorentzFactor_def (β : E) : lorentzFactor β = (Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ :=
  rfl

@[simp]
theorem lorentzFactor_zero : lorentzFactor (0 : E) = 1 := by
  simp [lorentzFactor_def]

theorem lorentzFactor_pos {β : E} (hβ : ‖β‖ < 1) : 0 < lorentzFactor β := by
  rw [lorentzFactor_def, inv_pos]
  apply Real.sqrt_pos.mpr
  have h1 : 0 ≤ ‖β‖ := norm_nonneg β
  nlinarith

theorem lorentzFactor_sq_mul {β : E} (hβ : ‖β‖ < 1) :
    lorentzFactor β ^ 2 * (1 - ‖β‖ ^ 2) = 1 := by
  have hpos : 0 < 1 - ‖β‖ ^ 2 := by
    have h1 : 0 ≤ ‖β‖ := norm_nonneg β
    nlinarith
  rw [lorentzFactor_def, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem lorentzFactor_ge_one {β : E} (hβ : ‖β‖ < 1) : 1 ≤ lorentzFactor β := by
  have hγpos := lorentzFactor_pos hβ
  have hsq : 1 ≤ lorentzFactor β ^ 2 := by
    have h1 := lorentzFactor_sq_mul hβ
    have h2 : 0 ≤ ‖β‖ ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

end LorentzFactor

section LorentzAberration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem one_add_inner_pos {β : E} (hβ : ‖β‖ < 1) (y : CelestialSphere E) :
    0 < 1 + ⟪β, (y : E)⟫ := by
  have hy : ‖(y : E)‖ = 1 := by simp
  have hcs : |⟪β, (y : E)⟫| ≤ ‖β‖ * ‖(y : E)‖ := abs_real_inner_le_norm β (y : E)
  rw [hy, mul_one] at hcs
  linarith [(abs_le.mp hcs).1]

/-- Raw spatial vector numerator of the **relativistic Lorentz aberration map** (`Eq. 1`, Figs. 2
and 5) transforming a unit direction `n` on the FLRW celestial sphere `ℂ𝕊̂_{ẑ}` to the physical
celestial sphere `ℂ𝕊_z` under relative velocity `β` (`‖β‖ < 1`). -/
@[expose]
def lorentzAberrationVec (β : E) (y : CelestialSphere E) : E :=
  let γ := lorentzFactor β
  let c := ⟪β, (y : E)⟫
  (γ * (1 + c))⁻¹ • ((y : E) + (γ ^ 2 / (γ + 1) * c + γ) • β)

theorem lorentzAberrationVec_norm_eq_one {β : E} (hβ : ‖β‖ < 1) (y : CelestialSphere E) :
    ‖lorentzAberrationVec β y‖ = 1 := by
  have hγpos : 0 < lorentzFactor β := lorentzFactor_pos hβ
  have hγ1 : (lorentzFactor β + 1) ≠ 0 := by linarith
  have hc1 : 1 + ⟪β, (y : E)⟫ ≠ 0 := (one_add_inner_pos hβ y).ne'
  have hden : (lorentzFactor β * (1 + ⟪β, (y : E)⟫)) ≠ 0 := mul_ne_zero hγpos.ne' hc1
  have hy : ⟪(y : E), (y : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have : ‖(y : E)‖ = 1 := by simp
    rw [this, one_pow]
  have hβsq : ⟪β, β⟫ = ‖β‖ ^ 2 := real_inner_self_eq_norm_sq β
  have hγsq : lorentzFactor β ^ 2 * ‖β‖ ^ 2 = lorentzFactor β ^ 2 - 1 := by
    linarith [lorentzFactor_sq_mul hβ]
  set γ := lorentzFactor β
  set c := ⟪β, (y : E)⟫
  set α := γ ^ 2 / (γ + 1) * c + γ
  have hinner_vec : ⟪(y : E) + α • β, (y : E) + α • β⟫ = (γ * (1 + c)) ^ 2 := by
    have hcomm : ⟪(y : E), β⟫ = c := (real_inner_comm (y : E) β).symm
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hcomm]
    simp only [RCLike.conj_to_real, hy, hβsq]
    have hα_rel : (γ + 1) * α = γ ^ 2 * c + γ * (γ + 1) := by
      dsimp only [α]
      field_simp [hγ1]
    have hmul1 : (γ + 1) * (1 + α * c + (α * c + α * (α * ‖β‖ ^ 2))) =
        (γ + 1) + 2 * c * ((γ + 1) * α) + ((γ + 1) * α) * α * ‖β‖ ^ 2 := by ring
    rw [hα_rel] at hmul1
    have hmul2 : (γ + 1) * ((γ + 1) + 2 * c * (γ ^ 2 * c + γ * (γ + 1)) +
        (γ ^ 2 * c + γ * (γ + 1)) * α * ‖β‖ ^ 2) =
        (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
        (γ ^ 2 * c + γ * (γ + 1)) * ((γ + 1) * α) * ‖β‖ ^ 2 := by ring
    rw [hα_rel] at hmul2
    have hkey : (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
        (γ ^ 2 * c + γ * (γ + 1)) * (γ ^ 2 * c + γ * (γ + 1)) * ‖β‖ ^ 2 =
        (γ + 1) ^ 2 * (γ * (1 + c)) ^ 2 := by
      calc (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
              (γ ^ 2 * c + γ * (γ + 1)) * (γ ^ 2 * c + γ * (γ + 1)) * ‖β‖ ^ 2
          = (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
              (γ * c + γ + 1) ^ 2 * (γ ^ 2 * ‖β‖ ^ 2) := by ring
        _ = (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
              (γ * c + γ + 1) ^ 2 * (γ ^ 2 - 1) := by rw [hγsq]
        _ = (γ + 1) ^ 2 * (γ * (1 + c)) ^ 2 := by ring
    have hcancel : (γ + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hγ1
    apply mul_left_cancel₀ hcancel
    calc (γ + 1) ^ 2 * (1 + α * c + (α * c + α * (α * ‖β‖ ^ 2)))
        = (γ + 1) * ((γ + 1) * (1 + α * c + (α * c + α * (α * ‖β‖ ^ 2)))) := by ring
      _ = (γ + 1) * ((γ + 1) + 2 * c * (γ ^ 2 * c + γ * (γ + 1)) +
            (γ ^ 2 * c + γ * (γ + 1)) * α * ‖β‖ ^ 2) := by rw [hmul1]
      _ = (γ + 1) ^ 2 + 2 * c * (γ + 1) * (γ ^ 2 * c + γ * (γ + 1)) +
            (γ ^ 2 * c + γ * (γ + 1)) * (γ ^ 2 * c + γ * (γ + 1)) * ‖β‖ ^ 2 := hmul2
      _ = (γ + 1) ^ 2 * (γ * (1 + c)) ^ 2 := hkey
  have hnorm_sq : ‖lorentzAberrationVec β y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [lorentzAberrationVec]
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    change (γ * (1 + c))⁻¹ * ((γ * (1 + c))⁻¹ * ⟪(y : E) + α • β, (y : E) + α • β⟫) = 1
    rw [hinner_vec]
    field_simp [hden]
  nlinarith [norm_nonneg (lorentzAberrationVec β y)]

/-- The **relativistic Lorentz aberration map** `ζ_β : ℂ𝕊̂_{ẑ} → ℂ𝕊_z` (`Eq. 1`, Figs. 2 and 5)
identifying the FLRW observer's celestial sphere with the physical observer's celestial sphere
under relative boost velocity `β` (`‖β‖ < 1`). -/
@[expose]
def lorentzAberration {β : E} (hβ : ‖β‖ < 1) (y : CelestialSphere E) : CelestialSphere E :=
  ⟨lorentzAberrationVec β y, by simpa using lorentzAberrationVec_norm_eq_one hβ y⟩

/-- When the relative velocity `v(p) = 0` (`β = 0`), the Lorentz aberration map reduces to the
identity on the celestial sphere (Section 3, line 174). -/
@[simp]
theorem lorentzAberration_zero (y : CelestialSphere E) :
    lorentzAberration (norm_zero (E := E) ▸ zero_lt_one) y = y := by
  ext
  simp [lorentzAberration, lorentzAberrationVec]

end LorentzAberration

section CelestialMeasure

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The canonical **solid angle surface measure** `dμ_{𝕊²}` on the unit celestial sphere
`CelestialSphere E`, induced by the Euclidean volume measure on `E`. -/
@[expose]
def celestialMeasure : Measure (CelestialSphere E) :=
  (volume : Measure E).toSphere

theorem celestialMeasure_def : celestialMeasure E = (volume : Measure E).toSphere :=
  rfl

/-- In a three-dimensional rest space (`Module.finrank ℝ E = 3`), the total solid angle of the
unit celestial sphere equals `4π` (`\int_{𝕊²} dμ_{𝕊²} = 4π`). -/
theorem celestialMeasure_univ (hdim : Module.finrank ℝ E = 3) :
    celestialMeasure E Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [celestialMeasure_def, Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by omega) (0 : E) 1, hdim]
  norm_num [Nat.doubleFactorial]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- In a three-dimensional rest space, the real total solid angle of the unit celestial sphere
equals `4π`. -/
@[simp]
theorem celestialMeasure_real_univ (hdim : Module.finrank ℝ E = 3) :
    (celestialMeasure E).real Set.univ = 4 * Real.pi := by
  rw [measureReal_def, celestialMeasure_univ E hdim, ENNReal.toReal_ofReal (by positivity)]

/-- The **FLRW celestial area measure** `dμ_{ĥ_{(ẑ)}} = D̂² dμ_{𝕊²}` on the reference FLRW
celestial sphere at area distance `D̂`. -/
@[expose]
def flrwCelestialMeasure (D_hat : ℝ) : Measure (CelestialSphere E) :=
  ENNReal.ofReal (D_hat ^ 2) • celestialMeasure E

theorem flrwCelestialMeasure_def (D_hat : ℝ) :
    flrwCelestialMeasure E D_hat = ENNReal.ofReal (D_hat ^ 2) • celestialMeasure E :=
  rfl

/-- The **physical celestial area measure** `dμ_{h_{(z)}} = D² dμ_{𝕊²}` on the physical celestial
sphere at direction-dependent area distance `D : CelestialSphere E → ℝ`. -/
@[expose]
def physCelestialMeasure (D : CelestialSphere E → ℝ) : Measure (CelestialSphere E) :=
  (celestialMeasure E).withDensity (fun y ↦ ENNReal.ofReal (D y ^ 2))

theorem physCelestialMeasure_def (D : CelestialSphere E → ℝ) :
    physCelestialMeasure E D =
      (celestialMeasure E).withDensity (fun y ↦ ENNReal.ofReal (D y ^ 2)) :=
  rfl

/-- The **total area of the FLRW celestial sphere** `A(ℂ𝕊̂_{ẑ}) = \int_{𝕊²} D̂² dμ_{𝕊²}`. -/
@[expose]
def flrwCelestialArea (D_hat : ℝ) : ℝ :=
  ∫ _ : CelestialSphere E, D_hat ^ 2 ∂celestialMeasure E

theorem flrwCelestialArea_def (D_hat : ℝ) :
    flrwCelestialArea E D_hat = ∫ _ : CelestialSphere E, D_hat ^ 2 ∂celestialMeasure E :=
  rfl

/-- In a three-dimensional rest space, the FLRW celestial sphere area equals `4π D̂²`. -/
@[simp]
theorem flrwCelestialArea_eq (hdim : Module.finrank ℝ E = 3) (D_hat : ℝ) :
    flrwCelestialArea E D_hat = 4 * Real.pi * D_hat ^ 2 := by
  rw [flrwCelestialArea_def, MeasureTheory.integral_const, celestialMeasure_real_univ E hdim,
    smul_eq_mul]

/-- The **total area of the physical celestial sphere** `A(ℂ𝕊_z) = \int_{𝕊²} D(y)² dμ_{𝕊²}`. -/
@[expose]
def physCelestialArea (D : CelestialSphere E → ℝ) : ℝ :=
  ∫ y : CelestialSphere E, D y ^ 2 ∂celestialMeasure E

theorem physCelestialArea_def (D : CelestialSphere E → ℝ) :
    physCelestialArea E D = ∫ y : CelestialSphere E, D y ^ 2 ∂celestialMeasure E :=
  rfl

end CelestialMeasure

end CelestialGeometry

section ConformalComparison

section ConformalFactor

variable {E : Type*} [NormedAddCommGroup E]

/-- The **conformal factor** `Φ(ζ)(y) = D(ζ(y)) / D̂` relating the pulled-back physical celestial
metric `ζ^* h_{(z)}` to the FLRW celestial metric `ĥ_{(ẑ)}` under an aberration map
`ζ : CelestialSphere E → CelestialSphere E` (`Section 3`, `Fig. 5`). -/
@[expose]
def conformalFactor (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) (y : CelestialSphere E) : ℝ :=
  D (ζ y) / D_hat

theorem conformalFactor_def (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) (y : CelestialSphere E) :
    conformalFactor D D_hat ζ y = D (ζ y) / D_hat :=
  rfl

@[simp]
theorem conformalFactor_apply (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) (y : CelestialSphere E) :
    conformalFactor D D_hat ζ y = D (ζ y) / D_hat :=
  rfl

/-- Squared conformal factor identity `Φ(ζ)(y)² = D(ζ(y))² / D̂²` (Section 3). -/
theorem conformalFactor_sq_eq (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) (y : CelestialSphere E) :
    conformalFactor D D_hat ζ y ^ 2 = D (ζ y) ^ 2 / D_hat ^ 2 := by
  simp only [conformalFactor_apply, div_pow]

/-- Conformal area-element relation `Φ(ζ)(y)² * D̂² = D(ζ(y))²` for `D̂ ≠ 0`, expressing
`ζ^* dμ_{h_{(z)}} = Φ(ζ)² dμ_{ĥ_{(ẑ)}}`. -/
theorem conformalFactor_sq_mul_sq (D : CelestialSphere E → ℝ) {D_hat : ℝ} (hD : D_hat ≠ 0)
    (ζ : CelestialSphere E → CelestialSphere E) (y : CelestialSphere E) :
    conformalFactor D D_hat ζ y ^ 2 * D_hat ^ 2 = D (ζ y) ^ 2 := by
  rw [conformalFactor_sq_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]

end ConformalFactor

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **celestial sphere comparison functional** `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z}[ζ]` (`Eq. 2`), measuring the
`L²` conformal distortion between `(ℂ𝕊̂_{ẑ}, ĥ_{(ẑ)})` and `(ℂ𝕊_z, h_{(z)})` along an aberration
map `ζ`. -/
@[expose]
def comparisonFunctional (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) : ℝ :=
  ∫ y : CelestialSphere E, (conformalFactor D D_hat ζ y - 1) ^ 2 ∂flrwCelestialMeasure E D_hat

theorem comparisonFunctional_def (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) :
    comparisonFunctional E D D_hat ζ =
      ∫ y : CelestialSphere E, (conformalFactor D D_hat ζ y - 1) ^ 2
        ∂flrwCelestialMeasure E D_hat :=
  rfl

/-- Second equivalent expression in `Eq. 2`:
`E[ζ] = \int_{ℂ𝕊̂_{ẑ}} ((D(ζ(y)) - D̂) / D̂)² dμ_{ĥ_{(ẑ)}}` for `D̂ ≠ 0`. -/
theorem comparisonFunctional_eq_relDiff (D : CelestialSphere E → ℝ) {D_hat : ℝ} (hD : D_hat ≠ 0)
    (ζ : CelestialSphere E → CelestialSphere E) :
    comparisonFunctional E D D_hat ζ =
      ∫ y : CelestialSphere E, ((D (ζ y) - D_hat) / D_hat) ^ 2
        ∂flrwCelestialMeasure E D_hat := by
  rw [comparisonFunctional_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [conformalFactor_apply]
  congr 1
  field_simp [hD]

/-- Evaluation of the comparison functional in terms of the solid angle measure `dμ_{𝕊²}`:
`E[ζ] = D̂² \int_{𝕊²} ((D(ζ(y)) - D̂) / D̂)² dμ_{𝕊²}` for `D̂ ≠ 0`. -/
theorem comparisonFunctional_eq_solidAngle_integral (D : CelestialSphere E → ℝ) {D_hat : ℝ}
    (hD : D_hat ≠ 0) (ζ : CelestialSphere E → CelestialSphere E) :
    comparisonFunctional E D D_hat ζ =
      D_hat ^ 2 * ∫ y : CelestialSphere E, ((D (ζ y) - D_hat) / D_hat) ^ 2
        ∂celestialMeasure E := by
  rw [comparisonFunctional_eq_relDiff E D hD ζ, flrwCelestialMeasure_def,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg D_hat), smul_eq_mul]

/-- The comparison functional is always non-negative (`E[ζ] ≥ 0`). -/
theorem comparisonFunctional_nonneg (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (ζ : CelestialSphere E → CelestialSphere E) :
    0 ≤ comparisonFunctional E D D_hat ζ := by
  rw [comparisonFunctional_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- **Almost-everywhere isometry characterization** (Section 3, line 192): for `D̂ ≠ 0` and
square-integrable relative distortion, `E[ζ] = 0` if and only if `D(ζ(y)) = D̂` for `μ_{𝕊²}`-almost
every direction `y` (equivalently `Φ(ζ) = 1` a.e.). -/
theorem comparisonFunctional_eq_zero_iff (D : CelestialSphere E → ℝ) {D_hat : ℝ} (hD : D_hat ≠ 0)
    (ζ : CelestialSphere E → CelestialSphere E)
    (hint : Integrable (fun y : CelestialSphere E ↦ ((D (ζ y) - D_hat) / D_hat) ^ 2)
      (celestialMeasure E)) :
    comparisonFunctional E D D_hat ζ = 0 ↔
      ∀ᵐ y ∂celestialMeasure E, D (ζ y) = D_hat := by
  rw [comparisonFunctional_eq_solidAngle_integral E D hD ζ, mul_eq_zero,
    pow_eq_zero_iff (by norm_num), or_iff_right hD,
    MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine Filter.eventuallyEq_iff_exists_mem.trans
    (Iff.trans ?_ Filter.eventuallyEq_iff_exists_mem.symm)
  constructor
  · rintro ⟨s, hs, hEq⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    have hsq : ((D (ζ y) - D_hat) / D_hat) ^ 2 = 0 := hEq hy
    have hdiv : (D (ζ y) - D_hat) / D_hat = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hD)
  · rintro ⟨s, hs, hEq⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    simp [hEq hy]

/-- The **infimum comparison functional** `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} := inf_{ζ ∈ 𝒜} E[ζ]` (Section 3,
line 191) over an admissible family `𝒜` of aberration maps. -/
@[expose]
def infComparisonFunctional (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (𝒜 : Set (CelestialSphere E → CelestialSphere E)) : ℝ :=
  sInf (comparisonFunctional E D D_hat '' 𝒜)

theorem infComparisonFunctional_def (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (𝒜 : Set (CelestialSphere E → CelestialSphere E)) :
    infComparisonFunctional E D D_hat 𝒜 = sInf (comparisonFunctional E D D_hat '' 𝒜) :=
  rfl

/-- The image of `comparisonFunctional` on any set `𝒜` is bounded below by `0`. -/
theorem bddBelow_comparisonFunctional_image (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (𝒜 : Set (CelestialSphere E → CelestialSphere E)) :
    BddBelow (comparisonFunctional E D D_hat '' 𝒜) :=
  ⟨0, by rintro _ ⟨ζ, _, rfl⟩; exact comparisonFunctional_nonneg E D D_hat ζ⟩

/-- The infimum comparison functional is always non-negative (`E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} ≥ 0`). -/
theorem infComparisonFunctional_nonneg (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (𝒜 : Set (CelestialSphere E → CelestialSphere E)) :
    0 ≤ infComparisonFunctional E D D_hat 𝒜 := by
  rw [infComparisonFunctional_def]
  refine Real.sInf_nonneg fun x hx ↦ ?_
  rcases hx with ⟨ζ, _, rfl⟩
  exact comparisonFunctional_nonneg E D D_hat ζ

/-- For any admissible aberration map `ζ ∈ 𝒜`, `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} ≤ E[ζ]`. -/
theorem infComparisonFunctional_le (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    {𝒜 : Set (CelestialSphere E → CelestialSphere E)}
    {ζ : CelestialSphere E → CelestialSphere E} (hζ : ζ ∈ 𝒜) :
    infComparisonFunctional E D D_hat 𝒜 ≤ comparisonFunctional E D D_hat ζ := by
  rw [infComparisonFunctional_def]
  exact csInf_le (bddBelow_comparisonFunctional_image E D D_hat 𝒜) ⟨ζ, hζ, rfl⟩

/-- When an optimal aberration map `ζ₀ ∈ 𝒜` minimizes `comparisonFunctional` on `𝒜`, the infimum
comparison functional equals `E[ζ₀]`. -/
theorem infComparisonFunctional_eq_of_isMinOn (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    {𝒜 : Set (CelestialSphere E → CelestialSphere E)}
    {ζ₀ : CelestialSphere E → CelestialSphere E} (hζ₀ : ζ₀ ∈ 𝒜)
    (hmin : IsMinOn (comparisonFunctional E D D_hat) 𝒜 ζ₀) :
    infComparisonFunctional E D D_hat 𝒜 = comparisonFunctional E D D_hat ζ₀ := by
  apply le_antisymm (infComparisonFunctional_le E D D_hat hζ₀)
  rw [infComparisonFunctional_def]
  exact le_csInf ⟨_, ⟨ζ₀, hζ₀, rfl⟩⟩ (by rintro _ ⟨ζ, hζ, rfl⟩; exact hmin hζ)

/-- **Rigidity of the infimum comparison functional** (Section 3, line 192): when an optimal
aberration map `ζ₀ ∈ 𝒜` realizes the infimum and `D̂ ≠ 0`, `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z} = 0` if and only if
`D ∘ ζ₀ = D̂` almost everywhere on `𝕊²`. -/
theorem infComparisonFunctional_eq_zero_of_isMinOn_iff (D : CelestialSphere E → ℝ) {D_hat : ℝ}
    (hD : D_hat ≠ 0) {𝒜 : Set (CelestialSphere E → CelestialSphere E)}
    {ζ₀ : CelestialSphere E → CelestialSphere E} (hζ₀ : ζ₀ ∈ 𝒜)
    (hmin : IsMinOn (comparisonFunctional E D D_hat) 𝒜 ζ₀)
    (hint : Integrable (fun y : CelestialSphere E ↦ ((D (ζ₀ y) - D_hat) / D_hat) ^ 2)
      (celestialMeasure E)) :
    infComparisonFunctional E D D_hat 𝒜 = 0 ↔
      ∀ᵐ y ∂celestialMeasure E, D (ζ₀ y) = D_hat := by
  rw [infComparisonFunctional_eq_of_isMinOn E D D_hat hζ₀ hmin,
    comparisonFunctional_eq_zero_iff E D hD ζ₀ hint]

end ConformalComparison

end Papers.arxiv_2401_04293
