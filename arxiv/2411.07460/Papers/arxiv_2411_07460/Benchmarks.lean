module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07460.ImagingStructure
public import Papers.arxiv_2411_07460.UniquenessAndArrays

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# CST Synthetic Benchmarks, ETRI Real-Data Geometry, and Concrete Counterexamples

This module instantiates the electromagnetic forward model, zero-diagonal SVD theory,
Jacobi–Anger expansion, far-field asymptotics, and uniqueness criteria on the concrete Section 4
and Section 5 configurations of `arXiv:2411.07460v1`, and constructs standing-assumption-compliant
counterexamples on those exact arrays (all declarations reside in
`namespace Papers.arxiv_2411_07460`):

1. **Physical constants and Section 4 CST synthetic benchmark**: vacuum permeability `μ₀`,
   vacuum permittivity `ε₀`, speed of light `c = (μ₀ ε₀)^{-1/2}`, the `N = 16` circular dipole
   array `cstAntennaArray` of radius `0.09 m` operating at `1.2 GHz` in a low-loss dielectric
   background (`ε_rb = 20`, `σ_b = 0.2 S/m`), and the Table 1 small and extended anomalies
   `cstSmallAnomaly` (`Γ_S`) and `cstExtAnomaly` (`Γ_E`). We verify array injectivity and
   antipodal symmetry, the small-anomaly criterion `IsSmallAnomaly` in both background and
   free-space wavelengths, the extended-target radius bound `3 λ_b / 4 < 0.05`, the uniform
   far-field separation `5 < k dist(a_n, r)` across `closedBall cstSmallCenter cstSmallRadius`, the
   exact `1 : 15` singular-value gap for Example 4.2, and global `ℝ²` uniqueness
   `cst_unique_determination_global`.
2. **Section 5 ETRI 925 MHz real-data setup and Example 5.5 singular-value dominance**: the
   water-filled `925 MHz` configuration (`ε_rb = 78`, `σ_b = 0.2 S/m`, ROI radius `0.085 m`),
   low-loss dielectric bound, proof of the Section 5 ROI far-field condition
   `1 / 4 < etriWavenumber * dist (cstAntennaArray n) r` across the full `0.085 m` disk, and the
   Weyl perturbation theorem showing that adding a weak low-contrast zero-diagonal matrix preserves
   a single dominant singular value above the secondary plateau.
3. **Concrete array counterexamples**: explicit instantiations on the Section 4 `N = 16` array
   and the `N = 4` circular array demonstrating:
   - non-zero near-antenna limits `√(16 / 15)` (refuting convergence to `0`) for normalized
     single-anomaly MUSIC;
   - the `16 / 15` asymptotic prefactor discrepancy between `asympMusicImaging` and
     `hollowSurrogateImaging` at the origin as `R → ∞`;
   - strict positivity of `paperMultiAnomalySum` at `cstSmallCenter` for the two-target
     configuration `![cstSmallCenter, cstExtCenter]`, alongside the exact two-vector Gram–Schmidt
     orthonormal basis annihilating both steering vectors;
   - non-cancellation of the antipodal pair `(a_0, a_8)` perpendicular-bisector Jacobi–Anger
     residual at `r = cstSmallCenter + cstWavenumber⁻¹ • unitDir2D 0`, and the `N = 4` circular
     grating-lobe alias inside the `0.09 m` disk.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `vacuumPermeability`, `vacuumPermittivity`, `speedOfLight`, `losslessWavenumber_relPermittivity`,
  `losslessWavenumber_wavelength`: SI electromagnetic constants and wavenumber identities.
* `cstArrayRadius`, `cstAntennaAngle`, `cstAntennaArray`, `cstFrequency`, `cstAngFreq`,
  `cstBgRelPermittivity`, `cstBgPermittivity`, `cstBgConductivity`, `cstWavenumber`,
  `cstBgWavelength`, `cstFreeSpaceWavelength`, `cst_low_loss_dielectric`: Section 4 `1.2 GHz`
  array and background medium parameters.
* `cstSmallCenter`, `cstSmallRadius`, `cstSmallAnomaly`, `cstExtCenter`, `cstExtRadius`,
  `cstExtAnomaly`: Table 1 anomalies.
* `injective_cstAntennaArray`, `cstAntennaArray_antipodal`,
  `isSmallAnomaly_cstSmallAnomaly_bgWavelength`,
  `isSmallAnomaly_cstSmallAnomaly_freeSpaceWavelength`,
  `three_fourths_bgWavelength_lt_cstExtRadius`, `farField_condition_on_cstSmallAnomaly`,
  `cst_smallAnomaly_singularValues`, `cst_unique_determination_global`: Section 4 verification
  theorems.
* `etriFrequency`, `etriAngFreq`, `etriBgRelPermittivity`, `etriBgPermittivity`,
  `etriBgConductivity`, `etriRoiRadius`, `etriWavenumber`, `etri_low_loss_dielectric`,
  `etri_roi_satisfies_farField_condition`, `example5_5_singularValue_perturbation`: Section 5 ROI
  far-field theorem and high-contrast vs. low-contrast singular-value dominance.
* `erratum1_cst_near_antenna_limit`, `erratum2_cst_farField_limit_ne_hollowSurrogate`,
  `erratum3_cst_two_anomaly_sum_pos`, `erratum4a_cst_antipodal_pair_ne_zero`,
  `erratum4b_four_antenna_circle_alias`: concrete counterexamples on the Section 4 and `N = 4`
  circular array configurations.

## Source correspondence

* `MSSP20-1538-CLEAN.tex`:
  - Section 2.1 (line 197): `vacuumPermeability`, `vacuumPermittivity`, `speedOfLight`,
    `losslessWavenumber_relPermittivity`, `losslessWavenumber_wavelength`.
  - Section 4 (`\label{sec:4}`, lines 392–396) and Table 1 (`\label{table}`, lines 398–409):
    `cstArrayRadius`, `cstAntennaAngle`, `cstAntennaArray`, `cstFrequency`, `cstAngFreq`,
    `cstBgPermittivity`, `cstBgConductivity`, `cstWavenumber`, `cstBgWavelength`,
    `cstSmallAnomaly`, `cstExtAnomaly`, `isSmallAnomaly_cstSmallAnomaly_bgWavelength`,
    `three_fourths_bgWavelength_lt_cstExtRadius`, `farField_condition_on_cstSmallAnomaly`.
  - Example 4.2 (`\label{Example4-2}`, lines 431–440): `cst_smallAnomaly_singularValues`,
    `cst_smallAnomaly_singularValue_ratio`, `cst_unique_determination_global`.
  - Section 5 (`\label{sec:5}`, line 463): `etriFrequency`, `etriAngFreq`, `etriBgPermittivity`,
    `etriBgConductivity`, `etriRoiRadius`, `etriWavenumber`, `etri_low_loss_dielectric`,
    `etri_roi_satisfies_farField_condition`.
  - Example 5.5 (`\label{Example5-5}`, line 543): `example5_5_singularValue_perturbation`,
    `example5_5_singularValue_dominance_sixteen`.

## Formalization Notes

* Concrete Section 4 (`N = 16`) and `N = 4` instantiations of the statement discrepancies tracked
  in `ImagingStructure` and `UniquenessAndArrays`:
  `erratum1_cst_near_antenna_limit` (nonzero near-antenna limit `√(16 / 15)`),
  `erratum2_cst_farField_limit_ne_hollowSurrogate` (`16 / 15` asymptotic factor gap),
  `erratum3_cst_two_anomaly_sum_pos` (`paperMultiAnomalySum > 0` at `cstSmallCenter`),
  `erratum4a_cst_antipodal_pair_ne_zero` (non-vanishing antipodal pair `(a_0, a_8)` residual), and
  `erratum4b_four_antenna_circle_alias` (explicit `N = 4` grating lobe inside `0.09 m`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07460

open Filter
open scoped InnerProductSpace Matrix Real Topology

/-! ### 1. Physical Constants and Wavenumber–Wavelength Identities -/

section PhysicalConstants

/-- Vacuum magnetic permeability `μ₀ = 4π × 10⁻⁷ H/m`. -/
def vacuumPermeability : ℝ := 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)

theorem vacuumPermeability_def :
    vacuumPermeability = 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) := by rfl

/-- Strict positivity of `vacuumPermeability`. -/
theorem vacuumPermeability_pos : 0 < vacuumPermeability := by
  rw [vacuumPermeability_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Vacuum electric permittivity `ε₀ = 8.854 × 10⁻¹² F/m`. -/
def vacuumPermittivity : ℝ := 8.854 * (10 : ℝ) ^ (-12 : ℤ)

theorem vacuumPermittivity_def :
    vacuumPermittivity = 8.854 * (10 : ℝ) ^ (-12 : ℤ) := by rfl

/-- Strict positivity of `vacuumPermittivity`. -/
theorem vacuumPermittivity_pos : 0 < vacuumPermittivity := by
  rw [vacuumPermittivity_def]; norm_num

/-- Vacuum speed of light `c = (√(μ₀ ε₀))⁻¹` in meters per second. -/
def speedOfLight : ℝ := (Real.sqrt (vacuumPermeability * vacuumPermittivity))⁻¹

theorem speedOfLight_def :
    speedOfLight = (Real.sqrt (vacuumPermeability * vacuumPermittivity))⁻¹ := by rfl

/-- Strict positivity of `speedOfLight`. -/
theorem speedOfLight_pos : 0 < speedOfLight := by
  rw [speedOfLight_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos vacuumPermeability_pos vacuumPermittivity_pos))

/-- Lossless background wavenumber identity `k = 2π f √ε_r / c` for relative permittivity `ε_r` at
frequency `f`. -/
theorem losslessWavenumber_relPermittivity (f εr : ℝ) :
    losslessWavenumber (2 * Real.pi * f) vacuumPermeability (εr * vacuumPermittivity) =
      2 * Real.pi * f * Real.sqrt εr / speedOfLight := by
  have hμ0ε0 : 0 ≤ vacuumPermeability * vacuumPermittivity :=
    (mul_pos vacuumPermeability_pos vacuumPermittivity_pos).le
  rw [losslessWavenumber_def, speedOfLight_def, div_inv_eq_mul,
    show vacuumPermeability * (εr * vacuumPermittivity) =
      (vacuumPermeability * vacuumPermittivity) * εr by ring,
    Real.sqrt_mul hμ0ε0 εr]
  ring

/-- Wavelength form of the lossless wavenumber identity: substituting `f = c / λ` yields
`k = 2π √ε_r / λ`. -/
theorem losslessWavenumber_wavelength (lam εr : ℝ) :
    losslessWavenumber (2 * Real.pi * (speedOfLight / lam)) vacuumPermeability
        (εr * vacuumPermittivity) =
      2 * Real.pi * Real.sqrt εr / lam := by
  rw [losslessWavenumber_relPermittivity]
  have hc : speedOfLight ≠ 0 := speedOfLight_pos.ne'
  field_simp [hc]

/-- Background wavelength identity `2π / k = (c / f) / √ε_r` for `f ≠ 0` and `0 < ε_r`. -/
theorem two_pi_div_losslessWavenumber_relPermittivity {f εr : ℝ} (hf : f ≠ 0) (hε : 0 < εr) :
    2 * Real.pi /
        losslessWavenumber (2 * Real.pi * f) vacuumPermeability (εr * vacuumPermittivity) =
      (speedOfLight / f) / Real.sqrt εr := by
  rw [losslessWavenumber_relPermittivity]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt εr ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hc : speedOfLight ≠ 0 := speedOfLight_pos.ne'
  field_simp [hpi, hf, hsqrt, hc]

end PhysicalConstants

/-! ### 2. Synthetic Circular Dipole Array Benchmark and Verification -/

section CstSyntheticBenchmark

/-- Radius `0.09 m` of the 16-element circular dipole array. -/
def cstArrayRadius : ℝ := 9 / 100

theorem cstArrayRadius_def : cstArrayRadius = 9 / 100 := by rfl

/-- Strict positivity of `cstArrayRadius`. -/
theorem cstArrayRadius_pos : 0 < cstArrayRadius := by
  rw [cstArrayRadius_def]; norm_num

/-- Clockwise angular placement `θ_n = 3π / 2 - 2π n / 16` (`n : Fin 16`) of the 16-element
circular dipole array. -/
def cstAntennaAngle (n : Fin 16) : ℝ := clockwiseCircleAngle 16 (3 * Real.pi / 2) n

theorem cstAntennaAngle_def (n : Fin 16) :
    cstAntennaAngle n = clockwiseCircleAngle 16 (3 * Real.pi / 2) n := by rfl

@[simp, grind =]
theorem cstAntennaAngle_zero : cstAntennaAngle 0 = 3 * Real.pi / 2 := by
  rw [cstAntennaAngle_def, clockwiseCircleAngle_apply]; norm_num

@[simp, grind =]
theorem cstAntennaAngle_eight : cstAntennaAngle 8 = Real.pi / 2 := by
  rw [cstAntennaAngle_def, clockwiseCircleAngle_apply]; norm_num; ring

/-- Planar coordinates `a_n = 0.09 [cos θ_n, sin θ_n]^T` of the 16-antenna array. -/
def cstAntennaArray : Fin 16 → EuclideanSpace ℝ (Fin 2) :=
  circularArray cstArrayRadius cstAntennaAngle

theorem cstAntennaArray_def :
    cstAntennaArray = circularArray cstArrayRadius cstAntennaAngle := by rfl

@[simp, grind =]
theorem cstAntennaArray_apply (n : Fin 16) :
    cstAntennaArray n = circularArray cstArrayRadius cstAntennaAngle n := by rfl

/-- Every dipole antenna in `cstAntennaArray` lies at Euclidean norm `cstArrayRadius = 0.09`. -/
theorem norm_cstAntennaArray (n : Fin 16) : ‖cstAntennaArray n‖ = cstArrayRadius := by
  rw [cstAntennaArray_apply, norm_circularArray_of_nonneg cstArrayRadius_pos.le]

/-- Operating frequency `f = 1.2 GHz` for the 16-antenna synthetic configuration. -/
def cstFrequency : ℝ := 1.2 * (10 : ℝ) ^ (9 : ℕ)

theorem cstFrequency_def : cstFrequency = 1.2 * (10 : ℝ) ^ (9 : ℕ) := by rfl

/-- Strict positivity of `cstFrequency`. -/
theorem cstFrequency_pos : 0 < cstFrequency := by
  rw [cstFrequency_def]; norm_num

/-- Angular frequency `ω = 2π f` at `1.2 GHz`. -/
def cstAngFreq : ℝ := 2 * Real.pi * cstFrequency

theorem cstAngFreq_def : cstAngFreq = 2 * Real.pi * cstFrequency := by rfl

/-- Strict positivity of `cstAngFreq`. -/
theorem cstAngFreq_pos : 0 < cstAngFreq := by
  rw [cstAngFreq_def]; exact mul_pos (mul_pos two_pos Real.pi_pos) cstFrequency_pos

/-- Background relative permittivity `ε_rb = 20` at `1.2 GHz`. -/
def cstBgRelPermittivity : ℝ := 20

theorem cstBgRelPermittivity_def : cstBgRelPermittivity = 20 := by rfl

/-- Background permittivity `ε_b = 20 ε₀` at `1.2 GHz`. -/
def cstBgPermittivity : ℝ := cstBgRelPermittivity * vacuumPermittivity

theorem cstBgPermittivity_def :
    cstBgPermittivity = cstBgRelPermittivity * vacuumPermittivity := by rfl

/-- Strict positivity of `cstBgPermittivity`. -/
theorem cstBgPermittivity_pos : 0 < cstBgPermittivity := by
  rw [cstBgPermittivity_def, cstBgRelPermittivity_def]
  exact mul_pos (by norm_num) vacuumPermittivity_pos

/-- Background electrical conductivity `σ_b = 0.2 S/m` at `1.2 GHz`. -/
def cstBgConductivity : ℝ := 1 / 5

theorem cstBgConductivity_def : cstBgConductivity = 1 / 5 := by rfl

/-- Lossless background wavenumber `k = ω √(μ₀ ε_b)` at `1.2 GHz`. -/
def cstWavenumber : ℝ :=
  losslessWavenumber cstAngFreq vacuumPermeability cstBgPermittivity

theorem cstWavenumber_def :
    cstWavenumber = losslessWavenumber cstAngFreq vacuumPermeability cstBgPermittivity := by rfl

/-- Strict positivity of `cstWavenumber`. -/
theorem cstWavenumber_pos : 0 < cstWavenumber := by
  rw [cstWavenumber_def]
  exact losslessWavenumber_pos cstAngFreq_pos vacuumPermeability_pos cstBgPermittivity_pos

/-- Background wavelength `λ_b = 2π / k` at `1.2 GHz`. -/
def cstBgWavelength : ℝ := 2 * Real.pi / cstWavenumber

theorem cstBgWavelength_def : cstBgWavelength = 2 * Real.pi / cstWavenumber := by rfl

/-- Strict positivity of `cstBgWavelength`. -/
theorem cstBgWavelength_pos : 0 < cstBgWavelength := by
  rw [cstBgWavelength_def]; exact div_pos (mul_pos two_pos Real.pi_pos) cstWavenumber_pos

/-- Free-space wavelength `λ_0 = c / f` at `1.2 GHz`. -/
def cstFreeSpaceWavelength : ℝ := speedOfLight / cstFrequency

theorem cstFreeSpaceWavelength_def :
    cstFreeSpaceWavelength = speedOfLight / cstFrequency := by rfl

/-- Strict positivity of `cstFreeSpaceWavelength`. -/
theorem cstFreeSpaceWavelength_pos : 0 < cstFreeSpaceWavelength := by
  rw [cstFreeSpaceWavelength_def]; exact div_pos speedOfLight_pos cstFrequency_pos

/-- Exact relation `cstWavenumber = 2π √ε_rb / cstFreeSpaceWavelength`. -/
theorem cstWavenumber_eq_two_pi_mul_sqrt_div_freeSpaceWavelength :
    cstWavenumber =
      2 * Real.pi * Real.sqrt cstBgRelPermittivity / cstFreeSpaceWavelength := by
  rw [cstWavenumber_def, cstAngFreq_def, cstBgPermittivity_def,
    losslessWavenumber_relPermittivity, cstFreeSpaceWavelength_def, div_div_eq_mul_div,
    mul_right_comm]

/-- Exact background-to-free-space wavelength scaling `λ_b = λ_0 / √ε_rb`. -/
theorem cstBgWavelength_eq_freeSpaceWavelength_div_sqrt :
    cstBgWavelength = cstFreeSpaceWavelength / Real.sqrt cstBgRelPermittivity := by
  rw [cstBgWavelength_def, cstWavenumber_def, cstAngFreq_def, cstBgPermittivity_def,
    two_pi_div_losslessWavenumber_relPermittivity cstFrequency_pos.ne'
      (by rw [cstBgRelPermittivity_def]; norm_num),
    cstFreeSpaceWavelength_def]

/-- Low-loss dielectric regime verification `6 σ_b / ω < ε_b` for the `1.2 GHz` background. -/
theorem cst_low_loss_dielectric :
    6 * (cstBgConductivity / cstAngFreq) < cstBgPermittivity := by
  rw [cstBgConductivity_def, cstAngFreq_def, cstFrequency_def, cstBgPermittivity_def,
    cstBgRelPermittivity_def, vacuumPermittivity_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : 0 < 2 * Real.pi * (1.2 * (10 : ℝ) ^ (9 : ℕ)) := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hden]
  nlinarith

/-- Center `r_⋆ = 0.01 [1, 3]^T` of the small anomaly disk `Γ_S`. -/
def cstSmallCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 3 / 100]

theorem cstSmallCenter_def : cstSmallCenter = WithLp.toLp 2 ![1 / 100, 3 / 100] := by rfl

@[simp, grind =]
theorem cstSmallCenter_zero : cstSmallCenter 0 = 1 / 100 := by rfl

@[simp, grind =]
theorem cstSmallCenter_one : cstSmallCenter 1 = 3 / 100 := by rfl

/-- Radius `0.01 m` of the small anomaly disk `Γ_S`. -/
def cstSmallRadius : ℝ := 1 / 100

theorem cstSmallRadius_def : cstSmallRadius = 1 / 100 := by rfl

/-- Strict positivity of `cstSmallRadius`. -/
theorem cstSmallRadius_pos : 0 < cstSmallRadius := by
  rw [cstSmallRadius_def]; norm_num

/-- Small anomaly disk `Γ_S = B(cstSmallCenter, 0.01)`. -/
def cstSmallAnomaly : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball cstSmallCenter cstSmallRadius

theorem cstSmallAnomaly_def :
    cstSmallAnomaly = Metric.ball cstSmallCenter cstSmallRadius := by rfl

/-- Relative permittivity `ε_r★ = 55` of `Γ_S`. -/
def cstSmallRelPermittivity : ℝ := 55

theorem cstSmallRelPermittivity_def : cstSmallRelPermittivity = 55 := by rfl

/-- Conductivity `σ_★ = 1.2 S/m` of `Γ_S`. -/
def cstSmallConductivity : ℝ := 6 / 5

theorem cstSmallConductivity_def : cstSmallConductivity = 6 / 5 := by rfl

/-- Center `0.01 [1, 2]^T` of the extended anomaly disk `Γ_E`. -/
def cstExtCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 2 / 100]

theorem cstExtCenter_def : cstExtCenter = WithLp.toLp 2 ![1 / 100, 2 / 100] := by rfl

@[simp, grind =]
theorem cstExtCenter_zero : cstExtCenter 0 = 1 / 100 := by rfl

@[simp, grind =]
theorem cstExtCenter_one : cstExtCenter 1 = 2 / 100 := by rfl

/-- Radius `0.05 m` of the extended anomaly disk `Γ_E`. -/
def cstExtRadius : ℝ := 5 / 100

theorem cstExtRadius_def : cstExtRadius = 5 / 100 := by rfl

/-- Strict positivity of `cstExtRadius`. -/
theorem cstExtRadius_pos : 0 < cstExtRadius := by
  rw [cstExtRadius_def]; norm_num

/-- Extended anomaly disk `Γ_E = B(cstExtCenter, 0.05)`. -/
def cstExtAnomaly : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball cstExtCenter cstExtRadius

theorem cstExtAnomaly_def :
    cstExtAnomaly = Metric.ball cstExtCenter cstExtRadius := by rfl

/-- Relative permittivity `ε_r★ = 15` of `Γ_E`. -/
def cstExtRelPermittivity : ℝ := 15

theorem cstExtRelPermittivity_def : cstExtRelPermittivity = 15 := by rfl

/-- Conductivity `σ_★ = 0.5 S/m` of `Γ_E`. -/
def cstExtConductivity : ℝ := 1 / 2

theorem cstExtConductivity_def : cstExtConductivity = 1 / 2 := by rfl

/-- Distinctness of the centers `cstSmallCenter` and `cstExtCenter`. -/
theorem cstSmallCenter_ne_cstExtCenter : cstSmallCenter ≠ cstExtCenter := by
  intro h
  have h1 : cstSmallCenter 1 = cstExtCenter 1 := congrArg (fun v ↦ v 1) h
  rw [cstSmallCenter_one, cstExtCenter_one] at h1
  norm_num at h1

/-- Nonzeroness of `cstSmallCenter`. -/
theorem cstSmallCenter_ne_zero : cstSmallCenter ≠ 0 := by
  intro h
  have h0 : cstSmallCenter 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  rw [cstSmallCenter_zero, PiLp.zero_apply] at h0
  norm_num at h0

private theorem norm_cstSmallCenter_lt : ‖cstSmallCenter‖ < 32 / 1000 := by
  have hsq : ‖cstSmallCenter‖ ^ 2 < (32 / 1000 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cstSmallCenter_zero, cstSmallCenter_one]
    norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private theorem sqrt_mul_cstBgPermittivity_gt_1455 :
    1.455 * (10 : ℝ) ^ (-8 : ℤ) < Real.sqrt (vacuumPermeability * cstBgPermittivity) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine (Real.lt_sqrt (by norm_num)).mpr ?_
  rw [vacuumPermeability_def, cstBgPermittivity_def, cstBgRelPermittivity_def,
    vacuumPermittivity_def]
  norm_num
  nlinarith

private theorem sqrt_mul_cstBgPermittivity_gt_149 :
    1.49 * (10 : ℝ) ^ (-8 : ℤ) < Real.sqrt (vacuumPermeability * cstBgPermittivity) := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  refine (Real.lt_sqrt (by norm_num)).mpr ?_
  rw [vacuumPermeability_def, cstBgPermittivity_def, cstBgRelPermittivity_def,
    vacuumPermittivity_def]
  norm_num
  nlinarith

private theorem cstWavenumber_gt_1045 : (104.5 : ℝ) < cstWavenumber := by
  rw [cstWavenumber_def, losslessWavenumber_def, cstAngFreq_def, cstFrequency_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hfreq : (7.2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) <
      2 * Real.pi * (1.2 * (10 : ℝ) ^ (9 : ℕ)) := by nlinarith
  calc (104.5 : ℝ)
      < (7.2 * (10 : ℝ) ^ (9 : ℕ)) * (1.455 * (10 : ℝ) ^ (-8 : ℤ)) := by norm_num
    _ < (2 * Real.pi * (1.2 * (10 : ℝ) ^ (9 : ℕ))) *
          Real.sqrt (vacuumPermeability * cstBgPermittivity) :=
        mul_lt_mul' hfreq.le sqrt_mul_cstBgPermittivity_gt_1455 (by norm_num) (by positivity)

private theorem cstWavenumber_lt_164 : cstWavenumber < 164 := by
  rw [cstWavenumber_def, losslessWavenumber_def, cstAngFreq_def, cstFrequency_def,
    vacuumPermeability_def, cstBgPermittivity_def, cstBgRelPermittivity_def,
    vacuumPermittivity_def]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hfreq : 2 * Real.pi * (1.2 * (10 : ℝ) ^ (9 : ℕ)) <
      (9.6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) := by nlinarith
  have hrad_lt : 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) * (20 * (8.854 * (10 : ℝ) ^ (-12 : ℤ))) <
      (1.7 * (10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by norm_num; nlinarith
  have hsqrt : Real.sqrt (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) *
      (20 * (8.854 * (10 : ℝ) ^ (-12 : ℤ)))) < 1.7 * (10 : ℝ) ^ (-8 : ℤ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr hrad_lt
  calc (2 * Real.pi * (1.2 * (10 : ℝ) ^ (9 : ℕ))) *
          Real.sqrt (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) *
            (20 * (8.854 * (10 : ℝ) ^ (-12 : ℤ))))
      < (9.6 * (10 : ℝ) ^ (9 : ℕ)) * (1.7 * (10 : ℝ) ^ (-8 : ℤ)) :=
        mul_lt_mul'' hfreq hsqrt (by positivity) (Real.sqrt_nonneg _)
    _ < 164 := by norm_num

private theorem cstBgWavelength_lt_of_sqrt_gt {b : ℝ} (hb : 0 < b)
    (hden : b⁻¹ < cstFrequency * Real.sqrt (vacuumPermeability * cstBgPermittivity)) :
    cstBgWavelength < b := by
  rw [cstBgWavelength_def, cstWavenumber_def, losslessWavenumber_def, cstAngFreq_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show 2 * Real.pi / (2 * Real.pi * cstFrequency *
      Real.sqrt (vacuumPermeability * cstBgPermittivity)) =
      (cstFrequency * Real.sqrt (vacuumPermeability * cstBgPermittivity))⁻¹ by field_simp [hpi]]
  exact inv_lt_of_inv_lt₀ hb hden

/-- All 16 antennas of `cstAntennaArray` are pairwise distinct. -/
theorem injective_cstAntennaArray : Function.Injective cstAntennaArray := by
  intro m n hmn
  have hdir : unitDir2D (cstAntennaAngle m) = unitDir2D (cstAntennaAngle n) := by
    have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ cstArrayRadius⁻¹ • v) hmn
    simp only [cstAntennaArray_apply, circularArray_apply, circularAntenna_def, smul_smul,
      inv_mul_cancel₀ cstArrayRadius_pos.ne', one_smul] at hmul
    exact hmul
  rw [unitDir2D_eq_iff_sin_half_sub_eq_zero, cstAntennaAngle_def, cstAntennaAngle_def,
    clockwiseCircleAngle_apply, clockwiseCircleAngle_apply] at hdir
  have harg : (3 * Real.pi / 2 - 2 * Real.pi * (m.val : ℝ) / ((16 : ℕ) : ℝ) -
      (3 * Real.pi / 2 - 2 * Real.pi * (n.val : ℝ) / ((16 : ℕ) : ℝ))) / 2 =
      Real.pi * ((n.val : ℝ) - (m.val : ℝ)) / 16 := by push_cast; ring
  rw [harg] at hdir
  have hm_lt : (m.val : ℝ) < 16 := by exact_mod_cast m.isLt
  have hn_lt : (n.val : ℝ) < 16 := by exact_mod_cast n.isLt
  have hm_nn : (0 : ℝ) ≤ m.val := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ n.val := Nat.cast_nonneg _
  rcases lt_trichotomy (n.val : ℝ) (m.val : ℝ) with hlt | heq | hgt
  · have hpos : 0 < Real.pi * ((m.val : ℝ) - (n.val : ℝ)) / 16 :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr hlt)) (by norm_num)
    have hlt_pi : Real.pi * ((m.val : ℝ) - (n.val : ℝ)) / 16 < Real.pi := by
      have hdiff : (m.val : ℝ) - (n.val : ℝ) < 16 := by linarith
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
    rw [show Real.pi * ((m.val : ℝ) - (n.val : ℝ)) / 16 =
        -(Real.pi * ((n.val : ℝ) - (m.val : ℝ)) / 16) by ring,
      Real.sin_neg, hdir, neg_zero] at hsin
    exact False.elim (lt_irrefl 0 hsin)
  · exact Fin.ext (Nat.cast_injective heq).symm
  · have hpos : 0 < Real.pi * ((n.val : ℝ) - (m.val : ℝ)) / 16 :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr hgt)) (by norm_num)
    have hlt_pi : Real.pi * ((n.val : ℝ) - (m.val : ℝ)) / 16 < Real.pi := by
      have hdiff : (n.val : ℝ) - (m.val : ℝ) < 16 := by linarith
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
    rw [hdir] at hsin
    exact False.elim (lt_irrefl 0 hsin)

/-- Antipodal symmetry `a_{n + 8} = -a_n` of the 16-element circular array `cstAntennaArray`. -/
theorem cstAntennaArray_antipodal (n : Fin 16) :
    cstAntennaArray (n + 8) = -cstAntennaArray n := by
  have hmod : (n + 8 : Fin 16).val = (n.val + 8) % 16 := rfl
  have hunit : unitDir2D (cstAntennaAngle (n + 8)) = -unitDir2D (cstAntennaAngle n) := by
    rw [cstAntennaAngle_def, cstAntennaAngle_def, clockwiseCircleAngle_apply,
      clockwiseCircleAngle_apply, hmod]
    by_cases hn : n.val < 8
    · have hval : ((n.val + 8) % 16 : ℕ) = n.val + 8 := Nat.mod_eq_of_lt (by omega)
      rw [hval]
      have hshift : 3 * Real.pi / 2 - 2 * Real.pi * (n.val : ℝ) / ((16 : ℕ) : ℝ) =
          (3 * Real.pi / 2 - 2 * Real.pi * ((n.val + 8 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) +
            Real.pi := by push_cast; ring
      have hpi := congrArg Neg.neg (unitDir2D_add_pi
        (3 * Real.pi / 2 - 2 * Real.pi * ((n.val + 8 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)))
      rw [← hshift, neg_neg] at hpi
      exact hpi.symm
    · have hn16 : n.val < 16 := n.isLt
      have hval : ((n.val + 8) % 16 : ℕ) = n.val - 8 := by omega
      rw [hval, Nat.cast_sub (by omega)]
      have hshift : 3 * Real.pi / 2 - 2 * Real.pi * ((n.val : ℝ) - ((8 : ℕ) : ℝ)) /
            ((16 : ℕ) : ℝ) =
          (3 * Real.pi / 2 - 2 * Real.pi * (n.val : ℝ) / ((16 : ℕ) : ℝ)) + Real.pi := by
        push_cast; ring
      rw [hshift, unitDir2D_add_pi]
  simp only [cstAntennaArray_apply, circularArray_apply, circularAntenna_def, hunit, smul_neg]

/-- Index-split antipodal symmetry `a_{n + 8} = -a_n` for `n : Fin 8`. -/
theorem cstAntennaArray_add_eight (n : Fin 8) :
    cstAntennaArray ⟨n.val + 8, by omega⟩ = -cstAntennaArray ⟨n.val, by omega⟩ := by
  have h8 : (⟨n.val, by omega⟩ : Fin 16) + 8 = ⟨n.val + 8, by omega⟩ := by
    ext; change (n.val + 8) % 16 = n.val + 8; exact Nat.mod_eq_of_lt (by omega)
  simpa only [h8] using cstAntennaArray_antipodal ⟨n.val, by omega⟩

/-- Exact antipodal identity `a_8 = -a_0` on `cstAntennaArray`. -/
theorem cstAntennaArray_eight : cstAntennaArray 8 = -cstAntennaArray 0 :=
  cstAntennaArray_add_eight 0

/-- The small anomaly `Γ_S` satisfies `IsSmallAnomaly` with respect to the background wavelength
`cstBgWavelength`. -/
theorem isSmallAnomaly_cstSmallAnomaly_bgWavelength :
    IsSmallAnomaly (cstSmallRelPermittivity * vacuumPermittivity) cstBgPermittivity
      cstSmallRadius cstBgWavelength := by
  rw [isSmallAnomaly_iff, cstSmallRelPermittivity_def, cstBgPermittivity_def,
    cstBgRelPermittivity_def, cstSmallRadius_def,
    mul_div_mul_right _ _ vacuumPermittivity_pos.ne']
  have hsqrt_lt : Real.sqrt ((55 : ℝ) / 20) < 1.7 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlam : (36 / 1000 : ℝ) < cstBgWavelength := by
    rw [cstBgWavelength_def]
    have hpi : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hk := cstWavenumber_lt_164
    exact (lt_div_iff₀ cstWavenumber_pos).mpr (by nlinarith)
  nlinarith

/-- The small anomaly `Γ_S` satisfies `IsSmallAnomaly` with respect to the free-space wavelength
`cstFreeSpaceWavelength`. -/
theorem isSmallAnomaly_cstSmallAnomaly_freeSpaceWavelength :
    IsSmallAnomaly (cstSmallRelPermittivity * vacuumPermittivity) cstBgPermittivity
      cstSmallRadius cstFreeSpaceWavelength := by
  rw [isSmallAnomaly_iff, cstSmallRelPermittivity_def, cstBgPermittivity_def,
    cstBgRelPermittivity_def, cstSmallRadius_def, cstFreeSpaceWavelength_def, speedOfLight_def,
    cstFrequency_def, mul_div_mul_right _ _ vacuumPermittivity_pos.ne']
  have hsqrt_lt : Real.sqrt ((55 : ℝ) / 20) < 1.7 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hrad_lt : vacuumPermeability * vacuumPermittivity < (4 * (10 : ℝ) ^ (-9 : ℤ)) ^ 2 := by
    rw [vacuumPermeability_def, vacuumPermittivity_def]; norm_num; nlinarith
  have hsqrt_prod : Real.sqrt (vacuumPermeability * vacuumPermittivity) <
      4 * (10 : ℝ) ^ (-9 : ℤ) := Real.sqrt_lt' (by norm_num) |>.mpr hrad_lt
  have hsqrt_pos : 0 < Real.sqrt (vacuumPermeability * vacuumPermittivity) :=
    Real.sqrt_pos.mpr (mul_pos vacuumPermeability_pos vacuumPermittivity_pos)
  have hc_gt : (2.5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) <
      (Real.sqrt (vacuumPermeability * vacuumPermittivity))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hsqrt_pos]
    calc (2.5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.sqrt (vacuumPermeability * vacuumPermittivity)
        < (2.5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * (4 * (10 : ℝ) ^ (-9 : ℤ)) :=
          mul_lt_mul_of_pos_left hsqrt_prod (by norm_num)
      _ = 1 := by norm_num
  have hlam_gt : (1 / 5 : ℝ) <
      (Real.sqrt (vacuumPermeability * vacuumPermittivity))⁻¹ / (1.2 * (10 : ℝ) ^ (9 : ℕ)) := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  nlinarith

/-- The extended anomaly `Γ_E` has radius `0.05 m` strictly exceeding
`3 * (cstBgWavelength / 4)`. -/
theorem three_fourths_bgWavelength_lt_cstExtRadius :
    3 * (cstBgWavelength / 4) < cstExtRadius := by
  rw [cstExtRadius_def]
  have hlam : cstBgWavelength < 6 / 100 := by
    refine cstBgWavelength_lt_of_sqrt_gt (by norm_num) ?_
    rw [cstFrequency_def]
    have hmul := mul_lt_mul_of_pos_left sqrt_mul_cstBgPermittivity_gt_1455
      (by norm_num : (0 : ℝ) < 1.2 * (10 : ℝ) ^ (9 : ℕ))
    linarith [show (6 / 100 : ℝ)⁻¹ < (1.2 * (10 : ℝ) ^ (9 : ℕ)) *
      (1.455 * (10 : ℝ) ^ (-8 : ℤ)) by norm_num]
  linarith

/-- Strong far-field separation `5 < k dist(a_n, r)` across
`closedBall cstSmallCenter cstSmallRadius`. -/
theorem five_lt_cstWavenumber_mul_dist_cstSmallAnomaly :
    ∀ ⦃r : EuclideanSpace ℝ (Fin 2)⦄, r ∈ Metric.closedBall cstSmallCenter cstSmallRadius →
      ∀ n : Fin 16, 5 < cstWavenumber * dist (cstAntennaArray n) r := by
  intro r hr n
  have hdist_r : dist r cstSmallCenter ≤ 1 / 100 := by
    simpa only [cstSmallRadius_def] using Metric.mem_closedBall.mp hr
  have hnorm_r : ‖r‖ < 42 / 1000 := by
    have htri : ‖r‖ ≤ ‖cstSmallCenter‖ + ‖r - cstSmallCenter‖ := by
      simpa only [add_sub_cancel] using norm_add_le cstSmallCenter (r - cstSmallCenter)
    have hdist_norm : ‖r - cstSmallCenter‖ ≤ 1 / 100 := by rwa [← dist_eq_norm]
    linarith [norm_cstSmallCenter_lt]
  have hdist_ant : (48 / 1000 : ℝ) < dist (cstAntennaArray n) r := by
    have htri : ‖cstAntennaArray n‖ ≤ ‖cstAntennaArray n - r‖ + ‖r‖ := by
      simpa only [sub_add_cancel] using norm_add_le (cstAntennaArray n - r) r
    rw [norm_cstAntennaArray, cstArrayRadius_def, ← dist_eq_norm] at htri
    linarith
  calc (5 : ℝ) < 104.5 * (48 / 1000 : ℝ) := by norm_num
    _ < cstWavenumber * dist (cstAntennaArray n) r :=
        mul_lt_mul'' cstWavenumber_gt_1045 hdist_ant (by norm_num) (by norm_num)

/-- Uniform far-field condition `1 / 4 < k dist(a_n, r)` and separation `r ≠ a_n` across the
entire disk `closedBall cstSmallCenter cstSmallRadius`. -/
theorem farField_condition_on_cstSmallAnomaly :
    ∀ ⦃r : EuclideanSpace ℝ (Fin 2)⦄, r ∈ Metric.closedBall cstSmallCenter cstSmallRadius →
      ∀ n : Fin 16,
        1 / 4 < cstWavenumber * dist (cstAntennaArray n) r ∧ r ≠ cstAntennaArray n := by
  intro r hr n
  have h5 := five_lt_cstWavenumber_mul_dist_cstSmallAnomaly hr n
  have hdist_pos : 0 < dist (cstAntennaArray n) r := by
    by_contra hle
    have h0 : dist (cstAntennaArray n) r = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    rw [h0, mul_zero] at h5
    norm_num at h5
  exact ⟨by linarith, (dist_pos.mp hdist_pos).symm⟩

/-- Exact singular-value spectrum of the 16-antenna far-field zero-diagonal matrix at
`cstSmallCenter`: top singular value `15 ‖α‖` and secondary singular values `‖α‖`. -/
theorem cst_smallAnomaly_singularValues (α : ℂ) :
    let D := unitPhaseZeroDiagMat α
      (fun n : Fin 16 ↦ planeWavePhase cstWavenumber (cstAntennaAngle n) cstSmallCenter)
    (Matrix.toEuclideanLin D).singularValues 0 = 15 * ‖α‖ ∧
      ∀ i : Fin 16, 0 < i.val →
        (Matrix.toEuclideanLin D).singularValues i = ‖α‖ := by
  intro D
  have hw : ∀ n : Fin 16,
      ‖planeWavePhase cstWavenumber (cstAntennaAngle n) cstSmallCenter‖ = 1 :=
    fun n ↦ norm_planeWavePhase cstWavenumber (cstAntennaAngle n) cstSmallCenter
  refine ⟨?_, fun i hi ↦ singularValues_unitPhaseZeroDiagMat_of_pos (by norm_num) α hw i hi⟩
  rw [singularValues_unitPhaseZeroDiagMat_zero (by norm_num) α hw]
  norm_num; ring

/-- Exact singular-value ratio `σ₁ / σ₀ = 1 / 15` on the 16-antenna far-field zero-diagonal matrix
for any nonzero `α : ℂ`. -/
theorem cst_smallAnomaly_singularValue_ratio {α : ℂ} (hα : α ≠ 0) :
    let D := unitPhaseZeroDiagMat α
      (fun n : Fin 16 ↦ planeWavePhase cstWavenumber (cstAntennaAngle n) cstSmallCenter)
    (Matrix.toEuclideanLin D).singularValues 1 /
      (Matrix.toEuclideanLin D).singularValues 0 = 1 / 15 := by
  intro D
  obtain ⟨h0, hpos⟩ := cst_smallAnomaly_singularValues α
  have h1 : (Matrix.toEuclideanLin D).singularValues 1 = ‖α‖ :=
    hpos ⟨1, by norm_num⟩ Nat.one_pos
  have hα_pos : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  change (Matrix.toEuclideanLin D).singularValues (1 : Fin 16).val /
    (Matrix.toEuclideanLin D).singularValues 0 = 1 / 15
  simp only [Fin.val_one]
  rw [h1, h0]
  field_simp [hα_pos]

/-- Global `ℝ²` unique determination on the 16-antenna clockwise circular array:
`asympImagingRadicand cstWavenumber cstAntennaAngle r cstSmallCenter = 0 ↔ r = cstSmallCenter`. -/
theorem cst_unique_determination_global (r : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand cstWavenumber cstAntennaAngle r cstSmallCenter = 0 ↔
      r = cstSmallCenter := by
  rw [show cstAntennaAngle = clockwiseCircleAngle 16 (3 * Real.pi / 2) from
    funext cstAntennaAngle_def]
  exact asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd
    (by norm_num) (by norm_num) cstWavenumber_pos (3 * Real.pi / 2) r cstSmallCenter

end CstSyntheticBenchmark

/-! ### 3. 925 MHz Water-Background ROI Configuration and High/Low-Contrast SVD Perturbation -/

section EtriAndExample55

/-- Operating frequency `f = 925 MHz` of the water-filled circular imaging chamber. -/
def etriFrequency : ℝ := 9.25 * (10 : ℝ) ^ (8 : ℕ)

theorem etriFrequency_def : etriFrequency = 9.25 * (10 : ℝ) ^ (8 : ℕ) := by rfl

/-- Strict positivity of `etriFrequency`. -/
theorem etriFrequency_pos : 0 < etriFrequency := by
  rw [etriFrequency_def]; norm_num

/-- Angular frequency `ω = 2π f` at `925 MHz`. -/
def etriAngFreq : ℝ := 2 * Real.pi * etriFrequency

theorem etriAngFreq_def : etriAngFreq = 2 * Real.pi * etriFrequency := by rfl

/-- Strict positivity of `etriAngFreq`. -/
theorem etriAngFreq_pos : 0 < etriAngFreq := by
  rw [etriAngFreq_def]; exact mul_pos (mul_pos two_pos Real.pi_pos) etriFrequency_pos

/-- Relative permittivity `ε_rb = 78` of the matching water background. -/
def etriBgRelPermittivity : ℝ := 78

theorem etriBgRelPermittivity_def : etriBgRelPermittivity = 78 := by rfl

/-- Background permittivity `ε_b = 78 ε₀` of the matching water background. -/
def etriBgPermittivity : ℝ := etriBgRelPermittivity * vacuumPermittivity

theorem etriBgPermittivity_def :
    etriBgPermittivity = etriBgRelPermittivity * vacuumPermittivity := by rfl

/-- Strict positivity of `etriBgPermittivity`. -/
theorem etriBgPermittivity_pos : 0 < etriBgPermittivity := by
  rw [etriBgPermittivity_def, etriBgRelPermittivity_def]
  exact mul_pos (by norm_num) vacuumPermittivity_pos

/-- Background conductivity `σ_b = 0.2 S/m` of the matching water background. -/
def etriBgConductivity : ℝ := 1 / 5

theorem etriBgConductivity_def : etriBgConductivity = 1 / 5 := by rfl

/-- Radius `0.085 m` of the circular region of interest inside the `0.09 m` array. -/
def etriRoiRadius : ℝ := 85 / 1000

theorem etriRoiRadius_def : etriRoiRadius = 85 / 1000 := by rfl

/-- Strict positivity of `etriRoiRadius`. -/
theorem etriRoiRadius_pos : 0 < etriRoiRadius := by
  rw [etriRoiRadius_def]; norm_num

/-- Lossless background wavenumber `k = ω √(μ₀ ε_b)` at `925 MHz` in water. -/
def etriWavenumber : ℝ :=
  losslessWavenumber etriAngFreq vacuumPermeability etriBgPermittivity

theorem etriWavenumber_def :
    etriWavenumber =
      losslessWavenumber etriAngFreq vacuumPermeability etriBgPermittivity := by rfl

/-- Strict positivity of `etriWavenumber`. -/
theorem etriWavenumber_pos : 0 < etriWavenumber := by
  rw [etriWavenumber_def]
  exact losslessWavenumber_pos etriAngFreq_pos vacuumPermeability_pos etriBgPermittivity_pos

/-- Low-loss dielectric regime bound `18 σ_b / ω < ε_b` for the `925 MHz` water background. -/
theorem etri_low_loss_dielectric :
    18 * (etriBgConductivity / etriAngFreq) < etriBgPermittivity := by
  rw [etriBgConductivity_def, etriAngFreq_def, etriFrequency_def, etriBgPermittivity_def,
    etriBgRelPermittivity_def, vacuumPermittivity_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : 0 < 2 * Real.pi * (9.25 * (10 : ℝ) ^ (8 : ℕ)) := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hden]
  nlinarith

private theorem etriWavenumber_gt_155 : (155 : ℝ) < etriWavenumber := by
  rw [etriWavenumber_def, losslessWavenumber_def, etriAngFreq_def, etriFrequency_def,
    vacuumPermeability_def, etriBgPermittivity_def, etriBgRelPermittivity_def,
    vacuumPermittivity_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hfreq : (5.55 : ℝ) * (10 : ℝ) ^ (9 : ℕ) <
      2 * Real.pi * (9.25 * (10 : ℝ) ^ (8 : ℕ)) := by nlinarith
  have hrad_gt : (2.8 * (10 : ℝ) ^ (-8 : ℤ)) ^ 2 <
      4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) * (78 * (8.854 * (10 : ℝ) ^ (-12 : ℤ))) := by
    norm_num; nlinarith
  have hsqrt : (2.8 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) <
      Real.sqrt (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) * (78 * (8.854 * (10 : ℝ) ^ (-12 : ℤ)))) :=
    (Real.lt_sqrt (by norm_num)).mpr hrad_gt
  calc (155 : ℝ)
      < (5.55 * (10 : ℝ) ^ (9 : ℕ)) * (2.8 * (10 : ℝ) ^ (-8 : ℤ)) := by norm_num
    _ < (2 * Real.pi * (9.25 * (10 : ℝ) ^ (8 : ℕ))) *
          Real.sqrt (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) *
            (78 * (8.854 * (10 : ℝ) ^ (-12 : ℤ)))) :=
        mul_lt_mul' hfreq.le hsqrt (by norm_num) (by positivity)

/-- Uniform far-field verification on the `0.085 m` ROI: every `r ∈ closedBall 0 etriRoiRadius`
satisfies `1 / 4 < etriWavenumber * dist (cstAntennaArray n) r` and `r ≠ cstAntennaArray n` for
all 16 antennas. -/
theorem etri_roi_satisfies_farField_condition :
    ∀ ⦃r : EuclideanSpace ℝ (Fin 2)⦄, r ∈ Metric.closedBall 0 etriRoiRadius →
      ∀ n : Fin 16,
        1 / 4 < etriWavenumber * dist (cstAntennaArray n) r ∧ r ≠ cstAntennaArray n := by
  intro r hr n
  have hnorm_r : ‖r‖ ≤ 85 / 1000 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, etriRoiRadius_def] using hr
  have hdist_ge : (1 / 200 : ℝ) ≤ dist (cstAntennaArray n) r := by
    have htri : ‖cstAntennaArray n‖ ≤ ‖cstAntennaArray n - r‖ + ‖r‖ := by
      simpa only [sub_add_cancel] using norm_add_le (cstAntennaArray n - r) r
    rw [norm_cstAntennaArray, cstArrayRadius_def, ← dist_eq_norm] at htri
    linarith
  have hprod : 1 / 4 < etriWavenumber * dist (cstAntennaArray n) r :=
    calc (1 / 4 : ℝ) < 155 * (1 / 200 : ℝ) := by norm_num
      _ ≤ etriWavenumber * dist (cstAntennaArray n) r :=
        mul_le_mul etriWavenumber_gt_155.le hdist_ge (by norm_num) etriWavenumber_pos.le
  have hne : r ≠ cstAntennaArray n := by
    intro heq
    rw [heq, dist_self] at hdist_ge
    norm_num at hdist_ge
  exact ⟨hprod, hne⟩

/-- Exact Euclidean operator norm `‖unitPhaseZeroDiagMat α w‖ = ‖α‖ * (N - 1)` for `2 ≤ N` and
unit-modulus phases `w`. -/
theorem norm_toEuclideanCLM_unitPhaseZeroDiagMat {N : ℕ} (hN : 2 ≤ N) (α : ℂ)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitPhaseZeroDiagMat α w)‖ = ‖α‖ * ((N : ℝ) - 1) := by
  set D := unitPhaseZeroDiagMat α w
  set L := Matrix.toEuclideanLin D
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) D
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  have hN_pos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by rw [hfin]; omega
  have hle : ‖T‖ ≤ L.singularValues 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (L.singularValues_nonneg 0) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    refine L.norm_apply_le_singularValues_mul_norm ?_
    simp
  have hge : L.singularValues 0 ≤ ‖T‖ := by
    let i0 : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) := ⟨0, hN_pos⟩
    let v0 : EuclideanSpace ℂ (Fin N) := L.rightSingularBasis i0
    have hv0_norm : ‖v0‖ = 1 := L.rightSingularBasis.norm_eq_one i0
    have happly : ‖T v0‖ = L.singularValues 0 := by
      rw [Matrix.toEuclideanCLM_apply]
      exact L.norm_apply_rightSingularBasis i0
    calc L.singularValues 0 = ‖T v0‖ := happly.symm
      _ ≤ ‖T‖ * ‖v0‖ := T.le_opNorm v0
      _ = ‖T‖ := by rw [hv0_norm, mul_one]
  exact (le_antisymm hle hge).trans (singularValues_unitPhaseZeroDiagMat_zero hN α hw)

/-- High-contrast vs. low-contrast singular-value dominance theorem: for `3 ≤ N`, unit-modulus
phases `w₁, w₂ : Fin N → ℂ`, and amplitudes `α₁, α₂ : ℂ`, let
`D₂ = unitPhaseZeroDiagMat α₁ w₁ + unitPhaseZeroDiagMat α₂ w₂`. Then
`|σ₀(D₂) - ‖α₁‖ (N - 1)| ≤ ‖α₂‖ (N - 1)`, `σᵢ(D₂) ≤ ‖α₁‖ + ‖α₂‖ (N - 1)` for `0 < i.val`, and
`2 (N - 1) ‖α₂‖ < (N - 2) ‖α₁‖` implies `σ₁(D₂) < σ₀(D₂)`. -/
theorem example5_5_singularValue_perturbation {N : ℕ} (hN : 3 ≤ N) (α₁ α₂ : ℂ)
    {w₁ w₂ : Fin N → ℂ} (hw₁ : ∀ n : Fin N, ‖w₁ n‖ = 1) (hw₂ : ∀ n : Fin N, ‖w₂ n‖ = 1) :
    let D₂ := unitPhaseZeroDiagMat α₁ w₁ + unitPhaseZeroDiagMat α₂ w₂
    |(Matrix.toEuclideanLin D₂).singularValues 0 - ‖α₁‖ * ((N : ℝ) - 1)| ≤
        ‖α₂‖ * ((N : ℝ) - 1) ∧
      (∀ i : Fin N, 0 < i.val →
        (Matrix.toEuclideanLin D₂).singularValues i ≤ ‖α₁‖ + ‖α₂‖ * ((N : ℝ) - 1)) ∧
      (2 * ((N : ℝ) - 1) * ‖α₂‖ < ((N : ℝ) - 2) * ‖α₁‖ →
        (Matrix.toEuclideanLin D₂).singularValues 1 <
          (Matrix.toEuclideanLin D₂).singularValues 0) := by
  intro D₂
  have hN2 : 2 ≤ N := by omega
  let D₁ := unitPhaseZeroDiagMat α₁ w₁
  let P₂ := unitPhaseZeroDiagMat α₂ w₂
  have hdiff : D₂ - D₁ = P₂ := add_sub_cancel_left D₁ P₂
  have hnorm_P₂ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P₂‖ = ‖α₂‖ * ((N : ℝ) - 1) :=
    norm_toEuclideanCLM_unitPhaseZeroDiagMat hN2 α₂ hw₂
  have hweyl : ∀ i : Fin N,
      |(Matrix.toEuclideanLin D₂).singularValues i -
          (Matrix.toEuclideanLin D₁).singularValues i| ≤
        ‖α₂‖ * ((N : ℝ) - 1) := fun i ↦ by
    have h := abs_singularValues_sub_le_opNorm D₂ D₁ i
    rwa [hdiff, hnorm_P₂] at h
  have h0_bound :
      |(Matrix.toEuclideanLin D₂).singularValues 0 - ‖α₁‖ * ((N : ℝ) - 1)| ≤
        ‖α₂‖ * ((N : ℝ) - 1) := by
    have h := hweyl ⟨0, by omega⟩
    change |(Matrix.toEuclideanLin D₂).singularValues 0 -
      (Matrix.toEuclideanLin D₁).singularValues 0| ≤ ‖α₂‖ * ((N : ℝ) - 1) at h
    rwa [singularValues_unitPhaseZeroDiagMat_zero hN2 α₁ hw₁] at h
  have hpos_bound : ∀ i : Fin N, 0 < i.val →
      (Matrix.toEuclideanLin D₂).singularValues i ≤ ‖α₁‖ + ‖α₂‖ * ((N : ℝ) - 1) := by
    intro i hi
    have h := (abs_le.mp (hweyl i)).2
    rw [singularValues_unitPhaseZeroDiagMat_of_pos hN2 α₁ hw₁ i hi] at h
    linarith
  refine ⟨h0_bound, hpos_bound, fun hgap ↦ ?_⟩
  have h0_low : ‖α₁‖ * ((N : ℝ) - 1) - ‖α₂‖ * ((N : ℝ) - 1) ≤
      (Matrix.toEuclideanLin D₂).singularValues 0 := (abs_le.mp h0_bound).1 |> fun h ↦ by linarith
  have h1_up : (Matrix.toEuclideanLin D₂).singularValues 1 ≤ ‖α₁‖ + ‖α₂‖ * ((N : ℝ) - 1) := by
    simpa only [Fin.val_one] using hpos_bound ⟨1, by omega⟩ Nat.one_pos
  linarith

/-- Specialization of high-contrast vs. low-contrast singular-value dominance to `N = 16`: when
`15 * ‖α₂‖ < 7 * ‖α₁‖`, strictly `σ₁(D₂) < σ₀(D₂)`. -/
theorem example5_5_singularValue_dominance_sixteen (α₁ α₂ : ℂ)
    {w₁ w₂ : Fin 16 → ℂ} (hw₁ : ∀ n : Fin 16, ‖w₁ n‖ = 1) (hw₂ : ∀ n : Fin 16, ‖w₂ n‖ = 1)
    (hdom : 15 * ‖α₂‖ < 7 * ‖α₁‖) :
    let D₂ := unitPhaseZeroDiagMat α₁ w₁ + unitPhaseZeroDiagMat α₂ w₂
    (Matrix.toEuclideanLin D₂).singularValues 1 <
      (Matrix.toEuclideanLin D₂).singularValues 0 := by
  have hpert := example5_5_singularValue_perturbation (N := 16) (by norm_num) α₁ α₂ hw₁ hw₂
  refine hpert.2.2 ?_
  norm_num; linarith

end EtriAndExample55

/-! ### 4. Concrete `N = 16` and `N = 4` Circular Array Counterexamples -/

section ConcreteCounterexamples

/-- Near-antenna normalized MUSIC counterexample on `cstAntennaArray`: for
`U = fun _ ↦ asympSteeringVec cstWavenumber cstAntennaAngle cstSmallCenter`, `U` is orthonormal,
`traditionalMusicImaging U cstWavenumber cstAntennaArray` converges to `√(16 / 15)` at every
antenna `cstAntennaArray n`, and does not converge to `0`. -/
theorem erratum1_cst_near_antenna_limit (n : Fin 16) :
    let U : Fin 1 → EuclideanSpace ℂ (Fin 16) :=
      fun _ ↦ asympSteeringVec cstWavenumber cstAntennaAngle cstSmallCenter
    Orthonormal ℂ U ∧
      Tendsto (traditionalMusicImaging U cstWavenumber cstAntennaArray)
        (𝓝[≠] (cstAntennaArray n)) (𝓝 (Real.sqrt (16 / 15))) ∧
      ¬ Tendsto (traditionalMusicImaging U cstWavenumber cstAntennaArray)
        (𝓝[≠] (cstAntennaArray n)) (𝓝 0) := by
  intro U
  have hnorm : ‖U 0‖ = 1 :=
    norm_asympSteeringVec (by norm_num) cstWavenumber cstAntennaAngle cstSmallCenter
  have hU_orth : Orthonormal ℂ U := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    have hj : U j = U 0 := rfl
    simp [hij, inner_self_eq_norm_sq_to_K, hj, hnorm]
  have hUn : ‖U 0 n‖ ^ 2 = (16 : ℝ)⁻¹ := by
    change ‖asympSteeringVec cstWavenumber cstAntennaAngle cstSmallCenter n‖ ^ 2 = (16 : ℝ)⁻¹
    rw [asympSteeringVec_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_planeWavePhase, mul_one, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have htend := tendsto_traditionalMusicImaging_single_uniform_modulus (by norm_num : 2 ≤ 16)
    cstWavenumber_pos injective_cstAntennaArray n hU_orth hUn
  have hproj_ne : noiseProj U (EuclideanSpace.single n 1) ≠ 0 := by
    intro h0
    have hsq := norm_sq_noiseProj hU_orth (EuclideanSpace.single n (1 : ℂ))
    have hsingle_norm : ‖EuclideanSpace.single n (1 : ℂ)‖ = 1 := by
      have hs : ‖EuclideanSpace.single n (1 : ℂ)‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single n]
        · simp [EuclideanSpace.single]
        · intro m _ hm; simp [EuclideanSpace.single, hm]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs
    have hinner : ‖⟪U 0, EuclideanSpace.single n (1 : ℂ)⟫_ℂ‖ ^ 2 = (16 : ℝ)⁻¹ := by
      rw [EuclideanSpace.inner_single_right, one_mul, ← RCLike.star_def, norm_star, hUn]
    rw [h0, norm_zero, zero_pow two_ne_zero, hsingle_norm, one_pow, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hinner] at hsq
    norm_num at hsq
  have hnot := not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna
    cstWavenumber_pos injective_cstAntennaArray n hU_orth hproj_ne
  have hlim : Real.sqrt (((16 : ℕ) : ℝ) / (((16 : ℕ) : ℝ) - 1)) = Real.sqrt (16 / 15) := by
    norm_num
  rw [hlim] at htend
  exact ⟨hU_orth, htend.1, hnot⟩

/-- Strict positivity of `asympImagingRadicand cstWavenumber cstAntennaAngle 0 cstSmallCenter` at
the origin. -/
theorem zero_lt_asympImagingRadicand_cst_origin :
    0 < asympImagingRadicand cstWavenumber cstAntennaAngle 0 cstSmallCenter := by
  refine lt_of_le_of_ne
    (asympImagingRadicand_nonneg (by norm_num) cstWavenumber cstAntennaAngle 0 cstSmallCenter) ?_
  intro h0
  exact cstSmallCenter_ne_zero ((cst_unique_determination_global 0).mp h0.symm).symm

/-- Far-field prefactor discrepancy on `cstAntennaAngle`: for any nonzero contrast `η` and any unit
top left-singular vector family `U₁` of `diagMissingScatteringMatrix`, as `R → ∞` the zero-diagonal
MUSIC functional at `0` converges to `asympMusicImaging = (16 / 15) * hollowSurrogateImaging` and
does not converge to `hollowSurrogateImaging`. -/
theorem erratum2_cst_farField_limit_ne_hollowSurrogate {η : ℂ} (hη : η ≠ 0)
    {U₁ : ℝ → EuclideanSpace ℂ (Fin 16)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix cstWavenumber η
        (circularArray R cstAntennaAngle) cstSmallCenter
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R) :
    0 < asympImagingRadicand cstWavenumber cstAntennaAngle 0 cstSmallCenter ∧
      Tendsto
        (fun R : ℝ ↦
          traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) cstWavenumber
            (circularArray R cstAntennaAngle) 0)
        atTop (𝓝 (asympMusicImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter)) ∧
      asympMusicImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter =
        (16 / 15 : ℝ) * hollowSurrogateImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter ∧
      ¬ Tendsto
        (fun R : ℝ ↦
          traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) cstWavenumber
            (circularArray R cstAntennaAngle) 0)
        atTop (𝓝 (hollowSurrogateImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter)) := by
  have hrad := zero_lt_asympImagingRadicand_cst_origin
  refine ⟨hrad,
    tendsto_diagMissingMusic_atTop_of_radicand_pos (by norm_num) cstWavenumber_pos hη
      cstAntennaAngle cstSmallCenter 0 hU₁ hrad,
    ?_,
    not_tendsto_diagMissingMusic_hollowSurrogateImaging (by norm_num) cstWavenumber_pos hη
      cstAntennaAngle cstSmallCenter 0 hU₁ hrad⟩
  rw [asympMusicImaging_eq_mul_hollowSurrogateImaging (by norm_num)]
  norm_num

/-- Unconditional existential instantiation of the far-field limit discrepancy on
`cstAntennaAngle` using a top left-singular vector family. -/
theorem exists_erratum2_cst_farField_limit_ne_hollowSurrogate {η : ℂ} (hη : η ≠ 0) :
    ∃ U₁ : ℝ → EuclideanSpace ℂ (Fin 16),
      (∀ R : ℝ,
        let D := diagMissingScatteringMatrix cstWavenumber η
          (circularArray R cstAntennaAngle) cstSmallCenter
        ‖U₁ R‖ = 1 ∧
        Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
          ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R) ∧
      0 < asympImagingRadicand cstWavenumber cstAntennaAngle 0 cstSmallCenter ∧
      Tendsto
        (fun R : ℝ ↦
          traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) cstWavenumber
            (circularArray R cstAntennaAngle) 0)
        atTop (𝓝 (asympMusicImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter)) ∧
      asympMusicImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter =
        (16 / 15 : ℝ) * hollowSurrogateImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter ∧
      ¬ Tendsto
        (fun R : ℝ ↦
          traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) cstWavenumber
            (circularArray R cstAntennaAngle) 0)
        atTop (𝓝 (hollowSurrogateImaging cstWavenumber cstAntennaAngle 0 cstSmallCenter)) := by
  obtain ⟨U₁, hU₁⟩ := exists_top_leftSingularVec_family (by norm_num : 1 ≤ 16)
    cstWavenumber η cstAntennaAngle cstSmallCenter
  exact ⟨U₁, hU₁, erratum2_cst_farField_limit_ne_hollowSurrogate hη hU₁⟩

/-- Multiple-anomaly radicand discrepancy on the two centers `cstSmallCenter` and `cstExtCenter`:
`paperMultiAnomalySum` stays strictly positive at `cstSmallCenter`, whereas `gramSchmidtPair`
produces an orthonormal basis annihilating both asymptotic steering vectors. -/
theorem erratum3_cst_two_anomaly_sum_pos :
    let rStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![cstSmallCenter, cstExtCenter]
    let u₀ := asympSteeringVec cstWavenumber cstAntennaAngle cstSmallCenter
    let u₁ := asympSteeringVec cstWavenumber cstAntennaAngle cstExtCenter
    let U := gramSchmidtPair u₀ u₁
    cstSmallCenter ≠ cstExtCenter ∧
      0 < paperMultiAnomalySum cstWavenumber cstAntennaAngle cstSmallCenter rStar ∧
      ‖⟪u₀, u₁⟫_ℂ‖ < 1 ∧
      Orthonormal ℂ U ∧
      noiseProj U u₀ = 0 ∧
      noiseProj U u₁ = 0 := by
  intro rStar u₀ u₁ U
  have hne : cstSmallCenter ≠ cstExtCenter := cstSmallCenter_ne_cstExtCenter
  have hrad_pos :
      0 < asympImagingRadicand cstWavenumber cstAntennaAngle cstSmallCenter cstExtCenter := by
    refine lt_of_le_of_ne
      (asympImagingRadicand_nonneg (by norm_num) cstWavenumber cstAntennaAngle
        cstSmallCenter cstExtCenter) ?_
    intro h0
    have heq : cstSmallCenter = cstExtCenter := by
      rw [show cstAntennaAngle = clockwiseCircleAngle 16 (3 * Real.pi / 2) from
        funext cstAntennaAngle_def] at h0
      exact (asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd
        (by norm_num) (by norm_num) cstWavenumber_pos (3 * Real.pi / 2)
        cstSmallCenter cstExtCenter).mp h0.symm
    exact hne heq
  have hsum_pos : 0 < paperMultiAnomalySum cstWavenumber cstAntennaAngle cstSmallCenter rStar :=
    (paperMultiAnomalySum_pos_at_anomaly_of_two cstWavenumber cstAntennaAngle rStar hrad_pos).2
  have hrad_sym :
      0 < asympImagingRadicand cstWavenumber cstAntennaAngle cstExtCenter cstSmallCenter := by
    refine lt_of_le_of_ne
      (asympImagingRadicand_nonneg (by norm_num) cstWavenumber cstAntennaAngle
        cstExtCenter cstSmallCenter) ?_
    intro h0
    exact hne ((cst_unique_determination_global cstExtCenter).mp h0.symm).symm
  have hinner_lt : ‖⟪u₀, u₁⟫_ℂ‖ < 1 := by
    have hsq_eq : 1 - ‖⟪u₀, u₁⟫_ℂ‖ ^ 2 =
        asympImagingRadicand cstWavenumber cstAntennaAngle cstExtCenter cstSmallCenter := by
      rw [asympImagingRadicand_def, ← sub_add_eq_sub_sub,
        ← norm_sq_inner_asympSteeringVec_eq (by norm_num)]
    have hsq_lt : ‖⟪u₀, u₁⟫_ℂ‖ ^ 2 < 1 ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq_lt
  have hu₀ : ‖u₀‖ = 1 :=
    norm_asympSteeringVec (by norm_num) cstWavenumber cstAntennaAngle cstSmallCenter
  have hu₁ : ‖u₁‖ = 1 :=
    norm_asympSteeringVec (by norm_num) cstWavenumber cstAntennaAngle cstExtCenter
  exact ⟨hne, hsum_pos, hinner_lt, orthonormal_gramSchmidtPair hu₀ hu₁ hinner_lt,
    noiseProj_gramSchmidtPair_left hu₀ hu₁ hinner_lt,
    noiseProj_gramSchmidtPair_right hu₀ hu₁ hinner_lt⟩

/-- Antipodal two-antenna non-cancellation on `(cstAntennaArray 0, cstAntennaArray 8)`: at
`r = cstSmallCenter + cstWavenumber⁻¹ • unitDir2D 0 ≠ cstSmallCenter`, the sum of the two
nonzero-order Jacobi–Anger residuals does not vanish. -/
theorem erratum4a_cst_antipodal_pair_ne_zero :
    let r := cstSmallCenter + cstWavenumber⁻¹ • unitDir2D 0
    cstAntennaArray 8 = -cstAntennaArray 0 ∧
      cstAntennaAngle 0 = 3 * Real.pi / 2 ∧
      cstAntennaAngle 8 = Real.pi / 2 ∧
      r ≠ cstSmallCenter ∧
      jacobiAngerResidual (cstWavenumber * ‖cstSmallCenter - r‖)
          (cstAntennaAngle 0 - dispAngle r cstSmallCenter) +
        jacobiAngerResidual (cstWavenumber * ‖cstSmallCenter - r‖)
          (cstAntennaAngle 8 - dispAngle r cstSmallCenter) ≠ 0 := by
  intro r
  have hne : r ≠ cstSmallCenter := by
    intro h
    have hsmul : cstWavenumber⁻¹ • unitDir2D 0 = 0 := by
      simpa [r] using congrArg (· - cstSmallCenter) h
    rcases smul_eq_zero.mp hsmul with hc | hu
    · exact (inv_pos.mpr cstWavenumber_pos).ne' hc
    · exact unitDir2D_ne_zero 0 hu
  have hnorm_diff : cstWavenumber * ‖cstSmallCenter - r‖ = 1 := by
    rw [show cstSmallCenter - r = -(cstWavenumber⁻¹ • unitDir2D 0) by dsimp [r]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr cstWavenumber_pos),
      norm_unitDir2D, mul_one, mul_inv_cancel₀ cstWavenumber_pos.ne']
  have hdisp : dispAngle r cstSmallCenter = 0 := by
    rw [dispAngle_def]
    have h0 : r 0 - cstSmallCenter 0 = cstWavenumber⁻¹ := by simp [r, unitDir2D_zero]
    have h1 : r 1 - cstSmallCenter 1 = 0 := by simp [r, unitDir2D_one]
    rw [h0, h1, Complex.ofReal_zero, mul_zero, add_zero]
    exact Complex.arg_ofReal_of_nonneg (inv_pos.mpr cstWavenumber_pos).le
  refine ⟨cstAntennaArray_eight, cstAntennaAngle_zero, cstAntennaAngle_eight, hne, ?_⟩
  rw [hnorm_diff, hdisp, cstAntennaAngle_zero, cstAntennaAngle_eight, sub_zero, sub_zero,
    add_comm, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring]
  simpa only [sub_zero] using jacobiAngerResidual_add_antipodal_ne_zero_witness

/-- Four-antenna circular grating-lobe alias at `cstWavenumber`: the off-target point
`r = cstSmallCenter + (2π / cstWavenumber) • unitDir2D 0 ≠ cstSmallCenter` is an exact zero of
`asympImagingRadicand`. -/
theorem erratum4b_four_antenna_circle_alias :
    let r := cstSmallCenter + (2 * Real.pi / cstWavenumber) • unitDir2D 0
    r ≠ cstSmallCenter ∧
      asympImagingRadicand cstWavenumber (uniformCircleAngle 4 0) r cstSmallCenter = 0 := by
  intro r
  have hne : r ≠ cstSmallCenter := by
    intro h
    have hsmul : (2 * Real.pi / cstWavenumber) • unitDir2D 0 = 0 := by
      simpa [r] using congrArg (· - cstSmallCenter) h
    rcases smul_eq_zero.mp hsmul with hc | hu
    · exact (div_pos (mul_pos two_pos Real.pi_pos) cstWavenumber_pos).ne' hc
    · exact unitDir2D_ne_zero 0 hu
  exact ⟨hne, asympImagingRadicand_four_alias_eq_zero cstWavenumber_pos 0 cstSmallCenter⟩

/-- The `N = 4` grating-lobe alias `cstSmallCenter + (2π / cstWavenumber) • unitDir2D 0` lies
strictly inside `Metric.ball 0 cstArrayRadius`. -/
theorem erratum4b_four_antenna_circle_alias_mem_ball :
    cstSmallCenter + (2 * Real.pi / cstWavenumber) • unitDir2D 0 ∈
      Metric.ball 0 cstArrayRadius := by
  rw [Metric.mem_ball, dist_zero_right, cstArrayRadius_def]
  have htri : ‖cstSmallCenter + (2 * Real.pi / cstWavenumber) • unitDir2D 0‖ ≤
      ‖cstSmallCenter‖ + ‖(2 * Real.pi / cstWavenumber) • unitDir2D 0‖ := norm_add_le _ _
  have hstep : ‖(2 * Real.pi / cstWavenumber) • unitDir2D 0‖ = cstBgWavelength := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (mul_pos two_pos Real.pi_pos) cstWavenumber_pos),
      norm_unitDir2D, mul_one, ← cstBgWavelength_def]
  have hlam_tight : cstBgWavelength < 56 / 1000 := by
    refine cstBgWavelength_lt_of_sqrt_gt (by norm_num) ?_
    rw [cstFrequency_def]
    have hmul := mul_lt_mul_of_pos_left sqrt_mul_cstBgPermittivity_gt_149
      (by norm_num : (0 : ℝ) < 1.2 * (10 : ℝ) ^ (9 : ℕ))
    linarith [show (56 / 1000 : ℝ)⁻¹ < (1.2 * (10 : ℝ) ^ (9 : ℕ)) *
      (1.49 * (10 : ℝ) ^ (-8 : ℤ)) by norm_num]
  linarith [norm_cstSmallCenter_lt]

end ConcreteCounterexamples

end Papers.arxiv_2411_07460

end
