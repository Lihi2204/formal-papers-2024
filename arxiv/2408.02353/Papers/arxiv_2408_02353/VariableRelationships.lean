module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandan Maiti, Bhargava Rama Chilukuri, "An
   areal continuum model for mixed traffic", arXiv:2408.02353, https://arxiv.org/abs/2408.02353v1,
   DOI: https://doi.org/10.1016/j.physa.2026.131465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02353.ContinuumVariables

import Mathlib.Algebra.Order.Chebyshev

/-!
# Relationships Among Areal Traffic Variables and Study Vehicle Characteristics

Relationships between generalized areal traffic variables and conventional macroscopic/detector
variables from Section 2.1.3, together with study corridor vehicle characteristics from Section 3.1
(Table 1) of Nandan Maiti and Bhargava Rama Chilukuri, *An areal continuum model for mixed traffic*
(`arXiv:2408.02353v1`).

## Main declarations

* Conventional Edie variables and scaling laws: `edieDensity`, `edieFlow`, `edieSpaceMeanSpeed`,
  `edieArealDensity_eq_scale_edieDensity`, `edieDensity_eq_scale_edieArealDensity`,
  `entryBoundaryArealDensity_eq_scale_count`, `edieArealFlow_eq_scale_edieFlow`,
  `edieFlow_eq_scale_edieArealFlow`, `entryBoundaryArealFlow_eq_scale_count`,
  `arealSpeed_edie_eq_edieFlow_div_edieDensity`, `arealSpeed_edie_eq_edieSpaceMeanSpeed`.
* Edie comparative statics and baseline comparisons: `strictMono_edieArealDensity_avgArea`,
  `strictMono_edieArealFlow_avgArea`, `strictAntiOn_edieArealDensity_width`,
  `strictAntiOn_edieArealFlow_width`, `edieArealDensity_lt_edieDensity_iff`,
  `edieDensity_lt_edieArealDensity_iff`, `edieArealDensity_eq_edieDensity_iff`.
* Point-detector occupancy and areal density: `detectorFlow`, `harmonicSpaceMeanSpeed`,
  `detectorDensity`, `detectorArealDensity`, `detectorOccupancy`,
  `detectorDensity_eq_flow_div_harmonicSpeed`, `detectorOccupancy_eq_flow_formula`,
  `detectorOccupancy_eq_density_weighted_length`, `detectorOccupancy_eq_arealDensity_formula`,
  `detectorOccupancy_homogeneous_area`, `detectorOccupancy_homogeneous`,
  `strictMono_detectorOccupancy_width_scale`,
  `detectorOccupancy_lt_iff_width_lt_of_arealDensity_eq`.
* Area occupancy, road-width invariance, and Chebyshev mixed-traffic lower bound:
  `detectorAreaOccupancy`, `detectorAreaOccupancy_eq_density_formula`,
  `detectorAreaOccupancy_eq_arealDensity_formula`,
  `detectorAreaOccupancy_div_arealDensity_indep_width`,
  `detectorAreaOccupancy_eq_of_arealDensity_eq`, `detectorAreaOccupancy_homogeneous`,
  `detectorArealDensity_lt_detectorAreaOccupancy_homogeneous`,
  `detectorArealDensity_le_detectorAreaOccupancy_of_slower_larger`,
  `detectorArealDensity_lt_detectorAreaOccupancy_of_slower_larger`,
  `detectorAreaOccupancy_lt_detectorArealDensity_fast_large_witness`.
* Study corridor vehicle characteristics: `Table1VehicleCategory`, `corridorWidth`, `table1Length`,
  `table1Width`, `table1Area`, `table1MaxSpeed`, `table1MinSpeed`,
  `table1Area_twoWheeler_lt_corridorWidth`, `table1Area_car_lt_corridorWidth`,
  `corridorWidth_lt_table1Area_truck`, `corridorWidth_lt_table1Area_bus`,
  `study_mix_mean_area_lt_corridorWidth`, `table1SampleCategory`, `table1SampleLength`,
  `table1SampleWidth`, `table1SampleSpeed`, `table1Sample_detector_relationships`.

## Source correspondence

- Staged source: `arXiv:2408.02353v1` (`cas-refs.tex`, lines 200–321).
- `\label{eq:k_ka}`, `\eqref{eq:k_ka_1}`, `\eqref{eq:q_qa_1}`: `edieDensity`, `edieFlow`,
  `edieSpaceMeanSpeed`, `edieArealDensity_eq_scale_edieDensity`,
  `entryBoundaryArealDensity_eq_scale_count`, `edieArealFlow_eq_scale_edieFlow`,
  `entryBoundaryArealFlow_eq_scale_count`, `arealSpeed_edie_eq_edieFlow_div_edieDensity`,
  `arealSpeed_edie_eq_edieSpaceMeanSpeed`, `strictMono_edieArealDensity_avgArea`,
  `strictMono_edieArealFlow_avgArea`, `strictAntiOn_edieArealDensity_width`,
  `strictAntiOn_edieArealFlow_width`, `edieArealDensity_lt_edieDensity_iff`,
  `edieDensity_lt_edieArealDensity_iff`.
- `\eqref{eq:ka_oc1}`, `\eqref{eq:ka_oc2}`: `detectorFlow`, `harmonicSpaceMeanSpeed`,
  `detectorDensity`, `detectorArealDensity`, `detectorOccupancy`,
  `detectorDensity_eq_flow_div_harmonicSpeed`, `detectorOccupancy_eq_flow_formula`,
  `detectorOccupancy_eq_density_weighted_length`, `detectorOccupancy_eq_arealDensity_formula`,
  `detectorOccupancy_homogeneous_area`, `detectorOccupancy_homogeneous`,
  `strictMono_detectorOccupancy_width_scale`,
  `detectorOccupancy_lt_iff_width_lt_of_arealDensity_eq`.
- `\eqref{eq:ka_oa1}`: `detectorAreaOccupancy`, `detectorAreaOccupancy_eq_density_formula`,
  `detectorAreaOccupancy_eq_arealDensity_formula`,
  `detectorAreaOccupancy_div_arealDensity_indep_width`,
  `detectorAreaOccupancy_eq_of_arealDensity_eq`, `detectorAreaOccupancy_homogeneous`,
  `detectorArealDensity_lt_detectorAreaOccupancy_homogeneous`,
  `detectorArealDensity_lt_detectorAreaOccupancy_of_slower_larger`.
- Table `\label{tab:dimen}` and Section 3.1 data description: `Table1VehicleCategory`,
  `corridorWidth`, `table1Length`, `table1Width`, `table1Area`, `table1MaxSpeed`,
  `table1MinSpeed`, `table1Area_twoWheeler_lt_corridorWidth`, `table1Area_car_lt_corridorWidth`,
  `corridorWidth_lt_table1Area_truck`, `corridorWidth_lt_table1Area_bus`,
  `study_mix_mean_area_lt_corridorWidth`, `table1SampleCategory`, `table1SampleLength`,
  `table1SampleWidth`, `table1SampleSpeed`, `table1Sample_detector_relationships`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace ArealContinuumTraffic

/-! ### Section 2.1.3: Areal and conventional Edie traffic variables -/

/-- Conventional 2D Edie traffic density $k = (\sum_i dt_i) / A_{2D}$ over 2D area `area2D`. -/
def edieDensity (area2D : ℝ) {N : ℕ} (dt : Fin N → ℝ) : ℝ := (∑ i, dt i) / area2D
theorem edieDensity_def (area2D : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieDensity area2D dt = (∑ i, dt i) / area2D := by rfl
@[simp, grind =] theorem edieDensity_zero (area2D : ℝ) (N : ℕ) :
    edieDensity area2D (0 : Fin N → ℝ) = 0 := by simp [edieDensity_def]
@[simp, grind =] theorem edieDensity_zero_area {N : ℕ} (dt : Fin N → ℝ) :
    edieDensity 0 dt = 0 := by simp [edieDensity_def]
@[simp] theorem edieDensity_const (area2D : ℝ) (N : ℕ) (t : ℝ) :
    edieDensity area2D (fun _ : Fin N ↦ t) = (N : ℝ) * t / area2D := by simp [edieDensity_def]
@[simp, grind =] theorem edieDensity_smul (area2D r : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieDensity area2D (r • dt) = r * edieDensity area2D dt := by
  rw [edieDensity_def, edieDensity_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem edieDensity_const_mul (area2D r : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieDensity area2D (fun i ↦ r * dt i) = r * edieDensity area2D dt :=
  edieDensity_smul area2D r dt

/-- Conventional 2D Edie traffic flow $q = (\sum_i dx_i) / A_{2D}$ over 2D area `area2D`. -/
def edieFlow (area2D : ℝ) {N : ℕ} (dx : Fin N → ℝ) : ℝ := (∑ i, dx i) / area2D
theorem edieFlow_def (area2D : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieFlow area2D dx = (∑ i, dx i) / area2D := by rfl
@[simp, grind =] theorem edieFlow_zero (area2D : ℝ) (N : ℕ) :
    edieFlow area2D (0 : Fin N → ℝ) = 0 := by simp [edieFlow_def]
@[simp, grind =] theorem edieFlow_zero_area {N : ℕ} (dx : Fin N → ℝ) :
    edieFlow 0 dx = 0 := by simp [edieFlow_def]
@[simp] theorem edieFlow_const (area2D : ℝ) (N : ℕ) (x : ℝ) :
    edieFlow area2D (fun _ : Fin N ↦ x) = (N : ℝ) * x / area2D := by simp [edieFlow_def]
@[simp, grind =] theorem edieFlow_smul (area2D r : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieFlow area2D (r • dx) = r * edieFlow area2D dx := by
  rw [edieFlow_def, edieFlow_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem edieFlow_const_mul (area2D r : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieFlow area2D (fun i ↦ r * dx i) = r * edieFlow area2D dx :=
  edieFlow_smul area2D r dx

/-- Conventional Edie space-mean speed $v_s = (\sum_i dx_i) / (\sum_i dt_i)$ for `N` vehicles. -/
def edieSpaceMeanSpeed {N : ℕ} (dx dt : Fin N → ℝ) : ℝ := (∑ i, dx i) / (∑ i, dt i)
theorem edieSpaceMeanSpeed_def {N : ℕ} (dx dt : Fin N → ℝ) :
    edieSpaceMeanSpeed dx dt = (∑ i, dx i) / (∑ i, dt i) := by rfl
@[simp, grind =] theorem edieSpaceMeanSpeed_zero_left {N : ℕ} (dt : Fin N → ℝ) :
    edieSpaceMeanSpeed 0 dt = 0 := by simp [edieSpaceMeanSpeed_def]
@[simp, grind =] theorem edieSpaceMeanSpeed_zero_right {N : ℕ} (dx : Fin N → ℝ) :
    edieSpaceMeanSpeed dx 0 = 0 := by simp [edieSpaceMeanSpeed_def]
@[simp, grind =] theorem edieSpaceMeanSpeed_smul_left (r : ℝ) {N : ℕ} (dx dt : Fin N → ℝ) :
    edieSpaceMeanSpeed (r • dx) dt = r * edieSpaceMeanSpeed dx dt := by
  rw [edieSpaceMeanSpeed_def, edieSpaceMeanSpeed_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem edieSpaceMeanSpeed_const_mul_left (r : ℝ) {N : ℕ} (dx dt : Fin N → ℝ) :
    edieSpaceMeanSpeed (fun i ↦ r * dx i) dt = r * edieSpaceMeanSpeed dx dt :=
  edieSpaceMeanSpeed_smul_left r dx dt

/-- Generalized Edie areal density over `area2D * w` equals `(avgArea / w) * edieDensity`. -/
theorem edieArealDensity_eq_scale_edieDensity (area2D w avgArea : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieArealDensity (area2D * w) avgArea dt = (avgArea / w) * edieDensity area2D dt := by
  rw [edieArealDensity_def, edieDensity_def, div_mul_div_comm, mul_comm w area2D]
/-- Inverse density scaling (`w ≠ 0`, `avgArea ≠ 0`): `edieDensity = (w / avgArea) * k_a`. -/
theorem edieDensity_eq_scale_edieArealDensity {area2D w avgArea : ℝ}
    (hw : w ≠ 0) (havg : avgArea ≠ 0) {N : ℕ} (dt : Fin N → ℝ) :
    edieDensity area2D dt = (w / avgArea) * edieArealDensity (area2D * w) avgArea dt := by
  rw [edieArealDensity_eq_scale_edieDensity, ← mul_assoc, div_mul_div_comm, mul_comm w avgArea,
    div_self (mul_ne_zero havg hw), one_mul]
/-- Entry-boundary areal density for `n > 0` vehicles equals
`(meanVehicleArea e / w) * (n / dx)`. -/
theorem entryBoundaryArealDensity_eq_scale_count {dx w : ℝ} {n : ℕ} (hn : 0 < n)
    (e : Fin n → ℝ) :
    entryBoundaryArealDensity dx w e = (meanVehicleArea e / w) * ((n : ℝ) / dx) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [entryBoundaryArealDensity_def, meanVehicleArea_def, div_mul_div_comm,
    div_mul_cancel₀ _ hn', mul_comm w dx]

/-- Generalized Edie areal flow over `area2D * w` equals `(avgArea / w) * edieFlow`. -/
theorem edieArealFlow_eq_scale_edieFlow (area2D w avgArea : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieArealFlow (area2D * w) avgArea dx = (avgArea / w) * edieFlow area2D dx := by
  rw [edieArealFlow_def, edieFlow_def, div_mul_div_comm, mul_comm w area2D]
/-- Inverse flow scaling (`w ≠ 0`, `avgArea ≠ 0`): `edieFlow = (w / avgArea) * q_a`. -/
theorem edieFlow_eq_scale_edieArealFlow {area2D w avgArea : ℝ}
    (hw : w ≠ 0) (havg : avgArea ≠ 0) {N : ℕ} (dx : Fin N → ℝ) :
    edieFlow area2D dx = (w / avgArea) * edieArealFlow (area2D * w) avgArea dx := by
  rw [edieArealFlow_eq_scale_edieFlow, ← mul_assoc, div_mul_div_comm, mul_comm w avgArea,
    div_self (mul_ne_zero havg hw), one_mul]
/-- Entry-boundary areal flow for `m > 0` vehicles equals `(meanVehicleArea b / w) * (m / dt)`. -/
theorem entryBoundaryArealFlow_eq_scale_count {dt w : ℝ} {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) :
    entryBoundaryArealFlow dt w b = (meanVehicleArea b / w) * ((m : ℝ) / dt) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [entryBoundaryArealFlow_def, meanVehicleArea_def, div_mul_div_comm,
    div_mul_cancel₀ _ hm', mul_comm w dt]

/-- For `area2D ≠ 0`, `edieFlow area2D dx / edieDensity area2D dt = edieSpaceMeanSpeed dx dt`. -/
theorem edieFlow_div_edieDensity {area2D : ℝ} (harea2D : area2D ≠ 0) {N : ℕ}
    (dx dt : Fin N → ℝ) :
    edieFlow area2D dx / edieDensity area2D dt = edieSpaceMeanSpeed dx dt := by
  rw [edieFlow_def, edieDensity_def, edieSpaceMeanSpeed_def, div_div_div_cancel_right₀ harea2D]
/-- For `area2D ≠ 0`, `w ≠ 0`, `avgArea ≠ 0`, and `∑ i, dt i ≠ 0`, areal speed `q_a / k_a` over
`area2D * w` equals `edieFlow area2D dx / edieDensity area2D dt`. -/
theorem arealSpeed_edie_eq_edieFlow_div_edieDensity {area2D w avgArea : ℝ}
    (harea2D : area2D ≠ 0) (hw : w ≠ 0) (havg : avgArea ≠ 0) {N : ℕ}
    (dx dt : Fin N → ℝ) (hdt : ∑ i, dt i ≠ 0) :
    arealSpeed (edieArealFlow (area2D * w) avgArea dx)
      (edieArealDensity (area2D * w) avgArea dt) =
      edieFlow area2D dx / edieDensity area2D dt := by
  rw [arealSpeed_edie_eq_spaceMeanSpeed (mul_ne_zero harea2D hw) havg dx dt hdt,
    edieFlow_div_edieDensity harea2D, edieSpaceMeanSpeed_def]
/-- For `area2D ≠ 0`, `w ≠ 0`, `avgArea ≠ 0`, and `∑ i, dt i ≠ 0`, areal speed `q_a / k_a` over
`area2D * w` equals `edieSpaceMeanSpeed dx dt`. -/
theorem arealSpeed_edie_eq_edieSpaceMeanSpeed {area2D w avgArea : ℝ}
    (harea2D : area2D ≠ 0) (hw : w ≠ 0) (havg : avgArea ≠ 0) {N : ℕ}
    (dx dt : Fin N → ℝ) (hdt : ∑ i, dt i ≠ 0) :
    arealSpeed (edieArealFlow (area2D * w) avgArea dx)
      (edieArealDensity (area2D * w) avgArea dt) = edieSpaceMeanSpeed dx dt := by
  rw [arealSpeed_edie_eq_spaceMeanSpeed (mul_ne_zero harea2D hw) havg dx dt hdt,
    edieSpaceMeanSpeed_def]

/-- For `0 < w` and `0 < edieDensity area2D dt`, `edieArealDensity` is strictly increasing in
`avgArea`. -/
theorem strictMono_edieArealDensity_avgArea {area2D w : ℝ} {N : ℕ} {dt : Fin N → ℝ}
    (hw : 0 < w) (hk : 0 < edieDensity area2D dt) :
    StrictMono (fun avgArea ↦ edieArealDensity (area2D * w) avgArea dt) := by
  intro a₁ a₂ ha; dsimp only
  rw [edieArealDensity_eq_scale_edieDensity, edieArealDensity_eq_scale_edieDensity]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ha hw) hk
/-- For `0 < w` and `0 < edieFlow area2D dx`, `edieArealFlow` is strictly increasing in
`avgArea`. -/
theorem strictMono_edieArealFlow_avgArea {area2D w : ℝ} {N : ℕ} {dx : Fin N → ℝ}
    (hw : 0 < w) (hq : 0 < edieFlow area2D dx) :
    StrictMono (fun avgArea ↦ edieArealFlow (area2D * w) avgArea dx) := by
  intro a₁ a₂ ha; dsimp only
  rw [edieArealFlow_eq_scale_edieFlow, edieArealFlow_eq_scale_edieFlow]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ha hw) hq
/-- For `0 < avgArea` and `0 < edieDensity area2D dt`, `edieArealDensity` is strictly decreasing
in road width `w` on `Set.Ioi 0`. -/
theorem strictAntiOn_edieArealDensity_width {area2D avgArea : ℝ} {N : ℕ} {dt : Fin N → ℝ}
    (havg : 0 < avgArea) (hk : 0 < edieDensity area2D dt) :
    StrictAntiOn (fun w ↦ edieArealDensity (area2D * w) avgArea dt) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ _ hw; dsimp only
  rw [edieArealDensity_eq_scale_edieDensity, edieArealDensity_eq_scale_edieDensity]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left havg hw₁ hw) hk
/-- For `0 < avgArea` and `0 < edieFlow area2D dx`, `edieArealFlow` is strictly decreasing in road
width `w` on `Set.Ioi 0`. -/
theorem strictAntiOn_edieArealFlow_width {area2D avgArea : ℝ} {N : ℕ} {dx : Fin N → ℝ}
    (havg : 0 < avgArea) (hq : 0 < edieFlow area2D dx) :
    StrictAntiOn (fun w ↦ edieArealFlow (area2D * w) avgArea dx) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ _ hw; dsimp only
  rw [edieArealFlow_eq_scale_edieFlow, edieArealFlow_eq_scale_edieFlow]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left havg hw₁ hw) hq

/-- One-to-one baseline below `edieDensity` (`0 < w`, `0 < k`): `k_a < k ↔ avgArea < w`. -/
theorem edieArealDensity_lt_edieDensity_iff {area2D w avgArea : ℝ} {N : ℕ} {dt : Fin N → ℝ}
    (hw : 0 < w) (hk : 0 < edieDensity area2D dt) :
    edieArealDensity (area2D * w) avgArea dt < edieDensity area2D dt ↔ avgArea < w := by
  rw [edieArealDensity_eq_scale_edieDensity]
  nth_rw 2 [← one_mul (edieDensity area2D dt)]
  rw [mul_lt_mul_iff_left₀ hk, div_lt_one hw]
/-- One-to-one baseline above `edieDensity` (`0 < w`, `0 < k`): `k < k_a ↔ w < avgArea`. -/
theorem edieDensity_lt_edieArealDensity_iff {area2D w avgArea : ℝ} {N : ℕ} {dt : Fin N → ℝ}
    (hw : 0 < w) (hk : 0 < edieDensity area2D dt) :
    edieDensity area2D dt < edieArealDensity (area2D * w) avgArea dt ↔ w < avgArea := by
  rw [edieArealDensity_eq_scale_edieDensity]
  nth_rw 1 [← one_mul (edieDensity area2D dt)]
  rw [mul_lt_mul_iff_left₀ hk, one_lt_div hw]
/-- One-to-one baseline equality (`w ≠ 0`, `k ≠ 0`): `k_a = k ↔ avgArea = w`. -/
theorem edieArealDensity_eq_edieDensity_iff {area2D w avgArea : ℝ} {N : ℕ} {dt : Fin N → ℝ}
    (hw : w ≠ 0) (hk : edieDensity area2D dt ≠ 0) :
    edieArealDensity (area2D * w) avgArea dt = edieDensity area2D dt ↔ avgArea = w := by
  rw [edieArealDensity_eq_scale_edieDensity]
  nth_rw 2 [← one_mul (edieDensity area2D dt)]
  rw [mul_left_inj' hk, div_eq_one_iff_eq hw]

/-! ### Section 2.1.3: Point-detector occupancy and areal density -/

/-- Conventional point-detector flow $q = N / T$ for `N` vehicles observed over duration `T`. -/
def detectorFlow (T : ℝ) (N : ℕ) : ℝ := (N : ℝ) / T
theorem detectorFlow_def (T : ℝ) (N : ℕ) : detectorFlow T N = (N : ℝ) / T := by rfl
@[simp, grind =] theorem detectorFlow_zero_right (T : ℝ) : detectorFlow T 0 = 0 := by
  simp [detectorFlow_def]
@[simp, grind =] theorem detectorFlow_zero_left (N : ℕ) : detectorFlow 0 N = 0 := by
  simp [detectorFlow_def]

/-- Harmonic space-mean speed $v_s = N / \sum_i (1 / v_i)$ of `N` vehicles at spot speeds `v`. -/
def harmonicSpaceMeanSpeed {N : ℕ} (v : Fin N → ℝ) : ℝ := (N : ℝ) / ∑ i, (1 / v i)
theorem harmonicSpaceMeanSpeed_def {N : ℕ} (v : Fin N → ℝ) :
    harmonicSpaceMeanSpeed v = (N : ℝ) / ∑ i, (1 / v i) := by rfl
@[simp, grind =] theorem harmonicSpaceMeanSpeed_zero (N : ℕ) :
    harmonicSpaceMeanSpeed (0 : Fin N → ℝ) = 0 := by simp [harmonicSpaceMeanSpeed_def]
@[simp] theorem harmonicSpaceMeanSpeed_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    harmonicSpaceMeanSpeed (fun _ : Fin N ↦ c) = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [harmonicSpaceMeanSpeed_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_eq_div_div, div_self hN', one_div_one_div]
@[simp, grind =] theorem harmonicSpaceMeanSpeed_smul (r : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    harmonicSpaceMeanSpeed (r • v) = r * harmonicSpaceMeanSpeed v := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [harmonicSpaceMeanSpeed_def]
  · rw [harmonicSpaceMeanSpeed_def, harmonicSpaceMeanSpeed_def]
    have hsum : (∑ i, 1 / (r • v) i) = (1 / r) * ∑ i, 1 / v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]; field_simp [hr]

/-- Point-detector conventional density $k = (\sum_i (1 / v_i)) / T$ over duration `T`. -/
def detectorDensity (T : ℝ) {N : ℕ} (v : Fin N → ℝ) : ℝ := (∑ i, (1 / v i)) / T
theorem detectorDensity_def (T : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    detectorDensity T v = (∑ i, (1 / v i)) / T := by rfl
@[simp, grind =] theorem detectorDensity_zero (T : ℝ) (N : ℕ) :
    detectorDensity T (0 : Fin N → ℝ) = 0 := by simp [detectorDensity_def]
@[simp, grind =] theorem detectorDensity_zero_time {N : ℕ} (v : Fin N → ℝ) :
    detectorDensity 0 v = 0 := by simp [detectorDensity_def]

/-- Point-detector areal density $k_a = (\bar{a} / w) \, k$ over duration `T` and road width `w`. -/
def detectorArealDensity (T w : ℝ) {N : ℕ} (L B v : Fin N → ℝ) : ℝ :=
  (meanVehicleArea (fun i ↦ L i * B i) / w) * detectorDensity T v
theorem detectorArealDensity_def (T w : ℝ) {N : ℕ} (L B v : Fin N → ℝ) :
    detectorArealDensity T w L B v =
      (meanVehicleArea (fun i ↦ L i * B i) / w) * detectorDensity T v := by rfl
@[simp, grind =] theorem detectorArealDensity_zero_speed (T w : ℝ) {N : ℕ} (L B : Fin N → ℝ) :
    detectorArealDensity T w L B 0 = 0 := by simp [detectorArealDensity_def]
@[simp, grind =] theorem detectorArealDensity_zero_length (T w : ℝ) {N : ℕ} (B v : Fin N → ℝ) :
    detectorArealDensity T w 0 B v = 0 := by
  rw [detectorArealDensity_def]; simp only [Pi.zero_apply, zero_mul]
  change (meanVehicleArea (0 : Fin N → ℝ) / w) * detectorDensity T v = 0
  rw [meanVehicleArea_zero, zero_div, zero_mul]
@[simp, grind =] theorem detectorArealDensity_zero_width (T w : ℝ) {N : ℕ} (L v : Fin N → ℝ) :
    detectorArealDensity T w L 0 v = 0 := by
  rw [detectorArealDensity_def]; simp only [Pi.zero_apply, mul_zero]
  change (meanVehicleArea (0 : Fin N → ℝ) / w) * detectorDensity T v = 0
  rw [meanVehicleArea_zero, zero_div, zero_mul]

/-- Point-detector temporal occupancy $O_c = (\sum_i (L_i + d) / v_i) / T$ over detector length
`d` and duration `T`. -/
def detectorOccupancy (T d : ℝ) {N : ℕ} (L v : Fin N → ℝ) : ℝ := (∑ i, (L i + d) / v i) / T
theorem detectorOccupancy_def (T d : ℝ) {N : ℕ} (L v : Fin N → ℝ) :
    detectorOccupancy T d L v = (∑ i, (L i + d) / v i) / T := by rfl
@[simp, grind =] theorem detectorOccupancy_zero_speed (T d : ℝ) {N : ℕ} (L : Fin N → ℝ) :
    detectorOccupancy T d L 0 = 0 := by simp [detectorOccupancy_def]
@[simp, grind =] theorem detectorOccupancy_zero_time (d : ℝ) {N : ℕ} (L v : Fin N → ℝ) :
    detectorOccupancy 0 d L v = 0 := by simp [detectorOccupancy_def]

/-- Fundamental detector identity $k \cdot v_s = q$ when $\sum_i (1 / v_i) \neq 0$. -/
theorem detectorFlow_eq_density_mul_harmonicSpeed {N : ℕ} (T : ℝ) {v : Fin N → ℝ}
    (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorDensity T v * harmonicSpaceMeanSpeed v = detectorFlow T N := by
  rw [detectorDensity_def, harmonicSpaceMeanSpeed_def, detectorFlow_def, div_mul_div_comm,
    mul_comm _ (N : ℝ), mul_div_mul_right _ _ hv]
/-- Fundamental point-detector relation $k = q / v_s$ when `0 < N` and $\sum_i (1 / v_i) \neq 0$. -/
theorem detectorDensity_eq_flow_div_harmonicSpeed {N : ℕ} (hN : 0 < N) (T : ℝ) {v : Fin N → ℝ}
    (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorDensity T v = detectorFlow T N / harmonicSpaceMeanSpeed v := by
  have hvs : harmonicSpaceMeanSpeed v ≠ 0 := by
    rw [harmonicSpaceMeanSpeed_def]; exact div_ne_zero (Nat.cast_ne_zero.mpr hN.ne') hv
  exact (eq_div_iff hvs).mpr (detectorFlow_eq_density_mul_harmonicSpeed T hv)

/-- Flow-based decomposition of `detectorOccupancy` for `0 < N`. -/
theorem detectorOccupancy_eq_flow_formula {N : ℕ} (hN : 0 < N) (T d : ℝ) (L v : Fin N → ℝ) :
    detectorOccupancy T d L v =
      (detectorFlow T N / (N : ℝ)) * (∑ i, L i / v i) +
        d * detectorFlow T N * ((∑ i, (1 / v i)) / (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : (∑ i, (L i + d) / v i) = (∑ i, L i / v i) + d * ∑ i, 1 / v i := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg ((∑ i, L i / v i) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [detectorOccupancy_def, detectorFlow_def, hsplit]; field_simp [hN']
/-- Conventional-density weighted-length formula for `detectorOccupancy` (`T ≠ 0`,
`∑ i, (1 / v i) ≠ 0`). -/
theorem detectorOccupancy_eq_density_weighted_length {T : ℝ} (hT : T ≠ 0) (d : ℝ) {N : ℕ}
    (L : Fin N → ℝ) {v : Fin N → ℝ} (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorOccupancy T d L v =
      detectorDensity T v * ((∑ i, L i / v i) / ∑ i, (1 / v i)) + d * detectorDensity T v := by
  have hsplit : (∑ i, (L i + d) / v i) = (∑ i, L i / v i) + d * ∑ i, 1 / v i := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg ((∑ i, L i / v i) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [detectorOccupancy_def, detectorDensity_def, hsplit]; field_simp [hT, hv]
/-- Full mixed-traffic conversion between `detectorOccupancy` and `detectorArealDensity` (`0 < N`,
`T ≠ 0`, `w ≠ 0`, `∑ i, L i * B i ≠ 0`, `∑ i, (1 / v i) ≠ 0`). -/
theorem detectorOccupancy_eq_arealDensity_formula {N : ℕ} (hN : 0 < N) {T w : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hArea : ∑ i, L i * B i ≠ 0) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorOccupancy T d L v =
      detectorArealDensity T w L B v * w * (N : ℝ) / (∑ i, L i * B i) *
        ((∑ i, L i / v i) / (∑ i, (1 / v i)) + d) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [detectorOccupancy_eq_density_weighted_length hT d L hv, detectorArealDensity_def,
    meanVehicleArea_def, detectorDensity_def]
  field_simp [hN', hT, hw, hArea, hv]

/-- Homogeneous-stream reduction (area-ratio form) of `detectorOccupancy` (`L i = L₀`,
`B i = B₀`). -/
theorem detectorOccupancy_homogeneous_area {N : ℕ} (hN : 0 < N) {T w L₀ B₀ : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (hL₀ : L₀ ≠ 0) (hB₀ : B₀ ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hL : ∀ i, L i = L₀) (hB : ∀ i, B i = B₀) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorOccupancy T d L v =
      detectorArealDensity T w L B v * w / (L₀ * B₀) * (L₀ + d) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hArea_eq : (∑ i, L i * B i) = (N : ℝ) * (L₀ * B₀) := by simp [hL, hB]
  have hL_sum : (∑ i, L i / v i) = L₀ * ∑ i, 1 / v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hL i, mul_one_div]
  have hArea : ∑ i, L i * B i ≠ 0 := hArea_eq ▸ mul_ne_zero hN' (mul_ne_zero hL₀ hB₀)
  rw [detectorOccupancy_eq_arealDensity_formula hN hT hw d hArea hv, hArea_eq, hL_sum,
    mul_div_cancel_right₀ _ hv]
  field_simp [hN', hL₀, hB₀]
/-- Homogeneous-stream reduction (width-ratio form) of `detectorOccupancy`:
$O_c = k_a (w / B_0) (1 + d / L_0)$. -/
theorem detectorOccupancy_homogeneous {N : ℕ} (hN : 0 < N) {T w L₀ B₀ : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (hL₀ : L₀ ≠ 0) (hB₀ : B₀ ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hL : ∀ i, L i = L₀) (hB : ∀ i, B i = B₀) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorOccupancy T d L v =
      detectorArealDensity T w L B v * (w / B₀) * (1 + d / L₀) := by
  rw [detectorOccupancy_homogeneous_area hN hT hw hL₀ hB₀ d hL hB hv]; field_simp [hL₀, hB₀]

private lemma sum_area_pos {N : ℕ} (hN : 0 < N) {L B : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) : 0 < ∑ i, L i * B i :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hL i) (hB i))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
private lemma sum_inv_speed_pos {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    0 < ∑ i, (1 / v i) :=
  Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hv i))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
private lemma sum_len_div_speed_pos {N : ℕ} (hN : 0 < N) {L v : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hv : ∀ i, 0 < v i) : 0 < ∑ i, L i / v i :=
  Finset.sum_pos (fun i _ ↦ div_pos (hL i) (hv i))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
private lemma detectorArealDensity_pos {N : ℕ} (hN : 0 < N) {T w : ℝ} (hT : 0 < T) (hw : 0 < w)
    {L B v : Fin N → ℝ} (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) (hv : ∀ i, 0 < v i) :
    0 < detectorArealDensity T w L B v := by
  rw [detectorArealDensity_def, meanVehicleArea_def, detectorDensity_def]
  exact mul_pos (div_pos (div_pos (sum_area_pos hN hL hB) (Nat.cast_pos.mpr hN)) hw)
    (div_pos (sum_inv_speed_pos hN hv) hT)

/-- At fixed positive `kA`, positive `L`, `B`, `v`, and `0 ≤ d`, the mixed-traffic occupancy
conversion scales strictly linearly with road width `w`. -/
theorem strictMono_detectorOccupancy_width_scale {N : ℕ} (hN : 0 < N) {kA d : ℝ}
    (hkA : 0 < kA) (hd : 0 ≤ d) {L B v : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) (hv : ∀ i, 0 < v i) :
    StrictMono (fun w ↦ kA * w * (N : ℝ) / (∑ i, L i * B i) *
      ((∑ i, L i / v i) / (∑ i, (1 / v i)) + d)) := by
  intro w₁ w₂ hw; dsimp only
  have hfactor : 0 < kA * (N : ℝ) / (∑ i, L i * B i) *
      ((∑ i, L i / v i) / (∑ i, (1 / v i)) + d) :=
    mul_pos (div_pos (mul_pos hkA (Nat.cast_pos.mpr hN)) (sum_area_pos hN hL hB))
      (add_pos_of_pos_of_nonneg
        (div_pos (sum_len_div_speed_pos hN hL hv) (sum_inv_speed_pos hN hv)) hd)
  have hrew : ∀ w : ℝ, kA * w * (N : ℝ) / (∑ i, L i * B i) *
      ((∑ i, L i / v i) / (∑ i, (1 / v i)) + d) =
      w * (kA * (N : ℝ) / (∑ i, L i * B i) * ((∑ i, L i / v i) / (∑ i, (1 / v i)) + d)) :=
    fun _ ↦ by ring
  rw [hrew w₁, hrew w₂]; exact mul_lt_mul_of_pos_right hw hfactor
/-- Across two roadways of widths `w₁, w₂ > 0` carrying equal positive `detectorArealDensity` for
`(L, B, v)`, the wider road has strictly higher `detectorOccupancy` (`O_c₁ < O_c₂ ↔ w₁ < w₂`). -/
theorem detectorOccupancy_lt_iff_width_lt_of_arealDensity_eq {N : ℕ} (hN : 0 < N)
    {T₁ T₂ w₁ w₂ d : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hd : 0 ≤ d) {L B v : Fin N → ℝ} (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i)
    (hv : ∀ i, 0 < v i)
    (heq : detectorArealDensity T₁ w₁ L B v = detectorArealDensity T₂ w₂ L B v) :
    detectorOccupancy T₁ d L v < detectorOccupancy T₂ d L v ↔ w₁ < w₂ := by
  have hArea := (sum_area_pos hN hL hB).ne'
  have hv_ne := (sum_inv_speed_pos hN hv).ne'
  rw [detectorOccupancy_eq_arealDensity_formula hN hT₁.ne' hw₁.ne' d hArea hv_ne,
    detectorOccupancy_eq_arealDensity_formula hN hT₂.ne' hw₂.ne' d hArea hv_ne, ← heq]
  exact (strictMono_detectorOccupancy_width_scale hN
    (detectorArealDensity_pos hN hT₁ hw₁ hL hB hv) hd hL hB hv).lt_iff_lt

/-! ### Section 2.1.3: Area occupancy, road-width invariance, and Chebyshev lower bound -/

/-- Mixed-traffic area occupancy $ao = (\sum_i (L_i + d) B_i / v_i) / (T \, w)$ over duration `T`,
road width `w`, and detector length `d`. -/
def detectorAreaOccupancy (T w d : ℝ) {N : ℕ} (L B v : Fin N → ℝ) : ℝ :=
  (∑ i, (L i + d) * B i / v i) / (T * w)
theorem detectorAreaOccupancy_def (T w d : ℝ) {N : ℕ} (L B v : Fin N → ℝ) :
    detectorAreaOccupancy T w d L B v = (∑ i, (L i + d) * B i / v i) / (T * w) := by rfl
@[simp, grind =] theorem detectorAreaOccupancy_zero_speed (T w d : ℝ) {N : ℕ} (L B : Fin N → ℝ) :
    detectorAreaOccupancy T w d L B 0 = 0 := by simp [detectorAreaOccupancy_def]
@[simp, grind =] theorem detectorAreaOccupancy_zero_width_vec (T w d : ℝ) {N : ℕ}
    (L v : Fin N → ℝ) :
    detectorAreaOccupancy T w d L 0 v = 0 := by simp [detectorAreaOccupancy_def]
@[simp, grind =] theorem detectorAreaOccupancy_zero_time (w d : ℝ) {N : ℕ} (L B v : Fin N → ℝ) :
    detectorAreaOccupancy 0 w d L B v = 0 := by simp [detectorAreaOccupancy_def]
@[simp, grind =] theorem detectorAreaOccupancy_zero_roadWidth (T d : ℝ) {N : ℕ}
    (L B v : Fin N → ℝ) :
    detectorAreaOccupancy T 0 d L B v = 0 := by simp [detectorAreaOccupancy_def]

/-- Flow-based intermediate representation of `detectorAreaOccupancy` for `0 < N`. -/
theorem detectorAreaOccupancy_eq_flow_formula {N : ℕ} (hN : 0 < N) (T w d : ℝ)
    (L B v : Fin N → ℝ) :
    detectorAreaOccupancy T w d L B v =
      (∑ i, (L i + d) * B i / v i * (detectorFlow T N / (N : ℝ))) / w := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [detectorAreaOccupancy_def, detectorFlow_def, ← Finset.sum_mul, div_right_comm _ T (N : ℝ),
    div_self hN', div_mul_eq_div_div]; ring
/-- Conventional-density formula for `detectorAreaOccupancy` (`T ≠ 0`, `w ≠ 0`,
`∑ i, (1 / v i) ≠ 0`). -/
theorem detectorAreaOccupancy_eq_density_formula {T w : ℝ} (hT : T ≠ 0) (hw : w ≠ 0) (d : ℝ)
    {N : ℕ} (L B : Fin N → ℝ) {v : Fin N → ℝ} (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorAreaOccupancy T w d L B v =
      (detectorDensity T v / w) * ((∑ i, (L i + d) * B i / v i) / ∑ i, (1 / v i)) := by
  rw [detectorAreaOccupancy_def, detectorDensity_def]; field_simp [hT, hw, hv]
/-- Full mixed-traffic conversion between `detectorAreaOccupancy` and `detectorArealDensity`
(`0 < N`, `T ≠ 0`, `w ≠ 0`, `∑ i, L i * B i ≠ 0`, `∑ i, (1 / v i) ≠ 0`). -/
theorem detectorAreaOccupancy_eq_arealDensity_formula {N : ℕ} (hN : 0 < N) {T w : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hArea : ∑ i, L i * B i ≠ 0) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorAreaOccupancy T w d L B v =
      detectorArealDensity T w L B v * (N : ℝ) / (∑ i, L i * B i) *
        ((∑ i, L i * B i / v i) / (∑ i, (1 / v i)) +
          d * (∑ i, B i / v i) / (∑ i, (1 / v i))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : (∑ i, (L i + d) * B i / v i) =
      (∑ i, L i * B i / v i) + d * ∑ i, B i / v i := by
    have hterm : ∀ i, (L i + d) * B i / v i = L i * B i / v i + d * (B i / v i) := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [detectorAreaOccupancy_eq_density_formula hT hw d L B hv, detectorArealDensity_def,
    meanVehicleArea_def, detectorDensity_def, hsplit]
  field_simp [hN', hT, hw, hArea, hv]

/-- Road-width invariance of `detectorAreaOccupancy / detectorArealDensity`: the ratio depends
solely on `(L, B, v, d)` and is independent of road width `w` and duration `T`. -/
theorem detectorAreaOccupancy_div_arealDensity_indep_width {N : ℕ} (hN : 0 < N) {T w : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hArea : ∑ i, L i * B i ≠ 0) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorAreaOccupancy T w d L B v / detectorArealDensity T w L B v =
      (N : ℝ) / (∑ i, L i * B i) *
        ((∑ i, L i * B i / v i) / (∑ i, (1 / v i)) +
          d * (∑ i, B i / v i) / (∑ i, (1 / v i))) := by
  have hkA : detectorArealDensity T w L B v ≠ 0 := by
    rw [detectorArealDensity_def, meanVehicleArea_def, detectorDensity_def]
    exact mul_ne_zero (div_ne_zero (div_ne_zero hArea (Nat.cast_ne_zero.mpr hN.ne')) hw)
      (div_ne_zero hv hT)
  rw [detectorAreaOccupancy_eq_arealDensity_formula hN hT hw d hArea hv,
    mul_div_assoc (detectorArealDensity T w L B v), mul_assoc, mul_div_cancel_left₀ _ hkA]
/-- Across two roadways `(T₁, w₁)` and `(T₂, w₂)` carrying equal `detectorArealDensity` for
`(L, B, v)`, `detectorAreaOccupancy` is identical regardless of road width. -/
theorem detectorAreaOccupancy_eq_of_arealDensity_eq {N : ℕ} (hN : 0 < N)
    {T₁ T₂ w₁ w₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (d : ℝ)
    {L B v : Fin N → ℝ} (hArea : ∑ i, L i * B i ≠ 0) (hv : ∑ i, (1 / v i) ≠ 0)
    (heq : detectorArealDensity T₁ w₁ L B v = detectorArealDensity T₂ w₂ L B v) :
    detectorAreaOccupancy T₁ w₁ d L B v = detectorAreaOccupancy T₂ w₂ d L B v := by
  rw [detectorAreaOccupancy_eq_arealDensity_formula hN hT₁ hw₁ d hArea hv,
    detectorAreaOccupancy_eq_arealDensity_formula hN hT₂ hw₂ d hArea hv, heq]

/-- Homogeneous-stream reduction of `detectorAreaOccupancy`: $ao = k_a (1 + d / L_0)$. -/
theorem detectorAreaOccupancy_homogeneous {N : ℕ} (hN : 0 < N) {T w L₀ B₀ : ℝ}
    (hT : T ≠ 0) (hw : w ≠ 0) (hL₀ : L₀ ≠ 0) (hB₀ : B₀ ≠ 0) (d : ℝ) {L B v : Fin N → ℝ}
    (hL : ∀ i, L i = L₀) (hB : ∀ i, B i = B₀) (hv : ∑ i, (1 / v i) ≠ 0) :
    detectorAreaOccupancy T w d L B v = detectorArealDensity T w L B v * (1 + d / L₀) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hArea_eq : (∑ i, L i * B i) = (N : ℝ) * (L₀ * B₀) := by simp [hL, hB]
  have hLB_sum : (∑ i, L i * B i / v i) = L₀ * B₀ * ∑ i, 1 / v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hL i, hB i, mul_one_div]
  have hB_sum : (∑ i, B i / v i) = B₀ * ∑ i, 1 / v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hB i, mul_one_div]
  have hArea : ∑ i, L i * B i ≠ 0 := hArea_eq ▸ mul_ne_zero hN' (mul_ne_zero hL₀ hB₀)
  rw [detectorAreaOccupancy_eq_arealDensity_formula hN hT hw d hArea hv, hArea_eq, hLB_sum, hB_sum]
  field_simp [hN', hL₀, hB₀, hv]
/-- In homogeneous traffic with positive dimensions, speeds, and detector length `0 < d`,
`detectorAreaOccupancy` strictly exceeds `detectorArealDensity`. -/
theorem detectorArealDensity_lt_detectorAreaOccupancy_homogeneous {N : ℕ} (hN : 0 < N)
    {T w d L₀ B₀ : ℝ} (hT : 0 < T) (hw : 0 < w) (hd : 0 < d) (hL₀ : 0 < L₀) (hB₀ : 0 < B₀)
    {L B v : Fin N → ℝ} (hL : ∀ i, L i = L₀) (hB : ∀ i, B i = B₀) (hv : ∀ i, 0 < v i) :
    detectorArealDensity T w L B v < detectorAreaOccupancy T w d L B v := by
  have hkA := detectorArealDensity_pos hN hT hw (fun i ↦ (hL i).symm ▸ hL₀)
    (fun i ↦ (hB i).symm ▸ hB₀) hv
  rw [detectorAreaOccupancy_homogeneous hN hT.ne' hw.ne' hL₀.ne' hB₀.ne' d hL hB
    (sum_inv_speed_pos hN hv).ne']
  exact lt_mul_of_one_lt_right hkA (lt_add_of_pos_right 1 (div_pos hd hL₀))

private lemma one_le_slower_larger_ratio {N : ℕ} (hN : 0 < N) {L B v : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) (hv : ∀ i, 0 < v i)
    (hanti : ∀ i j, L i * B i ≤ L j * B j → v j ≤ v i) :
    1 ≤ (N : ℝ) / (∑ i, L i * B i) * ((∑ i, L i * B i / v i) / (∑ i, (1 / v i))) := by
  have hmono : Monovary (fun i ↦ 1 / v i) (fun i ↦ L i * B i) := fun i j hij ↦
    one_div_le_one_div_of_le (hv j) (hanti i j hij.le)
  have hcheb := hmono.sum_mul_sum_le_card_mul_sum
  simp only [Fintype.card_fin] at hcheb
  rw [div_mul_div_comm, one_le_div (mul_pos (sum_area_pos hN hL hB) (sum_inv_speed_pos hN hv)),
    mul_comm (∑ i, L i * B i)]
  exact hcheb.trans_eq (congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Non-strict Chebyshev mixed-traffic lower bound (`0 ≤ d`): when larger-area vehicles travel no
faster than smaller-area vehicles, `detectorArealDensity ≤ detectorAreaOccupancy`. -/
theorem detectorArealDensity_le_detectorAreaOccupancy_of_slower_larger {N : ℕ} (hN : 0 < N)
    {T w d : ℝ} (hT : 0 < T) (hw : 0 < w) (hd : 0 ≤ d) {L B v : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) (hv : ∀ i, 0 < v i)
    (hanti : ∀ i j, L i * B i ≤ L j * B j → v j ≤ v i) :
    detectorArealDensity T w L B v ≤ detectorAreaOccupancy T w d L B v := by
  have hA_pos := sum_area_pos hN hL hB
  have hS_pos := sum_inv_speed_pos hN hv
  have hratio := one_le_slower_larger_ratio hN hL hB hv hanti
  have hd_nonneg : 0 ≤ (N : ℝ) / (∑ i, L i * B i) *
      (d * (∑ i, B i / v i) / (∑ i, (1 / v i))) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) hA_pos.le)
      (div_nonneg (mul_nonneg hd (Finset.sum_nonneg fun i _ ↦ (div_pos (hB i) (hv i)).le))
        hS_pos.le)
  rw [detectorAreaOccupancy_eq_arealDensity_formula hN hT.ne' hw.ne' d hA_pos.ne' hS_pos.ne',
    mul_div_assoc (detectorArealDensity T w L B v), mul_assoc, mul_add]
  exact le_mul_of_one_le_right (detectorArealDensity_pos hN hT hw hL hB hv).le (by linarith)
/-- Strict Chebyshev mixed-traffic lower bound (`0 < d`): when larger-area vehicles travel no
faster than smaller-area vehicles (`L i * B i ≤ L j * B j → v j ≤ v i`), `detectorAreaOccupancy`
strictly exceeds `detectorArealDensity`. -/
theorem detectorArealDensity_lt_detectorAreaOccupancy_of_slower_larger {N : ℕ} (hN : 0 < N)
    {T w d : ℝ} (hT : 0 < T) (hw : 0 < w) (hd : 0 < d) {L B v : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hB : ∀ i, 0 < B i) (hv : ∀ i, 0 < v i)
    (hanti : ∀ i j, L i * B i ≤ L j * B j → v j ≤ v i) :
    detectorArealDensity T w L B v < detectorAreaOccupancy T w d L B v := by
  have hA_pos := sum_area_pos hN hL hB
  have hS_pos := sum_inv_speed_pos hN hv
  have hratio := one_le_slower_larger_ratio hN hL hB hv hanti
  have hd_pos : 0 < (N : ℝ) / (∑ i, L i * B i) *
      (d * (∑ i, B i / v i) / (∑ i, (1 / v i))) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hN) hA_pos)
      (div_pos (mul_pos hd (sum_len_div_speed_pos hN hB hv)) hS_pos)
  rw [detectorAreaOccupancy_eq_arealDensity_formula hN hT.ne' hw.ne' d hA_pos.ne' hS_pos.ne',
    mul_div_assoc (detectorArealDensity T w L B v), mul_assoc, mul_add]
  exact lt_mul_of_one_lt_right (detectorArealDensity_pos hN hT hw hL hB hv) (by linarith)
/-- Sharpness witness for `detectorArealDensity_lt_detectorAreaOccupancy_of_slower_larger`: if a
larger vehicle (`L = 10, B = 1, v = 100`) is much faster than a smaller vehicle (`L = 1, B = 1,
v = 1`) over `d = 1 / 100`, `detectorAreaOccupancy < detectorArealDensity`. -/
theorem detectorAreaOccupancy_lt_detectorArealDensity_fast_large_witness :
    let L : Fin 2 → ℝ := ![1, 10]
    let B : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, 100]
    (∀ i, 0 < L i) ∧ (∀ i, 0 < B i) ∧ (∀ i, 0 < v i) ∧
      detectorAreaOccupancy 1 1 (1 / 100) L B v < detectorArealDensity 1 1 L B v := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [detectorAreaOccupancy_def, detectorArealDensity_def, meanVehicleArea_def,
    detectorDensity_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-! ### Section 3.1 (Table 1): Concrete study vehicle characteristics -/

/-- The four physical vehicle categories observed on the six-lane divided Indian study corridors. -/
inductive Table1VehicleCategory
  /-- Motorized two-wheelers (`TW`). -/ | twoWheeler
  /-- Passenger cars (`Car`). -/ | car
  /-- Freight trucks (`Truck`). -/ | truck
  /-- Transit/intercity buses (`Bus`). -/ | bus
  deriving DecidableEq, Repr

/-- Exhaustive finite enumeration of `Table1VehicleCategory`. -/
instance : Fintype Table1VehicleCategory where
  elems := {.twoWheeler, .car, .truck, .bus}
  complete c := by cases c <;> simp

/-- Unidirectional carriageway width `10.5` m (`21 / 2`) of the six-lane divided study corridors. -/
def corridorWidth : ℝ := 21 / 2
@[simp, grind =] theorem corridorWidth_def : corridorWidth = 21 / 2 := by rfl
/-- Typical longitudinal vehicle length ($\mathrm{m}$) across `Table1VehicleCategory`. -/
def table1Length : Table1VehicleCategory → ℝ
  | .twoWheeler => 1.8 | .car => 4.7 | .truck => 8.4 | .bus => 10.5
@[simp, grind =] theorem table1Length_twoWheeler : table1Length .twoWheeler = 1.8 := by rfl
@[simp, grind =] theorem table1Length_car : table1Length .car = 4.7 := by rfl
@[simp, grind =] theorem table1Length_truck : table1Length .truck = 8.4 := by rfl
@[simp, grind =] theorem table1Length_bus : table1Length .bus = 10.5 := by rfl
/-- Typical lateral vehicle width ($\mathrm{m}$) across `Table1VehicleCategory`. -/
def table1Width : Table1VehicleCategory → ℝ
  | .twoWheeler => 0.6 | .car => 1.7 | .truck => 2.5 | .bus => 2.5
@[simp, grind =] theorem table1Width_twoWheeler : table1Width .twoWheeler = 0.6 := by rfl
@[simp, grind =] theorem table1Width_car : table1Width .car = 1.7 := by rfl
@[simp, grind =] theorem table1Width_truck : table1Width .truck = 2.5 := by rfl
@[simp, grind =] theorem table1Width_bus : table1Width .bus = 2.5 := by rfl
/-- Projected rectangular vehicle footprint area ($\mathrm{m}^2$) across `Table1VehicleCategory`. -/
def table1Area (c : Table1VehicleCategory) : ℝ := table1Length c * table1Width c
theorem table1Area_def (c : Table1VehicleCategory) :
    table1Area c = table1Length c * table1Width c := by rfl
/-- Maximum observed vehicle speed ($\mathrm{km}/\mathrm{hr}$) across `Table1VehicleCategory`. -/
def table1MaxSpeed : Table1VehicleCategory → ℝ
  | .twoWheeler => 65 | .car => 65 | .truck => 45 | .bus => 50
@[simp, grind =] theorem table1MaxSpeed_twoWheeler : table1MaxSpeed .twoWheeler = 65 := by rfl
@[simp, grind =] theorem table1MaxSpeed_car : table1MaxSpeed .car = 65 := by rfl
@[simp, grind =] theorem table1MaxSpeed_truck : table1MaxSpeed .truck = 45 := by rfl
@[simp, grind =] theorem table1MaxSpeed_bus : table1MaxSpeed .bus = 50 := by rfl
/-- Minimum observed vehicle speed ($\mathrm{km}/\mathrm{hr}$) across `Table1VehicleCategory`. -/
def table1MinSpeed : Table1VehicleCategory → ℝ
  | .twoWheeler => 5 | .car => 3 | .truck => 3 | .bus => 3
@[simp, grind =] theorem table1MinSpeed_twoWheeler : table1MinSpeed .twoWheeler = 5 := by rfl
@[simp, grind =] theorem table1MinSpeed_car : table1MinSpeed .car = 3 := by rfl
@[simp, grind =] theorem table1MinSpeed_truck : table1MinSpeed .truck = 3 := by rfl
@[simp, grind =] theorem table1MinSpeed_bus : table1MinSpeed .bus = 3 := by rfl

/-- Every category in `Table1VehicleCategory` has positive dimensions, area, and
`0 < vMin < vMax`. -/
theorem table1_positive_bounds (c : Table1VehicleCategory) :
    0 < table1Length c ∧ 0 < table1Width c ∧ 0 < table1Area c ∧
      0 < table1MinSpeed c ∧ table1MinSpeed c < table1MaxSpeed c := by
  cases c <;> norm_num [table1Area]
/-- Strict vehicle footprint area ordering `twoWheeler < car < truck < bus`. -/
theorem table1Area_strict_order :
    table1Area .twoWheeler < table1Area .car ∧
      table1Area .car < table1Area .truck ∧ table1Area .truck < table1Area .bus := by
  norm_num [table1Area]
/-- Two-wheeler area (`1.08` $\mathrm{m}^2$) is strictly below `corridorWidth` (`10.5` m). -/
theorem table1Area_twoWheeler_lt_corridorWidth : table1Area .twoWheeler < corridorWidth := by
  norm_num [table1Area, corridorWidth]
/-- Passenger car area (`7.99` $\mathrm{m}^2$) is strictly below `corridorWidth` (`10.5` m). -/
theorem table1Area_car_lt_corridorWidth : table1Area .car < corridorWidth := by
  norm_num [table1Area, corridorWidth]
/-- Truck area (`21` $\mathrm{m}^2$) strictly exceeds `corridorWidth` (`10.5` m). -/
theorem corridorWidth_lt_table1Area_truck : corridorWidth < table1Area .truck := by
  norm_num [table1Area, corridorWidth]
/-- Bus area (`26.25` $\mathrm{m}^2$) strictly exceeds `corridorWidth` (`10.5` m). -/
theorem corridorWidth_lt_table1Area_bus : corridorWidth < table1Area .bus := by
  norm_num [table1Area, corridorWidth]

/-- Under the observed study composition lower shares (`0.33 ≤ pTW`, `0.45 ≤ pCar`, `0 ≤ pTruck`,
`pTW + pCar + pTruck + pBus = 1`), the weighted mean vehicle area lies strictly below
`corridorWidth`, implying `k_a < k` whenever conventional density is positive. -/
theorem study_mix_mean_area_lt_corridorWidth {pTW pCar pTruck pBus : ℝ}
    (hpTW : 33 / 100 ≤ pTW) (hpCar : 45 / 100 ≤ pCar) (hpTruck : 0 ≤ pTruck)
    (hsum : pTW + pCar + pTruck + pBus = 1) :
    pTW * table1Area .twoWheeler + pCar * table1Area .car +
      pTruck * table1Area .truck + pBus * table1Area .bus < corridorWidth := by
  norm_num [table1Area, corridorWidth] at *; linarith

/-- Representative 4-vehicle mixed detector sample `[twoWheeler, car, truck, bus]`. -/
def table1SampleCategory : Fin 4 → Table1VehicleCategory
  | 0 => .twoWheeler | 1 => .car | 2 => .truck | 3 => .bus
@[simp, grind =] theorem table1SampleCategory_zero : table1SampleCategory 0 = .twoWheeler := by rfl
@[simp, grind =] theorem table1SampleCategory_one : table1SampleCategory 1 = .car := by rfl
@[simp, grind =] theorem table1SampleCategory_two : table1SampleCategory 2 = .truck := by rfl
@[simp, grind =] theorem table1SampleCategory_three : table1SampleCategory 3 = .bus := by rfl
/-- Lengths ($\mathrm{m}$) of the representative 4-vehicle mixed detector sample. -/
def table1SampleLength (i : Fin 4) : ℝ := table1Length (table1SampleCategory i)
theorem table1SampleLength_def (i : Fin 4) :
    table1SampleLength i = table1Length (table1SampleCategory i) := by rfl
/-- Widths ($\mathrm{m}$) of the representative 4-vehicle mixed detector sample. -/
def table1SampleWidth (i : Fin 4) : ℝ := table1Width (table1SampleCategory i)
theorem table1SampleWidth_def (i : Fin 4) :
    table1SampleWidth i = table1Width (table1SampleCategory i) := by rfl
/-- Spot speeds `[55, 50, 40, 35]` ($\mathrm{km}/\mathrm{hr}$) of the 4-vehicle mixed sample. -/
def table1SampleSpeed : Fin 4 → ℝ | 0 => 55 | 1 => 50 | 2 => 40 | 3 => 35
@[simp, grind =] theorem table1SampleSpeed_zero : table1SampleSpeed 0 = 55 := by rfl
@[simp, grind =] theorem table1SampleSpeed_one : table1SampleSpeed 1 = 50 := by rfl
@[simp, grind =] theorem table1SampleSpeed_two : table1SampleSpeed 2 = 40 := by rfl
@[simp, grind =] theorem table1SampleSpeed_three : table1SampleSpeed 3 = 35 := by rfl

/-- Every vehicle in the 4-vehicle sample travels within its `[table1MinSpeed, table1MaxSpeed]`
observed speed range. -/
theorem table1Sample_speed_mem_observed_range (i : Fin 4) :
    table1MinSpeed (table1SampleCategory i) ≤ table1SampleSpeed i ∧
      table1SampleSpeed i ≤ table1MaxSpeed (table1SampleCategory i) := by
  fin_cases i <;>
    norm_num [table1SampleCategory, table1SampleSpeed, table1MinSpeed, table1MaxSpeed]
/-- Larger-area vehicles in the 4-vehicle mixed sample travel at no higher speed than smaller-area
vehicles. -/
theorem table1Sample_slower_larger (i j : Fin 4)
    (hij : table1SampleLength i * table1SampleWidth i ≤
      table1SampleLength j * table1SampleWidth j) :
    table1SampleSpeed j ≤ table1SampleSpeed i := by
  fin_cases i <;> fin_cases j <;> revert hij <;>
    norm_num [table1SampleLength, table1SampleWidth, table1SampleCategory, table1Length,
      table1Width, table1SampleSpeed]

/-- Joint concrete verification on the 4-vehicle mixed detector sample across `corridorWidth` for
any `0 < T` and `0 < d`: all positivity, nonvanishing, and Chebyshev hypotheses hold simultaneously
with the `detectorOccupancy` formula, the `detectorAreaOccupancy` formula, and
`detectorArealDensity < detectorAreaOccupancy`. -/
theorem table1Sample_detector_relationships {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    (0 < corridorWidth ∧
      (∀ i, 0 < table1SampleLength i) ∧ (∀ i, 0 < table1SampleWidth i) ∧
      (∀ i, 0 < table1SampleSpeed i) ∧
      (∑ i, table1SampleLength i * table1SampleWidth i ≠ 0) ∧
      (∑ i, (1 / table1SampleSpeed i) ≠ 0)) ∧
    detectorOccupancy T d table1SampleLength table1SampleSpeed =
      detectorArealDensity T corridorWidth table1SampleLength table1SampleWidth
          table1SampleSpeed * corridorWidth * (4 : ℕ) /
        (∑ i, table1SampleLength i * table1SampleWidth i) *
        ((∑ i, table1SampleLength i / table1SampleSpeed i) /
          (∑ i, (1 / table1SampleSpeed i)) + d) ∧
    detectorAreaOccupancy T corridorWidth d table1SampleLength table1SampleWidth
        table1SampleSpeed =
      detectorArealDensity T corridorWidth table1SampleLength table1SampleWidth
          table1SampleSpeed * (4 : ℕ) /
        (∑ i, table1SampleLength i * table1SampleWidth i) *
        ((∑ i, table1SampleLength i * table1SampleWidth i / table1SampleSpeed i) /
          (∑ i, (1 / table1SampleSpeed i)) +
          d * (∑ i, table1SampleWidth i / table1SampleSpeed i) /
            (∑ i, (1 / table1SampleSpeed i))) ∧
    detectorArealDensity T corridorWidth table1SampleLength table1SampleWidth
        table1SampleSpeed <
      detectorAreaOccupancy T corridorWidth d table1SampleLength table1SampleWidth
        table1SampleSpeed := by
  have hN : 0 < 4 := by decide
  have hw : 0 < corridorWidth := by norm_num [corridorWidth]
  have hL : ∀ i, 0 < table1SampleLength i := fun i ↦ by
    fin_cases i <;> norm_num [table1SampleLength, table1SampleCategory, table1Length]
  have hB : ∀ i, 0 < table1SampleWidth i := fun i ↦ by
    fin_cases i <;> norm_num [table1SampleWidth, table1SampleCategory, table1Width]
  have hv : ∀ i, 0 < table1SampleSpeed i := fun i ↦ by
    fin_cases i <;> norm_num [table1SampleSpeed]
  have hArea := (sum_area_pos hN hL hB).ne'
  have hv_sum := (sum_inv_speed_pos hN hv).ne'
  refine ⟨⟨hw, hL, hB, hv, hArea, hv_sum⟩,
    detectorOccupancy_eq_arealDensity_formula hN hT.ne' hw.ne' d hArea hv_sum,
    detectorAreaOccupancy_eq_arealDensity_formula hN hT.ne' hw.ne' d hArea hv_sum,
    detectorArealDensity_lt_detectorAreaOccupancy_of_slower_larger hN hT hw hd hL hB hv
      table1Sample_slower_larger⟩

end ArealContinuumTraffic

end
end
