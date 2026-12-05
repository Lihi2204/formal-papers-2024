module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Martínez, J. Vidarte, and J. L. Zapata,
"Modeling and dynamics near irregular elongated asteroids", arXiv:2411.14240 (v1),
https://arxiv.org/abs/2411.14240. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gravitational Potential of a Straight Segment with Linear Density

This module formalizes the geometric setup, mass and center-of-mass formulas, density-positivity
bounds, and gravitational potential integrals for a non-homogeneous straight segment of length
`2 * L` with linear mass density in three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `linearSegmentDensity`, `centeredSegment`, `segmentTotalMass`,
  `segmentCenterOfMassX`, `segmentCenterOfMass`: the linear density
  `σ(x) = α * x + β`, centered segment `[-L, L] × {0} × {0}`, total mass, and center of mass in the
  inertial centered frame `{O; x, y, z}`.
* `segmentTotalMass_eq`, `segmentCenterOfMassX_eq`,
  `segmentCenterOfMass_eq`, `forall_mem_Icc_linearSegmentDensity_pos_iff`,
  `linearSegment_mass_center_slope_bounds`: closed-form formulas `M = 2 * L * β`,
  `c̄ = 2 * α * L ^ 3 / (3 * M)`, and necessary and sufficient slope bounds
  `-(M / (2 * L ^ 2)) < α ∧ α < M / (2 * L ^ 2)` for strict positivity of `σ` on `[-L, L]`.
* `comSegment`, `comLinearDensity`, `comRightEndpoint`,
  `comLeftEndpoint`, `comDistRight`, `comDistLeft`,
  `comDistRight_nonneg`, `comDistLeft_nonneg`, `comDistRight_sq`,
  `comDistLeft_sq`: the translated segment, linear density, endpoints, and endpoint
  distances `r₁, r₂` in the center-of-mass frame `{O; u, v, w}`, together with
  orientation-reversal invariance (`comLinearDensity_neg`) and the strict triangle
  inequality `2 * L < r₁ + r₂` off the segment
  (`two_mul_lt_comDistRight_add_comDistLeft`).
* `segmentLineIntegralPotential`, `segmentParamIntegral`,
  `segmentEndpointPotential`, `segmentClosedFormPotential`: the Newtonian line
  integral potential, the normalized `[0, 1]` parameter integral, and the closed-form potential in
  terms of `r₁` and `r₂`.
* `segmentParamIntegral_eq_closedForm`,
  `segmentLineIntegralPotential_eq_endpointPotential_swap`,
  `segmentEndpointPotential_swap_eq_neg_alpha`,
  `segmentLineIntegralPotential_eq_closedForm_neg_alpha`,
  `segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero`,
  `segmentEndpointPotential_isometry_eq`,
  `segmentClosedFormPotential_isometry_eq`: exact evaluation of both integrals off the
  segment, agreement in the homogeneous case `α = 0`, and invariance under rigid transformations.
* `exists_segmentLineIntegralPotential_ne_closedForm`: explicit witness satisfying all
  physical positivity and center-of-mass hypotheses for which the line-integral potential and the
  closed-form expression take distinct values.

## Source correspondence

* Section 2 (Potential of a straight segment with linear density,
  `StraightSementLinearDensityEnvio.tex`, lines 129–183):
  - Centered-frame setup and Proposition 2.1 (lines 131–147): `linearSegmentDensity`,
    `centeredSegment`, `centeredSegment_eq_segment`,
    `segmentTotalMass_eq`, `segmentCenterOfMassX_eq`,
    `segmentCenterOfMass_eq`, `forall_mem_Icc_linearSegmentDensity_pos_iff`,
    `linearSegment_mass_center_slope_bounds`.
  - Remark 1 (lines 156–159): `comLinearDensity_neg`.
  - Endpoint distances (eq. (1), lines 162–164): `comDistRight`, `comDistLeft`,
    `comDistRight_eq_dist`, `comDistLeft_eq_dist`,
    `two_mul_lt_comDistRight_add_comDistLeft`.
  - Line-integral potential (eq. (2), lines 166–169): `segmentLineIntegralPotential`,
    `intervalIntegrable_comLinearDensity_div_norm`,
    `segmentLineIntegralPotential_eq_endpointPotential_swap`.
  - Reparametrized `[0, 1]` integral and closed-form potential (eqs. (3)–(4),
    lines 171–183): `segmentParamIntegral`,
    `segmentEndpointPotential`, `segmentClosedFormPotential`,
    `segmentParamIntegral_eq_closedForm`,
    `segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero`,
    `segmentEndpointPotential_isometry_eq`,
    `segmentClosedFormPotential_isometry_eq`.

## Formalization notes

* **Section 2, passage from equation (2) to equations (3)–(4) (`arXiv:2411.14240v1`, lines
  166–181)**: In reparametrizing the line integral (eq. 2), the affine coordinate change
  `u = 2 * L * s - L - c̄` maps `s = 0` to the left endpoint `E₂ = (-L - c̄, 0, 0)` (distance `r₂`)
  and `s = 1` to the right endpoint `E₁ = (L - c̄, 0, 0)` (distance `r₁`), whereas the denominator
  expansion `|PQ| = √(r₁² + s² r₁₂² + 2 s r₁ r₁₂)` in eq. (3) starts at `E₁` (`s = 0`, distance
  `r₁`) and ends at `E₂` (`s = 1`, distance `r₂`). Consequently, eq. (3) evaluates to eq. (4)
  (`segmentParamIntegral_eq_closedForm`), while the line integral in eq. (2) evaluates to
  the same closed form with `(r₁, r₂)` swapped, equivalently with slope `-α`
  (`segmentLineIntegralPotential_eq_endpointPotential_swap`,
  `segmentLineIntegralPotential_eq_closedForm_neg_alpha`). The two expressions agree when
  `α = 0` (`segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero`), and
  `exists_segmentLineIntegralPotential_ne_closedForm` exhibits a concrete physical
  configuration with `α > 0` where they differ.
-/

public section

namespace Papers.arxiv_2411_14240

/-! ### Inertial centered frame and mass-distribution parameters -/

/-- Linear mass density `σ(x) = α * x + β` along a straight segment centered at the origin. -/
def linearSegmentDensity (α β x : ℝ) : ℝ :=
  α * x + β

/-- Function-level defining equation for `linearSegmentDensity`. -/
theorem linearSegmentDensity_def (α β : ℝ) :
    linearSegmentDensity α β = fun x ↦ α * x + β := by rfl

@[simp]
theorem linearSegmentDensity_apply (α β x : ℝ) :
    linearSegmentDensity α β x = α * x + β := by rfl

/-- The straight segment `[-L, L] × {0} × {0}` in `ℝ³` centered at the origin along the
first coordinate axis. -/
def centeredSegment (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Set.Icc (-L) L ∧ q 1 = 0 ∧ q 2 = 0}

/-- Defining equation for `centeredSegment`. -/
theorem centeredSegment_def (L : ℝ) :
    centeredSegment L = {q | q 0 ∈ Set.Icc (-L) L ∧ q 1 = 0 ∧ q 2 = 0} := by rfl

@[simp]
theorem mem_centeredSegment_iff {L : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ centeredSegment L ↔ q 0 ∈ Set.Icc (-L) L ∧ q 1 = 0 ∧ q 2 = 0 := by rfl

/-- For `0 ≤ L`, `centeredSegment L` coincides with the affine Euclidean segment between
`(-L, 0, 0)` and `(L, 0, 0)`. -/
theorem centeredSegment_eq_segment {L : ℝ} (hL : 0 ≤ L) :
    centeredSegment L = segment ℝ !₂[-L, 0, 0] !₂[L, 0, 0] := by
  ext q
  simp only [mem_centeredSegment_iff, Set.mem_Icc, segment_eq_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hq1, hq2⟩
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · have hq0 : q 0 = 0 := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i
      fin_cases i
      · simp [hq0]
      · simpa using hq1.symm
      · simpa using hq2.symm
    · refine ⟨(q 0 + L) / (2 * L), ⟨div_nonneg (by linarith) (by positivity), ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith
      · ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
            Matrix.cons_val_zero, smul_eq_mul]
          field_simp [hLpos.ne']
          ring
        · simp [hq1]
        · simp [hq2]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, mul_zero, add_zero, and_true]
    constructor <;> nlinarith

/-- Total mass `M = ∫_{-L}^L σ(x) dx` of the centered straight segment with linear density. -/
noncomputable def segmentTotalMass (α β L : ℝ) : ℝ :=
  ∫ x in (-L)..L, linearSegmentDensity α β x

/-- Defining equation for `segmentTotalMass`. -/
theorem segmentTotalMass_def (α β L : ℝ) :
    segmentTotalMass α β L = ∫ x in (-L)..L, linearSegmentDensity α β x := by
  rfl

/-- First coordinate `c̄ = M⁻¹ * ∫_{-L}^L x * σ(x) dx` of the center of mass in the centered
inertial frame. -/
noncomputable def segmentCenterOfMassX (α β L M : ℝ) : ℝ :=
  M⁻¹ * ∫ x in (-L)..L, x * linearSegmentDensity α β x

/-- Defining equation for `segmentCenterOfMassX`. -/
theorem segmentCenterOfMassX_def (α β L M : ℝ) :
    segmentCenterOfMassX α β L M = M⁻¹ * ∫ x in (-L)..L, x * linearSegmentDensity α β x := by
  rfl

/-- Center-of-mass position `(c̄, 0, 0)` of the straight segment in the centered inertial frame. -/
noncomputable def segmentCenterOfMass (α β L M : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[segmentCenterOfMassX α β L M, 0, 0]

/-- Defining equation for `segmentCenterOfMass`. -/
theorem segmentCenterOfMass_def (α β L M : ℝ) :
    segmentCenterOfMass α β L M = !₂[segmentCenterOfMassX α β L M, 0, 0] := by
  rfl

/-- The linear density `x ↦ α * x + β` is interval-integrable on `(-L)..L`. -/
theorem intervalIntegrable_linearSegmentDensity (α β L : ℝ) :
    IntervalIntegrable (linearSegmentDensity α β) MeasureTheory.volume (-L) L := by
  rw [linearSegmentDensity_def]
  exact Continuous.intervalIntegrable (by fun_prop) (-L) L

/-- The first-moment integrand `x ↦ x * (α * x + β)` is interval-integrable on `(-L)..L`. -/
theorem intervalIntegrable_mul_linearSegmentDensity (α β L : ℝ) :
    IntervalIntegrable (fun x ↦ x * linearSegmentDensity α β x) MeasureTheory.volume (-L) L := by
  simp only [linearSegmentDensity_apply]
  exact Continuous.intervalIntegrable (by fun_prop) (-L) L

/-- Closed-form total mass `M = 2 * L * β` of a straight segment of length `2 * L` with linear
density `σ(x) = α * x + β`. -/
theorem segmentTotalMass_eq (α β L : ℝ) :
    segmentTotalMass α β L = 2 * L * β := by
  rw [segmentTotalMass_def]
  have hderiv : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt (fun t ↦ α * t ^ 2 / 2 + β * t) (linearSegmentDensity α β x) x := by
    intro x _
    simp only [linearSegmentDensity_apply]
    exact ((((hasDerivAt_pow 2 x).const_mul α).div_const 2).fun_add
      ((hasDerivAt_id' x).const_mul β)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_linearSegmentDensity α β L)]
  ring

/-- Closed-form first coordinate `c̄ = 2 * α * L ^ 3 / (3 * M)` of the center of mass of a
straight segment with nonzero total mass `M`. -/
theorem segmentCenterOfMassX_eq {α β L M : ℝ} (hM : M ≠ 0) :
    segmentCenterOfMassX α β L M = 2 * α * L ^ 3 / (3 * M) := by
  rw [segmentCenterOfMassX_def]
  have hderiv : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt (fun t ↦ α * t ^ 3 / 3 + β * t ^ 2 / 2)
        (x * linearSegmentDensity α β x) x := by
    intro x _
    simp only [linearSegmentDensity_apply]
    exact ((((hasDerivAt_pow 3 x).const_mul α).div_const 3).fun_add
      (((hasDerivAt_pow 2 x).const_mul β).div_const 2)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_mul_linearSegmentDensity α β L)]
  field_simp [hM]
  ring

/-- Closed-form center of mass `(2 * α * L ^ 3 / (3 * M), 0, 0)` of a straight segment with
nonzero total mass `M`. -/
theorem segmentCenterOfMass_eq {α β L M : ℝ} (hM : M ≠ 0) :
    segmentCenterOfMass α β L M = !₂[2 * α * L ^ 3 / (3 * M), 0, 0] := by
  rw [segmentCenterOfMass_def, segmentCenterOfMassX_eq hM]

/-- For `0 < L`, `0 < M`, and `β = M / (2 * L)`, the linear density `σ(x) = α * x + β` is strictly
positive throughout `[-L, L]` if and only if `-(M / (2 * L ^ 2)) < α ∧ α < M / (2 * L ^ 2)`. -/
theorem forall_mem_Icc_linearSegmentDensity_pos_iff {α β L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hβ : β = M / (2 * L)) :
    (∀ x ∈ Set.Icc (-L) L, 0 < linearSegmentDensity α β x) ↔
      -(M / (2 * L ^ 2)) < α ∧ α < M / (2 * L ^ 2) := by
  subst hβ
  have h2L : (0 : ℝ) < 2 * L := by positivity
  have h2L2 : (0 : ℝ) < 2 * L ^ 2 := by positivity
  constructor
  · intro h
    have hposL : 0 < α * L + M / (2 * L) := by simpa using h L ⟨by linarith, le_rfl⟩
    have hnegL : 0 < α * (-L) + M / (2 * L) := by simpa using h (-L) ⟨le_rfl, by linarith⟩
    constructor
    · rw [← neg_div, div_lt_iff₀ h2L2]
      have hmul : 0 < (α * L + M / (2 * L)) * (2 * L) := mul_pos hposL h2L
      have heq : (α * L + M / (2 * L)) * (2 * L) = α * (2 * L ^ 2) + M := by field_simp [hL.ne']
      linarith
    · rw [lt_div_iff₀ h2L2]
      have hmul : 0 < (α * (-L) + M / (2 * L)) * (2 * L) := mul_pos hnegL h2L
      have heq : (α * (-L) + M / (2 * L)) * (2 * L) = -α * (2 * L ^ 2) + M := by
        field_simp [hL.ne']
      linarith
  · rintro ⟨hlo, hhi⟩ x ⟨hxlo, hxhi⟩
    simp only [linearSegmentDensity_apply]
    have hlo' : -M < α * (2 * L ^ 2) := by rwa [← neg_div, div_lt_iff₀ h2L2] at hlo
    have hhi' : α * (2 * L ^ 2) < M := by
      rwa [lt_div_iff₀ h2L2] at hhi
    have hmid : 0 < M / (2 * L) := div_pos hM h2L
    suffices hprod : 0 < (α * x + M / (2 * L)) * (2 * L) by
      exact pos_of_mul_pos_left hprod h2L.le
    have heq : (α * x + M / (2 * L)) * (2 * L) = 2 * L * α * x + M := by
      field_simp [hL.ne']
    rw [heq]
    rcases le_or_gt 0 α with hα | hα
    · have h1 : α * (-L) ≤ α * x := mul_le_mul_of_nonneg_left hxlo hα
      nlinarith [hmid]
    · have h1 : α * x ≥ α * L := mul_le_mul_of_nonpos_left hxhi hα.le
      nlinarith [hmid]

/-- Combined mass, center-of-mass, and density-slope bounds for a straight segment of half-length
`0 < L` whose linear density `σ(x) = α * x + β` is strictly positive on `[-L, L]`. -/
theorem linearSegment_mass_center_slope_bounds {α β L M : ℝ} (hL : 0 < L)
    (hM : M = segmentTotalMass α β L)
    (hσ : ∀ x ∈ Set.Icc (-L) L, 0 < linearSegmentDensity α β x) :
    M = 2 * L * β ∧
      segmentCenterOfMass α β L M = !₂[2 * α * L ^ 3 / (3 * M), 0, 0] ∧
      (-(M / (2 * L ^ 2)) < α ∧ α < M / (2 * L ^ 2)) := by
  have hM_val : M = 2 * L * β := hM.trans (segmentTotalMass_eq α β L)
  have hβ_pos : 0 < β := by
    simpa using hσ 0 ⟨by linarith, by linarith⟩
  have hM_pos : 0 < M := by
    rw [hM_val]
    positivity
  have hβ_eq : β = M / (2 * L) := by
    rw [hM_val]
    field_simp [hL.ne']
  exact ⟨hM_val, segmentCenterOfMass_eq hM_pos.ne',
    (forall_mem_Icc_linearSegmentDensity_pos_iff hL hM_pos hβ_eq).mp hσ⟩

/-! ### Center-of-mass frame, orientation symmetry, and endpoint distances -/

/-- The straight segment `[-L - c̄, L - c̄] × {0} × {0}` in the translated frame `{O; u, v, w}`
with origin at `(c̄, 0, 0)`. -/
def comSegment (L cBar : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Set.Icc (-L - cBar) (L - cBar) ∧ q 1 = 0 ∧ q 2 = 0}

/-- Defining equation for `comSegment`. -/
theorem comSegment_def (L cBar : ℝ) :
    comSegment L cBar = {q | q 0 ∈ Set.Icc (-L - cBar) (L - cBar) ∧ q 1 = 0 ∧ q 2 = 0} := by rfl

@[simp]
theorem mem_comSegment_iff {L cBar : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ comSegment L cBar ↔ q 0 ∈ Set.Icc (-L - cBar) (L - cBar) ∧ q 1 = 0 ∧ q 2 = 0 := by rfl

/-- Linear density `σ(u) = α * u + β + α * c̄` expressed in the center-of-mass coordinate `u`. -/
def comLinearDensity (α β cBar u : ℝ) : ℝ :=
  α * u + β + α * cBar

/-- Function-level defining equation for `comLinearDensity`. -/
theorem comLinearDensity_def (α β cBar : ℝ) :
    comLinearDensity α β cBar = fun u ↦ α * u + β + α * cBar := by rfl

@[simp]
theorem comLinearDensity_apply (α β cBar u : ℝ) :
    comLinearDensity α β cBar u = α * u + β + α * cBar := by rfl

/-- Translating `u = x - c̄` identifies `comLinearDensity` with
`linearSegmentDensity`. -/
theorem comLinearDensity_sub_eq (α β cBar x : ℝ) :
    comLinearDensity α β cBar (x - cBar) = linearSegmentDensity α β x := by
  simp only [comLinearDensity_apply, linearSegmentDensity_apply]
  ring

/-- Reversing the orientation of the `u`-axis (`u ↦ -u`, `c̄ ↦ -c̄`) simultaneously reverses the
sign of the density slope `α ↦ -α` while preserving the linear density at corresponding points. -/
theorem comLinearDensity_neg (α β cBar u : ℝ) :
    comLinearDensity (-α) β (-cBar) (-u) = comLinearDensity α β cBar u := by
  simp only [comLinearDensity_apply]
  ring

/-- Right endpoint `E₁ = (L - c̄, 0, 0)` of the straight segment in the center-of-mass frame. -/
noncomputable def comRightEndpoint (L cBar : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L - cBar, 0, 0]

/-- Defining equation for `comRightEndpoint`. -/
theorem comRightEndpoint_def (L cBar : ℝ) :
    comRightEndpoint L cBar = !₂[L - cBar, 0, 0] := by
  rfl

/-- Left endpoint `E₂ = (-L - c̄, 0, 0)` of the straight segment in the center-of-mass frame. -/
noncomputable def comLeftEndpoint (L cBar : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-L - cBar, 0, 0]

/-- Defining equation for `comLeftEndpoint`. -/
theorem comLeftEndpoint_def (L cBar : ℝ) :
    comLeftEndpoint L cBar = !₂[-L - cBar, 0, 0] := by
  rfl

/-- Distance `r₁ = √((-L + u + c̄)² + v² + w²)` from `q = (u, v, w)` to the right endpoint of the
segment in the center-of-mass frame. -/
noncomputable def comDistRight (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((-L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2)

/-- Defining equation for `comDistRight`. -/
theorem comDistRight_def (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistRight L cBar q = √((-L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rfl

/-- Distance `r₂ = √((L + u + c̄)² + v² + w²)` from `q = (u, v, w)` to the left endpoint of the
segment in the center-of-mass frame. -/
noncomputable def comDistLeft (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2)

/-- Defining equation for `comDistLeft`. -/
theorem comDistLeft_def (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistLeft L cBar q = √((L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rfl

private lemma norm_sub_vec3 (q : EuclideanSpace ℝ (Fin 3)) (x y z : ℝ) :
    ‖q - !₂[x, y, z]‖ = √((q 0 - x) ^ 2 + (q 1 - y) ^ 2 + (q 2 - z) ^ 2) := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- `comDistRight L cBar q` equals the Euclidean distance from `q` to
`comRightEndpoint L cBar`. -/
theorem comDistRight_eq_dist (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistRight L cBar q = dist q (comRightEndpoint L cBar) := by
  rw [comDistRight_def, comRightEndpoint_def, dist_eq_norm, norm_sub_vec3]
  congr 1
  ring

/-- `comDistLeft L cBar q` equals the Euclidean distance from `q` to
`comLeftEndpoint L cBar`. -/
theorem comDistLeft_eq_dist (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistLeft L cBar q = dist q (comLeftEndpoint L cBar) := by
  rw [comDistLeft_def, comLeftEndpoint_def, dist_eq_norm, norm_sub_vec3]
  congr 1
  ring

/-- Strict triangle inequality off the segment: for `0 < L` and `q ∉ comSegment L cBar`, the sum
of endpoint distances satisfies `2 * L < r₁ + r₂`. -/
theorem two_mul_lt_comDistRight_add_comDistLeft {L cBar : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    2 * L < comDistRight L cBar q + comDistLeft L cBar q := by
  rw [comDistRight_def, comDistLeft_def]
  by_cases hρ : q 1 = 0 ∧ q 2 = 0
  · rcases hρ with ⟨hq1, hq2⟩
    have hq0 : q 0 ∉ Set.Icc (-L - cBar) (L - cBar) := fun h0 ↦ hq ⟨h0, hq1, hq2⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hq0
    simp only [hq1, hq2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    rcases hq0 with hlt | hgt
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  · have hρ_pos : 0 < q 1 ^ 2 + q 2 ^ 2 := by
      rcases not_and_or.mp hρ with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    have hr1 : |(-L + q 0 + cBar)| < √((-L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hr2 : |(L + q 0 + cBar)| < √((L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hsum : 2 * L ≤ |(-L + q 0 + cBar)| + |(L + q 0 + cBar)| := by
      have htri := abs_add_le (L - q 0 - cBar) (L + q 0 + cBar)
      have heq1 : |L - q 0 - cBar| = |(-L + q 0 + cBar)| := by
        rw [← abs_neg]
        congr 1
        ring
      have heq2 : |(L - q 0 - cBar) + (L + q 0 + cBar)| = 2 * L := by
        have h2L : (L - q 0 - cBar) + (L + q 0 + cBar) = 2 * L := by ring
        rw [h2L, abs_of_pos (by positivity)]
      linarith
    linarith

/-! ### Potential integrals and closed-form endpoint expression -/

/-- Gravitational potential of the straight segment in the center-of-mass frame defined directly
by the Newtonian line integral `-G * ∫_{-L - c̄}^{L - c̄} σ(u) / ‖q - (u, 0, 0)‖ du`. -/
noncomputable def segmentLineIntegralPotential (G α β L cBar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -G * ∫ u in (-L - cBar)..(L - cBar), comLinearDensity α β cBar u / ‖q - !₂[u, 0, 0]‖

/-- Defining equation for `segmentLineIntegralPotential`. -/
theorem segmentLineIntegralPotential_def (G α β L cBar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    segmentLineIntegralPotential G α β L cBar q =
      -G * ∫ u in (-L - cBar)..(L - cBar), comLinearDensity α β cBar u / ‖q - !₂[u, 0, 0]‖ := by
  rfl

/-- Reparametrized `[0, 1]` potential integral
`-G * ∫₀¹ (c₁ * s + c₂) / √(s² + c₃ * s + c₄) ds` with `c₁ = 2 * L * α`, `c₂ = β - α * L`,
`c₃ = (-4 * L² - r₁² + r₂²) / (4 * L²)`, and `c₄ = r₁² / (4 * L²)`. -/
noncomputable def segmentParamIntegral (G α β L cBar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -G * ∫ s in (0 : ℝ)..1,
    ((2 * L * α) * s + (β - α * L)) /
      √(s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q ^ 2 + comDistLeft L cBar q ^ 2) /
        (4 * L ^ 2)) * s + comDistRight L cBar q ^ 2 / (4 * L ^ 2))

/-- Defining equation for `segmentParamIntegral`. -/
theorem segmentParamIntegral_def (G α β L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    segmentParamIntegral G α β L cBar q =
      -G * ∫ s in (0 : ℝ)..1,
        ((2 * L * α) * s + (β - α * L)) /
          √(s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q ^ 2 + comDistLeft L cBar q ^ 2) /
            (4 * L ^ 2)) * s + comDistRight L cBar q ^ 2 / (4 * L ^ 2)) := by
  rfl

/-- Closed-form potential expression as an algebraic-logarithmic function of the endpoint
distances `(r₁, r₂)`. -/
noncomputable def segmentEndpointPotential (G α β L r₁ r₂ : ℝ) : ℝ :=
  ((2 * L * α) * G / (2 * L)) * (r₁ - r₂) -
    (G / (8 * L ^ 2)) *
      ((2 * L * α) * (4 * L ^ 2 + r₁ ^ 2 - r₂ ^ 2) + 8 * (β - α * L) * L ^ 2) *
      Real.log ((2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂))

/-- Defining equation for `segmentEndpointPotential`. -/
theorem segmentEndpointPotential_def (G α β L r₁ r₂ : ℝ) :
    segmentEndpointPotential G α β L r₁ r₂ =
      ((2 * L * α) * G / (2 * L)) * (r₁ - r₂) -
        (G / (8 * L ^ 2)) *
          ((2 * L * α) * (4 * L ^ 2 + r₁ ^ 2 - r₂ ^ 2) + 8 * (β - α * L) * L ^ 2) *
          Real.log ((2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂)) := by
  rfl

/-- Closed-form gravitational potential of the straight segment evaluated at the center-of-mass
endpoint distances `r₁ = comDistRight L cBar q` and `r₂ = comDistLeft L cBar q`. -/
noncomputable def segmentClosedFormPotential (G α β L cBar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  segmentEndpointPotential G α β L (comDistRight L cBar q) (comDistLeft L cBar q)

/-- Defining equation for `segmentClosedFormPotential`. -/
theorem segmentClosedFormPotential_def (G α β L cBar : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    segmentClosedFormPotential G α β L cBar q =
      segmentEndpointPotential G α β L (comDistRight L cBar q) (comDistLeft L cBar q) := by
  rfl

/-! ### Integrability and closed-form evaluation of the potential integrals -/

/-- The right-endpoint distance `comDistRight L cBar q` is nonnegative. -/
theorem comDistRight_nonneg (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ comDistRight L cBar q := by
  rw [comDistRight_def]
  exact Real.sqrt_nonneg _

/-- The left-endpoint distance `comDistLeft L cBar q` is nonnegative. -/
theorem comDistLeft_nonneg (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ comDistLeft L cBar q := by
  rw [comDistLeft_def]
  exact Real.sqrt_nonneg _

/-- Squared distance `r₁² = (-L + u + c̄)² + v² + w²` to the right endpoint in the center-of-mass
frame. -/
theorem comDistRight_sq (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistRight L cBar q ^ 2 = (-L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [comDistRight_def, Real.sq_sqrt (by positivity)]

/-- Squared distance `r₂² = (L + u + c̄)² + v² + w²` to the left endpoint in the center-of-mass
frame. -/
theorem comDistLeft_sq (L cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    comDistLeft L cBar q ^ 2 = (L + q 0 + cBar) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [comDistLeft_def, Real.sq_sqrt (by positivity)]

private lemma paramRadicand_eq {L : ℝ} (cBar : ℝ) (hL : L ≠ 0)
    (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q ^ 2 + comDistLeft L cBar q ^ 2) /
      (4 * L ^ 2)) * s + comDistRight L cBar q ^ 2 / (4 * L ^ 2) =
      ((2 * L * s + (q 0 + cBar) - L) ^ 2 + q 1 ^ 2 + q 2 ^ 2) / (4 * L ^ 2) := by
  rw [comDistRight_sq, comDistLeft_sq]
  field_simp [hL]
  ring

private lemma paramSqrt_eq {L : ℝ} (cBar : ℝ) (hL : 0 < L)
    (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    √(s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q ^ 2 + comDistLeft L cBar q ^ 2) /
      (4 * L ^ 2)) * s + comDistRight L cBar q ^ 2 / (4 * L ^ 2)) =
      √((2 * L * s + (q 0 + cBar) - L) ^ 2 + q 1 ^ 2 + q 2 ^ 2) / (2 * L) := by
  rw [paramRadicand_eq cBar hL.ne' q s, Real.sqrt_div (by positivity)]
  have h4 : (4 * L ^ 2 : ℝ) = (2 * L) ^ 2 := by ring
  rw [h4, Real.sqrt_sq (by positivity)]

private lemma paramQuad_pos_of_mem_Icc {L cBar : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < L) (hq : q ∉ comSegment L cBar) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < (2 * L * s + (q 0 + cBar) - L) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  by_contra! hle
  have h0 : 2 * L * s + (q 0 + cBar) - L = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have h1 : q 1 = 0 := by
    nlinarith [sq_nonneg (2 * L * s + (q 0 + cBar) - L), sq_nonneg (q 2)]
  have h2 : q 2 = 0 := by
    nlinarith [sq_nonneg (2 * L * s + (q 0 + cBar) - L), sq_nonneg (q 1)]
  apply hq
  rw [mem_comSegment_iff]
  refine ⟨⟨?_, ?_⟩, h1, h2⟩ <;> nlinarith [hs.1, hs.2]

/-- Off `comSegment L cBar` (with `0 ≤ L`), the Newtonian line-integral integrand is
interval-integrable on `(-L - cBar)..(L - cBar)`. -/
theorem intervalIntegrable_comLinearDensity_div_norm {α β L cBar : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hL : 0 ≤ L) (hq : q ∉ comSegment L cBar) :
    IntervalIntegrable (fun u ↦ comLinearDensity α β cBar u / ‖q - !₂[u, 0, 0]‖)
      MeasureTheory.volume (-L - cBar) (L - cBar) := by
  have hle : -L - cBar ≤ L - cBar := by linarith
  apply ContinuousOn.intervalIntegrable_of_Icc hle
  have hfun : (fun u ↦ comLinearDensity α β cBar u / ‖q - !₂[u, 0, 0]‖) =
      fun u ↦ (α * u + β + α * cBar) / √((q 0 - u) ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
    ext u
    simp [norm_sub_vec3]
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro u hu
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  by_contra! h0
  have hu0 : q 0 - u = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0 - u), sq_nonneg (q 2)]
  have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 0 - u), sq_nonneg (q 1)]
  exact hq ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hq1, hq2⟩

/-- Off `comSegment L cBar` (with `0 < L`), the normalized `[0, 1]` potential integrand
is interval-integrable on `0..1`. -/
theorem intervalIntegrable_segmentParamIntegrand {α β L cBar : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    IntervalIntegrable
      (fun s ↦ ((2 * L * α) * s + (β - α * L)) /
        √(s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q ^ 2 + comDistLeft L cBar q ^ 2) /
          (4 * L ^ 2)) * s + comDistRight L cBar q ^ 2 / (4 * L ^ 2)))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro s hs
  rw [paramSqrt_eq cBar hL q s]
  exact div_ne_zero (Real.sqrt_pos.mpr (paramQuad_pos_of_mem_Icc hL hq hs)).ne' (by positivity)

/-- Off `comSegment L cBar` for `0 < L`, the `[0, 1]` parameter integral
`segmentParamIntegral` evaluates to `segmentClosedFormPotential`. -/
theorem segmentParamIntegral_eq_closedForm {G α β L cBar : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    segmentParamIntegral G α β L cBar q = segmentClosedFormPotential G α β L cBar q := by
  rw [segmentParamIntegral_def, segmentClosedFormPotential_def, segmentEndpointPotential_def]
  set X : ℝ := q 0 + cBar
  set ρsq : ℝ := q 1 ^ 2 + q 2 ^ 2
  set r₁ : ℝ := comDistRight L cBar q
  set r₂ : ℝ := comDistLeft L cBar q
  have hr1_sq : r₁ ^ 2 = (-L + X) ^ 2 + ρsq := by
    simpa [r₁, X, ρsq, add_assoc] using comDistRight_sq L cBar q
  have hr2_sq : r₂ ^ 2 = (L + X) ^ 2 + ρsq := by
    simpa [r₂, X, ρsq, add_assoc] using comDistLeft_sq L cBar q
  have hr_diff : r₂ ^ 2 - r₁ ^ 2 = 4 * L * X := by
    rw [hr1_sq, hr2_sq]
    ring
  have hsum_gt : 0 < -2 * L + r₁ + r₂ := by
    have := two_mul_lt_comDistRight_add_comDistLeft hL hq
    linarith
  have hint_congr :
      (∫ s in (0 : ℝ)..1,
        ((2 * L * α) * s + (β - α * L)) /
          √(s ^ 2 + ((-4 * L ^ 2 - r₁ ^ 2 + r₂ ^ 2) / (4 * L ^ 2)) * s +
            r₁ ^ 2 / (4 * L ^ 2))) =
      ∫ s in (0 : ℝ)..1,
        (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
          √((2 * L * s + X - L) ^ 2 + ρsq) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsq : √(s ^ 2 + ((-4 * L ^ 2 - r₁ ^ 2 + r₂ ^ 2) / (4 * L ^ 2)) * s +
        r₁ ^ 2 / (4 * L ^ 2)) = √((2 * L * s + X - L) ^ 2 + ρsq) / (2 * L) := by
      simpa [r₁, r₂, X, ρsq, add_assoc] using paramSqrt_eq cBar hL q s
    rw [hsq, div_div_eq_mul_div]
    congr 1
    ring
  rw [hint_congr]
  by_cases hρ : q 1 = 0 ∧ q 2 = 0
  · rcases hρ with ⟨hq1, hq2⟩
    have hρ0 : ρsq = 0 := by simp [ρsq, hq1, hq2]
    have hq0 : q 0 ∉ Set.Icc (-L - cBar) (L - cBar) := fun h0 ↦ hq ⟨h0, hq1, hq2⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hq0
    rcases hq0 with hlt | hgt
    · -- On-axis left of the segment: `X < -L`
      have hXL : X < -L := by dsimp [X]; linarith
      have hr1_eq : r₁ = L - X := by
        rw [show r₁ = √((-L + X) ^ 2 + ρsq) by simp [r₁, comDistRight_def, X, ρsq, add_assoc],
          hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
        ring
      have hr2_eq : r₂ = -L - X := by
        rw [show r₂ = √((L + X) ^ 2 + ρsq) by simp [r₂, comDistLeft_def, X, ρsq, add_assoc],
          hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
        ring
      have hcongr2 :
          (∫ s in (0 : ℝ)..1,
            (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
              √((2 * L * s + X - L) ^ 2 + ρsq)) =
          ∫ s in (0 : ℝ)..1,
            (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
              (L - X - 2 * L * s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg (by nlinarith [hs.2])]
        congr 1
        ring
      rw [hcongr2]
      let F : ℝ → ℝ := fun s ↦
        α * (L - X - 2 * L * s) - (β - α * X) * Real.log (L - X - 2 * L * s)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
            (L - X - 2 * L * s)) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hpos : 0 < L - X - 2 * L * s := by nlinarith [hs.2]
        have hlin : HasDerivAt (fun t ↦ L - X - 2 * L * t) (-(2 * L)) s :=
          ((hasDerivAt_const s (L - X)).fun_sub
            ((hasDerivAt_id' s).const_mul (2 * L))).congr_deriv (by ring)
        exact ((hlin.const_mul α).fun_sub
          ((hlin.log hpos.ne').const_mul (β - α * X))).congr_deriv (by field_simp [hpos.ne']; ring)
      have hint : IntervalIntegrable
          (fun s ↦ (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
            (L - X - 2 * L * s)) MeasureTheory.volume 0 1 := by
        apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ne_of_gt (by nlinarith [hs.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp only [F]
      have hlog_sub : Real.log (L - X - 2 * L * 0) - Real.log (L - X - 2 * L * 1) =
          Real.log ((2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂)) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        congr 1
        rw [hr1_eq, hr2_eq, div_eq_div_iff (by linarith) (by linarith)]
        ring
      have hlin_sub :
          -G * ((α * (L - X - 2 * L * 1) - (β - α * X) * Real.log (L - X - 2 * L * 1)) -
            (α * (L - X - 2 * L * 0) - (β - α * X) * Real.log (L - X - 2 * L * 0))) =
          -G * (α * (r₂ - r₁) + (β - α * X) *
            (Real.log (L - X - 2 * L * 0) - Real.log (L - X - 2 * L * 1))) := by
        rw [hr1_eq, hr2_eq]
        ring
      rw [hlin_sub, hlog_sub, hr1_eq, hr2_eq]
      field_simp [hL.ne']
      ring
    · -- On-axis right of the segment: `L < X`
      have hLX : L < X := by dsimp [X]; linarith
      have hr1_eq : r₁ = X - L := by
        rw [show r₁ = √((-L + X) ^ 2 + ρsq) by simp [r₁, comDistRight_def, X, ρsq, add_assoc],
          hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
        ring
      have hr2_eq : r₂ = X + L := by
        rw [show r₂ = √((L + X) ^ 2 + ρsq) by simp [r₂, comDistLeft_def, X, ρsq, add_assoc],
          hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
        ring
      have hcongr2 :
          (∫ s in (0 : ℝ)..1,
            (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
              √((2 * L * s + X - L) ^ 2 + ρsq)) =
          ∫ s in (0 : ℝ)..1,
            (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
              (2 * L * s + X - L) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [hρ0, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (by nlinarith [hs.1])]
      rw [hcongr2]
      let F : ℝ → ℝ := fun s ↦
        α * (2 * L * s + X - L) + (β - α * X) * Real.log (2 * L * s + X - L)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F ((2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
            (2 * L * s + X - L)) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hpos : 0 < 2 * L * s + X - L := by nlinarith [hs.1]
        have hlin : HasDerivAt (fun t ↦ 2 * L * t + X - L) (2 * L) s :=
          ((((hasDerivAt_id' s).const_mul (2 * L)).add_const X).sub_const L).congr_deriv (by ring)
        exact ((hlin.const_mul α).fun_add
          ((hlin.log hpos.ne').const_mul (β - α * X))).congr_deriv (by field_simp [hpos.ne'])
      have hint : IntervalIntegrable
          (fun s ↦ (2 * L * (α * (2 * L * s + X - L) + (β - α * X))) /
            (2 * L * s + X - L)) MeasureTheory.volume 0 1 := by
        apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ne_of_gt (by nlinarith [hs.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp only [F]
      have hlog_sub : Real.log (2 * L * 1 + X - L) - Real.log (2 * L * 0 + X - L) =
          Real.log ((2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂)) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        congr 1
        rw [hr1_eq, hr2_eq, div_eq_div_iff (by linarith) (by linarith)]
        ring
      have hlin_sub :
          -G * ((α * (2 * L * 1 + X - L) + (β - α * X) * Real.log (2 * L * 1 + X - L)) -
            (α * (2 * L * 0 + X - L) + (β - α * X) * Real.log (2 * L * 0 + X - L))) =
          -G * (α * (r₂ - r₁) + (β - α * X) *
            (Real.log (2 * L * 1 + X - L) - Real.log (2 * L * 0 + X - L))) := by
        rw [hr1_eq, hr2_eq]
        ring
      rw [hlin_sub, hlog_sub, hr1_eq, hr2_eq]
      field_simp [hL.ne']
      ring
  · -- Off-axis case: `0 < ρsq`
    have hρ_pos : 0 < ρsq := by
      rcases not_and_or.mp hρ with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
    let τ : ℝ → ℝ := fun s ↦ 2 * L * s + X - L
    let R : ℝ → ℝ := fun s ↦ √(τ s ^ 2 + ρsq)
    let F : ℝ → ℝ := fun s ↦ α * R s + (β - α * X) * Real.log (τ s + R s)
    have hR_pos : ∀ s, 0 < R s := fun s ↦ Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (τ s)])
    have hτR_pos : ∀ s, 0 < τ s + R s := by
      intro s
      have habs : |τ s| < R s := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith [neg_le_abs (τ s)]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((2 * L * (α * τ s + (β - α * X))) / R s) s := by
      intro s _
      have hτ : HasDerivAt τ (2 * L) s :=
        ((((hasDerivAt_id' s).const_mul (2 * L)).add_const X).sub_const L).congr_deriv (by ring)
      have hsq : HasDerivAt (fun t ↦ τ t ^ 2 + ρsq) (2 * τ s * (2 * L)) s :=
        ((hτ.pow 2).add_const ρsq).congr_deriv (by push_cast; ring)
      have hR : HasDerivAt R ((2 * τ s * (2 * L)) / (2 * R s)) s :=
        hsq.sqrt (by nlinarith [sq_nonneg (τ s)])
      have hsum : HasDerivAt (fun t ↦ τ t + R t)
          (2 * L + (2 * τ s * (2 * L)) / (2 * R s)) s := hτ.fun_add hR
      have hRne : R s ≠ 0 := (hR_pos s).ne'
      have hτRne : τ s + R s ≠ 0 := (hτR_pos s).ne'
      exact ((hR.const_mul α).fun_add
        ((hsum.log hτRne).const_mul (β - α * X))).congr_deriv (by field_simp [hRne, hτRne]; ring)
    have hint : IntervalIntegrable
        (fun s ↦ (2 * L * (α * τ s + (β - α * X))) / R s) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s _ ↦ (hR_pos s).ne'
    change -G * (∫ s in (0 : ℝ)..1, (2 * L * (α * τ s + (β - α * X))) / R s) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hR0 : R 0 = r₁ := by simp only [R, τ, r₁, comDistRight_def, X, ρsq]; congr 1; ring
    have hR1 : R 1 = r₂ := by simp only [R, τ, r₂, comDistLeft_def, X, ρsq]; congr 1; ring
    have hlog_eq : Real.log (τ 1 + R 1) - Real.log (τ 0 + R 0) =
        Real.log ((2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂)) := by
      rw [← Real.log_div (hτR_pos 1).ne' (hτR_pos 0).ne']
      congr 1
      have h0pos : τ 0 + r₁ ≠ 0 := by rw [← hR0]; exact (hτR_pos 0).ne'
      rw [hR0, hR1]
      dsimp only [τ]
      rw [div_eq_div_iff h0pos hsum_gt.ne']
      linear_combination hr_diff
    have hF_sub : F 1 - F 0 = α * (r₂ - r₁) + (β - α * X) *
        (Real.log (τ 1 + R 1) - Real.log (τ 0 + R 0)) := by
      dsimp only [F]
      rw [hR0, hR1]
      ring
    rw [hF_sub, hlog_eq]
    have hbrack :
        (2 * L * α) * (4 * L ^ 2 + r₁ ^ 2 - r₂ ^ 2) + 8 * (β - α * L) * L ^ 2 =
          8 * L ^ 2 * (β - α * X) := by
      linear_combination -2 * L * α * hr_diff
    rw [hbrack]
    field_simp [hL.ne']
    ring

/-- Reflecting the axial coordinate across `-c̄` swaps `comDistRight` and
`comDistLeft` and maps `segmentLineIntegralPotential` to
`segmentParamIntegral`. -/
private lemma segmentLineIntegralPotential_eq_paramIntegral_reflect {G α β L cBar : ℝ}
    (hL : 0 < L) (q : EuclideanSpace ℝ (Fin 3)) :
    segmentLineIntegralPotential G α β L cBar q =
      segmentParamIntegral G α β L cBar !₂[-q 0 - 2 * cBar, q 1, q 2] := by
  rw [segmentLineIntegralPotential_def, segmentParamIntegral_def]
  congr 1
  set q' : EuclideanSpace ℝ (Fin 3) := !₂[-q 0 - 2 * cBar, q 1, q 2]
  have h2L : (2 * L : ℝ) ≠ 0 := by positivity
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ comLinearDensity α β cBar u / ‖q - !₂[u, 0, 0]‖) (2 * L) (-L - cBar)
  have ha : (2 * L : ℝ) * 0 + (-L - cBar) = -L - cBar := by ring
  have hb : (2 * L : ℝ) * 1 + (-L - cBar) = L - cBar := by ring
  rw [ha, hb, smul_eq_mul, ← intervalIntegral.integral_const_mul] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hnum : (2 * L) * comLinearDensity α β cBar (2 * L * s + (-L - cBar)) =
      2 * L * ((2 * L * α) * s + (β - α * L)) := by
    simp only [comLinearDensity_apply]
    ring
  have hden : ‖q - !₂[2 * L * s + (-L - cBar), 0, 0]‖ =
      2 * L * √(s ^ 2 + ((-4 * L ^ 2 - comDistRight L cBar q' ^ 2 +
        comDistLeft L cBar q' ^ 2) / (4 * L ^ 2)) * s +
        comDistRight L cBar q' ^ 2 / (4 * L ^ 2)) := by
    rw [norm_sub_vec3, paramSqrt_eq cBar hL q' s, mul_div_cancel₀ _ h2L]
    congr 1
    simp only [q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [mul_div_assoc', hnum, hden, mul_div_mul_left _ _ h2L]

/-- Off `comSegment L cBar` for `0 < L`, the Newtonian line-integral potential
`segmentLineIntegralPotential` equals `segmentEndpointPotential` with the
left and right endpoint distances `(r₂, r₁)` swapped. -/
theorem segmentLineIntegralPotential_eq_endpointPotential_swap {G α β L cBar : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    segmentLineIntegralPotential G α β L cBar q =
      segmentEndpointPotential G α β L (comDistLeft L cBar q) (comDistRight L cBar q) := by
  set q' : EuclideanSpace ℝ (Fin 3) := !₂[-q 0 - 2 * cBar, q 1, q 2]
  have hq' : q' ∉ comSegment L cBar := by
    intro hmem
    apply hq
    rw [mem_comSegment_iff] at hmem ⊢
    simp only [q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc] at hmem
    exact ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, hmem.2.1, hmem.2.2⟩
  have hr1 : comDistRight L cBar q' = comDistLeft L cBar q := by
    simp only [comDistRight_def, comDistLeft_def, q', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    congr 1
    ring
  have hr2 : comDistLeft L cBar q' = comDistRight L cBar q := by
    simp only [comDistRight_def, comDistLeft_def, q', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    congr 1
    ring
  rw [segmentLineIntegralPotential_eq_paramIntegral_reflect hL q,
    segmentParamIntegral_eq_closedForm hL hq', segmentClosedFormPotential_def, hr1, hr2]

/-- Swapping the endpoint distances `(r₁, r₂)` in `segmentEndpointPotential` is
algebraically equivalent to negating the density slope `α ↦ -α`. -/
theorem segmentEndpointPotential_swap_eq_neg_alpha (G α β L r₁ r₂ : ℝ) :
    segmentEndpointPotential G α β L r₂ r₁ = segmentEndpointPotential G (-α) β L r₁ r₂ := by
  rw [segmentEndpointPotential_def, segmentEndpointPotential_def]
  have harg : (2 * L + r₂ + r₁) / (-2 * L + r₂ + r₁) =
      (2 * L + r₁ + r₂) / (-2 * L + r₁ + r₂) := by
    congr 1 <;> ring
  rw [harg]
  ring

/-- Off `comSegment L cBar` for `0 < L`, the Newtonian line-integral potential equals
`segmentClosedFormPotential` with negated density slope `-α`. -/
theorem segmentLineIntegralPotential_eq_closedForm_neg_alpha {G α β L cBar : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    segmentLineIntegralPotential G α β L cBar q =
      segmentClosedFormPotential G (-α) β L cBar q := by
  rw [segmentLineIntegralPotential_eq_endpointPotential_swap hL hq,
    segmentEndpointPotential_swap_eq_neg_alpha, segmentClosedFormPotential_def]

/-- For homogeneous linear density (`α = 0`), `0 < L`, and `q ∉ comSegment L cBar`, the Newtonian
line-integral potential coincides with `segmentClosedFormPotential`. -/
theorem segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero {G α β L cBar : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hα : α = 0) (hL : 0 < L) (hq : q ∉ comSegment L cBar) :
    segmentLineIntegralPotential G α β L cBar q = segmentClosedFormPotential G α β L cBar q := by
  subst hα
  simpa using segmentLineIntegralPotential_eq_closedForm_neg_alpha (G := G) (α := 0) (β := β)
    hL hq

/-! ### Invariance under rigid transformations -/

/-- Because `segmentEndpointPotential` depends on position solely through the Euclidean
distances to the two endpoints, it is invariant under any rigid motion `φ` applied simultaneously
to the particle and the endpoints. -/
theorem segmentEndpointPotential_isometry_eq (G α β L : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (e₁ e₂ q : EuclideanSpace ℝ (Fin 3)) :
    segmentEndpointPotential G α β L (dist (φ q) (φ e₁)) (dist (φ q) (φ e₂)) =
      segmentEndpointPotential G α β L (dist q e₁) (dist q e₂) := by
  simp [φ.dist_eq]

/-- Any Euclidean isometry `φ` fixing both endpoints of the straight segment preserves
`segmentClosedFormPotential`. -/
theorem segmentClosedFormPotential_isometry_eq {G α β L cBar : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (hR : φ (comRightEndpoint L cBar) = comRightEndpoint L cBar)
    (hL : φ (comLeftEndpoint L cBar) = comLeftEndpoint L cBar) :
    segmentClosedFormPotential G α β L cBar (φ q) =
      segmentClosedFormPotential G α β L cBar q := by
  rw [segmentClosedFormPotential_def, segmentClosedFormPotential_def,
    comDistRight_eq_dist, comDistLeft_eq_dist, comDistRight_eq_dist, comDistLeft_eq_dist]
  rw [← hR, ← hL]
  simp only [φ.dist_eq]
  rw [hR, hL]

/-! ### Non-equivalence counterexample for positive density slope -/

/-- There exist physical parameters `G, α, β, L, M, c̄` and an exterior point `q` satisfying all
positivity and center-of-mass hypotheses (`0 < G`, `0 < L`, `0 < M`, `M = segmentTotalMass α β L`,
`c̄ = segmentCenterOfMassX α β L M`, `0 < α`, strict positivity of `σ` on `[-L, L]`, and
`q ∉ comSegment L cBar`) for which `segmentLineIntegralPotential` and
`segmentClosedFormPotential` take distinct values. -/
theorem exists_segmentLineIntegralPotential_ne_closedForm :
    ∃ (G α β L M cBar : ℝ) (q : EuclideanSpace ℝ (Fin 3)),
      0 < G ∧ 0 < L ∧ 0 < M ∧
      M = segmentTotalMass α β L ∧
      cBar = segmentCenterOfMassX α β L M ∧
      0 < α ∧
      (∀ x ∈ Set.Icc (-L) L, 0 < linearSegmentDensity α β x) ∧
      q ∉ comSegment L cBar ∧
      segmentLineIntegralPotential G α β L cBar q ≠
        segmentClosedFormPotential G α β L cBar q := by
  refine ⟨1, 1 / 4, 1, 1, 2, 1 / 12, !₂[2 - 1 / 12, 0, 0],
    by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [segmentTotalMass_eq]
    norm_num
  · rw [segmentCenterOfMassX_eq (by norm_num)]
    norm_num
  · intro x hx
    simp only [linearSegmentDensity_apply]
    linarith [hx.1]
  · rw [mem_comSegment_iff]
    simp only [Matrix.cons_val_zero, Set.mem_Icc]
    intro h
    linarith [h.1.2]
  · have hL : (0 : ℝ) < 1 := by norm_num
    have hq : (!₂[(2 - 1 / 12 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
        comSegment 1 (1 / 12) := by
      rw [mem_comSegment_iff]
      simp only [Matrix.cons_val_zero, Set.mem_Icc]
      intro h
      linarith [h.1.2]
    rw [segmentLineIntegralPotential_eq_endpointPotential_swap hL hq,
      segmentClosedFormPotential_def]
    have hr1 : comDistRight 1 (1 / 12) !₂[2 - 1 / 12, 0, 0] = 1 := by
      rw [comDistRight_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hr2 : comDistLeft 1 (1 / 12) !₂[2 - 1 / 12, 0, 0] = 3 := by
      rw [comDistLeft_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show ((1 : ℝ) + (2 - 1 / 12) + 1 / 12) ^ 2 + 0 ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hr1, hr2, segmentEndpointPotential_def, segmentEndpointPotential_def]
    intro heq
    have hlog3 : Real.log 3 = 1 := by
      have harg1 : ((2 * (1 : ℝ) + 3 + 1) / (-2 * 1 + 3 + 1)) = 3 := by norm_num
      have harg2 : ((2 * (1 : ℝ) + 1 + 3) / (-2 * 1 + 1 + 3)) = 3 := by norm_num
      rw [harg1, harg2] at heq
      linarith
    have hexp3 : Real.exp 1 = 3 := by
      rw [← hlog3, Real.exp_log (by norm_num)]
    linarith [Real.exp_one_lt_three]

end Papers.arxiv_2411_14240

end
