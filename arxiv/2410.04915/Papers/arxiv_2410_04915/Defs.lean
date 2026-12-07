module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Geometrically Exact Shear-Flexible Planar Beam Parameters and Pointwise Kinematics

Foundational definitions and algebraic-trigonometric identities under standard Lean axioms for
Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto,
*Shear-flexible geometrically exact beam element based on finite differences*
(`arXiv:2410.04915v3`), covering planar cross-sectional stiffness and compliance parameters,
isotropic rectangular cross-section benchmarks, Euler buckling load scaling, and geometrically
exact pointwise centerline, Reissner, and Ziegler kinematics.

## Main declarations

* **Sectional stiffness, compliance, buckling scale, and rectangular benchmark**:
  `Papers.arxiv_2410_04915.SectionStiffness`,
  `Papers.arxiv_2410_04915.SectionStiffness.IsPositive`,
  `Papers.arxiv_2410_04915.SectionStiffness.stiffnessRatio`,
  `Papers.arxiv_2410_04915.SectionStiffness.reissnerBeta`,
  `Papers.arxiv_2410_04915.SectionStiffness.radiusOfInertia`,
  `Papers.arxiv_2410_04915.SectionStiffness.slenderness`,
  `Papers.arxiv_2410_04915.SectionStiffness.isotropicRectangular`,
  `Papers.arxiv_2410_04915.eulerBucklingLoad`,
  `Papers.arxiv_2410_04915.eulerBucklingLoad_div_axial_eq`,
  `Papers.arxiv_2410_04915.SectionCompliance`,
  `Papers.arxiv_2410_04915.SectionCompliance.IsNonneg`,
  `Papers.arxiv_2410_04915.SectionStiffness.toCompliance`,
  `Papers.arxiv_2410_04915.kirchhoffCompliance`,
  `Papers.arxiv_2410_04915.eulerCompliance`,
  `Papers.arxiv_2410_04915.rigidCompliance`.
* **Pointwise Cosserat, Reissner, and Ziegler kinematics**:
  `Papers.arxiv_2410_04915.centerlineStretch`,
  `Papers.arxiv_2410_04915.biotStrain`,
  `Papers.arxiv_2410_04915.shearAngle`,
  `Papers.arxiv_2410_04915.sin_sub_shearAngle`,
  `Papers.arxiv_2410_04915.cos_sub_shearAngle`,
  `Papers.arxiv_2410_04915.cos_shearAngle`,
  `Papers.arxiv_2410_04915.sin_shearAngle`,
  `Papers.arxiv_2410_04915.reissnerAxialStrain`,
  `Papers.arxiv_2410_04915.reissnerShearStrain`,
  `Papers.arxiv_2410_04915.reissnerVelX`,
  `Papers.arxiv_2410_04915.reissnerVelZ`,
  `Papers.arxiv_2410_04915.zieglerVelX`,
  `Papers.arxiv_2410_04915.zieglerVelZ`.

## Source correspondence

* Section 2.1: pointwise centerline stretch and shear distortion angle
  (`centerlineStretch`, `biotStrain`, `shearAngle`).
* Section 2.2 & Appendix A.1: Reissner strain-displacement
  equations and velocity reconstruction (`reissnerAxialStrain`, `reissnerShearStrain`,
  `reissnerVelX`, `reissnerVelZ`).
* Section 2.3 & Appendix A.2: Ziegler Biot strain and shear-angle velocity reconstruction
  (`zieglerVelX`,
  `zieglerVelZ`) and Kirchhoff zero-shear pointwise identities.
* Section 3.3.1 (lines 868–882): sectional compliances and Kirchhoff, Euler, and rigid limit
  specializations (`SectionCompliance`, `SectionStiffness.toCompliance`, `kirchhoffCompliance`,
  `eulerCompliance`, `rigidCompliance`).
* Section 4 (`\label{sec:examples}`, lines 1125–1137), Section 5.1 (lines 1796–1804), Section 5.3
  (line 1985), and Appendix C.2: isotropic rectangular cross-section
  stiffnesses, stiffness ratio, Reissner stability parameter, radius of inertia, slenderness, and
  Euler buckling load.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04915

open Set

/-! ### Sectional stiffness, compliance, and isotropic rectangular cross sections -/

/-- Sectional stiffness parameters `(EA, GA_s, EI)` of a planar shear-flexible beam, relating
axial, transverse shear, and bending deformation variables to internal forces. -/
@[ext]
structure SectionStiffness where
  /-- Axial stretching stiffness `EA`. -/
  axial : ℝ
  /-- Transverse shear stiffness `GA_s`. -/
  shear : ℝ
  /-- Flexural (bending) stiffness `EI`. -/
  bending : ℝ

/-- Sectional compliance parameters `(C_a, C_s, C_b)` of a planar beam, allowing uniform
representation of shear-flexible, Kirchhoff, Euler, and rigid beam regimes. -/
@[ext]
structure SectionCompliance where
  /-- Axial stretching compliance `C_a`. -/
  axial : ℝ
  /-- Transverse shear compliance `C_s`. -/
  shear : ℝ
  /-- Flexural (bending) compliance `C_b`. -/
  bending : ℝ

namespace SectionStiffness

/-- Physical positivity of all three sectional stiffnesses `EA > 0`, `GA_s > 0`, and `EI > 0`. -/
def IsPositive (S : SectionStiffness) : Prop := 0 < S.axial ∧ 0 < S.shear ∧ 0 < S.bending
theorem isPositive_def (S : SectionStiffness) :
    S.IsPositive = (0 < S.axial ∧ 0 < S.shear ∧ 0 < S.bending) := by rfl
@[simp, grind =] theorem isPositive_iff (S : SectionStiffness) :
    S.IsPositive ↔ 0 < S.axial ∧ 0 < S.shear ∧ 0 < S.bending := by rfl

/-- Axial stiffness `EA` is strictly positive for a positive section. -/
theorem axial_pos {S : SectionStiffness} (hS : S.IsPositive) : 0 < S.axial := by exact hS.1
/-- Shear stiffness `GA_s` is strictly positive for a positive section. -/
theorem shear_pos {S : SectionStiffness} (hS : S.IsPositive) : 0 < S.shear := by exact hS.2.1
/-- Bending stiffness `EI` is strictly positive for a positive section. -/
theorem bending_pos {S : SectionStiffness} (hS : S.IsPositive) : 0 < S.bending := by exact hS.2.2
/-- Axial stiffness `EA` is nonzero for a positive section. -/
theorem axial_ne_zero {S : SectionStiffness} (hS : S.IsPositive) : S.axial ≠ 0 :=
  (axial_pos hS).ne'
/-- Shear stiffness `GA_s` is nonzero for a positive section. -/
theorem shear_ne_zero {S : SectionStiffness} (hS : S.IsPositive) : S.shear ≠ 0 :=
  (shear_pos hS).ne'
/-- Bending stiffness `EI` is nonzero for a positive section. -/
theorem bending_ne_zero {S : SectionStiffness} (hS : S.IsPositive) : S.bending ≠ 0 :=
  (bending_pos hS).ne'

/-- Dimensionless shear-to-axial sectional stiffness ratio `Γ = GA_s / EA`. -/
def stiffnessRatio (S : SectionStiffness) : ℝ := S.shear / S.axial
theorem stiffnessRatio_def (S : SectionStiffness) : S.stiffnessRatio = S.shear / S.axial := by rfl
@[simp, grind =] theorem stiffnessRatio_mk (EA GAs EI : ℝ) :
    (⟨EA, GAs, EI⟩ : SectionStiffness).stiffnessRatio = GAs / EA := by rfl

/-- The dimensionless stiffness ratio `Γ = GA_s / EA` is strictly positive for a positive
section. -/
theorem stiffnessRatio_pos {S : SectionStiffness} (hS : S.IsPositive) : 0 < S.stiffnessRatio := by
  rw [stiffnessRatio_def]; exact div_pos (shear_pos hS) (axial_pos hS)
/-- The dimensionless stiffness ratio `Γ = GA_s / EA` is nonzero for a positive section. -/
theorem stiffnessRatio_ne_zero {S : SectionStiffness} (hS : S.IsPositive) :
    S.stiffnessRatio ≠ 0 := (stiffnessRatio_pos hS).ne'

/-- Reissner stability parameter `β = 1 / GA_s - 1 / EA` governing shear-vs-axial coupling in
linearized column buckling. -/
def reissnerBeta (S : SectionStiffness) : ℝ := 1 / S.shear - 1 / S.axial
theorem reissnerBeta_def (S : SectionStiffness) :
    S.reissnerBeta = 1 / S.shear - 1 / S.axial := by rfl
@[simp, grind =] theorem reissnerBeta_mk (EA GAs EI : ℝ) :
    (⟨EA, GAs, EI⟩ : SectionStiffness).reissnerBeta = 1 / GAs - 1 / EA := by rfl

/-- Expression of `β = 1 / GA_s - 1 / EA` in terms of `Γ = GA_s / EA` for `EA ≠ 0`, `GA_s ≠ 0`. -/
theorem reissnerBeta_eq_div_stiffnessRatio {S : SectionStiffness}
    (ha : S.axial ≠ 0) (hs : S.shear ≠ 0) :
    S.reissnerBeta = (1 - S.stiffnessRatio) / (S.stiffnessRatio * S.axial) := by
  rw [reissnerBeta_def, stiffnessRatio_def]; field_simp

/-- For a positive section, `β > 0` holds if and only if `GA_s < EA`. -/
theorem reissnerBeta_pos_iff {S : SectionStiffness} (hS : S.IsPositive) :
    0 < S.reissnerBeta ↔ S.shear < S.axial := by
  rw [reissnerBeta_def, sub_pos, one_div_lt_one_div (axial_pos hS) (shear_pos hS)]
/-- The Reissner parameter `β` vanishes if and only if `GA_s = EA`. -/
theorem reissnerBeta_eq_zero_iff (S : SectionStiffness) :
    S.reissnerBeta = 0 ↔ S.shear = S.axial := by
  rw [reissnerBeta_def, sub_eq_zero, one_div, one_div, inv_inj, eq_comm]
/-- For a positive section, `β < 0` holds if and only if `EA < GA_s`. -/
theorem reissnerBeta_neg_iff {S : SectionStiffness} (hS : S.IsPositive) :
    S.reissnerBeta < 0 ↔ S.axial < S.shear := by
  rw [reissnerBeta_def, sub_neg, one_div_lt_one_div (shear_pos hS) (axial_pos hS)]
/-- For a positive section, `Γ < 1` holds if and only if `GA_s < EA`. -/
theorem stiffnessRatio_lt_one_iff {S : SectionStiffness} (hS : S.IsPositive) :
    S.stiffnessRatio < 1 ↔ S.shear < S.axial := by
  rw [stiffnessRatio_def]; exact div_lt_one (axial_pos hS)
/-- For a positive section, `Γ = 1` holds if and only if `GA_s = EA`. -/
theorem stiffnessRatio_eq_one_iff {S : SectionStiffness} (hS : S.IsPositive) :
    S.stiffnessRatio = 1 ↔ S.shear = S.axial := by
  rw [stiffnessRatio_def]; exact div_eq_one_iff_eq (axial_ne_zero hS)
/-- For a positive section, `1 < Γ` holds if and only if `EA < GA_s`. -/
theorem one_lt_stiffnessRatio_iff {S : SectionStiffness} (hS : S.IsPositive) :
    1 < S.stiffnessRatio ↔ S.axial < S.shear := by
  rw [stiffnessRatio_def]; exact one_lt_div (axial_pos hS)
/-- For a positive section, `β > 0` holds if and only if `Γ < 1`. -/
theorem reissnerBeta_pos_iff_stiffnessRatio_lt_one {S : SectionStiffness} (hS : S.IsPositive) :
    0 < S.reissnerBeta ↔ S.stiffnessRatio < 1 :=
  (reissnerBeta_pos_iff hS).trans (stiffnessRatio_lt_one_iff hS).symm
/-- For a positive section, `β = 0` holds if and only if `Γ = 1`. -/
theorem reissnerBeta_eq_zero_iff_stiffnessRatio_eq_one {S : SectionStiffness}
    (hS : S.IsPositive) : S.reissnerBeta = 0 ↔ S.stiffnessRatio = 1 :=
  (reissnerBeta_eq_zero_iff S).trans (stiffnessRatio_eq_one_iff hS).symm
/-- For a positive section, `β < 0` holds if and only if `1 < Γ`. -/
theorem reissnerBeta_neg_iff_one_lt_stiffnessRatio {S : SectionStiffness} (hS : S.IsPositive) :
    S.reissnerBeta < 0 ↔ 1 < S.stiffnessRatio :=
  (reissnerBeta_neg_iff hS).trans (one_lt_stiffnessRatio_iff hS).symm

/-- Sectional radius of inertia `i_y = √(EI / EA)`. -/
def radiusOfInertia (S : SectionStiffness) : ℝ := Real.sqrt (S.bending / S.axial)
theorem radiusOfInertia_def (S : SectionStiffness) :
    S.radiusOfInertia = Real.sqrt (S.bending / S.axial) := by rfl
/-- The radius of inertia is strictly positive for a positive section. -/
theorem radiusOfInertia_pos {S : SectionStiffness} (hS : S.IsPositive) :
    0 < S.radiusOfInertia := by
  rw [radiusOfInertia_def]; exact Real.sqrt_pos.mpr (div_pos (bending_pos hS) (axial_pos hS))
/-- Square of the radius of inertia `i_y^2 = EI / EA` for a positive section. -/
theorem sq_radiusOfInertia {S : SectionStiffness} (hS : S.IsPositive) :
    S.radiusOfInertia ^ 2 = S.bending / S.axial := by
  rw [radiusOfInertia_def]; exact Real.sq_sqrt (div_nonneg (bending_pos hS).le (axial_pos hS).le)

/-- Column slenderness ratio `s = L_b / i_y` associated with buckling length `Lb`. -/
def slenderness (S : SectionStiffness) (Lb : ℝ) : ℝ := Lb / S.radiusOfInertia
theorem slenderness_def (S : SectionStiffness) (Lb : ℝ) :
    S.slenderness Lb = Lb / S.radiusOfInertia := by rfl
/-- Slenderness `s = L_b / i_y` is strictly positive for a positive section and `0 < Lb`. -/
theorem slenderness_pos {S : SectionStiffness} (hS : S.IsPositive) {Lb : ℝ} (hLb : 0 < Lb) :
    0 < S.slenderness Lb := by rw [slenderness_def]; exact div_pos hLb (radiusOfInertia_pos hS)
/-- Square of the slenderness ratio `s^2 = L_b^2 EA / EI` for a positive section. -/
theorem sq_slenderness {S : SectionStiffness} (hS : S.IsPositive) (Lb : ℝ) :
    S.slenderness Lb ^ 2 = Lb ^ 2 * S.axial / S.bending := by
  rw [slenderness_def, div_pow, sq_radiusOfInertia hS, div_div_eq_mul_div]

/-- Sectional stiffnesses of a homogeneous isotropic linear elastic rectangular cross section of
Young's modulus `E`, Poisson's ratio `ν`, width `b`, depth `h`, and shear factor `5 / 6`. -/
def isotropicRectangular (E ν b h : ℝ) : SectionStiffness where
  axial := E * (b * h)
  shear := (5 / 6) * (E / (2 * (1 + ν))) * (b * h)
  bending := E * b * h ^ 3 / 12
theorem isotropicRectangular_def (E ν b h : ℝ) :
    isotropicRectangular E ν b h =
      ⟨E * (b * h), (5 / 6) * (E / (2 * (1 + ν))) * (b * h), E * b * h ^ 3 / 12⟩ := by rfl
@[simp, grind =] theorem isotropicRectangular_axial (E ν b h : ℝ) :
    (isotropicRectangular E ν b h).axial = E * (b * h) := by rfl
@[simp, grind =] theorem isotropicRectangular_shear (E ν b h : ℝ) :
    (isotropicRectangular E ν b h).shear = (5 / 6) * (E / (2 * (1 + ν))) * (b * h) := by rfl
@[simp, grind =] theorem isotropicRectangular_bending (E ν b h : ℝ) :
    (isotropicRectangular E ν b h).bending = E * b * h ^ 3 / 12 := by rfl

/-- An isotropic rectangular cross section has positive stiffnesses whenever `0 < E`, `-1 < ν`,
`0 < b`, and `0 < h`. -/
theorem isPositive_isotropicRectangular {E ν b h : ℝ}
    (hE : 0 < E) (hν : -1 < ν) (hb : 0 < b) (hh : 0 < h) :
    (isotropicRectangular E ν b h).IsPositive := by
  have h1ν : 0 < 1 + ν := by linarith
  rw [isPositive_iff, isotropicRectangular_axial, isotropicRectangular_shear,
    isotropicRectangular_bending]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Stiffness ratio `Γ = 5 / (12 (1 + ν))` of a non-degenerate isotropic rectangular section. -/
theorem isotropicRectangular_stiffnessRatio {E ν b h : ℝ}
    (hE : E ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) :
    (isotropicRectangular E ν b h).stiffnessRatio = 5 / (12 * (1 + ν)) := by
  rw [stiffnessRatio_def, isotropicRectangular_shear, isotropicRectangular_axial]
  by_cases h1ν : 1 + ν = 0
  · simp [h1ν]
  · field_simp; ring

/-- At Poisson's ratio `ν = 1 / 4`, an isotropic rectangular cross section with `5 / 6` shear
factor has stiffness ratio `Γ = 1 / 3`. -/
theorem isotropicRectangular_stiffnessRatio_quarter {E b h : ℝ}
    (hE : E ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) :
    (isotropicRectangular E (1 / 4) b h).stiffnessRatio = 1 / 3 := by
  rw [isotropicRectangular_stiffnessRatio hE hb hh]; norm_num

/-- Identity `EI = EA h^2 / 12` relating bending and axial stiffness of a rectangular section. -/
theorem isotropicRectangular_bending_eq_axial_mul_sq_div (E ν b h : ℝ) :
    (isotropicRectangular E ν b h).bending =
      (isotropicRectangular E ν b h).axial * h ^ 2 / 12 := by
  simp only [isotropicRectangular_bending, isotropicRectangular_axial]; ring

/-- Slenderness `s = √3 L / h` of a clamped-clamped isotropic rectangular column of buckling
length `L / 2`. -/
theorem isotropicRectangular_slenderness_half {E ν b h : ℝ} (L : ℝ)
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) :
    (isotropicRectangular E ν b h).slenderness (L / 2) = Real.sqrt 3 * L / h := by
  have hE0 : E ≠ 0 := hE.ne'; have hb0 : b ≠ 0 := hb.ne'; have hh0 : h ≠ 0 := hh.ne'
  have hba : (isotropicRectangular E ν b h).bending / (isotropicRectangular E ν b h).axial =
      h ^ 2 / 12 := by rw [isotropicRectangular_bending_eq_axial_mul_sq_div]; field_simp
  have hrad : (isotropicRectangular E ν b h).radiusOfInertia = h / (2 * Real.sqrt 3) := by
    have h12 : (12 : ℝ) = (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [radiusOfInertia_def, hba, h12, Real.sqrt_div (sq_nonneg h),
      Real.sqrt_sq hh.le, Real.sqrt_sq (by positivity)]
  rw [slenderness_def, hrad]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

/-- Squared slenderness `s^2 = 3 L^2 / h^2` of a clamped-clamped isotropic rectangular column
with buckling length `L / 2`. -/
theorem isotropicRectangular_slenderness_half_sq {E ν b h L : ℝ}
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) :
    ((isotropicRectangular E ν b h).slenderness (L / 2)) ^ 2 = 3 * L ^ 2 / h ^ 2 := by
  rw [isotropicRectangular_slenderness_half L hE hb hh, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]

/-- Slenderness `s = 4 √3 L / h` of a cantilever isotropic rectangular bar of buckling length
`2 L`. -/
theorem isotropicRectangular_slenderness_two {E ν b h : ℝ} (L : ℝ)
    (hE : 0 < E) (hb : 0 < b) (hh : 0 < h) :
    (isotropicRectangular E ν b h).slenderness (2 * L) = 4 * Real.sqrt 3 * L / h := by
  have h2L : (2 * L : ℝ) = (4 * L) / 2 := by ring
  rw [h2L, isotropicRectangular_slenderness_half (4 * L) hE hb hh]
  ring

/-- Conversion of sectional stiffnesses `(EA, GA_s, EI)` into sectional compliances
`(1 / EA, 1 / GA_s, 1 / EI)`. -/
def toCompliance (S : SectionStiffness) : SectionCompliance :=
  ⟨1 / S.axial, 1 / S.shear, 1 / S.bending⟩
theorem toCompliance_def (S : SectionStiffness) :
    S.toCompliance = ⟨1 / S.axial, 1 / S.shear, 1 / S.bending⟩ := by rfl
@[simp, grind =] theorem toCompliance_axial (S : SectionStiffness) :
    S.toCompliance.axial = 1 / S.axial := by rfl
@[simp, grind =] theorem toCompliance_shear (S : SectionStiffness) :
    S.toCompliance.shear = 1 / S.shear := by rfl
@[simp, grind =] theorem toCompliance_bending (S : SectionStiffness) :
    S.toCompliance.bending = 1 / S.bending := by rfl

end SectionStiffness

/-- Classical Euler critical buckling load `P_E = EI π^2 / L_b^2` for flexural stiffness `EI`
and effective buckling length `Lb`. -/
def eulerBucklingLoad (EI Lb : ℝ) : ℝ := EI * Real.pi ^ 2 / Lb ^ 2
theorem eulerBucklingLoad_def (EI Lb : ℝ) :
    eulerBucklingLoad EI Lb = EI * Real.pi ^ 2 / Lb ^ 2 := by rfl
/-- The Euler critical buckling load is strictly positive when `0 < EI` and `0 < Lb`. -/
theorem eulerBucklingLoad_pos {EI Lb : ℝ} (hEI : 0 < EI) (hLb : 0 < Lb) :
    0 < eulerBucklingLoad EI Lb := by rw [eulerBucklingLoad_def]; positivity

/-- Normalized Euler buckling load identity `P_E / EA = π^2 / s^2` in terms of column
slenderness `s = L_b / i_y`. -/
theorem eulerBucklingLoad_div_axial_eq {S : SectionStiffness} (hS : S.IsPositive)
    {Lb : ℝ} (hLb : 0 < Lb) :
    eulerBucklingLoad S.bending Lb / S.axial = Real.pi ^ 2 / (S.slenderness Lb) ^ 2 := by
  have hsl : (S.slenderness Lb) ^ 2 ≠ 0 := pow_ne_zero 2 (S.slenderness_pos hS hLb).ne'
  have ha : S.axial ≠ 0 := S.axial_ne_zero hS
  have hb : S.bending ≠ 0 := S.bending_ne_zero hS
  have hLb0 : Lb ≠ 0 := hLb.ne'
  rw [eq_div_iff hsl, S.sq_slenderness hS Lb, eulerBucklingLoad_def]; field_simp

namespace SectionCompliance

/-- Physical nonnegativity `0 ≤ C_a`, `0 ≤ C_s`, and `0 ≤ C_b` of sectional compliances. -/
def IsNonneg (C : SectionCompliance) : Prop := 0 ≤ C.axial ∧ 0 ≤ C.shear ∧ 0 ≤ C.bending
theorem isNonneg_def (C : SectionCompliance) :
    C.IsNonneg = (0 ≤ C.axial ∧ 0 ≤ C.shear ∧ 0 ≤ C.bending) := by rfl
@[simp, grind =] theorem isNonneg_iff (C : SectionCompliance) :
    C.IsNonneg ↔ 0 ≤ C.axial ∧ 0 ≤ C.shear ∧ 0 ≤ C.bending := by rfl
/-- Axial compliance `C_a` is nonnegative for a nonnegative compliance triple. -/
theorem axial_nonneg {C : SectionCompliance} (hC : C.IsNonneg) : 0 ≤ C.axial := by exact hC.1
/-- Shear compliance `C_s` is nonnegative for a nonnegative compliance triple. -/
theorem shear_nonneg {C : SectionCompliance} (hC : C.IsNonneg) : 0 ≤ C.shear := by exact hC.2.1
/-- Bending compliance `C_b` is nonnegative for a nonnegative compliance triple. -/
theorem bending_nonneg {C : SectionCompliance} (hC : C.IsNonneg) : 0 ≤ C.bending := by exact hC.2.2

end SectionCompliance

/-- A positive stiffness triple induces nonnegative sectional compliances. -/
theorem SectionStiffness.isNonneg_toCompliance {S : SectionStiffness} (hS : S.IsPositive) :
    S.toCompliance.IsNonneg := by
  simp [(axial_pos hS).le, (shear_pos hS).le, (bending_pos hS).le]

/-- Sectional compliance triple `(1 / EA, 0, 1 / EI)` for an extensible, shear-rigid Kirchhoff
beam. -/
def kirchhoffCompliance (EA EI : ℝ) : SectionCompliance := ⟨1 / EA, 0, 1 / EI⟩
theorem kirchhoffCompliance_def (EA EI : ℝ) :
    kirchhoffCompliance EA EI = ⟨1 / EA, 0, 1 / EI⟩ := by rfl
@[simp, grind =] theorem kirchhoffCompliance_axial (EA EI : ℝ) :
    (kirchhoffCompliance EA EI).axial = 1 / EA := by rfl
@[simp, grind =] theorem kirchhoffCompliance_shear (EA EI : ℝ) :
    (kirchhoffCompliance EA EI).shear = 0 := by rfl
@[simp, grind =] theorem kirchhoffCompliance_bending (EA EI : ℝ) :
    (kirchhoffCompliance EA EI).bending = 1 / EI := by rfl
/-- Kirchhoff sectional compliances are nonnegative when `0 ≤ EA` and `0 ≤ EI`. -/
theorem isNonneg_kirchhoffCompliance {EA EI : ℝ} (hEA : 0 ≤ EA) (hEI : 0 ≤ EI) :
    (kirchhoffCompliance EA EI).IsNonneg := by simp [hEA, hEI]

/-- Sectional compliance triple `(0, 0, 1 / EI)` for an inextensible, shear-rigid Euler
elastica. -/
def eulerCompliance (EI : ℝ) : SectionCompliance := ⟨0, 0, 1 / EI⟩
theorem eulerCompliance_def (EI : ℝ) : eulerCompliance EI = ⟨0, 0, 1 / EI⟩ := by rfl
@[simp, grind =] theorem eulerCompliance_axial (EI : ℝ) : (eulerCompliance EI).axial = 0 := by rfl
@[simp, grind =] theorem eulerCompliance_shear (EI : ℝ) : (eulerCompliance EI).shear = 0 := by rfl
@[simp, grind =] theorem eulerCompliance_bending (EI : ℝ) :
    (eulerCompliance EI).bending = 1 / EI := by rfl
/-- Euler elastica sectional compliances are nonnegative when `0 ≤ EI`. -/
theorem isNonneg_eulerCompliance {EI : ℝ} (hEI : 0 ≤ EI) :
    (eulerCompliance EI).IsNonneg := by simp [hEI]

/-- Zero compliance triple `(0, 0, 0)` representing a perfectly rigid beam segment. -/
def rigidCompliance : SectionCompliance := ⟨0, 0, 0⟩
theorem rigidCompliance_def : rigidCompliance = ⟨0, 0, 0⟩ := by rfl
@[simp, grind =] theorem rigidCompliance_axial : rigidCompliance.axial = 0 := by rfl
@[simp, grind =] theorem rigidCompliance_shear : rigidCompliance.shear = 0 := by rfl
@[simp, grind =] theorem rigidCompliance_bending : rigidCompliance.bending = 0 := by rfl
/-- Rigid sectional compliances are nonnegative. -/
theorem isNonneg_rigidCompliance : rigidCompliance.IsNonneg := by simp

/-! ### Pointwise Cosserat, Reissner, and Ziegler kinematics -/

/-- Centerline stretch `λ_s = √(vx^2 + vz^2)` associated with centerline tangent `(vx, vz)`. -/
def centerlineStretch (vx vz : ℝ) : ℝ := Real.sqrt (vx ^ 2 + vz ^ 2)
theorem centerlineStretch_def (vx vz : ℝ) :
    centerlineStretch vx vz = Real.sqrt (vx ^ 2 + vz ^ 2) := by rfl
@[simp, grind =] theorem centerlineStretch_one_zero : centerlineStretch 1 0 = 1 := by
  simp [centerlineStretch_def]
@[simp, grind =] theorem centerlineStretch_zero_one : centerlineStretch 0 1 = 1 := by
  simp [centerlineStretch_def]
@[simp, grind =] theorem centerlineStretch_zero_zero : centerlineStretch 0 0 = 0 := by
  simp [centerlineStretch_def]
/-- Centerline stretch is always nonnegative. -/
theorem centerlineStretch_nonneg (vx vz : ℝ) : 0 ≤ centerlineStretch vx vz := by
  rw [centerlineStretch_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem sq_centerlineStretch (vx vz : ℝ) :
    centerlineStretch vx vz ^ 2 = vx ^ 2 + vz ^ 2 := by
  rw [centerlineStretch_def]; exact Real.sq_sqrt (by positivity)
@[simp, grind =] theorem centerlineStretch_pos_iff (vx vz : ℝ) :
    0 < centerlineStretch vx vz ↔ vx ≠ 0 ∨ vz ≠ 0 := by
  rw [centerlineStretch_def, Real.sqrt_pos]
  constructor
  · intro h; by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; norm_num at h
  · rintro (hvx | hvz)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvx) (sq_nonneg vz)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg vx) (sq_pos_of_ne_zero hvz)
/-- Centerline stretch is strictly positive whenever `0 < vx`. -/
theorem centerlineStretch_pos_of_vx_pos {vx : ℝ} (hvx : 0 < vx) (vz : ℝ) :
    0 < centerlineStretch vx vz :=
  (centerlineStretch_pos_iff vx vz).mpr (Or.inl hvx.ne')

/-- Biot (engineering) axial strain `ε_s = λ_s - 1` of the deformed centerline. -/
def biotStrain (vx vz : ℝ) : ℝ := centerlineStretch vx vz - 1
theorem biotStrain_def (vx vz : ℝ) : biotStrain vx vz = centerlineStretch vx vz - 1 := by rfl
@[simp, grind =] theorem biotStrain_one_zero : biotStrain 1 0 = 0 := by simp [biotStrain_def]
@[simp, grind =] theorem biotStrain_zero_zero : biotStrain 0 0 = -1 := by simp [biotStrain_def]
@[simp, grind =] theorem one_add_biotStrain (vx vz : ℝ) :
    1 + biotStrain vx vz = centerlineStretch vx vz := by rw [biotStrain_def, add_sub_cancel]

/-- Shear distortion angle `χ = φ + arctan(vz / vx)` between the deformed centerline tangent
and the normal to the cross section. -/
def shearAngle (vx vz φ : ℝ) : ℝ := φ + Real.arctan (vz / vx)
theorem shearAngle_def (vx vz φ : ℝ) : shearAngle vx vz φ = φ + Real.arctan (vz / vx) := by rfl
@[simp, grind =] theorem shearAngle_vz_zero (vx φ : ℝ) : shearAngle vx 0 φ = φ := by
  simp [shearAngle_def]

private lemma sqrt_one_add_div_sq {vx : ℝ} (hvx : 0 < vx) (vz : ℝ) :
    Real.sqrt (1 + (vz / vx) ^ 2) = centerlineStretch vx vz / vx := by
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hrewrite : 1 + (vz / vx) ^ 2 = (vx ^ 2 + vz ^ 2) / vx ^ 2 := by field_simp
  rw [hrewrite, Real.sqrt_div (by positivity), Real.sqrt_sq hvx.le, centerlineStretch_def]

/-- Sine of the centerline tangent inclination `φ - χ` for `0 < vx`: `sin(φ - χ) = -vz / λ_s`. -/
theorem sin_sub_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    Real.sin (φ - shearAngle vx vz φ) = -vz / centerlineStretch vx vz := by
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hsub : φ - shearAngle vx vz φ = -Real.arctan (vz / vx) := by rw [shearAngle_def]; ring
  rw [hsub, Real.sin_neg, Real.sin_arctan, sqrt_one_add_div_sq hvx vz]; field_simp

/-- Cosine of the centerline tangent inclination `φ - χ` for `0 < vx`: `cos(φ - χ) = vx / λ_s`. -/
theorem cos_sub_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    Real.cos (φ - shearAngle vx vz φ) = vx / centerlineStretch vx vz := by
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hsub : φ - shearAngle vx vz φ = -Real.arctan (vz / vx) := by rw [shearAngle_def]; ring
  rw [hsub, Real.cos_neg, Real.cos_arctan, sqrt_one_add_div_sq hvx vz]; field_simp

/-- Cosine of the shear angle `χ` in terms of `(vx, vz, φ)` for `0 < vx`. -/
theorem cos_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    Real.cos (shearAngle vx vz φ) =
      vx / centerlineStretch vx vz * Real.cos φ -
        vz / centerlineStretch vx vz * Real.sin φ := by
  have hEq : shearAngle vx vz φ = φ - (φ - shearAngle vx vz φ) := by ring
  nth_rw 1 [hEq]; rw [Real.cos_sub, cos_sub_shearAngle hvx vz φ, sin_sub_shearAngle hvx vz φ]; ring

/-- Sine of the shear angle `χ` in terms of `(vx, vz, φ)` for `0 < vx`. -/
theorem sin_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    Real.sin (shearAngle vx vz φ) =
      vx / centerlineStretch vx vz * Real.sin φ +
        vz / centerlineStretch vx vz * Real.cos φ := by
  have hEq : shearAngle vx vz φ = φ - (φ - shearAngle vx vz φ) := by ring
  nth_rw 1 [hEq]; rw [Real.sin_sub, cos_sub_shearAngle hvx vz φ, sin_sub_shearAngle hvx vz φ]; ring

/-- Reissner generalized axial strain `ε = vx cos φ - vz sin φ - 1`. -/
def reissnerAxialStrain (vx vz φ : ℝ) : ℝ := vx * Real.cos φ - vz * Real.sin φ - 1
theorem reissnerAxialStrain_def (vx vz φ : ℝ) :
    reissnerAxialStrain vx vz φ = vx * Real.cos φ - vz * Real.sin φ - 1 := by rfl
@[simp, grind =] theorem reissnerAxialStrain_undeformed : reissnerAxialStrain 1 0 0 = 0 := by
  simp [reissnerAxialStrain_def]

/-- Reissner generalized shear strain `γ = vx sin φ + vz cos φ`. -/
def reissnerShearStrain (vx vz φ : ℝ) : ℝ := vx * Real.sin φ + vz * Real.cos φ
theorem reissnerShearStrain_def (vx vz φ : ℝ) :
    reissnerShearStrain vx vz φ = vx * Real.sin φ + vz * Real.cos φ := by rfl
@[simp, grind =] theorem reissnerShearStrain_undeformed : reissnerShearStrain 1 0 0 = 0 := by
  simp [reissnerShearStrain_def]

private lemma centerlineStretch_ne_zero_of_sin_cos {vx vz φ χ : ℝ}
    (hsin : Real.sin (φ - χ) = -vz / centerlineStretch vx vz)
    (hcos : Real.cos (φ - χ) = vx / centerlineStretch vx vz) :
    centerlineStretch vx vz ≠ 0 := by
  intro h0
  have hs0 : Real.sin (φ - χ) = 0 := by simpa [h0] using hsin
  have hc0 : Real.cos (φ - χ) = 0 := by simpa [h0] using hcos
  have h1 := Real.sin_sq_add_cos_sq (φ - χ); rw [hs0, hc0] at h1; norm_num at h1

/-- Geometric representation `ε = λ_s cos χ - 1` of the Reissner axial strain whenever `χ`
satisfies `sin(φ - χ) = -vz / λ_s` and `cos(φ - χ) = vx / λ_s`. -/
theorem reissnerAxialStrain_eq_mul_cos_sub_one {vx vz φ χ : ℝ}
    (hsin : Real.sin (φ - χ) = -vz / centerlineStretch vx vz)
    (hcos : Real.cos (φ - χ) = vx / centerlineStretch vx vz) :
    reissnerAxialStrain vx vz φ = centerlineStretch vx vz * Real.cos χ - 1 := by
  have hlam : centerlineStretch vx vz ≠ 0 := centerlineStretch_ne_zero_of_sin_cos hsin hcos
  have hvx : vx = centerlineStretch vx vz * Real.cos (φ - χ) := by
    rw [hcos, mul_div_cancel₀ _ hlam]
  have hvz : vz = -(centerlineStretch vx vz * Real.sin (φ - χ)) := by
    rw [hsin, mul_div_cancel₀ _ hlam, neg_neg]
  calc reissnerAxialStrain vx vz φ
      = centerlineStretch vx vz * Real.cos (φ - χ) * Real.cos φ -
          -(centerlineStretch vx vz * Real.sin (φ - χ)) * Real.sin φ - 1 := by
        rw [reissnerAxialStrain_def]
        linarith [congrArg (· * Real.cos φ) hvx, congrArg (· * Real.sin φ) hvz]
    _ = centerlineStretch vx vz *
          (Real.cos φ * Real.cos (φ - χ) + Real.sin φ * Real.sin (φ - χ)) - 1 := by ring
    _ = centerlineStretch vx vz * Real.cos (φ - (φ - χ)) - 1 := by rw [← Real.cos_sub]
    _ = centerlineStretch vx vz * Real.cos χ - 1 := by congr 3; ring

/-- Geometric representation `γ = λ_s sin χ` of the Reissner shear strain whenever `χ`
satisfies `sin(φ - χ) = -vz / λ_s` and `cos(φ - χ) = vx / λ_s`. -/
theorem reissnerShearStrain_eq_mul_sin {vx vz φ χ : ℝ}
    (hsin : Real.sin (φ - χ) = -vz / centerlineStretch vx vz)
    (hcos : Real.cos (φ - χ) = vx / centerlineStretch vx vz) :
    reissnerShearStrain vx vz φ = centerlineStretch vx vz * Real.sin χ := by
  have hlam : centerlineStretch vx vz ≠ 0 := centerlineStretch_ne_zero_of_sin_cos hsin hcos
  have hvx : vx = centerlineStretch vx vz * Real.cos (φ - χ) := by
    rw [hcos, mul_div_cancel₀ _ hlam]
  have hvz : vz = -(centerlineStretch vx vz * Real.sin (φ - χ)) := by
    rw [hsin, mul_div_cancel₀ _ hlam, neg_neg]
  calc reissnerShearStrain vx vz φ
      = centerlineStretch vx vz * Real.cos (φ - χ) * Real.sin φ +
          -(centerlineStretch vx vz * Real.sin (φ - χ)) * Real.cos φ := by
        rw [reissnerShearStrain_def]
        linarith [congrArg (· * Real.sin φ) hvx, congrArg (· * Real.cos φ) hvz]
    _ = centerlineStretch vx vz *
          (Real.sin φ * Real.cos (φ - χ) - Real.cos φ * Real.sin (φ - χ)) := by ring
    _ = centerlineStretch vx vz * Real.sin (φ - (φ - χ)) := by rw [← Real.sin_sub]
    _ = centerlineStretch vx vz * Real.sin χ := by congr 2; ring

/-- For `0 < vx`, the Reissner axial strain satisfies `ε = λ_s cos χ - 1` with
`χ = shearAngle vx vz φ`. -/
theorem reissnerAxialStrain_eq_centerlineStretch_mul_cos_shearAngle
    {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    reissnerAxialStrain vx vz φ =
      centerlineStretch vx vz * Real.cos (shearAngle vx vz φ) - 1 :=
  reissnerAxialStrain_eq_mul_cos_sub_one (sin_sub_shearAngle hvx vz φ)
    (cos_sub_shearAngle hvx vz φ)

/-- For `0 < vx`, the Reissner shear strain satisfies `γ = λ_s sin χ` with
`χ = shearAngle vx vz φ`. -/
theorem reissnerShearStrain_eq_centerlineStretch_mul_sin_shearAngle
    {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    reissnerShearStrain vx vz φ =
      centerlineStretch vx vz * Real.sin (shearAngle vx vz φ) :=
  reissnerShearStrain_eq_mul_sin (sin_sub_shearAngle hvx vz φ) (cos_sub_shearAngle hvx vz φ)

/-- Reissner horizontal centerline derivative reconstruction `x_s' = (1 + ε) cos φ + γ sin φ`. -/
def reissnerVelX (ε γ φ : ℝ) : ℝ := (1 + ε) * Real.cos φ + γ * Real.sin φ
theorem reissnerVelX_def (ε γ φ : ℝ) :
    reissnerVelX ε γ φ = (1 + ε) * Real.cos φ + γ * Real.sin φ := by rfl
@[simp, grind =] theorem reissnerVelX_zero : reissnerVelX 0 0 0 = 1 := by simp [reissnerVelX_def]

/-- Reissner vertical centerline derivative reconstruction `z_s' = γ cos φ - (1 + ε) sin φ`. -/
def reissnerVelZ (ε γ φ : ℝ) : ℝ := γ * Real.cos φ - (1 + ε) * Real.sin φ
theorem reissnerVelZ_def (ε γ φ : ℝ) :
    reissnerVelZ ε γ φ = γ * Real.cos φ - (1 + ε) * Real.sin φ := by rfl
@[simp, grind =] theorem reissnerVelZ_zero : reissnerVelZ 0 0 0 = 0 := by simp [reissnerVelZ_def]

@[simp, grind =] theorem reissnerVelX_strains (vx vz φ : ℝ) :
    reissnerVelX (reissnerAxialStrain vx vz φ) (reissnerShearStrain vx vz φ) φ = vx := by
  rw [reissnerVelX_def, reissnerAxialStrain_def, reissnerShearStrain_def]
  calc (1 + (vx * Real.cos φ - vz * Real.sin φ - 1)) * Real.cos φ +
        (vx * Real.sin φ + vz * Real.cos φ) * Real.sin φ
      = vx * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = vx := by rw [Real.sin_sq_add_cos_sq, mul_one]

@[simp, grind =] theorem reissnerVelZ_strains (vx vz φ : ℝ) :
    reissnerVelZ (reissnerAxialStrain vx vz φ) (reissnerShearStrain vx vz φ) φ = vz := by
  rw [reissnerVelZ_def, reissnerAxialStrain_def, reissnerShearStrain_def]
  calc (vx * Real.sin φ + vz * Real.cos φ) * Real.cos φ -
        (1 + (vx * Real.cos φ - vz * Real.sin φ - 1)) * Real.sin φ
      = vz * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = vz := by rw [Real.sin_sq_add_cos_sq, mul_one]

@[simp, grind =] theorem reissnerAxialStrain_vel (ε γ φ : ℝ) :
    reissnerAxialStrain (reissnerVelX ε γ φ) (reissnerVelZ ε γ φ) φ = ε := by
  rw [reissnerAxialStrain_def, reissnerVelX_def, reissnerVelZ_def]
  calc ((1 + ε) * Real.cos φ + γ * Real.sin φ) * Real.cos φ -
        (γ * Real.cos φ - (1 + ε) * Real.sin φ) * Real.sin φ - 1
      = (1 + ε) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 1 := by ring
    _ = ε := by rw [Real.sin_sq_add_cos_sq]; ring

@[simp, grind =] theorem reissnerShearStrain_vel (ε γ φ : ℝ) :
    reissnerShearStrain (reissnerVelX ε γ φ) (reissnerVelZ ε γ φ) φ = γ := by
  rw [reissnerShearStrain_def, reissnerVelX_def, reissnerVelZ_def]
  calc ((1 + ε) * Real.cos φ + γ * Real.sin φ) * Real.sin φ +
        (γ * Real.cos φ - (1 + ε) * Real.sin φ) * Real.cos φ
      = γ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = γ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Euclidean norm invariance `(1 + ε)^2 + γ^2 = vx^2 + vz^2` of the Reissner strain map. -/
@[simp, grind =] theorem one_add_reissnerAxialStrain_sq_add_shear_sq (vx vz φ : ℝ) :
    (1 + reissnerAxialStrain vx vz φ) ^ 2 + reissnerShearStrain vx vz φ ^ 2 =
      vx ^ 2 + vz ^ 2 := by
  rw [reissnerAxialStrain_def, reissnerShearStrain_def]
  calc (1 + (vx * Real.cos φ - vz * Real.sin φ - 1)) ^ 2 +
        (vx * Real.sin φ + vz * Real.cos φ) ^ 2
      = (vx ^ 2 + vz ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = vx ^ 2 + vz ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Euclidean norm identity `reissnerVelX^2 + reissnerVelZ^2 = (1 + ε)^2 + γ^2`. -/
@[simp, grind =] theorem reissnerVelX_sq_add_velZ_sq (ε γ φ : ℝ) :
    reissnerVelX ε γ φ ^ 2 + reissnerVelZ ε γ φ ^ 2 = (1 + ε) ^ 2 + γ ^ 2 := by
  rw [reissnerVelX_def, reissnerVelZ_def]
  calc ((1 + ε) * Real.cos φ + γ * Real.sin φ) ^ 2 +
        (γ * Real.cos φ - (1 + ε) * Real.sin φ) ^ 2
      = ((1 + ε) ^ 2 + γ ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = (1 + ε) ^ 2 + γ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Ziegler horizontal centerline derivative reconstruction `x_s' = (1 + ε_s) cos(φ - χ)`. -/
def zieglerVelX (εs φ χ : ℝ) : ℝ := (1 + εs) * Real.cos (φ - χ)
theorem zieglerVelX_def (εs φ χ : ℝ) :
    zieglerVelX εs φ χ = (1 + εs) * Real.cos (φ - χ) := by rfl
@[simp, grind =] theorem zieglerVelX_zero : zieglerVelX 0 0 0 = 1 := by simp [zieglerVelX_def]

/-- Ziegler vertical centerline derivative reconstruction `z_s' = -(1 + ε_s) sin(φ - χ)`. -/
def zieglerVelZ (εs φ χ : ℝ) : ℝ := -(1 + εs) * Real.sin (φ - χ)
theorem zieglerVelZ_def (εs φ χ : ℝ) :
    zieglerVelZ εs φ χ = -(1 + εs) * Real.sin (φ - χ) := by rfl
@[simp, grind =] theorem zieglerVelZ_zero : zieglerVelZ 0 0 0 = 0 := by simp [zieglerVelZ_def]

@[simp, grind =] theorem zieglerVelX_sq_add_velZ_sq (εs φ χ : ℝ) :
    zieglerVelX εs φ χ ^ 2 + zieglerVelZ εs φ χ ^ 2 = (1 + εs) ^ 2 := by
  rw [zieglerVelX_def, zieglerVelZ_def]
  calc ((1 + εs) * Real.cos (φ - χ)) ^ 2 + (-(1 + εs) * Real.sin (φ - χ)) ^ 2
      = (1 + εs) ^ 2 * (Real.sin (φ - χ) ^ 2 + Real.cos (φ - χ) ^ 2) := by ring
    _ = (1 + εs) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Centerline stretch of `(zieglerVelX εs φ χ, zieglerVelZ εs φ χ)` equals `1 + εs` whenever
`-1 ≤ εs`. -/
theorem centerlineStretch_zieglerVel {εs : ℝ} (hε : -1 ≤ εs) (φ χ : ℝ) :
    centerlineStretch (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) = 1 + εs := by
  rw [centerlineStretch_def, zieglerVelX_sq_add_velZ_sq, Real.sqrt_sq (by linarith)]

/-- Biot strain of `(zieglerVelX εs φ χ, zieglerVelZ εs φ χ)` recovers `εs` whenever `-1 ≤ εs`. -/
theorem biotStrain_zieglerVel {εs : ℝ} (hε : -1 ≤ εs) (φ χ : ℝ) :
    biotStrain (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) = εs := by
  rw [biotStrain_def, centerlineStretch_zieglerVel hε φ χ, add_sub_cancel_left]

/-- Shear angle of `(zieglerVelX εs φ χ, zieglerVelZ εs φ χ)` recovers `χ` when `-1 < εs` and
the centerline tangent inclination `φ - χ` lies in `(-π / 2, π / 2)`. -/
theorem shearAngle_zieglerVel {εs φ χ : ℝ} (hε : -1 < εs)
    (hlo : -(Real.pi / 2) < φ - χ) (hhi : φ - χ < Real.pi / 2) :
    shearAngle (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) φ = χ := by
  have h1ε : 1 + εs ≠ 0 := by linarith
  have hcos : Real.cos (φ - χ) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  have hdiv : zieglerVelZ εs φ χ / zieglerVelX εs φ χ = Real.tan (χ - φ) := by
    rw [zieglerVelZ_def, zieglerVelX_def, Real.tan_eq_sin_div_cos]
    have hsub : χ - φ = -(φ - χ) := by ring
    rw [hsub, Real.sin_neg, Real.cos_neg]; field_simp
  rw [shearAngle_def, hdiv, Real.arctan_tan (by linarith) (by linarith)]; ring

/-- Cosine of `shearAngle (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) φ` equals `cos χ` whenever
`-1 < εs` and `0 < cos(φ - χ)`. -/
theorem cos_shearAngle_zieglerVel {εs φ χ : ℝ} (hε : -1 < εs)
    (hcos : 0 < Real.cos (φ - χ)) :
    Real.cos (shearAngle (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) φ) = Real.cos χ := by
  have h1ε : 0 < 1 + εs := by linarith
  have hvx : 0 < zieglerVelX εs φ χ := by rw [zieglerVelX_def]; positivity
  have h1ε0 : 1 + εs ≠ 0 := h1ε.ne'
  rw [cos_shearAngle hvx, centerlineStretch_zieglerVel hε.le, zieglerVelX_def, zieglerVelZ_def]
  calc (1 + εs) * Real.cos (φ - χ) / (1 + εs) * Real.cos φ -
        -(1 + εs) * Real.sin (φ - χ) / (1 + εs) * Real.sin φ
      = Real.cos φ * Real.cos (φ - χ) + Real.sin φ * Real.sin (φ - χ) := by field_simp; ring
    _ = Real.cos (φ - (φ - χ)) := (Real.cos_sub φ (φ - χ)).symm
    _ = Real.cos χ := by congr 1; ring

/-- Sine of `shearAngle (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) φ` equals `sin χ` whenever
`-1 < εs` and `0 < cos(φ - χ)`. -/
theorem sin_shearAngle_zieglerVel {εs φ χ : ℝ} (hε : -1 < εs)
    (hcos : 0 < Real.cos (φ - χ)) :
    Real.sin (shearAngle (zieglerVelX εs φ χ) (zieglerVelZ εs φ χ) φ) = Real.sin χ := by
  have h1ε : 0 < 1 + εs := by linarith
  have hvx : 0 < zieglerVelX εs φ χ := by rw [zieglerVelX_def]; positivity
  have h1ε0 : 1 + εs ≠ 0 := h1ε.ne'
  rw [sin_shearAngle hvx, centerlineStretch_zieglerVel hε.le, zieglerVelX_def, zieglerVelZ_def]
  calc (1 + εs) * Real.cos (φ - χ) / (1 + εs) * Real.sin φ +
        -(1 + εs) * Real.sin (φ - χ) / (1 + εs) * Real.cos φ
      = Real.sin φ * Real.cos (φ - χ) - Real.cos φ * Real.sin (φ - χ) := by field_simp; ring
    _ = Real.sin (φ - (φ - χ)) := (Real.sin_sub φ (φ - χ)).symm
    _ = Real.sin χ := by congr 1; ring

/-- Reconstructing `zieglerVelX` from `(biotStrain vx vz, φ, shearAngle vx vz φ)` recovers `vx`
whenever `0 < vx`. -/
theorem zieglerVelX_biot_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    zieglerVelX (biotStrain vx vz) φ (shearAngle vx vz φ) = vx := by
  have hlam : centerlineStretch vx vz ≠ 0 := (centerlineStretch_pos_of_vx_pos hvx vz).ne'
  rw [zieglerVelX_def, one_add_biotStrain, cos_sub_shearAngle hvx vz φ, mul_div_cancel₀ _ hlam]

/-- Reconstructing `zieglerVelZ` from `(biotStrain vx vz, φ, shearAngle vx vz φ)` recovers `vz`
whenever `0 < vx`. -/
theorem zieglerVelZ_biot_shearAngle {vx : ℝ} (hvx : 0 < vx) (vz φ : ℝ) :
    zieglerVelZ (biotStrain vx vz) φ (shearAngle vx vz φ) = vz := by
  have hlam : centerlineStretch vx vz ≠ 0 := (centerlineStretch_pos_of_vx_pos hvx vz).ne'
  rw [zieglerVelZ_def, one_add_biotStrain, sin_sub_shearAngle hvx vz φ]; field_simp

/-- Kirchhoff zero-shear kinematics: when `χ = 0`, the Reissner shear strain vanishes. -/
@[simp, grind =] theorem reissnerShearStrain_zieglerVel_zero (εs φ : ℝ) :
    reissnerShearStrain (zieglerVelX εs φ 0) (zieglerVelZ εs φ 0) φ = 0 := by
  rw [reissnerShearStrain_def, zieglerVelX_def, zieglerVelZ_def, sub_zero]; ring

/-- Kirchhoff zero-shear kinematics: when `χ = 0`, the Reissner axial strain equals `ε_s`. -/
@[simp, grind =] theorem reissnerAxialStrain_zieglerVel_zero (εs φ : ℝ) :
    reissnerAxialStrain (zieglerVelX εs φ 0) (zieglerVelZ εs φ 0) φ = εs := by
  rw [reissnerAxialStrain_def, zieglerVelX_def, zieglerVelZ_def, sub_zero]
  calc (1 + εs) * Real.cos φ * Real.cos φ - -(1 + εs) * Real.sin φ * Real.sin φ - 1
      = (1 + εs) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 1 := by ring
    _ = εs := by rw [Real.sin_sq_add_cos_sq]; ring

/-- For `0 < vx` and `shearAngle vx vz φ = 0`, the Reissner shear strain vanishes. -/
theorem reissnerShearStrain_eq_zero_of_shearAngle_eq_zero {vx : ℝ} (hvx : 0 < vx)
    {vz φ : ℝ} (hχ : shearAngle vx vz φ = 0) : reissnerShearStrain vx vz φ = 0 := by
  rw [reissnerShearStrain_eq_centerlineStretch_mul_sin_shearAngle hvx vz φ, hχ, Real.sin_zero,
    mul_zero]

/-- For `0 < vx` and `shearAngle vx vz φ = 0`, the Reissner axial strain equals the Biot strain. -/
theorem reissnerAxialStrain_eq_biotStrain_of_shearAngle_eq_zero {vx : ℝ} (hvx : 0 < vx)
    {vz φ : ℝ} (hχ : shearAngle vx vz φ = 0) :
    reissnerAxialStrain vx vz φ = biotStrain vx vz := by
  rw [reissnerAxialStrain_eq_centerlineStretch_mul_cos_shearAngle hvx vz φ, hχ, Real.cos_zero,
    mul_one, biotStrain_def]

end Papers.arxiv_2410_04915
