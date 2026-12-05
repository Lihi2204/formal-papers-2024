module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "An Elementary Proof of a Remarkable Relation Between the Squircle and
   Lemniscate", arXiv:2411.19864 (v1), https://arxiv.org/abs/2411.19864, DOI:
   https://doi.org/10.1080/0025570X.2026.2649689. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate

/-!
# Planar Curves, Parameterizations, and Integrals for the Squircle and Lemniscate

This module defines the planar curves, radial projection, polar and radial parameterizations,
and arc-length and sector-area integrals studied in Z. Fiedorowicz and M. V. Ramalingam,
*An Elementary Proof of a Remarkable Relation Between the Squircle and Lemniscate*
(`arXiv:2411.19864v1`).

## Main definitions

* `Papers.arxiv_2411_19864.mkPlane`: embeds `(x, y) : ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2411_19864.lemniscateSet`, `firstQuadLemniscate`: the lemniscate of Bernoulli
  `(x² + y²)² = x² - y²` and its first-quadrant portion.
* `Papers.arxiv_2411_19864.squircleSet`, `squircleDisk`, `firstQuadSquircle`: the squircle
  `x⁴ + y⁴ = 1`, its enclosed disk `x⁴ + y⁴ ≤ 1`, and its first-quadrant portion.
* `Papers.arxiv_2411_19864.radialSquircleProj`: radial projection onto `squircleSet`.
* `Papers.arxiv_2411_19864.lemniscateRadialParam`, `lemniscatePolarParam`, `squirclePolarParam`:
  radial and polar parameterizations in the first quadrant.
* `Papers.arxiv_2411_19864.lemniscateArcLengthFromP`, `lemniscateArcLengthFromO`,
  `squircleSectorArea`: polar and radial arc-length and squircular sector-area integrals.

## Source correspondence

* `lemni_squircle_v7.tex`, Sections 1–3 (Theorem 1, Equations (6), (10), (16)–(17), (19)–(20),
  and Remark 8).
-/

@[expose] public section

open Real MeasureTheory Set

namespace Papers.arxiv_2411_19864

/-! ### Canonical Euclidean plane points -/

/-- Constructs a point in `EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkPlane (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem mkPlane_def (x y : ℝ) : mkPlane x y = WithLp.toLp 2 ![x, y] := rfl

@[simp]
theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl

@[simp]
theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

@[ext]
theorem plane_ext {p q : EuclideanSpace ℝ (Fin 2)} (hx : p 0 = q 0) (hy : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

@[simp]
theorem norm_sq_plane (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_mkPlane (x y : ℝ) : ‖mkPlane x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [norm_sq_plane]

/-- The point `P = (1, 0)` common to the positive horizontal axis, the squircle, and the
lemniscate. -/
noncomputable def basePointP : EuclideanSpace ℝ (Fin 2) := mkPlane 1 0

theorem basePointP_def : basePointP = mkPlane 1 0 := rfl

@[simp]
theorem basePointP_zero : basePointP 0 = 1 := rfl

@[simp]
theorem basePointP_one : basePointP 1 = 0 := rfl

/-! ### Lemniscate of Bernoulli and squircle subsets of `EuclideanSpace ℝ (Fin 2)` -/

/-- The lemniscate of Bernoulli `(x² + y²)² = x² - y²` in `EuclideanSpace ℝ (Fin 2)`. -/
def lemniscateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2}

theorem lemniscateSet_def :
    lemniscateSet = {p : EuclideanSpace ℝ (Fin 2) | (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2} :=
  rfl

@[simp]
theorem mem_lemniscateSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lemniscateSet ↔ (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2 := Iff.rfl

/-- The first-quadrant portion `x ≥ 0, y ≥ 0` of the lemniscate of Bernoulli. -/
def firstQuadLemniscate : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ lemniscateSet | 0 ≤ p 0 ∧ 0 ≤ p 1}

theorem firstQuadLemniscate_def :
    firstQuadLemniscate = {p ∈ lemniscateSet | 0 ≤ p 0 ∧ 0 ≤ p 1} := rfl

@[simp]
theorem mem_firstQuadLemniscate_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ firstQuadLemniscate ↔ p ∈ lemniscateSet ∧ 0 ≤ p 0 ∧ 0 ≤ p 1 := Iff.rfl

/-- The squircle (quartic Fermat curve) `x⁴ + y⁴ = 1` in `EuclideanSpace ℝ (Fin 2)`. -/
def squircleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ^ 4 + p 1 ^ 4 = 1}

theorem squircleSet_def :
    squircleSet = {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 4 + p 1 ^ 4 = 1} := rfl

@[simp]
theorem mem_squircleSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ squircleSet ↔ p 0 ^ 4 + p 1 ^ 4 = 1 := Iff.rfl

/-- The closed region `x⁴ + y⁴ ≤ 1` enclosed by the squircle. -/
def squircleDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ^ 4 + p 1 ^ 4 ≤ 1}

theorem squircleDisk_def :
    squircleDisk = {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 4 + p 1 ^ 4 ≤ 1} := rfl

@[simp]
theorem mem_squircleDisk_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ squircleDisk ↔ p 0 ^ 4 + p 1 ^ 4 ≤ 1 := Iff.rfl

/-- The first-quadrant portion `x ≥ 0, y ≥ 0` of the squircle `x⁴ + y⁴ = 1`. -/
def firstQuadSquircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ squircleSet | 0 ≤ p 0 ∧ 0 ≤ p 1}

theorem firstQuadSquircle_def :
    firstQuadSquircle = {p ∈ squircleSet | 0 ≤ p 0 ∧ 0 ≤ p 1} := rfl

@[simp]
theorem mem_firstQuadSquircle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ firstQuadSquircle ↔ p ∈ squircleSet ∧ 0 ≤ p 0 ∧ 0 ≤ p 1 := Iff.rfl

/-- Radial projection onto the squircle `x⁴ + y⁴ = 1`. For `p ≠ 0`, this scales `p` by
`(p 0 ^ 4 + p 1 ^ 4) ^ (-1 / 4 : ℝ)`; at the origin `0`, it returns the limiting diagonal point
`(2 ^ (-1 / 4 : ℝ), 2 ^ (-1 / 4 : ℝ))` along the ray `θ = π / 4`. -/
noncomputable def radialSquircleProj (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if p = 0 then mkPlane ((2 : ℝ) ^ (-1 / 4 : ℝ)) ((2 : ℝ) ^ (-1 / 4 : ℝ))
  else ((p 0 ^ 4 + p 1 ^ 4) ^ (-1 / 4 : ℝ)) • p

theorem radialSquircleProj_def (p : EuclideanSpace ℝ (Fin 2)) :
    radialSquircleProj p =
      if p = 0 then mkPlane ((2 : ℝ) ^ (-1 / 4 : ℝ)) ((2 : ℝ) ^ (-1 / 4 : ℝ))
      else ((p 0 ^ 4 + p 1 ^ 4) ^ (-1 / 4 : ℝ)) • p := rfl

@[simp]
theorem radialSquircleProj_zero :
    radialSquircleProj 0 = mkPlane ((2 : ℝ) ^ (-1 / 4 : ℝ)) ((2 : ℝ) ^ (-1 / 4 : ℝ)) := by
  simp [radialSquircleProj_def]

theorem radialSquircleProj_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    radialSquircleProj p = ((p 0 ^ 4 + p 1 ^ 4) ^ (-1 / 4 : ℝ)) • p := by
  simp [radialSquircleProj_def, hp]

/-! ### Radial and polar parameterizations -/

/-- The radial parameterization `(r √((1 + r²) / 2), r √((1 - r²) / 2))` of the first-quadrant
lemniscate for `r ∈ [0, 1]`. -/
noncomputable def lemniscateRadialParam (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (r * √((1 + r ^ 2) / 2)) (r * √((1 - r ^ 2) / 2))

theorem lemniscateRadialParam_def (r : ℝ) :
    lemniscateRadialParam r = mkPlane (r * √((1 + r ^ 2) / 2)) (r * √((1 - r ^ 2) / 2)) := rfl

@[simp]
theorem lemniscateRadialParam_zero_coord (r : ℝ) :
    lemniscateRadialParam r 0 = r * √((1 + r ^ 2) / 2) := rfl

@[simp]
theorem lemniscateRadialParam_one_coord (r : ℝ) :
    lemniscateRadialParam r 1 = r * √((1 - r ^ 2) / 2) := rfl

/-- The polar parameterization `(√(cos (2θ)) cos θ, √(cos (2θ)) sin θ)` of the first-quadrant
lemniscate for `θ ∈ [0, π / 4]`. -/
noncomputable def lemniscatePolarParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (√(Real.cos (2 * θ)) * Real.cos θ) (√(Real.cos (2 * θ)) * Real.sin θ)

theorem lemniscatePolarParam_def (θ : ℝ) :
    lemniscatePolarParam θ =
      mkPlane (√(Real.cos (2 * θ)) * Real.cos θ) (√(Real.cos (2 * θ)) * Real.sin θ) := rfl

@[simp]
theorem lemniscatePolarParam_zero_coord (θ : ℝ) :
    lemniscatePolarParam θ 0 = √(Real.cos (2 * θ)) * Real.cos θ := rfl

@[simp]
theorem lemniscatePolarParam_one_coord (θ : ℝ) :
    lemniscatePolarParam θ 1 = √(Real.cos (2 * θ)) * Real.sin θ := rfl

/-- The squared polar radius `r² = √2 / √(1 + cos²(2θ))` of the squircle `x⁴ + y⁴ = 1`. -/
noncomputable def squirclePolarRadiusSq (θ : ℝ) : ℝ :=
  √2 / √(1 + Real.cos (2 * θ) ^ 2)

theorem squirclePolarRadiusSq_def (θ : ℝ) :
    squirclePolarRadiusSq θ = √2 / √(1 + Real.cos (2 * θ) ^ 2) := rfl

/-- The polar parameterization `(√(r²(θ)) cos θ, √(r²(θ)) sin θ)` of the first-quadrant
squircle for `θ ∈ [0, π / 2]`. -/
noncomputable def squirclePolarParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (√(squirclePolarRadiusSq θ) * Real.cos θ) (√(squirclePolarRadiusSq θ) * Real.sin θ)

theorem squirclePolarParam_def (θ : ℝ) :
    squirclePolarParam θ =
      mkPlane (√(squirclePolarRadiusSq θ) * Real.cos θ)
        (√(squirclePolarRadiusSq θ) * Real.sin θ) := rfl

@[simp]
theorem squirclePolarParam_zero_coord (θ : ℝ) :
    squirclePolarParam θ 0 = √(squirclePolarRadiusSq θ) * Real.cos θ := rfl

@[simp]
theorem squirclePolarParam_one_coord (θ : ℝ) :
    squirclePolarParam θ 1 = √(squirclePolarRadiusSq θ) * Real.sin θ := rfl

/-! ### Arc-length and sector-area integrals -/

/-- The arc length `∫_{θ ∈ (0, β)} (cos (2θ))⁻¹/² dθ` along the first-quadrant lemniscate from
`P = (1, 0)` (`θ = 0`) to polar angle `β ∈ [0, π / 4]`. -/
noncomputable def lemniscateArcLengthFromP (β : ℝ) : ℝ :=
  ∫ θ in Ioo 0 β, 1 / √(Real.cos (2 * θ))

theorem lemniscateArcLengthFromP_def (β : ℝ) :
    lemniscateArcLengthFromP β = ∫ θ in Ioo 0 β, 1 / √(Real.cos (2 * θ)) := rfl

@[simp]
theorem lemniscateArcLengthFromP_zero : lemniscateArcLengthFromP 0 = 0 := by
  simp [lemniscateArcLengthFromP_def]

/-- The arc length `∫_{r ∈ (0, γ)} (1 - r⁴)⁻¹/² dr` along the first-quadrant lemniscate from the
origin `O = (0, 0)` (`r = 0`) to radial distance `γ ∈ [0, 1]`. -/
noncomputable def lemniscateArcLengthFromO (γ : ℝ) : ℝ :=
  ∫ r in Ioo 0 γ, 1 / √(1 - r ^ 4)

theorem lemniscateArcLengthFromO_def (γ : ℝ) :
    lemniscateArcLengthFromO γ = ∫ r in Ioo 0 γ, 1 / √(1 - r ^ 4) := rfl

@[simp]
theorem lemniscateArcLengthFromO_zero : lemniscateArcLengthFromO 0 = 0 := by
  simp [lemniscateArcLengthFromO_def]

/-- The area `(1 / √2) ∫₀^α (1 + cos²(2θ))⁻¹/² dθ` of the squircular sector bounded by the
positive horizontal axis, the squircle `x⁴ + y⁴ = 1`, and the ray at angle `α`. -/
noncomputable def squircleSectorArea (α : ℝ) : ℝ :=
  (1 / √2) * ∫ θ in (0 : ℝ)..α, 1 / √(1 + Real.cos (2 * θ) ^ 2)

theorem squircleSectorArea_def (α : ℝ) :
    squircleSectorArea α =
      (1 / √2) * ∫ θ in (0 : ℝ)..α, 1 / √(1 + Real.cos (2 * θ) ^ 2) := rfl

@[simp]
theorem squircleSectorArea_zero : squircleSectorArea 0 = 0 := by
  simp [squircleSectorArea_def]

/-- The radial angle `β(α) = (1 / 2) arccos(cos²(2α))` corresponding to `OC = OB²` for
`α ∈ [0, π / 4]`. -/
noncomputable def correspondingLemniscateAngle (α : ℝ) : ℝ :=
  (1 / 2) * Real.arccos (Real.cos (2 * α) ^ 2)

theorem correspondingLemniscateAngle_def (α : ℝ) :
    correspondingLemniscateAngle α = (1 / 2) * Real.arccos (Real.cos (2 * α) ^ 2) := rfl

@[simp]
theorem correspondingLemniscateAngle_zero : correspondingLemniscateAngle 0 = 0 := by
  simp [correspondingLemniscateAngle_def]

@[simp]
theorem correspondingLemniscateAngle_pi_div_four :
    correspondingLemniscateAngle (π / 4) = π / 4 := by
  rw [correspondingLemniscateAngle_def]
  have hcos : Real.cos (2 * (π / 4)) = 0 := by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
  rw [hcos]
  norm_num [Real.arccos_zero]
  ring

end Papers.arxiv_2411_19864
