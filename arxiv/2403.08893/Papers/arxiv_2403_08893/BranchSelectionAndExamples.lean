module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian,
   "Solving the Gibbs Problem with Algebraic Projective Geometry", arXiv:2403.08893,
   https://arxiv.org/abs/2403.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08893.AlgebraicGibbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Conic Branch Selection, Keplerian Orbit Recovery, and Worked Examples

Formalization of conic branch selection for the four cross-product solutions, three-dimensional
Keplerian orbit recovery, worked numerical examples, and source discrepancy counterexamples in
Mancini and Christian, *Solving the Gibbs Problem with Algebraic Projective Geometry*
(`arXiv:2403.08893`).

## Main declarations

* **Polar orbit branches and focal-conic equivalence**: `polarRadius`,
  `hyperbolaOtherBranchRadius`, `hyperbolaOtherBranchRadiusPrinted`,
  `polarRadius_eq_focalConic_denom`, `polarRadius_eq_iff`, `hyperbolaOtherBranchRadius_eq_iff`,
  and `branch_dichotomy_of_isOnConic`.
* **Determinant identities and branch selection across all four cross products**:
  `sum_sq_algParams_eq_div_ri`, `r_mul_sqrt_sum_sq_algParams`, `single_branch_cond_iff_same_sign`,
  `detK3`, `detK4`, `detK5`, `detK3_eq`, `detK4_eq`, `detK5_eq`,
  `fitCross456_123_branch_conditions`, `fitCross456_123_impossible_same_branch`,
  `fitCross123_456_impossible_same_branch`, and `fitCross456_456_impossible_same_branch`.
* **Three-dimensional Keplerian orbit carrier and worked examples**: `KeplerOrbit3D`,
  `KeplerOrbit3D.position`, `KeplerOrbit3D.semiMajorAxis`, `KeplerOrbit3D.ofEulerAngles`,
  `keplerOrbit3D_algebraicGibbs_recovery`, `section4ScaleOrbit`, `section4EulerOrbit`, and
  `fourCrossProductsBranchWitness`.
* **Source discrepancy counterexamples**: `erratum_other_branch_formula_false` and
  `erratum_appendix_denom_r1_false`.

## Source correspondence

From `main.tex`:
* Section "Numerical example": three-dimensional Keplerian orbit parameterization by Euler
  angles and recovery of orbital elements and periapsis direction.
* Appendix "Identifying the correct conic matrix": polar branch equations, determinant ratios
  $K_1, K_2, K_3$ (and symmetric counterparts $K_4, K_5$), branch-splitting proofs eliminating
  the three spurious cross products, and branch-splitting example.

## Formalization Notes

1. In Appendix "Identifying the correct conic matrix" of `arXiv:2403.08893`, the opposite branch
   of a hyperbola is printed as $r = p / (1 - e \cos \theta)$ (`hyperbolaOtherBranchRadiusPrinted`)
   rather than $r = p / (e \cos \theta - 1)$ (`hyperbolaOtherBranchRadius`). For $e > 1$ and
   $p > 0$, the printed expression is negative on the opposite-branch angular sector
   $e \cos \theta > 1$ and fails the focus-at-origin conic equation even where positive
   (`erratum_other_branch_formula_false`).
2. In Appendix "Identifying the correct conic matrix" of `arXiv:2403.08893`, the general
   expression for $X^2 + Y^2 + Z^2$ in terms of the $i$-th point prints $r_1$ in the denominator
   in place of $r_i$ (`erratum_appendix_denom_r1_false`; repaired in `sum_sq_algParams_eq_div_ri`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2403_08893

/-! ### 1. Polar Orbit Branches and Focal-Conic Equivalence -/

section PolarBranches

/-- Polar radial distance $r = p / (1 + e \cos \theta)$ on the primary focus-at-origin conic
branch. -/
def polarRadius (p e θ : ℝ) : ℝ := p / (1 + e * Real.cos θ)

/-- Polar radial distance $r = p / (e \cos \theta - 1)$ on the opposite branch of a hyperbola
with focus at the origin. -/
def hyperbolaOtherBranchRadius (p e θ : ℝ) : ℝ := p / (e * Real.cos θ - 1)

/-- Printed opposite-branch polar formula $r = p / (1 - e \cos \theta)$ from the source
appendix. -/
def hyperbolaOtherBranchRadiusPrinted (p e θ : ℝ) : ℝ := p / (1 - e * Real.cos θ)

/-- Definitional unfolding of `polarRadius`. -/
theorem polarRadius_def (p e θ : ℝ) :
    polarRadius p e θ = p / (1 + e * Real.cos θ) := rfl

/-- Definitional unfolding of `hyperbolaOtherBranchRadius`. -/
theorem hyperbolaOtherBranchRadius_def (p e θ : ℝ) :
    hyperbolaOtherBranchRadius p e θ = p / (e * Real.cos θ - 1) := rfl

/-- Definitional unfolding of `hyperbolaOtherBranchRadiusPrinted`. -/
theorem hyperbolaOtherBranchRadiusPrinted_def (p e θ : ℝ) :
    hyperbolaOtherBranchRadiusPrinted p e θ = p / (1 - e * Real.cos θ) := rfl

private lemma focal_polar_setup {X Y Z₂ e : ℝ}
    (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) (hXY : 0 < X ^ 2 + Y ^ 2)
    (he : e = Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂))) :
    Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) ≠ 0 ∧ Real.sqrt (X ^ 2 + Y ^ 2) ≠ 0 ∧
      e = Real.sqrt (X ^ 2 + Y ^ 2) / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) :=
  ⟨Real.sqrt_ne_zero'.mpr hXYZ, Real.sqrt_ne_zero'.mpr hXY, by rw [he, Real.sqrt_div hXY.le]⟩

/-- Expresses `polarRadius p e θ` in terms of the focal conic parameters `(X, Y, Z₂)` and planar
coordinates `(x, y)` at radius `r`. -/
theorem polarRadius_eq_focalConic_denom {X Y Z₂ p e θ x y r : ℝ}
    (hr : 0 < r) (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) (hXY : 0 < X ^ 2 + Y ^ 2)
    (hp : p = 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂))
    (he : e = Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂)))
    (hcos : Real.cos θ = (X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2)))
    (hden : Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + (X * x + Y * y) / r ≠ 0) :
    polarRadius p e θ = 1 / (Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + (X * x + Y * y) / r) := by
  obtain ⟨hR, hS, he_eq⟩ := focal_polar_setup hXYZ hXY he
  have hrne : r ≠ 0 := hr.ne'
  rw [polarRadius_def, hp, he_eq, hcos, eq_div_iff hden]
  have h1 : 1 + Real.sqrt (X ^ 2 + Y ^ 2) / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) *
      ((X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2))) =
      (Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + (X * x + Y * y) / r) /
        Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) := by
    field_simp
  rw [h1]
  field_simp
  exact div_self (fun h0 => hden (by field_simp; linarith))

/-- Characterization of the primary polar branch `r = polarRadius p e θ` as the linear-plus-norm
focal conic relation `r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + X * x + Y * y = 1`. -/
theorem polarRadius_eq_iff {X Y Z₂ p e θ x y r : ℝ}
    (hr : 0 < r) (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) (hXY : 0 < X ^ 2 + Y ^ 2)
    (hp : p = 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂))
    (he : e = Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂)))
    (hcos : Real.cos θ = (X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2)))
    (hne : 1 + e * Real.cos θ ≠ 0) :
    r = polarRadius p e θ ↔ r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + X * x + Y * y = 1 := by
  obtain ⟨hR, hS, he_eq⟩ := focal_polar_setup hXYZ hXY he
  have hrne : r ≠ 0 := hr.ne'
  rw [polarRadius_def, eq_div_iff hne, hp, he_eq, hcos]
  have hlhs : r * (1 + Real.sqrt (X ^ 2 + Y ^ 2) / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) *
      ((X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2)))) =
      (r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + X * x + Y * y) /
        Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) := by
    field_simp
    ring
  rw [hlhs, div_eq_div_iff hR hR, one_mul]
  simp [hR]

/-- Characterization of the opposite hyperbolic polar branch
`r = hyperbolaOtherBranchRadius p e θ` as
`-(r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)) + X * x + Y * y = 1`. -/
theorem hyperbolaOtherBranchRadius_eq_iff {X Y Z₂ p e θ x y r : ℝ}
    (hr : 0 < r) (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) (hXY : 0 < X ^ 2 + Y ^ 2)
    (hp : p = 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂))
    (he : e = Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂)))
    (hcos : Real.cos θ = (X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2)))
    (hne : e * Real.cos θ - 1 ≠ 0) :
    r = hyperbolaOtherBranchRadius p e θ ↔
      -(r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)) + X * x + Y * y = 1 := by
  obtain ⟨hR, hS, he_eq⟩ := focal_polar_setup hXYZ hXY he
  have hrne : r ≠ 0 := hr.ne'
  rw [hyperbolaOtherBranchRadius_def, eq_div_iff hne, hp, he_eq, hcos]
  have hlhs : r * (Real.sqrt (X ^ 2 + Y ^ 2) / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) *
      ((X * x + Y * y) / (r * Real.sqrt (X ^ 2 + Y ^ 2))) - 1) =
      (-(r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)) + X * x + Y * y) /
        Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) := by
    field_simp
    ring
  rw [hlhs, div_eq_div_iff hR hR, one_mul]
  simp [hR]

/-- Any planar point `(x, y)` at radius `r > 0` lying on `focalConicMatrix X Y Z₂` satisfies one
of the two linear-plus-norm branch equations. -/
theorem branch_dichotomy_of_isOnConic {X Y Z₂ x y r : ℝ}
    (hxy : x ^ 2 + y ^ 2 = r ^ 2) (hr : 0 < r) (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂)
    (hon : EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
      (EuclideanGeometry.affineToProj !₂[x, y])) :
    r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) + X * x + Y * y = 1 ∨
      -(r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)) + X * x + Y * y = 1 := by
  rw [isOnConic_focalConicMatrix_affineToProj_iff, hxy] at hon
  have hsq : (1 - X * x - Y * y) ^ 2 = (r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hXYZ.le]
    linarith [show (X * x + Y * y - 1) ^ 2 = (1 - X * x - Y * y) ^ 2 by ring]
  have hnonneg : 0 ≤ r * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) :=
    mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnonneg, abs_eq hnonneg] at hsqrt
  rcases hsqrt with hpos | hneg
  · left
    linarith
  · right
    linarith

end PolarBranches

/-! ### 2. Determinant Identities and Branch Selection Across All Four Cross Products -/

section BranchSelection

private lemma div_ri_sq_eq_det_ratio {s0 s1 s2 x y r K₁ K₂ : ℝ}
    (hs2 : s2 ≠ 0) (hr : r ≠ 0) (hK₁ : K₁ ≠ 0)
    (hcoord : x * (s0 / s2) + y * (s1 / s2) = (K₁ - K₂ * r) / K₁) :
    ((s2 - x * s0 - y * s1) / (r * s2)) ^ 2 = (K₂ / K₁) ^ 2 := by
  have hlin : (s2 - x * s0 - y * s1) / (r * s2) =
      (1 - (x * (s0 / s2) + y * (s1 / s2))) / r := by
    field_simp
    ring
  rw [hlin, hcoord]
  have hrat : (1 - (K₁ - K₂ * r) / K₁) / r = K₂ / K₁ := by
    field_simp
    ring
  rw [hrat]

/-- Repaired denominator-$r_i$ identity expressing $X^2 + Y^2 + Z^2$ symmetrically in terms of
any of the three points `(xᵢ, yᵢ)` with nonzero radius `rᵢ`. -/
theorem sum_sq_algParams_eq_div_ri {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2)
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0)
    (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0) :
    let s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X := s 0 / s 2
    let Y := s 1 / s 2
    let Z₂ := fitZSq x₁ y₁ r₁ X Y
    X ^ 2 + Y ^ 2 + Z₂ = ((s 2 - x₁ * s 0 - y₁ * s 1) / (r₁ * s 2)) ^ 2 ∧
      X ^ 2 + Y ^ 2 + Z₂ = ((s 2 - x₂ * s 0 - y₂ * s 1) / (r₂ * s 2)) ^ 2 ∧
      X ^ 2 + Y ^ 2 + Z₂ = ((s 2 - x₃ * s 0 - y₃ * s 1) / (r₃ * s 2)) ^ 2 := by
  dsimp only
  have hr₁ : r₁ ≠ 0 := left_ne_zero_of_fitCross123_two_ne_zero hs2
  have hK₁ : detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 :=
    detK1_ne_zero_of_fitCross123_two_ne_zero hs2
  have hsum := fitCross123_add_fitZSq_eq h1 hs2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, div_ri_sq_eq_det_ratio hs2 hr₁ hK₁ (fitCross123_coord_eq_one hs2)]
  · rw [hsum, div_ri_sq_eq_det_ratio hs2 hr₂ hK₁ (fitCross123_coord_eq_two hs2)]
  · rw [hsum, div_ri_sq_eq_det_ratio hs2 hr₃ hK₁ (fitCross123_coord_eq_three hs2)]

/-- Expresses $r \sqrt{X^2 + Y^2 + Z^2}$ as $r |K_2| / |K_1|$ for the primary cross-product
fit. -/
theorem r_mul_sqrt_sum_sq_algParams {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2)
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) (r : ℝ) :
    let s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X := s 0 / s 2
    let Y := s 1 / s 2
    r * Real.sqrt (X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y) =
      r * (|detK2 x₁ y₁ x₂ y₂ x₃ y₃| / |detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃|) := by
  dsimp only
  rw [fitCross123_add_fitZSq_eq h1 hs2, Real.sqrt_sq_eq_abs, abs_div]

/-- Equivalence between the single-branch radial condition and `K₁` and `K₂` sharing the same sign
(`K₁ * |K₂| = K₂ * |K₁|`). -/
theorem single_branch_cond_iff_same_sign {r K₁ K₂ : ℝ} (hr : 0 < r) (hK₁ : K₁ ≠ 0) :
    r * (|K₂| / |K₁|) + (K₁ - K₂ * r) / K₁ = 1 ↔ K₁ * |K₂| = K₂ * |K₁| := by
  have habs : |K₁| ≠ 0 := abs_ne_zero.mpr hK₁
  have hrne : r ≠ 0 := hr.ne'
  have hsum : r * (|K₂| / |K₁|) + (K₁ - K₂ * r) / K₁ - 1 =
      r * (K₁ * |K₂| - K₂ * |K₁|) / (K₁ * |K₁|) := by
    field_simp
    ring
  rw [← sub_eq_zero, hsum, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp [hrne, hK₁, habs, sub_eq_zero]

/-- Equivalence between the opposite-branch radial condition and `K₁` and `K₂` having opposite
signs (`K₁ * |K₂| = -(K₂ * |K₁|)`). -/
theorem opposite_branch_cond_iff_opp_sign {r K₁ K₂ : ℝ} (hr : 0 < r) (hK₁ : K₁ ≠ 0) :
    -(r * (|K₂| / |K₁|)) + (K₁ - K₂ * r) / K₁ = 1 ↔ K₁ * |K₂| = -(K₂ * |K₁|) := by
  have habs : |K₁| ≠ 0 := abs_ne_zero.mpr hK₁
  have hrne : r ≠ 0 := hr.ne'
  have hsum : -(r * (|K₂| / |K₁|)) + (K₁ - K₂ * r) / K₁ - 1 =
      -r * (K₁ * |K₂| + K₂ * |K₁|) / (K₁ * |K₁|) := by
    field_simp
    ring
  rw [← sub_eq_zero, hsum, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, mul_eq_zero]
  simp [hrne, hK₁, habs, add_eq_zero_iff_eq_neg]

/-- Determinant $K_3$ obtained from $K_1$ by negating $r_2$. -/
def detK3 (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) : ℝ :=
  detK1 x₁ y₁ r₁ x₂ y₂ (-r₂) x₃ y₃ r₃

/-- Determinant $K_4$ obtained from $K_1$ by negating $r_3$. -/
def detK4 (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) : ℝ :=
  detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ (-r₃)

/-- Determinant $K_5$ obtained from $K_1$ by negating both $r_2$ and $r_3$. -/
def detK5 (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) : ℝ :=
  detK1 x₁ y₁ r₁ x₂ y₂ (-r₂) x₃ y₃ (-r₃)

/-- Definitional unfolding of `detK3`. -/
theorem detK3_def (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK3 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ = detK1 x₁ y₁ r₁ x₂ y₂ (-r₂) x₃ y₃ r₃ := rfl

/-- Definitional unfolding of `detK4`. -/
theorem detK4_def (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK4 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ = detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ (-r₃) := rfl

/-- Definitional unfolding of `detK5`. -/
theorem detK5_def (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK5 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ = detK1 x₁ y₁ r₁ x₂ y₂ (-r₂) x₃ y₃ (-r₃) := rfl

/-- Explicit polynomial expansion of `detK3`. -/
theorem detK3_eq (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK3 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ =
      r₁ * (x₂ * y₃ - x₃ * y₂) - r₂ * (x₃ * y₁ - x₁ * y₃) + r₃ * (x₁ * y₂ - x₂ * y₁) := by
  rw [detK3_def, detK1_eq]
  ring

/-- Explicit polynomial expansion of `detK4`. -/
theorem detK4_eq (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK4 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ =
      r₁ * (x₂ * y₃ - x₃ * y₂) + r₂ * (x₃ * y₁ - x₁ * y₃) - r₃ * (x₁ * y₂ - x₂ * y₁) := by
  rw [detK4_def, detK1_eq]
  ring

/-- Explicit polynomial expansion of `detK5`. -/
theorem detK5_eq (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK5 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ =
      r₁ * (x₂ * y₃ - x₃ * y₂) - r₂ * (x₃ * y₁ - x₁ * y₃) - r₃ * (x₁ * y₂ - x₂ * y₁) := by
  rw [detK5_def, detK1_eq]
  ring

private lemma branch_conds_pos_sign {r R x y X Y K K₂ : ℝ}
    (hr : 0 < r) (hK : K ≠ 0)
    (hR : r * R = r * (|K₂| / |K|))
    (hxy : x * X + y * Y = (K - K₂ * r) / K) :
    (r * R + X * x + Y * y = 1 ↔ K₂ * |K| = K * |K₂|) ∧
      (-(r * R) + X * x + Y * y = 1 ↔ K₂ * |K| = -(K * |K₂|)) := by
  have h1 : r * R + X * x + Y * y = r * (|K₂| / |K|) + (K - K₂ * r) / K := by
    rw [hR, ← hxy]
    ring
  have h2 : -(r * R) + X * x + Y * y = -(r * (|K₂| / |K|)) + (K - K₂ * r) / K := by
    rw [hR, ← hxy]
    ring
  rw [h1, h2, single_branch_cond_iff_same_sign hr hK, opposite_branch_cond_iff_opp_sign hr hK]
  exact ⟨eq_comm, ⟨fun h => by linarith, fun h => by linarith⟩⟩

private lemma branch_conds_neg_sign {r R x y X Y K K₂ : ℝ}
    (hr : 0 < r) (hK : K ≠ 0)
    (hR : r * R = r * (|K₂| / |K|))
    (hxy : x * X + y * Y = (K - K₂ * (-r)) / K) :
    (r * R + X * x + Y * y = 1 ↔ K₂ * |K| = -(K * |K₂|)) ∧
      (-(r * R) + X * x + Y * y = 1 ↔ K₂ * |K| = K * |K₂|) := by
  have hxy' : x * X + y * Y = (K - (-K₂) * r) / K := by
    rw [hxy]
    ring
  have hpos := branch_conds_pos_sign hr hK (by simpa [abs_neg] using hR) hxy'
  rw [abs_neg] at hpos
  refine ⟨?_, ?_⟩
  · rw [hpos.1]
    constructor <;> intro h <;> linarith
  · rw [hpos.2]
    constructor <;> intro h <;> linarith

private lemma fitZSq_neg_of_opp_branch_pair {x₁ y₁ x₂ y₂ r₁ r₂ X Y R : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hR : X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y = R ^ 2)
    (hc1 : X * x₁ + Y * y₁ + R * r₁ = 1)
    (hc2 : X * x₂ + Y * y₂ - R * r₂ = 1) :
    fitZSq x₁ y₁ r₁ X Y < 0 := by
  set Z₂ := fitZSq x₁ y₁ r₁ X Y
  have hZ : Z₂ = R ^ 2 - (X ^ 2 + Y ^ 2) := by linarith
  have hA1 : X * x₁ + Y * y₁ = 1 - R * r₁ := by linarith
  have hA2 : X * x₂ + Y * y₂ = 1 + R * r₂ := by linarith
  have hp1 : Z₂ * r₁ ^ 2 = 2 * R * r₁ - 1 - (X * y₁ - Y * x₁) ^ 2 := by
    have hid : (X ^ 2 + Y ^ 2) * (x₁ ^ 2 + y₁ ^ 2) =
        (X * x₁ + Y * y₁) ^ 2 + (X * y₁ - Y * x₁) ^ 2 := by ring
    rw [h1, hA1] at hid
    linear_combination r₁ ^ 2 * hZ - hid
  have hp2 : Z₂ * r₂ ^ 2 = -2 * R * r₂ - 1 - (X * y₂ - Y * x₂) ^ 2 := by
    have hid : (X ^ 2 + Y ^ 2) * (x₂ ^ 2 + y₂ ^ 2) =
        (X * x₂ + Y * y₂) ^ 2 + (X * y₂ - Y * x₂) ^ 2 := by ring
    rw [h2, hA2] at hid
    linear_combination r₂ ^ 2 * hZ - hid
  have hsum : Z₂ * (r₁ * r₂ * (r₁ + r₂)) =
      -(r₁ + r₂) - r₂ * (X * y₁ - Y * x₁) ^ 2 - r₁ * (X * y₂ - Y * x₂) ^ 2 := by
    linear_combination r₂ * hp1 + r₁ * hp2
  have hu1 : 0 ≤ r₂ * (X * y₁ - Y * x₁) ^ 2 := by positivity
  have hu2 : 0 ≤ r₁ * (X * y₂ - Y * x₂) ^ 2 := by positivity
  have hneg : Z₂ * (r₁ * r₂ * (r₁ + r₂)) < 0 := by linarith
  have hpos : 0 < r₁ * r₂ * (r₁ + r₂) := by positivity
  exact (mul_neg_iff.mp hneg).resolve_left (fun h => absurd h.2 hpos.not_gt) |>.1

private lemma impossible_same_branch_of_opp_pair {K K₂ : ℝ} (hK : K ≠ 0) (hK₂ : K₂ ≠ 0)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : Prop)
    (h1 : (P₁ ↔ K₂ * |K| = K * |K₂|) ∧ (Q₁ ↔ K₂ * |K| = -(K * |K₂|)))
    (h2 : (P₂ ↔ K₂ * |K| = -(K * |K₂|)) ∧ (Q₂ ↔ K₂ * |K| = K * |K₂|)) :
    ¬ (P₁ ∧ P₂ ∧ P₃) ∧ ¬ (Q₁ ∧ Q₂ ∧ Q₃) := by
  have habs : |K| ≠ 0 := abs_ne_zero.mpr hK
  have hprod : K₂ * |K| ≠ 0 := mul_ne_zero hK₂ habs
  refine ⟨?_, ?_⟩
  · rintro ⟨hp1, hp2, _⟩
    rw [h1.1] at hp1
    rw [h2.1] at hp2
    exact hprod (by linarith)
  · rintro ⟨hq1, hq2, _⟩
    rw [h1.2] at hq1
    rw [h2.2] at hq2
    exact hprod (by linarith)

/-- Branch-selection conditions for the second cross product `fitCross456_123`: points 1 and 3
require `K₂` and `K₃` to share the same sign, whereas point 2 requires opposite signs. -/
theorem fitCross456_123_branch_conditions {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hs2 : fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    let s₂ := fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₂ := s₂ 0 / s₂ 2
    let Y₂ := s₂ 1 / s₂ 2
    let R₂ := Real.sqrt (X₂ ^ 2 + Y₂ ^ 2 + fitZSq x₁ y₁ r₁ X₂ Y₂)
    let K₂ := detK2 x₁ y₁ x₂ y₂ x₃ y₃
    let K₃ := detK3 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃
    (r₁ * R₂ + X₂ * x₁ + Y₂ * y₁ = 1 ↔ K₂ * |K₃| = K₃ * |K₂|) ∧
      (r₂ * R₂ + X₂ * x₂ + Y₂ * y₂ = 1 ↔ K₂ * |K₃| = -(K₃ * |K₂|)) ∧
      (r₃ * R₂ + X₂ * x₃ + Y₂ * y₃ = 1 ↔ K₂ * |K₃| = K₃ * |K₂|) := by
  dsimp only
  have hs2' : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) r₃ 2 ≠ 0 := by
    simpa [fitCross456_123_eq] using hs2
  have hK₃ : detK3 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 :=
    detK1_ne_zero_of_fitCross123_two_ne_zero hs2'
  have hR₁ := r_mul_sqrt_sum_sq_algParams h1 hs2' r₁
  have hR₂ := r_mul_sqrt_sum_sq_algParams h1 hs2' r₂
  have hR₃ := r_mul_sqrt_sum_sq_algParams h1 hs2' r₃
  have hc₁ := fitCross123_coord_eq_one hs2'
  have hc₂ := fitCross123_coord_eq_two hs2'
  have hc₃ := fitCross123_coord_eq_three hs2'
  simp only [← fitCross456_123_eq, ← detK3_def] at hR₁ hR₂ hR₃ hc₁ hc₂ hc₃
  exact ⟨(branch_conds_pos_sign hr₁ hK₃ hR₁ hc₁).1,
    (branch_conds_neg_sign hr₂ hK₃ hR₂ hc₂).1,
    (branch_conds_pos_sign hr₃ hK₃ hR₃ hc₃).1⟩

private lemma opp12_impossible_same_branch {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ s₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hs3_sign : s₃ = r₃ ∨ s₃ = -r₃)
    (hK₂ : detK2 x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0)
    (hs : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) s₃ 2 ≠ 0) :
    let s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) s₃
    let X := s 0 / s 2
    let Y := s 1 / s 2
    let R := Real.sqrt (X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y)
    ¬ (r₁ * R + X * x₁ + Y * y₁ = 1 ∧
        r₂ * R + X * x₂ + Y * y₂ = 1 ∧
        r₃ * R + X * x₃ + Y * y₃ = 1) ∧
      ¬ (-(r₁ * R) + X * x₁ + Y * y₁ = 1 ∧
          -(r₂ * R) + X * x₂ + Y * y₂ = 1 ∧
          -(r₃ * R) + X * x₃ + Y * y₃ = 1) ∧
      fitZSq x₁ y₁ r₁ X Y < 0 := by
  dsimp only
  set s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) s₃
  set X := s 0 / s 2
  set Y := s 1 / s 2
  set K₂ := detK2 x₁ y₁ x₂ y₂ x₃ y₃
  set K := detK1 x₁ y₁ r₁ x₂ y₂ (-r₂) x₃ y₃ s₃
  have hK : K ≠ 0 := detK1_ne_zero_of_fitCross123_two_ne_zero hs
  have hR₁ := r_mul_sqrt_sum_sq_algParams h1 hs r₁
  have hR₂ := r_mul_sqrt_sum_sq_algParams h1 hs r₂
  have hR₃ := r_mul_sqrt_sum_sq_algParams h1 hs r₃
  have hc₁ := fitCross123_coord_eq_one hs
  have hc₂ := fitCross123_coord_eq_two hs
  have hc₃ := fitCross123_coord_eq_three hs
  have hsum := fitCross123_add_fitZSq_eq h1 hs
  have hb1 := branch_conds_pos_sign hr₁ hK hR₁ hc₁
  have hb2 := branch_conds_neg_sign hr₂ hK hR₂ hc₂
  have _ : (r₃ * Real.sqrt (X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y) + X * x₃ + Y * y₃ = 1 ↔
      K₂ * |K| = K * |K₂|) ∨
      (r₃ * Real.sqrt (X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y) + X * x₃ + Y * y₃ = 1 ↔
      K₂ * |K| = -(K * |K₂|)) := by
    rcases hs3_sign with rfl | rfl
    · exact Or.inl (branch_conds_pos_sign hr₃ hK hR₃ hc₃).1
    · exact Or.inr (branch_conds_neg_sign hr₃ hK hR₃ hc₃).1
  obtain ⟨hocc, hopp⟩ := impossible_same_branch_of_opp_pair hK hK₂ _ _ _ _ _ _ hb1 hb2
  refine ⟨hocc, hopp, ?_⟩
  have h1c : X * x₁ + Y * y₁ + (K₂ / K) * r₁ = 1 := by
    change x₁ * X + y₁ * Y = (K - K₂ * r₁) / K at hc₁
    rw [mul_comm X x₁, mul_comm Y y₁, hc₁]
    field_simp
    ring
  have h2c : X * x₂ + Y * y₂ - (K₂ / K) * r₂ = 1 := by
    change x₂ * X + y₂ * Y = (K - K₂ * (-r₂)) / K at hc₂
    rw [mul_comm X x₂, mul_comm Y y₂, hc₂]
    field_simp
    ring
  exact fitZSq_neg_of_opp_branch_pair h1 h2 hr₁ hr₂ hsum h1c h2c

/-- Impossibility of all three points lying on a single branch for `fitCross456_123`, together with
strict hyperbolicity (`fitZSq < 0`). -/
theorem fitCross456_123_impossible_same_branch {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hK₂ : detK2 x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0)
    (hs2 : fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    let s₂ := fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₂ := s₂ 0 / s₂ 2
    let Y₂ := s₂ 1 / s₂ 2
    let R₂ := Real.sqrt (X₂ ^ 2 + Y₂ ^ 2 + fitZSq x₁ y₁ r₁ X₂ Y₂)
    ¬ (r₁ * R₂ + X₂ * x₁ + Y₂ * y₁ = 1 ∧
        r₂ * R₂ + X₂ * x₂ + Y₂ * y₂ = 1 ∧
        r₃ * R₂ + X₂ * x₃ + Y₂ * y₃ = 1) ∧
      ¬ (-(r₁ * R₂) + X₂ * x₁ + Y₂ * y₁ = 1 ∧
          -(r₂ * R₂) + X₂ * x₂ + Y₂ * y₂ = 1 ∧
          -(r₃ * R₂) + X₂ * x₃ + Y₂ * y₃ = 1) ∧
      fitZSq x₁ y₁ r₁ X₂ Y₂ < 0 := by
  dsimp only
  rw [fitCross456_123_eq] at hs2 ⊢
  exact opp12_impossible_same_branch h1 h2 hr₁ hr₂ hr₃ (Or.inl rfl) hK₂ hs2

/-- Impossibility of all three points lying on a single branch for `fitCross123_456` (splitting
points 1 and 2 against point 3), together with strict hyperbolicity (`fitZSq < 0`). -/
theorem fitCross123_456_impossible_same_branch {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h3 : x₃ ^ 2 + y₃ ^ 2 = r₃ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hK₂ : detK2 x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0)
    (hs3 : fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    let s₃ := fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₃ := s₃ 0 / s₃ 2
    let Y₃ := s₃ 1 / s₃ 2
    let R₃ := Real.sqrt (X₃ ^ 2 + Y₃ ^ 2 + fitZSq x₁ y₁ r₁ X₃ Y₃)
    ¬ (r₁ * R₃ + X₃ * x₁ + Y₃ * y₁ = 1 ∧
        r₂ * R₃ + X₃ * x₂ + Y₃ * y₂ = 1 ∧
        r₃ * R₃ + X₃ * x₃ + Y₃ * y₃ = 1) ∧
      ¬ (-(r₁ * R₃) + X₃ * x₁ + Y₃ * y₁ = 1 ∧
          -(r₂ * R₃) + X₃ * x₂ + Y₃ * y₂ = 1 ∧
          -(r₃ * R₃) + X₃ * x₃ + Y₃ * y₃ = 1) ∧
      fitZSq x₁ y₁ r₁ X₃ Y₃ < 0 := by
  dsimp only
  have hs3' : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ (-r₃) 2 ≠ 0 := by
    simpa [fitCross123_456_eq] using hs3
  have hK₄ : detK4 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 :=
    detK1_ne_zero_of_fitCross123_two_ne_zero hs3'
  have hR₁ := r_mul_sqrt_sum_sq_algParams h1 hs3' r₁
  have hR₂ := r_mul_sqrt_sum_sq_algParams h1 hs3' r₂
  have hR₃ := r_mul_sqrt_sum_sq_algParams h1 hs3' r₃
  have hc₁ := fitCross123_coord_eq_one hs3'
  have hc₂ := fitCross123_coord_eq_two hs3'
  have hc₃ := fitCross123_coord_eq_three hs3'
  have hsum := fitCross123_add_fitZSq_eq h1 hs3'
  simp only [← fitCross123_456_eq, ← detK4_def] at hR₁ hR₂ hR₃ hc₁ hc₂ hc₃ hsum
  have hb1 := branch_conds_pos_sign hr₁ hK₄ hR₁ hc₁
  have hb2 := branch_conds_pos_sign hr₂ hK₄ hR₂ hc₂
  have hb3 := branch_conds_neg_sign hr₃ hK₄ hR₃ hc₃
  have _ := hb2
  obtain ⟨hocc, hopp⟩ := impossible_same_branch_of_opp_pair hK₄ hK₂ _ _ _ _ _ _ hb1 hb3
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p1, p2, p3⟩
    exact hocc ⟨p1, p3, p2⟩
  · rintro ⟨q1, q2, q3⟩
    exact hopp ⟨q1, q3, q2⟩
  · set s₃ := fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    set X₃ := s₃ 0 / s₃ 2
    set Y₃ := s₃ 1 / s₃ 2
    set K₂ := detK2 x₁ y₁ x₂ y₂ x₃ y₃
    set K₄ := detK4 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃
    have h1c : X₃ * x₁ + Y₃ * y₁ + (K₂ / K₄) * r₁ = 1 := by
      rw [mul_comm X₃ x₁, mul_comm Y₃ y₁, hc₁]
      field_simp
      ring
    have h3c : X₃ * x₃ + Y₃ * y₃ - (K₂ / K₄) * r₃ = 1 := by
      rw [mul_comm X₃ x₃, mul_comm Y₃ y₃, hc₃]
      field_simp
      ring
    exact fitZSq_neg_of_opp_branch_pair h1 h3 hr₁ hr₃ hsum h1c h3c

/-- Impossibility of all three points lying on a single branch for `fitCross456_456` (splitting
point 1 against points 2 and 3), together with strict hyperbolicity (`fitZSq < 0`). -/
theorem fitCross456_456_impossible_same_branch {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hK₂ : detK2 x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0)
    (hs4 : fitCross456_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    let s₄ := fitCross456_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₄ := s₄ 0 / s₄ 2
    let Y₄ := s₄ 1 / s₄ 2
    let R₄ := Real.sqrt (X₄ ^ 2 + Y₄ ^ 2 + fitZSq x₁ y₁ r₁ X₄ Y₄)
    ¬ (r₁ * R₄ + X₄ * x₁ + Y₄ * y₁ = 1 ∧
        r₂ * R₄ + X₄ * x₂ + Y₄ * y₂ = 1 ∧
        r₃ * R₄ + X₄ * x₃ + Y₄ * y₃ = 1) ∧
      ¬ (-(r₁ * R₄) + X₄ * x₁ + Y₄ * y₁ = 1 ∧
          -(r₂ * R₄) + X₄ * x₂ + Y₄ * y₂ = 1 ∧
          -(r₃ * R₄) + X₄ * x₃ + Y₄ * y₃ = 1) ∧
      fitZSq x₁ y₁ r₁ X₄ Y₄ < 0 := by
  dsimp only
  rw [fitCross456_456_eq] at hs4 ⊢
  exact opp12_impossible_same_branch h1 h2 hr₁ hr₂ hr₃ (Or.inr rfl) hK₂ hs4

end BranchSelection

/-! ### 3. Three-Dimensional Keplerian Orbit Carrier and Symbolic Recovery -/

section KeplerOrbit3DRecovery

private lemma norm_toLp_three_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

private lemma inner_toLp_three_eq_zero {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h : a₁ * a₂ + b₁ * b₂ + c₁ * c₂ = 0) :
    ⟪(!₂[a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)), !₂[a₂, b₂, c₂]⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simpa [dotProduct, Fin.sum_univ_three] using h

/-- Three-dimensional Keplerian orbit parameterized by semi-latus rectum `semiLatusRectum`,
eccentricity `eccentricity`, and a right-handed orthonormal perifocal frame
`(perifocalP, perifocalQ, perifocalW)`. -/
@[ext]
structure KeplerOrbit3D where
  /-- Semi-latus rectum $p > 0$. -/
  semiLatusRectum : ℝ
  /-- Orbital eccentricity $e \ge 0$. -/
  eccentricity : ℝ
  /-- Unit periapsis direction vector $\hat{\mathbf{p}}$. -/
  perifocalP : EuclideanSpace ℝ (Fin 3)
  /-- Unit in-plane quadrature direction vector $\hat{\mathbf{q}}$. -/
  perifocalQ : EuclideanSpace ℝ (Fin 3)
  /-- Unit orbit-normal vector $\hat{\mathbf{w}} = \hat{\mathbf{p}} \times \hat{\mathbf{q}}$. -/
  perifocalW : EuclideanSpace ℝ (Fin 3)
  /-- Positivity of the semi-latus rectum. -/
  semiLatusRectum_pos : 0 < semiLatusRectum
  /-- Nonnegativity of the eccentricity. -/
  eccentricity_nonneg : 0 ≤ eccentricity
  /-- Unit-norm condition on `perifocalP`. -/
  norm_perifocalP : ‖perifocalP‖ = 1
  /-- Unit-norm condition on `perifocalQ`. -/
  norm_perifocalQ : ‖perifocalQ‖ = 1
  /-- Unit-norm condition on `perifocalW`. -/
  norm_perifocalW : ‖perifocalW‖ = 1
  /-- Orthogonality of `perifocalP` and `perifocalQ`. -/
  inner_perifocalPQ : ⟪perifocalP, perifocalQ⟫_ℝ = 0
  /-- Orthogonality of `perifocalQ` and `perifocalW`. -/
  inner_perifocalQW : ⟪perifocalQ, perifocalW⟫_ℝ = 0
  /-- Orthogonality of `perifocalP` and `perifocalW`. -/
  inner_perifocalPW : ⟪perifocalP, perifocalW⟫_ℝ = 0
  /-- Right-handed orientation $\hat{\mathbf{p}} \times \hat{\mathbf{q}} = \hat{\mathbf{w}}$. -/
  cross3_perifocalPQ : cross3 perifocalP perifocalQ = perifocalW

namespace KeplerOrbit3D

/-- Three-dimensional inertial position vector along `orb` at true anomaly `θ`. -/
def position (orb : KeplerOrbit3D) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarRadius orb.semiLatusRectum orb.eccentricity θ •
    (Real.cos θ • orb.perifocalP + Real.sin θ • orb.perifocalQ)

/-- Semi-major axis $a = p / (1 - e^2)$ of `orb`. -/
def semiMajorAxis (orb : KeplerOrbit3D) : ℝ :=
  orb.semiLatusRectum / (1 - orb.eccentricity ^ 2)

/-- Definitional unfolding of `KeplerOrbit3D.position`. -/
theorem position_def (orb : KeplerOrbit3D) (θ : ℝ) :
    orb.position θ =
      polarRadius orb.semiLatusRectum orb.eccentricity θ •
        (Real.cos θ • orb.perifocalP + Real.sin θ • orb.perifocalQ) := rfl

/-- Definitional unfolding of `KeplerOrbit3D.semiMajorAxis`. -/
theorem semiMajorAxis_def (orb : KeplerOrbit3D) :
    orb.semiMajorAxis = orb.semiLatusRectum / (1 - orb.eccentricity ^ 2) := rfl

/-- Constructs a `KeplerOrbit3D` from semi-latus rectum `p > 0`, eccentricity `e ≥ 0`, and 3-1-3
Euler angles `(inc, raan, argp)` (inclination, right ascension of ascending node, and argument
of periapsis). -/
def ofEulerAngles (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e) (inc raan argp : ℝ) : KeplerOrbit3D where
  semiLatusRectum := p
  eccentricity := e
  perifocalP :=
    !₂[Real.cos raan * Real.cos argp - Real.sin raan * Real.sin argp * Real.cos inc,
       Real.sin raan * Real.cos argp + Real.cos raan * Real.sin argp * Real.cos inc,
       Real.sin argp * Real.sin inc]
  perifocalQ :=
    !₂[-Real.cos raan * Real.sin argp - Real.sin raan * Real.cos argp * Real.cos inc,
       -Real.sin raan * Real.sin argp + Real.cos raan * Real.cos argp * Real.cos inc,
       Real.cos argp * Real.sin inc]
  perifocalW :=
    !₂[Real.sin raan * Real.sin inc,
       -Real.cos raan * Real.sin inc,
       Real.cos inc]
  semiLatusRectum_pos := hp
  eccentricity_nonneg := he
  norm_perifocalP := by
    exact norm_toLp_three_eq_one <| by
      have hi := Real.cos_sq_add_sin_sq inc
      have hO := Real.cos_sq_add_sin_sq raan
      have hw := Real.cos_sq_add_sin_sq argp
      linear_combination (Real.cos argp ^ 2 + Real.sin argp ^ 2 * Real.cos inc ^ 2) * hO +
        Real.sin argp ^ 2 * hi + hw
  norm_perifocalQ := by
    exact norm_toLp_three_eq_one <| by
      have hi := Real.cos_sq_add_sin_sq inc
      have hO := Real.cos_sq_add_sin_sq raan
      have hw := Real.cos_sq_add_sin_sq argp
      linear_combination (Real.sin argp ^ 2 + Real.cos argp ^ 2 * Real.cos inc ^ 2) * hO +
        Real.cos argp ^ 2 * hi + hw
  norm_perifocalW := by
    exact norm_toLp_three_eq_one <| by
      have hi := Real.cos_sq_add_sin_sq inc
      have hO := Real.cos_sq_add_sin_sq raan
      linear_combination Real.sin inc ^ 2 * hO + hi
  inner_perifocalPQ := by
    exact inner_toLp_three_eq_zero <| by
      have hi := Real.cos_sq_add_sin_sq inc
      have hO := Real.cos_sq_add_sin_sq raan
      linear_combination (-Real.cos argp * Real.sin argp * (1 - Real.cos inc ^ 2)) * hO +
        (Real.cos argp * Real.sin argp) * hi
  inner_perifocalQW := by
    exact inner_toLp_three_eq_zero <| by
      have hO := Real.cos_sq_add_sin_sq raan
      linear_combination (-Real.cos argp * Real.cos inc * Real.sin inc) * hO
  inner_perifocalPW := by
    exact inner_toLp_three_eq_zero <| by
      have hO := Real.cos_sq_add_sin_sq raan
      linear_combination (-Real.sin argp * Real.cos inc * Real.sin inc) * hO
  cross3_perifocalPQ := by
    have hO := Real.cos_sq_add_sin_sq raan
    have hw := Real.cos_sq_add_sin_sq argp
    ext i
    fin_cases i <;> simp [cross_apply]
    · linear_combination Real.sin raan * Real.sin inc * hw
    · linear_combination -Real.cos raan * Real.sin inc * hw
    · linear_combination Real.cos inc * (Real.cos argp ^ 2 + Real.sin argp ^ 2) * hO +
        Real.cos inc * hw

/-- Semi-latus rectum of `KeplerOrbit3D.ofEulerAngles`. -/
@[simp] theorem ofEulerAngles_semiLatusRectum (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e)
    (inc raan argp : ℝ) :
    (KeplerOrbit3D.ofEulerAngles p e hp he inc raan argp).semiLatusRectum = p := rfl

/-- Eccentricity of `KeplerOrbit3D.ofEulerAngles`. -/
@[simp] theorem ofEulerAngles_eccentricity (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e)
    (inc raan argp : ℝ) :
    (KeplerOrbit3D.ofEulerAngles p e hp he inc raan argp).eccentricity = e := rfl

end KeplerOrbit3D

private lemma norm_unitPerifocal (orb : KeplerOrbit3D) (θ : ℝ) :
    ‖Real.cos θ • orb.perifocalP + Real.sin θ • orb.perifocalQ‖ = 1 := by
  have hqp : ⟪orb.perifocalQ, orb.perifocalP⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact orb.inner_perifocalPQ
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, one_pow]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, orb.norm_perifocalP, orb.norm_perifocalQ, orb.inner_perifocalPQ,
    hqp, mul_one, mul_zero, one_pow, add_zero, zero_add]
  have hcs := Real.cos_sq_add_sin_sq θ
  linarith [show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ =
    Real.cos θ ^ 2 + Real.sin θ ^ 2 by ring]

/-- Euclidean norm of `orb.position θ` equals `polarRadius orb.semiLatusRectum orb.eccentricity θ`
whenever `0 < 1 + orb.eccentricity * Real.cos θ`. -/
theorem norm_keplerOrbit3D_position (orb : KeplerOrbit3D) (θ : ℝ)
    (hden : 0 < 1 + orb.eccentricity * Real.cos θ) :
    ‖orb.position θ‖ = polarRadius orb.semiLatusRectum orb.eccentricity θ := by
  have hrpos : 0 < polarRadius orb.semiLatusRectum orb.eccentricity θ := by
    rw [polarRadius_def]
    exact div_pos orb.semiLatusRectum_pos hden
  rw [KeplerOrbit3D.position_def, norm_smul, Real.norm_of_nonneg hrpos.le,
    norm_unitPerifocal orb θ, mul_one]

private lemma cross3_keplerOrbit3D_position (orb : KeplerOrbit3D) (θ₁ θ₂ : ℝ) :
    cross3 (orb.position θ₁) (orb.position θ₂) =
      (polarRadius orb.semiLatusRectum orb.eccentricity θ₁ *
        polarRadius orb.semiLatusRectum orb.eccentricity θ₂ * Real.sin (θ₂ - θ₁)) •
        orb.perifocalW := by
  have hqp : cross3 orb.perifocalQ orb.perifocalP = -orb.perifocalW := by
    rw [← cross3_anticomm, orb.cross3_perifocalPQ]
  rw [KeplerOrbit3D.position_def, KeplerOrbit3D.position_def, cross3_smul_left, cross3_smul_right,
    cross3_add_left, cross3_add_right, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_self, cross3_self,
    orb.cross3_perifocalPQ, hqp, Real.sin_sub]
  module

private lemma sin_sub_sum_eq (θ₁ θ₂ θ₃ : ℝ) :
    Real.sin (θ₃ - θ₂) + Real.sin (θ₁ - θ₃) + Real.sin (θ₂ - θ₁) =
      4 * Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₂ - θ₃) / 2) * Real.sin ((θ₃ - θ₁) / 2) := by
  set a := (θ₁ - θ₂) / 2
  set b := (θ₂ - θ₃) / 2
  have h1 : θ₃ - θ₂ = -(2 * b) := by ring
  have h2 : θ₁ - θ₃ = 2 * a + 2 * b := by ring
  have h3 : θ₂ - θ₁ = -(2 * a) := by ring
  have h4 : (θ₃ - θ₁) / 2 = -(a + b) := by ring
  have ha := Real.cos_sq_add_sin_sq a
  have hb := Real.cos_sq_add_sin_sq b
  rw [h1, h2, h3, h4, Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_add, Real.sin_add,
    Real.sin_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination 4 * Real.sin b * Real.cos b * ha + 4 * Real.sin a * Real.cos a * hb

private lemma polarRadius_sub_polarRadius {p e α β : ℝ}
    (ha : 1 + e * Real.cos α ≠ 0) (hb : 1 + e * Real.cos β ≠ 0) :
    polarRadius p e α - polarRadius p e β =
      p * e * (Real.cos β - Real.cos α) / ((1 + e * Real.cos α) * (1 + e * Real.cos β)) := by
  rw [polarRadius_def, polarRadius_def]
  field_simp
  ring

private lemma cross3_perifocalQW (orb : KeplerOrbit3D) :
    cross3 orb.perifocalQ orb.perifocalW = orb.perifocalP := by
  have hqp : ⟪orb.perifocalQ, orb.perifocalP⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact orb.inner_perifocalPQ
  rw [← orb.cross3_perifocalPQ, cross3_cross3_right, hqp,
    real_inner_self_eq_norm_sq, orb.norm_perifocalQ]
  module

/-- Projective point of an orbit-plane position vector `r` relative to `(r₁, r₂)`. -/
abbrev algOrbitConicPoint (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) :=
  EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r)

/-- Definitional unfolding of `algOrbitConicPoint`. -/
theorem algOrbitConicPoint_def (r₁ r₂ r : EuclideanSpace ℝ (Fin 3)) :
    algOrbitConicPoint r₁ r₂ r = EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r) := rfl

/-- End-to-end exact recovery of orbital elements, periapsis direction, and conic incidence by the
algebraic Gibbs algorithm on any three non-degenerate observations along a `KeplerOrbit3D`. -/
theorem keplerOrbit3D_algebraicGibbs_recovery (orb : KeplerOrbit3D) (θ₁ θ₂ θ₃ : ℝ)
    (h1 : 0 < 1 + orb.eccentricity * Real.cos θ₁)
    (h2 : 0 < 1 + orb.eccentricity * Real.cos θ₂)
    (h3 : 0 < 1 + orb.eccentricity * Real.cos θ₃)
    (hsin12 : Real.sin (θ₂ - θ₁) ≠ 0)
    (hsin123 : Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₂ - θ₃) / 2) *
      Real.sin ((θ₃ - θ₁) / 2) ≠ 0) :
    let r₁ := orb.position θ₁
    let r₂ := orb.position θ₂
    let r₃ := orb.position θ₃
    ∃ h12 : cross3 r₁ r₂ ≠ 0,
      tripleProduct3 r₁ r₂ r₃ = 0 ∧
      algCrossS r₁ r₂ r₃ 2 ≠ 0 ∧
      algSemiLatusRectum r₁ r₂ r₃ = orb.semiLatusRectum ∧
      algEccentricity r₁ r₂ r₃ = orb.eccentricity ∧
      (orb.eccentricity ≠ 1 → algSemiMajorAxis r₁ r₂ r₃ = orb.semiMajorAxis) ∧
      (0 < orb.eccentricity → algPeriapsisDir r₁ r₂ r₃ h12 = orb.perifocalP) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₁) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₂) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₃) := by
  dsimp only
  set p := orb.semiLatusRectum
  set e := orb.eccentricity
  set ρ₁ := polarRadius p e θ₁
  set ρ₂ := polarRadius p e θ₂
  set ρ₃ := polarRadius p e θ₃
  set r₁ := orb.position θ₁
  set r₂ := orb.position θ₂
  set r₃ := orb.position θ₃
  set σ := 4 * Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₂ - θ₃) / 2) * Real.sin ((θ₃ - θ₁) / 2)
  have hp : 0 < p := orb.semiLatusRectum_pos
  have he : 0 ≤ e := orb.eccentricity_nonneg
  have hρ₁ : 0 < ρ₁ := div_pos hp h1
  have hρ₂ : 0 < ρ₂ := div_pos hp h2
  have hρ₃ : 0 < ρ₃ := div_pos hp h3
  have hn1 : ‖r₁‖ = ρ₁ := norm_keplerOrbit3D_position orb θ₁ h1
  have hn2 : ‖r₂‖ = ρ₂ := norm_keplerOrbit3D_position orb θ₂ h2
  have hn3 : ‖r₃‖ = ρ₃ := norm_keplerOrbit3D_position orb θ₃ h3
  have hw_ne : orb.perifocalW ≠ 0 := by
    intro hw0
    have hnorm := orb.norm_perifocalW
    rw [hw0, norm_zero] at hnorm
    norm_num at hnorm
  have hc12 : cross3 r₁ r₂ = (ρ₁ * ρ₂ * Real.sin (θ₂ - θ₁)) • orb.perifocalW :=
    cross3_keplerOrbit3D_position orb θ₁ θ₂
  have hc23 : cross3 r₂ r₃ = (ρ₂ * ρ₃ * Real.sin (θ₃ - θ₂)) • orb.perifocalW :=
    cross3_keplerOrbit3D_position orb θ₂ θ₃
  have hc31 : cross3 r₃ r₁ = (ρ₃ * ρ₁ * Real.sin (θ₁ - θ₃)) • orb.perifocalW :=
    cross3_keplerOrbit3D_position orb θ₃ θ₁
  have h12 : cross3 r₁ r₂ ≠ 0 := by
    rw [hc12]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero hρ₁.ne' hρ₂.ne') hsin12) hw_ne
  have hcop : tripleProduct3 r₁ r₂ r₃ = 0 := by
    rw [tripleProduct3_def]
    change ⟪orb.position θ₁, cross3 r₂ r₃⟫_ℝ = 0
    rw [KeplerOrbit3D.position_def orb θ₁, hc23, inner_smul_left,
      inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
      orb.inner_perifocalPW, orb.inner_perifocalQW]
    ring
  have hN : gibbsN r₁ r₂ r₃ = (σ * ρ₁ * ρ₂ * ρ₃) • orb.perifocalW := by
    rw [gibbsN_def, hn1, hn2, hn3, hc23, hc31, hc12, smul_smul, smul_smul, smul_smul,
      ← add_smul, ← add_smul]
    congr 1
    have hsin := sin_sub_sum_eq θ₁ θ₂ θ₃
    calc
      ρ₁ * (ρ₂ * ρ₃ * Real.sin (θ₃ - θ₂)) + ρ₂ * (ρ₃ * ρ₁ * Real.sin (θ₁ - θ₃)) +
          ρ₃ * (ρ₁ * ρ₂ * Real.sin (θ₂ - θ₁)) =
          ρ₁ * ρ₂ * ρ₃ * (Real.sin (θ₃ - θ₂) + Real.sin (θ₁ - θ₃) + Real.sin (θ₂ - θ₁)) := by
        ring
      _ = σ * ρ₁ * ρ₂ * ρ₃ := by
        rw [hsin]
        dsimp only [σ]
        ring
  have hd₁ : 1 + e * Real.cos θ₁ ≠ 0 := h1.ne'
  have hd₂ : 1 + e * Real.cos θ₂ ≠ 0 := h2.ne'
  have hd₃ : 1 + e * Real.cos θ₃ ≠ 0 := h3.ne'
  have hpne : p ≠ 0 := hp.ne'
  have hD : gibbsD r₁ r₂ r₃ = (σ * ρ₁ * ρ₂ * ρ₃ / p) • orb.perifocalW := by
    rw [gibbsD_def, hc12, hc23, hc31, ← add_smul, ← add_smul]
    congr 1
    dsimp only [ρ₁, ρ₂, ρ₃, polarRadius_def]
    change p / (1 + e * Real.cos θ₁) * (p / (1 + e * Real.cos θ₂)) * Real.sin (θ₂ - θ₁) +
        p / (1 + e * Real.cos θ₂) * (p / (1 + e * Real.cos θ₃)) * Real.sin (θ₃ - θ₂) +
        p / (1 + e * Real.cos θ₃) * (p / (1 + e * Real.cos θ₁)) * Real.sin (θ₁ - θ₃) =
      σ * (p / (1 + e * Real.cos θ₁)) * (p / (1 + e * Real.cos θ₂)) *
        (p / (1 + e * Real.cos θ₃)) / p
    have htrig : (1 + e * Real.cos θ₃) * Real.sin (θ₂ - θ₁) +
        (1 + e * Real.cos θ₁) * Real.sin (θ₃ - θ₂) +
        (1 + e * Real.cos θ₂) * Real.sin (θ₁ - θ₃) = σ := by
      have hsin := sin_sub_sum_eq θ₁ θ₂ θ₃
      have hcos : Real.cos θ₃ * Real.sin (θ₂ - θ₁) + Real.cos θ₁ * Real.sin (θ₃ - θ₂) +
          Real.cos θ₂ * Real.sin (θ₁ - θ₃) = 0 := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
        ring
      dsimp only [σ]
      linear_combination hsin + e * hcos
    dsimp only [σ] at htrig ⊢
    field_simp
    linear_combination htrig
  have hS : gibbsS r₁ r₂ r₃ = (e * σ * ρ₁ * ρ₂ * ρ₃ / p) • orb.perifocalQ := by
    have hr1 : r₁ = ρ₁ • (Real.cos θ₁ • orb.perifocalP + Real.sin θ₁ • orb.perifocalQ) :=
      KeplerOrbit3D.position_def orb θ₁
    have hr2 : r₂ = ρ₂ • (Real.cos θ₂ • orb.perifocalP + Real.sin θ₂ • orb.perifocalQ) :=
      KeplerOrbit3D.position_def orb θ₂
    have hr3 : r₃ = ρ₃ • (Real.cos θ₃ • orb.perifocalP + Real.sin θ₃ • orb.perifocalQ) :=
      KeplerOrbit3D.position_def orb θ₃
    rw [gibbsS_def, hn1, hn2, hn3, hr1, hr2, hr3]
    have hpcoeff : (ρ₂ - ρ₃) * (ρ₁ * Real.cos θ₁) + (ρ₃ - ρ₁) * (ρ₂ * Real.cos θ₂) +
        (ρ₁ - ρ₂) * (ρ₃ * Real.cos θ₃) = 0 := by
      rw [polarRadius_sub_polarRadius hd₂ hd₃, polarRadius_sub_polarRadius hd₃ hd₁,
        polarRadius_sub_polarRadius hd₁ hd₂]
      dsimp only [ρ₁, ρ₂, ρ₃, polarRadius_def]
      field_simp
      ring
    have hqcoeff : (ρ₂ - ρ₃) * (ρ₁ * Real.sin θ₁) + (ρ₃ - ρ₁) * (ρ₂ * Real.sin θ₂) +
        (ρ₁ - ρ₂) * (ρ₃ * Real.sin θ₃) = e * σ * ρ₁ * ρ₂ * ρ₃ / p := by
      rw [polarRadius_sub_polarRadius hd₂ hd₃, polarRadius_sub_polarRadius hd₃ hd₁,
        polarRadius_sub_polarRadius hd₁ hd₂]
      dsimp only [ρ₁, ρ₂, ρ₃, polarRadius_def]
      have htrig : (Real.cos θ₃ - Real.cos θ₂) * Real.sin θ₁ +
          (Real.cos θ₁ - Real.cos θ₃) * Real.sin θ₂ +
          (Real.cos θ₂ - Real.cos θ₁) * Real.sin θ₃ = σ := by
        have hsin := sin_sub_sum_eq θ₁ θ₂ θ₃
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub] at hsin
        dsimp only [σ]
        linarith
      dsimp only [σ] at htrig ⊢
      field_simp
      linear_combination e * htrig
    calc
      (ρ₂ - ρ₃) • (ρ₁ • (Real.cos θ₁ • orb.perifocalP + Real.sin θ₁ • orb.perifocalQ)) +
          (ρ₃ - ρ₁) • (ρ₂ • (Real.cos θ₂ • orb.perifocalP + Real.sin θ₂ • orb.perifocalQ)) +
          (ρ₁ - ρ₂) • (ρ₃ • (Real.cos θ₃ • orb.perifocalP + Real.sin θ₃ • orb.perifocalQ)) =
          ((ρ₂ - ρ₃) * (ρ₁ * Real.cos θ₁) + (ρ₃ - ρ₁) * (ρ₂ * Real.cos θ₂) +
            (ρ₁ - ρ₂) * (ρ₃ * Real.cos θ₃)) • orb.perifocalP +
          ((ρ₂ - ρ₃) * (ρ₁ * Real.sin θ₁) + (ρ₃ - ρ₁) * (ρ₂ * Real.sin θ₂) +
            (ρ₁ - ρ₂) * (ρ₃ * Real.sin θ₃)) • orb.perifocalQ := by
        module
      _ = (e * σ * ρ₁ * ρ₂ * ρ₃ / p) • orb.perifocalQ := by
        rw [hpcoeff, hqcoeff, zero_smul, zero_add]
  have hσ : σ ≠ 0 := by
    have h12' : Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₂ - θ₃) / 2) ≠ 0 :=
      left_ne_zero_of_mul hsin123
    dsimp only [σ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul h12'))
      (right_ne_zero_of_mul h12')) (right_ne_zero_of_mul hsin123)
  have hnN : ‖gibbsN r₁ r₂ r₃‖ = |σ| * ρ₁ * ρ₂ * ρ₃ := by
    rw [hN, norm_smul, Real.norm_eq_abs, orb.norm_perifocalW, mul_one,
      abs_mul, abs_mul, abs_mul, abs_of_pos hρ₁, abs_of_pos hρ₂, abs_of_pos hρ₃]
  have hnD : ‖gibbsD r₁ r₂ r₃‖ = |σ| * ρ₁ * ρ₂ * ρ₃ / p := by
    rw [hD, norm_smul, Real.norm_eq_abs, orb.norm_perifocalW, mul_one,
      abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hρ₁, abs_of_pos hρ₂, abs_of_pos hρ₃,
      abs_of_pos hp]
  have hnS : ‖gibbsS r₁ r₂ r₃‖ = e * |σ| * ρ₁ * ρ₂ * ρ₃ / p := by
    rw [hS, norm_smul, Real.norm_eq_abs, orb.norm_perifocalQ, mul_one,
      abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos hρ₁,
      abs_of_pos hρ₂, abs_of_pos hρ₃, abs_of_pos hp]
  have hN_ne : gibbsN r₁ r₂ r₃ ≠ 0 := by
    intro h0
    have hnorm0 : ‖gibbsN r₁ r₂ r₃‖ = 0 := by rw [h0, norm_zero]
    rw [hnN] at hnorm0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hσ) hρ₁.ne') hρ₂.ne')
      hρ₃.ne' hnorm0
  have hD_ne : gibbsD r₁ r₂ r₃ ≠ 0 := by
    intro h0
    have hnorm0 : ‖gibbsD r₁ r₂ r₃‖ = 0 := by rw [h0, norm_zero]
    rw [hnD] at hnorm0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hσ) hρ₁.ne')
      hρ₂.ne') hρ₃.ne') hp.ne' hnorm0
  have hK₁ : detK1 (orbitPlaneCoords r₁ r₂ r₁ 0) (orbitPlaneCoords r₁ r₂ r₁ 1) ‖r₁‖
      (orbitPlaneCoords r₁ r₂ r₂ 0) (orbitPlaneCoords r₁ r₂ r₂ 1) ‖r₂‖
      (orbitPlaneCoords r₁ r₂ r₃ 0) (orbitPlaneCoords r₁ r₂ r₃ 1) ‖r₃‖ ≠ 0 := by
    intro h0
    have hN0 := gibbsN_eq_detK1_smul_orbitNormal hcop h12
    dsimp only at hN0
    rw [h0, zero_smul] at hN0
    exact hN_ne hN0
  have hr1_pos : 0 < ‖r₁‖ := norm_pos_iff.mpr (left_ne_zero_of_cross3_ne_zero h12)
  have hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0 := by
    rw [algCrossS_def]
    dsimp only
    exact fitCross123_two_ne_zero hr1_pos.ne' (by positivity) (by positivity) hK₁
  have hp_gibbs : gibbsSemiLatusRectum r₁ r₂ r₃ = p := by
    rw [gibbsSemiLatusRectum_def, hnN, hnD]
    have habs : |σ| ≠ 0 := abs_ne_zero.mpr hσ
    field_simp
  have he_gibbs : gibbsEccentricity r₁ r₂ r₃ = e := by
    rw [gibbsEccentricity_def, hnS, hnD]
    have habs : |σ| ≠ 0 := abs_ne_zero.mpr hσ
    field_simp
  obtain ⟨hon1, hon2, hon3⟩ := isOnConic_algConicMatrix_all hcop h12 hs3
  refine ⟨h12, hcop, hs3, ?_, ?_, ?_, ?_, hon1, hon2, hon3⟩
  · rw [algSemiLatusRectum_eq_gibbs hcop h12 hs3, hp_gibbs]
  · rw [algEccentricity_eq_gibbs hcop h12 hs3, he_gibbs]
  · intro he1
    rw [algSemiMajorAxis_eq_gibbs hcop h12 hs3, gibbsSemiMajorAxis_eq_semiLatusRectum_div hD_ne,
      hp_gibbs, he_gibbs, KeplerOrbit3D.semiMajorAxis_def]
  · intro hepos
    rw [algPeriapsisDir_eq_gibbs hcop h12, gibbsPhat_def, hnS, hnN, hS, hN,
      cross3_smul_left, cross3_smul_right, cross3_perifocalQW orb, smul_smul, smul_smul]
    have habs : |σ| ≠ 0 := abs_ne_zero.mpr hσ
    have hsq : σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
    have hc : (e * |σ| * ρ₁ * ρ₂ * ρ₃ / p * (|σ| * ρ₁ * ρ₂ * ρ₃))⁻¹ *
        (e * σ * ρ₁ * ρ₂ * ρ₃ / p) * (σ * ρ₁ * ρ₂ * ρ₃) = 1 := by
      calc
        (e * |σ| * ρ₁ * ρ₂ * ρ₃ / p * (|σ| * ρ₁ * ρ₂ * ρ₃))⁻¹ *
            (e * σ * ρ₁ * ρ₂ * ρ₃ / p) * (σ * ρ₁ * ρ₂ * ρ₃) =
            (e * σ ^ 2 * ρ₁ ^ 2 * ρ₂ ^ 2 * ρ₃ ^ 2 / p) /
              (e * |σ| ^ 2 * ρ₁ ^ 2 * ρ₂ ^ 2 * ρ₃ ^ 2 / p) := by
          ring
        _ = 1 := by
          rw [hsq]
          exact div_self (by positivity)
    rw [hc, one_smul]

end KeplerOrbit3DRecovery

/-! ### 4. Worked Examples and Source Discrepancy Counterexamples -/

section ExamplesAndErrata

private lemma one_add_half_cos_pos (θ : ℝ) : 0 < 1 + (1 / 2 : ℝ) * Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

private lemma sin_sub_prod_zero_half_pi_ne_zero :
    Real.sin ((0 - Real.pi / 2) / 2) * Real.sin ((Real.pi / 2 - Real.pi) / 2) *
      Real.sin ((Real.pi - 0) / 2) ≠ 0 := by
  have ha : (0 - Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  have hb : (Real.pi / 2 - Real.pi) / 2 = -(Real.pi / 4) := by ring
  have hc : (Real.pi - 0) / 2 = Real.pi / 2 := by ring
  rw [ha, hb, hc, Real.sin_neg, Real.sin_pi_div_four, Real.sin_pi_div_two]
  norm_num

/-- Tilted elliptic orbit at the scale of the worked example ($p = 11250$, $e = 1 / 2$,
$a = 15000$) with rational perifocal frame vectors. -/
def section4ScaleOrbit : KeplerOrbit3D where
  semiLatusRectum := 11250
  eccentricity := 1 / 2
  perifocalP := !₂[2 / 3, 2 / 3, 1 / 3]
  perifocalQ := !₂[-2 / 3, 1 / 3, 2 / 3]
  perifocalW := !₂[1 / 3, -2 / 3, 2 / 3]
  semiLatusRectum_pos := by norm_num
  eccentricity_nonneg := by norm_num
  norm_perifocalP := by exact norm_toLp_three_eq_one (by norm_num)
  norm_perifocalQ := by exact norm_toLp_three_eq_one (by norm_num)
  norm_perifocalW := by exact norm_toLp_three_eq_one (by norm_num)
  inner_perifocalPQ := by exact inner_toLp_three_eq_zero (by norm_num)
  inner_perifocalQW := by exact inner_toLp_three_eq_zero (by norm_num)
  inner_perifocalPW := by exact inner_toLp_three_eq_zero (by norm_num)
  cross3_perifocalPQ := by
    ext i
    fin_cases i <;> simp [cross_apply] <;> norm_num

/-- Exact semi-major axis $a = 15000$ of `section4ScaleOrbit`. -/
theorem section4ScaleOrbit_semiMajorAxis :
    section4ScaleOrbit.semiMajorAxis = 15000 := by
  rw [KeplerOrbit3D.semiMajorAxis_def]
  change (11250 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) = 15000
  norm_num

/-- Exact algebraic Gibbs recovery predicate at semi-latus rectum `p`, eccentricity `e`, semi-major
axis `a`, and unit periapsis direction `phat`. -/
def IsAlgebraicGibbsRecovery (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3))
    (p e a : ℝ) (phat : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ h12 : cross3 r₁ r₂ ≠ 0,
    tripleProduct3 r₁ r₂ r₃ = 0 ∧
    algCrossS r₁ r₂ r₃ 2 ≠ 0 ∧
    algSemiLatusRectum r₁ r₂ r₃ = p ∧
    algEccentricity r₁ r₂ r₃ = e ∧
    algSemiMajorAxis r₁ r₂ r₃ = a ∧
    algPeriapsisDir r₁ r₂ r₃ h12 = phat

/-- Definitional unfolding of `IsAlgebraicGibbsRecovery`. -/
theorem isAlgebraicGibbsRecovery_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3))
    (p e a : ℝ) (phat : EuclideanSpace ℝ (Fin 3)) :
    IsAlgebraicGibbsRecovery r₁ r₂ r₃ p e a phat ↔
      ∃ h12 : cross3 r₁ r₂ ≠ 0,
        tripleProduct3 r₁ r₂ r₃ = 0 ∧
        algCrossS r₁ r₂ r₃ 2 ≠ 0 ∧
        algSemiLatusRectum r₁ r₂ r₃ = p ∧
        algEccentricity r₁ r₂ r₃ = e ∧
        algSemiMajorAxis r₁ r₂ r₃ = a ∧
        algPeriapsisDir r₁ r₂ r₃ h12 = phat := Iff.rfl

private lemma recovery_at_zero_half_pi_pi (orb : KeplerOrbit3D)
    (hp_orb : orb.semiLatusRectum = 11250) (he_orb : orb.eccentricity = 1 / 2)
    (ha_orb : orb.semiMajorAxis = 15000) :
    let r₁ := orb.position 0
    let r₂ := orb.position (Real.pi / 2)
    let r₃ := orb.position Real.pi
    IsAlgebraicGibbsRecovery r₁ r₂ r₃ 11250 (1 / 2) 15000 orb.perifocalP ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₁) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₂) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₃) := by
  dsimp only
  have hsin12 : Real.sin (Real.pi / 2 - 0) ≠ 0 := by simp
  obtain ⟨h12, hcop, hs3, hp, he, ha, hpdir, hon1, hon2, hon3⟩ :=
    keplerOrbit3D_algebraicGibbs_recovery orb 0 (Real.pi / 2) Real.pi
      (by rw [he_orb]; exact one_add_half_cos_pos 0)
      (by rw [he_orb]; exact one_add_half_cos_pos (Real.pi / 2))
      (by rw [he_orb]; exact one_add_half_cos_pos Real.pi)
      hsin12 sin_sub_prod_zero_half_pi_ne_zero
  exact ⟨⟨h12, hcop, hs3, hp.trans hp_orb, he.trans he_orb,
    by rw [ha (by rw [he_orb]; norm_num), ha_orb], hpdir (by rw [he_orb]; norm_num)⟩,
    hon1, hon2, hon3⟩

/-- Exact algebraic recovery on `section4ScaleOrbit` at true anomalies `(0, π / 2, π)`, yielding
exact rational position vectors and recovering `p = 11250`, `e = 1 / 2`, `a = 15000`, and
`perifocalP = !₂[2 / 3, 2 / 3, 1 / 3]`. -/
theorem section4ScaleOrbit_recovery :
    let r₁ := section4ScaleOrbit.position 0
    let r₂ := section4ScaleOrbit.position (Real.pi / 2)
    let r₃ := section4ScaleOrbit.position Real.pi
    r₁ = !₂[5000, 5000, 2500] ∧
      r₂ = !₂[-7500, 3750, 7500] ∧
      r₃ = !₂[-15000, -15000, -7500] ∧
      IsAlgebraicGibbsRecovery r₁ r₂ r₃ 11250 (1 / 2) 15000 !₂[2 / 3, 2 / 3, 1 / 3] ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₁) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₂) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₃) := by
  dsimp only
  have hr1 : section4ScaleOrbit.position 0 = !₂[5000, 5000, 2500] := by
    rw [KeplerOrbit3D.position_def, polarRadius_def]
    ext i
    fin_cases i <;> simp [section4ScaleOrbit] <;> norm_num
  have hr2 : section4ScaleOrbit.position (Real.pi / 2) = !₂[-7500, 3750, 7500] := by
    rw [KeplerOrbit3D.position_def, polarRadius_def]
    ext i
    fin_cases i <;> simp [section4ScaleOrbit] <;> norm_num
  have hr3 : section4ScaleOrbit.position Real.pi = !₂[-15000, -15000, -7500] := by
    rw [KeplerOrbit3D.position_def, polarRadius_def]
    ext i
    fin_cases i <;> simp [section4ScaleOrbit] <;> norm_num
  exact ⟨hr1, hr2, hr3, recovery_at_zero_half_pi_pi section4ScaleOrbit rfl rfl
    section4ScaleOrbit_semiMajorAxis⟩

/-- Euler-angle family of Keplerian orbits with $p = 11250$, $e = 1 / 2$, and $a = 15000$
parameterized by inclination `inc`, right ascension of ascending node `raan`, and argument of
periapsis `argp`. -/
def section4EulerOrbit (inc raan argp : ℝ) : KeplerOrbit3D :=
  KeplerOrbit3D.ofEulerAngles 11250 (1 / 2) (by norm_num) (by norm_num) inc raan argp

/-- Exact semi-major axis $a = 15000$ for every member of `section4EulerOrbit`. -/
theorem section4EulerOrbit_semiMajorAxis (inc raan argp : ℝ) :
    (section4EulerOrbit inc raan argp).semiMajorAxis = 15000 := by
  rw [section4EulerOrbit, KeplerOrbit3D.semiMajorAxis_def,
    KeplerOrbit3D.ofEulerAngles_semiLatusRectum, KeplerOrbit3D.ofEulerAngles_eccentricity]
  norm_num

/-- Symbolic algebraic recovery across all 3-1-3 Euler angles `(inc, raan, argp)` on
`section4EulerOrbit`: recovers `p = 11250`, `e = 1 / 2`, `a = 15000`, and `perifocalP`. -/
theorem section4EulerOrbit_recovery (inc raan argp : ℝ) :
    let orb := section4EulerOrbit inc raan argp
    let r₁ := orb.position 0
    let r₂ := orb.position (Real.pi / 2)
    let r₃ := orb.position Real.pi
    IsAlgebraicGibbsRecovery r₁ r₂ r₃ 11250 (1 / 2) 15000 orb.perifocalP ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₁) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₂) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃) (algOrbitConicPoint r₁ r₂ r₃) :=
  recovery_at_zero_half_pi_pi (section4EulerOrbit inc raan argp) rfl rfl
    (section4EulerOrbit_semiMajorAxis inc raan argp)

private lemma sin_rat_mul_pi_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Real.sin (q * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hq0 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hq1)

/-- Exact recovery at the specific Euler angles ($70^\circ, 150^\circ, 200^\circ$) and true
anomalies ($70^\circ, 165.91^\circ, 216.49^\circ$) of the worked numerical example. -/
theorem section4NumericalOrbit_recovery :
    let orb := section4EulerOrbit (7 * Real.pi / 18) (5 * Real.pi / 6) (10 * Real.pi / 9)
    let θ₁ := 7 * Real.pi / 18
    let θ₂ := 16591 / 18000 * Real.pi
    let θ₃ := 21649 / 18000 * Real.pi
    IsAlgebraicGibbsRecovery (orb.position θ₁) (orb.position θ₂) (orb.position θ₃)
      11250 (1 / 2) 15000 orb.perifocalP := by
  dsimp only
  set orb := section4EulerOrbit (7 * Real.pi / 18) (5 * Real.pi / 6) (10 * Real.pi / 9)
  set θ₁ := 7 * Real.pi / 18
  set θ₂ := 16591 / 18000 * Real.pi
  set θ₃ := 21649 / 18000 * Real.pi
  have he_orb : orb.eccentricity = 1 / 2 := rfl
  have hsin12 : Real.sin (θ₂ - θ₁) ≠ 0 := by
    rw [show θ₂ - θ₁ = 9591 / 18000 * Real.pi by dsimp only [θ₁, θ₂]; ring]
    exact (sin_rat_mul_pi_pos (by norm_num) (by norm_num)).ne'
  have hsin123 : Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₂ - θ₃) / 2) *
      Real.sin ((θ₃ - θ₁) / 2) ≠ 0 := by
    rw [show (θ₁ - θ₂) / 2 = -(9591 / 36000 * Real.pi) by dsimp only [θ₁, θ₂]; ring,
      show (θ₂ - θ₃) / 2 = -(5058 / 36000 * Real.pi) by dsimp only [θ₂, θ₃]; ring,
      show (θ₃ - θ₁) / 2 = 14649 / 36000 * Real.pi by dsimp only [θ₁, θ₃]; ring,
      Real.sin_neg, Real.sin_neg]
    exact mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (sin_rat_mul_pi_pos (by norm_num) (by norm_num)).ne')
        (neg_ne_zero.mpr (sin_rat_mul_pi_pos (by norm_num) (by norm_num)).ne'))
      (sin_rat_mul_pi_pos (by norm_num) (by norm_num)).ne'
  obtain ⟨h12, hcop, hs3, hp, he, ha, hpdir, _⟩ :=
    keplerOrbit3D_algebraicGibbs_recovery orb θ₁ θ₂ θ₃
      (by rw [he_orb]; exact one_add_half_cos_pos θ₁)
      (by rw [he_orb]; exact one_add_half_cos_pos θ₂)
      (by rw [he_orb]; exact one_add_half_cos_pos θ₃)
      hsin12 hsin123
  exact ⟨h12, hcop, hs3, hp, he,
    by rw [ha (by rw [he_orb]; norm_num), section4EulerOrbit_semiMajorAxis],
    hpdir (by rw [he_orb]; norm_num)⟩

private lemma witness_branch_eval {s : Fin 3 → ℝ} {s0 s1 s2 : ℝ} (X Y Z₂ R : ℝ)
    (h0 : s 0 = s0) (h1 : s 1 = s1) (h2 : s 2 = s2)
    (hX : s0 / s2 = X) (hY : s1 / s2 = Y)
    (hZ : (1 - 2 * (X * 14 + Y * 0) - (Y * 14 - X * 0) ^ 2) / 14 ^ 2 = Z₂)
    (hR : X ^ 2 + Y ^ 2 + Z₂ = R ^ 2) (hR0 : 0 ≤ R) :
    s 0 / s 2 = X ∧ s 1 / s 2 = Y ∧ fitZSq 14 0 14 X Y = Z₂ ∧
      Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) = R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, h2, hX]
  · rw [h1, h2, hY]
  · rw [fitZSq_eq, hZ]
  · rw [hR, Real.sqrt_sq hR0]

/-- Concrete rational four-cross-product branch-splitting witness on the ellipse
`p = 21, e = 1 / 2` through `(14, 0)`, `(0, 21)`, `(-18, -24)`:
* `fitCross123` recovers the true ellipse (`Z₂ = 1 / 588 > 0`, `e = 1 / 2 < 1`) with all three
  points on the primary branch;
* `fitCross456_123`, `fitCross123_456`, and `fitCross456_456` each produce a hyperbola
  (`Z₂ < 0`, `1 < e`) splitting the three points `(2, 1)` across the two branches. -/
theorem fourCrossProductsBranchWitness :
    let x₁ : ℝ := 14
    let y₁ : ℝ := 0
    let r₁ : ℝ := 14
    let x₂ : ℝ := 0
    let y₂ : ℝ := 21
    let r₂ : ℝ := 21
    let x₃ : ℝ := -18
    let y₃ : ℝ := -24
    let r₃ : ℝ := 30
    let s₁ := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₁ := s₁ 0 / s₁ 2
    let Y₁ := s₁ 1 / s₁ 2
    let Z₂₁ := fitZSq x₁ y₁ r₁ X₁ Y₁
    let R₁ := Real.sqrt (X₁ ^ 2 + Y₁ ^ 2 + Z₂₁)
    let e₁ := Real.sqrt ((X₁ ^ 2 + Y₁ ^ 2) / (X₁ ^ 2 + Y₁ ^ 2 + Z₂₁))
    let s₂ := fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₂ := s₂ 0 / s₂ 2
    let Y₂ := s₂ 1 / s₂ 2
    let Z₂₂ := fitZSq x₁ y₁ r₁ X₂ Y₂
    let R₂ := Real.sqrt (X₂ ^ 2 + Y₂ ^ 2 + Z₂₂)
    let e₂ := Real.sqrt ((X₂ ^ 2 + Y₂ ^ 2) / (X₂ ^ 2 + Y₂ ^ 2 + Z₂₂))
    let s₃ := fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₃ := s₃ 0 / s₃ 2
    let Y₃ := s₃ 1 / s₃ 2
    let Z₂₃ := fitZSq x₁ y₁ r₁ X₃ Y₃
    let R₃ := Real.sqrt (X₃ ^ 2 + Y₃ ^ 2 + Z₂₃)
    let e₃ := Real.sqrt ((X₃ ^ 2 + Y₃ ^ 2) / (X₃ ^ 2 + Y₃ ^ 2 + Z₂₃))
    let s₄ := fitCross456_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X₄ := s₄ 0 / s₄ 2
    let Y₄ := s₄ 1 / s₄ 2
    let Z₂₄ := fitZSq x₁ y₁ r₁ X₄ Y₄
    let R₄ := Real.sqrt (X₄ ^ 2 + Y₄ ^ 2 + Z₂₄)
    let e₄ := Real.sqrt ((X₄ ^ 2 + Y₄ ^ 2) / (X₄ ^ 2 + Y₄ ^ 2 + Z₂₄))
    (s₁ 2 ≠ 0 ∧ 0 < Z₂₁ ∧ e₁ = 1 / 2 ∧ e₁ < 1 ∧
      r₁ * R₁ + X₁ * x₁ + Y₁ * y₁ = 1 ∧
      r₂ * R₁ + X₁ * x₂ + Y₁ * y₂ = 1 ∧
      r₃ * R₁ + X₁ * x₃ + Y₁ * y₃ = 1) ∧
    (s₂ 2 ≠ 0 ∧ Z₂₂ < 0 ∧ 1 < e₂ ∧
      r₁ * R₂ + X₂ * x₁ + Y₂ * y₁ = 1 ∧
      -(r₂ * R₂) + X₂ * x₂ + Y₂ * y₂ = 1 ∧
      r₃ * R₂ + X₂ * x₃ + Y₂ * y₃ = 1) ∧
    (s₃ 2 ≠ 0 ∧ Z₂₃ < 0 ∧ 1 < e₃ ∧
      r₁ * R₃ + X₃ * x₁ + Y₃ * y₁ = 1 ∧
      r₂ * R₃ + X₃ * x₂ + Y₃ * y₂ = 1 ∧
      -(r₃ * R₃) + X₃ * x₃ + Y₃ * y₃ = 1) ∧
    (s₄ 2 ≠ 0 ∧ Z₂₄ < 0 ∧ 1 < e₄ ∧
      -(r₁ * R₄) + X₄ * x₁ + Y₄ * y₁ = 1 ∧
      r₂ * R₄ + X₄ * x₂ + Y₄ * y₂ = 1 ∧
      r₃ * R₄ + X₄ * x₃ + Y₄ * y₃ = 1) := by
  dsimp only
  have hs₁2 : fitCross123 14 0 0 21 (-18) (-24) 14 21 30 2 = 456382080 := by
    rw [fitCross123_apply_two, detK1_eq]; norm_num
  obtain ⟨hX₁, hY₁, hZ₁, hR₁⟩ := witness_branch_eval (1 / 42) 0 (1 / 588) (1 / 21)
    (by rw [fitCross123_apply_zero]; norm_num :
      fitCross123 14 0 0 21 (-18) (-24) 14 21 30 0 = 10866240)
    (by rw [fitCross123_apply_one]; norm_num :
      fitCross123 14 0 0 21 (-18) (-24) 14 21 30 1 = 0)
    hs₁2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs₂2 : fitCross456_123 14 0 0 21 (-18) (-24) 14 21 30 2 = -30425472 := by
    rw [fitCross456_123_eq, fitCross123_apply_two, detK1_eq]; norm_num
  obtain ⟨hX₂, hY₂, hZ₂, hR₂⟩ := witness_branch_eval (-1 / 14) (4 / 21) (-37 / 1764) (1 / 7)
    (by rw [fitCross456_123_eq, fitCross123_apply_zero]; norm_num :
      fitCross456_123 14 0 0 21 (-18) (-24) 14 21 30 0 = 2173248)
    (by rw [fitCross456_123_eq, fitCross123_apply_one]; norm_num :
      fitCross456_123 14 0 0 21 (-18) (-24) 14 21 30 1 = -5795328)
    hs₂2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs₃2 : fitCross123_456 14 0 0 21 (-18) (-24) 14 21 30 2 = -27659520 := by
    rw [fitCross123_456_eq, fitCross123_apply_two, detK1_eq]; norm_num
  obtain ⟨hX₃, hY₃, hZ₃, hR₃⟩ := witness_branch_eval (-3 / 14) (-5 / 21) (-37 / 1764) (2 / 7)
    (by rw [fitCross123_456_eq, fitCross123_apply_zero]; norm_num :
      fitCross123_456 14 0 0 21 (-18) (-24) 14 21 30 0 = 5927040)
    (by rw [fitCross123_456_eq, fitCross123_apply_one]; norm_num :
      fitCross123_456 14 0 0 21 (-18) (-24) 14 21 30 1 = 6585600)
    hs₃2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs₄2 : fitCross456_456 14 0 0 21 (-18) (-24) 14 21 30 2 = -16595712 := by
    rw [fitCross456_456_eq, fitCross123_apply_two, detK1_eq]; norm_num
  obtain ⟨hX₄, hY₄, hZ₄, hR₄⟩ := witness_branch_eval (1 / 6) (-1 / 21) (-37 / 1764) (2 / 21)
    (by rw [fitCross456_456_eq, fitCross123_apply_zero]; norm_num :
      fitCross456_456 14 0 0 21 (-18) (-24) 14 21 30 0 = -2765952)
    (by rw [fitCross456_456_eq, fitCross123_apply_one]; norm_num :
      fitCross456_456 14 0 0 21 (-18) (-24) 14 21 30 1 = 790272)
    hs₄2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he₁ : Real.sqrt (((1 / 42 : ℝ) ^ 2 + 0 ^ 2) /
      ((1 / 42) ^ 2 + 0 ^ 2 + 1 / 588)) = 1 / 2 := by
    rw [show ((1 / 42 : ℝ) ^ 2 + 0 ^ 2) / ((1 / 42) ^ 2 + 0 ^ 2 + 1 / 588) = (1 / 2) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hs₁2]; norm_num
  · rw [hX₁, hY₁, hZ₁]; norm_num
  · rw [hX₁, hY₁, hZ₁, he₁]
  · rw [hX₁, hY₁, hZ₁, he₁]; norm_num
  · rw [hX₁, hY₁, hZ₁, hR₁]; norm_num
  · rw [hX₁, hY₁, hZ₁, hR₁]; norm_num
  · rw [hX₁, hY₁, hZ₁, hR₁]; norm_num
  · rw [hs₂2]; norm_num
  · rw [hX₂, hY₂, hZ₂]; norm_num
  · rw [hX₂, hY₂, hZ₂]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [hX₂, hY₂, hZ₂, hR₂]; norm_num
  · rw [hX₂, hY₂, hZ₂, hR₂]; norm_num
  · rw [hX₂, hY₂, hZ₂, hR₂]; norm_num
  · rw [hs₃2]; norm_num
  · rw [hX₃, hY₃, hZ₃]; norm_num
  · rw [hX₃, hY₃, hZ₃]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [hX₃, hY₃, hZ₃, hR₃]; norm_num
  · rw [hX₃, hY₃, hZ₃, hR₃]; norm_num
  · rw [hX₃, hY₃, hZ₃, hR₃]; norm_num
  · rw [hs₄2]; norm_num
  · rw [hX₄, hY₄, hZ₄]; norm_num
  · rw [hX₄, hY₄, hZ₄]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [hX₄, hY₄, hZ₄, hR₄]; norm_num
  · rw [hX₄, hY₄, hZ₄, hR₄]; norm_num
  · rw [hX₄, hY₄, hZ₄, hR₄]; norm_num

/-- Counterexample showing that the printed opposite-branch polar formula
`hyperbolaOtherBranchRadiusPrinted p e θ = p / (1 - e * Real.cos θ)` is false for a
non-degenerate hyperbola ($p = 1$, $e = 5 / 4 > 1$): at $\theta = 0$, the genuine opposite-branch
point `(4, 0)` lies on `focalConicMatrix (5 / 4) 0 (-9 / 16)` with radius
`4 = hyperbolaOtherBranchRadius 1 (5 / 4) 0`, whereas `hyperbolaOtherBranchRadiusPrinted`
evaluates to `-4 < 0` and its polar point fails the focal conic equation; moreover, at
$\theta = \pi / 3$ where `1 - e * Real.cos θ = 3 / 8 > 0`, the printed radius still fails to
place the point on the hyperbola. -/
theorem erratum_other_branch_formula_false :
    let X : ℝ := 5 / 4
    let Y : ℝ := 0
    let Z₂ : ℝ := -9 / 16
    let p : ℝ := 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)
    let e : ℝ := Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂))
    p = 1 ∧ e = 5 / 4 ∧ 1 < e ∧
      EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
        (EuclideanGeometry.affineToProj !₂[(4 : ℝ), 0]) ∧
      hyperbolaOtherBranchRadius p e 0 = 4 ∧
      hyperbolaOtherBranchRadiusPrinted p e 0 = -4 ∧
      hyperbolaOtherBranchRadiusPrinted p e 0 < 0 ∧
      ¬ EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
        (EuclideanGeometry.affineToProj
          !₂[hyperbolaOtherBranchRadiusPrinted p e 0 * Real.cos 0,
             hyperbolaOtherBranchRadiusPrinted p e 0 * Real.sin 0]) ∧
      0 < 1 - e * Real.cos (Real.pi / 3) ∧
      0 < hyperbolaOtherBranchRadiusPrinted p e (Real.pi / 3) ∧
      ¬ EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
        (EuclideanGeometry.affineToProj
          !₂[hyperbolaOtherBranchRadiusPrinted p e (Real.pi / 3) * Real.cos (Real.pi / 3),
             hyperbolaOtherBranchRadiusPrinted p e (Real.pi / 3) * Real.sin (Real.pi / 3)]) := by
  dsimp only
  have hp : 1 / Real.sqrt ((5 / 4 : ℝ) ^ 2 + 0 ^ 2 + -9 / 16) = 1 := by
    rw [show (5 / 4 : ℝ) ^ 2 + 0 ^ 2 + -9 / 16 = 1 by norm_num, Real.sqrt_one, div_one]
  have he : Real.sqrt (((5 / 4 : ℝ) ^ 2 + 0 ^ 2) / ((5 / 4 : ℝ) ^ 2 + 0 ^ 2 + -9 / 16)) =
      5 / 4 := by
    rw [show ((5 / 4 : ℝ) ^ 2 + 0 ^ 2) / ((5 / 4 : ℝ) ^ 2 + 0 ^ 2 + -9 / 16) =
      (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hp, he]
  have hr0 : hyperbolaOtherBranchRadius 1 (5 / 4) 0 = 4 := by
    rw [hyperbolaOtherBranchRadius_def]
    simp
    norm_num
  have hrp0 : hyperbolaOtherBranchRadiusPrinted 1 (5 / 4) 0 = -4 := by
    rw [hyperbolaOtherBranchRadiusPrinted_def]
    simp
    norm_num
  have hrp3 : hyperbolaOtherBranchRadiusPrinted 1 (5 / 4) (Real.pi / 3) = 8 / 3 := by
    rw [hyperbolaOtherBranchRadiusPrinted_def, Real.cos_pi_div_three]
    norm_num
  refine ⟨rfl, rfl, by norm_num, ?_, hr0, hrp0, by rw [hrp0]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isOnConic_focalConicMatrix_affineToProj_iff]
    norm_num
  · rw [hrp0, Real.cos_zero, Real.sin_zero, isOnConic_focalConicMatrix_affineToProj_iff]
    norm_num
  · rw [Real.cos_pi_div_three]
    norm_num
  · rw [hrp3]
    norm_num
  · rw [hrp3, Real.cos_pi_div_three, Real.sin_pi_div_three,
      isOnConic_focalConicMatrix_affineToProj_iff]
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    intro heq
    have hpow : ((8 / 3 * (1 / 2) : ℝ) ^ 2 + (8 / 3 * (Real.sqrt 3 / 2)) ^ 2) = 64 / 9 := by
      calc
        ((8 / 3 * (1 / 2) : ℝ) ^ 2 + (8 / 3 * (Real.sqrt 3 / 2)) ^ 2) =
            16 / 9 + 16 / 9 * (Real.sqrt 3) ^ 2 := by ring
        _ = 64 / 9 := by rw [hsq]; norm_num
    rw [hpow] at heq
    norm_num at heq

/-- Counterexample showing that replacing $r_i$ by $r_1$ in the denominator of
`sum_sq_algParams_eq_div_ri` (as printed in the appendix of `arXiv:2403.08893`) fails on
non-degenerate elliptic-orbit data with $r_1 \ne r_2$ and $r_1 \ne r_3$. -/
theorem erratum_appendix_denom_r1_false :
    ∃ (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ),
      x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2 ∧
      x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2 ∧
      x₃ ^ 2 + y₃ ^ 2 = r₃ ^ 2 ∧
      0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
      fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0 ∧
      let s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
      let X := s 0 / s 2
      let Y := s 1 / s 2
      let Z₂ := fitZSq x₁ y₁ r₁ X Y
      X ^ 2 + Y ^ 2 + Z₂ ≠ ((s 2 - x₂ * s 0 - y₂ * s 1) / (r₁ * s 2)) ^ 2 ∧
        X ^ 2 + Y ^ 2 + Z₂ ≠ ((s 2 - x₃ * s 0 - y₃ * s 1) / (r₁ * s 2)) ^ 2 := by
  refine ⟨14, 0, 0, 21, -18, -24, 14, 21, 30,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hs0 : fitCross123 14 0 0 21 (-18) (-24) 14 21 30 0 = 10866240 := by
    rw [fitCross123_apply_zero]
    norm_num
  have hs1 : fitCross123 14 0 0 21 (-18) (-24) 14 21 30 1 = 0 := by
    rw [fitCross123_apply_one]
    norm_num
  have hs2 : fitCross123 14 0 0 21 (-18) (-24) 14 21 30 2 = 456382080 := by
    rw [fitCross123_apply_two, detK1_eq]
    norm_num
  refine ⟨by rw [hs2]; norm_num, ?_⟩
  dsimp only
  rw [hs0, hs1, hs2, fitZSq_eq]
  norm_num

end ExamplesAndErrata

end Papers.arxiv_2403_08893
