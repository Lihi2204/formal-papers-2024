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

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Planar Projective Conics and Focus-at-Origin Duality

Algebraic representation of planar projective conics, point--line tangency duality,
focus-at-origin conic envelopes and loci, and closed-form orbital element conversions.

A general planar quadratic curve $A x^2 + B x y + C y^2 + D x + E y + F = 0$ corresponds in
homogeneous coordinates $\bar{x} = (x, y, 1)$ to $\bar{x}^\top M \bar{x} = 0$ for the symmetric
matrix `conicMatrix A B C D E F`. Every point $\bar{x}$ on $M$ determines a tangent line
$\ell = M \bar{x}$ satisfying $\ell^\top \mathrm{adj}(M) \ell = 0$, and when $\det M \ne 0$
the conic envelope $\ell^\top M^{-1} \ell = 0$ characterizes tangency to $M$.

Placing a focus at the origin constrains the conic envelope to be a circle, represented by
`focalEnvelopeMatrix X Y Z₂`, whose adjugate/inverse multiple is the symmetric locus matrix
`focalConicMatrix X Y Z₂` (handling elliptic $Z_2 > 0$, parabolic $Z_2 = 0$, and hyperbolic
$Z_2 < 0$ orbits uniformly). Matching coefficients with `conicMatrix` yields algebraic
conversions for the periapsis unit vector $\hat{p}$, semi-major axis $a$, semi-minor axis $b$,
eccentricity $e$, and semi-latus rectum $p$.

## Main declarations
* General planar conics: `conicMatrix`, `isSymm_conicMatrix`,
  `dotProduct_affineToProj_conicMatrix`, `isOnConic_conicMatrix_affineToProj_iff`.
* Tangent lines and conic envelopes: `isTangentToConic_mulVec_of_isOnConic`,
  `isOnConic_inv_mulVec_of_isOnConic`, `isOnConic_inv_iff_isTangentToConic`.
* Focus-at-origin matrices: `focalEnvelopeMatrix`, `focalConicMatrix`,
  `focalEnvelopeMatrix_mul_focalConicMatrix`, `focalConicMatrix_mul_focalEnvelopeMatrix`,
  `det_focalEnvelopeMatrix`, `det_focalConicMatrix`, `adjugate_focalConicMatrix`,
  `inv_focalConicMatrix`, `isTangentToConic_focalConicMatrix_iff`,
  `dotProduct_affineToProj_focalConicMatrix`, `isOnConic_focalConicMatrix_affineToProj_iff`.
* Orbital element conversions: `conicMatrix_focal_eq_smul`,
  `conicMatrix_eq_smul_focalConicMatrix_iff`, `periapsis2D_coeff_eq_XYZ`,
  `semiMajorAxis_coeff_eq_XYZ`, `semiMajorAxis_coeff_eq_XYZ_sq`, `semiMinorAxis_coeff_eq_XYZ`,
  `eccentricity_coeff_eq_XYZ`, `eccentricity_coeff_eq_XYZ_sq`, `semiLatusRectum_coeff_eq_XYZ`,
  `semiLatusRectum_coeff_eq_XYZ_sq`, together with concrete elliptic and hyperbolic witnesses.

## Source correspondence
Formalizes Section "An Algebraic View of Conics" of `main.tex`
(arXiv:2403.08893).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08893

open Matrix

section GeneralConic

/-- Symmetric $3 \times 3$ projective matrix associated with the planar quadratic equation
$A x^2 + B x y + C y^2 + D x + E y + F = 0$. -/
noncomputable def conicMatrix (A B C D E F : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![A, B / 2, D / 2],
      ![B / 2, C, E / 2],
      ![D / 2, E / 2, F]]

/-- Definitional unfolding of `conicMatrix`. -/
theorem conicMatrix_def (A B C D E F : ℝ) :
    conicMatrix A B C D E F =
      Matrix.of
        ![![A, B / 2, D / 2],
          ![B / 2, C, E / 2],
          ![D / 2, E / 2, F]] := by rfl

/-- The `(0, 0)` entry of `conicMatrix A B C D E F` is `A`. -/
@[simp, grind =] theorem conicMatrix_zero_zero (A B C D E F : ℝ) :
    conicMatrix A B C D E F 0 0 = A := by rfl

/-- The `(0, 1)` entry of `conicMatrix A B C D E F` is `B / 2`. -/
@[simp, grind =] theorem conicMatrix_zero_one (A B C D E F : ℝ) :
    conicMatrix A B C D E F 0 1 = B / 2 := by rfl

/-- The `(0, 2)` entry of `conicMatrix A B C D E F` is `D / 2`. -/
@[simp, grind =] theorem conicMatrix_zero_two (A B C D E F : ℝ) :
    conicMatrix A B C D E F 0 2 = D / 2 := by rfl

/-- The `(1, 0)` entry of `conicMatrix A B C D E F` is `B / 2`. -/
@[simp, grind =] theorem conicMatrix_one_zero (A B C D E F : ℝ) :
    conicMatrix A B C D E F 1 0 = B / 2 := by rfl

/-- The `(1, 1)` entry of `conicMatrix A B C D E F` is `C`. -/
@[simp, grind =] theorem conicMatrix_one_one (A B C D E F : ℝ) :
    conicMatrix A B C D E F 1 1 = C := by rfl

/-- The `(1, 2)` entry of `conicMatrix A B C D E F` is `E / 2`. -/
@[simp, grind =] theorem conicMatrix_one_two (A B C D E F : ℝ) :
    conicMatrix A B C D E F 1 2 = E / 2 := by rfl

/-- The `(2, 0)` entry of `conicMatrix A B C D E F` is `D / 2`. -/
@[simp, grind =] theorem conicMatrix_two_zero (A B C D E F : ℝ) :
    conicMatrix A B C D E F 2 0 = D / 2 := by rfl

/-- The `(2, 1)` entry of `conicMatrix A B C D E F` is `E / 2`. -/
@[simp, grind =] theorem conicMatrix_two_one (A B C D E F : ℝ) :
    conicMatrix A B C D E F 2 1 = E / 2 := by rfl

/-- The `(2, 2)` entry of `conicMatrix A B C D E F` is `F`. -/
@[simp, grind =] theorem conicMatrix_two_two (A B C D E F : ℝ) :
    conicMatrix A B C D E F 2 2 = F := by rfl

/-- The general planar conic matrix `conicMatrix A B C D E F` is symmetric. -/
theorem isSymm_conicMatrix (A B C D E F : ℝ) :
    (conicMatrix A B C D E F).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Evaluates the quadratic form of `conicMatrix A B C D E F` at the affine embedding of
`(x, y)`. -/
theorem dotProduct_affineToProj_conicMatrix (A B C D E F x y : ℝ) :
    dotProduct (EuclideanGeometry.affineToProj !₂[x, y])
      ((conicMatrix A B C D E F).mulVec (EuclideanGeometry.affineToProj !₂[x, y])) =
      A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + F := by
  simp only [conicMatrix_def, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- An affine point `(x, y)` lies on `conicMatrix A B C D E F` iff
$A x^2 + B x y + C y^2 + D x + E y + F = 0$. -/
theorem isOnConic_conicMatrix_affineToProj_iff (A B C D E F x y : ℝ) :
    EuclideanGeometry.IsOnConic (conicMatrix A B C D E F)
      (EuclideanGeometry.affineToProj !₂[x, y]) ↔
      A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + F = 0 := by
  rw [EuclideanGeometry.isOnConic_iff, dotProduct_affineToProj_conicMatrix]

end GeneralConic

section TangentEnvelopeDuality

/-- For any symmetric $3 \times 3$ matrix `M`, if `xBar` lies on the conic `M`, then the polar
line `M.mulVec xBar` is tangent to `M`. -/
theorem isTangentToConic_mulVec_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    {xBar : Fin 3 → ℝ} (hx : EuclideanGeometry.IsOnConic M xBar) :
    EuclideanGeometry.IsTangentToConic M (M.mulVec xBar) := by
  rw [EuclideanGeometry.isTangentToConic_iff, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.vecMul_transpose M xBar, hM.eq, ← Matrix.dotProduct_mulVec,
    EuclideanGeometry.isOnConic_iff.mp hx, mul_zero]

/-- If `M` is nonsingular and `xBar` lies on `M`, then `M.mulVec xBar` lies on the inverse
conic `M⁻¹`. -/
theorem isOnConic_inv_mulVec_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det ≠ 0)
    {xBar : Fin 3 → ℝ} (hx : EuclideanGeometry.IsOnConic M xBar) :
    EuclideanGeometry.IsOnConic M⁻¹ (M.mulVec xBar) := by
  rw [EuclideanGeometry.isOnConic_iff, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
    dotProduct_comm, EuclideanGeometry.isOnConic_iff.mp hx]

/-- For any nonsingular $3 \times 3$ matrix `M`, a homogeneous line `l` lies on the inverse
conic `M⁻¹` iff `l` is tangent to `M`. -/
theorem isOnConic_inv_iff_isTangentToConic {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det ≠ 0)
    (l : Fin 3 → ℝ) :
    EuclideanGeometry.IsOnConic M⁻¹ l ↔ EuclideanGeometry.IsTangentToConic M l := by
  rw [EuclideanGeometry.isOnConic_iff, EuclideanGeometry.isTangentToConic_iff,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero hdet)]

end TangentEnvelopeDuality

section FocusAtOrigin

/-- Circular conic envelope matrix for a conic with a focus at the origin, parameterized by
`(X, Y)` and `Z₂` (representing $Z^2$, so elliptic $Z_2 > 0$, parabolic $Z_2 = 0$, and
hyperbolic $Z_2 < 0$ conics are handled uniformly). -/
noncomputable def focalEnvelopeMatrix (X Y Z₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, 0, X],
      ![0, 1, Y],
      ![X, Y, -Z₂]]

/-- Definitional unfolding of `focalEnvelopeMatrix`. -/
theorem focalEnvelopeMatrix_def (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ =
      Matrix.of
        ![![1, 0, X],
          ![0, 1, Y],
          ![X, Y, -Z₂]] := by rfl

/-- The `(0, 0)` entry of `focalEnvelopeMatrix X Y Z₂` is `1`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_zero_zero (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 0 0 = 1 := by rfl

/-- The `(0, 1)` entry of `focalEnvelopeMatrix X Y Z₂` is `0`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_zero_one (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 0 1 = 0 := by rfl

/-- The `(0, 2)` entry of `focalEnvelopeMatrix X Y Z₂` is `X`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_zero_two (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 0 2 = X := by rfl

/-- The `(1, 0)` entry of `focalEnvelopeMatrix X Y Z₂` is `0`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_one_zero (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 1 0 = 0 := by rfl

/-- The `(1, 1)` entry of `focalEnvelopeMatrix X Y Z₂` is `1`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_one_one (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 1 1 = 1 := by rfl

/-- The `(1, 2)` entry of `focalEnvelopeMatrix X Y Z₂` is `Y`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_one_two (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 1 2 = Y := by rfl

/-- The `(2, 0)` entry of `focalEnvelopeMatrix X Y Z₂` is `X`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_two_zero (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 2 0 = X := by rfl

/-- The `(2, 1)` entry of `focalEnvelopeMatrix X Y Z₂` is `Y`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_two_one (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 2 1 = Y := by rfl

/-- The `(2, 2)` entry of `focalEnvelopeMatrix X Y Z₂` is `-Z₂`. -/
@[simp, grind =] theorem focalEnvelopeMatrix_two_two (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ 2 2 = -Z₂ := by rfl

/-- The focus-at-origin envelope matrix `focalEnvelopeMatrix X Y Z₂` is symmetric. -/
theorem isSymm_focalEnvelopeMatrix (X Y Z₂ : ℝ) :
    (focalEnvelopeMatrix X Y Z₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Conic locus matrix for a planar conic constrained to have a focus at the origin,
parameterized by `(X, Y, Z₂)`. -/
noncomputable def focalConicMatrix (X Y Z₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-(Y ^ 2 + Z₂), X * Y, -X],
      ![X * Y, -(X ^ 2 + Z₂), -Y],
      ![-X, -Y, 1]]

/-- Definitional unfolding of `focalConicMatrix`. -/
theorem focalConicMatrix_def (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ =
      Matrix.of
        ![![-(Y ^ 2 + Z₂), X * Y, -X],
          ![X * Y, -(X ^ 2 + Z₂), -Y],
          ![-X, -Y, 1]] := by rfl

/-- The `(0, 0)` entry of `focalConicMatrix X Y Z₂` is `-(Y ^ 2 + Z₂)`. -/
@[simp, grind =] theorem focalConicMatrix_zero_zero (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 0 0 = -(Y ^ 2 + Z₂) := by rfl

/-- The `(0, 1)` entry of `focalConicMatrix X Y Z₂` is `X * Y`. -/
@[simp, grind =] theorem focalConicMatrix_zero_one (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 0 1 = X * Y := by rfl

/-- The `(0, 2)` entry of `focalConicMatrix X Y Z₂` is `-X`. -/
@[simp, grind =] theorem focalConicMatrix_zero_two (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 0 2 = -X := by rfl

/-- The `(1, 0)` entry of `focalConicMatrix X Y Z₂` is `X * Y`. -/
@[simp, grind =] theorem focalConicMatrix_one_zero (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 1 0 = X * Y := by rfl

/-- The `(1, 1)` entry of `focalConicMatrix X Y Z₂` is `-(X ^ 2 + Z₂)`. -/
@[simp, grind =] theorem focalConicMatrix_one_one (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 1 1 = -(X ^ 2 + Z₂) := by rfl

/-- The `(1, 2)` entry of `focalConicMatrix X Y Z₂` is `-Y`. -/
@[simp, grind =] theorem focalConicMatrix_one_two (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 1 2 = -Y := by rfl

/-- The `(2, 0)` entry of `focalConicMatrix X Y Z₂` is `-X`. -/
@[simp, grind =] theorem focalConicMatrix_two_zero (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 2 0 = -X := by rfl

/-- The `(2, 1)` entry of `focalConicMatrix X Y Z₂` is `-Y`. -/
@[simp, grind =] theorem focalConicMatrix_two_one (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 2 1 = -Y := by rfl

/-- The `(2, 2)` entry of `focalConicMatrix X Y Z₂` is `1`. -/
@[simp, grind =] theorem focalConicMatrix_two_two (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ 2 2 = 1 := by rfl

/-- The focus-at-origin locus matrix `focalConicMatrix X Y Z₂` is symmetric. -/
theorem isSymm_focalConicMatrix (X Y Z₂ : ℝ) :
    (focalConicMatrix X Y Z₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Left product of `focalEnvelopeMatrix X Y Z₂` and `focalConicMatrix X Y Z₂` equals
`-(X ^ 2 + Y ^ 2 + Z₂)` times the identity matrix. -/
theorem focalEnvelopeMatrix_mul_focalConicMatrix (X Y Z₂ : ℝ) :
    focalEnvelopeMatrix X Y Z₂ * focalConicMatrix X Y Z₂ =
      -(X ^ 2 + Y ^ 2 + Z₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [focalEnvelopeMatrix_def, focalConicMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Right product of `focalConicMatrix X Y Z₂` and `focalEnvelopeMatrix X Y Z₂` equals
`-(X ^ 2 + Y ^ 2 + Z₂)` times the identity matrix. -/
theorem focalConicMatrix_mul_focalEnvelopeMatrix (X Y Z₂ : ℝ) :
    focalConicMatrix X Y Z₂ * focalEnvelopeMatrix X Y Z₂ =
      -(X ^ 2 + Y ^ 2 + Z₂) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [focalEnvelopeMatrix_def, focalConicMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Determinant of `focalEnvelopeMatrix X Y Z₂`. -/
theorem det_focalEnvelopeMatrix (X Y Z₂ : ℝ) :
    (focalEnvelopeMatrix X Y Z₂).det = -(X ^ 2 + Y ^ 2 + Z₂) := by
  rw [focalEnvelopeMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Determinant of `focalConicMatrix X Y Z₂`. -/
theorem det_focalConicMatrix (X Y Z₂ : ℝ) :
    (focalConicMatrix X Y Z₂).det = (X ^ 2 + Y ^ 2 + Z₂) ^ 2 := by
  rw [focalConicMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Adjugate of `focalConicMatrix X Y Z₂`. -/
theorem adjugate_focalConicMatrix (X Y Z₂ : ℝ) :
    (focalConicMatrix X Y Z₂).adjugate =
      -(X ^ 2 + Y ^ 2 + Z₂) • focalEnvelopeMatrix X Y Z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [focalConicMatrix_def, focalEnvelopeMatrix_def, Matrix.adjugate_fin_three] <;> ring

/-- Inverse of `focalConicMatrix X Y Z₂` when `X ^ 2 + Y ^ 2 + Z₂ ≠ 0`. -/
theorem inv_focalConicMatrix {X Y Z₂ : ℝ} (h : X ^ 2 + Y ^ 2 + Z₂ ≠ 0) :
    (focalConicMatrix X Y Z₂)⁻¹ =
      -(X ^ 2 + Y ^ 2 + Z₂)⁻¹ • focalEnvelopeMatrix X Y Z₂ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', det_focalConicMatrix, adjugate_focalConicMatrix,
    smul_smul]
  have hcoeff : ((X ^ 2 + Y ^ 2 + Z₂) ^ 2)⁻¹ * -(X ^ 2 + Y ^ 2 + Z₂) =
      -(X ^ 2 + Y ^ 2 + Z₂)⁻¹ := by
    field_simp
  rw [hcoeff]

/-- When `X ^ 2 + Y ^ 2 + Z₂ ≠ 0`, a homogeneous line `l` is tangent to `focalConicMatrix X Y Z₂`
iff it satisfies the circular envelope equation
`(l 0 + X * l 2) ^ 2 + (l 1 + Y * l 2) ^ 2 = (X ^ 2 + Y ^ 2 + Z₂) * l 2 ^ 2`. -/
theorem isTangentToConic_focalConicMatrix_iff {X Y Z₂ : ℝ} (h : X ^ 2 + Y ^ 2 + Z₂ ≠ 0)
    (l : Fin 3 → ℝ) :
    EuclideanGeometry.IsTangentToConic (focalConicMatrix X Y Z₂) l ↔
      (l 0 + X * l 2) ^ 2 + (l 1 + Y * l 2) ^ 2 = (X ^ 2 + Y ^ 2 + Z₂) * l 2 ^ 2 := by
  rw [EuclideanGeometry.isTangentToConic_iff, adjugate_focalConicMatrix, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct l ((focalEnvelopeMatrix X Y Z₂).mulVec l) =
      (l 0 + X * l 2) ^ 2 + (l 1 + Y * l 2) ^ 2 - (X ^ 2 + Y ^ 2 + Z₂) * l 2 ^ 2 := by
    simp only [focalEnvelopeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val]
    ring
  rw [hdot, mul_eq_zero, or_iff_right (neg_ne_zero.mpr h), sub_eq_zero]

/-- Evaluates the quadratic form of `focalConicMatrix X Y Z₂` at the affine embedding of
`(x, y)`. -/
theorem dotProduct_affineToProj_focalConicMatrix (X Y Z₂ x y : ℝ) :
    dotProduct (EuclideanGeometry.affineToProj !₂[x, y])
      ((focalConicMatrix X Y Z₂).mulVec (EuclideanGeometry.affineToProj !₂[x, y])) =
      (X * x + Y * y - 1) ^ 2 - (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2 + Z₂) := by
  simp only [focalConicMatrix_def, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- An affine point `(x, y)` lies on `focalConicMatrix X Y Z₂` iff
`(X * x + Y * y - 1) ^ 2 = (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2 + Z₂)`. -/
theorem isOnConic_focalConicMatrix_affineToProj_iff (X Y Z₂ x y : ℝ) :
    EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
      (EuclideanGeometry.affineToProj !₂[x, y]) ↔
      (X * x + Y * y - 1) ^ 2 = (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2 + Z₂) := by
  rw [EuclideanGeometry.isOnConic_iff, dotProduct_affineToProj_focalConicMatrix, sub_eq_zero]

end FocusAtOrigin

section OrbitalElements

/-- Expresses `conicMatrix` with focal coefficients as `F • focalConicMatrix X Y Z₂`. -/
theorem conicMatrix_focal_eq_smul (X Y Z₂ F : ℝ) :
    conicMatrix (-F * (Y ^ 2 + Z₂)) (2 * F * X * Y) (-F * (X ^ 2 + Z₂))
      (-2 * F * X) (-2 * F * Y) F = F • focalConicMatrix X Y Z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [focalConicMatrix_def] <;> ring

/-- Characterizes when `conicMatrix A B C D E F` equals `F • focalConicMatrix X Y Z₂`. -/
theorem conicMatrix_eq_smul_focalConicMatrix_iff (A B C D E F X Y Z₂ : ℝ) :
    conicMatrix A B C D E F = F • focalConicMatrix X Y Z₂ ↔
      A = -F * (Y ^ 2 + Z₂) ∧ B = 2 * F * X * Y ∧ C = -F * (X ^ 2 + Z₂) ∧
        D = -2 * F * X ∧ E = -2 * F * Y := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp only [conicMatrix_zero_zero, conicMatrix_zero_one, conicMatrix_one_one,
      conicMatrix_zero_two, conicMatrix_one_two, Matrix.smul_apply, focalConicMatrix_zero_zero,
      focalConicMatrix_zero_one, focalConicMatrix_one_one, focalConicMatrix_zero_two,
      focalConicMatrix_one_two, smul_eq_mul] at h00 h01 h11 h02 h12
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact conicMatrix_focal_eq_smul X Y Z₂ F

/-- Equivalence of the general-conic and focal-parameter formulas for the planar unit
periapsis direction vector when `0 < F` and `0 < X ^ 2 + Y ^ 2`. -/
theorem periapsis2D_coeff_eq_XYZ (X Y F : ℝ) (hF : 0 < F) (hXY : 0 < X ^ 2 + Y ^ 2) :
    let D := -2 * F * X;
    let E := -2 * F * Y;
    (!₂[-D / Real.sqrt (D ^ 2 + E ^ 2), -E / Real.sqrt (D ^ 2 + E ^ 2)] :
      EuclideanSpace ℝ (Fin 2)) =
      !₂[X / Real.sqrt (X ^ 2 + Y ^ 2), Y / Real.sqrt (X ^ 2 + Y ^ 2)] := by
  dsimp only
  have hsum : (-2 * F * X) ^ 2 + (-2 * F * Y) ^ 2 = (2 * F) ^ 2 * (X ^ 2 + Y ^ 2) := by ring
  have hsqrt : Real.sqrt ((-2 * F * X) ^ 2 + (-2 * F * Y) ^ 2) =
      2 * F * Real.sqrt (X ^ 2 + Y ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg (2 * F)), Real.sqrt_sq (by linarith)]
  have hFne : (2 : ℝ) * F ≠ 0 := by linarith
  have hXYne : Real.sqrt (X ^ 2 + Y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hXY
  have h0 : -(-2 * F * X) / Real.sqrt ((-2 * F * X) ^ 2 + (-2 * F * Y) ^ 2) =
      X / Real.sqrt (X ^ 2 + Y ^ 2) := by
    rw [hsqrt]
    field_simp
  have h1 : -(-2 * F * Y) / Real.sqrt ((-2 * F * X) ^ 2 + (-2 * F * Y) ^ 2) =
      Y / Real.sqrt (X ^ 2 + Y ^ 2) := by
    rw [hsqrt]
    field_simp
  rw [h0, h1]

/-- Equivalence of the general-conic and focal-parameter formulas for the semi-major axis $a$
in terms of `Z₂` when `F ≠ 0` and `Z₂ ≠ 0`. -/
theorem semiMajorAxis_coeff_eq_XYZ (X Y Z₂ F : ℝ) (hF : F ≠ 0) (hZ : Z₂ ≠ 0) :
    let A := -F * (Y ^ 2 + Z₂);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    -2 * Real.sqrt (D ^ 2 * F ^ 2 - 4 * A * F ^ 3) / (E ^ 2 + 4 * A * F) =
      Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) / Z₂ := by
  dsimp only
  have hrad : (-2 * F * X) ^ 2 * F ^ 2 - 4 * (-F * (Y ^ 2 + Z₂)) * F ^ 3 =
      (2 * F ^ 2) ^ 2 * (X ^ 2 + Y ^ 2 + Z₂) := by ring
  have hden : (-2 * F * Y) ^ 2 + 4 * (-F * (Y ^ 2 + Z₂)) * F = -4 * F ^ 2 * Z₂ := by ring
  rw [hrad, hden, Real.sqrt_mul (sq_nonneg (2 * F ^ 2)), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- Equivalence of the general-conic and focal-parameter formulas for the semi-major axis $a$
when `F ≠ 0` and `Z ≠ 0`. -/
theorem semiMajorAxis_coeff_eq_XYZ_sq (X Y Z F : ℝ) (hF : F ≠ 0) (hZ : Z ≠ 0) :
    let A := -F * (Y ^ 2 + Z ^ 2);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    -2 * Real.sqrt (D ^ 2 * F ^ 2 - 4 * A * F ^ 3) / (E ^ 2 + 4 * A * F) =
      Real.sqrt (X ^ 2 + Y ^ 2 + Z ^ 2) / Z ^ 2 :=
  semiMajorAxis_coeff_eq_XYZ X Y (Z ^ 2) F hF (pow_ne_zero 2 hZ)

/-- Equivalence of the general-conic and focal-parameter formulas for the semi-minor axis $b$
when `F ≠ 0` and `0 < Z`. -/
theorem semiMinorAxis_coeff_eq_XYZ (Y Z F : ℝ) (hF : F ≠ 0) (hZ : 0 < Z) :
    let A := -F * (Y ^ 2 + Z ^ 2);
    let E := -2 * F * Y;
    2 * Real.sqrt (-(F ^ 2 / (E ^ 2 + 4 * A * F))) = 1 / Z := by
  dsimp only
  have hZne : Z ≠ 0 := hZ.ne'
  have hden : (-2 * F * Y) ^ 2 + 4 * (-F * (Y ^ 2 + Z ^ 2)) * F = -4 * F ^ 2 * Z ^ 2 := by ring
  have hquot : -(F ^ 2 / (-4 * F ^ 2 * Z ^ 2)) = (1 / (2 * Z)) ^ 2 := by
    field_simp
    ring
  rw [hden, hquot, Real.sqrt_sq (by positivity)]
  field_simp

/-- Equivalence of the general-conic and focal-parameter formulas for the eccentricity $e$
in terms of `Z₂` when `F ≠ 0` and `0 < X ^ 2 + Y ^ 2 + Z₂`. -/
theorem eccentricity_coeff_eq_XYZ (X Y Z₂ F : ℝ) (hF : F ≠ 0)
    (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) :
    let A := -F * (Y ^ 2 + Z₂);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    Real.sqrt ((E ^ 2 + D ^ 2) / (D ^ 2 - 4 * A * F)) =
      Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂)) := by
  dsimp only
  have hXYZne : X ^ 2 + Y ^ 2 + Z₂ ≠ 0 := hXYZ.ne'
  have hnum : (-2 * F * Y) ^ 2 + (-2 * F * X) ^ 2 = 4 * F ^ 2 * (X ^ 2 + Y ^ 2) := by ring
  have hden : (-2 * F * X) ^ 2 - 4 * (-F * (Y ^ 2 + Z₂)) * F =
      4 * F ^ 2 * (X ^ 2 + Y ^ 2 + Z₂) := by ring
  have hquot : (4 * F ^ 2 * (X ^ 2 + Y ^ 2)) / (4 * F ^ 2 * (X ^ 2 + Y ^ 2 + Z₂)) =
      (X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂) := by
    field_simp
  rw [hnum, hden, hquot]

/-- Equivalence of the general-conic and focal-parameter formulas for the eccentricity $e$
when `F ≠ 0` and `0 < X ^ 2 + Y ^ 2 + Z ^ 2`. -/
theorem eccentricity_coeff_eq_XYZ_sq (X Y Z F : ℝ) (hF : F ≠ 0)
    (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z ^ 2) :
    let A := -F * (Y ^ 2 + Z ^ 2);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    Real.sqrt ((E ^ 2 + D ^ 2) / (D ^ 2 - 4 * A * F)) =
      Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z ^ 2)) :=
  eccentricity_coeff_eq_XYZ X Y (Z ^ 2) F hF hXYZ

/-- Equivalence of the general-conic and focal-parameter formulas for the semi-latus rectum $p$
in terms of `Z₂` when `F ≠ 0` and `0 < X ^ 2 + Y ^ 2 + Z₂`. -/
theorem semiLatusRectum_coeff_eq_XYZ (X Y Z₂ F : ℝ) (hF : F ≠ 0)
    (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z₂) :
    let A := -F * (Y ^ 2 + Z₂);
    let D := -2 * F * X;
    2 * Real.sqrt (F ^ 2 / (D ^ 2 - 4 * A * F)) = 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) := by
  dsimp only
  have hXYZne : X ^ 2 + Y ^ 2 + Z₂ ≠ 0 := hXYZ.ne'
  have hsqrt_ne : Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) ≠ 0 := Real.sqrt_ne_zero'.mpr hXYZ
  have hden : (-2 * F * X) ^ 2 - 4 * (-F * (Y ^ 2 + Z₂)) * F =
      4 * F ^ 2 * (X ^ 2 + Y ^ 2 + Z₂) := by ring
  have hsq : (1 / (2 * Real.sqrt (X ^ 2 + Y ^ 2 + Z₂))) ^ 2 =
      1 / (4 * (X ^ 2 + Y ^ 2 + Z₂)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hXYZ.le]
    ring
  have hquot : F ^ 2 / (4 * F ^ 2 * (X ^ 2 + Y ^ 2 + Z₂)) =
      1 / (4 * (X ^ 2 + Y ^ 2 + Z₂)) := by
    field_simp
  rw [hden, hquot, ← hsq, Real.sqrt_sq (by positivity)]
  field_simp

/-- Equivalence of the general-conic and focal-parameter formulas for the semi-latus rectum $p$
when `F ≠ 0` and `0 < X ^ 2 + Y ^ 2 + Z ^ 2`. -/
theorem semiLatusRectum_coeff_eq_XYZ_sq (X Y Z F : ℝ) (hF : F ≠ 0)
    (hXYZ : 0 < X ^ 2 + Y ^ 2 + Z ^ 2) :
    let A := -F * (Y ^ 2 + Z ^ 2);
    let D := -2 * F * X;
    2 * Real.sqrt (F ^ 2 / (D ^ 2 - 4 * A * F)) = 1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z ^ 2) :=
  semiLatusRectum_coeff_eq_XYZ X Y (Z ^ 2) F hF hXYZ

end OrbitalElements

section Witnesses

/-- Concrete elliptic witness (`X = 3 / 10`, `Y = 4 / 10`, `Z = 6 / 5`, `F = 1`) verifying
the focal conic locus at periapsis `(1 / 3, 4 / 9)`, tangency of `![3, 4, -25 / 9]`, and exact
orbital element conversions (`e = 5 / 13`, `a = 65 / 72`, `b = 5 / 6`, `p = 10 / 13`). -/
theorem focalConic_ellipse_witness :
    let X : ℝ := 3 / 10;
    let Y : ℝ := 4 / 10;
    let Z : ℝ := 6 / 5;
    let F : ℝ := 1;
    let A := -F * (Y ^ 2 + Z ^ 2);
    let B := 2 * F * X * Y;
    let C := -F * (X ^ 2 + Z ^ 2);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    let pt := EuclideanGeometry.affineToProj !₂[(1 : ℝ) / 3, 4 / 9];
    let line : Fin 3 → ℝ := ![3, 4, -25 / 9];
    EuclideanGeometry.IsOnConic (conicMatrix A B C D E F) pt ∧
      EuclideanGeometry.IsOnConic (focalConicMatrix X Y (Z ^ 2)) pt ∧
      EuclideanGeometry.IsTangentToConic (focalConicMatrix X Y (Z ^ 2)) line ∧
      EuclideanGeometry.IsOnConic (focalConicMatrix X Y (Z ^ 2))⁻¹ line ∧
      (!₂[-D / Real.sqrt (D ^ 2 + E ^ 2), -E / Real.sqrt (D ^ 2 + E ^ 2)] :
        EuclideanSpace ℝ (Fin 2)) = !₂[3 / 5, 4 / 5] ∧
      -2 * Real.sqrt (D ^ 2 * F ^ 2 - 4 * A * F ^ 3) / (E ^ 2 + 4 * A * F) = 65 / 72 ∧
      2 * Real.sqrt (-(F ^ 2 / (E ^ 2 + 4 * A * F))) = 5 / 6 ∧
      Real.sqrt ((E ^ 2 + D ^ 2) / (D ^ 2 - 4 * A * F)) = 5 / 13 ∧
      2 * Real.sqrt (F ^ 2 / (D ^ 2 - 4 * A * F)) = 10 / 13 := by
  dsimp only
  have hdet : (focalConicMatrix (3 / 10) (4 / 10) ((6 / 5 : ℝ) ^ 2)).det ≠ 0 := by
    rw [det_focalConicMatrix]
    norm_num
  have hXYZ : (0 : ℝ) < (3 / 10) ^ 2 + (4 / 10) ^ 2 + (6 / 5) ^ 2 := by norm_num
  have hp := periapsis2D_coeff_eq_XYZ (3 / 10) (4 / 10) 1 (by norm_num) (by norm_num)
  have ha := semiMajorAxis_coeff_eq_XYZ_sq (3 / 10) (4 / 10) (6 / 5) 1 (by norm_num) (by norm_num)
  have hb := semiMinorAxis_coeff_eq_XYZ (4 / 10) (6 / 5) 1 (by norm_num) (by norm_num)
  have he := eccentricity_coeff_eq_XYZ_sq (3 / 10) (4 / 10) (6 / 5) 1 (by norm_num) hXYZ
  have hslr := semiLatusRectum_coeff_eq_XYZ_sq (3 / 10) (4 / 10) (6 / 5) 1 (by norm_num) hXYZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOnConic_conicMatrix_affineToProj_iff]
    norm_num
  · rw [isOnConic_focalConicMatrix_affineToProj_iff]
    norm_num
  · rw [isTangentToConic_focalConicMatrix_iff (by norm_num)]
    norm_num
  · rw [isOnConic_inv_iff_isTangentToConic hdet,
      isTangentToConic_focalConicMatrix_iff (by norm_num)]
    norm_num
  · rw [hp]
    have hxy : Real.sqrt ((3 / 10 : ℝ) ^ 2 + (4 / 10) ^ 2) = 1 / 2 := by
      rw [show (3 / 10 : ℝ) ^ 2 + (4 / 10) ^ 2 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hxy]
    norm_num
  · rw [ha, show (3 / 10 : ℝ) ^ 2 + (4 / 10) ^ 2 + (6 / 5) ^ 2 = (13 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hb]
    norm_num
  · rw [he, show ((3 / 10 : ℝ) ^ 2 + (4 / 10) ^ 2) /
      ((3 / 10) ^ 2 + (4 / 10) ^ 2 + (6 / 5) ^ 2) = (5 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [hslr, show (3 / 10 : ℝ) ^ 2 + (4 / 10) ^ 2 + (6 / 5) ^ 2 = (13 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

/-- Concrete hyperbolic witness (`X = 4 / 5`, `Y = 3 / 5`, `Z₂ = -9 / 25`, `F = 1`) verifying
uniform handling of negative `Z₂` at periapsis `(4 / 9, 1 / 3)` (`e = 5 / 4`, `a = -20 / 9`,
`p = 5 / 4`). -/
theorem focalConic_hyperbola_witness :
    let X : ℝ := 4 / 5;
    let Y : ℝ := 3 / 5;
    let Z₂ : ℝ := -9 / 25;
    let F : ℝ := 1;
    let A := -F * (Y ^ 2 + Z₂);
    let D := -2 * F * X;
    let E := -2 * F * Y;
    EuclideanGeometry.IsOnConic (focalConicMatrix X Y Z₂)
      (EuclideanGeometry.affineToProj !₂[(4 : ℝ) / 9, 1 / 3]) ∧
      -2 * Real.sqrt (D ^ 2 * F ^ 2 - 4 * A * F ^ 3) / (E ^ 2 + 4 * A * F) = -20 / 9 ∧
      Real.sqrt ((E ^ 2 + D ^ 2) / (D ^ 2 - 4 * A * F)) = 5 / 4 ∧
      2 * Real.sqrt (F ^ 2 / (D ^ 2 - 4 * A * F)) = 5 / 4 := by
  dsimp only
  have hXYZ : (0 : ℝ) < (4 / 5) ^ 2 + (3 / 5) ^ 2 + (-9 / 25) := by norm_num
  have ha := semiMajorAxis_coeff_eq_XYZ (4 / 5) (3 / 5) (-9 / 25) 1 (by norm_num) (by norm_num)
  have he := eccentricity_coeff_eq_XYZ (4 / 5) (3 / 5) (-9 / 25) 1 (by norm_num) hXYZ
  have hslr := semiLatusRectum_coeff_eq_XYZ (4 / 5) (3 / 5) (-9 / 25) 1 (by norm_num) hXYZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isOnConic_focalConicMatrix_affineToProj_iff]
    norm_num
  · rw [ha, show (4 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 + (-9 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [he, show ((4 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2) /
      ((4 / 5) ^ 2 + (3 / 5) ^ 2 + (-9 / 25 : ℝ)) = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [hslr, show (4 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 + (-9 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

end Witnesses

end Papers.arxiv_2403_08893
