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

public import Papers.arxiv_2403_08893.FocalConics
public import Papers.arxiv_2403_08893.OrbitPlane

/-!
# Algebraic Conic Fitting and Equivalence with Classical Gibbs

Formalization of the algebraic three-point focus-at-origin conic fitting method, the end-to-end
algebraic orbit determination algorithm, and its exact equivalence with the classical vector Gibbs
solution in Mancini and Christian, *Solving the Gibbs Problem with Algebraic Projective Geometry*
(`arXiv:2403.08893`).

## Main declarations

* **Conic fitting equations and line-pair factorizations**: `fitZSqMatrix`, `fitZSq`,
  `fitZSq_eq`, `fitZSq_add_sq_eq`, `isOnConic_focalConicMatrix_fitZSq`, `fitU1`--`fitU6`,
  `fitUVec123`, `fitUVec456`, `fitV1`--`fitV6`, `fitVVec123`, `fitVVec456`,
  `focalConicMatrix_point2_factorization`, `focalConicMatrix_point3_factorization`,
  `isOnConic_point2_iff_line_pair`, `isOnConic_point3_iff_line_pair`.
* **Four line-intersection cross products and planar determinant identities**: `detK1`, `detK2`,
  `detK1_eq`, `detK2_eq`, `fitCross123`, `fitCross456_123`, `fitCross123_456`, `fitCross456_456`,
  coordinate formulas, and planar `(X, Y, Z^2)` identities in terms of `detK1` and `detK2`.
* **End-to-end algebraic Gibbs algorithm**: `algCrossS`, `algParamX`, `algParamY`,
  `algParamZSq`, `algConicMatrix`, `algPeriapsisDir`, `algPeriapsisDirPrinted`,
  `algSemiLatusRectum`, `algEccentricity`, `algSemiMajorAxis`, `algSemiMinorAxis`, and
  three-point conic incidence `isOnConic_algConicMatrix_all`.
* **Equivalence with the classical vector Gibbs solution**: `gibbsN_eq_detK1_smul_orbitNormal`,
  `norm_gibbsN_eq_abs_detK1`, `gibbsD_eq_detK2_smul_orbitNormal`, `norm_gibbsD_eq_abs_detK2`,
  `gibbsS_eq_orbitFrame`, `norm_sq_gibbsS_eq`, `attitudeMatrixItoN_mulVec_algXY_eq`,
  `algParamX_sq_add_algParamY_sq`, `algParamZSq_eq`, `algSemiLatusRectum_eq_gibbs`,
  `algEccentricity_eq_gibbs`, `algSemiMajorAxis_eq_gibbs`, `algPeriapsisDir_eq_gibbs`, together
  with a tilted-orbit rational witness and a counterexample for `algPeriapsisDirPrinted`.

## Source correspondence

From `main.tex`:
* Subsection "Algebraic Conic Fitting": solving for $Z^2$ from the first point, factoring the
  second and third point constraints into line pairs $\mathbf{u}_{123}, \mathbf{u}_{456}$ and
  $\mathbf{v}_{123}, \mathbf{v}_{456}$, and intersecting lines via cross products.
* Subsection "Algorithm Summary": full algebraic orbit determination pipeline from three 3D
  position vectors to $(\hat{\mathbf{p}}, p, e, a, b)$ and the conic matrix.
* Appendix "Identifying the correct conic matrix": determinant identities $K_1, K_2$ and
  algebraic equivalence with the classical Gibbs vectors $\mathbf{N}, \mathbf{D}, \mathbf{S}$.

## Formalization Notes

In the "Algorithm Summary" of `arXiv:2403.08893`, the periapsis unit vector formula prints the
leading scalar factor as $(X^2 + Y^2)^{-1}$ (`algPeriapsisDirPrinted`) rather than
$(X^2 + Y^2)^{-1/2}$ (`algPeriapsisDir`), omitting the square root present in the earlier
conic-parameter formula. When $X^2 + Y^2 \ne 1$, `algPeriapsisDirPrinted` is not a unit vector
and disagrees with the classical Gibbs periapsis direction (`exists_algPeriapsisDirPrinted_ne`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2403_08893

/-! ### 1. Conic Fitting Equations and Factorization -/

section AlgebraicConicFitting

/-- Symmetric $3 \times 3$ matrix used to extract $Z^2$ linearly from the first orbit-plane
position vector. -/
def fitZSqMatrix (X Y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-Y ^ 2, X * Y, -X],
      ![X * Y, -X ^ 2, -Y],
      ![-X, -Y, 1]]

/-- Definitional unfolding of `fitZSqMatrix`. -/
theorem fitZSqMatrix_def (X Y : ℝ) :
    fitZSqMatrix X Y =
      Matrix.of
        ![![-Y ^ 2, X * Y, -X],
          ![X * Y, -X ^ 2, -Y],
          ![-X, -Y, 1]] := rfl

/-- The `(0, 0)` entry of `fitZSqMatrix X Y` is `-Y ^ 2`. -/
@[simp, grind =] theorem fitZSqMatrix_zero_zero (X Y : ℝ) :
    fitZSqMatrix X Y 0 0 = -Y ^ 2 := rfl

/-- The `(0, 1)` entry of `fitZSqMatrix X Y` is `X * Y`. -/
@[simp, grind =] theorem fitZSqMatrix_zero_one (X Y : ℝ) :
    fitZSqMatrix X Y 0 1 = X * Y := rfl

/-- The `(0, 2)` entry of `fitZSqMatrix X Y` is `-X`. -/
@[simp, grind =] theorem fitZSqMatrix_zero_two (X Y : ℝ) :
    fitZSqMatrix X Y 0 2 = -X := rfl

/-- The `(1, 0)` entry of `fitZSqMatrix X Y` is `X * Y`. -/
@[simp, grind =] theorem fitZSqMatrix_one_zero (X Y : ℝ) :
    fitZSqMatrix X Y 1 0 = X * Y := rfl

/-- The `(1, 1)` entry of `fitZSqMatrix X Y` is `-X ^ 2`. -/
@[simp, grind =] theorem fitZSqMatrix_one_one (X Y : ℝ) :
    fitZSqMatrix X Y 1 1 = -X ^ 2 := rfl

/-- The `(1, 2)` entry of `fitZSqMatrix X Y` is `-Y`. -/
@[simp, grind =] theorem fitZSqMatrix_one_two (X Y : ℝ) :
    fitZSqMatrix X Y 1 2 = -Y := rfl

/-- The `(2, 0)` entry of `fitZSqMatrix X Y` is `-X`. -/
@[simp, grind =] theorem fitZSqMatrix_two_zero (X Y : ℝ) :
    fitZSqMatrix X Y 2 0 = -X := rfl

/-- The `(2, 1)` entry of `fitZSqMatrix X Y` is `-Y`. -/
@[simp, grind =] theorem fitZSqMatrix_two_one (X Y : ℝ) :
    fitZSqMatrix X Y 2 1 = -Y := rfl

/-- The `(2, 2)` entry of `fitZSqMatrix X Y` is `1`. -/
@[simp, grind =] theorem fitZSqMatrix_two_two (X Y : ℝ) :
    fitZSqMatrix X Y 2 2 = 1 := rfl

/-- Algebraic formula for the focal conic parameter $Z^2$ in terms of the first orbit-plane
point `(x₁, y₁)`, radius `r₁`, and line-intersection parameters `(X, Y)`. -/
def fitZSq (x₁ y₁ r₁ X Y : ℝ) : ℝ :=
  r₁⁻¹ ^ 2 * dotProduct (EuclideanGeometry.affineToProj !₂[x₁, y₁])
    ((fitZSqMatrix X Y).mulVec (EuclideanGeometry.affineToProj !₂[x₁, y₁]))

/-- Definitional unfolding of `fitZSq`. -/
theorem fitZSq_def (x₁ y₁ r₁ X Y : ℝ) :
    fitZSq x₁ y₁ r₁ X Y =
      r₁⁻¹ ^ 2 * dotProduct (EuclideanGeometry.affineToProj !₂[x₁, y₁])
        ((fitZSqMatrix X Y).mulVec (EuclideanGeometry.affineToProj !₂[x₁, y₁])) := rfl

/-- Expanded polynomial quotient formula for `fitZSq`. -/
theorem fitZSq_eq (x₁ y₁ r₁ X Y : ℝ) :
    fitZSq x₁ y₁ r₁ X Y =
      (1 - 2 * (X * x₁ + Y * y₁) - (Y * x₁ - X * y₁) ^ 2) / r₁ ^ 2 := by
  have hdot : dotProduct (EuclideanGeometry.affineToProj !₂[x₁, y₁])
      ((fitZSqMatrix X Y).mulVec (EuclideanGeometry.affineToProj !₂[x₁, y₁])) =
      1 - 2 * (X * x₁ + Y * y₁) - (Y * x₁ - X * y₁) ^ 2 := by
    simp only [fitZSqMatrix_def, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
    ring
  rw [fitZSq_def, hdot, inv_pow, div_eq_mul_inv, mul_comm]

/-- Quadratic identity `X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y = (X * x₁ + Y * y₁ - 1) ^ 2 / r₁ ^ 2`
when `x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2` and `r₁ ≠ 0`. -/
theorem fitZSq_add_sq_eq {x₁ y₁ r₁ : ℝ} (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (hr₁ : r₁ ≠ 0)
    (X Y : ℝ) :
    X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y = (X * x₁ + Y * y₁ - 1) ^ 2 / r₁ ^ 2 := by
  rw [fitZSq_eq]
  have hr₁_sq : r₁ ^ 2 ≠ 0 := pow_ne_zero 2 hr₁
  field_simp
  linear_combination (X ^ 2 + Y ^ 2) * h1.symm

/-- The first affine point `(x₁, y₁)` lies on `focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)`
whenever `x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2` and `r₁ ≠ 0`. -/
theorem isOnConic_focalConicMatrix_fitZSq {x₁ y₁ r₁ : ℝ} (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2)
    (hr₁ : r₁ ≠ 0) (X Y : ℝ) :
    EuclideanGeometry.IsOnConic (focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y))
      (EuclideanGeometry.affineToProj !₂[x₁, y₁]) := by
  rw [isOnConic_focalConicMatrix_affineToProj_iff, h1, fitZSq_add_sq_eq h1 hr₁ X Y]
  have hr₁_sq : r₁ ^ 2 ≠ 0 := pow_ne_zero 2 hr₁
  field_simp

/-- First coefficient $U_1 = (r_2 + r_1)(r_2 x_1 - r_1 x_2)$ in the second-point line-pair
factorization. -/
def fitU1 (x₁ x₂ r₁ r₂ : ℝ) : ℝ := (r₂ + r₁) * (r₂ * x₁ - r₁ * x₂)

/-- Second coefficient $U_2 = (r_2 + r_1)(r_2 y_1 - r_1 y_2)$ in the second-point line-pair
factorization. -/
def fitU2 (y₁ y₂ r₁ r₂ : ℝ) : ℝ := (r₂ + r₁) * (r₂ * y₁ - r₁ * y₂)

/-- Third coefficient $U_3 = r_1^2 - r_2^2$ in the second-point line-pair factorization. -/
def fitU3 (r₁ r₂ : ℝ) : ℝ := r₁ ^ 2 - r₂ ^ 2

/-- Fourth coefficient $U_4 = (r_2 - r_1)(r_2 x_1 + r_1 x_2)$ in the second-point line-pair
factorization. -/
def fitU4 (x₁ x₂ r₁ r₂ : ℝ) : ℝ := (r₂ - r₁) * (r₂ * x₁ + r₁ * x₂)

/-- Fifth coefficient $U_5 = (r_2 - r_1)(r_2 y_1 + r_1 y_2)$ in the second-point line-pair
factorization. -/
def fitU5 (y₁ y₂ r₁ r₂ : ℝ) : ℝ := (r₂ - r₁) * (r₂ * y₁ + r₁ * y₂)

/-- Sixth coefficient $U_6 = r_1^2 - r_2^2$ in the second-point line-pair factorization. -/
def fitU6 (r₁ r₂ : ℝ) : ℝ := r₁ ^ 2 - r₂ ^ 2

/-- Definitional unfolding of `fitU1`. -/
theorem fitU1_def (x₁ x₂ r₁ r₂ : ℝ) :
    fitU1 x₁ x₂ r₁ r₂ = (r₂ + r₁) * (r₂ * x₁ - r₁ * x₂) := rfl

/-- Definitional unfolding of `fitU2`. -/
theorem fitU2_def (y₁ y₂ r₁ r₂ : ℝ) :
    fitU2 y₁ y₂ r₁ r₂ = (r₂ + r₁) * (r₂ * y₁ - r₁ * y₂) := rfl

/-- Definitional unfolding of `fitU3`. -/
theorem fitU3_def (r₁ r₂ : ℝ) : fitU3 r₁ r₂ = r₁ ^ 2 - r₂ ^ 2 := rfl

/-- Definitional unfolding of `fitU4`. -/
theorem fitU4_def (x₁ x₂ r₁ r₂ : ℝ) :
    fitU4 x₁ x₂ r₁ r₂ = (r₂ - r₁) * (r₂ * x₁ + r₁ * x₂) := rfl

/-- Definitional unfolding of `fitU5`. -/
theorem fitU5_def (y₁ y₂ r₁ r₂ : ℝ) :
    fitU5 y₁ y₂ r₁ r₂ = (r₂ - r₁) * (r₂ * y₁ + r₁ * y₂) := rfl

/-- Definitional unfolding of `fitU6`. -/
theorem fitU6_def (r₁ r₂ : ℝ) : fitU6 r₁ r₂ = r₁ ^ 2 - r₂ ^ 2 := rfl

/-- First homogeneous line $\mathbf{u}_{123} = [U_1; U_2; U_3]$ from the second-point
factorization. -/
def fitUVec123 (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) : Fin 3 → ℝ :=
  ![fitU1 x₁ x₂ r₁ r₂, fitU2 y₁ y₂ r₁ r₂, fitU3 r₁ r₂]

/-- Second homogeneous line $\mathbf{u}_{456} = [U_4; U_5; U_6]$ from the second-point
factorization. -/
def fitUVec456 (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) : Fin 3 → ℝ :=
  ![fitU4 x₁ x₂ r₁ r₂, fitU5 y₁ y₂ r₁ r₂, fitU6 r₁ r₂]

/-- Definitional unfolding of `fitUVec123`. -/
theorem fitUVec123_def (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ = ![fitU1 x₁ x₂ r₁ r₂, fitU2 y₁ y₂ r₁ r₂, fitU3 r₁ r₂] := rfl

/-- Definitional unfolding of `fitUVec456`. -/
theorem fitUVec456_def (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ = ![fitU4 x₁ x₂ r₁ r₂, fitU5 y₁ y₂ r₁ r₂, fitU6 r₁ r₂] := rfl

/-- Zeroth coordinate of `fitUVec123`. -/
@[simp, grind =] theorem fitUVec123_apply_zero (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ 0 = fitU1 x₁ x₂ r₁ r₂ := rfl

/-- First coordinate of `fitUVec123`. -/
@[simp, grind =] theorem fitUVec123_apply_one (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ 1 = fitU2 y₁ y₂ r₁ r₂ := rfl

/-- Second coordinate of `fitUVec123`. -/
@[simp, grind =] theorem fitUVec123_apply_two (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ 2 = fitU3 r₁ r₂ := rfl

/-- Zeroth coordinate of `fitUVec456`. -/
@[simp, grind =] theorem fitUVec456_apply_zero (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ 0 = fitU4 x₁ x₂ r₁ r₂ := rfl

/-- First coordinate of `fitUVec456`. -/
@[simp, grind =] theorem fitUVec456_apply_one (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ 1 = fitU5 y₁ y₂ r₁ r₂ := rfl

/-- Second coordinate of `fitUVec456`. -/
@[simp, grind =] theorem fitUVec456_apply_two (x₁ y₁ x₂ y₂ r₁ r₂ : ℝ) :
    fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ 2 = fitU6 r₁ r₂ := rfl

/-- First coefficient $V_1 = (r_3 + r_1)(r_3 x_1 - r_1 x_3)$ in the third-point line-pair
factorization. -/
def fitV1 (x₁ x₃ r₁ r₃ : ℝ) : ℝ := (r₃ + r₁) * (r₃ * x₁ - r₁ * x₃)

/-- Second coefficient $V_2 = (r_3 + r_1)(r_3 y_1 - r_1 y_3)$ in the third-point line-pair
factorization. -/
def fitV2 (y₁ y₃ r₁ r₃ : ℝ) : ℝ := (r₃ + r₁) * (r₃ * y₁ - r₁ * y₃)

/-- Third coefficient $V_3 = r_1^2 - r_3^2$ in the third-point line-pair factorization. -/
def fitV3 (r₁ r₃ : ℝ) : ℝ := r₁ ^ 2 - r₃ ^ 2

/-- Fourth coefficient $V_4 = (r_3 - r_1)(r_3 x_1 + r_1 x_3)$ in the third-point line-pair
factorization. -/
def fitV4 (x₁ x₃ r₁ r₃ : ℝ) : ℝ := (r₃ - r₁) * (r₃ * x₁ + r₁ * x₃)

/-- Fifth coefficient $V_5 = (r_3 - r_1)(r_3 y_1 + r_1 y_3)$ in the third-point line-pair
factorization. -/
def fitV5 (y₁ y₃ r₁ r₃ : ℝ) : ℝ := (r₃ - r₁) * (r₃ * y₁ + r₁ * y₃)

/-- Sixth coefficient $V_6 = r_1^2 - r_3^2$ in the third-point line-pair factorization. -/
def fitV6 (r₁ r₃ : ℝ) : ℝ := r₁ ^ 2 - r₃ ^ 2

/-- Definitional unfolding of `fitV1`. -/
theorem fitV1_def (x₁ x₃ r₁ r₃ : ℝ) :
    fitV1 x₁ x₃ r₁ r₃ = (r₃ + r₁) * (r₃ * x₁ - r₁ * x₃) := rfl

/-- Definitional unfolding of `fitV2`. -/
theorem fitV2_def (y₁ y₃ r₁ r₃ : ℝ) :
    fitV2 y₁ y₃ r₁ r₃ = (r₃ + r₁) * (r₃ * y₁ - r₁ * y₃) := rfl

/-- Definitional unfolding of `fitV3`. -/
theorem fitV3_def (r₁ r₃ : ℝ) : fitV3 r₁ r₃ = r₁ ^ 2 - r₃ ^ 2 := rfl

/-- Definitional unfolding of `fitV4`. -/
theorem fitV4_def (x₁ x₃ r₁ r₃ : ℝ) :
    fitV4 x₁ x₃ r₁ r₃ = (r₃ - r₁) * (r₃ * x₁ + r₁ * x₃) := rfl

/-- Definitional unfolding of `fitV5`. -/
theorem fitV5_def (y₁ y₃ r₁ r₃ : ℝ) :
    fitV5 y₁ y₃ r₁ r₃ = (r₃ - r₁) * (r₃ * y₁ + r₁ * y₃) := rfl

/-- Definitional unfolding of `fitV6`. -/
theorem fitV6_def (r₁ r₃ : ℝ) : fitV6 r₁ r₃ = r₁ ^ 2 - r₃ ^ 2 := rfl

/-- First homogeneous line $\mathbf{v}_{123} = [V_1; V_2; V_3]$ from the third-point
factorization. -/
def fitVVec123 (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) : Fin 3 → ℝ :=
  ![fitV1 x₁ x₃ r₁ r₃, fitV2 y₁ y₃ r₁ r₃, fitV3 r₁ r₃]

/-- Second homogeneous line $\mathbf{v}_{456} = [V_4; V_5; V_6]$ from the third-point
factorization. -/
def fitVVec456 (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) : Fin 3 → ℝ :=
  ![fitV4 x₁ x₃ r₁ r₃, fitV5 y₁ y₃ r₁ r₃, fitV6 r₁ r₃]

/-- Definitional unfolding of `fitVVec123`. -/
theorem fitVVec123_def (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ = ![fitV1 x₁ x₃ r₁ r₃, fitV2 y₁ y₃ r₁ r₃, fitV3 r₁ r₃] := rfl

/-- Definitional unfolding of `fitVVec456`. -/
theorem fitVVec456_def (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ = ![fitV4 x₁ x₃ r₁ r₃, fitV5 y₁ y₃ r₁ r₃, fitV6 r₁ r₃] := rfl

/-- Zeroth coordinate of `fitVVec123`. -/
@[simp, grind =] theorem fitVVec123_apply_zero (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ 0 = fitV1 x₁ x₃ r₁ r₃ := rfl

/-- First coordinate of `fitVVec123`. -/
@[simp, grind =] theorem fitVVec123_apply_one (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ 1 = fitV2 y₁ y₃ r₁ r₃ := rfl

/-- Second coordinate of `fitVVec123`. -/
@[simp, grind =] theorem fitVVec123_apply_two (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ 2 = fitV3 r₁ r₃ := rfl

/-- Zeroth coordinate of `fitVVec456`. -/
@[simp, grind =] theorem fitVVec456_apply_zero (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ 0 = fitV4 x₁ x₃ r₁ r₃ := rfl

/-- First coordinate of `fitVVec456`. -/
@[simp, grind =] theorem fitVVec456_apply_one (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ 1 = fitV5 y₁ y₃ r₁ r₃ := rfl

/-- Second coordinate of `fitVVec456`. -/
@[simp, grind =] theorem fitVVec456_apply_two (x₁ y₁ x₃ y₃ r₁ r₃ : ℝ) :
    fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ 2 = fitV6 r₁ r₃ := rfl

/-- Line-pair factorization of the conic incidence quadratic form at the second point
`(x₂, y₂)` after substituting `fitZSq x₁ y₁ r₁ X Y`. -/
theorem focalConicMatrix_point2_factorization {x₁ y₁ x₂ y₂ r₁ r₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2) (hr₁ : r₁ ≠ 0)
    (X Y : ℝ) :
    let ξ : Fin 3 → ℝ := ![X, Y, 1]
    r₁ ^ 2 * (r₂ ^ 2 - r₁ ^ 2) *
        dotProduct (EuclideanGeometry.affineToProj !₂[x₂, y₂])
          ((focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)).mulVec
            (EuclideanGeometry.affineToProj !₂[x₂, y₂])) =
      -(dotProduct (fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂) ξ *
        dotProduct (fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂) ξ) := by
  dsimp only
  rw [dotProduct_affineToProj_focalConicMatrix, h2, fitZSq_add_sq_eq h1 hr₁ X Y]
  have hr₁_sq : r₁ ^ 2 ≠ 0 := pow_ne_zero 2 hr₁
  simp only [fitUVec123_def, fitUVec456_def, fitU1_def, fitU2_def, fitU3_def, fitU4_def,
    fitU5_def, fitU6_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  field_simp
  ring

/-- Line-pair factorization of the conic incidence quadratic form at the third point
`(x₃, y₃)` after substituting `fitZSq x₁ y₁ r₁ X Y`. -/
theorem focalConicMatrix_point3_factorization {x₁ y₁ x₃ y₃ r₁ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h3 : x₃ ^ 2 + y₃ ^ 2 = r₃ ^ 2) (hr₁ : r₁ ≠ 0)
    (X Y : ℝ) :
    let ξ : Fin 3 → ℝ := ![X, Y, 1]
    r₁ ^ 2 * (r₃ ^ 2 - r₁ ^ 2) *
        dotProduct (EuclideanGeometry.affineToProj !₂[x₃, y₃])
          ((focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)).mulVec
            (EuclideanGeometry.affineToProj !₂[x₃, y₃])) =
      -(dotProduct (fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃) ξ *
        dotProduct (fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃) ξ) :=
  focalConicMatrix_point2_factorization h1 h3 hr₁ X Y

/-- When `r₁ ≠ 0` and `r₂ ^ 2 ≠ r₁ ^ 2`, the second point `(x₂, y₂)` lies on
`focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)` iff `(X, Y, 1)` lies on one of the two lines
`fitUVec123` or `fitUVec456`. -/
theorem isOnConic_point2_iff_line_pair {x₁ y₁ x₂ y₂ r₁ r₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (hr₁ : r₁ ≠ 0) (hr₁₂ : r₂ ^ 2 ≠ r₁ ^ 2) (X Y : ℝ) :
    let ξ : Fin 3 → ℝ := ![X, Y, 1]
    EuclideanGeometry.IsOnConic (focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y))
        (EuclideanGeometry.affineToProj !₂[x₂, y₂]) ↔
      dotProduct (fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂) ξ = 0 ∨
        dotProduct (fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂) ξ = 0 := by
  dsimp only
  have hcoeff : r₁ ^ 2 * (r₂ ^ 2 - r₁ ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr₁) (sub_ne_zero.mpr hr₁₂)
  rw [EuclideanGeometry.isOnConic_iff, ← mul_eq_zero_iff_left hcoeff,
    focalConicMatrix_point2_factorization h1 h2 hr₁ X Y, neg_eq_zero, mul_eq_zero]

/-- When `r₁ ≠ 0` and `r₃ ^ 2 ≠ r₁ ^ 2`, the third point `(x₃, y₃)` lies on
`focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)` iff `(X, Y, 1)` lies on one of the two lines
`fitVVec123` or `fitVVec456`. -/
theorem isOnConic_point3_iff_line_pair {x₁ y₁ x₃ y₃ r₁ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h3 : x₃ ^ 2 + y₃ ^ 2 = r₃ ^ 2)
    (hr₁ : r₁ ≠ 0) (hr₁₃ : r₃ ^ 2 ≠ r₁ ^ 2) (X Y : ℝ) :
    let ξ : Fin 3 → ℝ := ![X, Y, 1]
    EuclideanGeometry.IsOnConic (focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y))
        (EuclideanGeometry.affineToProj !₂[x₃, y₃]) ↔
      dotProduct (fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃) ξ = 0 ∨
        dotProduct (fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃) ξ = 0 :=
  isOnConic_point2_iff_line_pair h1 h3 hr₁ hr₁₃ X Y

end AlgebraicConicFitting

/-! ### 2. Four Cross Products, Determinants, and Planar Coordinate Identities -/

section CrossProductsAndDeterminants

/-- Determinant $K_1$ of the $3 \times 3$ matrix with rows `(xᵢ, yᵢ, rᵢ)`. -/
def detK1 (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) : ℝ :=
  Matrix.det ![![x₁, y₁, r₁], ![x₂, y₂, r₂], ![x₃, y₃, r₃]]

/-- Determinant $K_2$ of the $3 \times 3$ matrix with rows `(xᵢ, yᵢ, 1)`. -/
def detK2 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  Matrix.det ![![x₁, y₁, 1], ![x₂, y₂, 1], ![x₃, y₃, 1]]

/-- Definitional unfolding of `detK1`. -/
theorem detK1_def (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ =
      Matrix.det ![![x₁, y₁, r₁], ![x₂, y₂, r₂], ![x₃, y₃, r₃]] := rfl

/-- Definitional unfolding of `detK2`. -/
theorem detK2_def (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    detK2 x₁ y₁ x₂ y₂ x₃ y₃ =
      Matrix.det ![![x₁, y₁, 1], ![x₂, y₂, 1], ![x₃, y₃, 1]] := rfl

/-- Explicit polynomial expansion of `detK1`. -/
theorem detK1_eq (x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ : ℝ) :
    detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ =
      r₁ * (x₂ * y₃ - x₃ * y₂) + r₂ * (x₃ * y₁ - x₁ * y₃) + r₃ * (x₁ * y₂ - x₂ * y₁) := by
  rw [detK1_def]
  change (Matrix.of ![![x₁, y₁, r₁], ![x₂, y₂, r₂], ![x₃, y₃, r₃]]).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Explicit polynomial expansion of `detK2`. -/
theorem detK2_eq (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    detK2 x₁ y₁ x₂ y₂ x₃ y₃ =
      (x₂ * y₃ - x₃ * y₂) + (x₃ * y₁ - x₁ * y₃) + (x₁ * y₂ - x₂ * y₁) := by
  rw [detK2_def]
  change (Matrix.of ![![x₁, y₁, 1], ![x₂, y₂, 1], ![x₃, y₃, 1]]).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Primary homogeneous cross product $\mathbf{u}_{123} \times \mathbf{v}_{123}$. -/
def fitCross123 (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) : Fin 3 → ℝ :=
  fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃

/-- Second homogeneous line-intersection cross product
$\mathbf{u}_{456} \times \mathbf{v}_{123}$. -/
def fitCross456_123 (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) : Fin 3 → ℝ :=
  fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃

/-- Third homogeneous line-intersection cross product
$\mathbf{u}_{123} \times \mathbf{v}_{456}$. -/
def fitCross123_456 (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) : Fin 3 → ℝ :=
  fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃

/-- Fourth homogeneous line-intersection cross product
$\mathbf{u}_{456} \times \mathbf{v}_{456}$. -/
def fitCross456_456 (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) : Fin 3 → ℝ :=
  fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃

/-- Definitional unfolding of `fitCross123`. -/
theorem fitCross123_def (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ := rfl

/-- Definitional unfolding of `fitCross456_123`. -/
theorem fitCross456_123_def (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec123 x₁ y₁ x₃ y₃ r₁ r₃ := rfl

/-- Definitional unfolding of `fitCross123_456`. -/
theorem fitCross123_456_def (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitUVec123 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ := rfl

/-- Definitional unfolding of `fitCross456_456`. -/
theorem fitCross456_456_def (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross456_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitUVec456 x₁ y₁ x₂ y₂ r₁ r₂ ⨯₃ fitVVec456 x₁ y₁ x₃ y₃ r₁ r₃ := rfl

/-- Zeroth coordinate of `fitCross123`. -/
@[simp, grind =] theorem fitCross123_apply_zero (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 =
      r₁ * (r₁ + r₂) * (r₁ + r₃) * ((r₂ - r₃) * y₁ + (r₃ - r₁) * y₂ + (r₁ - r₂) * y₃) := by
  simp only [fitCross123_def, cross_apply, fitUVec123_apply_one, fitUVec123_apply_two,
    fitVVec123_apply_one, fitVVec123_apply_two, fitU2_def, fitU3_def, fitV2_def, fitV3_def,
    Matrix.cons_val]
  ring

/-- First coordinate of `fitCross123`. -/
@[simp, grind =] theorem fitCross123_apply_one (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 =
      -r₁ * (r₁ + r₂) * (r₁ + r₃) * ((r₂ - r₃) * x₁ + (r₃ - r₁) * x₂ + (r₁ - r₂) * x₃) := by
  simp only [fitCross123_def, cross_apply, fitUVec123_apply_two, fitUVec123_apply_zero,
    fitVVec123_apply_two, fitVVec123_apply_zero, fitU3_def, fitU1_def, fitV3_def, fitV1_def,
    Matrix.cons_val]
  ring

/-- Second coordinate of `fitCross123`. -/
@[simp, grind =] theorem fitCross123_apply_two (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 =
      r₁ * (r₁ + r₂) * (r₁ + r₃) * detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ := by
  rw [detK1_eq]
  simp only [fitCross123_def, cross_apply, fitUVec123_apply_zero, fitUVec123_apply_one,
    fitVVec123_apply_zero, fitVVec123_apply_one, fitU1_def, fitU2_def, fitV1_def, fitV2_def,
    Matrix.cons_val]
  ring

/-- `fitCross456_123` equals `fitCross123` with `r₂` negated. -/
theorem fitCross456_123_eq (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross456_123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) r₃ := by
  ext i
  simp only [fitCross456_123_def, fitCross123_def, cross_apply, fitUVec456_apply_zero,
    fitUVec456_apply_one, fitUVec456_apply_two, fitUVec123_apply_zero, fitUVec123_apply_one,
    fitUVec123_apply_two, fitVVec123_apply_zero, fitVVec123_apply_one, fitVVec123_apply_two,
    fitU1_def, fitU2_def, fitU3_def, fitU4_def, fitU5_def, fitU6_def, fitV1_def, fitV2_def,
    fitV3_def]
  fin_cases i <;> dsimp <;> ring

/-- `fitCross123_456` equals `fitCross123` with `r₃` negated. -/
theorem fitCross123_456_eq (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross123_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ (-r₃) := by
  ext i
  simp only [fitCross123_456_def, fitCross123_def, cross_apply, fitUVec123_apply_zero,
    fitUVec123_apply_one, fitUVec123_apply_two, fitVVec123_apply_zero, fitVVec123_apply_one,
    fitVVec123_apply_two, fitVVec456_apply_zero, fitVVec456_apply_one, fitVVec456_apply_two,
    fitU1_def, fitU2_def, fitU3_def, fitV1_def, fitV2_def, fitV3_def, fitV4_def, fitV5_def,
    fitV6_def]
  fin_cases i <;> dsimp <;> ring

/-- `fitCross456_456` equals `fitCross123` with both `r₂` and `r₃` negated. -/
theorem fitCross456_456_eq (x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ) :
    fitCross456_456 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ =
      fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ (-r₂) (-r₃) := by
  ext i
  simp only [fitCross456_456_def, fitCross123_def, cross_apply, fitUVec456_apply_zero,
    fitUVec456_apply_one, fitUVec456_apply_two, fitUVec123_apply_zero, fitUVec123_apply_one,
    fitUVec123_apply_two, fitVVec123_apply_zero, fitVVec123_apply_one, fitVVec123_apply_two,
    fitVVec456_apply_zero, fitVVec456_apply_one, fitVVec456_apply_two, fitU1_def, fitU2_def,
    fitU3_def, fitU4_def, fitU5_def, fitU6_def, fitV1_def, fitV2_def, fitV3_def, fitV4_def,
    fitV5_def, fitV6_def]
  fin_cases i <;> simp <;> ring

/-- Nonvanishing criterion for the third homogeneous coordinate `fitCross123 ... 2`. -/
theorem fitCross123_two_ne_zero {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₁₂ : r₁ + r₂ ≠ 0) (hr₁₃ : r₁ + r₃ ≠ 0)
    (hK₁ : detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0 := by
  rw [fitCross123_apply_two]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr₁ hr₁₂) hr₁₃) hK₁

/-- If `fitCross123 ... 2 ≠ 0`, then `r₁ ≠ 0`. -/
theorem left_ne_zero_of_fitCross123_two_ne_zero {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) : r₁ ≠ 0 := by
  rw [fitCross123_apply_two] at hs2
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs2))

/-- If `fitCross123 ... 2 ≠ 0`, then `detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0`. -/
theorem detK1_ne_zero_of_fitCross123_two_ne_zero {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 := by
  rw [fitCross123_apply_two] at hs2
  exact right_ne_zero_of_mul hs2

private lemma fitCross123_div_zero {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 =
      ((r₂ - r₃) * y₁ + (r₃ - r₁) * y₂ + (r₁ - r₂) * y₃) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ := by
  rw [fitCross123_apply_two] at hs2
  rw [fitCross123_apply_zero, fitCross123_apply_two]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hs2)

private lemma fitCross123_div_one {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 =
      -((r₂ - r₃) * x₁ + (r₃ - r₁) * x₂ + (r₁ - r₂) * x₃) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ := by
  rw [fitCross123_apply_two] at hs2
  rw [fitCross123_apply_one, fitCross123_apply_two,
    show -r₁ * (r₁ + r₂) * (r₁ + r₃) *
        ((r₂ - r₃) * x₁ + (r₃ - r₁) * x₂ + (r₁ - r₂) * x₃) =
      (r₁ * (r₁ + r₂) * (r₁ + r₃)) *
        -((r₂ - r₃) * x₁ + (r₃ - r₁) * x₂ + (r₁ - r₂) * x₃) by ring]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hs2)

private lemma fitCross123_coord_aux {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) (x y r : ℝ)
    (h : x * ((r₂ - r₃) * y₁ + (r₃ - r₁) * y₂ + (r₁ - r₂) * y₃) -
        y * ((r₂ - r₃) * x₁ + (r₃ - r₁) * x₂ + (r₁ - r₂) * x₃) =
      detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ - detK2 x₁ y₁ x₂ y₂ x₃ y₃ * r) :
    x * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) +
      y * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) =
      (detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ - detK2 x₁ y₁ x₂ y₂ x₃ y₃ * r) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ := by
  rw [fitCross123_div_zero hs2, fitCross123_div_one hs2, ← h]
  ring

/-- First planar coordinate identity `x₁ * X + y₁ * Y = (K₁ - K₂ * r₁) / K₁`. -/
theorem fitCross123_coord_eq_one {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    x₁ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) +
      y₁ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) =
      (detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ - detK2 x₁ y₁ x₂ y₂ x₃ y₃ * r₁) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ :=
  fitCross123_coord_aux hs2 x₁ y₁ r₁ (by rw [detK1_eq, detK2_eq]; ring)

/-- Second planar coordinate identity `x₂ * X + y₂ * Y = (K₁ - K₂ * r₂) / K₁`. -/
theorem fitCross123_coord_eq_two {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    x₂ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) +
      y₂ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) =
      (detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ - detK2 x₁ y₁ x₂ y₂ x₃ y₃ * r₂) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ :=
  fitCross123_coord_aux hs2 x₂ y₂ r₂ (by rw [detK1_eq, detK2_eq]; ring)

/-- Third planar coordinate identity `x₃ * X + y₃ * Y = (K₁ - K₂ * r₃) / K₁`. -/
theorem fitCross123_coord_eq_three {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    x₃ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) +
      y₃ * (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) =
      (detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ - detK2 x₁ y₁ x₂ y₂ x₃ y₃ * r₃) /
        detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ :=
  fitCross123_coord_aux hs2 x₃ y₃ r₃ (by rw [detK1_eq, detK2_eq]; ring)

/-- Determinant ratio identity `X ^ 2 + Y ^ 2 + fitZSq x₁ y₁ r₁ X Y = (K₂ / K₁) ^ 2` when
`x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2` and `fitCross123 ... 2 ≠ 0`. -/
theorem fitCross123_add_fitZSq_eq {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2)
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) ^ 2 +
      (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
        fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) ^ 2 +
      fitZSq x₁ y₁ r₁
        (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 0 /
          fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2)
        (fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 1 /
          fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2) =
      (detK2 x₁ y₁ x₂ y₂ x₃ y₃ / detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃) ^ 2 := by
  have hr₁ : r₁ ≠ 0 := left_ne_zero_of_fitCross123_two_ne_zero hs2
  have hK₁ : detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 :=
    detK1_ne_zero_of_fitCross123_two_ne_zero hs2
  rw [fitZSq_add_sq_eq h1 hr₁, mul_comm _ x₁, mul_comm _ y₁, fitCross123_coord_eq_one hs2]
  field_simp
  ring

/-- All three planar points `(x₁, y₁)`, `(x₂, y₂)`, `(x₃, y₃)` lie on the fitted focal conic when
`xᵢ ^ 2 + yᵢ ^ 2 = rᵢ ^ 2` and `fitCross123 ... 2 ≠ 0`. -/
theorem fitCross123_isOnConic_all {x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2)
    (h3 : x₃ ^ 2 + y₃ ^ 2 = r₃ ^ 2)
    (hs2 : fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃ 2 ≠ 0) :
    let s := fitCross123 x₁ y₁ x₂ y₂ x₃ y₃ r₁ r₂ r₃
    let X := s 0 / s 2
    let Y := s 1 / s 2
    let M := focalConicMatrix X Y (fitZSq x₁ y₁ r₁ X Y)
    EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj !₂[x₁, y₁]) ∧
      EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj !₂[x₂, y₂]) ∧
      EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj !₂[x₃, y₃]) := by
  dsimp only
  have hr₁ : r₁ ≠ 0 := left_ne_zero_of_fitCross123_two_ne_zero hs2
  have hK₁ : detK1 x₁ y₁ r₁ x₂ y₂ r₂ x₃ y₃ r₃ ≠ 0 :=
    detK1_ne_zero_of_fitCross123_two_ne_zero hs2
  have hsum := fitCross123_add_fitZSq_eq h1 hs2
  refine ⟨isOnConic_focalConicMatrix_fitZSq h1 hr₁ _ _, ?_, ?_⟩
  · rw [isOnConic_focalConicMatrix_affineToProj_iff, h2, hsum, mul_comm _ x₂, mul_comm _ y₂,
      fitCross123_coord_eq_two hs2]
    field_simp
    ring
  · rw [isOnConic_focalConicMatrix_affineToProj_iff, h3, hsum, mul_comm _ x₃, mul_comm _ y₃,
      fitCross123_coord_eq_three hs2]
    field_simp
    ring

end CrossProductsAndDeterminants

/-! ### 3. End-to-End Algebraic Gibbs Algorithm -/

section AlgorithmSummary

/-- Homogeneous cross product $\mathbf{s} = \mathbf{u}_{123} \times \mathbf{v}_{123}$
constructed directly from three 3D position vectors `r₁`, `r₂`, `r₃`. -/
def algCrossS (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  let p₁ := orbitPlaneCoords r₁ r₂ r₁
  let p₂ := orbitPlaneCoords r₁ r₂ r₂
  let p₃ := orbitPlaneCoords r₁ r₂ r₃
  fitCross123 (p₁ 0) (p₁ 1) (p₂ 0) (p₂ 1) (p₃ 0) (p₃ 1) ‖r₁‖ ‖r₂‖ ‖r₃‖

/-- Algebraic conic parameter $X = s_0 / s_2$ from three 3D position vectors. -/
def algParamX (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  algCrossS r₁ r₂ r₃ 0 / algCrossS r₁ r₂ r₃ 2

/-- Algebraic conic parameter $Y = s_1 / s_2$ from three 3D position vectors. -/
def algParamY (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  algCrossS r₁ r₂ r₃ 1 / algCrossS r₁ r₂ r₃ 2

/-- Algebraic conic parameter $Z^2$ extracted from the first position vector and `(X, Y)`. -/
def algParamZSq (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let p₁ := orbitPlaneCoords r₁ r₂ r₁
  fitZSq (p₁ 0) (p₁ 1) ‖r₁‖ (algParamX r₁ r₂ r₃) (algParamY r₁ r₂ r₃)

/-- Focus-at-origin $3 \times 3$ projective conic matrix produced by the algebraic Gibbs
algorithm. -/
def algConicMatrix (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  focalConicMatrix (algParamX r₁ r₂ r₃) (algParamY r₁ r₂ r₃) (algParamZSq r₁ r₂ r₃)

/-- Repaired algebraic periapsis unit direction vector
$\hat{\mathbf{p}} = (X^2 + Y^2)^{-1/2} \mathbf{T}^N_I [X; Y; 0]$ in the inertial frame. -/
def algPeriapsisDir (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) :=
  let X := algParamX r₁ r₂ r₃
  let Y := algParamY r₁ r₂ r₃
  Real.sqrt (X ^ 2 + Y ^ 2)⁻¹ •
    WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h).1.mulVec ![X, Y, 0])

/-- Printed algebraic periapsis direction vector from the algorithm summary, which writes
$(X^2 + Y^2)^{-1}$ without the square root. -/
def algPeriapsisDirPrinted (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) :=
  let X := algParamX r₁ r₂ r₃
  let Y := algParamY r₁ r₂ r₃
  (X ^ 2 + Y ^ 2)⁻¹ •
    WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h).1.mulVec ![X, Y, 0])

/-- Algebraic semi-latus rectum $p = (X^2 + Y^2 + Z^2)^{-1/2}$. -/
def algSemiLatusRectum (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let X := algParamX r₁ r₂ r₃
  let Y := algParamY r₁ r₂ r₃
  let Z₂ := algParamZSq r₁ r₂ r₃
  1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂)

/-- Algebraic eccentricity $e = \sqrt{(X^2 + Y^2) / (X^2 + Y^2 + Z^2)}$. -/
def algEccentricity (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let X := algParamX r₁ r₂ r₃
  let Y := algParamY r₁ r₂ r₃
  let Z₂ := algParamZSq r₁ r₂ r₃
  Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂))

/-- Algebraic semi-major axis $a = \sqrt{X^2 + Y^2 + Z^2} / Z^2$. -/
def algSemiMajorAxis (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let X := algParamX r₁ r₂ r₃
  let Y := algParamY r₁ r₂ r₃
  let Z₂ := algParamZSq r₁ r₂ r₃
  Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) / Z₂

/-- Algebraic semi-minor axis $b = 1 / \sqrt{Z^2}$. -/
def algSemiMinorAxis (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / Real.sqrt (algParamZSq r₁ r₂ r₃)

/-- Definitional unfolding of `algCrossS`. -/
theorem algCrossS_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algCrossS r₁ r₂ r₃ =
      let p₁ := orbitPlaneCoords r₁ r₂ r₁
      let p₂ := orbitPlaneCoords r₁ r₂ r₂
      let p₃ := orbitPlaneCoords r₁ r₂ r₃
      fitCross123 (p₁ 0) (p₁ 1) (p₂ 0) (p₂ 1) (p₃ 0) (p₃ 1) ‖r₁‖ ‖r₂‖ ‖r₃‖ := rfl

/-- Definitional unfolding of `algParamX`. -/
theorem algParamX_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algParamX r₁ r₂ r₃ = algCrossS r₁ r₂ r₃ 0 / algCrossS r₁ r₂ r₃ 2 := rfl

/-- Definitional unfolding of `algParamY`. -/
theorem algParamY_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algParamY r₁ r₂ r₃ = algCrossS r₁ r₂ r₃ 1 / algCrossS r₁ r₂ r₃ 2 := rfl

/-- Definitional unfolding of `algParamZSq`. -/
theorem algParamZSq_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algParamZSq r₁ r₂ r₃ =
      let p₁ := orbitPlaneCoords r₁ r₂ r₁
      fitZSq (p₁ 0) (p₁ 1) ‖r₁‖ (algParamX r₁ r₂ r₃) (algParamY r₁ r₂ r₃) := rfl

/-- Definitional unfolding of `algConicMatrix`. -/
theorem algConicMatrix_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algConicMatrix r₁ r₂ r₃ =
      focalConicMatrix (algParamX r₁ r₂ r₃) (algParamY r₁ r₂ r₃) (algParamZSq r₁ r₂ r₃) := rfl

/-- Definitional unfolding of `algPeriapsisDir`. -/
theorem algPeriapsisDir_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) (h : cross3 r₁ r₂ ≠ 0) :
    algPeriapsisDir r₁ r₂ r₃ h =
      let X := algParamX r₁ r₂ r₃
      let Y := algParamY r₁ r₂ r₃
      Real.sqrt (X ^ 2 + Y ^ 2)⁻¹ •
        WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h).1.mulVec ![X, Y, 0]) := rfl

/-- Definitional unfolding of `algPeriapsisDirPrinted`. -/
theorem algPeriapsisDirPrinted_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3))
    (h : cross3 r₁ r₂ ≠ 0) :
    algPeriapsisDirPrinted r₁ r₂ r₃ h =
      let X := algParamX r₁ r₂ r₃
      let Y := algParamY r₁ r₂ r₃
      (X ^ 2 + Y ^ 2)⁻¹ •
        WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h).1.mulVec ![X, Y, 0]) := rfl

/-- Definitional unfolding of `algSemiLatusRectum`. -/
theorem algSemiLatusRectum_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algSemiLatusRectum r₁ r₂ r₃ =
      let X := algParamX r₁ r₂ r₃
      let Y := algParamY r₁ r₂ r₃
      let Z₂ := algParamZSq r₁ r₂ r₃
      1 / Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) := rfl

/-- Definitional unfolding of `algEccentricity`. -/
theorem algEccentricity_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algEccentricity r₁ r₂ r₃ =
      let X := algParamX r₁ r₂ r₃
      let Y := algParamY r₁ r₂ r₃
      let Z₂ := algParamZSq r₁ r₂ r₃
      Real.sqrt ((X ^ 2 + Y ^ 2) / (X ^ 2 + Y ^ 2 + Z₂)) := rfl

/-- Definitional unfolding of `algSemiMajorAxis`. -/
theorem algSemiMajorAxis_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algSemiMajorAxis r₁ r₂ r₃ =
      let X := algParamX r₁ r₂ r₃
      let Y := algParamY r₁ r₂ r₃
      let Z₂ := algParamZSq r₁ r₂ r₃
      Real.sqrt (X ^ 2 + Y ^ 2 + Z₂) / Z₂ := rfl

/-- Definitional unfolding of `algSemiMinorAxis`. -/
theorem algSemiMinorAxis_def (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) :
    algSemiMinorAxis r₁ r₂ r₃ = 1 / Real.sqrt (algParamZSq r₁ r₂ r₃) := rfl

/-- For any coplanar triple `r₁, r₂, r₃` with `cross3 r₁ r₂ ≠ 0` and `algCrossS r₁ r₂ r₃ 2 ≠ 0`,
all three orbit-plane projected points lie on `algConicMatrix r₁ r₂ r₃`. -/
theorem isOnConic_algConicMatrix_all {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₁)) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₂)) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₃)) := by
  have h1 : (orbitPlaneCoords r₁ r₂ r₁ 0) ^ 2 + (orbitPlaneCoords r₁ r₂ r₁ 1) ^ 2 =
      ‖r₁‖ ^ 2 :=
    norm_sq_orbitPlaneCoords h12 (inner_orbitNormal_left r₁ r₂)
  have h2 : (orbitPlaneCoords r₁ r₂ r₂ 0) ^ 2 + (orbitPlaneCoords r₁ r₂ r₂ 1) ^ 2 =
      ‖r₂‖ ^ 2 :=
    norm_sq_orbitPlaneCoords h12 (inner_orbitNormal_right r₁ r₂)
  have h3 : (orbitPlaneCoords r₁ r₂ r₃ 0) ^ 2 + (orbitPlaneCoords r₁ r₂ r₃ 1) ^ 2 =
      ‖r₃‖ ^ 2 :=
    norm_sq_orbitPlaneCoords h12 (inner_orbitNormal_third hcoplanar)
  have hall := fitCross123_isOnConic_all h1 h2 h3 hs3
  have hp1 : (!₂[orbitPlaneCoords r₁ r₂ r₁ 0, orbitPlaneCoords r₁ r₂ r₁ 1] :
      EuclideanSpace ℝ (Fin 2)) = orbitPlaneCoords r₁ r₂ r₁ := by
    ext i; fin_cases i <;> rfl
  have hp2 : (!₂[orbitPlaneCoords r₁ r₂ r₂ 0, orbitPlaneCoords r₁ r₂ r₂ 1] :
      EuclideanSpace ℝ (Fin 2)) = orbitPlaneCoords r₁ r₂ r₂ := by
    ext i; fin_cases i <;> rfl
  have hp3 : (!₂[orbitPlaneCoords r₁ r₂ r₃ 0, orbitPlaneCoords r₁ r₂ r₃ 1] :
      EuclideanSpace ℝ (Fin 2)) = orbitPlaneCoords r₁ r₂ r₃ := by
    ext i; fin_cases i <;> rfl
  rw [hp1, hp2, hp3] at hall
  simpa only [algConicMatrix_def, algParamX_def, algParamY_def, algParamZSq_def,
    algCrossS_def] using hall

end AlgorithmSummary

/-! ### 4. Equivalence Between Classical Gibbs and Algebraic Solutions -/

section ClassicalGibbsEquivalence

private lemma attitudeMatrixItoN_mul_NtoI {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) :
    (attitudeMatrixItoN r₁ r₂ h12).1 * (attitudeMatrixNtoI r₁ r₂ h12).1 = 1 := by
  have horth : (attitudeMatrixNtoI r₁ r₂ h12).1ᵀ * (attitudeMatrixNtoI r₁ r₂ h12).1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp (attitudeMatrixNtoI r₁ r₂ h12).2.1
  have htr : (attitudeMatrixNtoI r₁ r₂ h12).1ᵀ = (attitudeMatrixItoN r₁ r₂ h12).1 := by
    have hw := (orbitFrame_orthonormal h12).2.2.2.2.2
    ext i j
    rw [Matrix.transpose_apply, coe_attitudeMatrixNtoI, coe_attitudeMatrixItoN]
    simp only [Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, ← ofLp_cross3, hw]
  rwa [htr] at horth

private lemma eq_orbitPlaneCoords_smul {r₁ r₂ r : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) (hr : ⟪orbitNormal r₁ r₂, r⟫_ℝ = 0) :
    r = orbitPlaneCoords r₁ r₂ r 0 • orbitFrameE1 r₁ r₂ +
      orbitPlaneCoords r₁ r₂ r 1 • orbitFrameE2 r₁ r₂ := by
  rw [WithLp.ext_iff, ← attitudeMatrixItoN_mulVec_plane h12,
    ← attitudeMatrixNtoI_mulVec_of_inner_eq_zero h12 hr, Matrix.mulVec_mulVec,
    attitudeMatrixItoN_mul_NtoI h12, Matrix.one_mulVec]

private lemma cross3_orbitPlane_eq {r₁ r₂ u v : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0)
    (hu : ⟪orbitNormal r₁ r₂, u⟫_ℝ = 0) (hv : ⟪orbitNormal r₁ r₂, v⟫_ℝ = 0) :
    cross3 u v =
      (orbitPlaneCoords r₁ r₂ u 0 * orbitPlaneCoords r₁ r₂ v 1 -
        orbitPlaneCoords r₁ r₂ u 1 * orbitPlaneCoords r₁ r₂ v 0) • orbitNormal r₁ r₂ := by
  have hue := eq_orbitPlaneCoords_smul h12 hu
  have hve := eq_orbitPlaneCoords_smul h12 hv
  have hw := (orbitFrame_orthonormal h12).2.2.2.2.2
  conv_lhs => rw [hue, hve]
  rw [cross3_add_left, cross3_add_right, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_self, cross3_self,
    ← cross3_anticomm (orbitFrameE1 r₁ r₂) (orbitFrameE2 r₁ r₂), hw]
  module

private lemma cross3_orbitFrameE1_orbitNormal {r₁ r₂ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) :
    cross3 (orbitFrameE1 r₁ r₂) (orbitNormal r₁ r₂) = -orbitFrameE2 r₁ r₂ := by
  have hw := norm_orbitNormal h12
  have he2w := (orbitFrame_orthonormal h12).2.2.2.2.1
  rw [orbitFrameE1_def, cross3_cross3_left, real_inner_self_eq_norm_sq, he2w, hw]
  module

private lemma algScale_ne_zero {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) :
    ‖r₁‖ * (‖r₁‖ + ‖r₂‖) * (‖r₁‖ + ‖r₃‖) ≠ 0 := by
  have hr1 : 0 < ‖r₁‖ := norm_pos_iff.mpr (left_ne_zero_of_cross3_ne_zero h12)
  have hr2 : 0 < ‖r₂‖ := norm_pos_iff.mpr (right_ne_zero_of_cross3_ne_zero h12)
  have hr3 : 0 ≤ ‖r₃‖ := norm_nonneg r₃
  positivity

/-- Expresses the classical Gibbs vector $\mathbf{N}$ as `detK1` times `orbitNormal r₁ r₂`. -/
theorem gibbsN_eq_detK1_smul_orbitNormal {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    gibbsN r₁ r₂ r₃ =
      detK1 (p₁ 0) (p₁ 1) ‖r₁‖ (p₂ 0) (p₂ 1) ‖r₂‖ (p₃ 0) (p₃ 1) ‖r₃‖ •
        orbitNormal r₁ r₂ := by
  dsimp only
  have hw1 := inner_orbitNormal_left r₁ r₂
  have hw2 := inner_orbitNormal_right r₁ r₂
  have hw3 := inner_orbitNormal_third hcoplanar
  rw [gibbsN_def, cross3_orbitPlane_eq h12 hw2 hw3, cross3_orbitPlane_eq h12 hw3 hw1,
    cross3_orbitPlane_eq h12 hw1 hw2, detK1_eq]
  module

/-- Euclidean norm of `gibbsN r₁ r₂ r₃` equals `|detK1 ...|`. -/
theorem norm_gibbsN_eq_abs_detK1 {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    ‖gibbsN r₁ r₂ r₃‖ =
      |detK1 (p₁ 0) (p₁ 1) ‖r₁‖ (p₂ 0) (p₂ 1) ‖r₂‖ (p₃ 0) (p₃ 1) ‖r₃‖| := by
  dsimp only
  rw [gibbsN_eq_detK1_smul_orbitNormal hcoplanar h12, norm_smul, Real.norm_eq_abs,
    norm_orbitNormal h12, mul_one]

/-- Expresses the classical Gibbs vector $\mathbf{D}$ as `detK2` times `orbitNormal r₁ r₂`. -/
theorem gibbsD_eq_detK2_smul_orbitNormal {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    gibbsD r₁ r₂ r₃ =
      detK2 (p₁ 0) (p₁ 1) (p₂ 0) (p₂ 1) (p₃ 0) (p₃ 1) • orbitNormal r₁ r₂ := by
  dsimp only
  have hw1 := inner_orbitNormal_left r₁ r₂
  have hw2 := inner_orbitNormal_right r₁ r₂
  have hw3 := inner_orbitNormal_third hcoplanar
  rw [gibbsD_def, cross3_orbitPlane_eq h12 hw1 hw2, cross3_orbitPlane_eq h12 hw2 hw3,
    cross3_orbitPlane_eq h12 hw3 hw1, detK2_eq]
  module

/-- Euclidean norm of `gibbsD r₁ r₂ r₃` equals `|detK2 ...|`. -/
theorem norm_gibbsD_eq_abs_detK2 {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    ‖gibbsD r₁ r₂ r₃‖ = |detK2 (p₁ 0) (p₁ 1) (p₂ 0) (p₂ 1) (p₃ 0) (p₃ 1)| := by
  dsimp only
  rw [gibbsD_eq_detK2_smul_orbitNormal hcoplanar h12, norm_smul, Real.norm_eq_abs,
    norm_orbitNormal h12, mul_one]

/-- Expresses the classical Gibbs eccentricity vector $\mathbf{S}$ in the orbit-plane basis
`(orbitFrameE1 r₁ r₂, orbitFrameE2 r₁ r₂)`. -/
theorem gibbsS_eq_orbitFrame {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    gibbsS r₁ r₂ r₃ =
      ((‖r₂‖ - ‖r₃‖) * p₁ 0 + (‖r₃‖ - ‖r₁‖) * p₂ 0 + (‖r₁‖ - ‖r₂‖) * p₃ 0) •
          orbitFrameE1 r₁ r₂ +
        ((‖r₂‖ - ‖r₃‖) * p₁ 1 + (‖r₃‖ - ‖r₁‖) * p₂ 1 + (‖r₁‖ - ‖r₂‖) * p₃ 1) •
          orbitFrameE2 r₁ r₂ := by
  dsimp only
  have hr1 := eq_orbitPlaneCoords_smul h12 (inner_orbitNormal_left r₁ r₂)
  have hr2 := eq_orbitPlaneCoords_smul h12 (inner_orbitNormal_right r₁ r₂)
  have hr3 := eq_orbitPlaneCoords_smul h12 (inner_orbitNormal_third hcoplanar)
  rw [gibbsS_def, show (‖r₂‖ - ‖r₃‖) • r₁ + (‖r₃‖ - ‖r₁‖) • r₂ + (‖r₁‖ - ‖r₂‖) • r₃ =
      (‖r₂‖ - ‖r₃‖) • (orbitPlaneCoords r₁ r₂ r₁ 0 • orbitFrameE1 r₁ r₂ +
          orbitPlaneCoords r₁ r₂ r₁ 1 • orbitFrameE2 r₁ r₂) +
        (‖r₃‖ - ‖r₁‖) • (orbitPlaneCoords r₁ r₂ r₂ 0 • orbitFrameE1 r₁ r₂ +
          orbitPlaneCoords r₁ r₂ r₂ 1 • orbitFrameE2 r₁ r₂) +
        (‖r₁‖ - ‖r₂‖) • (orbitPlaneCoords r₁ r₂ r₃ 0 • orbitFrameE1 r₁ r₂ +
          orbitPlaneCoords r₁ r₂ r₃ 1 • orbitFrameE2 r₁ r₂) by
    rw [← hr1, ← hr2, ← hr3]]
  module

/-- Squared Euclidean norm of `gibbsS r₁ r₂ r₃` in orbit-plane coordinates. -/
theorem norm_sq_gibbsS_eq {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    ‖gibbsS r₁ r₂ r₃‖ ^ 2 =
      ((‖r₂‖ - ‖r₃‖) * p₁ 0 + (‖r₃‖ - ‖r₁‖) * p₂ 0 + (‖r₁‖ - ‖r₂‖) * p₃ 0) ^ 2 +
        ((‖r₂‖ - ‖r₃‖) * p₁ 1 + (‖r₃‖ - ‖r₁‖) * p₂ 1 + (‖r₁‖ - ‖r₂‖) * p₃ 1) ^ 2 := by
  dsimp only
  obtain ⟨he1, he2, he12, _⟩ := orbitFrame_orthonormal h12
  have he21 : ⟪orbitFrameE2 r₁ r₂, orbitFrameE1 r₁ r₂⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact he12
  rw [← real_inner_self_eq_norm_sq, gibbsS_eq_orbitFrame hcoplanar h12]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, he1, he2, he12, he21, mul_one, mul_zero, one_pow, add_zero,
    zero_add]
  ring

private lemma algParamX_eq_div_detK1 {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    algParamX r₁ r₂ r₃ =
      ((‖r₂‖ - ‖r₃‖) * p₁ 1 + (‖r₃‖ - ‖r₁‖) * p₂ 1 + (‖r₁‖ - ‖r₂‖) * p₃ 1) /
        detK1 (p₁ 0) (p₁ 1) ‖r₁‖ (p₂ 0) (p₂ 1) ‖r₂‖ (p₃ 0) (p₃ 1) ‖r₃‖ := by
  dsimp only
  rw [algParamX_def, algCrossS_def, fitCross123_apply_zero, fitCross123_apply_two]
  exact mul_div_mul_left _ _ (algScale_ne_zero h12)

private lemma algParamY_eq_neg_div_detK1 {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (h12 : cross3 r₁ r₂ ≠ 0) :
    let p₁ := orbitPlaneCoords r₁ r₂ r₁
    let p₂ := orbitPlaneCoords r₁ r₂ r₂
    let p₃ := orbitPlaneCoords r₁ r₂ r₃
    algParamY r₁ r₂ r₃ =
      -((‖r₂‖ - ‖r₃‖) * p₁ 0 + (‖r₃‖ - ‖r₁‖) * p₂ 0 + (‖r₁‖ - ‖r₂‖) * p₃ 0) /
        detK1 (p₁ 0) (p₁ 1) ‖r₁‖ (p₂ 0) (p₂ 1) ‖r₂‖ (p₃ 0) (p₃ 1) ‖r₃‖ := by
  dsimp only
  rw [algParamY_def, algCrossS_def, fitCross123_apply_one, fitCross123_apply_two,
    show -‖r₁‖ * (‖r₁‖ + ‖r₂‖) * (‖r₁‖ + ‖r₃‖) *
        ((‖r₂‖ - ‖r₃‖) * orbitPlaneCoords r₁ r₂ r₁ 0 +
          (‖r₃‖ - ‖r₁‖) * orbitPlaneCoords r₁ r₂ r₂ 0 +
          (‖r₁‖ - ‖r₂‖) * orbitPlaneCoords r₁ r₂ r₃ 0) =
      (‖r₁‖ * (‖r₁‖ + ‖r₂‖) * (‖r₁‖ + ‖r₃‖)) *
        -((‖r₂‖ - ‖r₃‖) * orbitPlaneCoords r₁ r₂ r₁ 0 +
          (‖r₃‖ - ‖r₁‖) * orbitPlaneCoords r₁ r₂ r₂ 0 +
          (‖r₁‖ - ‖r₂‖) * orbitPlaneCoords r₁ r₂ r₃ 0) by ring]
  exact mul_div_mul_left _ _ (algScale_ne_zero h12)

/-- Relates the inertial transformation of `![algParamX, algParamY, 0]` to
`cross3 (gibbsS r₁ r₂ r₃) (gibbsN r₁ r₂ r₃)`. -/
theorem attitudeMatrixItoN_mulVec_algXY_eq {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h12).1.mulVec
        ![algParamX r₁ r₂ r₃, algParamY r₁ r₂ r₃, 0]) =
      (‖gibbsN r₁ r₂ r₃‖ ^ 2)⁻¹ • cross3 (gibbsS r₁ r₂ r₃) (gibbsN r₁ r₂ r₃) := by
  have hplane : WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h12).1.mulVec
      ![algParamX r₁ r₂ r₃, algParamY r₁ r₂ r₃, 0]) =
      algParamX r₁ r₂ r₃ • orbitFrameE1 r₁ r₂ + algParamY r₁ r₂ r₃ • orbitFrameE2 r₁ r₂ := by
    rw [WithLp.ext_iff]
    exact attitudeMatrixItoN_mulVec_plane h12 _ _
  have hcross : cross3 (gibbsS r₁ r₂ r₃) (gibbsN r₁ r₂ r₃) =
      detK1 (orbitPlaneCoords r₁ r₂ r₁ 0) (orbitPlaneCoords r₁ r₂ r₁ 1) ‖r₁‖
        (orbitPlaneCoords r₁ r₂ r₂ 0) (orbitPlaneCoords r₁ r₂ r₂ 1) ‖r₂‖
        (orbitPlaneCoords r₁ r₂ r₃ 0) (orbitPlaneCoords r₁ r₂ r₃ 1) ‖r₃‖ •
        (((‖r₂‖ - ‖r₃‖) * orbitPlaneCoords r₁ r₂ r₁ 1 +
            (‖r₃‖ - ‖r₁‖) * orbitPlaneCoords r₁ r₂ r₂ 1 +
            (‖r₁‖ - ‖r₂‖) * orbitPlaneCoords r₁ r₂ r₃ 1) • orbitFrameE1 r₁ r₂ -
          ((‖r₂‖ - ‖r₃‖) * orbitPlaneCoords r₁ r₂ r₁ 0 +
            (‖r₃‖ - ‖r₁‖) * orbitPlaneCoords r₁ r₂ r₂ 0 +
            (‖r₁‖ - ‖r₂‖) * orbitPlaneCoords r₁ r₂ r₃ 0) • orbitFrameE2 r₁ r₂) := by
    rw [gibbsS_eq_orbitFrame hcoplanar h12, gibbsN_eq_detK1_smul_orbitNormal hcoplanar h12,
      cross3_add_left, cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
      cross3_orbitFrameE1_orbitNormal h12, orbitFrameE1_def]
    module
  rw [hplane, hcross, norm_gibbsN_eq_abs_detK1 hcoplanar h12, sq_abs,
    algParamX_eq_div_detK1 h12, algParamY_eq_neg_div_detK1 h12]
  set K₁ := detK1 (orbitPlaneCoords r₁ r₂ r₁ 0) (orbitPlaneCoords r₁ r₂ r₁ 1) ‖r₁‖
    (orbitPlaneCoords r₁ r₂ r₂ 0) (orbitPlaneCoords r₁ r₂ r₂ 1) ‖r₂‖
    (orbitPlaneCoords r₁ r₂ r₃ 0) (orbitPlaneCoords r₁ r₂ r₃ 1) ‖r₃‖
  by_cases hK₁ : K₁ = 0
  · simp [hK₁]
  · have hc : (K₁ ^ 2)⁻¹ * K₁ = K₁⁻¹ := by field_simp
    rw [smul_smul, smul_sub, smul_smul, smul_smul, hc]
    module

/-- Norm-squared ratio identity `algParamX ^ 2 + algParamY ^ 2 = ‖gibbsS‖ ^ 2 / ‖gibbsN‖ ^ 2`. -/
theorem algParamX_sq_add_algParamY_sq {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    algParamX r₁ r₂ r₃ ^ 2 + algParamY r₁ r₂ r₃ ^ 2 =
      ‖gibbsS r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2 := by
  rw [algParamX_eq_div_detK1 h12, algParamY_eq_neg_div_detK1 h12,
    norm_sq_gibbsS_eq hcoplanar h12, norm_gibbsN_eq_abs_detK1 hcoplanar h12, sq_abs]
  ring

/-- Algebraic parameter `algParamZSq` in terms of `‖gibbsD‖`, `‖gibbsS‖`, and `‖gibbsN‖`. -/
theorem algParamZSq_eq {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    algParamZSq r₁ r₂ r₃ =
      (‖gibbsD r₁ r₂ r₃‖ ^ 2 - ‖gibbsS r₁ r₂ r₃‖ ^ 2) / ‖gibbsN r₁ r₂ r₃‖ ^ 2 := by
  have h1 : (orbitPlaneCoords r₁ r₂ r₁ 0) ^ 2 + (orbitPlaneCoords r₁ r₂ r₁ 1) ^ 2 =
      ‖r₁‖ ^ 2 :=
    norm_sq_orbitPlaneCoords h12 (inner_orbitNormal_left r₁ r₂)
  have hsum : algParamX r₁ r₂ r₃ ^ 2 + algParamY r₁ r₂ r₃ ^ 2 + algParamZSq r₁ r₂ r₃ =
      (detK2 (orbitPlaneCoords r₁ r₂ r₁ 0) (orbitPlaneCoords r₁ r₂ r₁ 1)
          (orbitPlaneCoords r₁ r₂ r₂ 0) (orbitPlaneCoords r₁ r₂ r₂ 1)
          (orbitPlaneCoords r₁ r₂ r₃ 0) (orbitPlaneCoords r₁ r₂ r₃ 1) /
        detK1 (orbitPlaneCoords r₁ r₂ r₁ 0) (orbitPlaneCoords r₁ r₂ r₁ 1) ‖r₁‖
          (orbitPlaneCoords r₁ r₂ r₂ 0) (orbitPlaneCoords r₁ r₂ r₂ 1) ‖r₂‖
          (orbitPlaneCoords r₁ r₂ r₃ 0) (orbitPlaneCoords r₁ r₂ r₃ 1) ‖r₃‖) ^ 2 := by
    rw [algParamX_def, algParamY_def, algParamZSq_def, algCrossS_def]
    dsimp only
    exact fitCross123_add_fitZSq_eq h1 hs3
  rw [div_pow, ← sq_abs (detK2 _ _ _ _ _ _), ← sq_abs (detK1 _ _ _ _ _ _ _ _ _),
    ← norm_gibbsD_eq_abs_detK2 hcoplanar h12, ← norm_gibbsN_eq_abs_detK1 hcoplanar h12] at hsum
  have hxy := algParamX_sq_add_algParamY_sq hcoplanar h12
  linarith [show (‖gibbsD r₁ r₂ r₃‖ ^ 2 - ‖gibbsS r₁ r₂ r₃‖ ^ 2) / ‖gibbsN r₁ r₂ r₃‖ ^ 2 =
      ‖gibbsD r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2 -
        ‖gibbsS r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2 by ring]

private lemma algParamX_sq_add_Y_sq_add_ZSq {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    algParamX r₁ r₂ r₃ ^ 2 + algParamY r₁ r₂ r₃ ^ 2 + algParamZSq r₁ r₂ r₃ =
      ‖gibbsD r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2 := by
  rw [algParamX_sq_add_algParamY_sq hcoplanar h12, algParamZSq_eq hcoplanar h12 hs3]
  ring

private lemma norm_gibbsN_ne_zero {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    ‖gibbsN r₁ r₂ r₃‖ ≠ 0 := by
  rw [norm_gibbsN_eq_abs_detK1 hcoplanar h12]
  exact abs_ne_zero.mpr (detK1_ne_zero_of_fitCross123_two_ne_zero hs3)

/-- Equivalence of the algebraic and classical Gibbs semi-latus rectum formulas. -/
theorem algSemiLatusRectum_eq_gibbs {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    algSemiLatusRectum r₁ r₂ r₃ = gibbsSemiLatusRectum r₁ r₂ r₃ := by
  rw [algSemiLatusRectum_def, gibbsSemiLatusRectum_def]
  dsimp only
  rw [algParamX_sq_add_Y_sq_add_ZSq hcoplanar h12 hs3, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), one_div_div]

/-- Equivalence of the algebraic and classical Gibbs eccentricity formulas. -/
theorem algEccentricity_eq_gibbs {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    algEccentricity r₁ r₂ r₃ = gibbsEccentricity r₁ r₂ r₃ := by
  have hN : ‖gibbsN r₁ r₂ r₃‖ ≠ 0 := norm_gibbsN_ne_zero hcoplanar h12 hs3
  rw [algEccentricity_def, gibbsEccentricity_def]
  dsimp only
  rw [algParamX_sq_add_Y_sq_add_ZSq hcoplanar h12 hs3,
    algParamX_sq_add_algParamY_sq hcoplanar h12]
  have hquot : (‖gibbsS r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2) /
      (‖gibbsD r₁ r₂ r₃‖ ^ 2 / ‖gibbsN r₁ r₂ r₃‖ ^ 2) =
      (‖gibbsS r₁ r₂ r₃‖ / ‖gibbsD r₁ r₂ r₃‖) ^ 2 := by
    field_simp
  rw [hquot, Real.sqrt_sq (by positivity)]

/-- Equivalence of the algebraic and classical Gibbs semi-major axis formulas. -/
theorem algSemiMajorAxis_eq_gibbs {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0)
    (hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0) :
    algSemiMajorAxis r₁ r₂ r₃ = gibbsSemiMajorAxis r₁ r₂ r₃ := by
  have hN : ‖gibbsN r₁ r₂ r₃‖ ≠ 0 := norm_gibbsN_ne_zero hcoplanar h12 hs3
  rw [algSemiMajorAxis_def, gibbsSemiMajorAxis_def]
  dsimp only
  rw [algParamX_sq_add_Y_sq_add_ZSq hcoplanar h12 hs3, algParamZSq_eq hcoplanar h12 hs3,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- Equivalence of the repaired algebraic periapsis direction and the classical Gibbs periapsis
unit vector `gibbsPhat r₁ r₂ r₃`. -/
theorem algPeriapsisDir_eq_gibbs {r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)}
    (hcoplanar : tripleProduct3 r₁ r₂ r₃ = 0) (h12 : cross3 r₁ r₂ ≠ 0) :
    algPeriapsisDir r₁ r₂ r₃ h12 = gibbsPhat r₁ r₂ r₃ := by
  rw [algPeriapsisDir_def, gibbsPhat_def]
  dsimp only
  rw [attitudeMatrixItoN_mulVec_algXY_eq hcoplanar h12,
    algParamX_sq_add_algParamY_sq hcoplanar h12, Real.sqrt_inv,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    inv_div, smul_smul]
  by_cases hN : ‖gibbsN r₁ r₂ r₃‖ = 0
  · simp [hN]
  · by_cases hS : ‖gibbsS r₁ r₂ r₃‖ = 0
    · simp [hS]
    · congr 1
      field_simp

end ClassicalGibbsEquivalence

/-! ### 5. Tilted-Orbit Rational Witness and Printed Periapsis Counterexample -/

section Witnesses

/-- Concrete rational witness on a tilted 3D elliptic orbit (`p = 2`, `e = 1 / 2`, `a = 8 / 3`)
verifying three-point incidence on `algConicMatrix`, parameter values `(1 / 4, 0, 3 / 16)`,
and exact agreement of orbital elements and periapsis unit vector with classical Gibbs while
`algPeriapsisDirPrinted` disagrees with `gibbsPhat`. -/
theorem algebraicGibbs_tilted_ellipse_witness :
    let r₁ : EuclideanSpace ℝ (Fin 3) := !₂[8 / 9, 8 / 9, 4 / 9]
    let r₂ : EuclideanSpace ℝ (Fin 3) := !₂[-4 / 3, 2 / 3, 4 / 3]
    let r₃ : EuclideanSpace ℝ (Fin 3) := !₂[-8 / 3, -8 / 3, -4 / 3]
    ∃ h12 : cross3 r₁ r₂ ≠ 0,
      tripleProduct3 r₁ r₂ r₃ = 0 ∧
      algCrossS r₁ r₂ r₃ 2 ≠ 0 ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₁)) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₂)) ∧
      EuclideanGeometry.IsOnConic (algConicMatrix r₁ r₂ r₃)
        (EuclideanGeometry.affineToProj (orbitPlaneCoords r₁ r₂ r₃)) ∧
      algParamX r₁ r₂ r₃ = 1 / 4 ∧
      algParamY r₁ r₂ r₃ = 0 ∧
      algParamZSq r₁ r₂ r₃ = 3 / 16 ∧
      algSemiLatusRectum r₁ r₂ r₃ = 2 ∧
      algEccentricity r₁ r₂ r₃ = 1 / 2 ∧
      algSemiMajorAxis r₁ r₂ r₃ = 8 / 3 ∧
      algSemiLatusRectum r₁ r₂ r₃ = gibbsSemiLatusRectum r₁ r₂ r₃ ∧
      algEccentricity r₁ r₂ r₃ = gibbsEccentricity r₁ r₂ r₃ ∧
      algSemiMajorAxis r₁ r₂ r₃ = gibbsSemiMajorAxis r₁ r₂ r₃ ∧
      algPeriapsisDir r₁ r₂ r₃ h12 = !₂[2 / 3, 2 / 3, 1 / 3] ∧
      algPeriapsisDir r₁ r₂ r₃ h12 = gibbsPhat r₁ r₂ r₃ ∧
      algPeriapsisDirPrinted r₁ r₂ r₃ h12 ≠ gibbsPhat r₁ r₂ r₃ := by
  let r₁ : EuclideanSpace ℝ (Fin 3) := !₂[8 / 9, 8 / 9, 4 / 9]
  let r₂ : EuclideanSpace ℝ (Fin 3) := !₂[-4 / 3, 2 / 3, 4 / 3]
  let r₃ : EuclideanSpace ℝ (Fin 3) := !₂[-8 / 3, -8 / 3, -4 / 3]
  have hn1 : ‖r₁‖ = 4 / 3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [r₁, Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [show ((8 / 9 : ℝ) ^ 2 + (8 / 9) ^ 2 + (4 / 9) ^ 2) = (4 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hn2 : ‖r₂‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [r₂, Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [show ((-4 / 3 : ℝ) ^ 2 + (2 / 3) ^ 2 + (4 / 3) ^ 2) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hn3 : ‖r₃‖ = 4 := by
    rw [EuclideanSpace.norm_eq]
    simp only [r₃, Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [show ((-8 / 3 : ℝ) ^ 2 + (-8 / 3) ^ 2 + (-4 / 3) ^ 2) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc12 : cross3 r₁ r₂ = !₂[8 / 9, -16 / 9, 16 / 9] := by
    ext i; fin_cases i <;> simp [r₁, r₂, cross_apply] <;> norm_num
  have h12 : cross3 r₁ r₂ ≠ 0 := by
    rw [hc12]
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp at this
  have hnc12 : ‖cross3 r₁ r₂‖ = 8 / 3 := by
    rw [hc12, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [show ((8 / 9 : ℝ) ^ 2 + (-16 / 9) ^ 2 + (16 / 9) ^ 2) = (8 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hw : orbitNormal r₁ r₂ = !₂[1 / 3, -2 / 3, 2 / 3] := by
    rw [orbitNormal_def, hnc12, hc12]
    ext i; fin_cases i <;> simp <;> norm_num
  have hcop : tripleProduct3 r₁ r₂ r₃ = 0 := by
    rw [tripleProduct3_cyclic, tripleProduct3_cyclic, tripleProduct3_def, hc12,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [r₃, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  have hcwr1 : cross3 (orbitNormal r₁ r₂) r₁ = !₂[-8 / 9, 4 / 9, 8 / 9] := by
    rw [hw]
    ext i; fin_cases i <;> simp [r₁, cross_apply] <;> norm_num
  have hncwr1 : ‖cross3 (orbitNormal r₁ r₂) r₁‖ = 4 / 3 := by
    rw [norm_cross3_orbitNormal_left h12, hn1]
  have he2 : orbitFrameE2 r₁ r₂ = !₂[-2 / 3, 1 / 3, 2 / 3] := by
    rw [orbitFrameE2_def, hncwr1, hcwr1]
    ext i; fin_cases i <;> simp <;> norm_num
  have he1 : orbitFrameE1 r₁ r₂ = !₂[2 / 3, 2 / 3, 1 / 3] := by
    rw [orbitFrameE1_def, he2, hw]
    ext i; fin_cases i <;> simp [cross_apply] <;> norm_num
  have hp1 : orbitPlaneCoords r₁ r₂ r₁ = !₂[4 / 3, 0] := by
    ext i; fin_cases i <;>
      simp [orbitPlaneCoords_def, he1, he2, r₁, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hp2 : orbitPlaneCoords r₁ r₂ r₂ = !₂[0, 2] := by
    ext i; fin_cases i <;>
      simp [orbitPlaneCoords_def, he1, he2, r₂, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hp3 : orbitPlaneCoords r₁ r₂ r₃ = !₂[-4, 0] := by
    ext i; fin_cases i <;>
      simp [orbitPlaneCoords_def, he1, he2, r₃, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hs0 : algCrossS r₁ r₂ r₃ 0 = 10240 / 81 := by
    rw [algCrossS_def, hp1, hp2, hp3, hn1, hn2, hn3, fitCross123_apply_zero]
    norm_num
  have hs1 : algCrossS r₁ r₂ r₃ 1 = 0 := by
    rw [algCrossS_def, hp1, hp2, hp3, hn1, hn2, hn3, fitCross123_apply_one]
    norm_num
  have hs2 : algCrossS r₁ r₂ r₃ 2 = 40960 / 81 := by
    rw [algCrossS_def, hp1, hp2, hp3, hn1, hn2, hn3, fitCross123_apply_two, detK1_eq]
    norm_num
  have hs3 : algCrossS r₁ r₂ r₃ 2 ≠ 0 := by
    rw [hs2]
    norm_num
  have hX : algParamX r₁ r₂ r₃ = 1 / 4 := by
    rw [algParamX_def, hs0, hs2]
    norm_num
  have hY : algParamY r₁ r₂ r₃ = 0 := by
    rw [algParamY_def, hs1, hs2]
    norm_num
  have hZ : algParamZSq r₁ r₂ r₃ = 3 / 16 := by
    rw [algParamZSq_def, hp1, hn1, hX, hY, fitZSq_eq]
    norm_num
  have hp_val : algSemiLatusRectum r₁ r₂ r₃ = 2 := by
    rw [algSemiLatusRectum_def]
    dsimp only
    rw [hX, hY, hZ, show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 + 3 / 16 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have he_val : algEccentricity r₁ r₂ r₃ = 1 / 2 := by
    rw [algEccentricity_def]
    dsimp only
    rw [hX, hY, hZ,
      show ((1 / 4 : ℝ) ^ 2 + 0 ^ 2) / ((1 / 4 : ℝ) ^ 2 + 0 ^ 2 + 3 / 16) = (1 / 2) ^ 2 by
        norm_num,
      Real.sqrt_sq (by norm_num)]
  have ha_val : algSemiMajorAxis r₁ r₂ r₃ = 8 / 3 := by
    rw [algSemiMajorAxis_def]
    dsimp only
    rw [hX, hY, hZ, show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 + 3 / 16 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hplane : WithLp.toLp 2 ((attitudeMatrixItoN r₁ r₂ h12).1.mulVec ![1 / 4, 0, 0]) =
      (1 / 4 : ℝ) • orbitFrameE1 r₁ r₂ + (0 : ℝ) • orbitFrameE2 r₁ r₂ := by
    rw [WithLp.ext_iff]
    exact attitudeMatrixItoN_mulVec_plane h12 (1 / 4) 0
  have hpdir_val : algPeriapsisDir r₁ r₂ r₃ h12 = !₂[2 / 3, 2 / 3, 1 / 3] := by
    rw [algPeriapsisDir_def]
    dsimp only
    rw [hX, hY, hplane, he1, he2,
      show ((1 / 4 : ℝ) ^ 2 + 0 ^ 2)⁻¹ = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i; fin_cases i <;> simp
  have hpdir_eq : algPeriapsisDir r₁ r₂ r₃ h12 = gibbsPhat r₁ r₂ r₃ :=
    algPeriapsisDir_eq_gibbs hcop h12
  obtain ⟨hon1, hon2, hon3⟩ := isOnConic_algConicMatrix_all hcop h12 hs3
  refine ⟨h12, hcop, hs3, hon1, hon2, hon3, hX, hY, hZ, hp_val, he_val, ha_val,
    algSemiLatusRectum_eq_gibbs hcop h12 hs3, algEccentricity_eq_gibbs hcop h12 hs3,
    algSemiMajorAxis_eq_gibbs hcop h12 hs3, hpdir_val, hpdir_eq, ?_⟩
  rw [← hpdir_eq, hpdir_val, algPeriapsisDirPrinted_def]
  dsimp only
  rw [hX, hY, hplane, he1, he2]
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp at h0
  norm_num at h0

/-- Counterexample showing that `algPeriapsisDirPrinted` (which omits the square root on
`X ^ 2 + Y ^ 2`) disagrees with `gibbsPhat r₁ r₂ r₃` on genuine coplanar elliptic-orbit data. -/
theorem exists_algPeriapsisDirPrinted_ne :
    ∃ (r₁ r₂ r₃ : EuclideanSpace ℝ (Fin 3)) (h12 : cross3 r₁ r₂ ≠ 0),
      tripleProduct3 r₁ r₂ r₃ = 0 ∧
      algPeriapsisDirPrinted r₁ r₂ r₃ h12 ≠ gibbsPhat r₁ r₂ r₃ := by
  obtain ⟨h12, hcop, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne⟩ :=
    algebraicGibbs_tilted_ellipse_witness
  exact ⟨!₂[8 / 9, 8 / 9, 4 / 9], !₂[-4 / 3, 2 / 3, 4 / 3], !₂[-8 / 3, -8 / 3, -4 / 3],
    h12, hcop, hne⟩

end Witnesses

end Papers.arxiv_2403_08893

