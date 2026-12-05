module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conics, Polarity, and Projective Coordinate Changes

Formalization of the conic and projective-frame preliminaries for planar conic intersection over
a field $K$: affine quadratic equations and symmetric $3 \times 3$ conic matrices, projective
conic point sets in $\mathbb{P}_K(K^3)$, point--line polarity and adjugate polarity reciprocity,
and explicit homography matrices associated with four points in general position.

## Main declarations

* Conic quadratic forms and matrices: `conicQuadratic`, `conicCoeffA`, `conicCoeffB`,
  `conicCoeffC`, `conicCoeffD`, `conicCoeffE`, `conicCoeffF`, `quadCoeffsOfMatrix`,
  `conicMatrix`, `ProjectiveConicSet`, `isOnConic_conicMatrix_affine_iff`,
  `isOnConic_iff_conicQuadratic`, `conicMatrix_of_symm`.
* Polarity relationship: `polarLine`, `polarPoint`, `adjPolarPoint`,
  `dotProduct_polarLine_comm`, `polarPoint_polarLine_eq`, `adjPolarPoint_polarLine_eq`,
  `isTangentToConic_polarLine_iff_isOnConic`, `isOnConic_polarPoint_iff_isTangentToConic`.
* Projective frames and homographies: `NoThreeCollinear4`, `homographyScalars`,
  `frameHomography`, `frameHomography_det`, `frameHomography_mulVec_e0`,
  `frameHomography_mulVec_e1`, `frameHomography_mulVec_e2`, `frameHomography_mulVec_e3`,
  `isFrameLift_of_noThreeCollinear4`, `isProjectiveFrame_of_noThreeCollinear4`,
  `isProjectiveFrame_iff_noThreeCollinear4`, `noThreeCollinear4_of_isFrameLift`,
  `noThreeCollinear4_rep_of_isProjectiveFrame`, `isOnConic_frameHomography_iff`.
* Planar cross-product, matrix, and projective-line helpers: `det_vec3`, `det_smul_rows`,
  `dot_cross_eq_det`, `triple_product`, `cross_self_eq`, `mulVec_transpose_of_cols`,
  `isSymm_conj`, `dot_symm_mulVec`, `det_ne_zero_iff_linearIndependent`,
  `mulVec_eq_zero_of_det_ne_zero`, `mulVec_eq_zero_iff_of_det_ne_zero`,
  `mk_eq_mk_iff_cross_eq_zero`, `mk_ne_mk_iff_cross_ne_zero`.

## Source correspondence

Corresponds to `template.tex`:

* Section 2.1: `conicQuadratic`, `conicMatrix`, `conicMatrix_isSymm`,
  `isOnConic_conicMatrix_affine_iff`, `quadCoeffsOfMatrix`, `isOnConic_iff_conicQuadratic`,
  `conicMatrix_of_symm`, `ProjectiveConicSet`, `polarLine`, `polarPoint`, `adjPolarPoint`,
  `dotProduct_polarLine_comm`, `polarPoint_polarLine_eq`, `adjPolarPoint_polarLine_eq`,
  `isTangentToConic_polarLine_iff_isOnConic`, `dotProduct_polarLine_self_iff`.
* Section 2.2: `NoThreeCollinear4`, `homographyScalars`, `mulVec_homographyScalars`,
  `homographyScalars_linearCombination`, `existsUnique_homographyScalars`,
  `homographyScalars_zero_mul_det`, `homographyScalars_one_mul_det`,
  `homographyScalars_two_mul_det`, `noThreeCollinear4_iff_homographyScalars_ne_zero`,
  `frameHomography`, `frameHomography_det`, `frameHomography_mulVec_e0`,
  `frameHomography_mulVec_e1`, `frameHomography_mulVec_e2`, `frameHomography_mulVec_e3`,
  `isFrameLift_of_noThreeCollinear4`, `isProjectiveFrame_of_noThreeCollinear4`,
  `noThreeCollinear4_of_isFrameLift`, `noThreeCollinear4_rep_of_isProjectiveFrame`,
  `isOnConic_frameHomography_iff`.
  Note: under the standing assumption that no three of $\mathbf{p}_0, \mathbf{p}_1,
  \mathbf{p}_2, \mathbf{p}_3$ are collinear, all four triples are non-collinear and in particular
  $\mathbf{p}_0, \mathbf{p}_1, \mathbf{p}_2$ give invertibility of $[\mathbf{p}_0\ \mathbf{p}_1\
  \mathbf{p}_2]$ (the text momentarily mentions $\mathbf{p}_1, \mathbf{p}_2, \mathbf{p}_3$ when
  noting this invertibility).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### 3D Cross-Product, Determinant, and Matrix Congruence Helpers -/

section Helpers3D

section CommRingHelpers
variable {K : Type*} [CommRing K]

/-- Explicit expansion of the determinant of three row vectors in $K^3$. -/
theorem det_vec3 (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Scaling the three rows of a $3 \times 3$ determinant scales the determinant by the product. -/
theorem det_smul_rows (c₀ c₁ c₂ : K) (u v w : Fin 3 → K) :
    Matrix.det ![c₀ • u, c₁ • v, c₂ • w] = c₀ * c₁ * c₂ * Matrix.det ![u, v, w] := by
  rw [det_vec3, det_vec3]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma det_rows_cycle (u v w : Fin 3 → K) :
    Matrix.det ![w, u, v] = Matrix.det ![u, v, w] := by rw [det_vec3, det_vec3]; ring
private lemma det_rows_swap12 (u v w : Fin 3 → K) :
    Matrix.det ![u, w, v] = -Matrix.det ![u, v, w] := by rw [det_vec3, det_vec3]; ring

/-- The scalar triple product $u \cdot (v \times_3 w)$ equals $\det[u, v, w]$. -/
theorem dot_cross_eq_det (u v w : Fin 3 → K) :
    dotProduct u (v ⨯₃ w) = Matrix.det ![u, v, w] := triple_product_eq_det u v w
/-- The scalar triple product $(u \times_3 v) \cdot w$ equals $\det[u, v, w]$. -/
theorem triple_product (u v w : Fin 3 → K) :
    dotProduct (u ⨯₃ v) w = Matrix.det ![u, v, w] := by
  rw [dotProduct_comm, dot_cross_eq_det, det_rows_cycle]
/-- The cross product of any vector in $K^3$ with itself vanishes. -/
theorem cross_self_eq (v : Fin 3 → K) : v ⨯₃ v = 0 := cross_self v

/-- Multiplying the column-matrix `[p₀, p₁, p₂]` by `[c₀, c₁, c₂]` forms
$c_0 p_0 + c_1 p_1 + c_2 p_2$. -/
theorem mulVec_transpose_of_cols (p₀ p₁ p₂ : Fin 3 → K) (c₀ c₁ c₂ : K) :
    (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec ![c₀, c₁, c₂] = c₀ • p₀ + c₁ • p₁ + c₂ • p₂ := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Congruence $A^\top M A$ preserves symmetry of $3 \times 3$ matrices. -/
theorem isSymm_conj {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) :
    (Aᵀ * M * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM.eq]
  simp only [Matrix.mul_assoc]

/-- Symmetric matrix multiplication satisfies $x \cdot (M y) = y \cdot (M x)$. -/
theorem dot_symm_mulVec {M : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) (x y : Fin 3 → K) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  calc dotProduct x (M.mulVec y) = dotProduct (vecMul x Mᵀ) y := by rw [dotProduct_mulVec, hM.eq]
    _ = dotProduct y (M.mulVec x) := by rw [vecMul_transpose, dotProduct_comm]

end CommRingHelpers

section DomainHelpers
variable {K : Type*} [CommRing K] [IsDomain K]

private lemma det_conj_ne_zero {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) (hA : A.det ≠ 0) :
    (Aᵀ * M * A).det ≠ 0 := by
  simp only [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero (mul_ne_zero hA hM) hA

end DomainHelpers

section FieldHelpers
variable {K : Type*} [Field K]

/-- Three vectors in $K^3$ are linearly independent iff their row determinant is nonzero. -/
theorem det_ne_zero_iff_linearIndependent (u₀ u₁ u₂ : Fin 3 → K) :
    Matrix.det ![u₀, u₁, u₂] ≠ 0 ↔ LinearIndependent K ![u₀, u₁, u₂] := by
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![u₀, u₁, u₂]
  have hrow : A.row = ![u₀, u₁, u₂] := rfl
  change A.det ≠ 0 ↔ LinearIndependent K ![u₀, u₁, u₂]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, hrow]

/-- For nonsingular $A$, $A v = 0$ implies $v = 0$. -/
theorem mulVec_eq_zero_of_det_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    {v : Fin 3 → K} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg A⁻¹.mulVec hv
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec, mulVec_zero] at h
  exact h

/-- For nonsingular $A$, $A v = 0$ if and only if $v = 0$. -/
theorem mulVec_eq_zero_iff_of_det_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    (v : Fin 3 → K) : A.mulVec v = 0 ↔ v = 0 :=
  ⟨mulVec_eq_zero_of_det_ne_zero hA, fun h ↦ h ▸ mulVec_zero A⟩

private lemma mulVec_inv_mulVec {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) (v : Fin 3 → K) :
    A.mulVec (A⁻¹.mulVec v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mulVec]
private lemma inv_mulVec_mulVec {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) (v : Fin 3 → K) :
    A⁻¹.mulVec (A.mulVec v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec]

/-- Two nonzero vectors in $K^3$ represent the same projective point iff their cross product is
$0$. -/
theorem mk_eq_mk_iff_cross_eq_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu = Projectivization.mk K v hv ↔ u ⨯₃ v = 0 := by
  rw [← not_iff_not, ← ne_eq (a := u ⨯₃ v), crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff' hu, Projectivization.mk_eq_mk_iff]
  push Not
  constructor
  · intro h c hc
    by_cases hc0 : c = 0
    · exact hv (by simpa [hc0] using hc.symm)
    · exact h (Units.mk0 c hc0)⁻¹ (by
        rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, ← hc, smul_smul,
          inv_mul_cancel₀ hc0, one_smul])
  · intro h a ha
    exact h (a⁻¹ : Kˣ) (by
      rw [← Units.smul_def, ← ha, smul_smul, inv_mul_cancel, one_smul])

/-- Two nonzero vectors in $K^3$ represent distinct projective points iff their cross product is
nonzero. -/
theorem mk_ne_mk_iff_cross_ne_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv ↔ u ⨯₃ v ≠ 0 :=
  (mk_eq_mk_iff_cross_eq_zero hu hv).not

end FieldHelpers

end Helpers3D

/-! ### Quadratic Forms, Conic Matrices, and Projective Conics -/

section QuadraticFormsAndConics

section CoeffsBasic
variable {K : Type*}

/-- Coefficient $a = C_{0,0}$ of $x^2$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffA (C : Matrix (Fin 3) (Fin 3) K) : K := C 0 0
/-- Explicit unfolding of `conicCoeffA`. -/
theorem conicCoeffA_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffA C = C 0 0 := rfl
/-- Coefficient $c = C_{1,1}$ of $y^2$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffC (C : Matrix (Fin 3) (Fin 3) K) : K := C 1 1
/-- Explicit unfolding of `conicCoeffC`. -/
theorem conicCoeffC_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffC C = C 1 1 := rfl
/-- Constant coefficient $f = C_{2,2}$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffF (C : Matrix (Fin 3) (Fin 3) K) : K := C 2 2
/-- Explicit unfolding of `conicCoeffF`. -/
theorem conicCoeffF_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffF C = C 2 2 := rfl

end CoeffsBasic

section CommRingConic
variable {K : Type*} [CommRing K]

/-- Affine conic quadratic polynomial $a x^2 + b x y + c y^2 + d x + e y + f$. -/
def conicQuadratic (a b c d e f x y : K) : K :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f
/-- Explicit unfolding of `conicQuadratic`. -/
theorem conicQuadratic_def (a b c d e f x y : K) :
    conicQuadratic a b c d e f x y =
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f := rfl

/-- Coefficient $b = C_{0,1} + C_{1,0}$ of $x y$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffB (C : Matrix (Fin 3) (Fin 3) K) : K := C 0 1 + C 1 0
/-- Explicit unfolding of `conicCoeffB`. -/
theorem conicCoeffB_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffB C = C 0 1 + C 1 0 := rfl
/-- Coefficient $d = C_{0,2} + C_{2,0}$ of $x$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffD (C : Matrix (Fin 3) (Fin 3) K) : K := C 0 2 + C 2 0
/-- Explicit unfolding of `conicCoeffD`. -/
theorem conicCoeffD_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffD C = C 0 2 + C 2 0 := rfl
/-- Coefficient $e = C_{1,2} + C_{2,1}$ of $y$ extracted from a $3 \times 3$ conic matrix $C$. -/
def conicCoeffE (C : Matrix (Fin 3) (Fin 3) K) : K := C 1 2 + C 2 1
/-- Explicit unfolding of `conicCoeffE`. -/
theorem conicCoeffE_def (C : Matrix (Fin 3) (Fin 3) K) : conicCoeffE C = C 1 2 + C 2 1 := rfl

/-- For symmetric $C$, `conicCoeffB C = 2 * C 0 1`. -/
theorem conicCoeffB_of_symm {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) :
    conicCoeffB C = 2 * C 0 1 := by rw [conicCoeffB_def, hC.apply 1 0, two_mul]
/-- For symmetric $C$, `conicCoeffD C = 2 * C 0 2`. -/
theorem conicCoeffD_of_symm {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) :
    conicCoeffD C = 2 * C 0 2 := by rw [conicCoeffD_def, hC.apply 2 0, two_mul]
/-- For symmetric $C$, `conicCoeffE C = 2 * C 1 2`. -/
theorem conicCoeffE_of_symm {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) :
    conicCoeffE C = 2 * C 1 2 := by rw [conicCoeffE_def, hC.apply 2 1, two_mul]

/-- Extracts the six affine quadratic coefficients $(a, b, c, d, e, f)$ from a matrix $C$. -/
def quadCoeffsOfMatrix (C : Matrix (Fin 3) (Fin 3) K) : K × K × K × K × K × K :=
  (conicCoeffA C, conicCoeffB C, conicCoeffC C, conicCoeffD C, conicCoeffE C, conicCoeffF C)
/-- Explicit unfolding of `quadCoeffsOfMatrix`. -/
theorem quadCoeffsOfMatrix_def (C : Matrix (Fin 3) (Fin 3) K) :
    quadCoeffsOfMatrix C =
      (conicCoeffA C, conicCoeffB C, conicCoeffC C,
        conicCoeffD C, conicCoeffE C, conicCoeffF C) := rfl

/-- Evaluating $x^\top C x$ on the affine point $[x, y, 1]^\top$ gives `conicQuadratic`. -/
theorem dotProduct_mulVec_affine (C : Matrix (Fin 3) (Fin 3) K) (x y : K) :
    dotProduct ![x, y, 1] (C.mulVec ![x, y, 1]) =
      conicQuadratic (conicCoeffA C) (conicCoeffB C) (conicCoeffC C)
        (conicCoeffD C) (conicCoeffE C) (conicCoeffF C) x y := by
  rw [conicQuadratic_def, conicCoeffA_def, conicCoeffB_def, conicCoeffC_def,
    conicCoeffD_def, conicCoeffE_def, conicCoeffF_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring

/-- Incidence of `[x, y, 1]` on any $3 \times 3$ matrix $C$ in terms of extracted coefficients. -/
theorem isOnConic_affine_iff_conicQuadratic (C : Matrix (Fin 3) (Fin 3) K) (x y : K) :
    EuclideanGeometry.IsOnConic C ![x, y, 1] ↔
      conicQuadratic (conicCoeffA C) (conicCoeffB C) (conicCoeffC C)
        (conicCoeffD C) (conicCoeffE C) (conicCoeffF C) x y = 0 := by
  rw [EuclideanGeometry.isOnConic_iff, dotProduct_mulVec_affine]

/-- For any symmetric $3 \times 3$ matrix $C$, `[x, y, 1]` lies on $C$ iff the affine quadratic
with coefficients `(C 0 0, 2 * C 0 1, C 1 1, 2 * C 0 2, 2 * C 1 2, C 2 2)` vanishes. -/
theorem isOnConic_iff_conicQuadratic {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) (x y : K) :
    EuclideanGeometry.IsOnConic C ![x, y, 1] ↔
      conicQuadratic (C 0 0) (2 * C 0 1) (C 1 1) (2 * C 0 2) (2 * C 1 2) (C 2 2) x y = 0 := by
  rw [isOnConic_affine_iff_conicQuadratic, conicCoeffA_def, conicCoeffB_of_symm hC,
    conicCoeffC_def, conicCoeffD_of_symm hC, conicCoeffE_of_symm hC, conicCoeffF_def]

end CommRingConic

section FieldConic
variable {K : Type*} [Field K]

/-- Symmetric $3 \times 3$ conic matrix associated with $a x^2 + b x y + c y^2 + d x + e y + f$. -/
def conicMatrix (a b c d e f : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![a, b / 2, d / 2], ![b / 2, c, e / 2], ![d / 2, e / 2, f]]
/-- Explicit unfolding of `conicMatrix`. -/
theorem conicMatrix_def (a b c d e f : K) :
    conicMatrix a b c d e f =
      Matrix.of ![![a, b / 2, d / 2], ![b / 2, c, e / 2], ![d / 2, e / 2, f]] := rfl

/-- The conic matrix `conicMatrix a b c d e f` is symmetric. -/
theorem conicMatrix_isSymm (a b c d e f : K) : (conicMatrix a b c d e f).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Homogeneous quadratic evaluation of `conicMatrix a b c d e f` in characteristic $\ne 2$. -/
theorem dotProduct_conicMatrix_mulVec (h2 : (2 : K) ≠ 0) (a b c d e f x y z : K) :
    dotProduct ![x, y, z] ((conicMatrix a b c d e f).mulVec ![x, y, z]) =
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * z + e * y * z + f * z ^ 2 := by
  rw [conicMatrix_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  field_simp; ring

/-- Homogeneous conic incidence on `conicMatrix a b c d e f` in characteristic $\ne 2$. -/
theorem isOnConic_conicMatrix_iff (h2 : (2 : K) ≠ 0) (a b c d e f : K) (p : Fin 3 → K) :
    EuclideanGeometry.IsOnConic (conicMatrix a b c d e f) p ↔
      a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 +
        d * p 0 * p 2 + e * p 1 * p 2 + f * p 2 ^ 2 = 0 := by
  have hp : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  rw [EuclideanGeometry.isOnConic_iff]; conv_lhs => rw [hp]
  rw [dotProduct_conicMatrix_mulVec h2]

/-- Affine incidence `IsOnConic (conicMatrix a b c d e f) ![x, y, 1]` holds iff
`conicQuadratic a b c d e f x y = 0` when $(2 : K) \ne 0$. -/
theorem isOnConic_conicMatrix_affine_iff (h2 : (2 : K) ≠ 0) (a b c d e f x y : K) :
    EuclideanGeometry.IsOnConic (conicMatrix a b c d e f) ![x, y, 1] ↔
      conicQuadratic a b c d e f x y = 0 := by
  rw [isOnConic_conicMatrix_iff h2, conicQuadratic_def]
  simp only [Matrix.cons_val]; ring_nf

/-- Extracting quadratic coefficients from `conicMatrix a b c d e f` recovers `(a, b, c, d, e, f)`
when $(2 : K) \ne 0$. -/
theorem quadCoeffsOfMatrix_conicMatrix (h2 : (2 : K) ≠ 0) (a b c d e f : K) :
    quadCoeffsOfMatrix (conicMatrix a b c d e f) = (a, b, c, d, e, f) := by
  rw [quadCoeffsOfMatrix_def, conicCoeffA_def, conicCoeffB_def, conicCoeffC_def,
    conicCoeffD_def, conicCoeffE_def, conicCoeffF_def, conicMatrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Any symmetric $3 \times 3$ matrix $C$ in characteristic $\ne 2$ equals `conicMatrix` formed
from its quadratic coefficients `(C 0 0, 2 * C 0 1, C 1 1, 2 * C 0 2, 2 * C 1 2, C 2 2)`. -/
theorem conicMatrix_of_symm (h2 : (2 : K) ≠ 0) {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm) :
    conicMatrix (C 0 0) (2 * C 0 1) (C 1 1) (2 * C 0 2) (2 * C 1 2) (C 2 2) = C := by
  rw [conicMatrix_def]; ext i j; fin_cases i <;> fin_cases j
  exacts [rfl, mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ h2,
    (mul_div_cancel_left₀ _ h2).trans (hC.apply 1 0), rfl, mul_div_cancel_left₀ _ h2,
    (mul_div_cancel_left₀ _ h2).trans (hC.apply 2 0),
    (mul_div_cancel_left₀ _ h2).trans (hC.apply 2 1), rfl]

/-- The projective conic in $\mathbb{P}_K(K^3)$ defined by a $3 \times 3$ matrix $C$. -/
def ProjectiveConicSet (C : Matrix (Fin 3) (Fin 3) K) : Set (ℙ K (Fin 3 → K)) :=
  {p | EuclideanGeometry.IsOnConic C p.rep}
/-- Explicit unfolding of `ProjectiveConicSet`. -/
theorem projectiveConicSet_def (C : Matrix (Fin 3) (Fin 3) K) :
    ProjectiveConicSet C = {p | EuclideanGeometry.IsOnConic C p.rep} := rfl
/-- Membership in `ProjectiveConicSet C` in terms of the canonical representative `p.rep`. -/
@[grind =] theorem mem_projectiveConicSet_iff {C : Matrix (Fin 3) (Fin 3) K}
    {p : ℙ K (Fin 3 → K)} : p ∈ ProjectiveConicSet C ↔ EuclideanGeometry.IsOnConic C p.rep :=
  Iff.rfl
/-- A projective point `[v]` belongs to `ProjectiveConicSet C` iff `v` lies on `C`. -/
@[simp, grind =] theorem mk_mem_projectiveConicSet_iff {C : Matrix (Fin 3) (Fin 3) K}
    {v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ ProjectiveConicSet C ↔ EuclideanGeometry.IsOnConic C v := by
  rw [mem_projectiveConicSet_iff]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hu]; exact EuclideanGeometry.isOnConic_smul_iff u.ne_zero
/-- Nonzero scaling of $C$ leaves `ProjectiveConicSet C` invariant. -/
theorem projectiveConicSet_smul {C : Matrix (Fin 3) (Fin 3) K} {c : K} (hc : c ≠ 0) :
    ProjectiveConicSet (c • C) = ProjectiveConicSet C := by
  ext p; rw [mem_projectiveConicSet_iff, mem_projectiveConicSet_iff]
  exact EuclideanGeometry.isOnConic_smul_matrix_iff hc

end FieldConic

end QuadraticFormsAndConics

/-! ### Polarity Relationship -/

section Polarity

section CommRingPolarity
variable {K : Type*} [CommRing K]

/-- Polar line covector $C x$ of a homogeneous point $x \in K^3$ with respect to $C$. -/
def polarLine (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) : Fin 3 → K := C.mulVec x
/-- Explicit unfolding of `polarLine`. -/
theorem polarLine_def (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    polarLine C x = C.mulVec x := rfl

/-- Scaling the point scales its polar line by the same factor. -/
theorem polarLine_smul (C : Matrix (Fin 3) (Fin 3) K) (c : K) (x : Fin 3 → K) :
    polarLine C (c • x) = c • polarLine C x := by rw [polarLine_def, polarLine_def, mulVec_smul]
/-- Scaling the conic matrix scales the polar line by the same factor. -/
theorem polarLine_smul_matrix (c : K) (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    polarLine (c • C) x = c • polarLine C x := by rw [polarLine_def, polarLine_def, smul_mulVec]
/-- A point $x$ lies on its own polar line `polarLine C x` iff $x$ lies on the conic $C$. -/
theorem dotProduct_polarLine_self_iff (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    dotProduct x (polarLine C x) = 0 ↔ EuclideanGeometry.IsOnConic C x := by
  rw [polarLine_def, EuclideanGeometry.isOnConic_iff]
/-- Symmetric form of self-incidence: `polarLine C x ⬝ᵥ x = 0` iff $x$ lies on $C$. -/
theorem dotProduct_self_polarLine_iff (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    dotProduct (polarLine C x) x = 0 ↔ EuclideanGeometry.IsOnConic C x := by
  rw [dotProduct_comm, dotProduct_polarLine_self_iff]
/-- Pole--polar reciprocity identity for symmetric conic matrices:
$x \cdot (C y) = y \cdot (C x)$. -/
theorem dotProduct_polarLine_comm {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (x y : Fin 3 → K) :
    dotProduct x (polarLine C y) = dotProduct y (polarLine C x) := dot_symm_mulVec hC x y
/-- Pole--polar incidence reciprocity: $x$ lies on the polar of $y$ iff $y$ lies on the polar
of $x$. -/
theorem polarLine_incidence_comm {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (x y : Fin 3 → K) :
    dotProduct x (polarLine C y) = 0 ↔ dotProduct y (polarLine C x) = 0 := by
  rw [dotProduct_polarLine_comm hC]

/-- Adjugate polar point $\mathrm{adj}(C) u$ of a homogeneous line $u \in K^3$. -/
def adjPolarPoint (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) : Fin 3 → K :=
  C.adjugate.mulVec u
/-- Explicit unfolding of `adjPolarPoint`. -/
theorem adjPolarPoint_def (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    adjPolarPoint C u = C.adjugate.mulVec u := rfl
/-- Scaling the line scales its adjugate polar point by the same factor. -/
theorem adjPolarPoint_smul (C : Matrix (Fin 3) (Fin 3) K) (c : K) (u : Fin 3 → K) :
    adjPolarPoint C (c • u) = c • adjPolarPoint C u := by
  rw [adjPolarPoint_def, adjPolarPoint_def, mulVec_smul]
/-- Recovering a point as the adjugate pole of its polar line:
$\mathrm{adj}(C) (C x) = (\det C) x$. -/
theorem adjPolarPoint_polarLine_eq (C : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    adjPolarPoint C (polarLine C x) = C.det • x := by
  rw [adjPolarPoint_def, polarLine_def, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
/-- Dual adjugate identity: $C (\mathrm{adj}(C) u) = (\det C) u$. -/
theorem polarLine_adjPolarPoint_eq (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    polarLine C (adjPolarPoint C u) = C.det • u := by
  rw [polarLine_def, adjPolarPoint_def, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
/-- The intersection of the polar lines of $p_1$ and $p_2$ with respect to a symmetric conic $C$
is the adjugate pole of the join line $p_1 \times_3 p_2$. -/
theorem polarLine_cross_polarLine {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (p₁ p₂ : Fin 3 → K) : polarLine C p₁ ⨯₃ polarLine C p₂ = adjPolarPoint C (p₁ ⨯₃ p₂) := by
  rw [polarLine_def, polarLine_def, adjPolarPoint_def, EuclideanGeometry.crossProduct_mulVec,
    adjugate_transpose, hC.eq]

end CommRingPolarity

section FieldPolarity
variable {K : Type*} [Field K]

/-- Polar point (pole) $C^{-1} u$ of a homogeneous line $u \in K^3$ with respect to $C$. -/
noncomputable def polarPoint (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) : Fin 3 → K :=
  C⁻¹.mulVec u
/-- Explicit unfolding of `polarPoint`. -/
theorem polarPoint_def (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    polarPoint C u = C⁻¹.mulVec u := rfl
/-- Scaling the line scales its polar point by the same factor. -/
theorem polarPoint_smul (C : Matrix (Fin 3) (Fin 3) K) (c : K) (u : Fin 3 → K) :
    polarPoint C (c • u) = c • polarPoint C u := by
  rw [polarPoint_def, polarPoint_def, mulVec_smul]
/-- Relationship between `polarPoint` and `adjPolarPoint`:
$(\det C) \cdot C^{-1} u = \mathrm{adj}(C) u$ when $\det C \ne 0$. -/
theorem det_smul_polarPoint {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0) (u : Fin 3 → K) :
    C.det • polarPoint C u = adjPolarPoint C u := by
  rw [polarPoint_def, adjPolarPoint_def, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec,
    smul_smul, mul_inv_cancel₀ hC, one_smul]
/-- Explicit scaling formula $C^{-1} u = (\det C)^{-1} \cdot \mathrm{adj}(C) u$. -/
theorem polarPoint_eq_inv_det_smul_adjPolarPoint (C : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K) :
    polarPoint C u = (C.det)⁻¹ • adjPolarPoint C u := by
  rw [polarPoint_def, adjPolarPoint_def, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec]
/-- A point $x$ is always the pole of its polar line when $\det C \ne 0$:
$C^{-1} (C x) = x$. -/
theorem polarPoint_polarLine_eq {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0) (x : Fin 3 → K) :
    polarPoint C (polarLine C x) = x := inv_mulVec_mulVec hC x
/-- A line $u$ is always the polar line of its pole when $\det C \ne 0$:
$C (C^{-1} u) = u$. -/
theorem polarLine_polarPoint_eq {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0) (u : Fin 3 → K) :
    polarLine C (polarPoint C u) = u := mulVec_inv_mulVec hC u
/-- For nonsingular $C$, `polarLine C x` is nonzero iff `x` is nonzero. -/
theorem polarLine_ne_zero_iff {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0) {x : Fin 3 → K} :
    polarLine C x ≠ 0 ↔ x ≠ 0 := by
  rw [polarLine_def, ne_eq, mulVec_eq_zero_iff_of_det_ne_zero hC]
/-- For nonsingular $C$, `polarPoint C u` is nonzero iff `u` is nonzero. -/
theorem polarPoint_ne_zero_iff {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0) {u : Fin 3 → K} :
    polarPoint C u ≠ 0 ↔ u ≠ 0 := by
  refine ⟨fun hu h0 ↦ hu ?_, fun hu h0 ↦ hu ?_⟩
  · rw [h0, polarPoint_def, mulVec_zero]
  · rw [← polarLine_polarPoint_eq hC u, h0, polarLine_def, mulVec_zero]
/-- For nonsingular $C$ (in particular, any nonsingular symmetric conic matrix), the polar line
`C *ᵥ x` is tangent to $C$ iff $x$ lies on $C$. -/
theorem isTangentToConic_polarLine_iff_isOnConic {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0)
    (x : Fin 3 → K) :
    EuclideanGeometry.IsTangentToConic C (polarLine C x) ↔ EuclideanGeometry.IsOnConic C x := by
  rw [EuclideanGeometry.isTangentToConic_iff, EuclideanGeometry.isOnConic_iff,
    ← adjPolarPoint_def, adjPolarPoint_polarLine_eq, dotProduct_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right hC, dotProduct_comm, polarLine_def]
/-- For nonsingular $C$, the polar point `C⁻¹ *ᵥ u` lies on $C$ iff the line $u$ is tangent
to $C$. -/
theorem isOnConic_polarPoint_iff_isTangentToConic {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0)
    (u : Fin 3 → K) :
    EuclideanGeometry.IsOnConic C (polarPoint C u) ↔ EuclideanGeometry.IsTangentToConic C u := by
  rw [← isTangentToConic_polarLine_iff_isOnConic hC, polarLine_polarPoint_eq hC]
/-- For nonsingular $C$, the adjugate polar point `C.adjugate *ᵥ u` lies on $C$ iff $u$ is
tangent to $C$. -/
theorem isOnConic_adjPolarPoint_iff_isTangentToConic {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0)
    (u : Fin 3 → K) :
    EuclideanGeometry.IsOnConic C (adjPolarPoint C u) ↔ EuclideanGeometry.IsTangentToConic C u := by
  rw [← det_smul_polarPoint hC, EuclideanGeometry.isOnConic_smul_iff hC,
    isOnConic_polarPoint_iff_isTangentToConic hC]
/-- A line $u$ passes through its pole `polarPoint C u` iff $u$ is tangent to $C$. -/
theorem dotProduct_polarPoint_self_iff {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0)
    (u : Fin 3 → K) :
    dotProduct u (polarPoint C u) = 0 ↔ EuclideanGeometry.IsTangentToConic C u := by
  rw [← isOnConic_polarPoint_iff_isTangentToConic hC, ← dotProduct_polarLine_self_iff,
    polarLine_polarPoint_eq hC, dotProduct_comm]

end FieldPolarity

end Polarity

/-! ### Projective Frames and Homography Matrices -/

section ProjectiveFramesAndHomographies

section NoThreeCollinearCommRing
variable {K : Type*} [CommRing K]

/-- Four homogeneous vectors $p_0, p_1, p_2, p_3 \in K^3$ satisfy `NoThreeCollinear4` when
all four triples have nonzero $3 \times 3$ determinant. -/
def NoThreeCollinear4 (p₀ p₁ p₂ p₃ : Fin 3 → K) : Prop :=
  Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ Matrix.det ![p₀, p₁, p₃] ≠ 0 ∧
    Matrix.det ![p₀, p₂, p₃] ≠ 0 ∧ Matrix.det ![p₁, p₂, p₃] ≠ 0
/-- Explicit unfolding of `NoThreeCollinear4`. -/
theorem noThreeCollinear4_def (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    NoThreeCollinear4 p₀ p₁ p₂ p₃ =
      (Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ Matrix.det ![p₀, p₁, p₃] ≠ 0 ∧
        Matrix.det ![p₀, p₂, p₃] ≠ 0 ∧ Matrix.det ![p₁, p₂, p₃] ≠ 0) := rfl
/-- Characterization of `NoThreeCollinear4` by the four nonzero triple determinants. -/
@[grind =] theorem noThreeCollinear4_iff {p₀ p₁ p₂ p₃ : Fin 3 → K} :
    NoThreeCollinear4 p₀ p₁ p₂ p₃ ↔
      Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ Matrix.det ![p₀, p₁, p₃] ≠ 0 ∧
        Matrix.det ![p₀, p₂, p₃] ≠ 0 ∧ Matrix.det ![p₁, p₂, p₃] ≠ 0 := Iff.rfl

/-- The first vector in a `NoThreeCollinear4` quadruple is nonzero. -/
theorem NoThreeCollinear4.ne_zero_zero {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) : p₀ ≠ 0 := fun h0 ↦ h.1 (by rw [h0, det_vec3]; simp)
/-- The second vector in a `NoThreeCollinear4` quadruple is nonzero. -/
theorem NoThreeCollinear4.ne_zero_one {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) : p₁ ≠ 0 := fun h1 ↦ h.1 (by rw [h1, det_vec3]; simp)
/-- The third vector in a `NoThreeCollinear4` quadruple is nonzero. -/
theorem NoThreeCollinear4.ne_zero_two {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) : p₂ ≠ 0 := fun h2 ↦ h.1 (by rw [h2, det_vec3]; simp)
/-- The fourth vector in a `NoThreeCollinear4` quadruple is nonzero. -/
theorem NoThreeCollinear4.ne_zero_three {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) : p₃ ≠ 0 := fun h3 ↦ h.2.1 (by rw [h3, det_vec3]; simp)

/-- Applying a nonsingular $3 \times 3$ matrix preserves and reflects `NoThreeCollinear4` over an
integral domain. -/
theorem noThreeCollinear4_mulVec_iff [IsDomain K] {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0)
    (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    NoThreeCollinear4 (A.mulVec p₀) (A.mulVec p₁) (A.mulVec p₂) (A.mulVec p₃) ↔
      NoThreeCollinear4 p₀ p₁ p₂ p₃ := by
  simp only [noThreeCollinear4_iff, EuclideanGeometry.det_mulVec_rows, ne_eq, mul_eq_zero,
    hA, false_or]

end NoThreeCollinearCommRing

section HomographyField
variable {K : Type*} [Field K]

/-- Unique scaling vector $(\lambda_0, \lambda_1, \lambda_2) = [p_0\ p_1\ p_2]^{-1} p_3$ such
that $\lambda_0 p_0 + \lambda_1 p_1 + \lambda_2 p_2 = p_3$. -/
noncomputable def homographyScalars (p₀ p₁ p₂ p₃ : Fin 3 → K) : Fin 3 → K :=
  ((Matrix.of ![p₀, p₁, p₂])ᵀ)⁻¹.mulVec p₃
/-- Explicit unfolding of `homographyScalars`. -/
theorem homographyScalars_def (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    homographyScalars p₀ p₁ p₂ p₃ = ((Matrix.of ![p₀, p₁, p₂])ᵀ)⁻¹.mulVec p₃ := rfl

/-- Matrix-vector verification that `homographyScalars p₀ p₁ p₂ p₃` solves
$[p_0\ p_1\ p_2] \lambda = p_3$ when $\det[p_0, p_1, p_2] \ne 0$. -/
theorem mulVec_homographyScalars {p₀ p₁ p₂ : Fin 3 → K} (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0)
    (p₃ : Fin 3 → K) : (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec (homographyScalars p₀ p₁ p₂ p₃) = p₃ :=
  mulVec_inv_mulVec (by rw [Matrix.det_transpose]; exact hp) p₃
/-- Linear-combination form $\lambda_0 p_0 + \lambda_1 p_1 + \lambda_2 p_2 = p_3$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem homographyScalars_linearCombination {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    homographyScalars p₀ p₁ p₂ p₃ 0 • p₀ + homographyScalars p₀ p₁ p₂ p₃ 1 • p₁ +
      homographyScalars p₀ p₁ p₂ p₃ 2 • p₂ = p₃ := by
  let lam := homographyScalars p₀ p₁ p₂ p₃
  have hlam : ![lam 0, lam 1, lam 2] = lam := by ext i; fin_cases i <;> rfl
  calc lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂
      = (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec ![lam 0, lam 1, lam 2] :=
          (mulVec_transpose_of_cols p₀ p₁ p₂ (lam 0) (lam 1) (lam 2)).symm
    _ = (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec lam := by rw [hlam]
    _ = p₃ := mulVec_homographyScalars hp p₃
/-- Uniqueness of the solution to $[p_0\ p_1\ p_2] \lambda = p_3$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem eq_homographyScalars_of_mulVec_eq {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) {p₃ lam : Fin 3 → K}
    (h : (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec lam = p₃) :
    lam = homographyScalars p₀ p₁ p₂ p₃ := by
  rw [homographyScalars_def, ← h, inv_mulVec_mulVec (by rw [Matrix.det_transpose]; exact hp)]
/-- Existence and uniqueness of $\lambda$ solving $[p_0\ p_1\ p_2] \lambda = p_3$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem existsUnique_homographyScalars {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    ∃! lam : Fin 3 → K, (Matrix.of ![p₀, p₁, p₂])ᵀ.mulVec lam = p₃ :=
  ⟨homographyScalars p₀ p₁ p₂ p₃, mulVec_homographyScalars hp p₃,
    fun _ h ↦ eq_homographyScalars_of_mulVec_eq hp h⟩
/-- Existence and uniqueness of $\lambda_0 p_0 + \lambda_1 p_1 + \lambda_2 p_2 = p_3$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem existsUnique_linearCombination_eq {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    ∃! lam : Fin 3 → K, lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂ = p₃ := by
  refine ⟨homographyScalars p₀ p₁ p₂ p₃, homographyScalars_linearCombination hp p₃, fun lam h ↦ ?_⟩
  refine eq_homographyScalars_of_mulVec_eq hp ?_
  have hlam : lam = ![lam 0, lam 1, lam 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hlam]; rw [mulVec_transpose_of_cols]; exact h
/-- Cramer determinant identity $\lambda_0 \det[p_0, p_1, p_2] = \det[p_3, p_1, p_2]$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem homographyScalars_zero_mul_det {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    homographyScalars p₀ p₁ p₂ p₃ 0 * Matrix.det ![p₀, p₁, p₂] = Matrix.det ![p₃, p₁, p₂] := by
  conv_rhs => rw [← homographyScalars_linearCombination hp p₃]
  rw [det_vec3, det_vec3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Cramer determinant identity $\lambda_1 \det[p_0, p_1, p_2] = \det[p_0, p_3, p_2]$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem homographyScalars_one_mul_det {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    homographyScalars p₀ p₁ p₂ p₃ 1 * Matrix.det ![p₀, p₁, p₂] = Matrix.det ![p₀, p₃, p₂] := by
  conv_rhs => rw [← homographyScalars_linearCombination hp p₃]
  rw [det_vec3, det_vec3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Cramer determinant identity $\lambda_2 \det[p_0, p_1, p_2] = \det[p_0, p_1, p_3]$ when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem homographyScalars_two_mul_det {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    homographyScalars p₀ p₁ p₂ p₃ 2 * Matrix.det ![p₀, p₁, p₂] = Matrix.det ![p₀, p₁, p₃] := by
  conv_rhs => rw [← homographyScalars_linearCombination hp p₃]
  rw [det_vec3, det_vec3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Four points satisfy `NoThreeCollinear4` iff $\det[p_0, p_1, p_2] \ne 0$ and all three
homography scalars $\lambda_0, \lambda_1, \lambda_2$ are nonzero. -/
theorem noThreeCollinear4_iff_homographyScalars_ne_zero (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    NoThreeCollinear4 p₀ p₁ p₂ p₃ ↔
      Matrix.det ![p₀, p₁, p₂] ≠ 0 ∧ homographyScalars p₀ p₁ p₂ p₃ 0 ≠ 0 ∧
        homographyScalars p₀ p₁ p₂ p₃ 1 ≠ 0 ∧ homographyScalars p₀ p₁ p₂ p₃ 2 ≠ 0 := by
  rw [noThreeCollinear4_iff]
  constructor
  · rintro ⟨h012, h013, h023, h123⟩
    have hz0 : homographyScalars p₀ p₁ p₂ p₃ 0 ≠ 0 := fun h ↦ h123 <| by
      rw [← det_rows_cycle, ← homographyScalars_zero_mul_det h012 p₃, h, zero_mul]
    have hz1 : homographyScalars p₀ p₁ p₂ p₃ 1 ≠ 0 := fun h ↦ h023 <| by
      rw [← neg_inj, neg_zero, ← det_rows_swap12, ← homographyScalars_one_mul_det h012 p₃,
        h, zero_mul]
    have hz2 : homographyScalars p₀ p₁ p₂ p₃ 2 ≠ 0 := fun h ↦ h013 <| by
      rw [← homographyScalars_two_mul_det h012 p₃, h, zero_mul]
    exact ⟨h012, hz0, hz1, hz2⟩
  · rintro ⟨h012, hz0, hz1, hz2⟩
    refine ⟨h012, ?_, ?_, ?_⟩
    · rw [← homographyScalars_two_mul_det h012 p₃]; exact mul_ne_zero hz2 h012
    · rw [← neg_ne_zero, ← det_rows_swap12, ← homographyScalars_one_mul_det h012 p₃]
      exact mul_ne_zero hz1 h012
    · rw [← det_rows_cycle, ← homographyScalars_zero_mul_det h012 p₃]
      exact mul_ne_zero hz0 h012

/-- Explicit $3 \times 3$ homography matrix $H = [\lambda_0 p_0 \quad \lambda_1 p_1 \quad
\lambda_2 p_2]$ mapping the standard projective frame `(e₀, e₁, e₂, e₃)` to `(p₀, p₁, p₂, p₃)`. -/
noncomputable def frameHomography (p₀ p₁ p₂ p₃ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  (Matrix.of
    ![(homographyScalars p₀ p₁ p₂ p₃ 0) • p₀,
      (homographyScalars p₀ p₁ p₂ p₃ 1) • p₁,
      (homographyScalars p₀ p₁ p₂ p₃ 2) • p₂])ᵀ
/-- Explicit unfolding of `frameHomography`. -/
theorem frameHomography_def (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    frameHomography p₀ p₁ p₂ p₃ =
      (Matrix.of
        ![(homographyScalars p₀ p₁ p₂ p₃ 0) • p₀,
          (homographyScalars p₀ p₁ p₂ p₃ 1) • p₁,
          (homographyScalars p₀ p₁ p₂ p₃ 2) • p₂])ᵀ := rfl

/-- Factorization `frameHomography p₀ p₁ p₂ p₃ = [p₀ p₁ p₂] * diagonal λ`. -/
theorem frameHomography_eq_mul_diagonal (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    frameHomography p₀ p₁ p₂ p₃ =
      (Matrix.of ![p₀, p₁, p₂])ᵀ * Matrix.diagonal (homographyScalars p₀ p₁ p₂ p₃) := by
  rw [frameHomography_def]
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

/-- Determinant formula $\det H = \lambda_0 \lambda_1 \lambda_2 \det[p_0, p_1, p_2]$. -/
theorem frameHomography_det (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).det =
      homographyScalars p₀ p₁ p₂ p₃ 0 * homographyScalars p₀ p₁ p₂ p₃ 1 *
        homographyScalars p₀ p₁ p₂ p₃ 2 * Matrix.det ![p₀, p₁, p₂] := by
  rw [frameHomography_def, Matrix.det_transpose]; exact det_smul_rows _ _ _ p₀ p₁ p₂

/-- The homography matrix `frameHomography p₀ p₁ p₂ p₃` is nonsingular when
`NoThreeCollinear4 p₀ p₁ p₂ p₃`. -/
theorem frameHomography_det_ne_zero {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) : (frameHomography p₀ p₁ p₂ p₃).det ≠ 0 := by
  obtain ⟨h012, hz0, hz1, hz2⟩ :=
    (noThreeCollinear4_iff_homographyScalars_ne_zero p₀ p₁ p₂ p₃).mp h
  rw [frameHomography_det]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hz2) h012

/-- General column-linear-combination action of `frameHomography p₀ p₁ p₂ p₃` on `x'`. -/
theorem frameHomography_mulVec (p₀ p₁ p₂ p₃ x' : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec x' =
      (x' 0 * homographyScalars p₀ p₁ p₂ p₃ 0) • p₀ +
        (x' 1 * homographyScalars p₀ p₁ p₂ p₃ 1) • p₁ +
        (x' 2 * homographyScalars p₀ p₁ p₂ p₃ 2) • p₂ := by
  have hx' : x' = ![x' 0, x' 1, x' 2] := by ext i; fin_cases i <;> rfl
  rw [frameHomography_def]; conv_lhs => rw [hx']
  rw [mulVec_transpose_of_cols]; simp only [smul_smul]

/-- `frameHomography p₀ p₁ p₂ p₃` maps `e₀ = ![1, 0, 0]` to `λ₀ • p₀`. -/
theorem frameHomography_mulVec_e0 (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec ![1, 0, 0] =
      homographyScalars p₀ p₁ p₂ p₃ 0 • p₀ := by rw [frameHomography_mulVec]; simp
/-- `frameHomography p₀ p₁ p₂ p₃` maps `e₁ = ![0, 1, 0]` to `λ₁ • p₁`. -/
theorem frameHomography_mulVec_e1 (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec ![0, 1, 0] =
      homographyScalars p₀ p₁ p₂ p₃ 1 • p₁ := by rw [frameHomography_mulVec]; simp
/-- `frameHomography p₀ p₁ p₂ p₃` maps `e₂ = ![0, 0, 1]` to `λ₂ • p₂`. -/
theorem frameHomography_mulVec_e2 (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec ![0, 0, 1] =
      homographyScalars p₀ p₁ p₂ p₃ 2 • p₂ := by rw [frameHomography_mulVec]; simp
/-- `frameHomography p₀ p₁ p₂ p₃` maps the unit point `e₃ = ![1, 1, 1]` to `p₃` when
$\det[p_0, p_1, p_2] \ne 0$. -/
theorem frameHomography_mulVec_e3 {p₀ p₁ p₂ : Fin 3 → K}
    (hp : Matrix.det ![p₀, p₁, p₂] ≠ 0) (p₃ : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec ![1, 1, 1] = p₃ := by
  rw [frameHomography_mulVec]; simpa using homographyScalars_linearCombination hp p₃
/-- Left-inverse identity $H (H^{-1} x) = x$ under `NoThreeCollinear4`. -/
theorem frameHomography_mulVec_inv_mulVec {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) (x : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec ((frameHomography p₀ p₁ p₂ p₃)⁻¹.mulVec x) = x :=
  mulVec_inv_mulVec (frameHomography_det_ne_zero h) x
/-- Right-inverse identity $H^{-1} (H x') = x'$ under `NoThreeCollinear4`. -/
theorem frameHomography_inv_mulVec_mulVec {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) (x' : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃)⁻¹.mulVec ((frameHomography p₀ p₁ p₂ p₃).mulVec x') = x' :=
  inv_mulVec_mulVec (frameHomography_det_ne_zero h) x'
/-- Under `NoThreeCollinear4`, `H.mulVec x' ≠ 0` iff `x' ≠ 0`. -/
theorem frameHomography_mulVec_ne_zero_iff {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) (x' : Fin 3 → K) :
    (frameHomography p₀ p₁ p₂ p₃).mulVec x' ≠ 0 ↔ x' ≠ 0 := by
  rw [ne_eq, mulVec_eq_zero_iff_of_det_ne_zero (frameHomography_det_ne_zero h)]

/-! #### Connection to `Projectivization.IsFrameLift` and `Projectivization.IsProjectiveFrame` -/

/-- Under `NoThreeCollinear4 p₀ p₁ p₂ p₃`, the scaled vectors `![λ₀ • p₀, λ₁ • p₁, λ₂ • p₂, -p₃]`
form a `Projectivization.IsFrameLift` of `![[p₀], [p₁], [p₂], [p₃]]`. -/
theorem isFrameLift_of_noThreeCollinear4 {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    let lam := homographyScalars p₀ p₁ p₂ p₃
    Projectivization.IsFrameLift
      ![Projectivization.mk K p₀ h.ne_zero_zero, Projectivization.mk K p₁ h.ne_zero_one,
        Projectivization.mk K p₂ h.ne_zero_two, Projectivization.mk K p₃ h.ne_zero_three]
      ![lam 0 • p₀, lam 1 • p₁, lam 2 • p₂, -p₃] := by
  intro lam
  obtain ⟨h012, hz0, hz1, hz2⟩ :=
    (noThreeCollinear4_iff_homographyScalars_ne_zero p₀ p₁ p₂ p₃).mp h
  let H := frameHomography p₀ p₁ p₂ p₃
  have hHdet : H.det ≠ 0 := frameHomography_det_ne_zero h
  let v : Fin 4 → Fin 3 → K := ![lam 0 • p₀, lam 1 • p₁, lam 2 • p₂, -p₃]
  let f : Fin 4 → ℙ K (Fin 3 → K) :=
    ![Projectivization.mk K p₀ h.ne_zero_zero, Projectivization.mk K p₁ h.ne_zero_one,
      Projectivization.mk K p₂ h.ne_zero_two, Projectivization.mk K p₃ h.ne_zero_three]
  have hv0 : ∀ i : Fin 4, v i ≠ 0 := fun i ↦ by
    fin_cases i
    exacts [smul_ne_zero hz0 h.ne_zero_zero, smul_ne_zero hz1 h.ne_zero_one,
      smul_ne_zero hz2 h.ne_zero_two, neg_ne_zero.mpr h.ne_zero_three]
  have hmk : ∀ i : Fin 4, Projectivization.mk K (v i) (hv0 i) = f i := fun i ↦ by
    fin_cases i
    · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (lam 0) hz0, rfl⟩
    · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (lam 1) hz1, rfl⟩
    · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (lam 2) hz2, rfl⟩
    · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨(-1 : Kˣ), by simp [v]⟩
  have hmul : ∀ c₀ c₁ c₂ : K,
      H.mulVec ![c₀, c₁, c₂] = c₀ • v 0 + c₁ • v 1 + c₂ • v 2 := fun c₀ c₁ c₂ ↦ by
    change (frameHomography p₀ p₁ p₂ p₃).mulVec ![c₀, c₁, c₂] = _
    rw [frameHomography_mulVec]; simp [v, lam, smul_smul]
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro y _
    let x := H⁻¹.mulVec y
    have hy : y = x 0 • v 0 + x 1 • v 1 + x 2 • v 2 := by
      have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      calc y = H.mulVec x := (mulVec_inv_mulVec hHdet y).symm
        _ = H.mulVec ![x 0, x 1, x 2] := by rw [← hx]
        _ = x 0 • v 0 + x 1 • v 1 + x 2 • v 2 := hmul (x 0) (x 1) (x 2)
    rw [hy]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hv3 : v 3 = -(v 0 + v 1 + v 2) := by
    change -p₃ = -(lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂)
    rw [homographyScalars_linearCombination h012 p₃]
  have hcomb : ∀ c : Fin 4 → K, ∑ i, c i • v i = 0 ↔ ∃ a : K, ∀ i, c i = a := fun c ↦ by
    have hrew : ∑ i, c i • v i = H.mulVec ![c 0 - c 3, c 1 - c 3, c 2 - c 3] := by
      rw [Fin.sum_univ_four, hv3, hmul]; simp only [sub_smul, smul_neg, smul_add]; abel
    rw [hrew, mulVec_eq_zero_iff_of_det_ne_zero hHdet]
    refine ⟨fun h0 ↦ ⟨c 3, fun i ↦ ?_⟩, fun ⟨a, ha⟩ ↦ by
      ext i; fin_cases i <;> simp [ha 0, ha 1, ha 2, ha 3]⟩
    fin_cases i
    exacts [sub_eq_zero.mp (congrFun h0 0), sub_eq_zero.mp (congrFun h0 1),
      sub_eq_zero.mp (congrFun h0 2), rfl]
  exact Projectivization.isFrameLift_iff.mpr ⟨⟨hv0, hmk⟩, hspan, hcomb⟩

/-- Under `NoThreeCollinear4 p₀ p₁ p₂ p₃`, the projective points `[p₀], [p₁], [p₂], [p₃]` form
a `Projectivization.IsProjectiveFrame`. -/
theorem isProjectiveFrame_of_noThreeCollinear4 {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    Projectivization.IsProjectiveFrame
      ![Projectivization.mk K p₀ h.ne_zero_zero, Projectivization.mk K p₁ h.ne_zero_one,
        Projectivization.mk K p₂ h.ne_zero_two, Projectivization.mk K p₃ h.ne_zero_three] :=
  Projectivization.isProjectiveFrame_iff.mpr ⟨by simp, _, isFrameLift_of_noThreeCollinear4 h⟩

/-- Any frame lift `v : Fin 4 → Fin 3 → K` in $\mathbb{P}_K(K^3)$ satisfies
`NoThreeCollinear4 (v 0) (v 1) (v 2) (v 3)`. -/
theorem noThreeCollinear4_of_isFrameLift {f : Fin 4 → ℙ K (Fin 3 → K)} {v : Fin 4 → Fin 3 → K}
    (hv : Projectivization.IsFrameLift f v) : NoThreeCollinear4 (v 0) (v 1) (v 2) (v 3) := by
  have hdel : ∀ (i₀ a b c : Fin 4), a ≠ i₀ → b ≠ i₀ → c ≠ i₀ →
      a ≠ b → a ≠ c → b ≠ c → Matrix.det ![v a, v b, v c] ≠ 0 := by
    intro i₀ a b c ha hb hc hab hac hbc
    rw [det_ne_zero_iff_linearIndependent]
    let emb : Fin 3 → {j : Fin 4 // j ≠ i₀} := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
    have hemb : Function.Injective emb := fun x y hxy ↦ by
      have hval : (emb x).1 = (emb y).1 := congrArg Subtype.val hxy
      fin_cases x <;> fin_cases y
      exacts [rfl, absurd hval hab, absurd hval hac, absurd hval.symm hab, rfl,
        absurd hval hbc, absurd hval.symm hac, absurd hval.symm hbc, rfl]
    convert (hv.linearIndependent_deleted i₀).comp emb hemb using 1
    ext k; fin_cases k <;> rfl
  exact noThreeCollinear4_iff.mpr
    ⟨hdel 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hdel 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hdel 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hdel 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Any lift `w : Fin 4 → Fin 3 → K` of a projective frame `f : Fin 4 → ℙ K (Fin 3 → K)`
satisfies `NoThreeCollinear4 (w 0) (w 1) (w 2) (w 3)`. -/
theorem noThreeCollinear4_of_lifts {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hf : Projectivization.IsProjectiveFrame f) (w : Fin 4 → Fin 3 → K)
    (hw : ∀ i, w i ≠ 0) (hmk : ∀ i, Projectivization.mk K (w i) (hw i) = f i) :
    NoThreeCollinear4 (w 0) (w 1) (w 2) (w 3) := by
  obtain ⟨_, v, hv⟩ := Projectivization.isProjectiveFrame_iff.mp hf
  have hsc : ∀ i : Fin 4, ∃ c : Kˣ, c • v i = w i := fun i ↦
    (Projectivization.mk_eq_mk_iff K (w i) (v i) (hw i) (hv.ne_zero i)).mp
      ((hmk i).trans (hv.mk_eq i).symm)
  choose c hc using hsc
  obtain ⟨h012, h013, h023, h123⟩ := noThreeCollinear4_of_isFrameLift hv
  rw [noThreeCollinear4_iff, ← hc 0, ← hc 1, ← hc 2, ← hc 3]
  simp only [Units.smul_def, det_smul_rows, ne_eq, mul_eq_zero, Units.ne_zero, false_or]
  exact ⟨h012, h013, h023, h123⟩

/-- The canonical representatives `(f i).rep` of any projective frame `f : Fin 4 → ℙ K (Fin 3 → K)`
satisfy `NoThreeCollinear4`. -/
theorem noThreeCollinear4_rep_of_isProjectiveFrame {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hf : Projectivization.IsProjectiveFrame f) :
    NoThreeCollinear4 (f 0).rep (f 1).rep (f 2).rep (f 3).rep :=
  noThreeCollinear4_of_lifts hf (fun i ↦ (f i).rep)
    (fun i ↦ (f i).rep_ne_zero) (fun i ↦ (f i).mk_rep)

/-- Every projective frame on `Fin 4 → ℙ K (Fin 3 → K)` lifts to four nonzero vectors satisfying
`NoThreeCollinear4`. -/
theorem exists_noThreeCollinear4_lift_of_isProjectiveFrame {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hf : Projectivization.IsProjectiveFrame f) :
    ∃ (p₀ p₁ p₂ p₃ : Fin 3 → K) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0),
      Projectivization.mk K p₀ hp₀ = f 0 ∧ Projectivization.mk K p₁ hp₁ = f 1 ∧
      Projectivization.mk K p₂ hp₂ = f 2 ∧ Projectivization.mk K p₃ hp₃ = f 3 ∧
      NoThreeCollinear4 p₀ p₁ p₂ p₃ :=
  ⟨(f 0).rep, (f 1).rep, (f 2).rep, (f 3).rep,
    (f 0).rep_ne_zero, (f 1).rep_ne_zero, (f 2).rep_ne_zero, (f 3).rep_ne_zero,
    (f 0).mk_rep, (f 1).mk_rep, (f 2).mk_rep, (f 3).mk_rep,
    noThreeCollinear4_rep_of_isProjectiveFrame hf⟩

/-- Equivalence between `Projectivization.IsProjectiveFrame` on four points in $\mathbb{P}_K(K^3)$
and `NoThreeCollinear4` of their homogeneous vector representatives. -/
theorem isProjectiveFrame_iff_noThreeCollinear4 {p₀ p₁ p₂ p₃ : Fin 3 → K}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) :
    Projectivization.IsProjectiveFrame
      ![Projectivization.mk K p₀ hp₀, Projectivization.mk K p₁ hp₁,
        Projectivization.mk K p₂ hp₂, Projectivization.mk K p₃ hp₃] ↔
      NoThreeCollinear4 p₀ p₁ p₂ p₃ := by
  constructor
  · intro hf
    let w : Fin 4 → Fin 3 → K := ![p₀, p₁, p₂, p₃]
    have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
    have hmk : ∀ i : Fin 4, Projectivization.mk K (w i) (hw i) =
        (![Projectivization.mk K p₀ hp₀, Projectivization.mk K p₁ hp₁,
            Projectivization.mk K p₂ hp₂, Projectivization.mk K p₃ hp₃] :
          Fin 4 → ℙ K (Fin 3 → K)) i := fun i ↦ by fin_cases i <;> rfl
    exact noThreeCollinear4_of_lifts hf w hw hmk
  · intro h; simpa using isProjectiveFrame_of_noThreeCollinear4 h

/-! #### Conic Transformation Under Frame Homographies -/

/-- Point incidence on a conic transforms via congruence $C \mapsto H^\top C H$ under `H`. -/
theorem isOnConic_frameHomography_iff (C : Matrix (Fin 3) (Fin 3) K)
    (p₀ p₁ p₂ p₃ x' : Fin 3 → K) :
    EuclideanGeometry.IsOnConic C ((frameHomography p₀ p₁ p₂ p₃).mulVec x') ↔
      EuclideanGeometry.IsOnConic
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) x' :=
  EuclideanGeometry.isOnConic_mulVec C (frameHomography p₀ p₁ p₂ p₃) x'
/-- Inverse conic transformation: under `NoThreeCollinear4`, `x` lies on `C` iff `H⁻¹ x` lies
on `Hᵀ * C * H`. -/
theorem isOnConic_frameHomography_inv_iff (C : Matrix (Fin 3) (Fin 3) K)
    {p₀ p₁ p₂ p₃ : Fin 3 → K} (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) (x : Fin 3 → K) :
    EuclideanGeometry.IsOnConic
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃)
        ((frameHomography p₀ p₁ p₂ p₃)⁻¹.mulVec x) ↔ EuclideanGeometry.IsOnConic C x := by
  rw [← isOnConic_frameHomography_iff, frameHomography_mulVec_inv_mulVec h]
/-- Transformation of `ProjectiveConicSet` under `frameHomography`: `[H x'] ∈ ProjectiveConicSet C`
iff `[x'] ∈ ProjectiveConicSet (Hᵀ * C * H)`. -/
theorem projectiveConicSet_frameHomography_iff (C : Matrix (Fin 3) (Fin 3) K)
    {p₀ p₁ p₂ p₃ : Fin 3 → K} (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) {x' : Fin 3 → K}
    (hx' : x' ≠ 0) :
    Projectivization.mk K ((frameHomography p₀ p₁ p₂ p₃).mulVec x')
        ((frameHomography_mulVec_ne_zero_iff h x').mpr hx') ∈ ProjectiveConicSet C ↔
      Projectivization.mk K x' hx' ∈
        ProjectiveConicSet
          ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) := by
  rw [mk_mem_projectiveConicSet_iff, mk_mem_projectiveConicSet_iff, isOnConic_frameHomography_iff]
/-- The transformed conic matrix $H^\top C H$ is symmetric whenever $C$ is symmetric. -/
theorem isSymm_frameHomography_conj {C : Matrix (Fin 3) (Fin 3) K} (hC : C.IsSymm)
    (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃).IsSymm := isSymm_conj hC
/-- The transformed conic matrix $H^\top C H$ is nonsingular whenever $C$ is nonsingular and
`NoThreeCollinear4 p₀ p₁ p₂ p₃`. -/
theorem det_frameHomography_conj_ne_zero {C : Matrix (Fin 3) (Fin 3) K} (hC : C.det ≠ 0)
    {p₀ p₁ p₂ p₃ : Fin 3 → K} (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃).det ≠ 0 :=
  det_conj_ne_zero hC (frameHomography_det_ne_zero h)
/-- Line tangency transforms covariantly under $C \mapsto H^\top C H$ when
`NoThreeCollinear4 p₀ p₁ p₂ p₃`. -/
theorem isTangentToConic_frameHomography_iff (C : Matrix (Fin 3) (Fin 3) K)
    {p₀ p₁ p₂ p₃ : Fin 3 → K} (h : NoThreeCollinear4 p₀ p₁ p₂ p₃) (l : Fin 3 → K) :
    EuclideanGeometry.IsTangentToConic
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃)
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ.mulVec l) ↔ EuclideanGeometry.IsTangentToConic C l :=
  EuclideanGeometry.isTangentToConic_mulVec_transpose (frameHomography_det_ne_zero h) l
/-- Polarity transforms under $H$ as `polarLine (Hᵀ * C * H) x' = Hᵀ *ᵥ polarLine C (H *ᵥ x')`. -/
theorem polarLine_frameHomography_conj (C : Matrix (Fin 3) (Fin 3) K)
    (p₀ p₁ p₂ p₃ x' : Fin 3 → K) :
    polarLine ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C * frameHomography p₀ p₁ p₂ p₃) x' =
      (frameHomography p₀ p₁ p₂ p₃)ᵀ.mulVec
        (polarLine C ((frameHomography p₀ p₁ p₂ p₃).mulVec x')) := by
  simp only [polarLine_def, Matrix.mul_assoc, ← mulVec_mulVec]

end HomographyField

end ProjectiveFramesAndHomographies

/-! ### Rational Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete rational witness for conic matrices, quadratic evaluation, and polarity on the unit
circle $x^2 + y^2 - 1 = 0$. -/
theorem conic_polarity_witness_rat :
    let C : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 0 0 (-1)
    C.IsSymm ∧ C.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C ![1, 0, 1] ∧
      ¬ EuclideanGeometry.IsOnConic C ![0, 0, 1] ∧
      EuclideanGeometry.IsTangentToConic C (polarLine C ![1, 0, 1]) ∧
      polarPoint C (polarLine C ![1, 0, 1]) = ![1, 0, 1] := by
  intro C
  have hsymm : C.IsSymm := conicMatrix_isSymm 1 0 1 0 0 (-1)
  have hdet : C.det ≠ 0 := by dsimp only [C]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hon : EuclideanGeometry.IsOnConic C ![1, 0, 1] := by
    rw [isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]; norm_num
  have hoff : ¬ EuclideanGeometry.IsOnConic C ![0, 0, 1] := by
    rw [isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]; norm_num
  exact ⟨hsymm, hdet, hon, hoff,
    (isTangentToConic_polarLine_iff_isOnConic hdet ![1, 0, 1]).mpr hon,
    polarPoint_polarLine_eq hdet ![1, 0, 1]⟩

/-- Concrete rational witness of four points in general position (`NoThreeCollinear4`) forming a
projective frame with homography scalars `(1, -1, 1)` and nonsingular homography preserving the
unit circle's nonsingularity and symmetry. -/
theorem frame_homography_witness_rat :
    let C : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 0 0 (-1)
    let p₀ : Fin 3 → ℚ := ![1, 0, 1]
    let p₁ : Fin 3 → ℚ := ![0, 1, 1]
    let p₂ : Fin 3 → ℚ := ![-1, 0, 1]
    let p₃ : Fin 3 → ℚ := ![0, -1, 1]
    let H := frameHomography p₀ p₁ p₂ p₃
    NoThreeCollinear4 p₀ p₁ p₂ p₃ ∧
      homographyScalars p₀ p₁ p₂ p₃ = ![1, -1, 1] ∧
      H.det ≠ 0 ∧ H.mulVec ![1, 1, 1] = p₃ ∧
      (Hᵀ * C * H).IsSymm ∧ (Hᵀ * C * H).det ≠ 0 := by
  intro C p₀ p₁ p₂ p₃ H
  have h012 : Matrix.det ![p₀, p₁, p₂] ≠ 0 := by rw [det_vec3]; norm_num [p₀, p₁, p₂]
  have hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃ := by
    rw [noThreeCollinear4_iff, det_vec3, det_vec3, det_vec3, det_vec3]
    norm_num [p₀, p₁, p₂, p₃]
  have hlam : homographyScalars p₀ p₁ p₂ p₃ = ![1, -1, 1] := by
    refine (eq_homographyScalars_of_mulVec_eq h012 ?_).symm
    rw [mulVec_transpose_of_cols]; ext i; fin_cases i <;> norm_num [p₀, p₁, p₂, p₃]
  have hdetC : C.det ≠ 0 := by dsimp only [C]; rw [conicMatrix_def, det_fin_three]; norm_num
  exact ⟨hntc, hlam, frameHomography_det_ne_zero hntc, frameHomography_mulVec_e3 h012 p₃,
    isSymm_frameHomography_conj (conicMatrix_isSymm 1 0 1 0 0 (-1)) p₀ p₁ p₂ p₃,
    det_frameHomography_conj_ne_zero hdetC hntc⟩

/-- Negative witness over $\mathbb{Q}$: a quadruple with three collinear points fails
`NoThreeCollinear4`. -/
theorem not_noThreeCollinear4_witness_rat :
    ¬ NoThreeCollinear4 (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] ![1, 1, 0] ![0, 0, 1] := by
  rw [noThreeCollinear4_iff, det_vec3]; norm_num

end Witnesses

end Papers.arxiv_2403_08953
