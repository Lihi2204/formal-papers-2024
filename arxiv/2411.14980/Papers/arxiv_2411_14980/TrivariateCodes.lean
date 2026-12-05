module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu,
   Deniz Gündüz, "Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix
   Multiplication", arXiv:2411.14980 (v1), https://arxiv.org/abs/2411.14980v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.CartesianLagrange
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2411_14980.BlockPartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tri-variate Polynomial Codes for Distributed Matrix Multiplication

This module formalizes Section IV-B ("Tri-variate Polynomial Codes") and Row 4 (`Tri`) of Table I
from `arXiv:2411.14980v1` under standard Lean axioms.

The tri-variate scheme encodes the `p₀ × p₁` blocks of `M₀` into `triEncodePoly₀ M₀` in `(x, y)`
(`MvPolynomial.X 0`, `MvPolynomial.X 1`) and the `p₁ × p₂` blocks of `M₁` (with inner block index
reversed) into `triEncodePoly₁ M₁` in `(y, z)` (`MvPolynomial.X 1`, `MvPolynomial.X 2`). Their
product `triProdPoly M₀ M₁` has degrees `< p₀`, `< 2 * p₁ - 1`, and `< p₂`, and its coefficients
at `x ^ n₀ * y ^ (p₁ - 1) * z ^ n₂` recover `blockOfProdMatrix (M₀ * M₁) n₀ n₂`. Decoding over
`sX ×ˢ sY ×ˢ sZ` via `MvPolynomial.trivariateLagrange` reduces both upload overheads to
`δ = (p₁ - 1) / p₁`, while `(x, y, z) = (y ^ (p₁ * p₂), y, y ^ p₁)` via `triCurveEval` recovers
the univariate entangled polynomial code (`epc`) encodings.

## Main declarations

- `Papers.arxiv_2411_14980.triEncodePoly₀`, `Papers.arxiv_2411_14980.triEncodePoly₁`,
  `Papers.arxiv_2411_14980.triProdPoly`, `Papers.arxiv_2411_14980.triEval₀`,
  `Papers.arxiv_2411_14980.triEval₁`, `Papers.arxiv_2411_14980.map_eval_triProdPoly`:
  tri-variate encoding polynomials, product, and worker evaluations.
- `Papers.arxiv_2411_14980.triProdPoly_coeff_target`,
  `Papers.arxiv_2411_14980.triProdPoly_degreeOf_zero_lt`,
  `Papers.arxiv_2411_14980.triProdPoly_degreeOf_one_lt`,
  `Papers.arxiv_2411_14980.triProdPoly_degreeOf_two_lt`: coefficient extraction and bounds.
- `Papers.arxiv_2411_14980.triDecodeMatrix`, `Papers.arxiv_2411_14980.triDecodeMatrix_eq_mul`:
  Cartesian-product Lagrange interpolation decoder over a field `K`.
- `Papers.arxiv_2411_14980.triCurveEval`,
  `Papers.arxiv_2411_14980.triCurveEval_triEncodePoly₀`,
  `Papers.arxiv_2411_14980.triCurveEval_triEncodePoly₁`,
  `Papers.arxiv_2411_14980.triCurveEval_triProdPoly`: 1D curve specialization recovering `epc`.
- `Papers.arxiv_2411_14980.triRecoveryThreshold`, `Papers.arxiv_2411_14980.triUploadCount₀`,
  `Papers.arxiv_2411_14980.triUploadCount₁`,
  `Papers.arxiv_2411_14980.triComplexityOverhead_eq`,
  `Papers.arxiv_2411_14980.triUploadOverhead₀_eq`,
  `Papers.arxiv_2411_14980.triUploadOverhead₁_eq`,
  `Papers.arxiv_2411_14980.triDownloadOverhead_eq`: Table I Row 4 threshold and overheads.

## Source correspondence

- Encoding (Section IV-B, lines 616–621): `triEncodePoly₀`, `triEncodePoly₀_def`,
  `triEncodePoly₀_apply`, `triEncodePoly₁`, `triEncodePoly₁_def`, `triEncodePoly₁_apply`,
  `triProdPoly`, `triProdPoly_def`, `triProdPoly_apply`.
- Coefficients & degrees (lines 622–628): `triProdPoly_coeff_target`,
  `triProdPoly_coeff_target_matrix`, `triEncodePoly₀_degreeOf_zero_le`,
  `triEncodePoly₀_degreeOf_one_le`, `triEncodePoly₀_degreeOf_two`, `triEncodePoly₁_degreeOf_zero`,
  `triEncodePoly₁_degreeOf_one_le`, `triEncodePoly₁_degreeOf_two_le`,
  `triProdPoly_degreeOf_zero_le`, `triProdPoly_degreeOf_one_le`, `triProdPoly_degreeOf_two_le`,
  `triProdPoly_degreeOf_zero_lt`, `triProdPoly_degreeOf_one_lt`, `triProdPoly_degreeOf_two_lt`.
- Grid evaluation & decoding (lines 628–639, 651–656): `triEval₀`, `triEval₀_def`,
  `triEval₀_apply`, `triEval₁`, `triEval₁_def`, `triEval₁_apply`, `eval_triEncodePoly₀`,
  `eval_triEncodePoly₁`, `eval_triProdPoly`, `map_eval_triEncodePoly₀`, `map_eval_triEncodePoly₁`,
  `map_eval_triProdPoly`, `triDecodeMatrix`, `triDecodeMatrix_def`,
  `triDecodeMatrix_eq_mul_of_eq`, `triDecodeMatrix_eq_mul`, `triGrid_card_eq_threshold`,
  `triUploadGrid₀_card`, `triUploadGrid₁_card`.
- Overheads (Table I, line 278; lines 629–658): `triRecoveryThreshold`,
  `triRecoveryThreshold_def`, `triRecoveryThreshold_apply`, `triUploadCount₀`,
  `triUploadCount₀_def`, `triUploadCount₀_apply`, `triUploadCount₁`, `triUploadCount₁_def`,
  `triUploadCount₁_apply`, `triRecoveryThreshold_eq`, `triUploadCount₀_eq_div`,
  `triUploadCount₀_cast_eq_div`, `triUploadCount₁_eq_div`, `triUploadCount₁_cast_eq_div`,
  `triComplexityOverhead_eq`, `triUploadOverhead₀_eq`, `triUploadOverhead₁_eq`,
  `triDownloadOverhead_eq`.
- 1D curve to `epc` (lines 660–669): `triCurveEval`, `triCurveEval_def`, `triCurveEval_C`,
  `triCurveEval_X_zero`, `triCurveEval_X_one`, `triCurveEval_X_two`, `eval_triCurveEval`,
  `triCurveEval_triEncodePoly₀_apply`, `triCurveEval_triEncodePoly₀`,
  `triCurveEval_triEncodePoly₁_apply`, `triCurveEval_triEncodePoly₁`, `triCurveEval_triProdPoly`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial
open PaperLib

namespace Papers.arxiv_2411_14980

/-! ### Tri-variate Polynomial Encoding -/

section Encoding

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*}

/-- Tri-variate encoding polynomial `\tilde{M}_0^{\mathrm{Tri}}(x, y)` in
`MvPolynomial (Fin 3) R`, encoding the `p₀ × p₁` blocks of `M₀` in `(x, y)` (`0, 1`). -/
noncomputable def triEncodePoly₀ [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    Matrix (Fin m₀) (Fin m₁) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
    MvPolynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
      MvPolynomial.X 0 ^ b₀.1 * MvPolynomial.X 1 ^ b₁.1

theorem triEncodePoly₀_def [CommSemiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    triEncodePoly₀ M₀ = Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      MvPolynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
        MvPolynomial.X 0 ^ b₀.1 * MvPolynomial.X 1 ^ b₁.1 := by rfl

@[simp] theorem triEncodePoly₀_apply [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    triEncodePoly₀ M₀ i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      MvPolynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) *
        MvPolynomial.X 0 ^ b₀.1 * MvPolynomial.X 1 ^ b₁.1 := by rfl

/-- Tri-variate encoding polynomial `\tilde{M}_1^{\mathrm{Tri}}(y, z)` in
`MvPolynomial (Fin 3) R`, encoding the `p₁ × p₂` blocks of `M₁` in `(y, z)` (`1, 2`)
with inner index reversed via `Fin.rev b₁` (`p₁ - 1 - b₁.1`). -/
noncomputable def triEncodePoly₁ [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₁) (Fin m₂) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
    MvPolynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) *
      MvPolynomial.X 1 ^ b₁.1 * MvPolynomial.X 2 ^ b₂.1

theorem triEncodePoly₁_def [CommSemiring R] (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    triEncodePoly₁ M₁ = Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      MvPolynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) *
        MvPolynomial.X 1 ^ b₁.1 * MvPolynomial.X 2 ^ b₂.1 := by rfl

@[simp] theorem triEncodePoly₁_apply [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    triEncodePoly₁ M₁ i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      MvPolynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) *
        MvPolynomial.X 1 ^ b₁.1 * MvPolynomial.X 2 ^ b₂.1 := by rfl

/-- Tri-variate product polynomial `\tilde{M}^{\mathrm{Tri}}(x, y, z)`, given by
`\tilde{M}_0^{\mathrm{Tri}}(x, y) * \tilde{M}_1^{\mathrm{Tri}}(y, z)`. -/
noncomputable def triProdPoly [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₀) (Fin m₂) (MvPolynomial (Fin 3) R) :=
  triEncodePoly₀ M₀ * triEncodePoly₁ M₁

theorem triProdPoly_def [CommSemiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    triProdPoly M₀ M₁ = triEncodePoly₀ M₀ * triEncodePoly₁ M₁ := by rfl

theorem triProdPoly_apply [CommSemiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    triProdPoly M₀ M₁ i j = ∑ k : Fin m₁, triEncodePoly₀ M₀ i k * triEncodePoly₁ M₁ k j := by
  rw [triProdPoly_def, Matrix.mul_apply]

/-- Evaluation of `\tilde{M}_0^{\mathrm{Tri}}` at `(x, y)`, independent of `z`. -/
def triEval₀ [Semiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y : R) :
    Matrix (Fin m₀) (Fin m₁) R :=
  Matrix.of fun i j ↦
    ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ b₀ b₁ i j * x ^ b₀.1 * y ^ b₁.1

theorem triEval₀_def [Semiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y : R) :
    triEval₀ M₀ x y = Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      blockOfMatrix₀ M₀ b₀ b₁ i j * x ^ b₀.1 * y ^ b₁.1 := by rfl

@[simp] theorem triEval₀_apply [Semiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y : R) (i : Fin m₀) (j : Fin m₁) :
    triEval₀ M₀ x y i j =
      ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ b₀ b₁ i j * x ^ b₀.1 * y ^ b₁.1 := by rfl

/-- Evaluation of `\tilde{M}_1^{\mathrm{Tri}}` at `(y, z)`, independent of `x`. -/
def triEval₁ [Semiring R] (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y z : R) :
    Matrix (Fin m₁) (Fin m₂) R :=
  Matrix.of fun i j ↦
    ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁, blockOfMatrix₁ M₁ b₁.rev b₂ i j * y ^ b₁.1 * z ^ b₂.1

theorem triEval₁_def [Semiring R] (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y z : R) :
    triEval₁ M₁ y z = Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      blockOfMatrix₁ M₁ b₁.rev b₂ i j * y ^ b₁.1 * z ^ b₂.1 := by rfl

@[simp] theorem triEval₁_apply [Semiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y z : R) (i : Fin m₁) (j : Fin m₂) :
    triEval₁ M₁ y z i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      blockOfMatrix₁ M₁ b₁.rev b₂ i j * y ^ b₁.1 * z ^ b₂.1 := by rfl

/-- Entrywise evaluation of `triEncodePoly₀ M₀` at `![x, y, z]` depends only on `(x, y)`. -/
theorem eval_triEncodePoly₀ [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y z : R) (i : Fin m₀) (j : Fin m₁) :
    (triEncodePoly₀ M₀ i j).eval ![x, y, z] = triEval₀ M₀ x y i j := by
  simp [triEncodePoly₀_apply]

/-- Entrywise evaluation of `triEncodePoly₁ M₁` at `![x, y, z]` depends only on `(y, z)`. -/
theorem eval_triEncodePoly₁ [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x y z : R) (i : Fin m₁) (j : Fin m₂) :
    (triEncodePoly₁ M₁ i j).eval ![x, y, z] = triEval₁ M₁ y z i j := by
  simp [triEncodePoly₁_apply]

/-- Entrywise evaluation of `triProdPoly M₀ M₁` at `![x, y, z]` equals the `(i, j)`-entry of
`triEval₀ M₀ x y * triEval₁ M₁ y z`. -/
@[simp] theorem eval_triProdPoly [CommSemiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x y z : R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).eval ![x, y, z] = (triEval₀ M₀ x y * triEval₁ M₁ y z) i j := by
  simp [triProdPoly_apply, Matrix.mul_apply]

/-- Evaluating `triEncodePoly₀ M₀` entrywise at `![x, y, z]` yields `triEval₀ M₀ x y`. -/
theorem map_eval_triEncodePoly₀ [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y z : R) :
    (triEncodePoly₀ M₀).map (MvPolynomial.eval ![x, y, z]) = triEval₀ M₀ x y := by ext i j; simp

/-- Evaluating `triEncodePoly₁ M₁` entrywise at `![x, y, z]` yields `triEval₁ M₁ y z`. -/
theorem map_eval_triEncodePoly₁ [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x y z : R) :
    (triEncodePoly₁ M₁).map (MvPolynomial.eval ![x, y, z]) = triEval₁ M₁ y z := by ext i j; simp

/-- Evaluating `triProdPoly M₀ M₁` entrywise at `![x, y, z]` yields the product
`triEval₀ M₀ x y * triEval₁ M₁ y z`. -/
theorem map_eval_triProdPoly [CommSemiring R] (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x y z : R) :
    (triProdPoly M₀ M₁).map (MvPolynomial.eval ![x, y, z]) =
      triEval₀ M₀ x y * triEval₁ M₁ y z := by ext i j; simp

end Encoding

/-! ### Coefficient Recovery and Tridegree Bounds -/

section DegreeAndCoeff

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*}

private lemma c_mul_x0_mul_x1 [CommSemiring R] (c : R) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X (1 : Fin 3) ^ b =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma c_mul_x1_mul_x2 [CommSemiring R] (c : R) (b d : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (1 : Fin 3) ^ b * MvPolynomial.X (2 : Fin 3) ^ d =
      MvPolynomial.monomial (Finsupp.single 1 b + Finsupp.single 2 d) c := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma triTargetMonomial_eq_iff {b₀ n₀ : Fin p₀} {b₁ b₁' : Fin p₁} {b₂ n₂ : Fin p₂} :
    Finsupp.single (0 : Fin 3) b₀.1 + Finsupp.single 1 (b₁.1 + b₁'.1) + Finsupp.single 2 b₂.1 =
        Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1 ↔
      b₀ = n₀ ∧ b₂ = n₂ ∧ b₁' = b₁.rev := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    refine ⟨Fin.ext h0, Fin.ext h2, Fin.ext ?_⟩
    have hrev : b₁.rev.1 = p₁ - (b₁.1 + 1) := Fin.val_rev b₁
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    have hrev : b₁.rev.1 = p₁ - (b₁.1 + 1) := Fin.val_rev b₁
    have hsum : b₁.1 + b₁.rev.1 = p₁ - 1 := by omega
    rw [hsum]

private lemma degreeOf_double_monomial_sum_le [CommSemiring R] {ι₁ ι₂ σ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (e : ι₁ → ι₂ → σ →₀ ℕ) (c : ι₁ → ι₂ → R)
    (k : σ) (d : ℕ) (hd : ∀ a ∈ s₁, ∀ b ∈ s₂, e a b k ≤ d) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, MvPolynomial.monomial (e a b) (c a b)).degreeOf k ≤ d := by
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun a ha ↦
    (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun b hb ↦ ?_))
  refine (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_).trans (hd a ha b hb)
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]

/-- Extracting the coefficient of `X 0 ^ n₀.1 * X 1 ^ (p₁ - 1) * X 2 ^ n₂.1` in
`triProdPoly M₀ M₁ i j` recovers the `(i, j)`-entry of the `(n₀, n₂)`-block of `M₀ * M₁`. -/
theorem triProdPoly_coeff_target [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (n₀ : Fin p₀) (n₂ : Fin p₂) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ i j := by
  rw [triProdPoly_apply, MvPolynomial.coeff_sum]
  have hterm (k : Fin m₁) :
      (triEncodePoly₀ M₀ i k * triEncodePoly₁ M₁ k j).coeff
        (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1) =
        ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ b₁ i k * blockOfMatrix₁ M₁ b₁ n₂ k j := by
    rw [triEncodePoly₀_apply, triEncodePoly₁_apply]
    simp_rw [c_mul_x0_mul_x1, c_mul_x1_mul_x2, Finset.sum_mul, Finset.mul_sum,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hadd (b₀ : Fin p₀) (b₁ b₁' : Fin p₁) (b₂ : Fin p₂) :
        (Finsupp.single (0 : Fin 3) b₀.1 + Finsupp.single 1 b₁.1) +
            (Finsupp.single 1 b₁'.1 + Finsupp.single 2 b₂.1) =
          Finsupp.single 0 b₀.1 + Finsupp.single 1 (b₁.1 + b₁'.1) + Finsupp.single 2 b₂.1 := by
      rw [← add_assoc, add_assoc (Finsupp.single 0 b₀.1), ← Finsupp.single_add]
    simp_rw [hadd, triTargetMonomial_eq_iff]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p₀)))
      (t := (Finset.univ : Finset (Fin p₁)))]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_eq_single n₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single n₂ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [Finset.sum_eq_single b₁.rev _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp [Fin.rev_rev]
        · intro b₁' _ hne; simp [hne]
      · intro b₂ _ hne; simp [hne]
    · intro b₀ _ hne; simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_comm, blockOfProdMatrix_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b₁ _ ↦ by rw [Matrix.mul_apply]

/-- Matrix-block version of `triProdPoly_coeff_target`. -/
theorem triProdPoly_coeff_target_matrix [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    Matrix.of (fun i j ↦ (triProdPoly M₀ M₁ i j).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1)) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ := by
  ext i j; exact triProdPoly_coeff_target M₀ M₁ n₀ n₂ i j

/-- Each entry of `triEncodePoly₀ M₀` has degree at most `p₀ - 1` in variable `0` (`x`). -/
theorem triEncodePoly₀_degreeOf_zero_le [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    (triEncodePoly₀ M₀ i j).degreeOf 0 ≤ p₀ - 1 := by
  rw [triEncodePoly₀_apply]; simp_rw [c_mul_x0_mul_x1]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 0 (p₀ - 1) fun b₀ _ b₁ _ ↦ by
    simp [Finsupp.single_eq_of_ne]; omega

/-- Each entry of `triEncodePoly₀ M₀` has degree at most `p₁ - 1` in variable `1` (`y`). -/
theorem triEncodePoly₀_degreeOf_one_le [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    (triEncodePoly₀ M₀ i j).degreeOf 1 ≤ p₁ - 1 := by
  rw [triEncodePoly₀_apply]; simp_rw [c_mul_x0_mul_x1]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 1 (p₁ - 1) fun b₀ _ b₁ _ ↦ by
    simp [Finsupp.single_eq_of_ne]; omega

/-- Each entry of `triEncodePoly₀ M₀` does not depend on variable `2` (`z`). -/
theorem triEncodePoly₀_degreeOf_two [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    (triEncodePoly₀ M₀ i j).degreeOf 2 = 0 := by
  rw [← Nat.le_zero, triEncodePoly₀_apply]; simp_rw [c_mul_x0_mul_x1]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 2 0 (by simp [Finsupp.single_eq_of_ne])

/-- Each entry of `triEncodePoly₁ M₁` does not depend on variable `0` (`x`). -/
theorem triEncodePoly₁_degreeOf_zero [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    (triEncodePoly₁ M₁ i j).degreeOf 0 = 0 := by
  rw [← Nat.le_zero, triEncodePoly₁_apply]; simp_rw [c_mul_x1_mul_x2]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 0 0 (by simp [Finsupp.single_eq_of_ne])

/-- Each entry of `triEncodePoly₁ M₁` has degree at most `p₁ - 1` in variable `1` (`y`). -/
theorem triEncodePoly₁_degreeOf_one_le [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    (triEncodePoly₁ M₁ i j).degreeOf 1 ≤ p₁ - 1 := by
  rw [triEncodePoly₁_apply]; simp_rw [c_mul_x1_mul_x2]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 1 (p₁ - 1) fun b₂ _ b₁ _ ↦ by
    simp [Finsupp.single_eq_of_ne]; omega

/-- Each entry of `triEncodePoly₁ M₁` has degree at most `p₂ - 1` in variable `2` (`z`). -/
theorem triEncodePoly₁_degreeOf_two_le [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    (triEncodePoly₁ M₁ i j).degreeOf 2 ≤ p₂ - 1 := by
  rw [triEncodePoly₁_apply]; simp_rw [c_mul_x1_mul_x2]
  exact degreeOf_double_monomial_sum_le _ _ _ _ 2 (p₂ - 1) fun b₂ _ b₁ _ ↦ by
    simp [Finsupp.single_eq_of_ne]; omega

/-- Each entry of `triProdPoly M₀ M₁` has degree at most `p₀ - 1` in variable `0` (`x`). -/
theorem triProdPoly_degreeOf_zero_le [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 0 ≤ p₀ - 1 := by
  rw [triProdPoly_apply]
  refine (MvPolynomial.degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun k _ ↦
    (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_)
  rw [triEncodePoly₁_degreeOf_zero, add_zero]; exact triEncodePoly₀_degreeOf_zero_le M₀ i k

/-- Each entry of `triProdPoly M₀ M₁` has degree at most `2 * p₁ - 2` in variable `1` (`y`). -/
theorem triProdPoly_degreeOf_one_le [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 1 ≤ 2 * p₁ - 2 := by
  rw [triProdPoly_apply]
  refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun k _ ↦
    (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_)
  have h0 := triEncodePoly₀_degreeOf_one_le M₀ i k
  have h1 := triEncodePoly₁_degreeOf_one_le M₁ k j; omega

/-- Each entry of `triProdPoly M₀ M₁` has degree at most `p₂ - 1` in variable `2` (`z`). -/
theorem triProdPoly_degreeOf_two_le [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 2 ≤ p₂ - 1 := by
  rw [triProdPoly_apply]
  refine (MvPolynomial.degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun k _ ↦
    (MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_)
  rw [triEncodePoly₀_degreeOf_two, zero_add]; exact triEncodePoly₁_degreeOf_two_le M₁ k j

/-- For `0 < p₀`, `triProdPoly M₀ M₁ i j` has degree strictly less than `p₀` in `x`. -/
theorem triProdPoly_degreeOf_zero_lt [CommSemiring R] (hp₀ : 0 < p₀)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 0 < p₀ :=
  Nat.lt_of_le_of_lt (triProdPoly_degreeOf_zero_le M₀ M₁ i j) (Nat.sub_lt hp₀ one_pos)

/-- For `0 < p₁`, `triProdPoly M₀ M₁ i j` has degree strictly less than `2 * p₁ - 1` in `y`. -/
theorem triProdPoly_degreeOf_one_lt [CommSemiring R] (hp₁ : 0 < p₁)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 1 < 2 * p₁ - 1 := by
  have := triProdPoly_degreeOf_one_le M₀ M₁ i j; omega

/-- For `0 < p₂`, `triProdPoly M₀ M₁ i j` has degree strictly less than `p₂` in `z`. -/
theorem triProdPoly_degreeOf_two_lt [CommSemiring R] (hp₂ : 0 < p₂)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (triProdPoly M₀ M₁ i j).degreeOf 2 < p₂ :=
  Nat.lt_of_le_of_lt (triProdPoly_degreeOf_two_le M₀ M₁ i j) (Nat.sub_lt hp₂ one_pos)

end DegreeAndCoeff

/-! ### Recovery Threshold and Table I Row 4 Overheads -/

section Overheads

/-- Recovery threshold `R_{th}^{\mathrm{Tri}} = p₀ * p₂ * (2 * p₁ - 1)` for tri-variate coding. -/
def triRecoveryThreshold (p₀ p₁ p₂ : ℕ) : ℕ := p₀ * p₂ * (2 * p₁ - 1)

theorem triRecoveryThreshold_def (p₀ p₁ p₂ : ℕ) :
    triRecoveryThreshold p₀ p₁ p₂ = p₀ * p₂ * (2 * p₁ - 1) := by rfl

@[simp] theorem triRecoveryThreshold_apply (p₀ p₁ p₂ : ℕ) :
    triRecoveryThreshold p₀ p₁ p₂ = p₀ * p₂ * (2 * p₁ - 1) := by rfl

/-- Number of coded blocks `R₀^{\mathrm{Tri}} = (2 * p₁ - 1) * p₀` uploaded for `M₀`. -/
def triUploadCount₀ (p₀ p₁ : ℕ) : ℕ := (2 * p₁ - 1) * p₀

theorem triUploadCount₀_def (p₀ p₁ : ℕ) : triUploadCount₀ p₀ p₁ = (2 * p₁ - 1) * p₀ := by rfl

@[simp] theorem triUploadCount₀_apply (p₀ p₁ : ℕ) :
    triUploadCount₀ p₀ p₁ = (2 * p₁ - 1) * p₀ := by rfl

/-- Number of coded blocks `R₁^{\mathrm{Tri}} = (2 * p₁ - 1) * p₂` uploaded for `M₁`. -/
def triUploadCount₁ (p₁ p₂ : ℕ) : ℕ := (2 * p₁ - 1) * p₂

theorem triUploadCount₁_def (p₁ p₂ : ℕ) : triUploadCount₁ p₁ p₂ = (2 * p₁ - 1) * p₂ := by rfl

@[simp] theorem triUploadCount₁_apply (p₁ p₂ : ℕ) :
    triUploadCount₁ p₁ p₂ = (2 * p₁ - 1) * p₂ := by rfl

/-- Expanded recovery threshold `R_{th}^{\mathrm{Tri}} = p₀ * p₂ * p₁ + p₀ * p₂ * (p₁ - 1)`. -/
theorem triRecoveryThreshold_eq (p₀ p₁ p₂ : ℕ) :
    triRecoveryThreshold p₀ p₁ p₂ = p₀ * p₂ * p₁ + p₀ * p₂ * (p₁ - 1) := by
  simp only [triRecoveryThreshold_apply]; rw [show 2 * p₁ - 1 = p₁ + (p₁ - 1) by omega, mul_add]

/-- Upload count identity `R₀^{\mathrm{Tri}} = R_{th}^{\mathrm{Tri}} / p₂` in `ℕ` for `0 < p₂`. -/
theorem triUploadCount₀_eq_div {p₀ p₁ p₂ : ℕ} (hp₂ : 0 < p₂) :
    triUploadCount₀ p₀ p₁ = triRecoveryThreshold p₀ p₁ p₂ / p₂ := by
  simp only [triUploadCount₀_apply, triRecoveryThreshold_apply]
  rw [mul_right_comm, mul_comm p₀ (2 * p₁ - 1), Nat.mul_div_cancel _ hp₂]

/-- Rational upload count identity `R₀^{\mathrm{Tri}} = R_{th}^{\mathrm{Tri}} / p₂`. -/
theorem triUploadCount₀_cast_eq_div {p₀ p₁ p₂ : ℕ} (hp₂ : 0 < p₂) :
    (triUploadCount₀ p₀ p₁ : ℚ) = (triRecoveryThreshold p₀ p₁ p₂ : ℚ) / (p₂ : ℚ) := by
  simp only [triUploadCount₀_apply, triRecoveryThreshold_apply]; push_cast; field_simp

/-- Upload count identity `R₁^{\mathrm{Tri}} = R_{th}^{\mathrm{Tri}} / p₀` in `ℕ` for `0 < p₀`. -/
theorem triUploadCount₁_eq_div {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) :
    triUploadCount₁ p₁ p₂ = triRecoveryThreshold p₀ p₁ p₂ / p₀ := by
  simp only [triUploadCount₁_apply, triRecoveryThreshold_apply]
  rw [mul_comm p₀ p₂, mul_assoc p₂ p₀, mul_comm p₀ (2 * p₁ - 1), ← mul_assoc,
    mul_comm p₂ (2 * p₁ - 1), Nat.mul_div_cancel _ hp₀]

/-- Rational upload count identity `R₁^{\mathrm{Tri}} = R_{th}^{\mathrm{Tri}} / p₀`. -/
theorem triUploadCount₁_cast_eq_div {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) :
    (triUploadCount₁ p₁ p₂ : ℚ) = (triRecoveryThreshold p₀ p₁ p₂ : ℚ) / (p₀ : ℚ) := by
  simp only [triUploadCount₁_apply, triRecoveryThreshold_apply]; push_cast; field_simp

/-- Computation complexity overhead `δ^{\mathrm{Tri}} = (p₁ - 1) / p₁`. -/
theorem triComplexityOverhead_eq {p₀ p₁ p₂ : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) / (p₁ : ℚ) := by
  simp only [complexityOverhead_apply, triRecoveryThreshold_apply]
  push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * p₁)]; push_cast; field_simp; ring

/-- Upload communication overhead for `M₀`: `δ_{u,0}^{\mathrm{Tri}} = δ^{\mathrm{Tri}}`. -/
theorem triUploadOverhead₀_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (triUploadCount₀ p₀ p₁) =
      complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  simp only [uploadOverhead₀_apply, triUploadCount₀_apply, complexityOverhead_apply,
    triRecoveryThreshold_apply]; push_cast; field_simp

/-- Upload communication overhead for `M₁`: `δ_{u,1}^{\mathrm{Tri}} = δ^{\mathrm{Tri}}`. -/
theorem triUploadOverhead₁_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (triUploadCount₁ p₁ p₂) =
      complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) := by
  simp only [uploadOverhead₁_apply, triUploadCount₁_apply, complexityOverhead_apply,
    triRecoveryThreshold_apply]; push_cast; field_simp

/-- Download communication overhead `δ_d^{\mathrm{Tri}} = (p₁ - 1) + p₁ * δ^{\mathrm{Tri}}`. -/
theorem triDownloadOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) + (p₁ : ℚ) * complexityOverhead p₀ p₁ p₂ (triRecoveryThreshold p₀ p₁ p₂) :=
  downloadOverhead_eq hp₀ hp₁ hp₂

end Overheads

/-! ### Cartesian-Product Decoding over a Field -/

section Decoding

/-- Tri-variate Cartesian-product decoder over a field `K`: interpolates worker evaluations on
`sX ×ˢ sY ×ˢ sZ` via `MvPolynomial.trivariateLagrange`, extracts the coefficient of
`X 0 ^ n₀.1 * X 1 ^ (p₁ - 1) * X 2 ^ n₂.1`, and assembles the `p₀ × p₂` product blocks. -/
noncomputable def triDecodeMatrix {K : Type*} [Field K]
    {ι₀ ι₁ ι₂ : Type*} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    (p₀ p₁ p₂ : ℕ) {m₀ m₂ : ℕ} (sX : Finset ι₀) (sY : Finset ι₁) (sZ : Finset ι₂)
    (vX : ι₀ → K) (vY : ι₁ → K) (vZ : ι₂ → K)
    (evals : ι₀ → ι₁ → ι₂ → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) K :=
  matrixOfProdBlocks fun n₀ n₂ ↦ Matrix.of fun i j ↦
    (PaperLib.MvPolynomial.trivariateLagrange sX sY sZ vX vY vZ
      fun x y z ↦ evals x y z i j).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1)

theorem triDecodeMatrix_def {K : Type*} [Field K]
    {ι₀ ι₁ ι₂ : Type*} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    (p₀ p₁ p₂ : ℕ) {m₀ m₂ : ℕ} (sX : Finset ι₀) (sY : Finset ι₁) (sZ : Finset ι₂)
    (vX : ι₀ → K) (vY : ι₁ → K) (vZ : ι₂ → K)
    (evals : ι₀ → ι₁ → ι₂ → Matrix (Fin m₀) (Fin m₂) K) :
    triDecodeMatrix p₀ p₁ p₂ sX sY sZ vX vY vZ evals =
      matrixOfProdBlocks fun n₀ n₂ ↦ Matrix.of fun i j ↦
        (PaperLib.MvPolynomial.trivariateLagrange sX sY sZ vX vY vZ
          fun x y z ↦ evals x y z i j).coeff
          (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1) + Finsupp.single 2 n₂.1) := by rfl

/-- Exact recovery of `M₀ * M₁` from any worker table `evals` agreeing with
`triEval₀ M₀ (vX x) (vY y) * triEval₁ M₁ (vY y) (vZ z)` on `sX ×ˢ sY ×ˢ sZ`. -/
theorem triDecodeMatrix_eq_mul_of_eq {K : Type*} [Field K]
    {ι₀ ι₁ ι₂ : Type*} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sX : Finset ι₀} {sY : Finset ι₁} {sZ : Finset ι₂}
    {vX : ι₀ → K} {vY : ι₁ → K} {vZ : ι₂ → K}
    (hsX : sX.card = p₀) (hsY : sY.card = 2 * p₁ - 1) (hsZ : sZ.card = p₂)
    (hvX : Set.InjOn vX sX) (hvY : Set.InjOn vY sY) (hvZ : Set.InjOn vZ sZ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    (evals : ι₀ → ι₁ → ι₂ → Matrix (Fin m₀) (Fin m₂) K)
    (hevals : ∀ x ∈ sX, ∀ y ∈ sY, ∀ z ∈ sZ,
      evals x y z = triEval₀ M₀ (vX x) (vY y) * triEval₁ M₁ (vY y) (vZ z)) :
    triDecodeMatrix p₀ p₁ p₂ sX sY sZ vX vY vZ evals = M₀ * M₁ := by
  have hsX_ne : sX.Nonempty := Finset.card_pos.mp (hsX ▸ hp₀)
  have hsY_ne : sY.Nonempty := Finset.card_pos.mp (hsY ▸ by omega)
  have hsZ_ne : sZ.Nonempty := Finset.card_pos.mp (hsZ ▸ hp₂)
  have hpoly (i : Fin m₀) (j : Fin m₂) :
      PaperLib.MvPolynomial.trivariateLagrange sX sY sZ vX vY vZ (fun x y z ↦ evals x y z i j) =
        triProdPoly M₀ M₁ i j := by
    refine PaperLib.MvPolynomial.eq_of_degreeOf_lt_of_eval_fin3_eq hvX hvY hvZ
      (PaperLib.MvPolynomial.degreeOf_trivariateLagrange_zero_lt hvX hvY hvZ _ hsX_ne)
      (PaperLib.MvPolynomial.degreeOf_trivariateLagrange_one_lt hvX hvY hvZ _ hsY_ne)
      (PaperLib.MvPolynomial.degreeOf_trivariateLagrange_two_lt hvX hvY hvZ _ hsZ_ne)
      (hsX ▸ triProdPoly_degreeOf_zero_lt hp₀ M₀ M₁ i j)
      (hsY ▸ triProdPoly_degreeOf_one_lt hp₁ M₀ M₁ i j)
      (hsZ ▸ triProdPoly_degreeOf_two_lt hp₂ M₀ M₁ i j) fun x hx y hy z hz ↦ ?_
    rw [PaperLib.MvPolynomial.eval_trivariateLagrange_at_node hvX hvY hvZ _ hx hy hz,
      eval_triProdPoly, hevals x hx y hy z hz]
  rw [triDecodeMatrix_def]; apply ext_prodBlocks; intro n₀ n₂
  rw [blockOfProdMatrix_matrixOfProdBlocks]; ext i j
  rw [Matrix.of_apply, hpoly i j, triProdPoly_coeff_target M₀ M₁ n₀ n₂ i j]

/-- Exact recovery of `M₀ * M₁` by `triDecodeMatrix` on `sX ×ˢ sY ×ˢ sZ`. -/
theorem triDecodeMatrix_eq_mul {K : Type*} [Field K]
    {ι₀ ι₁ ι₂ : Type*} [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sX : Finset ι₀} {sY : Finset ι₁} {sZ : Finset ι₂}
    {vX : ι₀ → K} {vY : ι₁ → K} {vZ : ι₂ → K}
    (hsX : sX.card = p₀) (hsY : sY.card = 2 * p₁ - 1) (hsZ : sZ.card = p₂)
    (hvX : Set.InjOn vX sX) (hvY : Set.InjOn vY sY) (hvZ : Set.InjOn vZ sZ)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) :
    triDecodeMatrix p₀ p₁ p₂ sX sY sZ vX vY vZ
      (fun x y z ↦ triEval₀ M₀ (vX x) (vY y) * triEval₁ M₁ (vY y) (vZ z)) = M₀ * M₁ :=
  triDecodeMatrix_eq_mul_of_eq hp₀ hp₁ hp₂ hsX hsY hsZ hvX hvY hvZ M₀ M₁ _ fun _ _ _ _ _ _ ↦ rfl

/-- The subtask grid `sX ×ˢ sY ×ˢ sZ` has cardinality `triRecoveryThreshold p₀ p₁ p₂`. -/
theorem triGrid_card_eq_threshold {ι₀ ι₁ ι₂ : Type*} {p₀ p₁ p₂ : ℕ}
    {sX : Finset ι₀} {sY : Finset ι₁} {sZ : Finset ι₂}
    (hsX : sX.card = p₀) (hsY : sY.card = 2 * p₁ - 1) (hsZ : sZ.card = p₂) :
    (sX ×ˢ sY ×ˢ sZ).card = triRecoveryThreshold p₀ p₁ p₂ := by
  simp only [Finset.card_product, hsX, hsY, hsZ, triRecoveryThreshold_apply]; ring

/-- The upload grid `sX ×ˢ sY` for `M₀` has cardinality `triUploadCount₀ p₀ p₁`. -/
theorem triUploadGrid₀_card {ι₀ ι₁ : Type*} {p₀ p₁ : ℕ} {sX : Finset ι₀} {sY : Finset ι₁}
    (hsX : sX.card = p₀) (hsY : sY.card = 2 * p₁ - 1) :
    (sX ×ˢ sY).card = triUploadCount₀ p₀ p₁ := by
  simp only [Finset.card_product, hsX, hsY, triUploadCount₀_apply]; ring

/-- The upload grid `sY ×ˢ sZ` for `M₁` has cardinality `triUploadCount₁ p₁ p₂`. -/
theorem triUploadGrid₁_card {ι₁ ι₂ : Type*} {p₁ p₂ : ℕ} {sY : Finset ι₁} {sZ : Finset ι₂}
    (hsY : sY.card = 2 * p₁ - 1) (hsZ : sZ.card = p₂) :
    (sY ×ˢ sZ).card = triUploadCount₁ p₁ p₂ := by
  simp only [Finset.card_product, hsY, hsZ, triUploadCount₁_apply]

end Decoding

/-! ### Reduction to Univariate Entangled Polynomial Codes on a 1D Curve -/

section CurveReduction

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*}

/-- One-dimensional curve specialization `MvPolynomial (Fin 3) R →ₐ[R] R[X]` sending
`(x, y, z) ↦ (y ^ (p₁ * p₂), y, y ^ p₁)`. -/
noncomputable def triCurveEval {R : Type*} [CommSemiring R] (p₁ p₂ : ℕ) :
    MvPolynomial (Fin 3) R →ₐ[R] R[X] :=
  MvPolynomial.aeval ![Polynomial.X ^ (p₁ * p₂), Polynomial.X, Polynomial.X ^ p₁]

theorem triCurveEval_def [CommSemiring R] (p₁ p₂ : ℕ) :
    (triCurveEval p₁ p₂ : MvPolynomial (Fin 3) R →ₐ[R] R[X]) =
      MvPolynomial.aeval ![Polynomial.X ^ (p₁ * p₂), Polynomial.X, Polynomial.X ^ p₁] := by rfl

theorem triCurveEval_C [CommSemiring R] (p₁ p₂ : ℕ) (r : R) :
    triCurveEval p₁ p₂ (MvPolynomial.C r : MvPolynomial (Fin 3) R) = Polynomial.C r := by
  rw [triCurveEval_def, MvPolynomial.aeval_C, Polynomial.C_eq_algebraMap]

@[simp] theorem triCurveEval_X_zero [CommSemiring R] (p₁ p₂ : ℕ) :
    triCurveEval p₁ p₂ (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) =
      Polynomial.X ^ (p₁ * p₂) := by rw [triCurveEval_def, MvPolynomial.aeval_X]; rfl

@[simp] theorem triCurveEval_X_one [CommSemiring R] (p₁ p₂ : ℕ) :
    triCurveEval p₁ p₂ (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) = Polynomial.X := by
  rw [triCurveEval_def, MvPolynomial.aeval_X]; rfl

@[simp] theorem triCurveEval_X_two [CommSemiring R] (p₁ p₂ : ℕ) :
    triCurveEval p₁ p₂ (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) = Polynomial.X ^ p₁ := by
  rw [triCurveEval_def, MvPolynomial.aeval_X]; rfl

/-- Evaluating `triCurveEval p₁ p₂ p` at `y : R` equals `p.eval ![y ^ (p₁ * p₂), y, y ^ p₁]`. -/
theorem eval_triCurveEval [CommSemiring R] (p₁ p₂ : ℕ) (p : MvPolynomial (Fin 3) R) (y : R) :
    (triCurveEval p₁ p₂ p).eval y = p.eval ![y ^ (p₁ * p₂), y, y ^ p₁] := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul]; fin_cases i <;> simp

/-- Curve specialization of `triEncodePoly₀ M₀ i j` gives the univariate `epc` encoding. -/
theorem triCurveEval_triEncodePoly₀_apply [CommSemiring R] {p₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (i : Fin m₀) (j : Fin m₁) :
    triCurveEval p₁ p₂ (triEncodePoly₀ M₀ i j) = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) * Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1) := by
  simp [triEncodePoly₀_apply, map_sum, map_mul, map_pow, pow_mul, pow_add, mul_assoc]

/-- Curve specialization of `triEncodePoly₀ M₀` gives the univariate `epc` encoding matrix. -/
theorem triCurveEval_triEncodePoly₀ [CommSemiring R] {p₂ : ℕ}
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    (triEncodePoly₀ M₀).map (triCurveEval p₁ p₂) = Matrix.of fun i j ↦
      ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
        Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) * Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1) :=
  Matrix.ext fun i j ↦ triCurveEval_triEncodePoly₀_apply (p₂ := p₂) M₀ i j

/-- Curve specialization of `triEncodePoly₁ M₁ i j` gives the univariate `epc` encoding. -/
theorem triCurveEval_triEncodePoly₁_apply [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₁) (j : Fin m₂) :
    triCurveEval p₁ p₂ (triEncodePoly₁ M₁ i j) = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) * Polynomial.X ^ (p₁ * b₂.1 + b₁.1) := by
  simp only [triEncodePoly₁_apply, map_sum, map_mul, map_pow, triCurveEval_C,
    triCurveEval_X_one, triCurveEval_X_two, ← pow_mul, mul_assoc, ← pow_add]
  exact Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    by rw [Nat.add_comm b₁.1]

/-- Curve specialization of `triEncodePoly₁ M₁` gives the univariate `epc` encoding matrix. -/
theorem triCurveEval_triEncodePoly₁ [CommSemiring R]
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (triEncodePoly₁ M₁).map (triCurveEval p₁ p₂) = Matrix.of fun i j ↦
      ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
        Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) * Polynomial.X ^ (p₁ * b₂.1 + b₁.1) :=
  Matrix.ext fun i j ↦ triCurveEval_triEncodePoly₁_apply M₁ i j

/-- Specializing `triProdPoly M₀ M₁` along `(x, y, z) = (y ^ (p₁ * p₂), y, y ^ p₁)` equals the
product of the univariate `epc` encoding matrices. -/
theorem triCurveEval_triProdPoly [CommSemiring R]
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (triProdPoly M₀ M₁).map (triCurveEval p₁ p₂) =
      (Matrix.of fun i j ↦ ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
        Polynomial.C (blockOfMatrix₀ M₀ b₀ b₁ i j) * Polynomial.X ^ (p₁ * p₂ * b₀.1 + b₁.1)) *
      (Matrix.of fun i j ↦ ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
        Polynomial.C (blockOfMatrix₁ M₁ b₁.rev b₂ i j) * Polynomial.X ^ (p₁ * b₂.1 + b₁.1)) := by
  rw [← triCurveEval_triEncodePoly₀ (p₂ := p₂) M₀, ← triCurveEval_triEncodePoly₁ M₁]
  exact Matrix.ext fun i j ↦ by simp [triProdPoly_apply, Matrix.mul_apply, map_sum, map_mul]

end CurveReduction

end Papers.arxiv_2411_14980
