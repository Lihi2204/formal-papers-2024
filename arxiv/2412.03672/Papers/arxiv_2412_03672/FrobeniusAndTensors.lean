module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius Inner Product, 4-Index Tensor Contractions, and Completeness Identities

This module formalizes the complex matrix Frobenius-Hermitian calculus, 4-index tensor
double-contraction operators, and orthonormal eigenvector completeness identities used in the
adjoint-state derivation of optimal control within time-dependent Hartree-Fock (TDHF) theory
(Bhat, Bassi, and Isborn, 2024, Section 2 and Appendix).

## Main declarations

* `Papers.arxiv_2412_03672.frobeniusInner` — the Frobenius inner product
  `(Aᴴ * B).trace` on complex `n × n` matrices, together with linearity, conjugation, cyclic
  adjoint, Hermitian reality, commutator orthogonality, and nondegeneracy lemmas.
* `Papers.arxiv_2412_03672.Tensor4`, `Papers.arxiv_2412_03672.leftContract`,
  `Papers.arxiv_2412_03672.rightContract`, `Papers.arxiv_2412_03672.conjTensor4` —
  4-index complex tensors, left and right double-index contractions with `n × n` matrices,
  entrywise conjugation, linearity APIs, and the contraction adjoint identity
  `frobeniusInner_leftContract`.
* `Papers.arxiv_2412_03672.sum_col_mul_row_star_eq_one`,
  `Papers.arxiv_2412_03672.sum_eigenvector_outer_eq_one`,
  `Papers.arxiv_2412_03672.trace_mul_cycle'` — completeness of outer products of an
  orthonormal basis (and of a Hermitian matrix's eigenbasis) and cyclic trace identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03672

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

section Frobenius

variable {n : Type*} [Fintype n]

/-- The Frobenius inner product `(Aᴴ * B).trace` on complex `n × n` matrices. -/
@[expose]
def frobeniusInner (A B : Matrix n n ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Definitional unfolding of `frobeniusInner` as `(Aᴴ * B).trace`. -/
theorem frobeniusInner_def (A B : Matrix n n ℂ) :
    frobeniusInner A B = (Aᴴ * B).trace :=
  rfl

/-- `frobeniusInner A B` agrees with the scoped Frobenius inner product `⟪A, B⟫_ℂ`. -/
theorem frobeniusInner_eq_inner (A B : Matrix n n ℂ) :
    frobeniusInner A B = ⟪A, B⟫_ℂ :=
  (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B).symm

/-- Entrywise sum formula `frobeniusInner A B = ∑ i, ∑ j, star (A j i) * B j i`. -/
theorem frobeniusInner_eq_sum (A B : Matrix n n ℂ) :
    frobeniusInner A B = ∑ i, ∑ j, star (A j i) * B j i := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- Swapped entrywise sum formula `frobeniusInner A B = ∑ i, ∑ j, star (A i j) * B i j`. -/
theorem frobeniusInner_eq_sum_comm (A B : Matrix n n ℂ) :
    frobeniusInner A B = ∑ i, ∑ j, star (A i j) * B i j := by
  rw [frobeniusInner_eq_sum, Finset.sum_comm]

@[simp, grind =]
theorem frobeniusInner_zero_left (B : Matrix n n ℂ) :
    frobeniusInner 0 B = 0 := by
  simp [frobeniusInner]

@[simp, grind =]
theorem frobeniusInner_zero_right (A : Matrix n n ℂ) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner]

@[simp, grind =]
theorem frobeniusInner_add_left (A₁ A₂ B : Matrix n n ℂ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp [frobeniusInner, Matrix.conjTranspose_add, Matrix.add_mul]

@[simp, grind =]
theorem frobeniusInner_add_right (A B₁ B₂ : Matrix n n ℂ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp [frobeniusInner, Matrix.mul_add]

@[simp, grind =]
theorem frobeniusInner_sub_left (A₁ A₂ B : Matrix n n ℂ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp [frobeniusInner, Matrix.conjTranspose_sub, Matrix.sub_mul]

@[simp, grind =]
theorem frobeniusInner_sub_right (A B₁ B₂ : Matrix n n ℂ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  simp [frobeniusInner, Matrix.mul_sub]

@[simp, grind =]
theorem frobeniusInner_neg_left (A B : Matrix n n ℂ) :
    frobeniusInner (-A) B = -frobeniusInner A B := by
  simp [frobeniusInner]

@[simp, grind =]
theorem frobeniusInner_neg_right (A B : Matrix n n ℂ) :
    frobeniusInner A (-B) = -frobeniusInner A B := by
  simp [frobeniusInner]

@[simp, grind =]
theorem frobeniusInner_smul_left (c : ℂ) (A B : Matrix n n ℂ) :
    frobeniusInner (c • A) B = star c * frobeniusInner A B := by
  simp [frobeniusInner, Matrix.conjTranspose_smul]

@[simp, grind =]
theorem frobeniusInner_smul_right (c : ℂ) (A B : Matrix n n ℂ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp [frobeniusInner]

/-- Moving a complex scalar from the right factor to the left factor conjugates the scalar:
`frobeniusInner A (c • B) = frobeniusInner (star c • A) B`. -/
theorem frobeniusInner_smul_right_eq_left (c : ℂ) (A B : Matrix n n ℂ) :
    frobeniusInner A (c • B) = frobeniusInner (star c • A) B := by
  simp

/-- Real scalar homogeneity in the left argument of `frobeniusInner`. -/
theorem frobeniusInner_real_smul_left (r : ℝ) (A B : Matrix n n ℂ) :
    frobeniusInner (r • A) B = (r : ℂ) * frobeniusInner A B := by
  rw [← Complex.coe_smul, frobeniusInner_smul_left, Complex.star_def, Complex.conj_ofReal]

/-- Real scalar homogeneity in the right argument of `frobeniusInner`. -/
theorem frobeniusInner_real_smul_right (r : ℝ) (A B : Matrix n n ℂ) :
    frobeniusInner A (r • B) = (r : ℂ) * frobeniusInner A B := by
  rw [← Complex.coe_smul, frobeniusInner_smul_right]

/-- Real scalar homogeneity for `(frobeniusInner (r • A) B).re`. -/
theorem re_frobeniusInner_real_smul_left (r : ℝ) (A B : Matrix n n ℂ) :
    (frobeniusInner (r • A) B).re = r * (frobeniusInner A B).re := by
  rw [frobeniusInner_real_smul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Real scalar homogeneity for `(frobeniusInner A (r • B)).re`. -/
theorem re_frobeniusInner_real_smul_right (r : ℝ) (A B : Matrix n n ℂ) :
    (frobeniusInner A (r • B)).re = r * (frobeniusInner A B).re := by
  rw [frobeniusInner_real_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Pairing with the identity matrix on the left recovers `A.trace`. -/
theorem frobeniusInner_one_left [DecidableEq n] (A : Matrix n n ℂ) :
    frobeniusInner 1 A = A.trace := by
  simp [frobeniusInner]

/-- Pairing with the identity matrix on the right recovers `Aᴴ.trace`. -/
theorem frobeniusInner_one_right [DecidableEq n] (A : Matrix n n ℂ) :
    frobeniusInner A 1 = Aᴴ.trace := by
  simp [frobeniusInner]

/-- Complex conjugation of `frobeniusInner A B` conjugates both matrix arguments entrywise. -/
theorem star_frobeniusInner (A B : Matrix n n ℂ) :
    star (frobeniusInner A B) = frobeniusInner (A.map star) (B.map star) := by
  simp only [frobeniusInner_eq_sum, star_sum, star_mul', star_star, Matrix.map_apply]

/-- Conjugate symmetry `star (frobeniusInner A B) = frobeniusInner B A`. -/
theorem star_frobeniusInner_eq_swap (A B : Matrix n n ℂ) :
    star (frobeniusInner A B) = frobeniusInner B A := by
  simp only [frobeniusInner_eq_sum, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sum of swapped Frobenius inner products equals twice the real part. -/
theorem frobeniusInner_add_swap (A B : Matrix n n ℂ) :
    frobeniusInner A B + frobeniusInner B A = 2 * ((frobeniusInner A B).re : ℂ) := by
  rw [← star_frobeniusInner_eq_swap B A, Complex.star_def, Complex.conj_re, add_comm,
    Complex.add_conj]
  push_cast
  rfl

/-- Symmetry of the real part `(frobeniusInner A B).re = (frobeniusInner B A).re`. -/
theorem re_frobeniusInner_swap (A B : Matrix n n ℂ) :
    (frobeniusInner A B).re = (frobeniusInner B A).re := by
  rw [← star_frobeniusInner_eq_swap, Complex.star_def, Complex.conj_re]

/-- `frobeniusInner A A` equals the squared Frobenius norm coerced to `ℂ`. -/
theorem frobeniusInner_self_eq_norm_sq (A : Matrix n n ℂ) :
    frobeniusInner A A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [frobeniusInner_eq_inner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Real part of `frobeniusInner A A` expressed as the entrywise sum of `Complex.normSq`. -/
theorem re_frobeniusInner_self (A : Matrix n n ℂ) :
    (frobeniusInner A A).re = ∑ i, ∑ j, Complex.normSq (A j i) := by
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]

/-- Nonnegativity of `(frobeniusInner A A).re`. -/
theorem re_frobeniusInner_self_nonneg (A : Matrix n n ℂ) :
    0 ≤ (frobeniusInner A A).re := by
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg ‖A‖

/-- Definiteness `frobeniusInner A A = 0 ↔ A = 0`. -/
theorem frobeniusInner_self_eq_zero_iff (A : Matrix n n ℂ) :
    frobeniusInner A A = 0 ↔ A = 0 := by
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- Real-part definiteness `(frobeniusInner A A).re = 0 ↔ A = 0`. -/
theorem re_frobeniusInner_self_eq_zero_iff (A : Matrix n n ℂ) :
    (frobeniusInner A A).re = 0 ↔ A = 0 := by
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero]

/-- Invariance of `(frobeniusInner A B).re` under entrywise complex conjugation of both matrices. -/
theorem re_frobeniusInner_conj (A B : Matrix n n ℂ) :
    (frobeniusInner A B).re = (frobeniusInner (A.map star) (B.map star)).re := by
  rw [← star_frobeniusInner, Complex.star_def, Complex.conj_re]

/-- Conjugate-transpose duality `frobeniusInner A B = frobeniusInner Bᴴ Aᴴ`. -/
theorem frobeniusInner_eq_conjTranspose (A B : Matrix n n ℂ) :
    frobeniusInner A B = frobeniusInner Bᴴ Aᴴ := by
  simp only [frobeniusInner, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm Aᴴ B]

/-- Left multiplication adjoint identity `frobeniusInner A (Q * B) = frobeniusInner (Qᴴ * A) B`. -/
theorem frobeniusInner_mul_left (A Q B : Matrix n n ℂ) :
    frobeniusInner A (Q * B) = frobeniusInner (Qᴴ * A) B := by
  simp only [frobeniusInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Right multiplication adjoint identity `frobeniusInner A (B * Q) = frobeniusInner (A * Qᴴ) B`. -/
theorem frobeniusInner_mul_right (A B Q : Matrix n n ℂ) :
    frobeniusInner A (B * Q) = frobeniusInner (A * Qᴴ) B := by
  rw [frobeniusInner, frobeniusInner, Matrix.trace_mul_comm Aᴴ (B * Q)]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact (Matrix.trace_mul_cycle Q Aᴴ B).symm

/-- Two-sided multiplication adjoint identity
`frobeniusInner A (U * B * V) = frobeniusInner (Uᴴ * A * Vᴴ) B`. -/
theorem frobeniusInner_mul_left_right (A U B V : Matrix n n ℂ) :
    frobeniusInner A (U * B * V) = frobeniusInner (Uᴴ * A * Vᴴ) B := by
  rw [frobeniusInner_mul_right, frobeniusInner_mul_left, Matrix.mul_assoc]

/-- Conjugate-transpose right-factor identity
`star (frobeniusInner A (B * Xᴴ)) = frobeniusInner (Aᴴ * B) X`. -/
theorem star_frobeniusInner_mul_conjTranspose_right (A B X : Matrix n n ℂ) :
    star (frobeniusInner A (B * Xᴴ)) = frobeniusInner (Aᴴ * B) X := by
  rw [star_frobeniusInner_eq_swap, frobeniusInner_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    frobeniusInner_mul_right, Matrix.conjTranspose_conjTranspose]

/-- Conjugate-transpose left-factor identity
`star (frobeniusInner A (Xᴴ * B)) = frobeniusInner (B * Aᴴ) X`. -/
theorem star_frobeniusInner_conjTranspose_mul_left (A X B : Matrix n n ℂ) :
    star (frobeniusInner A (Xᴴ * B)) = frobeniusInner (B * Aᴴ) X := by
  rw [star_frobeniusInner_eq_swap, frobeniusInner_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    frobeniusInner_mul_left, Matrix.conjTranspose_conjTranspose]

/-- Real-part identity `(frobeniusInner A (B * Xᴴ)).re = (frobeniusInner (Aᴴ * B) X).re`. -/
theorem re_frobeniusInner_mul_conjTranspose_right (A B X : Matrix n n ℂ) :
    (frobeniusInner A (B * Xᴴ)).re = (frobeniusInner (Aᴴ * B) X).re := by
  rw [← star_frobeniusInner_mul_conjTranspose_right, Complex.star_def, Complex.conj_re]

/-- Real-part identity `(frobeniusInner A (Xᴴ * B)).re = (frobeniusInner (B * Aᴴ) X).re`. -/
theorem re_frobeniusInner_conjTranspose_mul_left (A X B : Matrix n n ℂ) :
    (frobeniusInner A (Xᴴ * B)).re = (frobeniusInner (B * Aᴴ) X).re := by
  rw [← star_frobeniusInner_conjTranspose_mul_left, Complex.star_def, Complex.conj_re]

/-- Adjoint variation identity for `X + Xᴴ` inside `(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_add_conjTranspose_self (A X : Matrix n n ℂ) :
    (frobeniusInner A (X + Xᴴ)).re = (frobeniusInner (A + Aᴴ) X).re := by
  have h : (frobeniusInner A Xᴴ).re = (frobeniusInner Aᴴ X).re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_frobeniusInner_eq_swap,
      frobeniusInner_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re, h]

/-- Adjoint variation identity for `X * Y + (X * Y)ᴴ` inside `(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_add_conjTranspose (A X Y : Matrix n n ℂ) :
    (frobeniusInner A (X * Y + (X * Y)ᴴ)).re =
      (frobeniusInner (A * Yᴴ + Aᴴ * Yᴴ) X).re := by
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re,
    frobeniusInner_mul_right, Matrix.conjTranspose_mul,
    re_frobeniusInner_mul_conjTranspose_right]

/-- Adjoint variation identity for `X * Y - (X * Y)ᴴ` inside `(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_sub_conjTranspose (A X Y : Matrix n n ℂ) :
    (frobeniusInner A (X * Y - (X * Y)ᴴ)).re =
      (frobeniusInner (A * Yᴴ - Aᴴ * Yᴴ) X).re := by
  rw [frobeniusInner_sub_right, frobeniusInner_sub_left, Complex.sub_re, Complex.sub_re,
    frobeniusInner_mul_right, Matrix.conjTranspose_mul,
    re_frobeniusInner_mul_conjTranspose_right]

/-- Cyclic adjoint variation identity for `Y * X + (Y * X)ᴴ` inside `(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_add_conjTranspose_right (A X Y : Matrix n n ℂ) :
    (frobeniusInner A (Y * X + (Y * X)ᴴ)).re =
      (frobeniusInner (Yᴴ * A + Yᴴ * Aᴴ) X).re := by
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re,
    frobeniusInner_mul_left, Matrix.conjTranspose_mul,
    re_frobeniusInner_conjTranspose_mul_left]

/-- Cyclic adjoint variation identity for `Y * X - (Y * X)ᴴ` inside `(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_sub_conjTranspose_right (A X Y : Matrix n n ℂ) :
    (frobeniusInner A (Y * X - (Y * X)ᴴ)).re =
      (frobeniusInner (Yᴴ * A - Yᴴ * Aᴴ) X).re := by
  rw [frobeniusInner_sub_right, frobeniusInner_sub_left, Complex.sub_re, Complex.sub_re,
    frobeniusInner_mul_left, Matrix.conjTranspose_mul,
    re_frobeniusInner_conjTranspose_mul_left]

/-- Sandwich adjoint variation identity for `U * X * V + (U * X * V)ᴴ` inside
`(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_mul_add_conjTranspose_mul (A U X V : Matrix n n ℂ) :
    (frobeniusInner A (U * X * V + (U * X * V)ᴴ)).re =
      (frobeniusInner (Uᴴ * A * Vᴴ + Uᴴ * Aᴴ * Vᴴ) X).re := by
  have h1 : (U * X * V)ᴴ = (Vᴴ * Xᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re,
    frobeniusInner_mul_left_right, h1, frobeniusInner_mul_right,
    Matrix.conjTranspose_conjTranspose, re_frobeniusInner_mul_conjTranspose_right,
    Matrix.conjTranspose_mul]

/-- Combined left-multiplication and conjugate-transpose variation identity inside
`(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_mul_add_conjTranspose_left (A X B C : Matrix n n ℂ) :
    (frobeniusInner A (X * B + C * Xᴴ)).re =
      (frobeniusInner (A * Bᴴ + Aᴴ * C) X).re := by
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re,
    frobeniusInner_mul_right, re_frobeniusInner_mul_conjTranspose_right]

/-- Combined right-multiplication and conjugate-transpose variation identity inside
`(frobeniusInner A _).re`. -/
theorem re_frobeniusInner_mul_add_conjTranspose_right (A B X C : Matrix n n ℂ) :
    (frobeniusInner A (B * X + Xᴴ * C)).re =
      (frobeniusInner (Bᴴ * A + C * Aᴴ) X).re := by
  rw [frobeniusInner_add_right, frobeniusInner_add_left, Complex.add_re, Complex.add_re,
    frobeniusInner_mul_left, re_frobeniusInner_conjTranspose_mul_left]

/-- Combined two-sided multiplication identity `frobeniusInner A (X * B + C * X)`. -/
theorem frobeniusInner_mul_add_mul (A X B C : Matrix n n ℂ) :
    frobeniusInner A (X * B + C * X) = frobeniusInner (A * Bᴴ + Cᴴ * A) X := by
  rw [frobeniusInner_add_right, frobeniusInner_add_left, frobeniusInner_mul_right,
    frobeniusInner_mul_left]

/-- The Frobenius inner product of two Hermitian matrices has zero imaginary part. -/
theorem im_frobeniusInner_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (frobeniusInner A B).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, star_frobeniusInner_eq_swap]
  conv_lhs => rw [← hA.eq, ← hB.eq]
  exact (frobeniusInner_eq_conjTranspose A B).symm

/-- The Frobenius inner product of two Hermitian matrices equals its real part coerced to `ℂ`. -/
theorem re_frobeniusInner_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((frobeniusInner A B).re : ℂ) = frobeniusInner A B := by
  apply Complex.ext
  · rfl
  · simp [im_frobeniusInner_of_isHermitian hA hB]

/-- Conservation identity `(frobeniusInner Q (-Complex.I • (A * Q - Q * A))).re = 0` for any
Hermitian matrix `A` and arbitrary matrix `Q`. -/
theorem re_frobeniusInner_commutator_self_eq_zero {A Q : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (frobeniusInner Q (-Complex.I • (A * Q - Q * A))).re = 0 := by
  have h1 : frobeniusInner Q (A * Q) = frobeniusInner (Q * Qᴴ) A := by
    simp only [frobeniusInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Qᴴ * A) Q, ← Matrix.mul_assoc]
  have h2 : frobeniusInner Q (Q * A) = frobeniusInner (Qᴴ * Q) A := by
    simp only [frobeniusInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have him1 : (frobeniusInner Q (A * Q)).im = 0 := by
    rw [h1]
    exact im_frobeniusInner_of_isHermitian (Matrix.isHermitian_mul_conjTranspose_self Q) hA
  have him2 : (frobeniusInner Q (Q * A)).im = 0 := by
    rw [h2]
    exact im_frobeniusInner_of_isHermitian (Matrix.isHermitian_conjTranspose_mul_self Q) hA
  rw [frobeniusInner_smul_right, frobeniusInner_sub_right]
  simp [him1, him2]

/-- Nondegeneracy of `(frobeniusInner X ·).re` over all complex `n × n` matrices. -/
theorem eq_zero_of_forall_re_frobeniusInner_eq_zero {X : Matrix n n ℂ}
    (h : ∀ Y : Matrix n n ℂ, (frobeniusInner X Y).re = 0) :
    X = 0 := by
  have hXX := h X
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hXX
  exact hXX

/-- Nondegeneracy of `(frobeniusInner X ·).re` on Hermitian matrices when `X` is Hermitian. -/
theorem eq_zero_of_isHermitian_of_forall_re_frobeniusInner_eq_zero {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (h : ∀ Y : Matrix n n ℂ, Y.IsHermitian → (frobeniusInner X Y).re = 0) :
    X = 0 := by
  have hXX := h X hX
  rw [frobeniusInner_self_eq_norm_sq, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hXX
  exact hXX

/-- Uniqueness of a matrix `X` determined by `(frobeniusInner X Y).re` for all `Y`. -/
theorem eq_of_forall_re_frobeniusInner_eq {X Z : Matrix n n ℂ}
    (h : ∀ Y : Matrix n n ℂ, (frobeniusInner X Y).re = (frobeniusInner Z Y).re) :
    X = Z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_re_frobeniusInner_eq_zero fun Y ↦ ?_
  rw [frobeniusInner_sub_left, Complex.sub_re, sub_eq_zero]
  exact h Y

/-- Uniqueness of a Hermitian matrix `X` determined by `(frobeniusInner X Y).re` on Hermitian
matrices `Y`. -/
theorem eq_of_isHermitian_of_forall_re_frobeniusInner_eq {X Z : Matrix n n ℂ}
    (hX : X.IsHermitian) (hZ : Z.IsHermitian)
    (h : ∀ Y : Matrix n n ℂ, Y.IsHermitian →
      (frobeniusInner X Y).re = (frobeniusInner Z Y).re) :
    X = Z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_isHermitian_of_forall_re_frobeniusInner_eq_zero (hX.sub hZ) fun Y hY ↦ ?_
  rw [frobeniusInner_sub_left, Complex.sub_re, sub_eq_zero]
  exact h Y hY

end Frobenius

section Tensor4

/-- A 4-index complex tensor indexed by `n × n × n × n`. -/
abbrev Tensor4 (n : Type*) := n → n → n → n → ℂ

section ConjTensor4

variable {n : Type*}

/-- Entrywise complex conjugate `star` of a 4-index tensor. -/
@[expose]
def conjTensor4 (ξ : Tensor4 n) : Tensor4 n :=
  fun i j k l ↦ star (ξ i j k l)

/-- Definitional unfolding of `conjTensor4`. -/
theorem conjTensor4_def (ξ : Tensor4 n) :
    conjTensor4 ξ = fun i j k l ↦ star (ξ i j k l) :=
  rfl

@[simp, grind =]
theorem conjTensor4_apply (ξ : Tensor4 n) (i j k l : n) :
    conjTensor4 ξ i j k l = star (ξ i j k l) :=
  rfl

@[simp, grind =]
theorem conjTensor4_zero :
    conjTensor4 (0 : Tensor4 n) = 0 := by
  ext i j k l
  simp

@[simp, grind =]
theorem conjTensor4_add (ξ₁ ξ₂ : Tensor4 n) :
    conjTensor4 (ξ₁ + ξ₂) = conjTensor4 ξ₁ + conjTensor4 ξ₂ := by
  ext i j k l
  simp

@[simp, grind =]
theorem conjTensor4_sub (ξ₁ ξ₂ : Tensor4 n) :
    conjTensor4 (ξ₁ - ξ₂) = conjTensor4 ξ₁ - conjTensor4 ξ₂ := by
  ext i j k l
  simp

@[simp, grind =]
theorem conjTensor4_neg (ξ : Tensor4 n) :
    conjTensor4 (-ξ) = -conjTensor4 ξ := by
  ext i j k l
  simp

@[simp, grind =]
theorem conjTensor4_smul (c : ℂ) (ξ : Tensor4 n) :
    conjTensor4 (c • ξ) = star c • conjTensor4 ξ := by
  ext i j k l
  simp

@[simp, grind =]
theorem conjTensor4_conjTensor4 (ξ : Tensor4 n) :
    conjTensor4 (conjTensor4 ξ) = ξ := by
  ext i j k l
  simp

end ConjTensor4

section Contractions

variable {n : Type*} [Fintype n]

/-- Left double-index contraction `(ξ : A) i j = ∑ k, ∑ l, ξ i j k l * A k l`. -/
@[expose]
def leftContract (ξ : Tensor4 n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, ξ i j k l * A k l

/-- Right double-index contraction `(A : ξ) i j = ∑ k, ∑ l, A k l * ξ k l i j`. -/
@[expose]
def rightContract (A : Matrix n n ℂ) (ξ : Tensor4 n) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, A k l * ξ k l i j

/-- Definitional unfolding of `leftContract`. -/
theorem leftContract_def (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract ξ A = Matrix.of fun i j ↦ ∑ k, ∑ l, ξ i j k l * A k l :=
  rfl

@[simp, grind =]
theorem leftContract_apply (ξ : Tensor4 n) (A : Matrix n n ℂ) (i j : n) :
    leftContract ξ A i j = ∑ k, ∑ l, ξ i j k l * A k l :=
  rfl

/-- Definitional unfolding of `rightContract`. -/
theorem rightContract_def (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract A ξ = Matrix.of fun i j ↦ ∑ k, ∑ l, A k l * ξ k l i j :=
  rfl

@[simp, grind =]
theorem rightContract_apply (A : Matrix n n ℂ) (ξ : Tensor4 n) (i j : n) :
    rightContract A ξ i j = ∑ k, ∑ l, A k l * ξ k l i j :=
  rfl

@[simp, grind =]
theorem leftContract_zero_left (A : Matrix n n ℂ) :
    leftContract (0 : Tensor4 n) A = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem leftContract_zero_right (ξ : Tensor4 n) :
    leftContract ξ 0 = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem leftContract_add_left (ξ₁ ξ₂ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract (ξ₁ + ξ₂) A = leftContract ξ₁ A + leftContract ξ₂ A := by
  ext i j
  simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem leftContract_add_right (ξ : Tensor4 n) (A₁ A₂ : Matrix n n ℂ) :
    leftContract ξ (A₁ + A₂) = leftContract ξ A₁ + leftContract ξ A₂ := by
  ext i j
  simp [mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem leftContract_sub_left (ξ₁ ξ₂ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract (ξ₁ - ξ₂) A = leftContract ξ₁ A - leftContract ξ₂ A := by
  ext i j
  simp [sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem leftContract_sub_right (ξ : Tensor4 n) (A₁ A₂ : Matrix n n ℂ) :
    leftContract ξ (A₁ - A₂) = leftContract ξ A₁ - leftContract ξ A₂ := by
  ext i j
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem leftContract_neg_left (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract (-ξ) A = -leftContract ξ A := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem leftContract_neg_right (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract ξ (-A) = -leftContract ξ A := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem leftContract_smul_left (c : ℂ) (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract (c • ξ) A = c • leftContract ξ A := by
  ext i j
  simp [mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem leftContract_smul_right (c : ℂ) (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    leftContract ξ (c • A) = c • leftContract ξ A := by
  ext i j
  simp [mul_left_comm, Finset.mul_sum]

@[simp, grind =]
theorem rightContract_zero_left (ξ : Tensor4 n) :
    rightContract 0 ξ = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem rightContract_zero_right (A : Matrix n n ℂ) :
    rightContract A (0 : Tensor4 n) = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem rightContract_add_left (A₁ A₂ : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract (A₁ + A₂) ξ = rightContract A₁ ξ + rightContract A₂ ξ := by
  ext i j
  simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem rightContract_add_right (A : Matrix n n ℂ) (ξ₁ ξ₂ : Tensor4 n) :
    rightContract A (ξ₁ + ξ₂) = rightContract A ξ₁ + rightContract A ξ₂ := by
  ext i j
  simp [mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem rightContract_sub_left (A₁ A₂ : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract (A₁ - A₂) ξ = rightContract A₁ ξ - rightContract A₂ ξ := by
  ext i j
  simp [sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem rightContract_sub_right (A : Matrix n n ℂ) (ξ₁ ξ₂ : Tensor4 n) :
    rightContract A (ξ₁ - ξ₂) = rightContract A ξ₁ - rightContract A ξ₂ := by
  ext i j
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem rightContract_neg_left (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract (-A) ξ = -rightContract A ξ := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem rightContract_neg_right (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract A (-ξ) = -rightContract A ξ := by
  ext i j
  simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem rightContract_smul_left (c : ℂ) (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract (c • A) ξ = c • rightContract A ξ := by
  ext i j
  simp [mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem rightContract_smul_right (c : ℂ) (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    rightContract A (c • ξ) = c • rightContract A ξ := by
  ext i j
  simp [mul_left_comm, Finset.mul_sum]

/-- Entrywise complex conjugation commutes with `leftContract` via `conjTensor4`. -/
theorem map_star_leftContract (ξ : Tensor4 n) (A : Matrix n n ℂ) :
    (leftContract ξ A).map star = leftContract (conjTensor4 ξ) (A.map star) := by
  ext i j
  simp

/-- Entrywise complex conjugation commutes with `rightContract` via `conjTensor4`. -/
theorem map_star_rightContract (A : Matrix n n ℂ) (ξ : Tensor4 n) :
    (rightContract A ξ).map star = rightContract (A.map star) (conjTensor4 ξ) := by
  ext i j
  simp

/-- Adjoint identity for 4-index tensor contraction:
`frobeniusInner A (leftContract ξ B) = frobeniusInner (rightContract A (conjTensor4 ξ)) B`. -/
theorem frobeniusInner_leftContract (A B : Matrix n n ℂ) (ξ : Tensor4 n) :
    frobeniusInner A (leftContract ξ B) =
      frobeniusInner (rightContract A (conjTensor4 ξ)) B := by
  simp only [frobeniusInner_eq_sum, leftContract_apply, rightContract_apply, conjTensor4_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i, 2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l, 2, i]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l, 2, k]
    rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Real-part adjoint identity for 4-index tensor contraction:
`(frobeniusInner A (leftContract ξ B)).re =
(frobeniusInner (rightContract A (conjTensor4 ξ)) B).re`. -/
theorem re_frobeniusInner_leftContract (A B : Matrix n n ℂ) (ξ : Tensor4 n) :
    (frobeniusInner A (leftContract ξ B)).re =
      (frobeniusInner (rightContract A (conjTensor4 ξ)) B).re := by
  rw [frobeniusInner_leftContract]

/-- Scaled adjoint identity for 4-index tensor contraction:
`frobeniusInner A (c • leftContract ξ B) =
frobeniusInner (star c • rightContract A (conjTensor4 ξ)) B`. -/
theorem frobeniusInner_smul_leftContract (c : ℂ) (A B : Matrix n n ℂ) (ξ : Tensor4 n) :
    frobeniusInner A (c • leftContract ξ B) =
      frobeniusInner (star c • rightContract A (conjTensor4 ξ)) B := by
  rw [frobeniusInner_smul_right_eq_left, frobeniusInner_leftContract, rightContract_smul_left]

/-- Real-part scaled adjoint identity for 4-index tensor contraction:
`(frobeniusInner A (c • leftContract ξ B)).re =
(frobeniusInner (star c • rightContract A (conjTensor4 ξ)) B).re`. -/
theorem re_frobeniusInner_smul_leftContract (c : ℂ) (A B : Matrix n n ℂ) (ξ : Tensor4 n) :
    (frobeniusInner A (c • leftContract ξ B)).re =
      (frobeniusInner (star c • rightContract A (conjTensor4 ξ)) B).re := by
  rw [frobeniusInner_smul_leftContract]

end Contractions

end Tensor4

section CompletenessAndTrace

variable {n : Type*} [Fintype n]

/-- Completeness of rank-1 outer products for any orthonormal basis of `EuclideanSpace ℂ n`. -/
theorem sum_col_mul_row_star_eq_one [DecidableEq n]
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    (∑ j : n, Matrix.replicateCol (Fin 1) (b j) *
      Matrix.replicateRow (Fin 1) (star ⇑(b j))) = 1 := by
  let U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  ext i k
  have hik := congr_fun (congr_fun hUU i) k
  simpa [U, Matrix.sum_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    using hik

/-- Completeness of rank-1 eigenvector outer products for any Hermitian matrix `Z`. -/
theorem sum_eigenvector_outer_eq_one [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (∑ j : n, Matrix.replicateCol (Fin 1) (hZ.eigenvectorBasis j) *
      Matrix.replicateRow (Fin 1) (star ⇑(hZ.eigenvectorBasis j))) = 1 :=
  sum_col_mul_row_star_eq_one hZ.eigenvectorBasis

/-- Completeness of rank-1 `vecMulVec` outer products for any orthonormal basis of
`EuclideanSpace ℂ n`. -/
theorem sum_vecMulVec_star_eq_one [DecidableEq n]
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    (∑ j : n, Matrix.vecMulVec (b j) (star ⇑(b j))) = 1 := by
  rw [← sum_col_mul_row_star_eq_one b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Matrix.vecMulVec_eq (Fin 1) ⇑(b j) (star ⇑(b j))

/-- Completeness of rank-1 `vecMulVec` eigenvector outer products for any Hermitian matrix `Z`. -/
theorem sum_eigenvector_vecMulVec_eq_one [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (∑ j : n, Matrix.vecMulVec (hZ.eigenvectorBasis j) (star ⇑(hZ.eigenvectorBasis j))) = 1 :=
  sum_vecMulVec_star_eq_one hZ.eigenvectorBasis

/-- Spectral decomposition of a Hermitian matrix `Z` in outer-product form. -/
theorem sum_eigenvector_outer_mul_eigenvalues [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (∑ j : n, (hZ.eigenvalues j : ℂ) •
      (Matrix.replicateCol (Fin 1) (hZ.eigenvectorBasis j) *
        Matrix.replicateRow (Fin 1) (star ⇑(hZ.eigenvectorBasis j)))) = Z := by
  have hspec := hZ.spectral_theorem
  ext i k
  have hik := congr_fun (congr_fun hspec i) k
  simpa [Unitary.conjStarAlgAut_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hik.symm

/-- Cyclic invariance of trace for a three-matrix product:
`(A * B * C).trace = (C * A * B).trace`. -/
theorem trace_mul_cycle' (A B C : Matrix n n ℂ) :
    (A * B * C).trace = (C * A * B).trace :=
  Matrix.trace_mul_cycle A B C

end CompletenessAndTrace

end Papers.arxiv_2412_03672
