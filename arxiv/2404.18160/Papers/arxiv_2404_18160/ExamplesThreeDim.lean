module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.ExamplesTwoDim

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Three-Dimensional Fundamental Unitary $U_3$, Basis $\{\mu_k\}$, and $U_3$-Positivity

Formalization of Section 7 Item 3 (`\label{sec6}`, lines 843–954) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Principal-minor positivity criterion (`herm3Mat_nonneg_iff`)**:
   - Exact characterization of $0 \le H$ for a $3 \times 3$ Hermitian matrix $H$ via all seven
     principal minors.
2. **Three-dimensional $S$-space $(\mathbb{C}^3, U_3)$ (lines 843–954)**:
   - Unitarity and non-self-adjointness of
     $U_3 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 & 0 \\ 1 & 1 & 0 \\
     0 & 0 & \sqrt{2} \end{pmatrix}$.
   - The $9$-matrix basis $\{\mu_1, \dots, \mu_9\}$ of $M_3(\mathbb{C})$ (`u3Basis`,
     `eq_u3Basis_combo`).
   - Exact $U_3$-self-adjointness (`isSelfAdjoint_star_unitaryU3_mul_iff`), repaired
     $U_3$-positivity (`isUPositive_u3_iff`), and quantum $U_3$-state characterization
     (`isQuantumUState_u3_iff`).
   - Explicit quantum $U_3$-state $A_0$ (`u3ExampleState`) and $(U_3 \otimes U_3)$-separable
     product state $A_0 \otimes A_0$ (`u3ExampleProd_eq`, `isUSeparable_u3ExampleState_prod`).

The companion $3 \otimes 3$ Choi bound-entangled $U_3 \otimes U_3$-state construction (lines
955–1012) is formalized in `Papers/arxiv-2404.18160/ExamplesThreeDimChoi.lean`.

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.herm3Mat`,
  `Papers.«arxiv-2404.18160».Mat.herm3Mat_nonneg_iff`.
- `Papers.«arxiv-2404.18160».Mat.unitaryU3`,
  `Papers.«arxiv-2404.18160».Mat.unitaryU3_not_selfAdjoint`,
  `Papers.«arxiv-2404.18160».Mat.u3Basis`,
  `Papers.«arxiv-2404.18160».Mat.eq_u3Basis_combo`,
  `Papers.«arxiv-2404.18160».Mat.isSelfAdjoint_star_unitaryU3_mul_iff`,
  `Papers.«arxiv-2404.18160».Mat.u3HermitianMat`,
  `Papers.«arxiv-2404.18160».Mat.star_unitaryU3_mul_u3HermitianMat`,
  `Papers.«arxiv-2404.18160».Mat.isUPositive_u3_iff`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u3_iff`,
  `Papers.«arxiv-2404.18160».Mat.u3ExampleState`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u3ExampleState`,
  `Papers.«arxiv-2404.18160».Mat.u3ExampleProd_eq`,
  `Papers.«arxiv-2404.18160».Mat.isUSeparable_u3ExampleState_prod`.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 7 Item 3 ($U_3$, lines 843–954): `unitaryU3`, `unitaryU3_not_selfAdjoint`, `u3Basis`,
  `eq_u3Basis_combo`, `isSelfAdjoint_star_unitaryU3_mul_iff`, `u3HermitianMat`,
  `star_unitaryU3_mul_u3HermitianMat`, `isUPositive_u3_iff`, `isQuantumUState_u3_iff`,
  `u3ExampleState`, `u3ExampleState_eq_u3HermitianMat`, `isQuantumUState_u3ExampleState`,
  `u3ExampleProd_eq`, `isUSeparable_u3ExampleState_prod`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section SmallMatrixPosSemidef3

/-- General $3 \times 3$ Hermitian complex matrix with real diagonal entries $(r_1, r_2, r_3)$ and
upper-triangular entries $(z_{12}, z_{13}, z_{23})$. -/
def herm3Mat (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (r1 : ℂ)
    | 0, 1 => z12
    | 0, 2 => z13
    | 1, 0 => star z12
    | 1, 1 => (r2 : ℂ)
    | 1, 2 => z23
    | 2, 0 => star z13
    | 2, 1 => star z23
    | 2, 2 => (r3 : ℂ))

/-- Definitional formula for `herm3Mat`. -/
theorem herm3Mat_def (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) :
    herm3Mat r1 r2 r3 z12 z13 z23 =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (r1 : ℂ)
        | 0, 1 => z12
        | 0, 2 => z13
        | 1, 0 => star z12
        | 1, 1 => (r2 : ℂ)
        | 1, 2 => z23
        | 2, 0 => star z13
        | 2, 1 => star z23
        | 2, 2 => (r3 : ℂ)) :=
  by rfl

/-- Entrywise evaluation of `herm3Mat`. -/
@[simp, grind =]
theorem herm3Mat_apply (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) (i j : Fin 3) :
    herm3Mat r1 r2 r3 z12 z13 z23 i j =
      match i, j with
      | 0, 0 => (r1 : ℂ)
      | 0, 1 => z12
      | 0, 2 => z13
      | 1, 0 => star z12
      | 1, 1 => (r2 : ℂ)
      | 1, 2 => z23
      | 2, 0 => star z13
      | 2, 1 => star z23
      | 2, 2 => (r3 : ℂ) :=
  by rfl

private lemma herm3Mat_isHermitian (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) :
    (CStarMatrix.ofMatrix.symm (herm3Mat r1 r2 r3 z12 z13 z23)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, herm3Mat_apply, CStarMatrix.ofMatrix_symm_apply]

private lemma herm3Mat_quad_re (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) (x : Fin 3 → ℂ) :
    (star x ⬝ᵥ (CStarMatrix.ofMatrix.symm (herm3Mat r1 r2 r3 z12 z13 z23)).mulVec x).re =
      r1 * Complex.normSq (x 0) + r2 * Complex.normSq (x 1) + r3 * Complex.normSq (x 2) +
        2 * (star (x 0) * z12 * x 1).re + 2 * (star (x 0) * z13 * x 2).re +
        2 * (star (x 1) * z23 * x 2).re := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
    CStarMatrix.ofMatrix_symm_apply, herm3Mat_apply]
  have hr : ∀ (r : ℝ) (z : ℂ), star z * ((r : ℂ) * z) = ((r * Complex.normSq z : ℝ) : ℂ) :=
    fun r z ↦ by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj]
      push_cast; rfl
  have hc : ∀ (a b c : ℂ), star a * (b * c) + star c * (star b * a) =
      star a * b * c + star (star a * b * c) := fun a b c ↦ by
    simp only [star_mul, star_star]; ring
  have hcr : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z ↦ by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  calc
    (star (x 0) * ((r1 : ℂ) * x 0 + z12 * x 1 + z13 * x 2) +
        star (x 1) * (star z12 * x 0 + (r2 : ℂ) * x 1 + z23 * x 2) +
        star (x 2) * (star z13 * x 0 + star z23 * x 1 + (r3 : ℂ) * x 2)).re
        = (star (x 0) * ((r1 : ℂ) * x 0) + star (x 1) * ((r2 : ℂ) * x 1) +
            star (x 2) * ((r3 : ℂ) * x 2) +
            (star (x 0) * (z12 * x 1) + star (x 1) * (star z12 * x 0)) +
            (star (x 0) * (z13 * x 2) + star (x 2) * (star z13 * x 0)) +
            (star (x 1) * (z23 * x 2) + star (x 2) * (star z23 * x 1))).re := by
          congr 1; ring
    _ = r1 * Complex.normSq (x 0) + r2 * Complex.normSq (x 1) + r3 * Complex.normSq (x 2) +
          2 * (star (x 0) * z12 * x 1).re + 2 * (star (x 0) * z13 * x 2).re +
          2 * (star (x 1) * z23 * x 2).re := by
        rw [hr, hr, hr, hc, hc, hc]
        simp only [Complex.add_re, Complex.ofReal_re, hcr]

private lemma herm3Mat_quad_im (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) (x : Fin 3 → ℂ) :
    (star x ⬝ᵥ (CStarMatrix.ofMatrix.symm (herm3Mat r1 r2 r3 z12 z13 z23)).mulVec x).im = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
    CStarMatrix.ofMatrix_symm_apply, herm3Mat_apply]
  have hr : ∀ (r : ℝ) (z : ℂ), star z * ((r : ℂ) * z) = ((r * Complex.normSq z : ℝ) : ℂ) :=
    fun r z ↦ by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj]
      push_cast; rfl
  have hc : ∀ (a b c : ℂ), (star a * (b * c) + star c * (star b * a)).im = 0 := fun a b c ↦ by
    have heq : star a * (b * c) + star c * (star b * a) =
        star a * b * c + star (star a * b * c) := by
      simp only [star_mul, star_star]; ring
    rw [heq]
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring
  calc
    (star (x 0) * ((r1 : ℂ) * x 0 + z12 * x 1 + z13 * x 2) +
        star (x 1) * (star z12 * x 0 + (r2 : ℂ) * x 1 + z23 * x 2) +
        star (x 2) * (star z13 * x 0 + star z23 * x 1 + (r3 : ℂ) * x 2)).im
        = (star (x 0) * ((r1 : ℂ) * x 0) + star (x 1) * ((r2 : ℂ) * x 1) +
            star (x 2) * ((r3 : ℂ) * x 2) +
            (star (x 0) * (z12 * x 1) + star (x 1) * (star z12 * x 0)) +
            (star (x 0) * (z13 * x 2) + star (x 2) * (star z13 * x 0)) +
            (star (x 1) * (z23 * x 2) + star (x 2) * (star z23 * x 1))).im := by
          congr 1; ring
    _ = 0 := by
        rw [hr, hr, hr, Complex.add_im, Complex.add_im, Complex.add_im, Complex.add_im,
          Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_im, hc, hc, hc]
        ring

private lemma herm3Mat_schur_identity (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) (x0 x1 x2 : ℂ) :
    r1 * (r1 * Complex.normSq x0 + r2 * Complex.normSq x1 + r3 * Complex.normSq x2 +
        2 * (star x0 * z12 * x1).re + 2 * (star x0 * z13 * x2).re +
        2 * (star x1 * z23 * x2).re) =
      Complex.normSq ((r1 : ℂ) * x0 + z12 * x1 + z13 * x2) +
        ((r1 * r2 - Complex.normSq z12) * Complex.normSq x1 +
          2 * (star x1 * ((r1 : ℂ) * z23 - star z12 * z13) * x2).re +
          (r1 * r3 - Complex.normSq z13) * Complex.normSq x2) := by
  let L : ℂ := (r1 : ℂ) * x0 + z12 * x1 + z13 * x2
  have hnorm : Complex.normSq L = (L * star L).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have h12 : ((r1 * z12 * x1 * star x0).re) = r1 * (star x0 * z12 * x1).re := by
    have heq : (r1 : ℂ) * z12 * x1 * star x0 = (r1 : ℂ) * (star x0 * z12 * x1) := by ring
    rw [heq, Complex.re_ofReal_mul]
  have h13 : ((r1 * z13 * x2 * star x0).re) = r1 * (star x0 * z13 * x2).re := by
    have heq : (r1 : ℂ) * z13 * x2 * star x0 = (r1 : ℂ) * (star x0 * z13 * x2) := by ring
    rw [heq, Complex.re_ofReal_mul]
  have h23a : (star x1 * ((r1 : ℂ) * z23) * x2).re = r1 * (star x1 * z23 * x2).re := by
    have heq : star x1 * ((r1 : ℂ) * z23) * x2 = (r1 : ℂ) * (star x1 * z23 * x2) := by ring
    rw [heq, Complex.re_ofReal_mul]
  have h23b : (z12 * x1 * (star x2 * star z13)).re = (star x1 * (star z12 * z13) * x2).re := by
    have heq : star (z12 * x1 * (star x2 * star z13)) = star x1 * (star z12 * z13) * x2 := by
      simp only [star_mul, star_star]; ring
    rw [← heq, Complex.star_def, Complex.conj_re]
  have hns : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have hexp : L * star L =
      ((r1 : ℂ) * x0) * star ((r1 : ℂ) * x0) + (z12 * x1) * star (z12 * x1) +
        (z13 * x2) * star (z13 * x2) +
        ((r1 : ℂ) * x0 * star (z12 * x1) + star ((r1 : ℂ) * x0 * star (z12 * x1))) +
        ((r1 : ℂ) * x0 * star (z13 * x2) + star ((r1 : ℂ) * x0 * star (z13 * x2))) +
        (z12 * x1 * star (z13 * x2) + star (z12 * x1 * star (z13 * x2))) := by
    simp only [L, star_add, star_mul, star_star]
    ring
  rw [hnorm, hexp]
  have h00 : (((r1 : ℂ) * x0) * star ((r1 : ℂ) * x0)).re = r1 * r1 * Complex.normSq x0 := by
    have heq : ((r1 : ℂ) * x0) * star ((r1 : ℂ) * x0) =
        ((r1 * r1 : ℝ) : ℂ) * (x0 * star x0) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, hns, Complex.re_ofReal_mul, Complex.ofReal_re]
  have h11 : ((z12 * x1) * star (z12 * x1)).re = Complex.normSq z12 * Complex.normSq x1 := by
    have heq : (z12 * x1) * star (z12 * x1) = (z12 * star z12) * (x1 * star x1) := by
      simp only [star_mul]; ring
    rw [heq, hns, hns, Complex.re_ofReal_mul, Complex.ofReal_re]
  have h22 : ((z13 * x2) * star (z13 * x2)).re = Complex.normSq z13 * Complex.normSq x2 := by
    have heq : (z13 * x2) * star (z13 * x2) = (z13 * star z13) * (x2 * star x2) := by
      simp only [star_mul]; ring
    rw [heq, hns, hns, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hc12 : (((r1 : ℂ) * x0 * star (z12 * x1)) +
      star ((r1 : ℂ) * x0 * star (z12 * x1))).re = 2 * (r1 * (star x0 * z12 * x1).re) := by
    have hre : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z ↦ by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    rw [hre]
    have hst : star ((r1 : ℂ) * x0 * star (z12 * x1)) = (r1 : ℂ) * z12 * x1 * star x0 := by
      have hr_st : star (r1 : ℂ) = (r1 : ℂ) := by simp
      simp only [star_mul, star_star, hr_st]; ring
    have hconj : ((r1 : ℂ) * x0 * star (z12 * x1)).re = ((r1 : ℂ) * z12 * x1 * star x0).re := by
      rw [← hst, Complex.star_def, Complex.conj_re]
    rw [hconj, h12]
  have hc13 : (((r1 : ℂ) * x0 * star (z13 * x2)) +
      star ((r1 : ℂ) * x0 * star (z13 * x2))).re = 2 * (r1 * (star x0 * z13 * x2).re) := by
    have hre : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z ↦ by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    rw [hre]
    have hst : star ((r1 : ℂ) * x0 * star (z13 * x2)) = (r1 : ℂ) * z13 * x2 * star x0 := by
      have hr_st : star (r1 : ℂ) = (r1 : ℂ) := by simp
      simp only [star_mul, star_star, hr_st]; ring
    have hconj : ((r1 : ℂ) * x0 * star (z13 * x2)).re = ((r1 : ℂ) * z13 * x2 * star x0).re := by
      rw [← hst, Complex.star_def, Complex.conj_re]
    rw [hconj, h13]
  have hc23 : ((z12 * x1 * star (z13 * x2)) +
      star (z12 * x1 * star (z13 * x2))).re = 2 * (star x1 * (star z12 * z13) * x2).re := by
    have hre : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z ↦ by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    rw [hre, star_mul, h23b]
  have hsplit : (star x1 * ((r1 : ℂ) * z23 - star z12 * z13) * x2).re =
      r1 * (star x1 * z23 * x2).re - (star x1 * (star z12 * z13) * x2).re := by
    have heq : star x1 * ((r1 : ℂ) * z23 - star z12 * z13) * x2 =
        star x1 * ((r1 : ℂ) * z23) * x2 - star x1 * (star z12 * z13) * x2 := by ring
    rw [heq, Complex.sub_re, h23a]
  simp only [Complex.add_re, h00, h11, h22, hc12, hc13, hc23, hsplit]
  ring

private lemma schur_det_identity (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) :
    (r1 * r2 - Complex.normSq z12) * (r1 * r3 - Complex.normSq z13) -
        Complex.normSq ((r1 : ℂ) * z23 - star z12 * z13) =
      r1 * (r1 * r2 * r3 - r1 * Complex.normSq z23 - Complex.normSq z12 * r3 -
        Complex.normSq z13 * r2 + 2 * (z12 * star z13 * z23).re) := by
  let w : ℂ := (r1 : ℂ) * z23 - star z12 * z13
  have hns : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have hww : w * star w =
      ((r1 * r1 : ℝ) : ℂ) * (z23 * star z23) + (z12 * star z12) * (z13 * star z13) -
        (r1 : ℂ) * (z12 * star z13 * z23 + star (z12 * star z13 * z23)) := by
    simp only [w, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hns w, hns z23, hns z12, hns z13] at hww
  have hre := congrArg Complex.re hww
  have hst_re : (star (z12 * star z13 * z23)).re = (z12 * star z13 * z23).re := by
    rw [Complex.star_def, Complex.conj_re]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    hst_re] at hre
  linarith

private lemma quadForm2_nonneg_aux {r1 r2 : ℝ} {w : ℂ} :
    (∀ x0 x1 : ℂ, 0 ≤ r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re +
        r2 * Complex.normSq x1) ↔
      0 ≤ r1 ∧ 0 ≤ r2 ∧ Complex.normSq w ≤ r1 * r2 := by
  let M : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (r1 : ℂ)
      | 0, 1 => w
      | 1, 0 => star w
      | 1, 1 => (r2 : ℂ))
  have h := cstarMatrix_fin2_nonneg_iff M
  rw [CStarMatrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec] at h
  have hM : (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ M 1 0 = star (M 0 1) ∧
      (M 0 0).re = r1 ∧ (M 1 1).re = r2 ∧ M 0 1 = w :=
    ⟨Complex.ofReal_im r1, Complex.ofReal_im r2, rfl,
      Complex.ofReal_re r1, Complex.ofReal_re r2, rfl⟩
  have hquad_re : ∀ x : Fin 2 → ℂ,
      (star x ⬝ᵥ (CStarMatrix.ofMatrix.symm M).mulVec x).re =
        r1 * Complex.normSq (x 0) + 2 * (star (x 0) * w * x 1).re +
          r2 * Complex.normSq (x 1) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      CStarMatrix.ofMatrix_symm_apply, M, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    have ha : star (x 0) * ((r1 : ℂ) * x 0) = ((r1 * Complex.normSq (x 0) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (x 0)) (x 0), Complex.mul_conj]
      push_cast; rfl
    have hb : star (x 1) * ((r2 : ℂ) * x 1) = ((r2 * Complex.normSq (x 1) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (x 1)) (x 1), Complex.mul_conj]
      push_cast; rfl
    have hc : star (x 0) * (w * x 1) + star (x 1) * (star w * x 0) =
        star (x 0) * w * x 1 + star (star (x 0) * w * x 1) := by
      simp only [star_mul, star_star]; ring
    have hcr : (star (x 0) * w * x 1 + star (star (x 0) * w * x 1)).re =
        2 * (star (x 0) * w * x 1).re := by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    calc
      (star (x 0) * ((r1 : ℂ) * x 0 + w * x 1) +
          star (x 1) * (star w * x 0 + (r2 : ℂ) * x 1)).re =
          (star (x 0) * ((r1 : ℂ) * x 0) + star (x 1) * ((r2 : ℂ) * x 1) +
            (star (x 0) * (w * x 1) + star (x 1) * (star w * x 0))).re := by congr 1; ring
      _ = r1 * Complex.normSq (x 0) + 2 * (star (x 0) * w * x 1).re +
            r2 * Complex.normSq (x 1) := by
          rw [ha, hb, hc]; simp only [Complex.add_re, Complex.ofReal_re, hcr]; ring
  have hquad_im : ∀ x : Fin 2 → ℂ,
      (star x ⬝ᵥ (CStarMatrix.ofMatrix.symm M).mulVec x).im = 0 := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      CStarMatrix.ofMatrix_symm_apply, M, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    have ha : star (x 0) * ((r1 : ℂ) * x 0) = ((r1 * Complex.normSq (x 0) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (x 0)) (x 0), Complex.mul_conj]
      push_cast; rfl
    have hb : star (x 1) * ((r2 : ℂ) * x 1) = ((r2 * Complex.normSq (x 1) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (x 1)) (x 1), Complex.mul_conj]
      push_cast; rfl
    have hc : (star (x 0) * (w * x 1) + star (x 1) * (star w * x 0)).im = 0 := by
      have heq : star (x 0) * (w * x 1) + star (x 1) * (star w * x 0) =
          star (x 0) * w * x 1 + star (star (x 0) * w * x 1) := by
        simp only [star_mul, star_star]; ring
      rw [heq]; simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring
    calc
      (star (x 0) * ((r1 : ℂ) * x 0 + w * x 1) +
          star (x 1) * (star w * x 0 + (r2 : ℂ) * x 1)).im =
          (star (x 0) * ((r1 : ℂ) * x 0) + star (x 1) * ((r2 : ℂ) * x 1) +
            (star (x 0) * (w * x 1) + star (x 1) * (star w * x 0))).im := by congr 1; ring
      _ = 0 := by rw [ha, hb]; simp only [Complex.add_im, Complex.ofReal_im, hc]; ring
  have hherm : (CStarMatrix.ofMatrix.symm M).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply, M]
  constructor
  · intro hq
    have hpos : ∀ x : Fin 2 → ℂ, (0 : ℂ) ≤ star x ⬝ᵥ (CStarMatrix.ofMatrix.symm M).mulVec x :=
      fun x ↦ Complex.nonneg_iff.mpr ⟨by rw [hquad_re]; exact hq (x 0) (x 1), (hquad_im x).symm⟩
    rcases h.mp ⟨hherm, hpos⟩ with ⟨_, _, _, hr1, hr2, hdet⟩
    rw [hM.2.2.2.1] at hr1 hdet
    rw [hM.2.2.2.2.1] at hr2 hdet
    rw [hM.2.2.2.2.2] at hdet
    exact ⟨hr1, hr2, hdet⟩
  · rintro ⟨hr1, hr2, hdet⟩ x0 x1
    have hpos := (h.mpr ⟨hM.1, hM.2.1, hM.2.2.1,
      by rwa [hM.2.2.2.1], by rwa [hM.2.2.2.2.1],
      by rwa [hM.2.2.2.2.2, hM.2.2.2.1, hM.2.2.2.2.1]⟩).2 ![x0, x1]
    have hre := (Complex.nonneg_iff.mp hpos).1
    rw [hquad_re] at hre
    simpa using hre

/-- Explicit principal-minor characterization of positivity (`0 ≤ herm3Mat ...`) for $3 \times 3$
Hermitian complex matrices. -/
theorem herm3Mat_nonneg_iff (r1 r2 r3 : ℝ) (z12 z13 z23 : ℂ) :
    0 ≤ herm3Mat r1 r2 r3 z12 z13 z23 ↔
      0 ≤ r1 ∧ 0 ≤ r2 ∧ 0 ≤ r3 ∧
        Complex.normSq z12 ≤ r1 * r2 ∧
        Complex.normSq z13 ≤ r1 * r3 ∧
        Complex.normSq z23 ≤ r2 * r3 ∧
        0 ≤ r1 * r2 * r3 - r1 * Complex.normSq z23 - Complex.normSq z12 * r3 -
          Complex.normSq z13 * r2 + 2 * (z12 * star z13 * z23).re := by
  rw [CStarMatrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩
    have hq_real : ∀ x0 x1 x2 : ℂ,
        0 ≤ r1 * Complex.normSq x0 + r2 * Complex.normSq x1 + r3 * Complex.normSq x2 +
          2 * (star x0 * z12 * x1).re + 2 * (star x0 * z13 * x2).re +
          2 * (star x1 * z23 * x2).re := fun x0 x1 x2 ↦ by
      have hpos := hquad ![x0, x1, x2]
      have hre := (Complex.nonneg_iff.mp hpos).1
      rw [herm3Mat_quad_re] at hre
      exact hre
    have h01 := (@quadForm2_nonneg_aux r1 r2 z12).mp fun x0 x1 ↦ by
      have h0 := hq_real x0 x1 0
      simp only [Complex.normSq_zero, mul_zero, add_zero, Complex.zero_re] at h0
      linarith
    have h02 := (@quadForm2_nonneg_aux r1 r3 z13).mp fun x0 x2 ↦ by
      have h0 := hq_real x0 0 x2
      simp only [Complex.normSq_zero, mul_zero, add_zero, star_zero, zero_mul,
        Complex.zero_re] at h0
      linarith
    have h12 := (@quadForm2_nonneg_aux r2 r3 z23).mp fun x1 x2 ↦ by
      have h0 := hq_real 0 x1 x2
      simp only [Complex.normSq_zero, mul_zero, zero_add, star_zero, zero_mul,
        Complex.zero_re] at h0
      linarith
    refine ⟨h01.1, h01.2.1, h02.2.1, h01.2.2, h02.2.2, h12.2.2, ?_⟩
    rcases eq_or_lt_of_le h01.1 with rfl | hr1_pos
    · have hz12 : z12 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using h01.2.2) (Complex.normSq_nonneg _))
      have hz13 : z13 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using h02.2.2) (Complex.normSq_nonneg _))
      simp [hz12, hz13]
    · have hschur : ∀ x1 x2 : ℂ,
          0 ≤ (r1 * r2 - Complex.normSq z12) * Complex.normSq x1 +
            2 * (star x1 * ((r1 : ℂ) * z23 - star z12 * z13) * x2).re +
            (r1 * r3 - Complex.normSq z13) * Complex.normSq x2 := fun x1 x2 ↦ by
        have hval := hq_real (-(z12 * x1 + z13 * x2) / (r1 : ℂ)) x1 x2
        have hmul := mul_nonneg hr1_pos.le hval
        rw [herm3Mat_schur_identity] at hmul
        have hzero : (r1 : ℂ) * (-(z12 * x1 + z13 * x2) / (r1 : ℂ)) + z12 * x1 + z13 * x2 = 0 := by
          have hr1ne : (r1 : ℂ) ≠ 0 := by exact_mod_cast hr1_pos.ne'
          field_simp [hr1ne]
          ring
        rw [hzero, Complex.normSq_zero, zero_add] at hmul
        exact hmul
      have hminor := sub_nonneg.mpr (quadForm2_nonneg_aux.mp hschur).2.2
      rw [schur_det_identity] at hminor
      exact nonneg_of_mul_nonneg_right hminor hr1_pos
  · rintro ⟨hr1, hr2, hr3, h12, h13, h23, hdet⟩
    refine ⟨herm3Mat_isHermitian r1 r2 r3 z12 z13 z23, fun x ↦ ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (herm3Mat_quad_im r1 r2 r3 z12 z13 z23 x).symm⟩
    rw [herm3Mat_quad_re]
    rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
    · have hz12 : z12 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using h12) (Complex.normSq_nonneg _))
      have hz13 : z13 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using h13) (Complex.normSq_nonneg _))
      have hq := quadForm2_nonneg_aux.mpr ⟨hr2, hr3, h23⟩ (x 1) (x 2)
      simp only [hz12, hz13, zero_mul, mul_zero, zero_add, add_zero, Complex.zero_re]
      linarith
    · have hminor : Complex.normSq ((r1 : ℂ) * z23 - star z12 * z13) ≤
          (r1 * r2 - Complex.normSq z12) * (r1 * r3 - Complex.normSq z13) := by
        have h := mul_nonneg hr1_pos.le hdet
        rw [← schur_det_identity] at h
        linarith
      have hq2 := quadForm2_nonneg_aux.mpr
        ⟨by linarith, by linarith, hminor⟩ (x 1) (x 2)
      have hschur :
          0 ≤ Complex.normSq ((r1 : ℂ) * x 0 + z12 * x 1 + z13 * x 2) +
            ((r1 * r2 - Complex.normSq z12) * Complex.normSq (x 1) +
              2 * (star (x 1) * ((r1 : ℂ) * z23 - star z12 * z13) * x 2).re +
              (r1 * r3 - Complex.normSq z13) * Complex.normSq (x 2)) :=
        add_nonneg (Complex.normSq_nonneg _) hq2
      rw [← herm3Mat_schur_identity] at hschur
      exact nonneg_of_mul_nonneg_right hschur hr1_pos

end SmallMatrixPosSemidef3

/-! ### Three-dimensional $S$-space $(\mathbb{C}^3, U_3)$ (Section 7 Item 3, lines 843–954) -/

section ExampleU3

private lemma sum_fin9 (f : Fin 9 → ℂ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Three-dimensional fundamental unitary
$U_3 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 & 0 \\ 1 & 1 & 0 \\
0 & 0 & \sqrt{2} \end{pmatrix}$ on $\mathbb{C}^3$ (lines 844–848). -/
def unitaryU3 : unitary (CStarMatrix (Fin 3) (Fin 3) ℂ) :=
  ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => -1
      | 0, 2 => 0
      | 1, 0 => 1
      | 1, 1 => 1
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => ((Real.sqrt 2 : ℝ) : ℂ)),
    by
      have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 * 2 = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [Unitary.mem_iff]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_three] <;>
        ring_nf <;> exact hs⟩

/-- Entrywise evaluation of `unitaryU3`. -/
@[simp, grind =]
theorem unitaryU3_apply (i j : Fin 3) :
    (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) i j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => -1
        | 0, 2 => 0
        | 1, 0 => 1
        | 1, 1 => 1
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => ((Real.sqrt 2 : ℝ) : ℂ) :=
  by rfl

/-- $U_3$ is not self-adjoint ($U_3^* \ne U_3$, line 843). -/
theorem unitaryU3_not_selfAdjoint :
    ¬ IsSelfAdjoint (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  intro h
  have h01 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h.star_eq
  simp only [CStarMatrix.star_apply, unitaryU3_apply] at h01
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  rw [star_mul', hs_star] at h01
  have hs_ne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h1 := mul_left_cancel₀ hs_ne h01
  norm_num at h1

/-- The nine basis matrices $\mu_1, \dots, \mu_9$ of $M_3(\mathbb{C})$ (lines 850–896). -/
def u3Basis (k : Fin 9) : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
    match k, i, j with
    | 0, 0, 0 => (1 : ℂ)
    | 0, 1, 0 => 1
    | 1, 0, 1 => 1
    | 1, 1, 1 => 1
    | 2, 0, 2 => 1
    | 2, 1, 2 => 1
    | 3, 0, 0 => -1
    | 3, 1, 0 => 1
    | 4, 0, 1 => -1
    | 4, 1, 1 => 1
    | 5, 0, 2 => -1
    | 5, 1, 2 => 1
    | 6, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ)
    | 7, 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)
    | 8, 2, 2 => ((Real.sqrt 2 : ℝ) : ℂ)
    | _, _, _ => 0)

/-- Entrywise evaluation of `u3Basis`. -/
@[simp, grind =]
theorem u3Basis_apply (k : Fin 9) (i j : Fin 3) :
    u3Basis k i j =
      match k, i, j with
      | 0, 0, 0 => (1 : ℂ)
      | 0, 1, 0 => 1
      | 1, 0, 1 => 1
      | 1, 1, 1 => 1
      | 2, 0, 2 => 1
      | 2, 1, 2 => 1
      | 3, 0, 0 => -1
      | 3, 1, 0 => 1
      | 4, 0, 1 => -1
      | 4, 1, 1 => 1
      | 5, 0, 2 => -1
      | 5, 1, 2 => 1
      | 6, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ)
      | 7, 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)
      | 8, 2, 2 => ((Real.sqrt 2 : ℝ) : ℂ)
      | _, _, _ => 0 :=
  by rfl

/-- Unique expansion $A = \sum_{k=0}^{8} a_k \mu_{k+1}$ in the basis `u3Basis` (lines 897–904). -/
theorem eq_u3Basis_combo (A : CStarMatrix (Fin 3) (Fin 3) ℂ) :
    ∃! a : Fin 9 → ℂ, A = ∑ k : Fin 9, a k • u3Basis k := by
  have hs_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  let a : Fin 9 → ℂ := fun k ↦
    match k with
    | 0 => (A 1 0 + A 0 0) / 2
    | 1 => (A 1 1 + A 0 1) / 2
    | 2 => (A 1 2 + A 0 2) / 2
    | 3 => (A 1 0 - A 0 0) / 2
    | 4 => (A 1 1 - A 0 1) / 2
    | 5 => (A 1 2 - A 0 2) / 2
    | 6 => A 2 0 / ((Real.sqrt 2 : ℝ) : ℂ)
    | 7 => A 2 1 / ((Real.sqrt 2 : ℝ) : ℂ)
    | 8 => A 2 2 / ((Real.sqrt 2 : ℝ) : ℂ)
  refine ⟨a, ?_, ?_⟩
  · ext i j
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, sum_fin9]
    fin_cases i <;> fin_cases j <;>
      simp [a, u3Basis_apply, div_mul_cancel₀ _ hs_ne] <;>
      ring
  · intro b hb
    ext k
    have h00 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hb
    have h01 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hb
    have h02 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) hb
    have h10 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 1 0) hb
    have h11 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hb
    have h12 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) hb
    have h20 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 2 0) hb
    have h21 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) hb
    have h22 := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) hb
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, sum_fin9,
      u3Basis_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    fin_cases k
    · simp [a, h10, h00]; ring
    · simp [a, h11, h01]; ring
    · simp [a, h12, h02]; ring
    · simp [a, h10, h00]
    · simp [a, h11, h01]
    · simp [a, h12, h02]
    · simp [a, h20, hs_ne]
    · simp [a, h21, hs_ne]
    · simp [a, h22, hs_ne]

/-- Exact $U_3$-self-adjointness characterization in `u3Basis` coordinates
$A = \sum_{k=0}^{8} a_k \mu_{k+1}$ (lines 906–912):
$U_3^* A$ is self-adjoint iff $a_0, a_4, a_8 \in \mathbb{R}$, $a_3 = \overline{a_1}$,
$a_6 = \overline{a_2}$, and $a_7 = \overline{a_5}$. -/
theorem isSelfAdjoint_star_unitaryU3_mul_iff (a : Fin 9 → ℂ) :
    IsSelfAdjoint (star (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) *
        ∑ k : Fin 9, a k • u3Basis k) ↔
      a 0 = star (a 0) ∧ a 4 = star (a 4) ∧ a 8 = star (a 8) ∧
        a 3 = star (a 1) ∧ a 6 = star (a 2) ∧ a 7 = star (a 5) := by
  have hs_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_inv_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  have hM : ∀ i j : Fin 3,
      (star (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) * ∑ k : Fin 9, a k • u3Basis k) i j =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        match i, j with
        | 0, 0 => a 0
        | 0, 1 => a 1
        | 0, 2 => a 2
        | 1, 0 => a 3
        | 1, 1 => a 4
        | 1, 2 => a 5
        | 2, 0 => a 6
        | 2, 1 => a 7
        | 2, 2 => a 8 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [unitaryU3_apply, u3Basis_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, sum_fin9,
        hs_inv_star]
    · linear_combination a 0 * h2
    · linear_combination a 1 * h2
    · linear_combination a 2 * h2
    · linear_combination a 3 * h2
    · linear_combination a 4 * h2
    · linear_combination a 5 * h2
    · ring
    · ring
    · ring
  have hs_star : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simp
  constructor
  · intro h
    have h00 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 0 0) h.star_eq
    have h11 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 1 1) h.star_eq
    have h22 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 2 2) h.star_eq
    have h10 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 1 0) h.star_eq
    have h20 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 2 0) h.star_eq
    have h21 := congrArg (fun X : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ X 2 1) h.star_eq
    simp only [CStarMatrix.star_apply, hM, star_mul', hs_star] at h00 h11 h22 h10 h20 h21
    exact ⟨(mul_left_cancel₀ hs_ne h00).symm, (mul_left_cancel₀ hs_ne h11).symm,
      (mul_left_cancel₀ hs_ne h22).symm, (mul_left_cancel₀ hs_ne h10).symm,
      (mul_left_cancel₀ hs_ne h20).symm, (mul_left_cancel₀ hs_ne h21).symm⟩
  · rintro ⟨h0, h4, h8, h1, h2, h5⟩
    rw [IsSelfAdjoint]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.star_apply, hM, star_mul', hs_star, ← h0, ← h4, ← h8, h1, h2, h5]

/-- Parameterized $U_3$-self-adjoint matrix $A$ in `u3Basis` coordinates
$a_1, a_5, a_9 \in \mathbb{R}$ and $a_2, a_3, a_6 \in \mathbb{C}$ (lines 899–918). -/
def u3HermitianMat (a1 a5 a9 : ℝ) (a2 a3 a6 : ℂ) : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (a1 : ℂ) - star a2
    | 0, 1 => a2 - (a5 : ℂ)
    | 0, 2 => a3 - a6
    | 1, 0 => (a1 : ℂ) + star a2
    | 1, 1 => a2 + (a5 : ℂ)
    | 1, 2 => a3 + a6
    | 2, 0 => star a3 * ((Real.sqrt 2 : ℝ) : ℂ)
    | 2, 1 => star a6 * ((Real.sqrt 2 : ℝ) : ℂ)
    | 2, 2 => (a9 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))

/-- Entrywise evaluation of `u3HermitianMat`. -/
@[simp, grind =]
theorem u3HermitianMat_apply (a1 a5 a9 : ℝ) (a2 a3 a6 : ℂ) (i j : Fin 3) :
    u3HermitianMat a1 a5 a9 a2 a3 a6 i j =
      match i, j with
      | 0, 0 => (a1 : ℂ) - star a2
      | 0, 1 => a2 - (a5 : ℂ)
      | 0, 2 => a3 - a6
      | 1, 0 => (a1 : ℂ) + star a2
      | 1, 1 => a2 + (a5 : ℂ)
      | 1, 2 => a3 + a6
      | 2, 0 => star a3 * ((Real.sqrt 2 : ℝ) : ℂ)
      | 2, 1 => star a6 * ((Real.sqrt 2 : ℝ) : ℂ)
      | 2, 2 => (a9 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) :=
  by rfl

/-- Product $U_3^* A = \sqrt{2} \begin{pmatrix} a_1 & a_2 & a_3 \\ \overline{a_2} & a_5 & a_6 \\
\overline{a_3} & \overline{a_6} & a_9 \end{pmatrix}$ (lines 914–918). -/
theorem star_unitaryU3_mul_u3HermitianMat (a1 a5 a9 : ℝ) (a2 a3 a6 : ℂ) :
    star (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) * u3HermitianMat a1 a5 a9 a2 a3 a6 =
      ((Real.sqrt 2 : ℝ) : ℂ) • herm3Mat a1 a5 a9 a2 a3 a6 := by
  have hs_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_inv_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryU3_apply, u3HermitianMat_apply, herm3Mat_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_three, hs_inv_star]
  · linear_combination (a1 : ℂ) * h1
  · linear_combination a2 * h1
  · linear_combination a3 * h1
  · linear_combination (starRingEnd ℂ a2) * h1
  · linear_combination (a5 : ℂ) * h1
  · linear_combination a6 * h1
  · ring
  · ring
  · ring

/-- Repaired $U_3$-positivity characterization for `u3HermitianMat` via all seven principal
minor inequalities (lines 920–924; see `README.md#formalization-notes`). -/
theorem isUPositive_u3_iff (a1 a5 a9 : ℝ) (a2 a3 a6 : ℂ) :
    IsUPositive unitaryU3 (u3HermitianMat a1 a5 a9 a2 a3 a6) ↔
      0 ≤ a1 ∧ 0 ≤ a5 ∧ 0 ≤ a9 ∧
        Complex.normSq a2 ≤ a1 * a5 ∧
        Complex.normSq a3 ≤ a1 * a9 ∧
        Complex.normSq a6 ≤ a5 * a9 ∧
        0 ≤ a1 * a5 * a9 - a1 * Complex.normSq a6 - Complex.normSq a2 * a9 -
          Complex.normSq a3 * a5 + 2 * (a2 * star a3 * a6).re := by
  have hs_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsmul : ∀ M : CStarMatrix (Fin 3) (Fin 3) ℂ,
      0 ≤ ((Real.sqrt 2 : ℝ) : ℂ) • M ↔ 0 ≤ M := fun M ↦ by
    constructor
    · intro h
      have hnonneg : (0 : ℂ) ≤ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact inv_nonneg.mpr hs_pos.le,
          by simp⟩
      have h1 := smul_nonneg hnonneg h
      have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
      rw [smul_smul, hinv, one_smul] at h1
      exact h1
    · intro h
      exact smul_nonneg (Complex.nonneg_iff.mpr
        ⟨by rw [Complex.ofReal_re]; exact hs_pos.le, by simp⟩) h
  rw [isUPositive_iff, star_unitaryU3_mul_u3HermitianMat, hsmul, herm3Mat_nonneg_iff]

/-- Quantum $U_3$-state characterization for `u3HermitianMat` (line 926):
$A$ is a quantum $U_3$-state iff $A$ is $U_3$-positive and $a_1 + a_5 + a_9 = 1/\sqrt{2}$. -/
theorem isQuantumUState_u3_iff (a1 a5 a9 : ℝ) (a2 a3 a6 : ℂ) :
    IsQuantumUState unitaryU3 (u3HermitianMat a1 a5 a9 a2 a3 a6) ↔
      IsUPositive unitaryU3 (u3HermitianMat a1 a5 a9 a2 a3 a6) ∧
        a1 + a5 + a9 = (Real.sqrt 2)⁻¹ := by
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [isQuantumUState_iff, isQuantumState_iff, isUPositive_iff,
    star_unitaryU3_mul_u3HermitianMat, cstarTrace_def, Fin.sum_univ_three]
  simp only [CStarMatrix.smul_apply, herm3Mat_apply, smul_eq_mul]
  have htr : ((Real.sqrt 2 : ℝ) : ℂ) * (a1 : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) * (a5 : ℂ) +
      ((Real.sqrt 2 : ℝ) : ℂ) * (a9 : ℂ) = 1 ↔ a1 + a5 + a9 = (Real.sqrt 2)⁻¹ := by
    have hsimp : ((Real.sqrt 2 : ℝ) : ℂ) * (a1 : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) * (a5 : ℂ) +
        ((Real.sqrt 2 : ℝ) : ℂ) * (a9 : ℂ) = ((Real.sqrt 2 * (a1 + a5 + a9) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsimp]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have := congrArg (fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * x) hre
      rwa [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul, mul_one] at this
    · intro h
      apply Complex.ext <;> simp [h]
  rw [htr]

/-- Explicit quantum $U_3$-state $A_0 = \frac{1}{3} \begin{pmatrix} 0 & 0 & 0 \\
\sqrt{2} & \sqrt{2} & \sqrt{2} \\ 1 & 1 & 1 \end{pmatrix}$ (lines 928–933). -/
def u3ExampleState : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  ((3 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i _ : Fin 3 ↦
    match i with
    | 0 => 0
    | 1 => ((Real.sqrt 2 : ℝ) : ℂ)
    | 2 => 1)

/-- Entrywise evaluation of `u3ExampleState`. -/
@[simp, grind =]
theorem u3ExampleState_apply (i j : Fin 3) :
    u3ExampleState i j =
      ((3 : ℝ)⁻¹ : ℂ) *
        match i with
        | 0 => 0
        | 1 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2 => 1 :=
  by rfl

/-- `u3ExampleState` equals `u3HermitianMat` with all parameters equal to $\frac{1}{3\sqrt{2}}$
(line 927). -/
theorem u3ExampleState_eq_u3HermitianMat :
    u3ExampleState =
      u3HermitianMat ((3 * Real.sqrt 2)⁻¹) ((3 * Real.sqrt 2)⁻¹) ((3 * Real.sqrt 2)⁻¹)
        (((3 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) (((3 * Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        (((3 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hs_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_inv : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hs_ne
  have hs_two : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u3ExampleState_apply, u3HermitianMat_apply, Complex.conj_ofReal]
  · linear_combination -(3 : ℂ)⁻¹ * hs_two
  · linear_combination -(3 : ℂ)⁻¹ * hs_two
  · linear_combination -(3 : ℂ)⁻¹ * hs_two
  · linear_combination -(3 : ℂ)⁻¹ * hs_inv
  · linear_combination -(3 : ℂ)⁻¹ * hs_inv
  · linear_combination -(3 : ℂ)⁻¹ * hs_inv

/-- `u3ExampleState` is a quantum $U_3$-state (lines 928–940). -/
theorem isQuantumUState_u3ExampleState : IsQuantumUState unitaryU3 u3ExampleState := by
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [u3ExampleState_eq_u3HermitianMat, isQuantumUState_u3_iff, isUPositive_u3_iff]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_ofReal]
  refine ⟨⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ring_nf; exact le_rfl
  · ring_nf; exact le_rfl
  · ring_nf; exact le_rfl
  · ring_nf; exact le_rfl
  · field_simp [hs_ne]; ring

/-- Explicit $9 \times 9$ matrix formula for $A_0 \otimes A_0$ (lines 942–953). -/
theorem u3ExampleProd_eq (p q : Fin 3 × Fin 3) :
    kronCStar u3ExampleState u3ExampleState p q =
      ((9 : ℝ)⁻¹ : ℂ) *
        match p.1, p.2 with
        | 0, _ => 0
        | 1, 0 => 0
        | 1, 1 => 2
        | 1, 2 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 0 => 0
        | 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 2 => 1 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases p with ⟨p1, p2⟩
  fin_cases p1 <;> fin_cases p2 <;>
    simp only [kronCStar_apply, u3ExampleState_apply] <;> norm_num
  · linear_combination (1 / 9 : ℂ) * hs2
  · ring
  · ring

/-- $A_0 \otimes A_0$ is a $(U_3 \otimes U_3)$-separable quantum $(U_3 \otimes U_3)$-state
(lines 941–954). -/
theorem isUSeparable_u3ExampleState_prod :
    IsUSeparable unitaryU3 unitaryU3 (kronCStar u3ExampleState u3ExampleState) ∧
      IsQuantumUState (unitaryKron unitaryU3 unitaryU3)
        (kronCStar u3ExampleState u3ExampleState) := by
  have hqs := (isQuantumUState_iff unitaryU3 u3ExampleState).mp isQuantumUState_u3ExampleState
  have hnonneg : 0 ≤ star (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) * u3ExampleState :=
    ((isQuantumState_iff _).mp hqs).1
  have hst : IsUPositive unitaryU3 u3ExampleState :=
    (isUPositive_iff _ _).mpr hnonneg
  have htr : cstarTrace (star (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) * u3ExampleState) = 1 :=
    ((isQuantumState_iff _).mp hqs).2
  rw [isUSeparable_iff]
  refine ⟨⟨1, fun _ ↦ 1, fun _ ↦ u3ExampleState, fun _ ↦ u3ExampleState,
      fun _ ↦ zero_le_one, by simp, fun _ ↦ hst, fun _ ↦ hst, by simp⟩, ?_⟩
  rw [isQuantumUState_iff, isQuantumState_iff, coe_unitaryKron, star_kronCStar, kronCStar_mul,
    cstarTrace_kronCStar, htr, mul_one]
  exact ⟨kronCStar_nonneg hnonneg hnonneg, rfl⟩

end ExampleU3

end Mat

end Papers.arxiv_2404_18160
