module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v2, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Vertical and Horizontal Searches for Quadratic Matrix Polynomials

Formalizes Section 2.1 (`thm:vert_src`, `thm:horiz_src`, `eq:right_psa`) and the rectangular
$4r \times 4r$ projected polynomial adaptation from Section 3 of Mehrmann and Mengi
(`arXiv:2409.04297`):
- `QuarticMatrixPoly` and its finite eigenvalues (`det (eval z) = 0`)
- `vertSearchPoly` (${\mathcal M}(\lambda; x)$) and `horizSearchPoly` (${\mathcal N}(\lambda; y)$)
  of size $(n + m) \times (n + m)$ (yielding $2n \times 2n$ for square $n \times n$ polynomials
  and $4r \times 4r$ for $3r \times r$ QR-reduced polynomials in Section 3)
- `vertSearch_iff_exists_singularValue` and `vertSearch_iff_exists_scaled_singularValue`
  (`thm:vert_src`)
- `horizSearch_nonempty_exists_imag_eig` and `horizSearch_max_re_eq` (`thm:horiz_src`,
  `eq:right_psa`), explicitly guarded by boundedness of the horizontal slice (`ass:bounded_ps`)
- `finite_vertSlice_boundary` proving that under boundedness of $\Lambda_\epsilon(P)$, every
  vertical line $\mathrm{Re}(z) = x$ meets the singular-value level set in only finitely
  many points, decomposing `vertSlice P w ε x` into finitely many closed intervals.

## Main declarations

- `Papers.arxiv_2409_04297.QuarticMatrixPoly`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.vertSearchPoly`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.horizSearchPoly`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.vertSearch_iff_exists_singularValue`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.horizSearch_max_re_eq`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.finite_vertSlice_boundary`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.1 (`thm:vert_src`,
  `thm:horiz_src`, `eq:right_psa`) and Section 3 (`4r × 4r` remark).

## Formalization Notes

None in this module (Section 2.1 statements use the paper's global boundedness assumption
`ass:bounded_ps` when taking `max Re` over horizontal slices).
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-- A degree-4 (quartic) matrix polynomial $\sum_{j=0}^4 \lambda^j A_j$ with coefficients
$A_j \in \mathbb{C}^{N \times N}$. -/
@[ext]
structure QuarticMatrixPoly (N : ℕ) where
  /-- Matrix coefficients $A_0, \dots, A_4$. -/
  coeff : Fin 5 → Matrix (Fin N) (Fin N) ℂ

namespace QuarticMatrixPoly

variable {N : ℕ}

/-- Evaluate a quartic matrix polynomial at $z \in \mathbb{C}$. -/
def eval (Q : QuarticMatrixPoly N) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin 5, z ^ (j : ℕ) • Q.coeff j

theorem eval_def (Q : QuarticMatrixPoly N) (z : ℂ) :
    Q.eval z = ∑ j : Fin 5, z ^ (j : ℕ) • Q.coeff j := rfl

/-- Finite eigenvalues $\Lambda(Q) := \{z \in \mathbb{C} \mid \det(Q(z)) = 0\}$. -/
def eigenvalues (Q : QuarticMatrixPoly N) : Set ℂ :=
  { z : ℂ | (Q.eval z).det = 0 }

theorem mem_eigenvalues_iff (Q : QuarticMatrixPoly N) (z : ℂ) :
    z ∈ Q.eigenvalues ↔ (Q.eval z).det = 0 := Iff.rfl

end QuarticMatrixPoly

namespace RectQuadraticMatrixPoly

variable {m n : ℕ}

/-- Reindex a `(n + m) × (n + m)` block matrix from `Fin n ⊕ Fin m` to `Fin (n + m)`. -/
def blockToFin {m n : ℕ} (B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
  B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Determinant of a reindexed block matrix equals the block determinant. -/
theorem det_blockToFin {m n : ℕ} (B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :
    (blockToFin B).det = B.det :=
  Matrix.det_submatrix_equiv_self finSumFinEquiv.symm B

/-- Coefficient matrices ${\mathcal M}_j(x)$ ($j = 0, \dots, 4$) for the Vertical Search
theorem (`thm:vert_src`), generalized to $m \times n$ polynomials (`(n + m) × (n + m)`). -/
def vertSearchBlock (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ) :
    Fin 5 → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ
  | 0 => Matrix.fromBlocks
      (-((ε * w.scalingSq x : ℝ) : ℂ) • 1)
      (P.eval (x : ℂ))ᴴ
      (P.eval (x : ℂ))
      (-((ε : ℝ) : ℂ) • 1)
  | 1 => Matrix.fromBlocks 0 (-(P.derivEval (x : ℂ))ᴴ) (P.derivEval (x : ℂ)) 0
  | 2 => Matrix.fromBlocks
      (((ε * (2 * w.wm ^ 2 * x ^ 2 + w.wc ^ 2) : ℝ) : ℂ) • 1)
      P.Mᴴ
      P.M
      0
  | 3 => 0
  | 4 => Matrix.fromBlocks (-((ε * w.wm ^ 2 : ℝ) : ℂ) • 1) 0 0 0

/-- Vertical search quartic matrix polynomial ${\mathcal M}(\lambda; x)$ (`thm:vert_src`)
of size $(n + m) \times (n + m)$ ($2n \times 2n$ when $m = n$, $4r \times 4r$ when $m = 3r$). -/
def vertSearchPoly (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ) :
    QuarticMatrixPoly (n + m) where
  coeff j := blockToFin (P.vertSearchBlock w ε x j)

/-- Coefficient matrices ${\mathcal N}_j(y)$ ($j = 0, \dots, 4$) for the Horizontal Search
theorem (`thm:horiz_src`), generalized to $m \times n$ polynomials (`(n + m) × (n + m)`). -/
def horizSearchBlock (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε y : ℝ) :
    Fin 5 → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ
  | 0 => Matrix.fromBlocks
      (-((ε * w.scalingSq y : ℝ) : ℂ) • 1)
      (P.eval ((y : ℂ) * I))ᴴ
      (P.eval ((y : ℂ) * I))
      (-((ε : ℝ) : ℂ) • 1)
  | 1 => Matrix.fromBlocks 0 ((-I) • (P.derivEval ((y : ℂ) * I))ᴴ)
      ((-I) • P.derivEval ((y : ℂ) * I)) 0
  | 2 => Matrix.fromBlocks
      (((ε * (2 * w.wm ^ 2 * y ^ 2 + w.wc ^ 2) : ℝ) : ℂ) • 1)
      (-P.Mᴴ)
      (-P.M)
      0
  | 3 => 0
  | 4 => Matrix.fromBlocks (-((ε * w.wm ^ 2 : ℝ) : ℂ) • 1) 0 0 0

/-- Horizontal search quartic matrix polynomial ${\mathcal N}(\lambda; y)$ (`thm:horiz_src`)
of size $(n + m) \times (n + m)$. -/
def horizSearchPoly (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε y : ℝ) :
    QuarticMatrixPoly (n + m) where
  coeff j := blockToFin (P.horizSearchBlock w ε y j)

/-- Common block Hermitian matrix evaluated at $x + i y$ by both
${\mathcal M}(iy; x)$ and ${\mathcal N}(ix; y)$. -/
def commonSearchBlock (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (-((ε * w.scalingSq ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ) • 1)
    (P.eval ((x : ℂ) + (y : ℂ) * I))ᴴ
    (P.eval ((x : ℂ) + (y : ℂ) * I))
    (-((ε : ℝ) : ℂ) • 1)

private theorem norm_real_add_imag_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private theorem norm_real_add_imag_I_pow_four (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by
  calc ‖(x : ℂ) + (y : ℂ) * I‖ ^ 4
      = (‖(x : ℂ) + (y : ℂ) * I‖ ^ 2) ^ 2 := by ring
    _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [norm_real_add_imag_I]

private theorem vertSearchBlock_eval_eq (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) :
    ∑ j : Fin 5, ((y : ℂ) * I) ^ (j : ℕ) • P.vertSearchBlock w ε x j =
      P.commonSearchBlock w ε x y := by
  rw [Fin.sum_univ_five]
  have hval4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [vertSearchBlock, commonSearchBlock, Fin.val_zero, Fin.val_one, Fin.val_two,
    hval4, pow_zero, one_smul, pow_one, smul_zero, add_zero,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  have hP : P.eval ((x : ℂ) + (y : ℂ) * I) =
      P.eval (x : ℂ) + ((y : ℂ) * I) • P.derivEval (x : ℂ) + ((y : ℂ) * I) ^ 2 • P.M :=
    P.eval_add_mul_I x y
  have hPH : (P.eval ((x : ℂ) + (y : ℂ) * I))ᴴ =
      (P.eval (x : ℂ))ᴴ + ((y : ℂ) * I) • (-(P.derivEval (x : ℂ))ᴴ) +
        ((y : ℂ) * I) ^ 2 • P.Mᴴ := by
    rw [hP, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul]
    have hstar1 : star ((y : ℂ) * I) = -((y : ℂ) * I) := by
      rw [star_mul, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    have hstar2 : star (((y : ℂ) * I) ^ 2) = ((y : ℂ) * I) ^ 2 := by
      rw [star_pow, hstar1]; ring
    rw [hstar1, hstar2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hTL : -((ε * w.scalingSq x : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      ((y : ℂ) * I) ^ 2 • (((ε * (2 * w.wm ^ 2 * x ^ 2 + w.wc ^ 2) : ℝ) : ℂ) • 1) +
      ((y : ℂ) * I) ^ 4 • (-((ε * w.wm ^ 2 : ℝ) : ℂ) • 1) =
      -((ε * w.scalingSq ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ) • 1 := by
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    have hi2 : ((y : ℂ) * I) ^ 2 = -((y : ℂ) ^ 2) := by
      calc ((y : ℂ) * I) ^ 2 = (y : ℂ) ^ 2 * I ^ 2 := by ring
        _ = -((y : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    have hi4 : ((y : ℂ) * I) ^ 4 = (y : ℂ) ^ 4 := by
      calc ((y : ℂ) * I) ^ 4 = (((y : ℂ) * I) ^ 2) ^ 2 := by ring
        _ = (-((y : ℂ) ^ 2)) ^ 2 := by rw [hi2]
        _ = (y : ℂ) ^ 4 := by ring
    rw [hi2, hi4, PerturbWeights.scalingSq_def, PerturbWeights.scalingSq_def,
      norm_real_add_imag_I, norm_real_add_imag_I_pow_four]
    push_cast
    ring
  rw [hTL, ← hPH, ← hP]

private theorem horizSearchBlock_eval_eq (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) :
    ∑ j : Fin 5, ((x : ℂ) * I) ^ (j : ℕ) • P.horizSearchBlock w ε y j =
      P.commonSearchBlock w ε x y := by
  rw [Fin.sum_univ_five]
  have hval4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [horizSearchBlock, commonSearchBlock, Fin.val_zero, Fin.val_one, Fin.val_two,
    hval4, pow_zero, one_smul, pow_one, smul_zero, add_zero,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  have hP : P.eval ((x : ℂ) + (y : ℂ) * I) =
      P.eval ((y : ℂ) * I) + (x : ℂ) • P.derivEval ((y : ℂ) * I) + (x : ℂ) ^ 2 • P.M :=
    P.eval_real_add_imag x y
  have hBL : P.eval ((y : ℂ) * I) + ((x : ℂ) * I) • ((-I) • P.derivEval ((y : ℂ) * I)) +
      ((x : ℂ) * I) ^ 2 • (-P.M) = P.eval ((x : ℂ) + (y : ℂ) * I) := by
    rw [smul_smul, smul_neg]
    have hc1 : ((x : ℂ) * I) * (-I) = (x : ℂ) := by
      calc ((x : ℂ) * I) * (-I) = -(x : ℂ) * I ^ 2 := by ring
        _ = (x : ℂ) := by rw [Complex.I_sq]; ring
    have hc2 : -(((x : ℂ) * I) ^ 2 • P.M) = (x : ℂ) ^ 2 • P.M := by
      have hi2 : ((x : ℂ) * I) ^ 2 = -((x : ℂ) ^ 2) := by
        calc ((x : ℂ) * I) ^ 2 = (x : ℂ) ^ 2 * I ^ 2 := by ring
          _ = -((x : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      rw [hi2, neg_smul, neg_neg]
    rw [hc1, hc2, ← hP]
  have hTR : (P.eval ((y : ℂ) * I))ᴴ +
      ((x : ℂ) * I) • ((-I) • (P.derivEval ((y : ℂ) * I))ᴴ) +
      ((x : ℂ) * I) ^ 2 • (-P.Mᴴ) = (P.eval ((x : ℂ) + (y : ℂ) * I))ᴴ := by
    rw [hP, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul]
    have hsm1 : star (x : ℂ) = (x : ℂ) := by rw [← starRingEnd_apply, Complex.conj_ofReal]
    have hsm2 : star ((x : ℂ) ^ 2) = (x : ℂ) ^ 2 := by rw [star_pow, hsm1]
    have hc1 : ((x : ℂ) * I) * (-I) = (x : ℂ) := by
      calc ((x : ℂ) * I) * (-I) = -(x : ℂ) * I ^ 2 := by ring
        _ = (x : ℂ) := by rw [Complex.I_sq]; ring
    have hi2 : ((x : ℂ) * I) ^ 2 = -((x : ℂ) ^ 2) := by
      calc ((x : ℂ) * I) ^ 2 = (x : ℂ) ^ 2 * I ^ 2 := by ring
        _ = -((x : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    rw [hsm1, hsm2, smul_smul, hc1, hi2, neg_smul, smul_neg, neg_neg]
  have hTL : -((ε * w.scalingSq y : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      ((x : ℂ) * I) ^ 2 • (((ε * (2 * w.wm ^ 2 * y ^ 2 + w.wc ^ 2) : ℝ) : ℂ) • 1) +
      ((x : ℂ) * I) ^ 4 • (-((ε * w.wm ^ 2 : ℝ) : ℂ) • 1) =
      -((ε * w.scalingSq ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ) • 1 := by
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    have hi2 : ((x : ℂ) * I) ^ 2 = -((x : ℂ) ^ 2) := by
      calc ((x : ℂ) * I) ^ 2 = (x : ℂ) ^ 2 * I ^ 2 := by ring
        _ = -((x : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    have hi4 : ((x : ℂ) * I) ^ 4 = (x : ℂ) ^ 4 := by
      calc ((x : ℂ) * I) ^ 4 = (((x : ℂ) * I) ^ 2) ^ 2 := by ring
        _ = (-((x : ℂ) ^ 2)) ^ 2 := by rw [hi2]
        _ = (x : ℂ) ^ 4 := by ring
    rw [hi2, hi4, PerturbWeights.scalingSq_def, PerturbWeights.scalingSq_def,
      norm_real_add_imag_I, norm_real_add_imag_I_pow_four]
    push_cast
    ring
  rw [hTL, hTR, hBL]

theorem vertSearchPoly_eval_imag (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) :
    (P.vertSearchPoly w ε x).eval ((y : ℂ) * I) = blockToFin (P.commonSearchBlock w ε x y) := by
  rw [QuarticMatrixPoly.eval, vertSearchPoly, ← vertSearchBlock_eval_eq P w ε x y]
  ext i j
  simp [blockToFin, Matrix.sum_apply, Matrix.smul_apply]

theorem horizSearchPoly_eval_imag (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) :
    (P.horizSearchPoly w ε y).eval ((x : ℂ) * I) = blockToFin (P.commonSearchBlock w ε x y) := by
  rw [QuarticMatrixPoly.eval, horizSearchPoly, ← horizSearchBlock_eval_eq P w ε x y]
  ext i j
  simp [blockToFin, Matrix.sum_apply, Matrix.smul_apply]

/-- For a matrix $A \in \mathbb{C}^{m \times n}$ and $c \ge 0$, $\det(A^H A - c^2 I_n) = 0$
if and only if some singular value $\sigma_k(A)$ ($k < n$) equals $c$. Note that this holds for
both square $n \times n$ and rectangular $m \times n$ matrices (even when $m < n$, where the tail
singular values vanish). -/
theorem det_conjTranspose_mul_sub_sq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {c : ℝ} (hc : 0 ≤ c) :
    (Aᴴ * A - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 ↔
      ∃ k < n, A.toEuclideanLin.singularValues k = c := by
  let T := A.toEuclideanLin
  let E := EuclideanSpace ℂ (Fin n)
  have hdn : Module.finrank ℂ E = n := finrank_euclideanSpace_fin
  have hAT : (Aᴴ * A).toEuclideanLin = T.adjoint ∘ₗ T := by
    simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  constructor
  · intro hdet
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : E := (EuclideanSpace.equiv (Fin n) ℂ).symm v₀
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hv₀_ne
      exact congrArg (EuclideanSpace.equiv (Fin n) ℂ) hv0
    have hv_eig : (T.adjoint ∘ₗ T) v = ((c ^ 2 : ℝ) : ℂ) • v := by
      rw [← hAT]
      ext i
      have hi : ((Aᴴ * A - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v₀) i = 0 :=
        congrFun hv₀_ker i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hi
      exact hi
    let b := T.rightSingularBasis
    have hv_repr : ∑ i : Fin (Module.finrank ℂ E), ⟪b i, v⟫_ℂ • b i = v :=
      b.sum_repr' v
    have hcoeff : ∃ i : Fin (Module.finrank ℂ E), ⟪b i, v⟫_ℂ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hv_ne
      rw [← hv_repr]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hzero i]
    obtain ⟨i, hi_ne⟩ := hcoeff
    have hinner1 : ⟪b i, (T.adjoint ∘ₗ T) v⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) * ⟪b i, v⟫_ℂ := by
      rw [hv_eig, inner_smul_right]
    have hinner2 : ⟪b i, (T.adjoint ∘ₗ T) v⟫_ℂ =
        ((T.singularValues (i : ℕ) ^ 2 : ℝ) : ℂ) * ⟪b i, v⟫_ℂ := by
      have hsymm : (T.adjoint ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
      rw [← hsymm (b i) v]
      change ⟪(LinearMap.adjoint T ∘ₗ T) (T.rightSingularBasis i), v⟫_ℂ = _
      rw [T.adjoint_comp_self_rightSingularBasis i, inner_smul_left, RCLike.conj_ofReal]
      simp [b]
    have hsq_complex : ((T.singularValues (i : ℕ) ^ 2 : ℝ) : ℂ) = ((c ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hi_ne (hinner2.symm.trans hinner1)
    have hsq : T.singularValues (i : ℕ) ^ 2 = c ^ 2 := Complex.ofReal_inj.mp hsq_complex
    have heq : T.singularValues (i : ℕ) = c :=
      (sq_eq_sq₀ (T.singularValues_nonneg _) hc).mp hsq
    exact ⟨i.1, Nat.lt_of_lt_of_eq i.isLt hdn, heq⟩
  · rintro ⟨k, hk, hσ⟩
    let i : Fin (Module.finrank ℂ E) := ⟨k, Nat.lt_of_lt_of_eq hk hdn.symm⟩
    let v : E := T.rightSingularBasis i
    have hv_norm : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one i
    have hv0_ne : v.ofLp ≠ 0 := by
      intro h0
      have : ‖v‖ = 0 := by simp [show v = 0 from WithLp.ofLp_injective 2 h0]
      linarith [hv_norm]
    have hv_eig : (T.adjoint ∘ₗ T) v = ((c ^ 2 : ℝ) : ℂ) • v := by
      have hbase := T.adjoint_comp_self_rightSingularBasis i
      have hsi : T.singularValues (i : ℕ) = c := hσ
      rw [hsi] at hbase
      simpa [v] using hbase
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v.ofLp, hv0_ne, ?_⟩
    ext j
    have hj : ((Aᴴ * A).toEuclideanLin v).ofLp j = (((c ^ 2 : ℝ) : ℂ) • v).ofLp j := by
      rw [hAT, hv_eig]
    change ((Aᴴ * A - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v.ofLp) j = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hj1 : ((Aᴴ * A) *ᵥ v.ofLp) j = ((Aᴴ * A).toEuclideanLin v).ofLp j := rfl
    rw [hj1, hj, PiLp.smul_apply, smul_eq_mul, sub_self]

theorem det_commonSearchBlock_eq_zero_iff (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    (P.commonSearchBlock w ε x y).det = 0 ↔
      ∃ k < n, (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k =
        ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := by
  let D : Matrix (Fin m) (Fin m) ℂ := -((ε : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hεc : (-((ε : ℝ) : ℂ)) ≠ 0 := by simp [hε.ne']
  let invD : Matrix (Fin m) (Fin m) ℂ := (-((ε : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hinv_left : invD * D = 1 := by
    ext i j
    simp only [invD, D, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply, hε.ne']
    · simp [Matrix.one_apply, hij]
  let instD : Invertible D := invertibleOfLeftInverse D invD hinv_left
  have hinvD : instD.invOf = invD := rfl
  have hD_det : D.det ≠ 0 := by
    dsimp [D]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_ne_zero m hεc
  set A := P.eval ((x : ℂ) + (y : ℂ) * I)
  set ρ := w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖
  have hschur : (P.commonSearchBlock w ε x y).det =
      D.det * (-((ε * ρ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        Aᴴ * instD.invOf * A).det := by
    simpa [commonSearchBlock, A, D, ρ, w.scalingFun_sq] using
      @Matrix.det_fromBlocks₂₂ (Fin n) (Fin m) ℂ _ _ _ _ _
        (-((ε * w.scalingSq ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ) • 1) Aᴴ A D instD
  have hblk : -((ε * ρ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      Aᴴ * instD.invOf * A =
      (((ε⁻¹ : ℝ) : ℂ)) • (Aᴴ * A - (((ε * ρ) ^ 2 : ℝ) : ℂ) • 1) := by
    rw [hinvD]
    ext i j
    simp only [invD, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, smul_eq_mul]
    have hεc_pos : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    by_cases hij : i = j
    · simp [hij]; field_simp [hεc_pos]; ring
    · simp [hij]
  rw [hschur, hblk, mul_eq_zero, or_iff_right hD_det, Matrix.det_smul, Fintype.card_fin,
    mul_eq_zero, or_iff_right (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (inv_ne_zero hε.ne')))]
  exact det_conjTranspose_mul_sub_sq_eq_zero_iff A
    (mul_nonneg hε.le (w.scalingFun_nonneg _))

/-- **Vertical Search Theorem (`thm:vert_src`)** (unscaled singular-value formulation valid for all
$x, y \in \mathbb{R}$, $\epsilon > 0$, and rectangular $m \times n$ or square $n \times n$
polynomials): $i y$ is an eigenvalue of ${\mathcal M}(\lambda; x)$ iff some singular value of
$P(x + i y)$ equals $\epsilon p_w(|x + i y|)$. -/
theorem vertSearch_iff_exists_singularValue (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ((y : ℂ) * I) ∈ (P.vertSearchPoly w ε x).eigenvalues ↔
      ∃ k < n, (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k =
        ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := by
  rw [QuarticMatrixPoly.mem_eigenvalues_iff, vertSearchPoly_eval_imag, det_blockToFin]
  exact P.det_commonSearchBlock_eq_zero_iff w hε x y

/-- **Vertical Search Theorem (`thm:vert_src`, original scaled form)**: whenever
$p_w(|x + iy|) \neq 0$, $i y \in \Lambda({\mathcal M}(\lambda; x))$ iff some singular value of
$\{1 / p_w(|x + i y|)\} P(x + i y)$ equals $\epsilon$. -/
theorem vertSearch_iff_exists_scaled_singularValue (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε) {x y : ℝ}
    (hpw : w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ ≠ 0) :
    ((y : ℂ) * I) ∈ (P.vertSearchPoly w ε x).eigenvalues ↔
      ∃ k < n,
        (((w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ)⁻¹ •
          P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k = ε := by
  rw [P.vertSearch_iff_exists_singularValue w hε x y]
  have hpw_pos : 0 < w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := (w.scalingFun_pos_iff _).mpr hpw
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  have hlin : ((((w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ)⁻¹ •
      P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin) =
      ((w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ : ℝ) : ℂ)⁻¹ •
        (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin := by
    ext v i; simp [PiLp.smul_apply]
  rw [hlin, LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, _root_.norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hpw_pos.le, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ hpw_pos.ne', mul_comm (w.scalingFun _)]

/-- Horizontal slice ${\mathcal H}(y) := \Lambda_\epsilon(P) \cap \{\mathrm{Im}(z) = y\}$
from `thm:horiz_src`. -/
def horizSlice (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε y : ℝ) : Set ℂ :=
  P.svPseudospectrum w ε ∩ { z : ℂ | z.im = y }

@[simp]
theorem mem_horizSlice_iff (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε y : ℝ) (z : ℂ) :
    z ∈ P.horizSlice w ε y ↔ z ∈ P.svPseudospectrum w ε ∧ z.im = y := Iff.rfl

theorem horizSlice_isClosed (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε y : ℝ) : IsClosed (P.horizSlice w ε y) :=
  (P.isClosed_svPseudospectrum w ε).inter (isClosed_eq Complex.continuous_im continuous_const)

/-- Attainment of the rightmost point on a nonempty bounded horizontal slice ${\mathcal H}(y)$:
its real part satisfies $\sigma_{\min}(P(x_\ast + i y)) = \epsilon p_w(|x_\ast + i y|)$. -/
theorem exists_rightmost_mem_horizSlice (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε y : ℝ) (hne : (P.horizSlice w ε y).Nonempty)
    (hbdd : Bornology.IsBounded (P.horizSlice w ε y)) :
    ∃ x : ℝ, (x : ℂ) + (y : ℂ) * I ∈ P.horizSlice w ε y ∧
      (∀ z ∈ P.horizSlice w ε y, z.re ≤ x) ∧
      (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue =
        ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := by
  have hcomp : IsCompact (P.horizSlice w ε y) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.horizSlice_isClosed w ε y, hbdd⟩
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have hzeq : ((z.re : ℝ) : ℂ) + (y : ℂ) * I = z := by
    apply Complex.ext
    · simp
    · simpa using hz.2.symm
  refine ⟨z.re, ?_, fun w' hw' ↦ hmax hw', ?_⟩
  · rwa [hzeq]
  · rw [hzeq]
    refine le_antisymm hz.1 ?_
    by_contra hlt
    push Not at hlt
    have hgap_neg : P.pseudospectrumGap w ε z < 0 := sub_neg.mpr hlt
    have hev : ∀ᶠ z' in 𝓝 z, P.pseudospectrumGap w ε z' < 0 :=
      (P.continuous_pseudospectrumGap w ε).continuousAt.eventually_lt continuousAt_const hgap_neg
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    let z' : ℂ := z + ((r / 2 : ℝ) : ℂ)
    have hdist : dist z' z < r := by
      rw [dist_eq_norm]
      have hsub : z' - z = ((r / 2 : ℝ) : ℂ) := by simp [z']
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
      linarith
    have hz'_mem : z' ∈ P.horizSlice w ε y := by
      refine ⟨(P.mem_svPseudospectrum_iff_gap_nonpos w ε z').mpr (hr hdist).le, ?_⟩
      simpa [z'] using hz.2
    have hle : z'.re ≤ z.re := hmax hz'_mem
    have hz'_re : z'.re = z.re + r / 2 := by simp [z']
    linarith

/-- **Horizontal Search Theorem (`thm:horiz_src`, existence of a purely imaginary eigenvalue)**:
when $0 < n$, $\epsilon > 0$, and ${\mathcal H}(y)$ is nonempty and bounded,
${\mathcal N}(\lambda; y)$ has a purely imaginary eigenvalue. -/
theorem horizSearch_nonempty_exists_imag_eig (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (y : ℝ)
    (hne : (P.horizSlice w ε y).Nonempty) (hbdd : Bornology.IsBounded (P.horizSlice w ε y)) :
    ∃ x : ℝ, ((x : ℂ) * I) ∈ (P.horizSearchPoly w ε y).eigenvalues := by
  obtain ⟨x, _, _, hbd⟩ := P.exists_rightmost_mem_horizSlice w ε y hne hbdd
  refine ⟨x, ?_⟩
  rw [QuarticMatrixPoly.mem_eigenvalues_iff, horizSearchPoly_eval_imag, det_blockToFin,
    P.det_commonSearchBlock_eq_zero_iff w hε x y]
  refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_⟩
  simpa [Matrix.minSingularValue_def] using hbd

/-- **Horizontal Search Theorem (`thm:horiz_src`, `eq:right_psa`)**: when $0 < n$,
$\epsilon > 0$, and ${\mathcal H}(y)$ is nonempty and bounded,
$\max \mathrm{Re}\{{\mathcal H}(y)\} = \max\{x \in \mathbb{R} \mid i x \in
\Lambda({\mathcal N}(\lambda; y))\}$. -/
theorem horizSearch_max_re_eq (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (y : ℝ)
    (hne : (P.horizSlice w ε y).Nonempty) (hbdd : Bornology.IsBounded (P.horizSlice w ε y)) :
    sSup (Complex.re '' P.horizSlice w ε y) =
      sSup { x : ℝ | ((x : ℂ) * I) ∈ (P.horizSearchPoly w ε y).eigenvalues } := by
  obtain ⟨x₀, hx₀_mem, hx₀_max, hx₀_bd⟩ := P.exists_rightmost_mem_horizSlice w ε y hne hbdd
  have hx₀_eig : ((x₀ : ℂ) * I) ∈ (P.horizSearchPoly w ε y).eigenvalues := by
    rw [QuarticMatrixPoly.mem_eigenvalues_iff, horizSearchPoly_eval_imag, det_blockToFin,
      P.det_commonSearchBlock_eq_zero_iff w hε x₀ y]
    refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_⟩
    simpa [Matrix.minSingularValue_def] using hx₀_bd
  have hre_eq : sSup (Complex.re '' P.horizSlice w ε y) = x₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image Complex.re) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hx₀_max z hz
    · have hcomp : IsCompact (P.horizSlice w ε y) :=
        Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.horizSlice_isClosed w ε y, hbdd⟩
      exact le_csSup (hcomp.image Complex.continuous_re).bddAbove
        ⟨(x₀ : ℂ) + (y : ℂ) * I, hx₀_mem, by simp⟩
  have heig_eq : sSup { x : ℝ | ((x : ℂ) * I) ∈ (P.horizSearchPoly w ε y).eigenvalues } = x₀ := by
    have heig_mem : ∀ x : ℝ, ((x : ℂ) * I) ∈ (P.horizSearchPoly w ε y).eigenvalues →
        x ≤ x₀ := by
      intro x hx
      rw [QuarticMatrixPoly.mem_eigenvalues_iff, horizSearchPoly_eval_imag, det_blockToFin,
        P.det_commonSearchBlock_eq_zero_iff w hε x y] at hx
      obtain ⟨k, hk, hσ⟩ := hx
      have hmin_le : (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue ≤
          ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := by
        calc (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue
            ≤ (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k := by
              rw [Matrix.minSingularValue_def]
              exact (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues_antitone
                (by rw [Fintype.card_fin]; omega)
          _ = ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := hσ
      have hz_mem : (x : ℂ) + (y : ℂ) * I ∈ P.horizSlice w ε y :=
        ⟨hmin_le, by simp⟩
      simpa using hx₀_max _ hz_mem
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨x₀, hx₀_eig⟩ heig_mem
    · exact le_csSup ⟨x₀, fun x hx ↦ heig_mem x hx⟩ hx₀_eig
  rw [hre_eq, heig_eq]

/-- Vertical slice $\mathcal{V}(x) := \{ y \in \mathbb{R} \mid x + i y \in \Lambda_\epsilon(P) \}$
used in `alg:criss-cross`. -/
def vertSlice (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ) : Set ℝ :=
  { y : ℝ | (x : ℂ) + (y : ℂ) * I ∈ P.svPseudospectrum w ε }

theorem mem_vertSlice_iff (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x y : ℝ) :
    y ∈ P.vertSlice w ε x ↔ (x : ℂ) + (y : ℂ) * I ∈ P.svPseudospectrum w ε := Iff.rfl

theorem isClosed_vertSlice (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ) :
    IsClosed (P.vertSlice w ε x) := by
  have hcont : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
    continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)
  exact (P.isClosed_svPseudospectrum w ε).preimage hcont

theorem isBounded_vertSlice (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    Bornology.IsBounded (P.vertSlice w ε x) := by
  rw [Metric.isBounded_iff] at hbdd ⊢
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hdist := hC hy₁ hy₂
  have hsub : ((x : ℂ) + (y₁ : ℂ) * I) - ((x : ℂ) + (y₂ : ℂ) * I) =
      (((y₁ - y₂ : ℝ) : ℂ) * I) := by push_cast; ring
  have hdeq : dist ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) = dist y₁ y₂ := by
    rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.dist_eq]
  exact hdeq ▸ hdist

/-- Polynomial matrix in `Polynomial ℂ` whose determinant vanishes at `y : ℂ` (for `y : ℝ`)
precisely when `(P.eval (x + i y))ᴴ * P.eval (x + i y) - ε² p_w(|x + i y|)² I` is singular. -/
private def vertGramPoly (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε x : ℝ) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  let Y : Polynomial ℂ := Polynomial.X
  let IY : Polynomial ℂ := Polynomial.C I * Y
  Matrix.of fun i j ↦
    (∑ k : Fin m,
      (Polynomial.C ((P.eval (x : ℂ))ᴴ i k) - IY * Polynomial.C ((P.derivEval (x : ℂ))ᴴ i k) +
        IY ^ 2 * Polynomial.C (P.Mᴴ i k)) *
      (Polynomial.C (P.eval (x : ℂ) k j) + IY * Polynomial.C (P.derivEval (x : ℂ) k j) +
        IY ^ 2 * Polynomial.C (P.M k j))) -
    (if i = j then
      Polynomial.C ((ε ^ 2 : ℝ) : ℂ) *
        (Polynomial.C ((w.wm ^ 2 : ℝ) : ℂ) * (Polynomial.C ((x ^ 2 : ℝ) : ℂ) + Y ^ 2) ^ 2 +
         Polynomial.C ((w.wc ^ 2 : ℝ) : ℂ) * (Polynomial.C ((x ^ 2 : ℝ) : ℂ) + Y ^ 2) +
         Polynomial.C ((w.wk ^ 2 : ℝ) : ℂ))
     else 0)

private theorem eval_det_vertGramPoly (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε x y : ℝ) :
    (P.vertGramPoly w ε x).det.eval (y : ℂ) =
      ((P.eval ((x : ℂ) + (y : ℂ) * I))ᴴ * P.eval ((x : ℂ) + (y : ℂ) * I) -
        (((ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  have heval : (P.vertGramPoly w ε x).det.eval (y : ℂ) =
      ((P.vertGramPoly w ε x).map (Polynomial.eval (y : ℂ))).det := by
    have hmap : (P.vertGramPoly w ε x).det.eval (y : ℂ) =
        (Polynomial.evalRingHom (y : ℂ)) (P.vertGramPoly w ε x).det := rfl
    rw [hmap, RingHom.map_det]
    rfl
  rw [heval]
  congr 1
  ext i j
  have hP := P.eval_add_mul_I x y
  have hPH : (P.eval ((x : ℂ) + (y : ℂ) * I))ᴴ =
      (P.eval (x : ℂ))ᴴ - ((y : ℂ) * I) • (P.derivEval (x : ℂ))ᴴ +
        ((y : ℂ) * I) ^ 2 • P.Mᴴ := by
    rw [hP, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul]
    have hstar1 : star ((y : ℂ) * I) = -((y : ℂ) * I) := by
      rw [star_mul, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    have hstar2 : star (((y : ℂ) * I) ^ 2) = ((y : ℂ) * I) ^ 2 := by
      rw [star_pow, hstar1]; ring
    rw [hstar1, hstar2, neg_smul, sub_eq_add_neg]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hPH, hP]
  simp only [vertGramPoly, Matrix.map_apply, Matrix.of_apply, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Matrix.one_apply_eq, mul_one, mul_pow, w.scalingFun_sq,
      PerturbWeights.scalingSq_def, norm_real_add_imag_I, norm_real_add_imag_I_pow_four]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · push_cast; ring
  · simp only [hij, ↓reduceIte, Polynomial.eval_zero, Matrix.one_apply_ne hij, mul_zero,
      sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Under boundedness of $\Lambda_\epsilon(P)$, only finitely many $y \in \mathbb{R}$ on the
vertical line $\mathrm{Re}(z) = x$ can achieve any singular value equal to
$\epsilon p_w(|x + i y|)$. In particular, the boundary of the vertical slice is finite. -/
theorem finite_vertSlice_singularValue_roots (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) (x : ℝ) :
    { y : ℝ | ∃ k < n, (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k =
      ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ }.Finite := by
  let Q : Polynomial ℂ := (P.vertGramPoly w ε x).det
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hbdd_v := P.isBounded_vertSlice w ε x hbdd
    rw [Metric.isBounded_iff] at hbdd_v
    obtain ⟨C, hC⟩ := hbdd_v
    have hall : ∀ y : ℝ, y ∈ P.vertSlice w ε x := by
      intro y
      have hev : Q.eval (y : ℂ) = 0 := by simp [hQ0]
      rw [P.eval_det_vertGramPoly w ε x y,
        det_conjTranspose_mul_sub_sq_eq_zero_iff _ (mul_nonneg hε (w.scalingFun_nonneg _))] at hev
      obtain ⟨k, hk, hσ⟩ := hev
      rw [mem_vertSlice_iff, RectQuadraticMatrixPoly.mem_svPseudospectrum_iff]
      calc (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue
          ≤ (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues k := by
            rw [Matrix.minSingularValue_def]
            exact (P.eval ((x : ℂ) + (y : ℂ) * I)).toEuclideanLin.singularValues_antitone
              (by rw [Fintype.card_fin]; omega)
        _ = ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ := hσ
    have hdist := hC (hall 0) (hall (|C| + 1))
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)] at hdist
    linarith [le_abs_self C]
  have hroots_fin : { y : ℝ | Q.eval (y : ℂ) = 0 }.Finite := by
    have hinj : Function.Injective (fun y : ℝ ↦ (y : ℂ)) := Complex.ofReal_injective
    have hpre : { y : ℝ | Q.eval (y : ℂ) = 0 } =
        (fun y : ℝ ↦ (y : ℂ)) ⁻¹' { z : ℂ | Q.eval z = 0 } := rfl
    rw [hpre]
    refine Set.Finite.preimage hinj.injOn ?_
    have hset : { z : ℂ | Q.eval z = 0 } = (Q.roots.toFinset : Set ℂ) := by
      ext z
      simp [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    rw [hset]
    exact Finset.finite_toSet _
  refine hroots_fin.subset fun y hy ↦ ?_
  change Q.eval (y : ℂ) = 0
  rw [P.eval_det_vertGramPoly w ε x y,
    det_conjTranspose_mul_sub_sq_eq_zero_iff _ (mul_nonneg hε (w.scalingFun_nonneg _))]
  exact hy

/-- Under boundedness of $\Lambda_\epsilon(P)$, only finitely many $y \in \mathbb{R}$ satisfy
the vertical-slice boundary equation $\sigma_{\min}(P(x + i y)) = \epsilon p_w(|x + i y|)$. -/
theorem finite_vertSlice_boundary (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) (x : ℝ) :
    { y : ℝ | (P.eval ((x : ℂ) + (y : ℂ) * I)).minSingularValue =
      ε * w.scalingFun ‖(x : ℂ) + (y : ℂ) * I‖ }.Finite := by
  refine (P.finite_vertSlice_singularValue_roots w hn hε hbdd x).subset fun y hy ↦ ?_
  exact ⟨n - 1, Nat.sub_lt hn zero_lt_one, by simpa [Matrix.minSingularValue_def] using hy⟩

end RectQuadraticMatrixPoly

end Papers.arxiv_2409_04297
