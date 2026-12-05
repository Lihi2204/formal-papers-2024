module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eda Yilmaz, Georgii Oblapenko, Manuel
   Torrilhon, "On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials",
   arXiv:2407.05894, https://arxiv.org/abs/2407.05894, DOI: https://doi.org/10.1137/24m1679069.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Schur Complements, Gramian Matrices, and Realizable Moment Closures

This module formalizes Appendix A, Section 2, and Section 4 Definition 4.1 of Eda Yilmaz,
Georgii Oblapenko, and Manuel Torrilhon, *On Nonlinear Closures for Moment Equations Based on
Orthogonal Polynomials* (`arXiv:2407.05894`), under standard Lean axioms:

1. **Schur complements and partitioned inverses**: the Schur complement
   $S = D - C^{\mathsf{T}} A^{-1} B$ of $\begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix}$,
   unitriangular block-shear factorization of the inverse, determinant factorization, quadratic and
   bilinear forms of the inverse (including symmetric and bordered scalar specializations on
   $\mathrm{Fin}\,(n+1)$), and positive-definite block characterization.
2. **Distribution densities, Gramian matrices, and Hamburger realizability**: kinetic velocity
   densities $f : \mathbb{R} \to \mathbb{R}$, polynomial moments
   $u_k = \int_{\mathbb{R}} c^k f(c)\,dc$, monomial Gramian matrices $G_n$, the equivalence
   between membership in the realizable moment cone $\mathcal{R} \subset \mathbb{R}^{M+1}$ and
   positive definiteness of $G_{\lfloor M/2 \rfloor}$ (hence openness of $\mathcal{R}$), proved
   via unit-sphere compactness, unipotent Gaussian deconvolution, Hamburger's moment theorem, and
   Gaussian mollification, together with smooth moment closures $\mathcal{C} : \mathcal{R} \to
   \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2407_05894.schurComplement`,
  `Papers.arxiv_2407_05894.isUnit_fromBlocks_of_schurComplement`,
  `Papers.arxiv_2407_05894.fromBlocks_inv_eq_shear_mul`,
  `Papers.arxiv_2407_05894.det_fromBlocks_eq_det_mul_det_schurComplement`,
  `Papers.arxiv_2407_05894.dotProduct_fromBlocks_inv_mulVec`,
  `Papers.arxiv_2407_05894.borderedFinMatrix`,
  `Papers.arxiv_2407_05894.det_borderedFinMatrix_eq`,
  `Papers.arxiv_2407_05894.dotProduct_borderedFinMatrix_inv_mulVec`,
  `Papers.arxiv_2407_05894.posDef_fromBlocks_iff`,
  `Papers.arxiv_2407_05894.posDef_borderedFinMatrix_iff`: Schur-complement algebra and block
  positivity.
* `Papers.arxiv_2407_05894.IsDistributionDensity`,
  `Papers.arxiv_2407_05894.distributionMoment`,
  `Papers.arxiv_2407_05894.gramianSubmatrix`,
  `Papers.arxiv_2407_05894.gramianMatrix`,
  `Papers.arxiv_2407_05894.realizableMoments`,
  `Papers.arxiv_2407_05894.posDef_gramianSubmatrix_of_mem_realizableMoments`,
  `Papers.arxiv_2407_05894.posDef_gramianMatrix_of_mem_realizableMoments`,
  `Papers.arxiv_2407_05894.mem_realizableMoments_iff_posDef_gramianMatrix`,
  `Papers.arxiv_2407_05894.isOpen_realizableMoments`,
  `Papers.arxiv_2407_05894.IsMomentClosure`: realizable moment cone and smooth closures.

## Source correspondence

* Appendix A (`\label{sec:Schur}`, `\label{eq:schur}`, `\label{eq:schurinv}`,
  `\label{eq:schurdet}`, `\label{eq:schurbilinear}`): `schurComplement`,
  `isUnit_fromBlocks_of_schurComplement`, `fromBlocks_inv_eq_shear_mul`,
  `det_fromBlocks_eq_det_mul_det_schurComplement`, `dotProduct_fromBlocks_inv_mulVec`,
  `dotProduct_fromBlocks_inv_mulVec_of_isSymm`, `borderedFinMatrix`,
  `det_borderedFinMatrix_eq`, `dotProduct_borderedFinMatrix_inv_mulVec`, `posDef_fromBlocks_iff`,
  `posDef_borderedFinMatrix_iff`.
* Section 2 (`\label{sec:momclosure}`, `\label{eq:closure}`) and Section 4 Definition 4.1
  (`\label{eq:gram-matrix}`): `IsDistributionDensity`, `distributionMoment`, `gramianSubmatrix`,
  `gramianMatrix`, `realizableMoments`, `posDef_gramianSubmatrix_of_mem_realizableMoments`,
  `mem_realizableMoments_iff_posDef_gramianMatrix`, `isOpen_realizableMoments`, `IsMomentClosure`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set Filter
open scoped Matrix Topology NNReal ENNReal

namespace Papers.arxiv_2407_05894

/-! ### Part 1: Appendix A — Schur Complement and Partitioned Matrix Positivity -/

section SchurComplement

/-- The Schur complement $S = D - C^{\mathsf{T}} A^{-1} B \in \mathbb{R}^{l \times l}$ of the
block-structured matrix $\begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix}$ with respect
to $A \in \mathbb{R}^{k \times k}$. -/
noncomputable def schurComplement {k l : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (B C : Matrix k l ℝ) (D : Matrix l l ℝ) : Matrix l l ℝ :=
  Matrix.genSchurComplement₁₁ B Cᵀ D A⁻¹

/-- Definitional unfolding of `schurComplement`. -/
theorem schurComplement_def {k l : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (B C : Matrix k l ℝ) (D : Matrix l l ℝ) :
    schurComplement A B C D = D - Cᵀ * A⁻¹ * B := by rfl

/-- Entrywise formula for `schurComplement`. -/
@[simp, grind =]
theorem schurComplement_apply {k l : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) (B C : Matrix k l ℝ) (D : Matrix l l ℝ) (i j : l) :
    schurComplement A B C D i j = D i j - (Cᵀ * A⁻¹ * B) i j := by rfl

/-- LDU block-shear factorization of $\begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix}$
around $\mathrm{diag}(A, S)$ when $A$ is invertible. -/
theorem fromBlocks_eq_shear_mul {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] {A : Matrix k k ℝ} (B C : Matrix k l ℝ) (D : Matrix l l ℝ) (hA : IsUnit A) :
    Matrix.fromBlocks A B Cᵀ D =
      Matrix.fromBlocks 1 0 (Cᵀ * A⁻¹) 1 *
        Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
        Matrix.fromBlocks 1 (A⁻¹ * B) 0 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : (Cᵀ * A⁻¹) * A = Cᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one]
  have h2 : A * A⁻¹ * B = B := by
    rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
  exact Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ D h1 h2

/-- If $A$ and its Schur complement $S = D - C^{\mathsf{T}} A^{-1} B$ are invertible, then the
partitioned matrix $\begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix}$ is invertible. -/
theorem isUnit_fromBlocks_of_schurComplement {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {A : Matrix k k ℝ} {B C : Matrix k l ℝ} {D : Matrix l l ℝ}
    (hA : IsUnit A) (hS : IsUnit (schurComplement A B C D)) :
    IsUnit (Matrix.fromBlocks A B Cᵀ D) := by
  rw [fromBlocks_eq_shear_mul B C D hA]
  refine ((IsUnit.mul ?_ ?_).mul ?_)
  · exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  · exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hA, hS⟩
  · exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

/-- **Schur-complement block inverse factorization**: when $A$ and
$S = D - C^{\mathsf{T}} A^{-1} B$ are invertible, the inverse of
$\begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix}$ factors as a product of unitriangular
shears around $\mathrm{diag}(A^{-1}, S^{-1})$. -/
theorem fromBlocks_inv_eq_shear_mul {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {A : Matrix k k ℝ} {B C : Matrix k l ℝ} {D : Matrix l l ℝ}
    (hA : IsUnit A) (hS : IsUnit (schurComplement A B C D)) :
    (Matrix.fromBlocks A B Cᵀ D)⁻¹ =
      Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 *
        Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹ *
        Matrix.fromBlocks 1 0 (-(Cᵀ * A⁻¹)) 1 := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetS : IsUnit (schurComplement A B C D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  let R := Matrix.fromBlocks (1 : Matrix k k ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix l l ℝ) *
    Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹ *
    Matrix.fromBlocks (1 : Matrix k k ℝ) 0 (-(Cᵀ * A⁻¹)) (1 : Matrix l l ℝ)
  have hmul : Matrix.fromBlocks A B Cᵀ D * R = 1 := by
    dsimp only [R]
    rw [fromBlocks_eq_shear_mul B C D hA]
    have hU : Matrix.fromBlocks (1 : Matrix k k ℝ) (A⁻¹ * B) 0 (1 : Matrix l l ℝ) *
        Matrix.fromBlocks (1 : Matrix k k ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix l l ℝ) = 1 := by
      simp [Matrix.fromBlocks_multiply]
    have hD : Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
        Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹ = 1 := by
      simp [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv A hdetA,
        Matrix.mul_nonsing_inv _ hdetS]
    have hL : Matrix.fromBlocks (1 : Matrix k k ℝ) 0 (Cᵀ * A⁻¹) (1 : Matrix l l ℝ) *
        Matrix.fromBlocks (1 : Matrix k k ℝ) 0 (-(Cᵀ * A⁻¹)) (1 : Matrix l l ℝ) = 1 := by
      simp [Matrix.fromBlocks_multiply]
    calc (Matrix.fromBlocks 1 0 (Cᵀ * A⁻¹) 1 *
            Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
            Matrix.fromBlocks 1 (A⁻¹ * B) 0 1) *
          (Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 *
            Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹ *
            Matrix.fromBlocks 1 0 (-(Cᵀ * A⁻¹)) 1)
        = Matrix.fromBlocks 1 0 (Cᵀ * A⁻¹) 1 *
            (Matrix.fromBlocks A 0 0 (schurComplement A B C D) *
              ((Matrix.fromBlocks 1 (A⁻¹ * B) 0 1 * Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1) *
                Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹)) *
            Matrix.fromBlocks 1 0 (-(Cᵀ * A⁻¹)) 1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.one_mul, hD, Matrix.mul_one, hL]
  exact Matrix.inv_eq_right_inv hmul

/-- **Schur determinant identity**: for invertible $A$,
$\det \begin{pmatrix} A & B \\ C^{\mathsf{T}} & D \end{pmatrix} =
\det A \cdot \det(D - C^{\mathsf{T}} A^{-1} B)$. -/
theorem det_fromBlocks_eq_det_mul_det_schurComplement {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {A : Matrix k k ℝ} (B C : Matrix k l ℝ) (D : Matrix l l ℝ)
    (hA : IsUnit A) :
    (Matrix.fromBlocks A B Cᵀ D).det = A.det * (schurComplement A B C D).det := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : (Cᵀ * A⁻¹) * A = Cᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdetA, Matrix.mul_one]
  exact Matrix.det_fromBlocks_of_mul_eq_left B D h1

private lemma dotProduct_sumElim {k l : Type*} [Fintype k] [Fintype l]
    (u₁ u₂ : k → ℝ) (v₁ v₂ : l → ℝ) :
    dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  simp [dotProduct]

/-- **Bilinear form of the partitioned inverse**: for invertible $A$ and
$S = D - C^{\mathsf{T}} A^{-1} B$,
$(v_k, v_l)^{\mathsf{T}} M^{-1} (w_k, w_l) = v_k^{\mathsf{T}} A^{-1} w_k +
(v_l - B^{\mathsf{T}} A^{-\mathsf{T}} v_k)^{\mathsf{T}} S^{-1} (w_l - C^{\mathsf{T}} A^{-1} w_k)$,
noting $(v_k^{\mathsf{T}} A^{-1} B)^{\mathsf{T}} = B^{\mathsf{T}} (A^{\mathsf{T}})^{-1} v_k$. -/
theorem dotProduct_fromBlocks_inv_mulVec {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {A : Matrix k k ℝ} {B C : Matrix k l ℝ} {D : Matrix l l ℝ}
    (hA : IsUnit A) (hS : IsUnit (schurComplement A B C D)) (vk wk : k → ℝ) (vl wl : l → ℝ) :
    dotProduct (Sum.elim vk vl) ((Matrix.fromBlocks A B Cᵀ D)⁻¹ *ᵥ Sum.elim wk wl) =
      dotProduct vk (A⁻¹ *ᵥ wk) +
        dotProduct (vl - Bᵀ *ᵥ (Aᵀ⁻¹ *ᵥ vk))
          ((schurComplement A B C D)⁻¹ *ᵥ (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk))) := by
  rw [fromBlocks_inv_eq_shear_mul hA hS]
  have hR : Matrix.fromBlocks (1 : Matrix k k ℝ) 0 (-(Cᵀ * A⁻¹)) (1 : Matrix l l ℝ) *ᵥ
      Sum.elim wk wl = Sum.elim wk (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk)) := by
    simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg,
      add_comm]
  have hD : Matrix.fromBlocks A⁻¹ 0 0 (schurComplement A B C D)⁻¹ *ᵥ
      Sum.elim wk (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk)) =
      Sum.elim (A⁻¹ *ᵥ wk) ((schurComplement A B C D)⁻¹ *ᵥ (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk))) := by
    simp [Matrix.fromBlocks_mulVec]
  set yk := A⁻¹ *ᵥ wk
  set yl := (schurComplement A B C D)⁻¹ *ᵥ (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk))
  have hL : Matrix.fromBlocks (1 : Matrix k k ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix l l ℝ) *ᵥ
      Sum.elim yk yl = Sum.elim (yk - A⁻¹ *ᵥ (B *ᵥ yl)) yl := by
    simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR, hD, hL, dotProduct_sumElim,
    dotProduct_sub, sub_dotProduct]
  have htrans : dotProduct vk (A⁻¹ *ᵥ (B *ᵥ yl)) = dotProduct (Bᵀ *ᵥ (Aᵀ⁻¹ *ᵥ vk)) yl := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv]
  rw [htrans]
  ring

/-- Symmetric-pivot specialization of `dotProduct_fromBlocks_inv_mulVec`: when $A$ is symmetric,
$A^{-\mathsf{T}} = A^{-1}$. -/
theorem dotProduct_fromBlocks_inv_mulVec_of_isSymm {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {A : Matrix k k ℝ} {B C : Matrix k l ℝ} {D : Matrix l l ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A) (hS : IsUnit (schurComplement A B C D))
    (vk wk : k → ℝ) (vl wl : l → ℝ) :
    dotProduct (Sum.elim vk vl) ((Matrix.fromBlocks A B Cᵀ D)⁻¹ *ᵥ Sum.elim wk wl) =
      dotProduct vk (A⁻¹ *ᵥ wk) +
        dotProduct (vl - Bᵀ *ᵥ (A⁻¹ *ᵥ vk))
          ((schurComplement A B C D)⁻¹ *ᵥ (wl - Cᵀ *ᵥ (A⁻¹ *ᵥ wk))) := by
  rw [dotProduct_fromBlocks_inv_mulVec hA hS, hAsymm.eq]

/-- Bordered $(n+1) \times (n+1)$ real matrix built from $A \in \mathbb{R}^{n \times n}$, column
$b \in \mathbb{R}^n$, row $c^{\mathsf{T}}$ ($c \in \mathbb{R}^n$), and corner scalar
$d \in \mathbb{R}$. -/
def borderedFinMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (d : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
      (Matrix.replicateCol (Fin 1) c)ᵀ (Matrix.of fun _ _ : Fin 1 ↦ d))

/-- Entrywise characterization of `borderedFinMatrix` on `Fin.castSucc` and `Fin.last`. -/
@[simp, grind =]
theorem borderedFinMatrix_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (d : ℝ) (i j : Fin n) :
    borderedFinMatrix A b c d i.castSucc j.castSucc = A i j := by
  have hi : finSumFinEquiv.symm i.castSucc = Sum.inl i := by
    apply finSumFinEquiv.injective; simp
  have hj : finSumFinEquiv.symm j.castSucc = Sum.inl j := by
    apply finSumFinEquiv.injective; simp
  simp [borderedFinMatrix, hi, hj]

/-- Right border entry of `borderedFinMatrix`. -/
@[simp, grind =]
theorem borderedFinMatrix_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    borderedFinMatrix A b c d i.castSucc (Fin.last n) = b i := by
  have hi : finSumFinEquiv.symm i.castSucc = Sum.inl i := by
    apply finSumFinEquiv.injective; simp
  have hj : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
    apply finSumFinEquiv.injective; simp
  simp [borderedFinMatrix, hi, hj]

/-- Bottom border entry of `borderedFinMatrix`. -/
@[simp, grind =]
theorem borderedFinMatrix_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (d : ℝ) (j : Fin n) :
    borderedFinMatrix A b c d (Fin.last n) j.castSucc = c j := by
  have hi : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
    apply finSumFinEquiv.injective; simp
  have hj : finSumFinEquiv.symm j.castSucc = Sum.inl j := by
    apply finSumFinEquiv.injective; simp
  rw [borderedFinMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj]
  rfl

/-- Bottom-right corner entry of `borderedFinMatrix`. -/
@[simp, grind =]
theorem borderedFinMatrix_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (d : ℝ) :
    borderedFinMatrix A b c d (Fin.last n) (Fin.last n) = d := by
  have hi : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
    apply finSumFinEquiv.injective; simp
  rw [borderedFinMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, hi]
  rfl

private lemma schurComplement_col_fin1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ) (d : ℝ) :
    schurComplement A (Matrix.replicateCol (Fin 1) b) (Matrix.replicateCol (Fin 1) c)
      (Matrix.of fun _ _ : Fin 1 ↦ d) =
      Matrix.of fun _ _ : Fin 1 ↦ d - dotProduct c (A⁻¹ *ᵥ b) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [schurComplement_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.replicateCol_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Scalar Schur determinant identity on `Fin (n + 1)`: when $A$ is invertible,
$\det(M) = \det(A) \cdot (d - c^{\mathsf{T}} A^{-1} b)$. -/
theorem det_borderedFinMatrix_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (b c : Fin n → ℝ) (d : ℝ) (hA : IsUnit A) :
    (borderedFinMatrix A b c d).det = A.det * (d - dotProduct c (A⁻¹ *ᵥ b)) := by
  rw [borderedFinMatrix, Matrix.det_reindex_self,
    det_fromBlocks_eq_det_mul_det_schurComplement _ _ _ hA, schurComplement_col_fin1,
    Matrix.det_fin_one, Matrix.of_apply]

/-- Scalar Schur bilinear reduction on `Fin (n + 1)` for `Fin.snoc` vectors. -/
theorem dotProduct_borderedFinMatrix_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} {d : ℝ} (hA : IsUnit A) (hS : d - dotProduct c (A⁻¹ *ᵥ b) ≠ 0)
    (vk wk : Fin n → ℝ) (vl wl : ℝ) :
    dotProduct (Fin.snoc vk vl) ((borderedFinMatrix A b c d)⁻¹ *ᵥ Fin.snoc wk wl) =
      dotProduct vk (A⁻¹ *ᵥ wk) +
        (vl - dotProduct b (Aᵀ⁻¹ *ᵥ vk)) * (wl - dotProduct c (A⁻¹ *ᵥ wk)) /
          (d - dotProduct c (A⁻¹ *ᵥ b)) := by
  let s := d - dotProduct c (A⁻¹ *ᵥ b)
  let S1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s
  have hS_eq : schurComplement A (Matrix.replicateCol (Fin 1) b) (Matrix.replicateCol (Fin 1) c)
      (Matrix.of fun _ _ : Fin 1 ↦ d) = S1 := schurComplement_col_fin1 A b c d
  have hS_unit : IsUnit (schurComplement A (Matrix.replicateCol (Fin 1) b)
      (Matrix.replicateCol (Fin 1) c) (Matrix.of fun _ _ : Fin 1 ↦ d)) := by
    rw [hS_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr hS
  have hsnoc : ∀ (u : Fin n → ℝ) (x : ℝ),
      Fin.snoc (α := fun _ ↦ ℝ) u x ∘ finSumFinEquiv = Sum.elim u (fun _ : Fin 1 ↦ x) := by
    intro u x; ext (i | j)
    · exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) x u i
    · fin_cases j
      exact Fin.snoc_last (α := fun _ ↦ ℝ) x u
  have hre : dotProduct (Fin.snoc vk vl) ((borderedFinMatrix A b c d)⁻¹ *ᵥ Fin.snoc wk wl) =
      dotProduct (Sum.elim vk (fun _ : Fin 1 ↦ vl))
        ((Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
          (Matrix.replicateCol (Fin 1) c)ᵀ
          (Matrix.of fun _ _ : Fin 1 ↦ d))⁻¹ *ᵥ Sum.elim wk (fun _ : Fin 1 ↦ wl)) := by
    rw [borderedFinMatrix, Matrix.inv_reindex]
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 := congrFun (hsnoc vk vl) x
    simp only [Function.comp_apply] at h1
    rw [h1]
    congr 1
    rw [← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h2 := congrFun (hsnoc wk wl) y
    simp only [Function.comp_apply] at h2
    simp [h2]
  rw [hre, dotProduct_fromBlocks_inv_mulVec hA hS_unit]
  congr 1
  have hS1_inv : S1⁻¹ 0 0 = s⁻¹ := by
    have hmul : S1 0 0 * S1⁻¹ 0 0 = 1 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv S1
        (by rw [Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr hS)) 0) 0
      simpa [Matrix.mul_apply] using h
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hS_eq]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_replicateCol,
    Matrix.replicateRow_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.sub_apply, hS1_inv, div_eq_mul_inv, s]
  ring

/-- **Positive-definite Schur-complement block characterization**: a symmetric $2 \times 2$
partitioned real matrix $\begin{pmatrix} A & B \\ B^{\mathsf{T}} & D \end{pmatrix}$ is positive
definite if and only if $A$ and its Schur complement $D - B^{\mathsf{T}} A^{-1} B$ are both
positive definite. -/
theorem posDef_fromBlocks_iff {k l : Type*} [Fintype k] [DecidableEq k]
    [Finite l] (A : Matrix k k ℝ) (B : Matrix k l ℝ) (D : Matrix l l ℝ) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have _ : Fintype l := Fintype.ofFinite l
  let P : Matrix (k ⊕ l) (k ⊕ l) ℝ := Matrix.fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1
  have hP_unit : IsUnit P := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hcong_of : A.IsSymm → IsUnit A →
      P * Matrix.fromBlocks A B Bᵀ D * Pᵀ = Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) := by
    intro hA_symm hA
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have h1 : (Bᵀ * A⁻¹) * A = Bᵀ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdetA, Matrix.mul_one]
    have h2 : A * (A⁻¹ * B) = B := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
    have hPt : Pᵀ = Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 := by
      simp [P, Matrix.fromBlocks_transpose, Matrix.transpose_nonsing_inv, hA_symm.eq]
    rw [hPt]
    simp [P, Matrix.fromBlocks_multiply, h1, h2, sub_eq_add_neg, add_comm]
  constructor
  · intro hM
    have hA : A.PosDef := by
      have hsub := hM.submatrix (e := Sum.inl) Sum.inl_injective
      have heq : (Matrix.fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A := by ext; rfl
      rwa [heq] at hsub
    have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hcong := hcong_of hA_symm hA.isUnit
    have hdiag_pd : (Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B)).PosDef := by
      rw [← hcong, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hP_unit).mpr hM
    have hS : (D - Bᵀ * A⁻¹ * B).PosDef := by
      have hsub := hdiag_pd.submatrix (e := Sum.inr) Sum.inr_injective
      have heq : (Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B)).submatrix Sum.inr Sum.inr =
          D - Bᵀ * A⁻¹ * B := by ext; rfl
      rwa [heq] at hsub
    exact ⟨hA, hS⟩
  · rintro ⟨hA, hS⟩
    have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hS_symm : (D - Bᵀ * A⁻¹ * B).IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    have hcong := hcong_of hA_symm hA.isUnit
    have hdiag_pd : (Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]
        simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA_symm.eq, hS_symm.eq]
      · have hx_eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := Sum.elim_comp_inl_inr x
        rw [← hx_eq, Matrix.fromBlocks_mulVec]
        simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial, dotProduct_sumElim]
        change 0 < dotProduct (x ∘ Sum.inl) (A *ᵥ (x ∘ Sum.inl)) +
          dotProduct (x ∘ Sum.inr) ((D - Bᵀ * A⁻¹ * B) *ᵥ (x ∘ Sum.inr))
        by_cases hx1 : x ∘ Sum.inl = 0
        · have hx2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (by
            rw [← hx_eq, hx1, h2]; ext (_ | _) <;> rfl)
          have hpos2 : 0 < dotProduct (x ∘ Sum.inr) ((D - Bᵀ * A⁻¹ * B) *ᵥ (x ∘ Sum.inr)) := by
            simpa using hS.dotProduct_mulVec_pos hx2
          simp [hx1, hpos2]
        · have hpos1 : 0 < dotProduct (x ∘ Sum.inl) (A *ᵥ (x ∘ Sum.inl)) := by
            simpa using hA.dotProduct_mulVec_pos hx1
          have hnn2 : 0 ≤ dotProduct (x ∘ Sum.inr) ((D - Bᵀ * A⁻¹ * B) *ᵥ (x ∘ Sum.inr)) := by
            simpa using hS.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
          linarith
    rw [← Matrix.IsUnit.posDef_star_right_conjugate_iff hP_unit, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hcong]
    exact hdiag_pd

/-- Bordered $(n+1) \times (n+1)$ positive-definiteness criterion:
$\mathrm{borderedFinMatrix}(A, b, b, d)$ is positive definite if and only if $A$ is positive
definite and $b^{\mathsf{T}} A^{-1} b < d$. -/
theorem posDef_borderedFinMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (d : ℝ) :
    (borderedFinMatrix A b b d).PosDef ↔ A.PosDef ∧ dotProduct b (A⁻¹ *ᵥ b) < d := by
  have hsub : (borderedFinMatrix A b b d).PosDef ↔
      (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
        (Matrix.replicateCol (Fin 1) b)ᵀ
        (Matrix.of fun _ _ : Fin 1 ↦ d)).PosDef := by
    constructor
    · intro h
      have h' := h.submatrix (e := finSumFinEquiv) finSumFinEquiv.injective
      simpa [borderedFinMatrix] using h'
    · intro h
      exact h.submatrix (e := finSumFinEquiv.symm) finSumFinEquiv.symm.injective
  rw [hsub, posDef_fromBlocks_iff, ← schurComplement_def, schurComplement_col_fin1]
  refine and_congr_right fun _ ↦ ?_
  set s : ℝ := d - dotProduct b (A⁻¹ *ᵥ b)
  have hfin1 : (Matrix.of fun _ _ : Fin 1 ↦ s).PosDef ↔ 0 < s := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨_, hpos⟩
      have h1 := hpos (x := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
      simpa [dotProduct, Matrix.mulVec] using h1
    · intro hpos
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext i j; fin_cases i; fin_cases j; rfl
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
        simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, star_trivial, Matrix.of_apply]
        nlinarith [sq_pos_of_ne_zero hx0]
  rw [hfin1]
  exact sub_pos

end SchurComplement

/-! ### Part 2: Distributions, Gramian Matrices, Realizable Moments, and Smooth Closures -/

section Realizability

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a kinetic *distribution density* if it is Borel
measurable, pointwise nonnegative, has strictly positive mass $\int_{\mathbb{R}} f(c)\,dc > 0$,
and has integrable polynomial moments $c \mapsto c^k f(c)$ of every order $k \in \mathbb{N}$. -/
def IsDistributionDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ c, 0 ≤ f c) ∧ 0 < (∫ c, f c) ∧ ∀ k : ℕ, Integrable (fun c ↦ c ^ k * f c)

/-- Definitional unfolding of `IsDistributionDensity`. -/
theorem isDistributionDensity_def (f : ℝ → ℝ) :
    IsDistributionDensity f =
      (Measurable f ∧ (∀ c, 0 ≤ f c) ∧ 0 < (∫ c, f c) ∧
        ∀ k : ℕ, Integrable (fun c ↦ c ^ k * f c)) := by rfl

/-- Logical equivalence unfolding `IsDistributionDensity`. -/
@[simp, grind =]
theorem isDistributionDensity_iff {f : ℝ → ℝ} :
    IsDistributionDensity f ↔
      Measurable f ∧ (∀ c, 0 ≤ f c) ∧ 0 < (∫ c, f c) ∧
        ∀ k : ℕ, Integrable (fun c ↦ c ^ k * f c) := by rfl

/-- A distribution density is Borel measurable. -/
theorem IsDistributionDensity.measurable {f : ℝ → ℝ} (hf : IsDistributionDensity f) :
    Measurable f := by exact hf.1

/-- A distribution density is pointwise nonnegative. -/
theorem IsDistributionDensity.nonneg {f : ℝ → ℝ} (hf : IsDistributionDensity f) (c : ℝ) :
    0 ≤ f c := by exact hf.2.1 c

/-- A distribution density has strictly positive total integral. -/
theorem IsDistributionDensity.integral_pos {f : ℝ → ℝ} (hf : IsDistributionDensity f) :
    0 < ∫ c, f c := by exact hf.2.2.1

/-- Every monomial moment $c \mapsto c^k f(c)$ of a distribution density is integrable. -/
theorem IsDistributionDensity.integrable_pow_mul {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (k : ℕ) : Integrable (fun c ↦ c ^ k * f c) := by exact hf.2.2.2 k

/-- Every distribution density is integrable on $\mathbb{R}$. -/
theorem IsDistributionDensity.integrable {f : ℝ → ℝ} (hf : IsDistributionDensity f) :
    Integrable f := by simpa using hf.integrable_pow_mul 0

/-- Every polynomial times a distribution density is integrable on $\mathbb{R}$. -/
theorem IsDistributionDensity.integrable_eval_mul {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (p : ℝ[X]) : Integrable (fun c ↦ p.eval c * f c) := by
  have heq : (fun c ↦ p.eval c * f c) =
      fun c ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (c ^ i * f c) := by
    ext c; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ (hf.integrable_pow_mul i).const_mul (p.coeff i)

/-- The $k$-th velocity moment $u_k = \int_{\mathbb{R}} c^k f(c)\,dc$ of a distribution $f$. -/
noncomputable def distributionMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ c : ℝ, c ^ k * f c

/-- Definitional unfolding of `distributionMoment`. -/
theorem distributionMoment_def (f : ℝ → ℝ) (k : ℕ) :
    distributionMoment f k = ∫ c : ℝ, c ^ k * f c := by rfl

/-- The zeroth moment of $f$ is its total integral $\int_{\mathbb{R}} f(c)\,dc$. -/
@[simp, grind =]
theorem distributionMoment_zero (f : ℝ → ℝ) :
    distributionMoment f 0 = ∫ c : ℝ, f c := by
  simp [distributionMoment]

/-- Integral of $p(c) f(c)$ expressed as a linear combination of `distributionMoment f i`. -/
theorem IsDistributionDensity.integral_eval_mul {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (p : ℝ[X]) :
    (∫ c : ℝ, p.eval c * f c) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * distributionMoment f i := by
  have heq : (fun c ↦ p.eval c * f c) =
      fun c ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (c ^ i * f c) := by
    ext c; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ (hf.integrable_pow_mul i).const_mul (p.coeff i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, distributionMoment]

/-- The $m \times m$ Hankel/Gramian submatrix $(u_{i+j})_{0 \le i, j < m}$ formed from a moment
vector $u \in \mathbb{R}^{M+1}$ whenever $2m \le M + 2$. -/
def gramianSubmatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ) (hm : 2 * m ≤ M + 2) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦ u ⟨(i : ℕ) + (j : ℕ), by omega⟩

/-- Definitional unfolding of `gramianSubmatrix`. -/
theorem gramianSubmatrix_def {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ) (hm : 2 * m ≤ M + 2) :
    gramianSubmatrix u m hm =
      Matrix.of fun (i j : Fin m) ↦ u ⟨(i : ℕ) + (j : ℕ), by omega⟩ := by rfl

/-- Entrywise formula for `gramianSubmatrix`. -/
@[simp, grind =]
theorem gramianSubmatrix_apply {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ) (hm : 2 * m ≤ M + 2)
    (i j : Fin m) :
    gramianSubmatrix u m hm i j = u ⟨(i : ℕ) + (j : ℕ), by omega⟩ := by rfl

/-- Every `gramianSubmatrix` is symmetric. -/
theorem isSymm_gramianSubmatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ) (hm : 2 * m ≤ M + 2) :
    (gramianSubmatrix u m hm).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, Nat.add_comm]

/-- Every `gramianSubmatrix` is Hermitian. -/
theorem isHermitian_gramianSubmatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ) (hm : 2 * m ≤ M + 2) :
    (gramianSubmatrix u m hm).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_gramianSubmatrix u m hm)

/-- **Monomial-based Gramian matrix**
$G_n = (u_{i+j})_{0 \le i, j \le n} \in \mathbb{R}^{(n+1)\times(n+1)}$ of order
$n \in \mathbb{N}$ associated to $u \in \mathbb{R}^{M+1}$ for $2n \le M$. -/
def gramianMatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gramianSubmatrix u (n + 1) (by omega)

/-- Definitional unfolding of `gramianMatrix`. -/
theorem gramianMatrix_def {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    gramianMatrix u n hn = gramianSubmatrix u (n + 1) (by omega) := by rfl

/-- Entrywise formula for `gramianMatrix`. -/
@[simp, grind =]
theorem gramianMatrix_apply {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M)
    (i j : Fin (n + 1)) :
    gramianMatrix u n hn i j = u ⟨(i : ℕ) + (j : ℕ), by omega⟩ := by rfl

/-- Every `gramianMatrix` is symmetric. -/
theorem isSymm_gramianMatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    (gramianMatrix u n hn).IsSymm :=
  isSymm_gramianSubmatrix u (n + 1) (by omega)

/-- Every `gramianMatrix` is Hermitian. -/
theorem isHermitian_gramianMatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    (gramianMatrix u n hn).IsHermitian :=
  isHermitian_gramianSubmatrix u (n + 1) (by omega)

/-- The set $\mathcal{R} \subset \mathbb{R}^{M+1}$ of *realizable moment vectors* up to order
$M$, realized as the moments $u_k = \int_{\mathbb{R}} c^k f(c)\,dc$ of some distribution density
$f$. -/
def realizableMoments (M : ℕ) : Set (Fin (M + 1) → ℝ) :=
  {u | ∃ f : ℝ → ℝ, IsDistributionDensity f ∧ ∀ k : Fin (M + 1), distributionMoment f k = u k}

/-- Definitional unfolding of `realizableMoments`. -/
theorem realizableMoments_def (M : ℕ) :
    realizableMoments M =
      {u | ∃ f : ℝ → ℝ, IsDistributionDensity f ∧
        ∀ k : Fin (M + 1), distributionMoment f k = u k} := by rfl

/-- Membership characterization for `realizableMoments`. -/
@[simp, grind =]
theorem mem_realizableMoments_iff {M : ℕ} {u : Fin (M + 1) → ℝ} :
    u ∈ realizableMoments M ↔
      ∃ f : ℝ → ℝ, IsDistributionDensity f ∧ ∀ k : Fin (M + 1), distributionMoment f k = u k := by
  rfl

/-- Every `gramianSubmatrix` of a realizable moment vector $u \in \mathcal{R}$ is symmetric
positive definite. -/
theorem posDef_gramianSubmatrix_of_mem_realizableMoments {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (m : ℕ) (hm : 2 * m ≤ M + 2) :
    (gramianSubmatrix u m hm).PosDef := by
  rcases hu with ⟨f, hf, hmom⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_gramianSubmatrix u m hm)
    fun v hv ↦ ?_
  let q : ℝ[X] := ∑ i : Fin m, C (v i) * X ^ (i : ℕ)
  have hq_ne : q ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro h0
    have hcoeff : q.coeff (i : ℕ) = v i := by
      simp only [q, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        have hne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · simp
    exact hi (by simpa [h0] using hcoeff.symm)
  have hquad : dotProduct (star v) ((gramianSubmatrix u m hm) *ᵥ v) =
      ∫ c : ℝ, q.eval c ^ 2 * f c := by
    have hqeval : ∀ c : ℝ, q.eval c = ∑ i : Fin m, v i * c ^ (i : ℕ) := fun c ↦ by
      simp [q, Polynomial.eval_finsetSum]
    have hexp : ∀ c : ℝ, q.eval c ^ 2 * f c =
        ∑ i : Fin m, ∑ j : Fin m, v i * v j * (c ^ ((i : ℕ) + (j : ℕ)) * f c) := fun c ↦ by
      rw [hqeval, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    have heq_int : (∫ c : ℝ, q.eval c ^ 2 * f c) =
        ∑ i : Fin m, ∑ j : Fin m,
          v i * v j * distributionMoment f ((i : ℕ) + (j : ℕ)) := by
      have hfn : (fun c : ℝ ↦ q.eval c ^ 2 * f c) =
          fun c ↦ ∑ i : Fin m, ∑ j : Fin m, v i * v j * (c ^ ((i : ℕ) + (j : ℕ)) * f c) :=
        funext hexp
      rw [hfn, integral_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦
        integrable_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
          (hf.integrable_pow_mul ((i : ℕ) + (j : ℕ))).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
        (hf.integrable_pow_mul ((i : ℕ) + (j : ℕ))).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← distributionMoment_def]
    rw [heq_int]
    simp only [dotProduct, Matrix.mulVec, gramianSubmatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmom ⟨(i : ℕ) + (j : ℕ), by omega⟩]
    ring
  rw [hquad]
  have hint_sq : Integrable (fun c ↦ q.eval c ^ 2 * f c) := by
    have heq : (fun c ↦ q.eval c ^ 2 * f c) = fun c ↦ (q ^ 2).eval c * f c := by
      ext c; simp [Polynomial.eval_pow]
    rw [heq]
    exact hf.integrable_eval_mul (q ^ 2)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun c ↦ mul_nonneg (sq_nonneg _) (hf.nonneg c)) hint_sq]
  have hf_supp : 0 < volume (Function.support f) :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable).mp hf.integral_pos
  have hroots_null : volume {c : ℝ | q.eval c = 0} = 0 := by
    have hsub : {c : ℝ | q.eval c = 0} ⊆ (q.roots.toFinset : Set ℝ) := fun c hc ↦ by
      change q.eval c = 0 at hc
      simp [Polynomial.mem_roots hq_ne, Polynomial.IsRoot, hc]
    exact measure_mono_null hsub (q.roots.toFinset.measure_zero volume)
  have hdiff_sub : Function.support f \ {c : ℝ | q.eval c = 0} ⊆
      Function.support (fun c ↦ q.eval c ^ 2 * f c) := by
    rintro c ⟨hfc, hqc⟩
    simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, not_or] at hfc ⊢
    exact ⟨hqc, hfc⟩
  have hpos_diff : 0 < volume (Function.support f \ {c : ℝ | q.eval c = 0}) := by
    rwa [measure_sdiff_null hroots_null]
  exact hpos_diff.trans_le (measure_mono hdiff_sub)

/-- Every Gramian matrix $G_n$ ($2n \le M$) of a realizable moment vector $u \in \mathcal{R}$ is
symmetric positive definite, invertible, and has positive determinant. -/
theorem posDef_gramianMatrix_of_mem_realizableMoments {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (n : ℕ) (hn : 2 * n ≤ M) :
    (gramianMatrix u n hn).PosDef :=
  posDef_gramianSubmatrix_of_mem_realizableMoments hu (n + 1) (by omega)

/-- Every Gramian matrix $G_n$ ($2n \le M$) of a realizable moment vector $u \in \mathcal{R}$ is
invertible. -/
theorem isUnit_gramianMatrix_of_mem_realizableMoments {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (n : ℕ) (hn : 2 * n ≤ M) :
    IsUnit (gramianMatrix u n hn) :=
  (posDef_gramianMatrix_of_mem_realizableMoments hu n hn).isUnit

/-- Every Gramian matrix $G_n$ ($2n \le M$) of a realizable moment vector $u \in \mathcal{R}$ has
strictly positive determinant. -/
theorem det_gramianMatrix_pos_of_mem_realizableMoments {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (n : ℕ) (hn : 2 * n ≤ M) :
    0 < (gramianMatrix u n hn).det :=
  (posDef_gramianMatrix_of_mem_realizableMoments hu n hn).det_pos

/-- Openness of positive-definiteness along any continuous family of symmetric real matrices,
proved via compactness of the Euclidean unit sphere. -/
private lemma isOpen_posDef_preimage {X : Type*} [TopologicalSpace X] {n : ℕ}
    {G : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG_cont : Continuous G)
    (hG_symm : ∀ x, (G x).IsSymm) :
    IsOpen {x : X | (G x).PosDef} := by
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let Q : X × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun p ↦ dotProduct p.2.ofLp (G p.1 *ᵥ p.2.ofLp)
  have hQ_cont : Continuous Q := by
    simp only [Q, dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine ((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul ?_
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp
      (hG_cont.comp continuous_fst)))).mul ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  have hU_open : IsOpen {p : X × EuclideanSpace ℝ (Fin (n + 1)) | 0 < Q p} :=
    isOpen_lt continuous_const hQ_cont
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  have hsub : ({x₀} : Set X) ×ˢ S ⊆ {p | 0 < Q p} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < Q (x, y)
    have hxx₀ : x = x₀ := Set.mem_singleton_iff.mp hx
    rw [hxx₀]
    have hy_norm : ‖y‖ = 1 := by simpa [S] using hy
    have hy_ne : y.ofLp ≠ 0 := fun h0 ↦ by
      have hy0 : y = 0 := by ext i; exact congrFun h0 i
      norm_num [hy0] at hy_norm
    simpa [Q] using hx₀.dotProduct_mulVec_pos hy_ne
  obtain ⟨u, v, hu_open, _, hxu, hsv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS_comp hU_open hsub
  refine ⟨u, fun x hx ↦ ?_, hu_open, hxu (Set.mem_singleton x₀)⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hG_symm x)) fun z hz ↦ ?_
  let zE : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 z
  have hzE_ne : zE ≠ 0 := fun h0 ↦ hz (funext fun i ↦ congrArg (fun w ↦ w.ofLp i) h0)
  have hn_pos : 0 < ‖zE‖ := norm_pos_iff.mpr hzE_ne
  let y : EuclideanSpace ℝ (Fin (n + 1)) := ‖zE‖⁻¹ • zE
  have hyS : y ∈ S := by
    simp [S, y, norm_smul, inv_mul_cancel₀ hn_pos.ne']
  have hpos : 0 < Q (x, y) := huv ⟨hx, hsv hyS⟩
  have hscale : Q (x, y) = ‖zE‖⁻¹ ^ 2 * dotProduct z (G x *ᵥ z) := by
    have hy_lp : y.ofLp = ‖zE‖⁻¹ • z := rfl
    simp only [Q, hy_lp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hscale] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

/-- Standard Gaussian moments $m_r = \int_{\mathbb{R}} z^r \phi(z)\,dz$ of $\mathcal{N}(0, 1)$. -/
private noncomputable def stdGaussMom (r : ℕ) : ℝ :=
  ∫ z : ℝ, z ^ r * gaussianPDFReal 0 1 z

private lemma integrable_pow_mul_gaussianPDFReal_std (r : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ r * gaussianPDFReal 0 1 z) := by
  have hexp_pos : Integrable (fun z : ℝ ↦ Real.exp ((1 : ℝ) * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have hexp_neg : Integrable (fun z : ℝ ↦ Real.exp (-(1 : ℝ) * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  have hpow : Integrable (fun z : ℝ ↦ z ^ r) (gaussianReal 0 1) :=
    integrable_pow_of_integrable_exp_mul (X := id) one_ne_zero hexp_pos hexp_neg r
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hpow
  simpa [toReal_gaussianPDF, mul_comm] using hpow

private lemma integrable_abs_pow_mul_gaussianPDFReal_std (r : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ r * gaussianPDFReal 0 1 z) := by
  refine (integrable_pow_mul_gaussianPDFReal_std r).norm.congr (ae_of_all _ fun z ↦ ?_)
  change ‖z ^ r * gaussianPDFReal 0 1 z‖ = |z| ^ r * gaussianPDFReal 0 1 z
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]

private lemma stdGaussMom_zero : stdGaussMom 0 = 1 := by
  simp [stdGaussMom, integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- One-step positive-definite Hankel extension: any vector $s_0, \dots, s_{2m}$ whose Gramian
matrix $G_m$ is positive definite extends by two moments $s_{2m+1} = 0$ and
$s_{2m+2} = b^{\mathsf{T}} G_m^{-1} b + 1$ so that $G_{m+1}$ remains positive definite. -/
private noncomputable def extendEvenGramian {m : ℕ} (s : Fin (2 * m + 1) → ℝ) :
    Fin (2 * (m + 1) + 1) → ℝ :=
  let G := gramianMatrix s m le_rfl
  let b : Fin (m + 1) → ℝ := fun i ↦ if hi : (i : ℕ) < m then s ⟨m + 1 + i, by omega⟩ else 0
  fun k ↦
    if hk : (k : ℕ) < 2 * m + 1 then s ⟨k, hk⟩
    else if (k : ℕ) = 2 * m + 1 then 0
    else dotProduct b (G⁻¹ *ᵥ b) + 1

private lemma posDef_gramianMatrix_extendEvenGramian {m : ℕ} {s : Fin (2 * m + 1) → ℝ}
    (hs : (gramianMatrix s m le_rfl).PosDef) :
    (gramianMatrix (extendEvenGramian s) (m + 1) le_rfl).PosDef := by
  let G := gramianMatrix s m le_rfl
  let b : Fin (m + 1) → ℝ := fun i ↦ if hi : (i : ℕ) < m then s ⟨m + 1 + i, by omega⟩ else 0
  let d : ℝ := dotProduct b (G⁻¹ *ᵥ b) + 1
  have hext_lt : ∀ k : Fin (2 * (m + 1) + 1), (hk : (k : ℕ) < 2 * m + 1) →
      extendEvenGramian s k = s ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hext_eq : ∀ k : Fin (2 * (m + 1) + 1), (k : ℕ) = 2 * m + 1 →
      extendEvenGramian s k = 0 := fun k hk ↦ by
    change (if h : (k : ℕ) < 2 * m + 1 then s ⟨k, h⟩
      else if (k : ℕ) = 2 * m + 1 then 0 else dotProduct b (G⁻¹ *ᵥ b) + 1) = 0
    rw [dite_eq_right (by omega), ite_eq_left hk]
  have hext_gt : ∀ k : Fin (2 * (m + 1) + 1), (k : ℕ) = 2 * m + 2 →
      extendEvenGramian s k = d := fun k hk ↦ by
    change (if h : (k : ℕ) < 2 * m + 1 then s ⟨k, h⟩
      else if (k : ℕ) = 2 * m + 1 then 0 else dotProduct b (G⁻¹ *ᵥ b) + 1) = d
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hbord : gramianMatrix (extendEvenGramian s) (m + 1) le_rfl = borderedFinMatrix G b b d := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [borderedFinMatrix_last_last, gramianMatrix_apply]
      exact hext_gt _ (by simp; omega)
    · rw [borderedFinMatrix_last_castSucc, gramianMatrix_apply]
      by_cases hj : (j' : ℕ) < m
      · rw [hext_lt _ (by simp; omega)]
        simp [b, hj]
      · rw [hext_eq _ (by simp; omega)]
        simp [b, hj]
    · rw [borderedFinMatrix_castSucc_last, gramianMatrix_apply]
      by_cases hi : (i' : ℕ) < m
      · rw [hext_lt _ (by simp; omega)]
        simp only [b, hi, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
        congr 1; ext; simp; omega
      · rw [hext_eq _ (by simp; omega)]
        simp [b, hi]
    · rw [borderedFinMatrix_castSucc_castSucc, gramianMatrix_apply]
      rw [hext_lt _ (by simp; omega)]
      simp [G]
  rw [hbord, posDef_borderedFinMatrix_iff]
  exact ⟨hs, by dsimp only [d]; linarith⟩

/-- Iterated positive-definite Gramian tower starting from $s \in \mathbb{R}^{2m+1}$. -/
private noncomputable def gramianTower {m : ℕ} (s : Fin (2 * m + 1) → ℝ) :
    ∀ t : ℕ, Fin (2 * (m + t) + 1) → ℝ
  | 0 => s
  | t + 1 =>
      have hcast : 2 * (m + t + 1) + 1 = 2 * (m + (t + 1)) + 1 := by omega
      extendEvenGramian (gramianTower s t) ∘ Fin.cast hcast.symm

private lemma posDef_gramianTower {m : ℕ} {s : Fin (2 * m + 1) → ℝ}
    (hs : (gramianMatrix s m le_rfl).PosDef) :
    ∀ t : ℕ, (gramianMatrix (gramianTower s t) (m + t) le_rfl).PosDef
  | 0 => hs
  | t + 1 => by
      have ih := posDef_gramianTower hs t
      have hstep := posDef_gramianMatrix_extendEvenGramian ih
      have heq : gramianMatrix (gramianTower s (t + 1)) (m + (t + 1)) le_rfl =
          (gramianMatrix (extendEvenGramian (gramianTower s t)) (m + t + 1) le_rfl).submatrix
            (Fin.cast (by omega)) (Fin.cast (by omega)) := by
        ext i j; rfl
      rw [heq]
      exact hstep.submatrix (Fin.cast_injective _)

private lemma gramianTower_succ_prefix {m : ℕ} (s : Fin (2 * m + 1) → ℝ) (t k : ℕ)
    (hk : k < 2 * (m + t) + 1) :
    gramianTower s (t + 1) ⟨k, by omega⟩ = gramianTower s t ⟨k, hk⟩ := by
  simp only [gramianTower, Function.comp_apply]
  exact dite_eq_left hk

private lemma gramianTower_prefix_le {m : ℕ} (s : Fin (2 * m + 1) → ℝ) :
    ∀ {t₁ t₂ : ℕ} (_ : t₁ ≤ t₂) (k : ℕ) (hk : k < 2 * (m + t₁) + 1),
      gramianTower s t₂ ⟨k, by omega⟩ = gramianTower s t₁ ⟨k, hk⟩ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => intro k hk; rfl
  | @step b h₁ ih =>
    intro k hk
    have hk_b : k < 2 * (m + b) + 1 := by
      have : t₁ ≤ b := h₁
      omega
    have hrec := ih k hk
    have hsucc := gramianTower_succ_prefix s b k hk_b
    exact hsucc.trans hrec

/-- Infinite Hankel-positive-definite moment sequence extending $s \in \mathbb{R}^{2m+1}$. -/
private noncomputable def extendedHamburgerSeq {m : ℕ} (s : Fin (2 * m + 1) → ℝ) (k : ℕ) : ℝ :=
  gramianTower s k ⟨k, by omega⟩

private lemma extendedHamburgerSeq_eq_tower {m : ℕ} (s : Fin (2 * m + 1) → ℝ) (t k : ℕ)
    (hk : k < 2 * (m + t) + 1) :
    extendedHamburgerSeq s k = gramianTower s t ⟨k, hk⟩ := by
  by_cases hkt : k ≤ t
  · exact (gramianTower_prefix_le s hkt k (by omega)).symm
  · exact gramianTower_prefix_le s (by omega : t ≤ k) k hk

private lemma extendedHamburgerSeq_prefix {m : ℕ} (s : Fin (2 * m + 1) → ℝ)
    (k : Fin (2 * m + 1)) :
    extendedHamburgerSeq s k = s k :=
  extendedHamburgerSeq_eq_tower s 0 k k.isLt

private lemma isHankelPosSemidef_extendedHamburgerSeq {m : ℕ} {s : Fin (2 * m + 1) → ℝ}
    (hs : (gramianMatrix s m le_rfl).PosDef) :
    MeasureTheory.IsHankelPosSemidef (extendedHamburgerSeq s) := by
  rw [MeasureTheory.isHankelPosSemidef_iff_posSemidef_hankelMatrix]
  intro N
  let e : Fin N → Fin (m + N + 1) := fun i ↦ ⟨i, by omega⟩
  have heq : MeasureTheory.hankelMatrix (extendedHamburgerSeq s) N =
      (gramianMatrix (gramianTower s N) (m + N) le_rfl).submatrix e e := by
    ext i j
    simp only [MeasureTheory.hankelMatrix_apply, Matrix.submatrix_apply, gramianMatrix_apply, e]
    exact extendedHamburgerSeq_eq_tower s N ((i : ℕ) + (j : ℕ)) (by omega)
  rw [heq]
  exact (posDef_gramianTower hs N).posSemidef.submatrix e

/-- Inverse of the lower-triangular unipotent Gaussian-convolution moment map, defined recursively
on moment order $k \in \mathbb{N}$ for scale $\sigma \in \mathbb{R}$. -/
private noncomputable def gaussDeconvSeq (w : ℕ → ℝ) (σ : ℝ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    w k - ∑ j : Fin k,
      (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * rec j j.isLt

private lemma gaussDeconvSeq_apply (w : ℕ → ℝ) (σ : ℝ) (k : ℕ) :
    gaussDeconvSeq w σ k =
      w k - ∑ j ∈ Finset.range k,
        (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * gaussDeconvSeq w σ j := by
  have heq : gaussDeconvSeq w σ k =
      w k - ∑ j : Fin k,
        (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * gaussDeconvSeq w σ j := by
    conv_lhs => rw [gaussDeconvSeq, WellFounded.fix_eq]
    rfl
  rw [heq]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]

private lemma continuous_gaussDeconvSeq (w : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (fun σ : ℝ ↦ gaussDeconvSeq w σ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hfun : (fun σ : ℝ ↦ gaussDeconvSeq w σ k) =
        fun σ ↦ w k - ∑ j ∈ Finset.range k,
          (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * gaussDeconvSeq w σ j :=
      funext fun σ ↦ gaussDeconvSeq_apply w σ k
    rw [hfun]
    refine continuous_const.sub (continuous_finsetSum _ fun j hj ↦ ?_)
    exact ((continuous_const.mul (continuous_pow (k - j))).mul continuous_const).mul
      (ih j (Finset.mem_range.mp hj))

private lemma gaussDeconvSeq_zero_sigma (w : ℕ → ℝ) (k : ℕ) :
    gaussDeconvSeq w 0 k = w k := by
  rw [gaussDeconvSeq_apply]
  have h0 : ∑ j ∈ Finset.range k,
      (k.choose j : ℝ) * (0 : ℝ) ^ (k - j) * stdGaussMom (k - j) * gaussDeconvSeq w 0 j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hkj : k - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hkj]
  rw [h0, sub_zero]

private lemma gaussConv_gaussDeconvSeq (w : ℕ → ℝ) (σ : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * gaussDeconvSeq w σ j) = w k := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
    stdGaussMom_zero, one_mul, one_mul, gaussDeconvSeq_apply]
  ring

/-- Gaussian mollification of a finite Borel measure $\mu$ at scale $\sigma > 0$ yields a
strictly positive `IsDistributionDensity` whose moments are the binomial Gaussian convolution of
the moments of $\mu$. -/
private lemma isDistributionDensity_gaussMollify {μ : Measure ℝ} {seq : ℕ → ℝ}
    (hμ : MeasureTheory.RepresentsHamburgerMoment μ seq) (hs0 : 0 < seq 0)
    {σ : ℝ} (hσ : 0 < σ) :
    let f : ℝ → ℝ := fun c ↦ ∫ y : ℝ, σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ) ∂μ
    IsDistributionDensity f ∧
      ∀ k : ℕ, distributionMoment f k =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * seq j := by
  have _ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  intro f
  have hker_meas : Measurable (fun p : ℝ × ℝ ↦ σ⁻¹ * gaussianPDFReal 0 1 ((p.1 - p.2) / σ)) := by
    refine measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp ?_)
    exact (measurable_fst.sub measurable_snd).div_const σ
  have hker_uncurry : StronglyMeasurable
      (Function.uncurry fun y c ↦ σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) :=
    (hker_meas.comp measurable_swap).stronglyMeasurable
  have hf_meas : Measurable f := hker_uncurry.integral_prod_left.measurable
  have hf_nonneg : ∀ c : ℝ, 0 ≤ f c := fun c ↦
    integral_nonneg fun y ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (gaussianPDFReal_nonneg 0 1 _)
  have hpow_z_int : ∀ (y : ℝ) (k : ℕ),
      Integrable (fun z : ℝ ↦ (σ * z + y) ^ k * gaussianPDFReal 0 1 z) := fun y k ↦ by
    have hexp : (fun z : ℝ ↦ (σ * z + y) ^ k * gaussianPDFReal 0 1 z) =
        fun z ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * σ ^ j * y ^ (k - j)) * (z ^ j * gaussianPDFReal 0 1 z) := by
      ext z
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_pow_mul_gaussianPDFReal_std j).const_mul _
  have hfiber_int : ∀ (y : ℝ) (k : ℕ),
      Integrable (fun c : ℝ ↦ c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))) := fun y k ↦ by
    have htr := ((hpow_z_int y k).comp_div hσ.ne').comp_sub_right y
    have hsame : (fun c : ℝ ↦ c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))) =
        fun c ↦ σ⁻¹ * ((σ * ((c - y) / σ) + y) ^ k * gaussianPDFReal 0 1 ((c - y) / σ)) := by
      ext c
      have hc : σ * ((c - y) / σ) + y = c := by field_simp [hσ.ne']; ring
      rw [hc]; ring
    rw [hsame]
    exact htr.const_mul σ⁻¹
  have hfiber_val : ∀ (y : ℝ) (k : ℕ),
      (∫ c : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * y ^ j := fun y k ↦ by
    have hsame : (fun c : ℝ ↦ c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))) =
        fun c ↦ σ⁻¹ * ((σ * ((c - y) / σ) + y) ^ k * gaussianPDFReal 0 1 ((c - y) / σ)) := by
      ext c
      have hc : σ * ((c - y) / σ) + y = c := by field_simp [hσ.ne']; ring
      rw [hc]; ring
    rw [hsame, integral_const_mul, integral_sub_right_eq_self (μ := volume)
      (fun w : ℝ ↦ (σ * (w / σ) + y) ^ k * gaussianPDFReal 0 1 (w / σ)) y]
    have hdiv := Measure.integral_comp_div
      (fun z : ℝ ↦ (σ * z + y) ^ k * gaussianPDFReal 0 1 z) σ
    rw [smul_eq_mul, abs_of_pos hσ] at hdiv
    rw [hdiv, inv_mul_cancel_left₀ hσ.ne']
    have hexp : (fun z : ℝ ↦ (σ * z + y) ^ k * gaussianPDFReal 0 1 z) =
        fun z ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * σ ^ j * y ^ (k - j)) * (z ^ j * gaussianPDFReal 0 1 z) := by
      ext z
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    rw [hexp, integral_finsetSum _ fun j _ ↦
      (integrable_pow_mul_gaussianPDFReal_std j).const_mul _]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1),
          ∫ z : ℝ, ((k.choose j : ℝ) * σ ^ j * y ^ (k - j)) * (z ^ j * gaussianPDFReal 0 1 z)) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * σ ^ j * stdGaussMom j * y ^ (k - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← stdGaussMom]; ring
    rw [hsum1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    rw [hsub, Nat.choose_symm hj_le, Nat.sub_sub_self hj_le]
  have hprod_int : ∀ k : ℕ,
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((p.1 - p.2) / σ)))
        (volume.prod μ) := fun k ↦ by
    have haesm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ p.1 ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((p.1 - p.2) / σ)))
        (volume.prod μ) := ((measurable_fst.pow_const k).mul hker_meas).aestronglyMeasurable
    rw [integrable_prod_iff' haesm]
    refine ⟨ae_of_all _ fun y ↦ hfiber_int y k, ?_⟩
    have hnorm_aemeas : AEStronglyMeasurable
        (fun y : ℝ ↦ ∫ c : ℝ, ‖c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))‖) μ :=
      haesm.prod_swap.norm.integral_prod_right'
    have hmaj_int : Integrable
        (fun y : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * σ ^ j *
            (∫ z : ℝ, |z| ^ j * gaussianPDFReal 0 1 z)) * |y| ^ (k - j)) μ := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hpow_norm : Integrable (fun y : ℝ ↦ |y| ^ (k - j)) μ := by
        refine (hμ.integrable_pow (k - j)).norm.congr (ae_of_all _ fun y ↦ ?_)
        change ‖y ^ (k - j)‖ = |y| ^ (k - j)
        rw [Real.norm_eq_abs, abs_pow]
      exact hpow_norm.const_mul _
    refine hmaj_int.mono' hnorm_aemeas (ae_of_all _ fun y ↦ ?_)
    have hnonneg_norm : 0 ≤ ∫ c : ℝ, ‖c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg_norm]
    have hchg : (∫ c : ℝ, ‖c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))‖) =
        ∫ z : ℝ, |σ * z + y| ^ k * gaussianPDFReal 0 1 z := by
      have hsame : (fun c : ℝ ↦ ‖c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))‖) =
          fun c ↦ σ⁻¹ * (|σ * ((c - y) / σ) + y| ^ k * gaussianPDFReal 0 1 ((c - y) / σ)) := by
        ext c
        have hc : σ * ((c - y) / σ) + y = c := by field_simp [hσ.ne']; ring
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) (gaussianPDFReal_nonneg 0 1 _)), hc]
        ring
      rw [hsame, integral_const_mul, integral_sub_right_eq_self (μ := volume)
        (fun w : ℝ ↦ |σ * (w / σ) + y| ^ k * gaussianPDFReal 0 1 (w / σ)) y]
      have hdiv := Measure.integral_comp_div
        (fun z : ℝ ↦ |σ * z + y| ^ k * gaussianPDFReal 0 1 z) σ
      rw [smul_eq_mul, abs_of_pos hσ] at hdiv
      rw [hdiv, inv_mul_cancel_left₀ hσ.ne']
    rw [hchg]
    have hlhs_int : Integrable (fun z : ℝ ↦ |σ * z + y| ^ k * gaussianPDFReal 0 1 z) := by
      have hsame : (fun z : ℝ ↦ |σ * z + y| ^ k * gaussianPDFReal 0 1 z) =
          fun z ↦ σ * ‖(σ * z + y) ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((σ * z + y - y) / σ))‖ := by
        ext z
        have hz : (σ * z + y - y) / σ = z := by field_simp [hσ.ne']; ring
        rw [hz, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) (gaussianPDFReal_nonneg 0 1 z))]
        field_simp [hσ.ne']
      rw [hsame]
      have h1 := ((hfiber_int y k).norm.comp_add_right y).comp_mul_left' hσ.ne'
      have h2 := h1.const_mul σ
      simpa [Function.comp_def, add_comm y] using h2
    have hrhs_int : Integrable (fun z : ℝ ↦
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * σ ^ j * |y| ^ (k - j)) *
            (|z| ^ j * gaussianPDFReal 0 1 z)) :=
      integrable_finsetSum _ fun j _ ↦
        (integrable_abs_pow_mul_gaussianPDFReal_std j).const_mul _
    calc ∫ z : ℝ, |σ * z + y| ^ k * gaussianPDFReal 0 1 z
      _ ≤ ∫ z : ℝ, ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * σ ^ j * |y| ^ (k - j)) *
              (|z| ^ j * gaussianPDFReal 0 1 z) := by
          refine integral_mono hlhs_int hrhs_int fun z ↦ ?_
          have htri : |σ * z + y| ^ k ≤ (σ * |z| + |y|) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((abs_add_le (σ * z) y).trans (by rw [abs_mul, abs_of_pos hσ])) k
          have hexp : (σ * |z| + |y|) ^ k * gaussianPDFReal 0 1 z =
              ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℝ) * σ ^ j * |y| ^ (k - j)) *
                  (|z| ^ j * gaussianPDFReal 0 1 z) := by
            rw [add_pow, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
          exact (mul_le_mul_of_nonneg_right htri (gaussianPDFReal_nonneg 0 1 z)).trans_eq hexp
      _ = ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * σ ^ j *
              (∫ z : ℝ, |z| ^ j * gaussianPDFReal 0 1 z)) * |y| ^ (k - j) := by
          rw [integral_finsetSum _ fun j _ ↦
            (integrable_abs_pow_mul_gaussianPDFReal_std j).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have hmom_all : ∀ k : ℕ, Integrable (fun c : ℝ ↦ c ^ k * f c) ∧
      distributionMoment f k =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * seq j := by
    intro k
    have hint_c : Integrable (fun c : ℝ ↦ c ^ k * f c) := by
      have heq : (fun c : ℝ ↦ c ^ k * f c) =
          fun c ↦ ∫ y : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂μ := by
        ext c; simp [f, integral_const_mul]
      rw [heq]
      exact (hprod_int k).integral_prod_left
    refine ⟨hint_c, ?_⟩
    have hswap :
        (∫ c : ℝ, ∫ y : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂μ ∂volume) =
        ∫ y : ℝ, ∫ c : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂volume ∂μ :=
      integral_integral_swap (f := fun c y : ℝ ↦
        c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ))) (hprod_int k)
    calc distributionMoment f k
      _ = ∫ c : ℝ, ∫ y : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂μ ∂volume := by
          simp [distributionMoment, f, integral_const_mul]
      _ = ∫ y : ℝ, ∫ c : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂volume ∂μ := hswap
      _ = ∫ y : ℝ, ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j)) * y ^ j ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          change (∫ c : ℝ, c ^ k * (σ⁻¹ * gaussianPDFReal 0 1 ((c - y) / σ)) ∂volume) = _
          rw [hfiber_val y k]
      _ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * σ ^ (k - j) * stdGaussMom (k - j) * seq j := by
          rw [integral_finsetSum _ fun j _ ↦ (hμ.integrable_pow j).const_mul _]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, hμ.integral_pow_eq j]
  have hf_pos_int : 0 < ∫ c : ℝ, f c := by
    have h0 := (hmom_all 0).2
    rw [distributionMoment_zero] at h0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      tsub_zero, pow_zero, stdGaussMom_zero, one_mul] at h0
    exact h0.symm ▸ hs0
  exact ⟨⟨hf_meas, hf_nonneg, hf_pos_int, fun k ↦ (hmom_all k).1⟩, fun k ↦ (hmom_all k).2⟩

/-- Realizability characterization in the even case $M = 2m$:
$w \in \mathcal{R} \subset \mathbb{R}^{2m+1}$ iff $G_m(w)$ is positive definite. -/
private theorem mem_realizableMoments_even_iff {m : ℕ} (w : Fin (2 * m + 1) → ℝ) :
    w ∈ realizableMoments (2 * m) ↔ (gramianMatrix w m le_rfl).PosDef := by
  refine ⟨fun hw ↦ posDef_gramianMatrix_of_mem_realizableMoments hw m le_rfl, fun hw ↦ ?_⟩
  let wext : ℕ → ℝ := fun k ↦ if hk : k < 2 * m + 1 then w ⟨k, hk⟩ else 0
  let G_of_sigma : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun σ ↦ gramianMatrix (fun k : Fin (2 * m + 1) ↦ gaussDeconvSeq wext σ k) m le_rfl
  have hG_cont : Continuous G_of_sigma := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact continuous_gaussDeconvSeq wext ((i : ℕ) + (j : ℕ))
  have hG_symm : ∀ σ, (G_of_sigma σ).IsSymm := fun σ ↦ isSymm_gramianMatrix _ m le_rfl
  have hopen : IsOpen {σ : ℝ | (G_of_sigma σ).PosDef} := isOpen_posDef_preimage hG_cont hG_symm
  have h0_mem : (0 : ℝ) ∈ {σ : ℝ | (G_of_sigma σ).PosDef} := by
    have hG0 : G_of_sigma 0 = gramianMatrix w m le_rfl := by
      ext i j
      have hlt : (i : ℕ) + (j : ℕ) < 2 * m + 1 := by omega
      simp only [G_of_sigma, gramianMatrix_apply, gaussDeconvSeq_zero_sigma, wext]
      exact dite_eq_left hlt
    simpa [hG0] using hw
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let σ : ℝ := δ / 2
  have hσ_pos : 0 < σ := half_pos hδ_pos
  have hσ_mem : σ ∈ {σ : ℝ | (G_of_sigma σ).PosDef} := hδ_ball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hσ_pos]
    exact half_lt_self hδ_pos
  let s_fin : Fin (2 * m + 1) → ℝ := fun k ↦ gaussDeconvSeq wext σ k
  have hs_pd : (gramianMatrix s_fin m le_rfl).PosDef := hσ_mem
  let seq : ℕ → ℝ := extendedHamburgerSeq s_fin
  have hseq_hankel : MeasureTheory.IsHankelPosSemidef seq :=
    isHankelPosSemidef_extendedHamburgerSeq hs_pd
  obtain ⟨μ, hμ⟩ :=
    MeasureTheory.exists_representsHamburgerMoment_of_isHankelPosSemidef hseq_hankel
  have hw0_pos : 0 < w 0 := hw.diag_pos (i := 0)
  have hs0_pos : 0 < seq 0 := by
    have h0 : seq 0 = w 0 := by
      dsimp only [seq]
      have h0' := extendedHamburgerSeq_prefix s_fin 0
      change extendedHamburgerSeq s_fin 0 = s_fin 0 at h0'
      rw [h0']
      dsimp only [s_fin]
      rw [gaussDeconvSeq_apply]
      simp [wext]
    rwa [h0]
  obtain ⟨hf_dens, hmom⟩ := isDistributionDensity_gaussMollify hμ hs0_pos hσ_pos
  refine ⟨_, hf_dens, fun k ↦ ?_⟩
  rw [hmom k]
  have hmatch :
      (∑ j ∈ Finset.range ((k : ℕ) + 1),
        ((k : ℕ).choose j : ℝ) * σ ^ ((k : ℕ) - j) * stdGaussMom ((k : ℕ) - j) * seq j) =
      ∑ j ∈ Finset.range ((k : ℕ) + 1),
        ((k : ℕ).choose j : ℝ) * σ ^ ((k : ℕ) - j) * stdGaussMom ((k : ℕ) - j) *
          gaussDeconvSeq wext σ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 * m + 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hseq_j : seq j = gaussDeconvSeq wext σ j :=
      extendedHamburgerSeq_prefix s_fin ⟨j, hj_lt⟩
    rw [hseq_j]
  rw [hmatch, gaussConv_gaussDeconvSeq]
  exact dite_eq_left k.isLt

/-- **Exact realizability–Gramian positive-definiteness equivalence**: a moment vector
$u \in \mathbb{R}^{M+1}$ belongs to the realizable cone $\mathcal{R}$ if and only if its
highest-order Gramian matrix $G_{\lfloor M / 2 \rfloor}(u)$ is positive definite. -/
theorem mem_realizableMoments_iff_posDef_gramianMatrix (M : ℕ) (u : Fin (M + 1) → ℝ) :
    u ∈ realizableMoments M ↔ (gramianMatrix u (M / 2) (Nat.mul_div_le M 2)).PosDef := by
  refine ⟨fun hu ↦ posDef_gramianMatrix_of_mem_realizableMoments hu (M / 2) (Nat.mul_div_le M 2),
    fun hu ↦ ?_⟩
  rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
  · let w : Fin (2 * m + 1) → ℝ := u
    have hw_pd : (gramianMatrix w m le_rfl).PosDef := by
      have heq : gramianMatrix w m le_rfl =
          (gramianMatrix u ((2 * m) / 2) (Nat.mul_div_le (2 * m) 2)).submatrix
            (Fin.cast (by omega)) (Fin.cast (by omega)) := by
        ext i j; simp [w, gramianMatrix_apply]
      rw [heq]
      exact hu.submatrix (Fin.cast_injective _)
    exact (mem_realizableMoments_even_iff w).mpr hw_pd
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (gramianMatrix u ((2 * m + 1) / 2) (Nat.mul_div_le (2 * m + 1) 2)).submatrix
        (Fin.cast (by omega)) (Fin.cast (by omega))
    have hG_pd : G.PosDef := hu.submatrix (Fin.cast_injective _)
    let b : Fin (m + 1) → ℝ := fun i ↦ u ⟨m + 1 + (i : ℕ), by omega⟩
    let d : ℝ := dotProduct b (G⁻¹ *ᵥ b) + 1
    let u' : Fin (2 * (m + 1) + 1) → ℝ := fun k ↦
      if hk : (k : ℕ) < 2 * m + 2 then u ⟨k, hk⟩ else d
    have hu'_lt : ∀ k : Fin (2 * (m + 1) + 1), (hk : (k : ℕ) < 2 * m + 2) →
        u' k = u ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
    have hu'_eq : ∀ k : Fin (2 * (m + 1) + 1), (k : ℕ) = 2 * m + 2 → u' k = d := fun k hk ↦
      dite_eq_right (by omega)
    have hu'_pd : (gramianMatrix u' (m + 1) le_rfl).PosDef := by
      have hbord : gramianMatrix u' (m + 1) le_rfl = borderedFinMatrix G b b d := by
        ext i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [borderedFinMatrix_last_last, gramianMatrix_apply]
          exact hu'_eq _ (by simp; omega)
        · rw [borderedFinMatrix_last_castSucc, gramianMatrix_apply]
          rw [hu'_lt _ (by simp; omega)]
          simp [b]
        · rw [borderedFinMatrix_castSucc_last, gramianMatrix_apply]
          rw [hu'_lt _ (by simp; omega)]
          simp only [b, Fin.val_castSucc, Fin.val_last]
          congr 1; ext; simp; omega
        · rw [borderedFinMatrix_castSucc_castSucc, gramianMatrix_apply]
          rw [hu'_lt _ (by simp; omega)]
          simp [G, gramianMatrix_apply]
      rw [hbord, posDef_borderedFinMatrix_iff]
      exact ⟨hG_pd, by dsimp only [d]; linarith⟩
    obtain ⟨f, hf_dens, hmom⟩ := (mem_realizableMoments_even_iff u').mpr hu'_pd
    refine ⟨f, hf_dens, fun k ↦ ?_⟩
    have hlt : (k : ℕ) < 2 * m + 2 := k.isLt
    have hmk := hmom ⟨k, by omega⟩
    rw [hu'_lt _ hlt] at hmk
    exact hmk

/-- The realizable moment cone $\mathcal{R} \subset \mathbb{R}^{M+1}$ is open. -/
theorem isOpen_realizableMoments (M : ℕ) : IsOpen (realizableMoments M) := by
  have heq : realizableMoments M =
      {u : Fin (M + 1) → ℝ | (gramianMatrix u (M / 2) (Nat.mul_div_le M 2)).PosDef} := by
    ext u; exact mem_realizableMoments_iff_posDef_gramianMatrix M u
  rw [heq]
  refine isOpen_posDef_preimage (G := fun u : Fin (M + 1) → ℝ ↦
      gramianMatrix u (M / 2) (Nat.mul_div_le M 2)) ?_ fun u ↦ isSymm_gramianMatrix u _ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact continuous_apply (⟨(i : ℕ) + (j : ℕ), by omega⟩ : Fin (M + 1))

/-- **Moment Closure**: a $C^\infty$ smooth function $\mathcal{C} : \mathcal{R} \to \mathbb{R}$
predicting $u_{M+1} = \mathcal{C}(u_0, \dots, u_M)$ on the open realizable moment cone
$\mathcal{R}$. -/
def IsMomentClosure (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) C (realizableMoments M)

/-- Definitional unfolding of `IsMomentClosure`. -/
theorem isMomentClosure_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsMomentClosure M C = ContDiffOn ℝ (⊤ : ℕ∞) C (realizableMoments M) := by rfl

/-- Characterization of `IsMomentClosure` as $C^\infty$ smoothness on `realizableMoments M`. -/
@[simp, grind =]
theorem isMomentClosure_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsMomentClosure M C ↔ ContDiffOn ℝ (⊤ : ℕ∞) C (realizableMoments M) := by rfl

/-- A moment closure is $C^\infty$ smooth on `realizableMoments M`. -/
theorem IsMomentClosure.contDiffOn {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) : ContDiffOn ℝ (⊤ : ℕ∞) C (realizableMoments M) := by exact hC

/-- A moment closure is $C^\infty$ smooth at every point of the open cone `realizableMoments M`. -/
theorem IsMomentClosure.contDiffAt {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) {u : Fin (M + 1) → ℝ} (hu : u ∈ realizableMoments M) :
    ContDiffAt ℝ (⊤ : ℕ∞) C u :=
  hC.contDiffOn.contDiffAt ((isOpen_realizableMoments M).mem_nhds hu)

/-- A moment closure is Fréchet differentiable at every point of `realizableMoments M`. -/
theorem IsMomentClosure.differentiableAt {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) {u : Fin (M + 1) → ℝ} (hu : u ∈ realizableMoments M) :
    DifferentiableAt ℝ C u :=
  (hC.contDiffAt hu).differentiableAt (by simp)

/-- A moment closure is continuous at every point of `realizableMoments M`. -/
theorem IsMomentClosure.continuousAt {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) {u : Fin (M + 1) → ℝ} (hu : u ∈ realizableMoments M) :
    ContinuousAt C u :=
  (hC.differentiableAt hu).continuousAt

end Realizability

/-! ### Part 3: Formal Moment Functionals on `ℝ[X]` -/

section FormalMoment

/-- Formal linear functional on `ℝ[X]` mapping each monomial `X ^ k` to `μ k`. -/
noncomputable def formalMomentFunctional (μ : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ i ∈ p.support, p.coeff i * μ i
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := fun i hi ↦ by
      rw [Polynomial.mem_support_iff] at hi
      rw [Finset.mem_union, Polynomial.mem_support_iff, Polynomial.mem_support_iff]
      by_contra h
      push Not at h
      exact hi (by rw [Polynomial.coeff_add, h.1, h.2, add_zero])
    rw [Finset.sum_subset hpq (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]),
      Finset.sum_subset hp (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]),
      Finset.sum_subset hq (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_add, add_mul]
  map_smul' a p := by
    have hap : (a • p).support ⊆ p.support := fun i hi ↦ by
      rw [Polynomial.mem_support_iff] at hi ⊢
      intro h0; exact hi (by rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, h0, mul_zero])
    rw [Finset.sum_subset hap (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul]),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_assoc]

/-- Evaluation of `formalMomentFunctional` as a finite support sum. -/
theorem formalMomentFunctional_apply (μ : ℕ → ℝ) (p : ℝ[X]) :
    formalMomentFunctional μ p = ∑ i ∈ p.support, p.coeff i * μ i := by rfl

/-- Evaluation of `formalMomentFunctional` on a monomial `Polynomial.monomial n a`. -/
theorem formalMomentFunctional_monomial (μ : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    formalMomentFunctional μ (Polynomial.monomial n a) = a * μ n := by
  rw [formalMomentFunctional_apply]
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Polynomial.monomial n a).support = {n} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_monomial]
      by_cases h : n = i
      · subst h; simp [ha]
      · simp [Ne.symm h]
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_monomial]
    simp

/-- Evaluation of `formalMomentFunctional` on a monomial power `X ^ n`. -/
@[simp, grind =]
theorem formalMomentFunctional_X_pow (μ : ℕ → ℝ) (n : ℕ) :
    formalMomentFunctional μ (Polynomial.X ^ n) = μ n := by
  have h : (Polynomial.X : ℝ[X]) ^ n = Polynomial.monomial n 1 := by
    ext k
    rw [Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
  rw [h, formalMomentFunctional_monomial, one_mul]

private lemma poly_eq_sum_range_C_mul_X_pow (p : ℝ[X]) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hik.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (Finset.sum_eq_zero fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ i by omega]).symm

/-- Two `ℝ`-linear functionals on `ℝ[X]` agreeing on all monomials `X ^ n` are equal. -/
theorem linearMap_ext_X_pow {L₁ L₂ : ℝ[X] →ₗ[ℝ] ℝ}
    (h : ∀ n : ℕ, L₁ (Polynomial.X ^ n) = L₂ (Polynomial.X ^ n)) : L₁ = L₂ :=
  LinearMap.ext fun p ↦ by
    conv_lhs => rw [poly_eq_sum_range_C_mul_X_pow p]
    conv_rhs => rw [poly_eq_sum_range_C_mul_X_pow p]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, map_smul, h i]

/-- If `L (X ^ j * p) = 0` for all `j < n`, then `L (p * q) = 0` whenever `q.degree < n`. -/
theorem apply_mul_eq_zero_of_forall_lt_X_pow {L : ℝ[X] →ₗ[ℝ] ℝ} {p q : ℝ[X]} {n : ℕ}
    (hp : ∀ j < n, L (Polynomial.X ^ j * p) = 0) (hq : q.degree < (n : WithBot ℕ)) :
    L (p * q) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hq_nd : q.natDegree < n :=
      WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hq0).symm.trans_lt hq)
    conv_lhs => rw [poly_eq_sum_range_C_mul_X_pow q]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hq_nd
    rw [show p * (Polynomial.C (q.coeff i) * Polynomial.X ^ i) =
        q.coeff i • (Polynomial.X ^ i * p) by rw [Polynomial.smul_eq_C_mul]; ring,
      map_smul, hp i hi_lt, smul_zero]

end FormalMoment

end Papers.arxiv_2407_05894
