module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, "Resilient
   Infrastructure Network: Sparse Edge Change Identification via L1-Regularized Least Squares",
   arXiv:2409.08304 (v1), https://arxiv.org/abs/2409.08304. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Sparse.TikhonovLasso
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2409_08304.VectorizedEIV

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sparse Total Least Squares Reformulation (Theorem IV.1) and the LASSO Estimator

This module formalizes Section IV (`Solution Strategies`, lines 636–750) of Rajasekhar Anguluri,
*Resilient Infrastructure Network: Sparse Edge Change Identification via $\ell_1$-Regularized
Least Squares* (`arXiv:2409.08304v1`) on canonical `Matrix.vecL2NormSq`, `Matrix.vecL1Norm`,
`Optimization.weightedLassoObj`, and `Optimization.IsWeightedLassoMin` carriers:

1. **Constrained sparse Total Least Squares Problem (P.1) and unconstrained Equation (10)**:
   the EIV equality constraint `IsTLSFeasible` ($y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$),
   the constrained sparse TLS objective `sparseTLSCost`
   ($\|\Delta y\|_2^2 + \|\Delta X\|_F^2 + \lambda \|\beta\|_1$), a witness of the
   non-equivalence with the naive matrix formulation Equation (6) (line 650), and the concentrated
   unconstrained objective `reducedTLSCost` in Equation (10)
   $$\frac{\|X(\beta_0 + \beta) - y\|_2^2}{1 + \|\beta_0 + \beta\|_2^2} + \lambda \|\beta\|_1.$$
2. **Kronecker-pseudoinverse proof machinery (Equation (11))**:
   the augmented perturbation matrix $[\Delta X \;\; \Delta y]$ with vectorization
   $v = \mathrm{Vec}([\Delta X \;\; \Delta y])$ satisfying
   $\|v\|_2^2 = \|\Delta y\|_2^2 + \|\Delta X\|_F^2$, the Kronecker constraint operator
   $G(\beta) = ([(\beta_0 + \beta)^\top \;\; -1] \otimes I)$ explicitly identified with a matrix
   Kronecker product, $G(\beta) G(\beta)^\top = (1 + \|\beta_0 + \beta\|_2^2) I$, and the
   closed-form Moore–Penrose right pseudoinverse
   $G^\dagger(\beta) = (1 + \|\beta_0 + \beta\|_2^2)^{-1} G(\beta)^\top$ verified against all four
   Moore–Penrose identities.
3. **Theorem IV.1**:
   closed-form minimum-norm perturbations $(\Delta y^*(\beta), \Delta X^*(\beta))$, the exact
   Pythagorean orthogonal decomposition, global minimizer equivalence, infimum equivalence
   (`sInf`), coercive existence of global minimizers for every $\lambda > 0$, and non-convexity of
   Equation (10) for every regularization parameter $\lambda \in \mathbb{R}$.
4. **$\ell_1$-Regularized Least Squares / LASSO Estimator (Subsection IV-A, Problem (P.2))**:
   the small-design-error linear model Equation (12), the LASSO
   objective `lassoCost` in Equation (13) bridged directly to
   `Optimization.weightedLassoObj`, convexity for $\lambda \ge 0$, existence of a global minimizer
   for $\lambda > 0$, and noiseless recovery at $\lambda = 0$.

## Main declarations

- `Papers.arxiv_2409_08304.IsTLSFeasible`, `Papers.arxiv_2409_08304.sparseTLSCost`,
  `Papers.arxiv_2409_08304.reducedTLSCost`,
  `Papers.arxiv_2409_08304.sparseTLSCost_ne_naiveL1TLSCost_witness`.
- `Papers.arxiv_2409_08304.tlsAugmentedMatrix`, `Papers.arxiv_2409_08304.tlsConstraintMatrix`,
  `Papers.arxiv_2409_08304.tlsConstraintMatrix_eq_kronecker`,
  `Papers.arxiv_2409_08304.tlsPseudoinverse`,
  `Papers.arxiv_2409_08304.tlsConstraintMatrix_mul_tlsPseudoinverse`.
- `Papers.arxiv_2409_08304.optimalDeltaY`, `Papers.arxiv_2409_08304.optimalDeltaX`,
  `Papers.arxiv_2409_08304.sparseTLSCost_eq_reducedTLSCost_add_sq_dist`,
  `Papers.arxiv_2409_08304.sparseTLS_isMin_iff_reducedTLS_isMin`,
  `Papers.arxiv_2409_08304.exists_sparseTLS_min_iff_reducedTLS_isMin`,
  `Papers.arxiv_2409_08304.sInf_sparseTLSCost_eq_sInf_reducedTLSCost`,
  `Papers.arxiv_2409_08304.exists_isReducedTLSMinimizer`,
  `Papers.arxiv_2409_08304.exists_isSparseTLSMinimizer`,
  `Papers.arxiv_2409_08304.not_convexOn_reducedTLSCost`.
- `Papers.arxiv_2409_08304.zero_designError_eiv_iff`, `Papers.arxiv_2409_08304.lassoCost`,
  `Papers.arxiv_2409_08304.lassoCost_eq_weightedLassoObj`,
  `Papers.arxiv_2409_08304.convexOn_lassoCost`,
  `Papers.arxiv_2409_08304.exists_isLASSOMinimizer`,
  `Papers.arxiv_2409_08304.isLASSOMinimizer_of_noiseless`.

## Source correspondence

- Problem (P.1) (Section IV, lines 643–650): `IsTLSFeasible`, `sparseTLSCost`,
  `sparseTLSCost_ne_naiveL1TLSCost_witness`.
- `\label{eq: main theorem}` (Theorem IV.1, lines 698–729) and `\label{Eq: final problem}`
  (Equation (10), line 702): `reducedTLSCost`, `optimalDeltaY`, `optimalDeltaX`,
  `sparseTLSCost_eq_reducedTLSCost_add_sq_dist`, `sparseTLS_isMin_iff_reducedTLS_isMin`,
  `exists_sparseTLS_min_iff_reducedTLS_isMin`, `sInf_sparseTLSCost_eq_sInf_reducedTLSCost`,
  `exists_isReducedTLSMinimizer`, `exists_isSparseTLSMinimizer`, `not_convexOn_reducedTLSCost`.
- `\label{eq: proof constraint}` (Equation (11), lines 717–728): `tlsAugmentedMatrix`,
  `tlsConstraintMatrix`, `tlsConstraintMatrix_eq_kronecker`, `tlsPseudoinverse`,
  `tlsConstraintMatrix_mulVec_vec`, `tlsConstraintMatrix_mul_transpose`,
  `tlsConstraintMatrix_mul_tlsPseudoinverse`.
- `\label{eq: compact EIV2}` (Equation (12), line 740): `zero_designError_eiv_iff`.
- `\label{eq: LASSO estimator}` (Problem (P.2), Equation (13), lines 744–750): `lassoCost`,
  `lassoCost_eq_weightedLassoObj`, `convexOn_lassoCost`, `exists_isLASSOMinimizer`,
  `isLASSOMinimizer_of_noiseless`.

## Formalization Notes

None in Section IV.
-/

public section

namespace Papers.arxiv_2409_08304

open Finset Matrix PaperLib.Matrix Optimization
open scoped Kronecker

/-! ### 1. Basic Norm Bridges and Problem (P.1) / Equation (10) Definitions -/

private theorem vecL2NormSq_sub_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2NormSq (u - v) = vecL2NormSq (v - u) := by
  rw [← neg_sub, vecL2NormSq_neg]

private theorem one_add_vecL2NormSq_pos {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    0 < 1 + vecL2NormSq w :=
  add_pos_of_pos_of_nonneg zero_lt_one (vecL2NormSq_nonneg w)

private theorem one_add_vecL2NormSq_ne_zero {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    1 + vecL2NormSq w ≠ 0 :=
  (one_add_vecL2NormSq_pos w).ne'

theorem frobeniusNormSq_eq_vecL2NormSq_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = vecL2NormSq A.vec := by
  rw [frobeniusNormSq_eq_vec_dotProduct, vecL2NormSq_eq_dotProduct]

/-- Equality constraint of the sparse TLS Problem (P.1) (Section IV, line 647):
$y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$. -/
def IsTLSFeasible {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ)
    (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) : Prop :=
  y + deltaY = (X + deltaX) *ᵥ (beta0 + beta)

theorem isTLSFeasible_iff {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ)
    (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) :
    IsTLSFeasible X y beta0 deltaY deltaX beta ↔
      y + deltaY = (X + deltaX) *ᵥ (beta0 + beta) := by rfl

/-- Residual form of the Problem (P.1) constraint (Section IV, proof of Theorem IV.1, line 707):
$y + \Delta y = (X + \Delta X)(\beta_0 + \beta) \iff
y - X(\beta_0 + \beta) = \Delta X(\beta_0 + \beta) - \Delta y$. -/
theorem isTLSFeasible_iff_residual {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (beta0 : κ → ℝ) (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) :
    IsTLSFeasible X y beta0 deltaY deltaX beta ↔
      y - X *ᵥ (beta0 + beta) = deltaX *ᵥ (beta0 + beta) - deltaY := by
  rw [isTLSFeasible_iff, add_mulVec]
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- Objective function of the constrained sparse TLS Problem (P.1) (Section IV, line 645):
$\|\Delta y\|_2^2 + \|\Delta X\|_F^2 + \lambda \|\beta\|_1$. -/
noncomputable def sparseTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ] (lam : ℝ)
    (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) : ℝ :=
  vecL2NormSq deltaY + frobeniusNormSq deltaX + lam * vecL1Norm beta

theorem sparseTLSCost_def {ι κ : Type*} [Fintype ι] [Fintype κ] (lam : ℝ)
    (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) :
    sparseTLSCost lam deltaY deltaX beta =
      vecL2NormSq deltaY + frobeniusNormSq deltaX + lam * vecL1Norm beta := by rfl

/-- Witness of Section IV (line 650): Problem (P.1) is not equivalent to the naive matrix TLS
formulation in Equation (6) because the naive $\ell_1$ penalty $\|\Delta L\|_1$ counts symmetric
off-diagonal entries twice whereas $\|\beta\|_1 = \|\mathrm{Vech}(\Delta L)\|_1$ counts each
undirected edge once. -/
theorem sparseTLSCost_ne_naiveL1TLSCost_witness {lam : ℝ} (hlam : lam ≠ 0) :
    let dL : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    dL.IsSymm ∧
      sparseTLSCost lam (responseErrorVec (0 : Matrix (Fin 2) (Fin 1) ℝ))
        (designErrorMatrix (0 : Matrix (Fin 2) (Fin 1) ℝ)) (betaVec dL) ≠
        naiveL1TLSCost lam (0 : Matrix (Fin 2) (Fin 1) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ) dL := by
  intro dL
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  have hL1 : matrixL1Norm dL = 2 := by
    rw [matrixL1Norm_def]
    simp [Fin.sum_univ_two, dL]
    norm_num
  have hvech1 : vecL1Norm (betaVec dL) = 1 := by
    rw [vecL1Norm_def]
    simp only [betaVec_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≤ p.2))
      (fun _ ↦ by simp) (fun p ↦ |dL p.1 p.2|)]
    simp [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two, dL]
  have hdX0 : designErrorMatrix (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
    simp [designErrorMatrix_def]
  have hdy0 : responseErrorVec (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
    simp [responseErrorVec_def]
  rw [sparseTLSCost_def, naiveL1TLSCost_def, hdX0, hdy0, vecL2NormSq_zero, hL1, hvech1]
  simp only [frobeniusNormSq_zero]
  intro h
  apply hlam
  linarith

/-- Unconstrained sparse TLS objective function in Theorem IV.1, Equation (10)
(`\label{Eq: final problem}`, line 702):
$$\frac{\|X(\beta_0 + \beta) - y\|_2^2}{1 + \|\beta_0 + \beta\|_2^2} + \lambda \|\beta\|_1.$$ -/
noncomputable def reducedTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) : ℝ :=
  vecL2NormSq (X *ᵥ (beta0 + beta) - y) / (1 + vecL2NormSq (beta0 + beta)) +
    lam * vecL1Norm beta

theorem reducedTLSCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) :
    reducedTLSCost X y beta0 lam beta =
      vecL2NormSq (X *ᵥ (beta0 + beta) - y) / (1 + vecL2NormSq (beta0 + beta)) +
        lam * vecL1Norm beta := by rfl

/-! ### 2. Kronecker and Pseudoinverse Proof Machinery of Theorem IV.1 (Equation (11)) -/

/-- Augmented error matrix $[\Delta X \;\; \Delta y] \in
\mathbb{R}^{\iota \times \mathrm{Option}\,\kappa}$ in the proof of Theorem IV.1 (lines 705–713),
where `some j` indexes column `j` of $\Delta X$ and `none` indexes the column $\Delta y$. -/
def tlsAugmentedMatrix {ι κ : Type*} (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ) :
    Matrix ι (Option κ) ℝ :=
  Matrix.of fun i o ↦ Option.elim' (deltaY i) (deltaX i) o

@[simp]
theorem tlsAugmentedMatrix_some {ι κ : Type*} (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ)
    (i : ι) (j : κ) :
    tlsAugmentedMatrix deltaX deltaY i (some j) = deltaX i j := by rfl

@[simp]
theorem tlsAugmentedMatrix_none {ι κ : Type*} (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ) (i : ι) :
    tlsAugmentedMatrix deltaX deltaY i none = deltaY i := by rfl

/-- Augmented parameter vector
$[(\beta_0 + \beta)^\top, -1]^\top : \mathrm{Option}\,\kappa \to \mathbb{R}$ in the proof of
Theorem IV.1 (lines 710–713). -/
def tlsAugmentedCoeff {κ : Type*} (beta0 beta : κ → ℝ) : Option κ → ℝ :=
  fun o ↦ Option.elim' (-1) (beta0 + beta) o

@[simp]
theorem tlsAugmentedCoeff_some {κ : Type*} (beta0 beta : κ → ℝ) (j : κ) :
    tlsAugmentedCoeff beta0 beta (some j) = (beta0 + beta) j := by rfl

@[simp]
theorem tlsAugmentedCoeff_none {κ : Type*} (beta0 beta : κ → ℝ) :
    tlsAugmentedCoeff beta0 beta none = -1 := by rfl

/-- Squared Euclidean norm of $[(\beta_0 + \beta)^\top, -1]^\top$ equals
$1 + \|\beta_0 + \beta\|_2^2$. -/
theorem vecL2NormSq_tlsAugmentedCoeff {κ : Type*} [Fintype κ] (beta0 beta : κ → ℝ) :
    vecL2NormSq (tlsAugmentedCoeff beta0 beta) = 1 + vecL2NormSq (beta0 + beta) := by
  simp [vecL2NormSq_def, Fintype.sum_option]

/-- Squared Frobenius norm identity in line 705 of the proof of Theorem IV.1:
$\|v\|_2^2 = \|[\Delta X \;\; \Delta y]\|_F^2 = \|\Delta y\|_2^2 + \|\Delta X\|_F^2$ where
$v = \mathrm{Vec}([\Delta X \;\; \Delta y])$. -/
theorem vecL2NormSq_vec_tlsAugmentedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ) :
    vecL2NormSq (tlsAugmentedMatrix deltaX deltaY).vec =
      vecL2NormSq deltaY + frobeniusNormSq deltaX := by
  rw [← frobeniusNormSq_eq_vecL2NormSq_vec, frobeniusNormSq_eq_sum_sq,
    frobeniusNormSq_eq_sum_sq, vecL2NormSq_def, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Fintype.sum_option]

/-- Block product identity $[\Delta X \;\; \Delta y] [(\beta_0 + \beta)^\top, -1]^\top =
\Delta X(\beta_0 + \beta) - \Delta y$ in lines 707–713 of the proof of Theorem IV.1. -/
theorem tlsAugmentedMatrix_mulVec_tlsAugmentedCoeff {ι κ : Type*} [Fintype κ]
    (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ) (beta0 beta : κ → ℝ) :
    tlsAugmentedMatrix deltaX deltaY *ᵥ tlsAugmentedCoeff beta0 beta =
      deltaX *ᵥ (beta0 + beta) - deltaY := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_option, sub_eq_add_neg, add_comm]

/-- The Kronecker constraint matrix $G(\beta) = ([(\beta_0 + \beta)^\top \;\; -1] \otimes I_\iota)$
in Equation (11) (`\label{eq: proof constraint}`, lines 717–719). -/
def tlsConstraintMatrix {ι κ : Type*} [DecidableEq ι] (beta0 beta : κ → ℝ) :
    Matrix ι (Option κ × ι) ℝ :=
  Matrix.of fun i oi ↦ if i = oi.2 then tlsAugmentedCoeff beta0 beta oi.1 else 0

@[simp, grind =]
theorem tlsConstraintMatrix_apply {ι κ : Type*} [DecidableEq ι] (beta0 beta : κ → ℝ)
    (i : ι) (oi : Option κ × ι) :
    tlsConstraintMatrix beta0 beta i oi =
      if i = oi.2 then tlsAugmentedCoeff beta0 beta oi.1 else 0 := by rfl

/-- Explicit identification of `tlsConstraintMatrix beta0 beta` with the Kronecker product
$[(\beta_0 + \beta)^\top \;\; -1] \otimes I_\iota$ in Equation (11) (`\label{eq: proof constraint}`,
line 717). -/
theorem tlsConstraintMatrix_eq_kronecker {ι κ : Type*} [DecidableEq ι] (beta0 beta : κ → ℝ) :
    tlsConstraintMatrix (ι := ι) beta0 beta =
      ((Matrix.of fun (_ : Unit) (o : Option κ) ↦ tlsAugmentedCoeff beta0 beta o) ⊗ₖ
        (1 : Matrix ι ι ℝ)).submatrix (fun i ↦ ((), i)) id := by
  ext i ⟨o, j⟩
  simp [tlsConstraintMatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Vectorized constraint identity in Equation (11) (`\label{eq: proof constraint}`, line 717):
$G(\beta) \mathrm{Vec}([\Delta X \;\; \Delta y]) = \Delta X(\beta_0 + \beta) - \Delta y$. -/
theorem tlsConstraintMatrix_mulVec_vec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (deltaX : Matrix ι κ ℝ) (deltaY : ι → ℝ) (beta0 beta : κ → ℝ) :
    tlsConstraintMatrix beta0 beta *ᵥ (tlsAugmentedMatrix deltaX deltaY).vec =
      deltaX *ᵥ (beta0 + beta) - deltaY := by
  rw [← tlsAugmentedMatrix_mulVec_tlsAugmentedCoeff]
  ext i
  simp only [mulVec, dotProduct, tlsConstraintMatrix_apply, vec]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_comm]

/-- Therefore, the Problem (P.1) constraint is equivalent to Equation (11)
(`\label{eq: proof constraint}`, line 717): $y - X(\beta_0 + \beta) = G(\beta) v$. -/
theorem isTLSFeasible_iff_tlsConstraintMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ)
    (deltaY : ι → ℝ) (deltaX : Matrix ι κ ℝ) (beta : κ → ℝ) :
    IsTLSFeasible X y beta0 deltaY deltaX beta ↔
      y - X *ᵥ (beta0 + beta) =
        tlsConstraintMatrix beta0 beta *ᵥ (tlsAugmentedMatrix deltaX deltaY).vec := by
  rw [isTLSFeasible_iff_residual, tlsConstraintMatrix_mulVec_vec]

/-- Gram matrix identity $G(\beta) G(\beta)^\top = (1 + \|\beta_0 + \beta\|_2^2) I_\iota$ used in
lines 724–726 of the proof of Theorem IV.1. -/
theorem tlsConstraintMatrix_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (beta0 beta : κ → ℝ) :
    tlsConstraintMatrix beta0 beta * (tlsConstraintMatrix beta0 beta)ᵀ =
      (1 + vecL2NormSq (beta0 + beta)) • (1 : Matrix ι ι ℝ) := by
  ext i₁ i₂
  have hsmul : ((1 + vecL2NormSq (beta0 + beta)) • (1 : Matrix ι ι ℝ)) i₁ i₂ =
      (1 + vecL2NormSq (beta0 + beta)) * (1 : Matrix ι ι ℝ) i₁ i₂ := rfl
  rw [hsmul]
  simp only [Matrix.mul_apply, transpose_apply, tlsConstraintMatrix_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte, mul_one]
    have hinner : ∀ x : Option κ,
        (∑ y : ι, (if i₁ = y then tlsAugmentedCoeff beta0 beta x else 0) *
          (if i₁ = y then tlsAugmentedCoeff beta0 beta x else 0)) =
          (tlsAugmentedCoeff beta0 beta x) ^ 2 := by
      intro x
      simp [sq]
    simp_rw [hinner, ← vecL2NormSq_def, vecL2NormSq_tlsAugmentedCoeff]
  · simp only [h, ↓reduceIte, mul_zero]
    refine sum_eq_zero fun o _ ↦ sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i₁ = k
    · subst hk
      simp [Ne.symm h]
    · simp [hk]

/-- Closed-form right Moore–Penrose pseudoinverse
$G^\dagger(\beta) = (1 + \|\beta_0 + \beta\|_2^2)^{-1} G(\beta)^\top$ in lines 723–727 of the proof
of Theorem IV.1. -/
noncomputable def tlsPseudoinverse {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (beta0 beta : κ → ℝ) : Matrix (Option κ × ι) ι ℝ :=
  (1 + vecL2NormSq (beta0 + beta))⁻¹ • (tlsConstraintMatrix beta0 beta)ᵀ

theorem tlsPseudoinverse_def {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (beta0 beta : κ → ℝ) :
    tlsPseudoinverse (ι := ι) beta0 beta =
      (1 + vecL2NormSq (beta0 + beta))⁻¹ • (tlsConstraintMatrix beta0 beta)ᵀ := by rfl

@[simp]
theorem tlsPseudoinverse_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (beta0 beta : κ → ℝ) (oi : Option κ × ι) (i : ι) :
    tlsPseudoinverse beta0 beta oi i =
      (1 + vecL2NormSq (beta0 + beta))⁻¹ * tlsConstraintMatrix beta0 beta i oi := by rfl

/-- Right-inverse identity $G(\beta) G^\dagger(\beta) = I_\iota$ (lines 723–727). -/
@[simp]
theorem tlsConstraintMatrix_mul_tlsPseudoinverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (beta0 beta : κ → ℝ) :
    tlsConstraintMatrix (ι := ι) beta0 beta * tlsPseudoinverse (ι := ι) beta0 beta = 1 := by
  rw [tlsPseudoinverse_def, Matrix.mul_smul, tlsConstraintMatrix_mul_transpose (ι := ι), smul_smul,
    inv_mul_cancel₀ (one_add_vecL2NormSq_ne_zero (beta0 + beta)), one_smul]

/-- Verification of all four Moore–Penrose pseudoinverse axioms for `tlsPseudoinverse`:
$G G^\dagger G = G$, $G^\dagger G G^\dagger = G^\dagger$, $(G G^\dagger)^\top = G G^\dagger$, and
$(G^\dagger G)^\top = G^\dagger G$. -/
theorem tlsPseudoinverse_moorePenrose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (beta0 beta : κ → ℝ) :
    let G := tlsConstraintMatrix (ι := ι) beta0 beta
    let Gp := tlsPseudoinverse (ι := ι) beta0 beta
    G * Gp * G = G ∧ Gp * G * Gp = Gp ∧ (G * Gp).IsSymm ∧ (Gp * G).IsSymm := by
  intro G Gp
  have hGGp : G * Gp = 1 := tlsConstraintMatrix_mul_tlsPseudoinverse (ι := ι) beta0 beta
  refine ⟨by rw [hGGp, Matrix.one_mul], by rw [Matrix.mul_assoc, hGGp, Matrix.mul_one],
    by rw [hGGp]; exact isSymm_one, ?_⟩
  dsimp only [Gp]
  rw [IsSymm, tlsPseudoinverse_def, Matrix.smul_mul, transpose_smul, transpose_mul,
    transpose_transpose]

/-! ### 3. Minimum-Norm Perturbations, Pythagorean Identity, and Theorem IV.1 -/

/-- Minimum-norm response error perturbation
$\Delta y^*(\beta) = -(1 + \|\beta_0 + \beta\|_2^2)^{-1} (y - X(\beta_0 + \beta))$ for fixed
$\beta$. -/
noncomputable def optimalDeltaY {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) : ι → ℝ :=
  (-(1 + vecL2NormSq (beta0 + beta))⁻¹) • (y - X *ᵥ (beta0 + beta))

theorem optimalDeltaY_def {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) :
    optimalDeltaY X y beta0 beta =
      (-(1 + vecL2NormSq (beta0 + beta))⁻¹) • (y - X *ᵥ (beta0 + beta)) := by rfl

@[simp]
theorem optimalDeltaY_apply {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) (i : ι) :
    optimalDeltaY X y beta0 beta i =
      -(1 + vecL2NormSq (beta0 + beta))⁻¹ * (y - X *ᵥ (beta0 + beta)) i := by rfl

/-- Minimum-norm design error perturbation
$\Delta X^*(\beta) = (1 + \|\beta_0 + \beta\|_2^2)^{-1}
(y - X(\beta_0 + \beta))(\beta_0 + \beta)^\top$ for fixed $\beta$. -/
noncomputable def optimalDeltaX {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    (1 + vecL2NormSq (beta0 + beta))⁻¹ * ((y - X *ᵥ (beta0 + beta)) i * (beta0 + beta) j)

@[simp]
theorem optimalDeltaX_apply {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) (i : ι) (j : κ) :
    optimalDeltaX X y beta0 beta i j =
      (1 + vecL2NormSq (beta0 + beta))⁻¹ *
        ((y - X *ᵥ (beta0 + beta)) i * (beta0 + beta) j) := by rfl

/-- The vectorization of $[\Delta X^*(\beta) \;\; \Delta y^*(\beta)]$ coincides with the
pseudoinverse formula $v(\beta) = G^\dagger(\beta) (y - X(\beta_0 + \beta))$ in line 728 of the
proof of Theorem IV.1. -/
theorem vec_tlsAugmentedMatrix_optimal_eq_tlsPseudoinverse_mulVec {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) :
    (tlsAugmentedMatrix (optimalDeltaX X y beta0 beta) (optimalDeltaY X y beta0 beta)).vec =
      tlsPseudoinverse beta0 beta *ᵥ (y - X *ᵥ (beta0 + beta)) := by
  ext ⟨o, i⟩
  simp only [mulVec, dotProduct, tlsPseudoinverse_apply, tlsConstraintMatrix_apply, mul_ite,
    mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, vec]
  cases o with
  | none =>
    simp only [tlsAugmentedMatrix_none, optimalDeltaY_apply, tlsAugmentedCoeff_none]
    ring
  | some j =>
    simp only [tlsAugmentedMatrix_some, optimalDeltaX_apply, tlsAugmentedCoeff_some]
    ring

private lemma optimalDeltaX_mulVec {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) :
    optimalDeltaX X y beta0 beta *ᵥ (beta0 + beta) =
      (vecL2NormSq (beta0 + beta) / (1 + vecL2NormSq (beta0 + beta))) •
        (y - X *ᵥ (beta0 + beta)) := by
  ext i
  simp only [mulVec, dotProduct, optimalDeltaX_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : κ,
      (1 + vecL2NormSq (beta0 + beta))⁻¹ *
        ((y - X *ᵥ (beta0 + beta)) i * (beta0 + beta) j) * (beta0 + beta) j =
      (1 + vecL2NormSq (beta0 + beta))⁻¹ *
        (y - X *ᵥ (beta0 + beta)) i * vecL2NormSq (beta0 + beta) := by
    rw [vecL2NormSq_def, mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- For every $\beta$, the closed-form pair $(\Delta y^*(\beta), \Delta X^*(\beta))$ satisfies the
Problem (P.1) constraint $y + \Delta y^*(\beta) = (X + \Delta X^*(\beta))(\beta_0 + \beta)$. -/
theorem isTLSFeasible_optimal {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) :
    IsTLSFeasible X y beta0 (optimalDeltaY X y beta0 beta) (optimalDeltaX X y beta0 beta) beta := by
  rw [isTLSFeasible_iff_residual, optimalDeltaX_mulVec, optimalDeltaY_def]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hne : 1 + vecL2NormSq (beta0 + beta) ≠ 0 := one_add_vecL2NormSq_ne_zero (beta0 + beta)
  field_simp [hne]
  ring

/-- Combined perturbation norm of $(\Delta y^*(\beta), \Delta X^*(\beta))$:
$\|\Delta y^*(\beta)\|_2^2 + \|\Delta X^*(\beta)\|_F^2 =
\frac{\|X(\beta_0 + \beta) - y\|_2^2}{1 + \|\beta_0 + \beta\|_2^2}$. -/
theorem optimal_error_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 beta : κ → ℝ) :
    vecL2NormSq (optimalDeltaY X y beta0 beta) +
        frobeniusNormSq (optimalDeltaX X y beta0 beta) =
      vecL2NormSq (X *ᵥ (beta0 + beta) - y) / (1 + vecL2NormSq (beta0 + beta)) := by
  set s := 1 + vecL2NormSq (beta0 + beta)
  have hY : vecL2NormSq (optimalDeltaY X y beta0 beta) =
      (s⁻¹) ^ 2 * vecL2NormSq (y - X *ᵥ (beta0 + beta)) := by
    rw [optimalDeltaY_def, vecL2NormSq_smul, neg_sq]
  have hX : frobeniusNormSq (optimalDeltaX X y beta0 beta) =
      (s⁻¹) ^ 2 *
        (vecL2NormSq (y - X *ᵥ (beta0 + beta)) * vecL2NormSq (beta0 + beta)) := by
    rw [frobeniusNormSq_eq_sum_sq]
    have hrow : ∀ i : ι,
        ∑ j : κ, (optimalDeltaX X y beta0 beta i j) ^ 2 =
        (s⁻¹) ^ 2 *
          (((y - X *ᵥ (beta0 + beta)) i) ^ 2 * vecL2NormSq (beta0 + beta)) := by
      intro i
      simp only [optimalDeltaX_apply]
      change ∑ j : κ, (s⁻¹ * ((y - X *ᵥ (beta0 + beta)) i * (beta0 + beta) j)) ^ 2 =
        (s⁻¹) ^ 2 * (((y - X *ᵥ (beta0 + beta)) i) ^ 2 * vecL2NormSq (beta0 + beta))
      rw [vecL2NormSq_def, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, ← mul_sum, ← sum_mul, ← vecL2NormSq_def]
  rw [hY, hX, vecL2NormSq_sub_comm (X *ᵥ (beta0 + beta)) y]
  have hne : s ≠ 0 := one_add_vecL2NormSq_ne_zero (beta0 + beta)
  field_simp [hne]
  ring

/-- Evaluating the Problem (P.1) objective at $(\Delta y^*(\beta), \Delta X^*(\beta), \beta)$ yields
the unconstrained objective Equation (10) (`\label{Eq: final problem}`, line 702). -/
theorem sparseTLSCost_optimal_eq_reducedTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) :
    sparseTLSCost lam (optimalDeltaY X y beta0 beta) (optimalDeltaX X y beta0 beta) beta =
      reducedTLSCost X y beta0 lam beta := by
  rw [sparseTLSCost_def, reducedTLSCost_def, optimal_error_norm_sq]

/-- Exact Pythagorean orthogonal decomposition for the sparse TLS Problem (P.1): for every feasible
triple $(\Delta y, \Delta X, \beta)$ satisfying $y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$,
$$\|\Delta y\|_2^2 + \|\Delta X\|_F^2 + \lambda \|\beta\|_1 =
  \frac{\|X(\beta_0 + \beta) - y\|_2^2}{1 + \|\beta_0 + \beta\|_2^2} + \lambda \|\beta\|_1 +
  \|\Delta y - \Delta y^*(\beta)\|_2^2 + \|\Delta X - \Delta X^*(\beta)\|_F^2.$$ -/
theorem sparseTLSCost_eq_reducedTLSCost_add_sq_dist {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {y : ι → ℝ} {beta0 : κ → ℝ} (lam : ℝ)
    {deltaY : ι → ℝ} {deltaX : Matrix ι κ ℝ} {beta : κ → ℝ}
    (hfeas : IsTLSFeasible X y beta0 deltaY deltaX beta) :
    sparseTLSCost lam deltaY deltaX beta =
      reducedTLSCost X y beta0 lam beta +
        vecL2NormSq (deltaY - optimalDeltaY X y beta0 beta) +
        frobeniusNormSq (deltaX - optimalDeltaX X y beta0 beta) := by
  set r := y - X *ᵥ (beta0 + beta)
  set w := beta0 + beta
  set s := 1 + vecL2NormSq w
  set dYStar := optimalDeltaY X y beta0 beta
  set dXStar := optimalDeltaX X y beta0 beta
  have hres : deltaX *ᵥ w - deltaY = r :=
    (isTLSFeasible_iff_residual X y beta0 deltaY deltaX beta).mp hfeas |>.symm
  have hresStar : dXStar *ᵥ w - dYStar = r :=
    (isTLSFeasible_iff_residual X y beta0 dYStar dXStar beta).mp
      (isTLSFeasible_optimal X y beta0 beta) |>.symm
  have horth_row : ∀ i : ι,
      (deltaY i - dYStar i) * dYStar i +
        ∑ j : κ, (deltaX i j - dXStar i j) * dXStar i j = 0 := by
    intro i
    have hi : ∑ j : κ, (deltaX i j - dXStar i j) * w j - (deltaY i - dYStar i) = 0 := by
      have h1 := congr_fun hres i
      have h2 := congr_fun hresStar i
      simp only [Pi.sub_apply, mulVec, dotProduct] at h1 h2
      have hsub : ∑ j : κ, (deltaX i j - dXStar i j) * w j =
          (∑ j : κ, deltaX i j * w j) - ∑ j : κ, dXStar i j * w j := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ by ring
      linarith
    have hfactor : (deltaY i - dYStar i) * dYStar i +
        ∑ j : κ, (deltaX i j - dXStar i j) * dXStar i j =
        (s⁻¹ * r i) * (∑ j : κ, (deltaX i j - dXStar i j) * w j - (deltaY i - dYStar i)) := by
      have hsum_eq : ∑ j : κ, (deltaX i j - dXStar i j) * dXStar i j =
          (s⁻¹ * r i) * ∑ j : κ, (deltaX i j - dXStar i j) * w j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [show dXStar i j = s⁻¹ * (r i * w j) from optimalDeltaX_apply X y beta0 beta i j]
        ring
      have hY_eq : (deltaY i - dYStar i) * dYStar i =
          -(s⁻¹ * r i) * (deltaY i - dYStar i) := by
        rw [show dYStar i = -s⁻¹ * r i from optimalDeltaY_apply X y beta0 beta i]
        ring
      rw [hsum_eq, hY_eq]
      ring
    rw [hfactor, hi, mul_zero]
  have hpyth : vecL2NormSq deltaY + frobeniusNormSq deltaX =
      (vecL2NormSq dYStar + frobeniusNormSq dXStar) +
        vecL2NormSq (deltaY - dYStar) + frobeniusNormSq (deltaX - dXStar) := by
    simp only [vecL2NormSq_def, frobeniusNormSq_eq_sum_sq, Pi.sub_apply, Matrix.sub_apply]
    have hrow : ∀ i : ι,
        deltaY i ^ 2 + ∑ j : κ, deltaX i j ^ 2 =
          (dYStar i ^ 2 + ∑ j : κ, dXStar i j ^ 2) +
            (deltaY i - dYStar i) ^ 2 + ∑ j : κ, (deltaX i j - dXStar i j) ^ 2 := by
      intro i
      have h0 := horth_row i
      have hX_expand : ∑ j : κ, deltaX i j ^ 2 =
          (∑ j : κ, dXStar i j ^ 2) + (∑ j : κ, (deltaX i j - dXStar i j) ^ 2) +
            2 * ∑ j : κ, (deltaX i j - dXStar i j) * dXStar i j := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ by ring
      linarith [show deltaY i ^ 2 = dYStar i ^ 2 + (deltaY i - dYStar i) ^ 2 +
        2 * ((deltaY i - dYStar i) * dYStar i) by ring]
    calc
      (∑ i : ι, deltaY i ^ 2) + ∑ i : ι, ∑ j : κ, deltaX i j ^ 2
        = ∑ i : ι, (deltaY i ^ 2 + ∑ j : κ, deltaX i j ^ 2) := by rw [← sum_add_distrib]
      _ = ∑ i : ι, ((dYStar i ^ 2 + ∑ j : κ, dXStar i j ^ 2) +
            (deltaY i - dYStar i) ^ 2 + ∑ j : κ, (deltaX i j - dXStar i j) ^ 2) :=
        sum_congr rfl fun i _ ↦ hrow i
      _ = ((∑ i : ι, dYStar i ^ 2) + ∑ i : ι, ∑ j : κ, dXStar i j ^ 2) +
            (∑ i : ι, (deltaY i - dYStar i) ^ 2) +
            ∑ i : ι, ∑ j : κ, (deltaX i j - dXStar i j) ^ 2 := by
        simp only [sum_add_distrib]
  rw [sparseTLSCost_def, ← sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam beta,
    sparseTLSCost_def, hpyth]
  ring

/-- Lower bound of Theorem IV.1: for every feasible triple $(\Delta y, \Delta X, \beta)$ of Problem
(P.1), the unconstrained objective Equation (10) at $\beta$ is at most the Problem (P.1) objective
at $(\Delta y, \Delta X, \beta)$. -/
theorem reducedTLSCost_le_sparseTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {y : ι → ℝ} {beta0 : κ → ℝ} (lam : ℝ)
    {deltaY : ι → ℝ} {deltaX : Matrix ι κ ℝ} {beta : κ → ℝ}
    (hfeas : IsTLSFeasible X y beta0 deltaY deltaX beta) :
    reducedTLSCost X y beta0 lam beta ≤ sparseTLSCost lam deltaY deltaX beta := by
  rw [sparseTLSCost_eq_reducedTLSCost_add_sq_dist lam hfeas]
  linarith [vecL2NormSq_nonneg (deltaY - optimalDeltaY X y beta0 beta),
    frobeniusNormSq_nonneg (deltaX - optimalDeltaX X y beta0 beta)]

/-- Uniqueness of the inner minimum in Theorem IV.1: a feasible triple $(\Delta y, \Delta X, \beta)$
attains `reducedTLSCost X y beta0 lam beta` if and only if
$\Delta y = \Delta y^*(\beta)$ and $\Delta X = \Delta X^*(\beta)$. -/
theorem sparseTLSCost_eq_reducedTLSCost_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {y : ι → ℝ} {beta0 : κ → ℝ} (lam : ℝ)
    {deltaY : ι → ℝ} {deltaX : Matrix ι κ ℝ} {beta : κ → ℝ}
    (hfeas : IsTLSFeasible X y beta0 deltaY deltaX beta) :
    sparseTLSCost lam deltaY deltaX beta = reducedTLSCost X y beta0 lam beta ↔
      deltaY = optimalDeltaY X y beta0 beta ∧ deltaX = optimalDeltaX X y beta0 beta := by
  rw [sparseTLSCost_eq_reducedTLSCost_add_sq_dist lam hfeas]
  have h1 := vecL2NormSq_nonneg (deltaY - optimalDeltaY X y beta0 beta)
  have h2 := frobeniusNormSq_nonneg (deltaX - optimalDeltaX X y beta0 beta)
  constructor
  · intro h
    have hY0 : vecL2NormSq (deltaY - optimalDeltaY X y beta0 beta) = 0 := by linarith
    have hX0 : frobeniusNormSq (deltaX - optimalDeltaX X y beta0 beta) = 0 := by linarith
    rw [vecL2NormSq_eq_zero_iff, sub_eq_zero] at hY0
    rw [frobeniusNormSq_eq_zero_iff, sub_eq_zero] at hX0
    exact ⟨hY0, hX0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Predicate characterizing a global minimizer $(\hat{\Delta y}, \hat{\Delta X}, \hat{\beta})$ of
the constrained sparse TLS Problem (P.1) (Section IV, lines 643–648). -/
def IsSparseTLSMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ)
    (deltaYHat : ι → ℝ) (deltaXHat : Matrix ι κ ℝ) (betaHat : κ → ℝ) : Prop :=
  IsTLSFeasible X y beta0 deltaYHat deltaXHat betaHat ∧
    ∀ deltaY deltaX beta, IsTLSFeasible X y beta0 deltaY deltaX beta →
      sparseTLSCost lam deltaYHat deltaXHat betaHat ≤ sparseTLSCost lam deltaY deltaX beta

/-- Predicate characterizing a global minimizer $\hat{\beta}$ of the unconstrained sparse TLS
problem in Equation (10) (`\label{Eq: final problem}`, line 702). -/
def IsReducedTLSMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (betaHat : κ → ℝ) : Prop :=
  ∀ beta : κ → ℝ, reducedTLSCost X y beta0 lam betaHat ≤ reducedTLSCost X y beta0 lam beta

/-- **Theorem IV.1 (`\label{eq: main theorem}`, lines 698–703)**:
A triple $(\hat{\Delta y}, \hat{\Delta X}, \hat{\beta})$ is a global minimizer of the constrained
sparse TLS Problem (P.1) if and only if $\hat{\beta}$ is a global minimizer of the unconstrained
optimization Problem (10) and
$(\hat{\Delta y}, \hat{\Delta X}) = (\Delta y^*(\hat{\beta}), \Delta X^*(\hat{\beta}))$. -/
theorem sparseTLS_isMin_iff_reducedTLS_isMin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ)
    (deltaYHat : ι → ℝ) (deltaXHat : Matrix ι κ ℝ) (betaHat : κ → ℝ) :
    IsSparseTLSMinimizer X y beta0 lam deltaYHat deltaXHat betaHat ↔
      IsReducedTLSMinimizer X y beta0 lam betaHat ∧
        deltaYHat = optimalDeltaY X y beta0 betaHat ∧
        deltaXHat = optimalDeltaX X y beta0 betaHat := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hopt_le : sparseTLSCost lam deltaYHat deltaXHat betaHat ≤
        reducedTLSCost X y beta0 lam betaHat := by
      rw [← sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam betaHat]
      exact hmin _ _ _ (isTLSFeasible_optimal X y beta0 betaHat)
    have hge := reducedTLSCost_le_sparseTLSCost lam hfeas
    have heq : sparseTLSCost lam deltaYHat deltaXHat betaHat =
        reducedTLSCost X y beta0 lam betaHat := le_antisymm hopt_le hge
    have hpair := (sparseTLSCost_eq_reducedTLSCost_iff lam hfeas).mp heq
    refine ⟨fun beta ↦ ?_, hpair⟩
    calc
      reducedTLSCost X y beta0 lam betaHat
        = sparseTLSCost lam deltaYHat deltaXHat betaHat := heq.symm
      _ ≤ sparseTLSCost lam (optimalDeltaY X y beta0 beta)
            (optimalDeltaX X y beta0 beta) beta :=
        hmin _ _ _ (isTLSFeasible_optimal X y beta0 beta)
      _ = reducedTLSCost X y beta0 lam beta :=
        sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam beta
  · rintro ⟨hred, rfl, rfl⟩
    refine ⟨isTLSFeasible_optimal X y beta0 betaHat, fun deltaY deltaX beta hfeas ↦ ?_⟩
    calc
      sparseTLSCost lam (optimalDeltaY X y beta0 betaHat)
          (optimalDeltaX X y beta0 betaHat) betaHat
        = reducedTLSCost X y beta0 lam betaHat :=
        sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam betaHat
      _ ≤ reducedTLSCost X y beta0 lam beta := hred beta
      _ ≤ sparseTLSCost lam deltaY deltaX beta :=
        reducedTLSCost_le_sparseTLSCost lam hfeas

/-- Projection corollary of **Theorem IV.1**: $\hat{\beta}$ is the
$\beta$-component of a global minimizer of the constrained Problem (P.1) if and only if
$\hat{\beta}$ is a global minimizer of the unconstrained Problem (10).
-/
theorem exists_sparseTLS_min_iff_reducedTLS_isMin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (betaHat : κ → ℝ) :
    (∃ deltaYHat deltaXHat, IsSparseTLSMinimizer X y beta0 lam deltaYHat deltaXHat betaHat) ↔
      IsReducedTLSMinimizer X y beta0 lam betaHat := by
  constructor
  · rintro ⟨deltaYHat, deltaXHat, h⟩
    exact ((sparseTLS_isMin_iff_reducedTLS_isMin X y beta0 lam deltaYHat deltaXHat betaHat).mp h).1
  · intro h
    exact ⟨optimalDeltaY X y beta0 betaHat, optimalDeltaX X y beta0 betaHat,
      (sparseTLS_isMin_iff_reducedTLS_isMin X y beta0 lam _ _ betaHat).mpr ⟨h, rfl, rfl⟩⟩

/-- Optimal value equivalence of **Theorem IV.1**: the infimum of the
constrained Problem (P.1) objective over all feasible triples equals the infimum of the
unconstrained objective Equation (10) over all $\beta \in \mathbb{R}^\kappa$. -/
theorem sInf_sparseTLSCost_eq_sInf_reducedTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf { c : ℝ | ∃ deltaY deltaX beta,
        IsTLSFeasible X y beta0 deltaY deltaX beta ∧
        sparseTLSCost lam deltaY deltaX beta = c } =
      sInf (Set.range (reducedTLSCost X y beta0 lam)) := by
  set S₁ := { c : ℝ | ∃ deltaY deltaX beta,
      IsTLSFeasible X y beta0 deltaY deltaX beta ∧
      sparseTLSCost lam deltaY deltaX beta = c }
  set S₂ := Set.range (reducedTLSCost X y beta0 lam)
  have hS₂_ne : S₂.Nonempty := ⟨reducedTLSCost X y beta0 lam 0, 0, rfl⟩
  have hS₁_ne : S₁.Nonempty :=
    ⟨reducedTLSCost X y beta0 lam 0, optimalDeltaY X y beta0 0, optimalDeltaX X y beta0 0, 0,
      isTLSFeasible_optimal X y beta0 0, sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam 0⟩
  have hS₂_bdd : BddBelow S₂ := by
    refine ⟨0, ?_⟩
    rintro _ ⟨beta, rfl⟩
    exact add_nonneg (div_nonneg (vecL2NormSq_nonneg _)
      (one_add_vecL2NormSq_pos _).le) (mul_nonneg hlam (vecL1Norm_nonneg _))
  have hS₁_bdd : BddBelow S₁ := by
    refine ⟨0, ?_⟩
    rintro _ ⟨deltaY, deltaX, beta, _, rfl⟩
    exact add_nonneg (add_nonneg (vecL2NormSq_nonneg _) (frobeniusNormSq_nonneg _))
      (mul_nonneg hlam (vecL1Norm_nonneg _))
  apply le_antisymm
  · refine le_csInf hS₂_ne ?_
    rintro _ ⟨beta, rfl⟩
    refine csInf_le hS₁_bdd ⟨optimalDeltaY X y beta0 beta, optimalDeltaX X y beta0 beta, beta,
      isTLSFeasible_optimal X y beta0 beta,
      sparseTLSCost_optimal_eq_reducedTLSCost X y beta0 lam beta⟩
  · refine le_csInf hS₁_ne ?_
    rintro _ ⟨deltaY, deltaX, beta, hfeas, rfl⟩
    exact le_trans (csInf_le hS₂_bdd ⟨beta, rfl⟩) (reducedTLSCost_le_sparseTLSCost lam hfeas)

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | @insert a s ha ih =>
    have hfa : Continuous (fun x ↦ f a x) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ b ∈ s, f b x) :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

/-- Continuity of the unconstrained sparse TLS objective Equation (10). -/
theorem continuous_reducedTLSCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) :
    Continuous (reducedTLSCost X y beta0 lam) := by
  have hnum : Continuous fun beta : κ → ℝ ↦ vecL2NormSq (X *ᵥ (beta0 + beta) - y) := by
    simp_rw [vecL2NormSq_def]
    refine continuous_finset_sum_real _ _ fun i _ ↦ ?_
    refine Continuous.pow ?_ 2
    simp only [Pi.sub_apply, mulVec, dotProduct, Pi.add_apply]
    exact (continuous_finset_sum_real _ _ fun j _ ↦
      continuous_const.mul (continuous_const.add (continuous_apply j))).sub continuous_const
  have hden : Continuous fun beta : κ → ℝ ↦ 1 + vecL2NormSq (beta0 + beta) := by
    simp_rw [vecL2NormSq_def]
    exact continuous_const.add (continuous_finset_sum_real _ _ fun j _ ↦
      (continuous_const.add (continuous_apply j)).pow 2)
  have hl1 : Continuous fun beta : κ → ℝ ↦ lam * vecL1Norm beta := by
    simp_rw [vecL1Norm_def]
    exact continuous_const.mul (continuous_finset_sum_real _ _ fun j _ ↦ (continuous_apply j).abs)
  exact (hnum.div hden fun beta ↦ one_add_vecL2NormSq_ne_zero (beta0 + beta)).add hl1

/-- Non-vacuity / existence of a global minimizer for Equation (10):
for every $\lambda > 0$, `reducedTLSCost X y beta0 lam` attains a global minimum on
$\mathbb{R}^\kappa$. -/
theorem exists_isReducedTLSMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ betaHat : κ → ℝ, IsReducedTLSMinimizer X y beta0 lam betaHat := by
  set c₀ := reducedTLSCost X y beta0 lam 0
  set R := c₀ / lam
  have hc₀_nonneg : 0 ≤ c₀ := by
    rw [show c₀ = reducedTLSCost X y beta0 lam 0 from rfl, reducedTLSCost_def]
    exact add_nonneg (div_nonneg (vecL2NormSq_nonneg _) (one_add_vecL2NormSq_pos _).le)
      (mul_nonneg hlam.le (vecL1Norm_nonneg _))
  have hR_nonneg : 0 ≤ R := div_nonneg hc₀_nonneg hlam.le
  have h0_mem : (0 : κ → ℝ) ∈ Metric.closedBall (0 : κ → ℝ) R := by
    simpa [Metric.mem_closedBall, dist_self] using hR_nonneg
  have hcomp : IsCompact (Metric.closedBall (0 : κ → ℝ) R) := isCompact_closedBall 0 R
  rcases hcomp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_reducedTLSCost X y beta0 lam).continuousOn
    with ⟨betaHat, _, hmin⟩
  refine ⟨betaHat, fun beta ↦ ?_⟩
  by_cases hmem : beta ∈ Metric.closedBall (0 : κ → ℝ) R
  · exact hmin hmem
  · have hnorm_gt : R < ‖beta‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hmem
    have hnorm_le_l1 : ‖beta‖ ≤ vecL1Norm beta := by
      rw [pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg beta)]
      intro j
      rw [Real.norm_eq_abs, vecL1Norm_def]
      exact single_le_sum (fun k _ ↦ abs_nonneg (beta k)) (mem_univ j)
    have hcost_ge : c₀ ≤ reducedTLSCost X y beta0 lam beta := by
      have h1 : c₀ ≤ lam * ‖beta‖ := by
        have hlt : c₀ < lam * ‖beta‖ := by
          calc
            c₀ = lam * R := by
              dsimp only [R]
              field_simp [hlam.ne']
            _ < lam * ‖beta‖ := mul_lt_mul_of_pos_left hnorm_gt hlam
        exact hlt.le
      have h2 : lam * ‖beta‖ ≤ lam * vecL1Norm beta :=
        mul_le_mul_of_nonneg_left hnorm_le_l1 hlam.le
      have h3 : lam * vecL1Norm beta ≤ reducedTLSCost X y beta0 lam beta := by
        rw [reducedTLSCost_def]
        linarith [div_nonneg (vecL2NormSq_nonneg (X *ᵥ (beta0 + beta) - y))
          (one_add_vecL2NormSq_pos (beta0 + beta)).le]
      exact le_trans h1 (le_trans h2 h3)
    exact le_trans (hmin h0_mem) hcost_ge

/-- Non-vacuity / existence of a global minimizer for the constrained sparse TLS Problem (P.1):
for every $\lambda > 0$, Problem (P.1) admits a global minimizer
$(\hat{\Delta y}, \hat{\Delta X}, \hat{\beta})$. -/
theorem exists_isSparseTLSMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ deltaYHat deltaXHat betaHat,
      IsSparseTLSMinimizer X y beta0 lam deltaYHat deltaXHat betaHat := by
  rcases exists_isReducedTLSMinimizer X y beta0 hlam with ⟨betaHat, hmin⟩
  rcases (exists_sparseTLS_min_iff_reducedTLS_isMin X y beta0 lam betaHat).mpr hmin with
    ⟨deltaYHat, deltaXHat, h⟩
  exact ⟨deltaYHat, deltaXHat, betaHat, h⟩

/-- The unconstrained sparse TLS objective function in Equation (10)
is non-convex for every regularization parameter $\lambda \in \mathbb{R}$ (in particular for all
$\lambda > 0$; Section IV, lines 731, 749, and Section VI, line 868). -/
theorem not_convexOn_reducedTLSCost (lam : ℝ) :
    ¬ConvexOn ℝ Set.univ
      (reducedTLSCost (1 : Matrix Unit Unit ℝ) (0 : Unit → ℝ) (0 : Unit → ℝ) lam) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (fun _ : Unit ↦ (1 : ℝ)))
    (Set.mem_univ (fun _ : Unit ↦ (3 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • (fun _ : Unit ↦ (1 : ℝ)) +
      (1 / 2 : ℝ) • (fun _ : Unit ↦ (3 : ℝ)) = (fun _ : Unit ↦ (2 : ℝ)) := by
    ext ⟨⟩; norm_num
  rw [hcomb] at hmid
  have val1 : reducedTLSCost (1 : Matrix Unit Unit ℝ) 0 0 lam (fun _ ↦ 1) = 1 / 2 + lam := by
    simp [reducedTLSCost_def, vecL2NormSq_def, vecL1Norm_def]
    ring
  have val3 : reducedTLSCost (1 : Matrix Unit Unit ℝ) 0 0 lam (fun _ ↦ 3) = 9 / 10 + 3 * lam := by
    simp [reducedTLSCost_def, vecL2NormSq_def, vecL1Norm_def]
    norm_num
    ring
  have val2 : reducedTLSCost (1 : Matrix Unit Unit ℝ) 0 0 lam (fun _ ↦ 2) = 4 / 5 + 2 * lam := by
    simp [reducedTLSCost_def, vecL2NormSq_def, vecL1Norm_def]
    norm_num
    ring
  rw [val1, val3, val2] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-! ### 4. $\ell_1$-Regularized Least Squares: The LASSO Estimator (Subsection IV-A) -/

/-- When the design error $\Delta X$ vanishes ($\Delta X = 0$), the compact EIV constraint
$y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$ reduces to the linear regression model Equation
(12) (`\label{eq: compact EIV2}`, line 740): $y - X \beta_0 = X \beta - \Delta y$. -/
theorem zero_designError_eiv_iff {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (deltaY : ι → ℝ) (beta : κ → ℝ) :
    IsTLSFeasible X y beta0 deltaY 0 beta ↔
      y - X *ᵥ beta0 = X *ᵥ beta - deltaY := by
  rw [isTLSFeasible_iff, add_zero, mulVec_add]
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- The $\ell_1$-regularized least-squares (LASSO) objective function in Problem (P.2), Equation
(13) (`\label{eq: LASSO estimator}`, line 745):
$$\frac{1}{2} \|y - X \beta_0 - X \beta\|_2^2 + \lambda \|\beta\|_1.$$ -/
noncomputable def lassoCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2NormSq (y - X *ᵥ beta0 - X *ᵥ beta) + lam * vecL1Norm beta

theorem lassoCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) :
    lassoCost X y beta0 lam beta =
      (1 / 2 : ℝ) * vecL2NormSq (y - X *ᵥ beta0 - X *ᵥ beta) + lam * vecL1Norm beta := by rfl

/-- Exact bridge to canonical `Optimization.weightedLassoObj` with response $y - X \beta_0$ and
uniform regularization weight $\lambda$. -/
theorem lassoCost_eq_weightedLassoObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) :
    lassoCost X y beta0 lam beta =
      weightedLassoObj X (y - X *ᵥ beta0) (fun _ : κ ↦ lam) beta := by
  rw [lassoCost_def, weightedLassoObj_def, vecL1Norm_def, mul_sum]

theorem lassoCost_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (beta : κ → ℝ) :
    0 ≤ lassoCost X y beta0 lam beta := by
  rw [lassoCost_eq_weightedLassoObj]
  exact weightedLassoObj_nonneg (fun _ ↦ hlam) beta

/-- Setting $\Delta X = 0$ and $\Delta y = X(\beta_0 + \beta) - y$ in the Problem (P.1) objective
with regularization parameter $2 \lambda$ yields $2$ times the LASSO objective Equation (13). -/
theorem sparseTLSCost_zero_deltaX_eq_two_mul_lassoCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (beta : κ → ℝ) :
    sparseTLSCost (2 * lam) (X *ᵥ (beta0 + beta) - y) 0 beta =
      2 * lassoCost X y beta0 lam beta := by
  rw [sparseTLSCost_def, lassoCost_def, frobeniusNormSq_zero, add_zero]
  have hres : X *ᵥ (beta0 + beta) - y = -(y - X *ᵥ beta0 - X *ᵥ beta) := by
    rw [mulVec_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hres, vecL2NormSq_neg]
  ring

/-- The LASSO optimization Problem (P.2) in Equation (13) is convex
on $\mathbb{R}^\kappa$ for every $\lambda \ge 0$ (Subsection IV-A, line 749: "Unlike the
optimization problems we have seen thus far, (P.2) is a convex problem"). -/
theorem convexOn_lassoCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoCost X y beta0 lam) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ a b ha hb hab ↦ ?_⟩
  simp only [lassoCost_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hquad_coord : ∀ i : ι,
      ((y - X *ᵥ beta0 - X *ᵥ (a • b₁ + b • b₂)) i) ^ 2 ≤
        a * ((y - X *ᵥ beta0 - X *ᵥ b₁) i) ^ 2 +
          b * ((y - X *ᵥ beta0 - X *ᵥ b₂) i) ^ 2 := by
    intro i
    set r₁ := (y - X *ᵥ beta0 - X *ᵥ b₁) i
    set r₂ := (y - X *ᵥ beta0 - X *ᵥ b₂) i
    have hlin : (y - X *ᵥ beta0 - X *ᵥ (a • b₁ + b • b₂)) i = a * r₁ + b * r₂ := by
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r₁, r₂]
      rw [hb_eq]
      ring
    rw [hlin]
    have hdiff : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 =
        a * b * (r₁ - r₂) ^ 2 := by
      rw [hb_eq]
      ring
    have hge : 0 ≤ a * b * (r₁ - r₂) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hquad : vecL2NormSq (y - X *ᵥ beta0 - X *ᵥ (a • b₁ + b • b₂)) ≤
      a * vecL2NormSq (y - X *ᵥ beta0 - X *ᵥ b₁) +
        b * vecL2NormSq (y - X *ᵥ beta0 - X *ᵥ b₂) := by
    simp only [vecL2NormSq_def, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ hquad_coord i
  have hl1 : vecL1Norm (a • b₁ + b • b₂) ≤ a * vecL1Norm b₁ + b * vecL1Norm b₂ := by
    calc
      vecL1Norm (a • b₁ + b • b₂)
        ≤ vecL1Norm (a • b₁) + vecL1Norm (b • b₂) := vecL1Norm_add_le _ _
      _ = |a| * vecL1Norm b₁ + |b| * vecL1Norm b₂ := by
        rw [vecL1Norm_smul, vecL1Norm_smul]
      _ = a * vecL1Norm b₁ + b * vecL1Norm b₂ := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

/-- Predicate characterizing a global minimizer $\hat{\beta}$ of the LASSO Problem (P.2) in
Equation (13) (`\label{eq: LASSO estimator}`, line 745). -/
def IsLASSOMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (betaHat : κ → ℝ) : Prop :=
  ∀ beta : κ → ℝ, lassoCost X y beta0 lam betaHat ≤ lassoCost X y beta0 lam beta

/-- Equivalence between `IsLASSOMinimizer` and canonical `Optimization.IsWeightedLassoMin`. -/
theorem isLASSOMinimizer_iff_isWeightedLassoMin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) (lam : ℝ) (betaHat : κ → ℝ) :
    IsLASSOMinimizer X y beta0 lam betaHat ↔
      IsWeightedLassoMin X (y - X *ᵥ beta0) (fun _ : κ ↦ lam) betaHat := by
  rw [isWeightedLassoMin_iff]
  simp_rw [IsLASSOMinimizer, lassoCost_eq_weightedLassoObj]

/-- Existence of a global LASSO minimizer for Problem (P.2) for every $\lambda > 0$, directly via
`Optimization.exists_isWeightedLassoMin`. -/
theorem exists_isLASSOMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 : κ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ betaHat : κ → ℝ, IsLASSOMinimizer X y beta0 lam betaHat := by
  rcases exists_isWeightedLassoMin (A := X) (y := y - X *ᵥ beta0) (w := fun _ : κ ↦ lam)
    (fun _ ↦ hlam) with ⟨betaHat, hmin⟩
  exact ⟨betaHat, (isLASSOMinimizer_iff_isWeightedLassoMin X y beta0 lam betaHat).mpr hmin⟩

/-- In the noiseless limit ($\Delta X = 0$, $\Delta y = 0$, $\lambda = 0$), the true parameter
change $\beta^*$ satisfying $y = X(\beta_0 + \beta^*)$ is a global minimizer of both the
unconstrained sparse TLS objective Equation (10) and the LASSO objective Equation (13) with optimal
cost $0$. -/
theorem isLASSOMinimizer_of_noiseless {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (beta0 betaStar : κ → ℝ)
    (hy : y = X *ᵥ (beta0 + betaStar)) :
    IsLASSOMinimizer X y beta0 0 betaStar ∧
      IsReducedTLSMinimizer X y beta0 0 betaStar := by
  have hres0 : y - X *ᵥ beta0 - X *ᵥ betaStar = 0 := by
    rw [hy, mulVec_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    ring
  have hres0' : X *ᵥ (beta0 + betaStar) - y = 0 := by
    rw [hy, sub_self]
  constructor
  · intro beta
    rw [lassoCost_def, hres0, vecL2NormSq_zero, mul_zero, zero_mul, add_zero]
    exact lassoCost_nonneg X y beta0 le_rfl beta
  · intro beta
    rw [reducedTLSCost_def, hres0', vecL2NormSq_zero, zero_div, zero_mul, add_zero]
    rw [reducedTLSCost_def, zero_mul, add_zero]
    exact div_nonneg (vecL2NormSq_nonneg _) (one_add_vecL2NormSq_pos _).le

end Papers.arxiv_2409_08304
