module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ryner, Jan Kronqvist, Johan
   Karlsson, "A cutting plane algorithm for globally solving low dimensional k-means clustering
   problems", arXiv:2402.13595 (v1), https://arxiv.org/abs/2402.13595v1. Original paper
   copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2402_13595.Formulation

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LP Basis Sensitivity, Linearized Local Search, and Least-Squares Outer Approximation

This module formalizes standard-form linear programming sensitivity analysis for tight cutting
planes, first-order necessary optimality conditions and iterative linearized local search, and
Frobenius least-squares projection cuts with sequential-compactness convergence for low-dimensional
$k$-means clustering under standard Lean axioms.

## Main declarations

- Standard-form LP encoding: `vecMat`, `packStdLp`, `stdLpMatrix`, `stdLpRhs`, `stdLpCost`,
  `stdLpCostLift`, `isPrimalFeasible_stdLp_iff`,
  `exists_slack_isPrimalFeasible_iff_mem_relaxedAssignmentSet`, `dotProduct_stdLpCost_packStdLp`
- Basis sensitivity and tight cuts: `basisSelectMat`, `nonbasisSelectMat`, `basisDualVec`,
  `nonbasisReducedCost`, `isPrimalOptimal_of_nonneg_nonbasisReducedCost`,
  `eq_of_pos_nonbasisReducedCost`, `not_isPrimalOptimal_of_neg_reducedCost`,
  `reducedCostMatrix`, `reducedCostSensitivityOp`, `nonbasisReducedCost_stdLp_eq_mulVec`,
  `IsTightCutPerturbation`, `isMinOn_perturbed_of_nonneg_nonbasisReducedCost`,
  `frobInner_perturbed_sub_nonneg_of_nonneg_nonbasisReducedCost`, `assignmentBasis`
- Stationary assignments and local search: `IsStationaryAssignment`,
  `isStationaryAssignment_of_isLocalMinOn`, `IsLocalSearchStep`,
  `concaveAssignObj_le_of_isLocalSearchStep`, `antitone_concaveAssignObj_of_localSearch`,
  `exists_isStationaryAssignment_of_binary_localSearch`
- Least-squares projection and convergence: `IsLeastSquaresProj`, `existsUnique_isLeastSquaresProj`,
  `isLeastSquaresProj_iff_frobInner_le_zero`, `SatisfiesLeastSquaresCut`,
  `frobNorm_sub_ge_of_satisfiesLeastSquaresCut`, `tendsto_leastSquares_projDist_zero`,
  `tendsto_leastSquares_gap_zero`, `tendsto_leastSquares_optVal`

## Source correspondence

Formalizes `k-means.tex` (`arXiv:2402.13595v1`):
- Section 4.6 ("Tight constraints", lines 399–442): standard-form LP encoding of Eq. (11), basic
  dual multipliers and reduced costs, basic optimality and uniqueness,
  suboptimality under negative reduced-cost perturbations, sensitivity operator $V$, canonical
  binary-assignment basis, and tight-cut validity and co-optimality under cost perturbations.
- Section 4.7 ("Local optimum", lines 443–454): first-order stationary assignment optimality,
  linearized local search, monotone and strict descent, finite binary termination, and valid cuts.
- Section 4.8 ("Least squares approximation", lines 456–469): Frobenius projection onto
  $\mathcal{F}$, separating hyperplane characterization, zero-distance global optimality, strict
  separation and Pythagorean lower bound, and sequential-compactness convergence.

## Formalization Notes

In Section 4.6, the standard-form cost display writes $c = -(\mathrm{vec}(\mathcal{X}^T A_N); 0_k)$
under $A_N = -\mathcal{D}_N$, whereas the sensitivity formula writes $s_{B'} = V \mathrm{vec}(A_N)$
without the minus sign and displays the zero block of $\binom{I_k \otimes \mathcal{X}^T}{0}$ with
transposed subscript $0_{(m+1)k,k}$ instead of $0_{k,(d+1)k}$. Defining `stdLpCost X D` directly
for minimizing $\langle D, \mathcal{X}\Gamma\rangle$ gives $s_{B'}(D) = V \mathrm{vec}(D)$ with
exact dimensions, while `stdLpCost_neg` recovers the negated sign for $D = -A_N$.
-/

@[expose] public section

namespace Papers.arxiv_2402_13595

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius Kronecker Topology

private lemma sum_ite_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ℝ) :
    (∑ b : ι, (if a = b then (1 : ℝ) else 0) * g b) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma sum_ite_eq_mul' {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ℝ) :
    (∑ b : ι, (if b = a then (1 : ℝ) else 0) * g b) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-! ### Standard-form LP encoding of the assignment subproblem -/

section StandardFormEncoding

/-- Column-major vectorization $\mathrm{vec}(M)$ stacking columns $1, \dots, n$ of an $m \times n$
real matrix into a vector indexed by `Fin n × Fin m`. -/
def vecMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Fin n × Fin m → ℝ := fun p ↦ M p.2 p.1
lemma vecMat_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : vecMat M = fun p ↦ M p.2 p.1 := rfl
@[simp, grind =] lemma vecMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin n × Fin m) :
    vecMat M p = M p.2 p.1 := rfl
@[simp, grind =] lemma vecMat_zero {m n : ℕ} : vecMat (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := rfl
@[simp, grind =] lemma vecMat_add {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    vecMat (M₁ + M₂) = vecMat M₁ + vecMat M₂ := rfl
@[simp, grind =] lemma vecMat_sub {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    vecMat (M₁ - M₂) = vecMat M₁ - vecMat M₂ := rfl
@[simp, grind =] lemma vecMat_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecMat (-M) = -vecMat M := rfl
@[simp, grind =] lemma vecMat_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    vecMat (c • M) = c • vecMat M := rfl

/-- Injectivity of column-major vectorization `vecMat`. -/
theorem vecMat_injective {m n : ℕ} :
    Function.Injective (vecMat : Matrix (Fin m) (Fin n) ℝ → Fin n × Fin m → ℝ) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun h (j, i)

/-- Euclidean dot product of vectorized matrices coincides with `frobInner`. -/
theorem dotProduct_vecMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    vecMat A ⬝ᵥ vecMat B = frobInner A B := by
  change (∑ p : Fin n × Fin m, A p.2 p.1 * B p.2 p.1) = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Kronecker mixed-product identity $(I_n \otimes P)\,\mathrm{vec}(M) = \mathrm{vec}(P M)$. -/
theorem kronecker_one_left_mulVec_vecMat {l m n : ℕ} (P : Matrix (Fin l) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ P) *ᵥ vecMat M = vecMat (P * M) := by
  ext ⟨j, r⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, vecMat_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Packs $\Gamma \in \mathbb{R}^{n\times k}$ and slack $x_s \in \mathbb{R}^k$ into
$x = (\mathrm{vec}(\Gamma); x_s)$. -/
def packStdLp {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ) :
    (Fin k × Fin n) ⊕ Fin k → ℝ := Sum.elim (vecMat Γ) xs
lemma packStdLp_def {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ) :
    packStdLp Γ xs = Sum.elim (vecMat Γ) xs := rfl
@[simp, grind =] lemma packStdLp_inl {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ)
    (p : Fin k × Fin n) : packStdLp Γ xs (Sum.inl p) = Γ p.2 p.1 := rfl
@[simp, grind =] lemma packStdLp_inr {n k : ℕ} (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ)
    (j : Fin k) : packStdLp Γ xs (Sum.inr j) = xs j := rfl

/-- Standard-form LP constraint matrix with Kronecker blocks $\mathbf{1}_k^T \otimes I_n$, $0$,
$I_k \otimes \mathbf{1}_n^T$, and $-I_k$. -/
def stdLpMatrix (n k : ℕ) : Matrix (Fin n ⊕ Fin k) ((Fin k × Fin n) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (((Matrix.of fun (_ : Fin 1) (_ : Fin k) ↦ (1 : ℝ)) ⊗ₖ
      (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id) 0
    (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ))).submatrix (fun j ↦ (j, 0)) id)
    (-(1 : Matrix (Fin k) (Fin k) ℝ))

lemma stdLpMatrix_def (n k : ℕ) :
    stdLpMatrix n k = Matrix.fromBlocks
      (((Matrix.of fun (_ : Fin 1) (_ : Fin k) ↦ (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id) 0
      (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ
        (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ))).submatrix (fun j ↦ (j, 0)) id)
      (-(1 : Matrix (Fin k) (Fin k) ℝ)) := rfl

@[simp, grind =] lemma stdLpMatrix_toBlocks₁₁ (n k : ℕ) :
    (stdLpMatrix n k).toBlocks₁₁ = (((Matrix.of fun (_ : Fin 1) (_ : Fin k) ↦ (1 : ℝ)) ⊗ₖ
      (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun i ↦ (0, i)) id) := rfl
@[simp, grind =] lemma stdLpMatrix_toBlocks₁₂ (n k : ℕ) : (stdLpMatrix n k).toBlocks₁₂ = 0 := rfl
@[simp, grind =] lemma stdLpMatrix_toBlocks₂₁ (n k : ℕ) :
    (stdLpMatrix n k).toBlocks₂₁ = (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ))).submatrix (fun j ↦ (j, 0)) id) := rfl
@[simp, grind =] lemma stdLpMatrix_toBlocks₂₂ (n k : ℕ) :
    (stdLpMatrix n k).toBlocks₂₂ = -(1 : Matrix (Fin k) (Fin k) ℝ) := rfl
@[simp, grind =] lemma stdLpMatrix_inl_inl {n k : ℕ} (i : Fin n) (p : Fin k × Fin n) :
    stdLpMatrix n k (Sum.inl i) (Sum.inl p) = if i = p.2 then 1 else 0 := by
  simp [stdLpMatrix, Matrix.one_apply]
@[simp, grind =] lemma stdLpMatrix_inl_inr {n k : ℕ} (i : Fin n) (j : Fin k) :
    stdLpMatrix n k (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma stdLpMatrix_inr_inl {n k : ℕ} (j : Fin k) (p : Fin k × Fin n) :
    stdLpMatrix n k (Sum.inr j) (Sum.inl p) = if j = p.1 then 1 else 0 := by
  simp [stdLpMatrix, Matrix.one_apply]
@[simp, grind =] lemma stdLpMatrix_inr_inr {n k : ℕ} (j j' : Fin k) :
    stdLpMatrix n k (Sum.inr j) (Sum.inr j') = -(if j = j' then (1 : ℝ) else 0) := by
  simp [stdLpMatrix, Matrix.one_apply]

/-- Top block of `stdLpMatrix n k *ᵥ packStdLp Γ xs` evaluates to `rowSum Γ`. -/
@[simp, grind =] theorem stdLpMatrix_mulVec_packStdLp_inl {n k : ℕ}
    (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ) (i : Fin n) :
    (stdLpMatrix n k *ᵥ packStdLp Γ xs) (Sum.inl i) = rowSum Γ i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stdLpMatrix_inl_inl, packStdLp_inl,
    stdLpMatrix_inl_inr, packStdLp_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type, rowSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ sum_ite_eq_mul i (fun i' ↦ Γ i' j)

/-- Bottom block of `stdLpMatrix n k *ᵥ packStdLp Γ xs` evaluates to `colSum Γ j - xs j`. -/
@[simp, grind =] theorem stdLpMatrix_mulVec_packStdLp_inr {n k : ℕ}
    (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ) (j : Fin k) :
    (stdLpMatrix n k *ᵥ packStdLp Γ xs) (Sum.inr j) = colSum Γ j - xs j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stdLpMatrix_inr_inl, packStdLp_inl,
    stdLpMatrix_inr_inr, packStdLp_inr, Fintype.sum_prod_type, colSum_def]
  have h1 : (∑ j' : Fin k, ∑ i : Fin n, (if j = j' then (1 : ℝ) else 0) * Γ i j') =
      ∑ i : Fin n, Γ i j := by
    simp_rw [← Finset.mul_sum]; exact sum_ite_eq_mul j (fun j' ↦ ∑ i : Fin n, Γ i j')
  have h2 : (∑ j' : Fin k, -(if j = j' then (1 : ℝ) else 0) * xs j') = -xs j := by
    simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]; exact congrArg Neg.neg (sum_ite_eq_mul j xs)
  rw [h1, h2, sub_eq_add_neg]

/-- Standard-form LP right-hand side vector $b = (\mathbf{1}_n; \mathbf{1}_k)$. -/
def stdLpRhs (n k : ℕ) : Fin n ⊕ Fin k → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
lemma stdLpRhs_def (n k : ℕ) :
    stdLpRhs n k = Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin k ↦ (1 : ℝ)) := rfl
@[simp, grind =] lemma stdLpRhs_inl {n k : ℕ} (i : Fin n) : stdLpRhs n k (Sum.inl i) = 1 := rfl
@[simp, grind =] lemma stdLpRhs_inr {n k : ℕ} (j : Fin k) : stdLpRhs n k (Sum.inr j) = 1 := rfl

/-- Standard-form LP cost vector $c = (\mathrm{vec}(\mathcal{X}^T D); 0_k)$. -/
def stdLpCost {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) : (Fin k × Fin n) ⊕ Fin k → ℝ :=
  Sum.elim (vecMat ((liftedData X)ᵀ * D)) 0
lemma stdLpCost_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    stdLpCost X D = Sum.elim (vecMat ((liftedData X)ᵀ * D)) 0 := rfl
@[simp, grind =] lemma stdLpCost_inl {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) (p : Fin k × Fin n) :
    stdLpCost X D (Sum.inl p) = ((liftedData X)ᵀ * D) p.2 p.1 := rfl
@[simp, grind =] lemma stdLpCost_inr {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) (j : Fin k) : stdLpCost X D (Sum.inr j) = 0 := rfl

/-- Additivity of `stdLpCost X` in `D`. -/
theorem stdLpCost_add {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D₁ D₂ : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    stdLpCost X (D₁ + D₂) = stdLpCost X D₁ + stdLpCost X D₂ := by
  ext q; cases q <;> simp [Matrix.mul_add]

/-- Scalar homogeneity of `stdLpCost X` in `D`. -/
theorem stdLpCost_smul {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (c : ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) : stdLpCost X (c • D) = c • stdLpCost X D := by
  ext q; cases q <;> simp [Matrix.mul_smul]

/-- Negated-normal sign relation `stdLpCost X (-A_N) = -stdLpCost X A_N`. -/
theorem stdLpCost_neg {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (A_N : Matrix (Fin (d + 1)) (Fin k) ℝ) : stdLpCost X (-A_N) = -stdLpCost X A_N := by
  ext q; cases q <;> simp

/-- Vertical Kronecker cost-lifting matrix $\binom{I_k \otimes \mathcal{X}^T}{0}$. -/
def stdLpCostLift {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix ((Fin k × Fin n) ⊕ Fin k) (Fin k × Fin (d + 1)) ℝ :=
  Matrix.of (Sum.elim ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ (liftedData X)ᵀ)
    (0 : Matrix (Fin k) (Fin k × Fin (d + 1)) ℝ))
lemma stdLpCostLift_def {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    stdLpCostLift X = Matrix.of (Sum.elim ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ (liftedData X)ᵀ)
      (0 : Matrix (Fin k) (Fin k × Fin (d + 1)) ℝ)) := rfl

/-- Applying `stdLpCostLift X` to `vecMat D` produces `stdLpCost X D`. -/
@[simp, grind =] theorem stdLpCostLift_mulVec_vecMat {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) : stdLpCostLift X *ᵥ vecMat D = stdLpCost X D := by
  ext (p | j)
  · change (((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ (liftedData X)ᵀ) *ᵥ vecMat D) p =
      stdLpCost X D (Sum.inl p)
    rw [kronecker_one_left_mulVec_vecMat]; rfl
  · change (∑ p : Fin k × Fin (d + 1), (0 : ℝ) * vecMat D p) = 0; simp

/-- Exact LP objective identity for `stdLpCost X D` and `packStdLp Γ xs`. -/
theorem dotProduct_stdLpCost_packStdLp {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ) :
    stdLpCost X D ⬝ᵥ packStdLp Γ xs = frobInner D (liftedData X * Γ) := by
  rw [stdLpCost, packStdLp, Matrix.dotProduct_block]
  have hcomp1 : Sum.elim (vecMat ((liftedData X)ᵀ * D)) (0 : Fin k → ℝ) ∘ Sum.inl =
      vecMat ((liftedData X)ᵀ * D) := rfl
  have hcomp2 : Sum.elim (vecMat Γ) xs ∘ Sum.inl = vecMat Γ := rfl
  have hcomp3 : Sum.elim (vecMat ((liftedData X)ᵀ * D)) (0 : Fin k → ℝ) ∘ Sum.inr = 0 := rfl
  rw [hcomp1, hcomp2, hcomp3, zero_dotProduct, add_zero, dotProduct_vecMat, frobInner_mul_right]

/-- Primal feasibility of `packStdLp Γ xs` iff `Γ ∈ relaxedAssignmentSet n k` and
`xs = fun j ↦ colSum Γ j - 1`. -/
theorem isPrimalFeasible_stdLp_iff {n k : ℕ} {Γ : Matrix (Fin n) (Fin k) ℝ} {xs : Fin k → ℝ} :
    LinearProgramming.IsPrimalFeasible (stdLpMatrix n k) (stdLpRhs n k) (packStdLp Γ xs) ↔
      Γ ∈ relaxedAssignmentSet n k ∧ xs = fun j ↦ colSum Γ j - 1 := by
  rw [LinearProgramming.isPrimalFeasible_iff, relaxedAssignmentSet_def,
    mem_relaxedMinSizeAssignmentSet_iff_nonneg]; simp only [Nat.cast_one]
  constructor
  · rintro ⟨heq, hnonneg⟩
    have hrow : ∀ i, rowSum Γ i = 1 := fun i ↦ by simpa using congrFun heq (Sum.inl i)
    have hxs_eq : ∀ j, colSum Γ j - xs j = 1 := fun j ↦ by simpa using congrFun heq (Sum.inr j)
    have hΓ0 : ∀ i j, 0 ≤ Γ i j := fun i j ↦ by simpa using hnonneg (Sum.inl (j, i))
    have hxs0 : ∀ j, 0 ≤ xs j := fun j ↦ by simpa using hnonneg (Sum.inr j)
    exact ⟨⟨hΓ0, hrow, fun j ↦ by linarith [hxs_eq j, hxs0 j]⟩,
      funext fun j ↦ by linarith [hxs_eq j]⟩
  · rintro ⟨⟨hΓ0, hrow, hcol⟩, rfl⟩
    refine ⟨funext fun r ↦ ?_, fun q ↦ ?_⟩
    · cases r with | inl i => simp [hrow i] | inr j => simp
    · cases q with
      | inl p => simpa using hΓ0 p.2 p.1
      | inr j => simp only [packStdLp_inr]; linarith [hcol j]

/-- Projecting out `xs` identifies LP primal feasibility with `relaxedAssignmentSet n k`. -/
theorem exists_slack_isPrimalFeasible_iff_mem_relaxedAssignmentSet {n k : ℕ}
    {Γ : Matrix (Fin n) (Fin k) ℝ} :
    (∃ xs, LinearProgramming.IsPrimalFeasible (stdLpMatrix n k) (stdLpRhs n k)
      (packStdLp Γ xs)) ↔ Γ ∈ relaxedAssignmentSet n k := by
  simp_rw [isPrimalFeasible_stdLp_iff]
  exact ⟨fun ⟨_, hΓ, _⟩ ↦ hΓ, fun hΓ ↦ ⟨fun j ↦ colSum Γ j - 1, hΓ, rfl⟩⟩

private lemma exists_packStdLp_eq {n k : ℕ} (x : (Fin k × Fin n) ⊕ Fin k → ℝ) :
    ∃ (Γ : Matrix (Fin n) (Fin k) ℝ) (xs : Fin k → ℝ), packStdLp Γ xs = x :=
  ⟨Matrix.of fun i j ↦ x (Sum.inl (j, i)), fun j ↦ x (Sum.inr j), by ext q; cases q <;> rfl⟩

/-- LP primal optimality of `packStdLp Γ xs` iff `Γ` minimizes `frobInner D (liftedData X * ·)`
over `relaxedAssignmentSet n k`. -/
theorem isPrimalOptimal_stdLp_iff {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (D : Matrix (Fin (d + 1)) (Fin k) ℝ) {Γ : Matrix (Fin n) (Fin k) ℝ} {xs : Fin k → ℝ} :
    LinearProgramming.IsPrimalOptimal (stdLpMatrix n k) (stdLpRhs n k) (stdLpCost X D)
      (packStdLp Γ xs) ↔ Γ ∈ relaxedAssignmentSet n k ∧ xs = (fun j ↦ colSum Γ j - 1) ∧
        IsMinOn (fun Γ' ↦ frobInner D (liftedData X * Γ')) (relaxedAssignmentSet n k) Γ := by
  rw [LinearProgramming.isPrimalOptimal_iff, isPrimalFeasible_stdLp_iff]
  refine ⟨fun ⟨⟨hΓ, hxs⟩, hopt⟩ ↦ ⟨hΓ, hxs, fun Γ' hΓ' ↦ ?_⟩,
    fun ⟨hΓ, hxs, hmin⟩ ↦ ⟨⟨hΓ, hxs⟩, fun x' hx' ↦ ?_⟩⟩
  · simpa [dotProduct_stdLpCost_packStdLp] using hopt _ (isPrimalFeasible_stdLp_iff.mpr ⟨hΓ', rfl⟩)
  · obtain ⟨Γ', xs', rfl⟩ := exists_packStdLp_eq x'
    simpa [dotProduct_stdLpCost_packStdLp] using hmin (isPrimalFeasible_stdLp_iff.mp hx').1

end StandardFormEncoding

/-! ### Basis reduced costs, sensitivity operator, and tight cutting planes -/

section BasisSensitivityAndTightCuts

/-- Basis row-selection matrix $J_B$ for `e : m ⊕ r ≃ v`. -/
def basisSelectMat {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v) : Matrix m v ℝ :=
  Matrix.of fun i j ↦ if e (Sum.inl i) = j then 1 else 0
lemma basisSelectMat_def {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v) :
    basisSelectMat e = Matrix.of fun i j ↦ if e (Sum.inl i) = j then 1 else 0 := rfl
@[simp, grind =] lemma basisSelectMat_apply {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v)
    (i : m) (j : v) : basisSelectMat e i j = if e (Sum.inl i) = j then 1 else 0 := rfl
/-- Entry $(J_B)_{i,j}$ equals `1` if and only if $e(\mathrm{inl}(i)) = j$. -/
theorem basisSelectMat_eq_one_iff {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v) (i : m) (j : v) :
    basisSelectMat e i j = 1 ↔ e (Sum.inl i) = j := by
  simp only [basisSelectMat_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma basisSelectMat_mulVec_apply {m r v : Type*} [Fintype v] [DecidableEq v]
    (e : m ⊕ r ≃ v) (x : v → ℝ) (i : m) : (basisSelectMat e *ᵥ x) i = x (e (Sum.inl i)) := by
  simp [basisSelectMat, Matrix.mulVec, dotProduct]

/-- Nonbasic row-selection matrix $J_{B'}$ for `e : m ⊕ r ≃ v`. -/
def nonbasisSelectMat {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v) : Matrix r v ℝ :=
  Matrix.of fun q j ↦ if e (Sum.inr q) = j then 1 else 0
lemma nonbasisSelectMat_def {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v) :
    nonbasisSelectMat e = Matrix.of fun q j ↦ if e (Sum.inr q) = j then 1 else 0 := rfl
@[simp, grind =] lemma nonbasisSelectMat_apply {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v)
    (q : r) (j : v) : nonbasisSelectMat e q j = if e (Sum.inr q) = j then 1 else 0 := rfl
/-- Entry $(J_{B'})_{q,j}$ equals `1` if and only if $e(\mathrm{inr}(q)) = j$. -/
theorem nonbasisSelectMat_eq_one_iff {m r v : Type*} [DecidableEq v] (e : m ⊕ r ≃ v)
    (q : r) (j : v) : nonbasisSelectMat e q j = 1 ↔ e (Sum.inr q) = j := by
  simp only [nonbasisSelectMat_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma nonbasisSelectMat_mulVec_apply {m r v : Type*} [Fintype v] [DecidableEq v]
    (e : m ⊕ r ≃ v) (x : v → ℝ) (q : r) : (nonbasisSelectMat e *ᵥ x) q = x (e (Sum.inr q)) := by
  simp [nonbasisSelectMat, Matrix.mulVec, dotProduct]

private lemma mulVec_decomp_basis {m r v : Type*} [Fintype m] [Fintype r] [Fintype v]
    [DecidableEq v] (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (x : v → ℝ) :
    A *ᵥ x = A.submatrix id (e ∘ Sum.inl) *ᵥ (basisSelectMat e *ᵥ x) +
      A.submatrix id (e ∘ Sum.inr) *ᵥ (nonbasisSelectMat e *ᵥ x) := by
  ext i; rw [Pi.add_apply, funext (basisSelectMat_mulVec_apply e x),
    funext (nonbasisSelectMat_mulVec_apply e x)]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  rw [← e.sum_comp (fun j ↦ A i j * x j), Fintype.sum_sum_type]

private lemma dotProduct_decomp_basis {m r v : Type*} [Fintype m] [Fintype r] [Fintype v]
    [DecidableEq v] (e : m ⊕ r ≃ v) (u w : v → ℝ) :
    u ⬝ᵥ w = (basisSelectMat e *ᵥ u) ⬝ᵥ (basisSelectMat e *ᵥ w) +
      (nonbasisSelectMat e *ᵥ u) ⬝ᵥ (nonbasisSelectMat e *ᵥ w) := by
  simp only [dotProduct, basisSelectMat_mulVec_apply, nonbasisSelectMat_mulVec_apply]
  rw [← e.sum_comp (fun j ↦ u j * w j), Fintype.sum_sum_type]

section GeneralBasisLP

variable {m r v : Type*} [Fintype m] [DecidableEq m] [Fintype v] [DecidableEq v]

/-- Basic dual multiplier vector $y = (A_B^T)^{-1} c_B$ associated with basis `e : m ⊕ r ≃ v`. -/
noncomputable def basisDualVec (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ) : m → ℝ :=
  ((A.submatrix id (e ∘ Sum.inl))ᵀ)⁻¹ *ᵥ (basisSelectMat e *ᵥ c)
lemma basisDualVec_def (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ) :
    basisDualVec A e c = ((A.submatrix id (e ∘ Sum.inl))ᵀ)⁻¹ *ᵥ (basisSelectMat e *ᵥ c) := rfl

/-- Nonbasic reduced-cost vector $s_{B'} = c_{B'} - A_{B'}^T y$ for basis `e : m ⊕ r ≃ v`. -/
noncomputable def nonbasisReducedCost (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ) : r → ℝ :=
  nonbasisSelectMat e *ᵥ c - (A.submatrix id (e ∘ Sum.inr))ᵀ *ᵥ basisDualVec A e c
lemma nonbasisReducedCost_def (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ) :
    nonbasisReducedCost A e c =
      nonbasisSelectMat e *ᵥ c - (A.submatrix id (e ∘ Sum.inr))ᵀ *ᵥ basisDualVec A e c := rfl

/-- On basic columns $e(\mathrm{inl}(i))$, the dual slack of `basisDualVec A e c` vanishes whenever
$A_B$ is nonsingular. -/
theorem dualSlack_basisDualVec_inl {A : Matrix m v ℝ} {e : m ⊕ r ≃ v} (c : v → ℝ)
    (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det) (i : m) :
    LinearProgramming.dualSlack A c (basisDualVec A e c) (e (Sum.inl i)) = 0 := by
  have hABt : IsUnit ((A.submatrix id (e ∘ Sum.inl))ᵀ).det := Matrix.isUnit_det_transpose _ hAB
  have hmul : ((A.submatrix id (e ∘ Sum.inl))ᵀ *ᵥ basisDualVec A e c) i = c (e (Sum.inl i)) := by
    rw [basisDualVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hABt, Matrix.one_mulVec,
      basisSelectMat_mulVec_apply]
  have hAt : (Aᵀ *ᵥ basisDualVec A e c) (e (Sum.inl i)) =
      ((A.submatrix id (e ∘ Sum.inl))ᵀ *ᵥ basisDualVec A e c) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [LinearProgramming.dualSlack_apply, hAt, hmul, sub_self]

/-- Dual slack on nonbasic columns equals `nonbasisReducedCost A e c q`. -/
theorem dualSlack_basisDualVec_inr (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ)
    (q : r) : LinearProgramming.dualSlack A c (basisDualVec A e c) (e (Sum.inr q)) =
      nonbasisReducedCost A e c q := by
  have hAt : (Aᵀ *ᵥ basisDualVec A e c) (e (Sum.inr q)) =
      ((A.submatrix id (e ∘ Sum.inr))ᵀ *ᵥ basisDualVec A e c) q := by
    simp [Matrix.mulVec, dotProduct]
  rw [LinearProgramming.dualSlack_apply, hAt, nonbasisReducedCost, Pi.sub_apply,
    nonbasisSelectMat_mulVec_apply]

/-- Dual feasibility of `basisDualVec A e c` iff `0 ≤ nonbasisReducedCost A e c`. -/
theorem isDualFeasible_basisDualVec_iff {A : Matrix m v ℝ} {e : m ⊕ r ≃ v} {c : v → ℝ}
    (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det) :
    LinearProgramming.IsDualFeasible A c (basisDualVec A e c) ↔ 0 ≤ nonbasisReducedCost A e c := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg, Pi.le_def]
  refine ⟨fun h q ↦ ?_, fun h j ↦ ?_⟩
  · rw [Pi.zero_apply, ← dualSlack_basisDualVec_inr]; exact h (e (Sum.inr q))
  · obtain ⟨i | q, rfl⟩ := e.surjective j
    · rw [dualSlack_basisDualVec_inl c hAB i]
    · rw [dualSlack_basisDualVec_inr]; exact h q

/-- Simplex objective decomposition `c ⬝ᵥ x - c ⬝ᵥ xstar = s_{B'} ⬝ᵥ x_{B'}` for basic `xstar`. -/
theorem dotProduct_sub_eq_nonbasisReducedCost_dotProduct [Fintype r] {A : Matrix m v ℝ} {b : m → ℝ}
    {e : m ⊕ r ≃ v} (c : v → ℝ) {xstar x : v → ℝ}
    (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : A *ᵥ xstar = b) (hnb : nonbasisSelectMat e *ᵥ xstar = 0) (hx : A *ᵥ x = b) :
    c ⬝ᵥ x - c ⬝ᵥ xstar = nonbasisReducedCost A e c ⬝ᵥ (nonbasisSelectMat e *ᵥ x) := by
  let y := basisDualVec A e c
  have hgap : ∀ z : v → ℝ, A *ᵥ z = b →
      c ⬝ᵥ z - b ⬝ᵥ y = nonbasisReducedCost A e c ⬝ᵥ (nonbasisSelectMat e *ᵥ z) := fun z hz ↦ by
    have h1 : c ⬝ᵥ z - b ⬝ᵥ y = LinearProgramming.dualSlack A c y ⬝ᵥ z := by
      rw [← hz, dotProduct_comm (A *ᵥ z) y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← sub_dotProduct, ← LinearProgramming.dualSlack_def]
    have hbas : basisSelectMat e *ᵥ LinearProgramming.dualSlack A c y = 0 :=
      funext fun i ↦ by rw [basisSelectMat_mulVec_apply, dualSlack_basisDualVec_inl c hAB i]; rfl
    have hnonbas : nonbasisSelectMat e *ᵥ LinearProgramming.dualSlack A c y =
        nonbasisReducedCost A e c :=
      funext fun q ↦ by rw [nonbasisSelectMat_mulVec_apply, dualSlack_basisDualVec_inr]
    rw [h1, dotProduct_decomp_basis e, hbas, zero_dotProduct, zero_add, hnonbas]
  have hxstar_eq := hgap xstar hxstar
  rw [hnb, dotProduct_zero] at hxstar_eq; linarith [hgap x hx]

/-- Basic feasible optimality from nonnegativity of `nonbasisReducedCost`. -/
theorem isPrimalOptimal_of_nonneg_nonbasisReducedCost {A : Matrix m v ℝ} {b : m → ℝ} {c : v → ℝ}
    {e : m ⊕ r ≃ v} {xstar : v → ℝ} (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : LinearProgramming.IsPrimalFeasible A b xstar)
    (hnb : nonbasisSelectMat e *ᵥ xstar = 0) (hs : 0 ≤ nonbasisReducedCost A e c) :
    LinearProgramming.IsPrimalOptimal A b c xstar := by
  have : Finite r := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let _ : Fintype r := Fintype.ofFinite r
  refine ⟨hxstar, fun x hx ↦ ?_⟩
  have hdiff := dotProduct_sub_eq_nonbasisReducedCost_dotProduct c hAB hxstar.mulVec_eq hnb
    hx.mulVec_eq
  have hnonneg : 0 ≤ nonbasisReducedCost A e c ⬝ᵥ (nonbasisSelectMat e *ᵥ x) :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (hs q) (by simpa using hx.nonneg (e (Sum.inr q)))
  linarith

/-- Under the hypotheses of basic feasible optimality, `basisDualVec A e c` is dual optimal. -/
theorem isDualOptimal_basisDualVec_of_nonneg_nonbasisReducedCost {A : Matrix m v ℝ} {b : m → ℝ}
    {c : v → ℝ} {e : m ⊕ r ≃ v} {xstar : v → ℝ} (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : LinearProgramming.IsPrimalFeasible A b xstar)
    (hnb : nonbasisSelectMat e *ᵥ xstar = 0) (hs : 0 ≤ nonbasisReducedCost A e c) :
    LinearProgramming.IsDualOptimal A b c (basisDualVec A e c) := by
  refine LinearProgramming.isDualOptimal_of_complementary_slackness hxstar
    ((isDualFeasible_basisDualVec_iff hAB).mpr hs) fun j ↦ ?_
  obtain ⟨i | q, rfl⟩ := e.surjective j
  · rw [dualSlack_basisDualVec_inl c hAB i, zero_mul]
  · rw [show xstar (e (Sum.inr q)) = 0 by simpa using congrFun hnb q, mul_zero]

/-- Strict-positivity uniqueness: if every nonbasic reduced cost is strictly positive, then `xstar`
is the unique primal feasible solution with objective value `≤ c ⬝ᵥ xstar`. -/
theorem eq_of_pos_nonbasisReducedCost {A : Matrix m v ℝ} {b : m → ℝ} {c : v → ℝ} {e : m ⊕ r ≃ v}
    {xstar x : v → ℝ} (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : LinearProgramming.IsPrimalFeasible A b xstar)
    (hnb : nonbasisSelectMat e *ᵥ xstar = 0) (hpos : ∀ q, 0 < nonbasisReducedCost A e c q)
    (hx : LinearProgramming.IsPrimalFeasible A b x) (hle : c ⬝ᵥ x ≤ c ⬝ᵥ xstar) :
    x = xstar := by
  have : Finite r := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let _ : Fintype r := Fintype.ofFinite r
  have hdiff := dotProduct_sub_eq_nonbasisReducedCost_dotProduct c hAB hxstar.mulVec_eq hnb
    hx.mulVec_eq
  have hterm_nonneg : ∀ q ∈ (Finset.univ : Finset r),
      0 ≤ nonbasisReducedCost A e c q * (nonbasisSelectMat e *ᵥ x) q := fun q _ ↦
    mul_nonneg (hpos q).le (by simpa using hx.nonneg (e (Sum.inr q)))
  have hsum_zero : nonbasisReducedCost A e c ⬝ᵥ (nonbasisSelectMat e *ᵥ x) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hterm_nonneg)
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  have hx_nb : nonbasisSelectMat e *ᵥ x = 0 := funext fun q ↦
    (mul_eq_zero.mp (hzero_each q (Finset.mem_univ q))).resolve_left (hpos q).ne'
  have heqA : A.submatrix id (e ∘ Sum.inl) *ᵥ (basisSelectMat e *ᵥ x) =
      A.submatrix id (e ∘ Sum.inl) *ᵥ (basisSelectMat e *ᵥ xstar) := by
    have hxA := mulVec_decomp_basis A e x; have hxstarA := mulVec_decomp_basis A e xstar
    rw [hx.mulVec_eq, hx_nb, Matrix.mulVec_zero, add_zero] at hxA
    rw [hxstar.mulVec_eq, hnb, Matrix.mulVec_zero, add_zero] at hxstarA
    exact hxA.symm.trans hxstarA
  have hx_b : basisSelectMat e *ᵥ x = basisSelectMat e *ᵥ xstar := by
    have hinv := congrArg ((A.submatrix id (e ∘ Sum.inl))⁻¹ *ᵥ ·) heqA
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAB, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAB, Matrix.one_mulVec] at hinv
  ext j; obtain ⟨i | q, rfl⟩ := e.surjective j
  · simpa using congrFun hx_b i
  · rw [show x (e (Sum.inr q)) = 0 by simpa using congrFun hx_nb q,
      show xstar (e (Sum.inr q)) = 0 by simpa using congrFun hnb q]

/-- Negative reduced cost destroys optimality along any feasible entering direction `x'`. -/
theorem not_isPrimalOptimal_of_neg_reducedCost {A : Matrix m v ℝ} {b : m → ℝ} {c' : v → ℝ}
    {e : m ⊕ r ≃ v} {xstar x' : v → ℝ} {q : r}
    (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : A *ᵥ xstar = b) (hnb : nonbasisSelectMat e *ᵥ xstar = 0)
    (hneg : nonbasisReducedCost A e c' q < 0) (hx' : LinearProgramming.IsPrimalFeasible A b x')
    (hpos : 0 < x' (e (Sum.inr q))) (hother : ∀ q', q' ≠ q → x' (e (Sum.inr q')) = 0) :
    ¬ LinearProgramming.IsPrimalOptimal A b c' xstar := by
  classical
  have : Finite r := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let _ : Fintype r := Fintype.ofFinite r
  intro hopt
  have hdiff := dotProduct_sub_eq_nonbasisReducedCost_dotProduct c' hAB hxstar hnb hx'.mulVec_eq
  have hdot : nonbasisReducedCost A e c' ⬝ᵥ (nonbasisSelectMat e *ᵥ x') =
      nonbasisReducedCost A e c' q * x' (e (Sum.inr q)) := by
    change (∑ q' : r, nonbasisReducedCost A e c' q' * (nonbasisSelectMat e *ᵥ x') q') = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hother q' hq']
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  exact not_le_of_gt (by linarith [mul_neg_of_neg_of_pos hneg hpos]) (hopt.le_dotProduct hx')

/-- For any nondegenerate basic feasible solution, a strictly negative reduced cost at `q`
refutes primal optimality of `xstar`. -/
theorem not_isPrimalOptimal_of_neg_reducedCost_of_pos_basic {A : Matrix m v ℝ} {b : m → ℝ}
    {c' : v → ℝ} {e : m ⊕ r ≃ v} {xstar : v → ℝ} {q : r}
    (hAB : IsUnit (A.submatrix id (e ∘ Sum.inl)).det)
    (hxstar : LinearProgramming.IsPrimalFeasible A b xstar)
    (hnb : nonbasisSelectMat e *ᵥ xstar = 0) (hpos_basic : ∀ i : m, 0 < xstar (e (Sum.inl i)))
    (hneg : nonbasisReducedCost A e c' q < 0) :
    ¬ LinearProgramming.IsPrimalOptimal A b c' xstar := by
  classical
  have : Finite r := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let _ : Fintype r := Fintype.ofFinite r
  let eq1 : r → ℝ := Pi.single (M := fun _ ↦ ℝ) q 1
  let dB : m → ℝ := (A.submatrix id (e ∘ Sum.inl))⁻¹ *ᵥ (A.submatrix id (e ∘ Sum.inr) *ᵥ eq1)
  have hex_θ : ∃ θ : ℝ, 0 < θ ∧ ∀ i : m, 0 ≤ xstar (e (Sum.inl i)) - θ * dB i := by
    by_cases hm : Nonempty m
    · have hne : (Finset.univ : Finset m).Nonempty := Finset.univ_nonempty
      let μ : ℝ := Finset.univ.inf' hne (fun i ↦ xstar (e (Sum.inl i)))
      have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hpos_basic i
      let M : ℝ := 1 + ∑ i : m, |dB i|
      have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine ⟨μ / M, div_pos hμ_pos hM_pos, fun i ↦ ?_⟩
      have hd_le : dB i ≤ M := by
        linarith [le_abs_self (dB i), Finset.single_le_sum (f := fun i' ↦ |dB i'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
      have hprod_le : (μ / M) * dB i ≤ xstar (e (Sum.inl i)) := calc
        (μ / M) * dB i ≤ (μ / M) * M := mul_le_mul_of_nonneg_left hd_le (div_pos hμ_pos hM_pos).le
        _ = μ := div_mul_cancel₀ μ hM_pos.ne'
        _ ≤ xstar (e (Sum.inl i)) := Finset.inf'_le _ (Finset.mem_univ i)
      linarith
    · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hm ⟨i⟩)⟩
  obtain ⟨θ, hθ_pos, hθ_feas⟩ := hex_θ
  let x' : v → ℝ :=
    Sum.elim (fun i ↦ xstar (e (Sum.inl i)) - θ * dB i) (Pi.single (M := fun _ ↦ ℝ) q θ) ∘ e.symm
  have hx'_inl (i : m) : x' (e (Sum.inl i)) = xstar (e (Sum.inl i)) - θ * dB i := by simp [x']
  have hx'_inr (q' : r) : x' (e (Sum.inr q')) = Pi.single (M := fun _ ↦ ℝ) q θ q' := by simp [x']
  have hx'_eq : A *ᵥ x' = b := by
    rw [mulVec_decomp_basis A e x']
    have hb1 : basisSelectMat e *ᵥ x' = basisSelectMat e *ᵥ xstar - θ • dB :=
      funext fun i ↦ by simp [hx'_inl]
    have hb2 : nonbasisSelectMat e *ᵥ x' = θ • eq1 :=
      funext fun q' ↦ by by_cases hqq : q' = q <;> simp [hx'_inr, eq1, hqq]
    have hAB_dB : A.submatrix id (e ∘ Sum.inl) *ᵥ dB = A.submatrix id (e ∘ Sum.inr) *ᵥ eq1 := by
      dsimp only [dB]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAB, Matrix.one_mulVec]
    have hxstar_b : A.submatrix id (e ∘ Sum.inl) *ᵥ (basisSelectMat e *ᵥ xstar) = b := by
      have h := mulVec_decomp_basis A e xstar
      rw [hxstar.mulVec_eq, hnb, Matrix.mulVec_zero, add_zero] at h; exact h.symm
    rw [hb1, hb2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAB_dB, hxstar_b,
      sub_add_cancel]
  have hx'_nonneg : ∀ j : v, 0 ≤ x' j := fun j ↦ by
    obtain ⟨i | q', rfl⟩ := e.surjective j
    · rw [hx'_inl]; exact hθ_feas i
    · rw [hx'_inr]; by_cases hqq : q' = q
      · subst hqq; simpa using hθ_pos.le
      · simp [hqq]
  exact not_isPrimalOptimal_of_neg_reducedCost hAB hxstar.mulVec_eq hnb hneg ⟨hx'_eq, hx'_nonneg⟩
    (by simpa [hx'_inr] using hθ_pos) (fun q' hq' ↦ by simp [hx'_inr, hq'])

end GeneralBasisLP

/-- General reduced-cost operator $J_{B'} - A_{B'}^T (A_B^T)^{-1} J_B$. -/
noncomputable def reducedCostMatrix {m r v : Type*} [Fintype m] [DecidableEq m] [DecidableEq v]
    (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) : Matrix r v ℝ :=
  nonbasisSelectMat e -
    (A.submatrix id (e ∘ Sum.inr))ᵀ * ((A.submatrix id (e ∘ Sum.inl))ᵀ)⁻¹ * basisSelectMat e
lemma reducedCostMatrix_def {m r v : Type*} [Fintype m] [DecidableEq m] [DecidableEq v]
    (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) : reducedCostMatrix A e = nonbasisSelectMat e -
      (A.submatrix id (e ∘ Sum.inr))ᵀ * ((A.submatrix id (e ∘ Sum.inl))ᵀ)⁻¹ * basisSelectMat e :=
  rfl

/-- Applying `reducedCostMatrix A e` to `c` equals `nonbasisReducedCost A e c`. -/
@[simp, grind =] theorem reducedCostMatrix_mulVec {m r v : Type*} [Fintype m] [DecidableEq m]
    [Fintype v] [DecidableEq v] (A : Matrix m v ℝ) (e : m ⊕ r ≃ v) (c : v → ℝ) :
    reducedCostMatrix A e *ᵥ c = nonbasisReducedCost A e c := by
  rw [reducedCostMatrix, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl

section StdLpSensitivity
variable {d n k : ℕ} {r : Type*}

/-- Closed-form low-dimensional reduced-cost sensitivity operator $V$. -/
noncomputable def reducedCostSensitivityOp (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k) : Matrix r (Fin k × Fin (d + 1)) ℝ :=
  reducedCostMatrix (stdLpMatrix n k) e * stdLpCostLift X
lemma reducedCostSensitivityOp_def (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k) :
    reducedCostSensitivityOp X e = reducedCostMatrix (stdLpMatrix n k) e * stdLpCostLift X := rfl

/-- Closed-form sensitivity identity $s_{B'}(D) = V\,\mathrm{vec}(D)$. -/
theorem nonbasisReducedCost_stdLp_eq_mulVec (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k) (D : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X D) =
      reducedCostSensitivityOp X e *ᵥ vecMat D := by
  rw [reducedCostSensitivityOp, ← Matrix.mulVec_mulVec, stdLpCostLift_mulVec_vecMat,
    reducedCostMatrix_mulVec]

/-- Additivity of standard-form LP reduced costs under `D + t`. -/
theorem nonbasisReducedCost_stdLp_add (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k) (D t : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)) =
      nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X D) +
        reducedCostSensitivityOp X e *ᵥ vecMat t := by
  rw [nonbasisReducedCost_stdLp_eq_mulVec, nonbasisReducedCost_stdLp_eq_mulVec, vecMat_add,
    Matrix.mulVec_add]

/-- Tight-cut perturbation feasibility: `0 ≤ V *ᵥ vecMat t` and `frobInner t P ≤ α`. -/
def IsTightCutPerturbation (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k)
    (prev : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)) (α : ℝ)
    (t : Matrix (Fin (d + 1)) (Fin k) ℝ) : Prop :=
  0 ≤ reducedCostSensitivityOp X e *ᵥ vecMat t ∧ ∀ P ∈ prev, frobInner t P ≤ α
lemma isTightCutPerturbation_def (X : Matrix (Fin d) (Fin n) ℝ)
    (e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k)
    (prev : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)) (α : ℝ) (t : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    IsTightCutPerturbation X e prev α t =
      (0 ≤ reducedCostSensitivityOp X e *ᵥ vecMat t ∧ ∀ P ∈ prev, frobInner t P ≤ α) := rfl
@[simp, grind =] lemma isTightCutPerturbation_iff {X : Matrix (Fin d) (Fin n) ℝ}
    {e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k}
    {prev : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} {α : ℝ} {t : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsTightCutPerturbation X e prev α t ↔
      0 ≤ reducedCostSensitivityOp X e *ᵥ vecMat t ∧ ∀ P ∈ prev, frobInner t P ≤ α := Iff.rfl

/-- Perturbed LP optimality when `0 ≤ nonbasisReducedCost` for `D + t`. -/
theorem isMinOn_perturbed_of_nonneg_nonbasisReducedCost (X : Matrix (Fin d) (Fin n) ℝ)
    {e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    {D t : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hAB : IsUnit ((stdLpMatrix n k).submatrix id (e ∘ Sum.inl)).det)
    (hΓ : Γ_N ∈ relaxedAssignmentSet n k)
    (hnb : nonbasisSelectMat e *ᵥ packStdLp Γ_N (fun j ↦ colSum Γ_N j - 1) = 0)
    (hs : 0 ≤ nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t))) :
    IsMinOn (fun Γ ↦ frobInner (D + t) (liftedData X * Γ)) (relaxedAssignmentSet n k) Γ_N :=
  ((isPrimalOptimal_stdLp_iff X (D + t)).mp (isPrimalOptimal_of_nonneg_nonbasisReducedCost hAB
    (isPrimalFeasible_stdLp_iff.mpr ⟨hΓ, rfl⟩) hnb hs)).2.2

/-- Tight-cut validity on `projectedFeasibleSet X k` under nonnegative perturbed reduced costs. -/
theorem frobInner_perturbed_sub_nonneg_of_nonneg_nonbasisReducedCost (X : Matrix (Fin d) (Fin n) ℝ)
    {e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    {D t : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hAB : IsUnit ((stdLpMatrix n k).submatrix id (e ∘ Sum.inl)).det)
    (hΓ : Γ_N ∈ relaxedAssignmentSet n k)
    (hnb : nonbasisSelectMat e *ᵥ packStdLp Γ_N (fun j ↦ colSum Γ_N j - 1) = 0)
    (hs : 0 ≤ nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)))
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) :
    0 ≤ frobInner (D + t) (Z - liftedData X * Γ_N) := by
  obtain ⟨Γ, hΓ_mem, rfl⟩ := hZ
  have hmin : frobInner (D + t) (liftedData X * Γ_N) ≤ frobInner (D + t) (liftedData X * Γ) :=
    isMinOn_perturbed_of_nonneg_nonbasisReducedCost X hAB hΓ hnb hs hΓ_mem
  rw [frobInner_sub_right]; linarith

/-- Perturbed LP optimality and tight-cut validity from `0 ≤ V *ᵥ vecMat t`. -/
theorem isMinOn_and_tightCut_of_nonneg_sensitivity_mulVec (X : Matrix (Fin d) (Fin n) ℝ)
    {e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k} {Γ_N : Matrix (Fin n) (Fin k) ℝ}
    {D t : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hAB : IsUnit ((stdLpMatrix n k).submatrix id (e ∘ Sum.inl)).det)
    (hΓ : Γ_N ∈ relaxedAssignmentSet n k)
    (hnb : nonbasisSelectMat e *ᵥ packStdLp Γ_N (fun j ↦ colSum Γ_N j - 1) = 0)
    (hsD : 0 ≤ nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X D))
    (hst : 0 ≤ reducedCostSensitivityOp X e *ᵥ vecMat t) :
    IsMinOn (fun Γ ↦ frobInner (D + t) (liftedData X * Γ)) (relaxedAssignmentSet n k) Γ_N ∧
      ∀ Z ∈ projectedFeasibleSet X k, 0 ≤ frobInner (D + t) (Z - liftedData X * Γ_N) := by
  have hs_sum : 0 ≤ nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)) := by
    rw [nonbasisReducedCost_stdLp_add]; exact add_nonneg hsD hst
  exact ⟨isMinOn_perturbed_of_nonneg_nonbasisReducedCost X hAB hΓ hnb hs_sum,
    fun _ hZ ↦ frobInner_perturbed_sub_nonneg_of_nonneg_nonbasisReducedCost X hAB hΓ hnb hs_sum hZ⟩

/-- Co-optimality along a nonbasic index `q` with vanishing perturbed reduced cost. -/
theorem cooptimal_of_zero_perturbed_reducedCost (X : Matrix (Fin d) (Fin n) ℝ)
    {e : (Fin n ⊕ Fin k) ⊕ r ≃ (Fin k × Fin n) ⊕ Fin k}
    {Γ_N Γ' : Matrix (Fin n) (Fin k) ℝ} {xs' : Fin k → ℝ} {D t : Matrix (Fin (d + 1)) (Fin k) ℝ}
    {q : r} (hAB : IsUnit ((stdLpMatrix n k).submatrix id (e ∘ Sum.inl)).det)
    (hΓ : Γ_N ∈ relaxedAssignmentSet n k)
    (hnb : nonbasisSelectMat e *ᵥ packStdLp Γ_N (fun j ↦ colSum Γ_N j - 1) = 0)
    (hs : 0 ≤ nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)))
    (hzq : nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)) q = 0)
    (hfeas' : LinearProgramming.IsPrimalFeasible (stdLpMatrix n k) (stdLpRhs n k)
      (packStdLp Γ' xs')) (hpos' : 0 < packStdLp Γ' xs' (e (Sum.inr q)))
    (hother' : ∀ q', q' ≠ q → packStdLp Γ' xs' (e (Sum.inr q')) = 0) :
    Γ' ∈ relaxedAssignmentSet n k ∧ Γ' ≠ Γ_N ∧
      IsMinOn (fun Γ ↦ frobInner (D + t) (liftedData X * Γ)) (relaxedAssignmentSet n k) Γ' := by
  classical
  have : Finite r := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let _ : Fintype r := Fintype.ofFinite r
  obtain ⟨hΓ'_mem, hxs'⟩ := isPrimalFeasible_stdLp_iff.mp hfeas'
  have hfeas_N : LinearProgramming.IsPrimalFeasible (stdLpMatrix n k) (stdLpRhs n k)
      (packStdLp Γ_N (fun j ↦ colSum Γ_N j - 1)) := isPrimalFeasible_stdLp_iff.mpr ⟨hΓ, rfl⟩
  have hdiff := dotProduct_sub_eq_nonbasisReducedCost_dotProduct (stdLpCost X (D + t)) hAB
    hfeas_N.mulVec_eq hnb hfeas'.mulVec_eq
  have hdot_zero : nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)) ⬝ᵥ
      (nonbasisSelectMat e *ᵥ packStdLp Γ' xs') = 0 := by
    change (∑ q' : r, nonbasisReducedCost (stdLpMatrix n k) e (stdLpCost X (D + t)) q' *
      (nonbasisSelectMat e *ᵥ packStdLp Γ' xs') q') = 0
    refine Finset.sum_eq_zero fun q' _ ↦ ?_
    by_cases hqq : q' = q
    · subst hqq; simp [hzq]
    · simp [hother' q' hqq]
  have heq_obj : frobInner (D + t) (liftedData X * Γ') =
      frobInner (D + t) (liftedData X * Γ_N) := by
    rw [dotProduct_stdLpCost_packStdLp, dotProduct_stdLpCost_packStdLp, hdot_zero] at hdiff
    linarith
  have hne : Γ' ≠ Γ_N := fun heq ↦ by
    subst heq; subst hxs'
    linarith [show packStdLp Γ' (fun j ↦ colSum Γ' j - 1) (e (Sum.inr q)) = 0 by
      simpa using congrFun hnb q]
  have hmin_N := isMinOn_perturbed_of_nonneg_nonbasisReducedCost X hAB hΓ hnb hs
  exact ⟨hΓ'_mem, hne, fun _ hW ↦ heq_obj.le.trans (hmin_N hW)⟩

end StdLpSensitivity

/-- Canonical simplex basis decomposition associated with a cluster assignment `f : Fin n → Fin k`,
selecting `(f i, i)` and all `k` slack variables as basic. -/
def assignmentBasis {n k : ℕ} (f : Fin n → Fin k) :
    (Fin n ⊕ Fin k) ⊕ {p : Fin k × Fin n // p.1 ≠ f p.2} ≃ (Fin k × Fin n) ⊕ Fin k where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (f i, i)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr p => Sum.inl p.1
  invFun
    | Sum.inl p => if h : p.1 = f p.2 then Sum.inl (Sum.inl p.2) else Sum.inr ⟨p, h⟩
    | Sum.inr j => Sum.inl (Sum.inr j)
  left_inv u := by
    rcases u with (i | j) | ⟨p, hp⟩
    · simp
    · rfl
    · simp [hp]
  right_inv q := by
    rcases q with ⟨j, i⟩ | j
    · by_cases h : j = f i <;> simp [h]
    · rfl

@[simp] private lemma assignmentBasis_inl_inl {n k : ℕ} (f : Fin n → Fin k) (i : Fin n) :
    assignmentBasis f (Sum.inl (Sum.inl i)) = Sum.inl (f i, i) := rfl
@[simp] private lemma assignmentBasis_inl_inr {n k : ℕ} (f : Fin n → Fin k) (j : Fin k) :
    assignmentBasis f (Sum.inl (Sum.inr j)) = Sum.inr j := rfl
@[simp] private lemma assignmentBasis_inr {n k : ℕ} (f : Fin n → Fin k)
    (q : {p : Fin k × Fin n // p.1 ≠ f p.2}) : assignmentBasis f (Sum.inr q) = Sum.inl q.1 := rfl

private lemma stdLpMatrix_assignmentBasis_sq_eq_one {n k : ℕ} (f : Fin n → Fin k) :
    ((stdLpMatrix n k).submatrix id (assignmentBasis f ∘ Sum.inl)) *
      ((stdLpMatrix n k).submatrix id (assignmentBasis f ∘ Sum.inl)) = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rcases r₁ with i₁ | j₁ <;> rcases r₂ with i₂ | j₂
  · simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, assignmentBasis_inl_inl,
      assignmentBasis_inl_inr, stdLpMatrix_inl_inl, stdLpMatrix_inl_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_ite_eq_mul]; simp
  · simp [assignmentBasis_inl_inl, assignmentBasis_inl_inr]
  · simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, assignmentBasis_inl_inl,
      assignmentBasis_inl_inr, stdLpMatrix_inr_inl, stdLpMatrix_inl_inl, stdLpMatrix_inr_inr,
      reduceCtorEq, ↓reduceIte]
    have h1 := sum_ite_eq_mul' i₂ (fun x ↦ if j₁ = f x then (1 : ℝ) else 0)
    simp_rw [mul_comm (if _ = i₂ then (1 : ℝ) else 0)] at h1
    have h2 : (∑ x : Fin k, -(if j₁ = x then (1 : ℝ) else 0) * (if x = f i₂ then 1 else 0)) =
        -(if j₁ = f i₂ then 1 else 0) := by
      simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
      exact congrArg Neg.neg (sum_ite_eq_mul j₁ (fun x ↦ if x = f i₂ then (1 : ℝ) else 0))
    rw [h1, h2, add_neg_cancel]
  · simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, assignmentBasis_inl_inl,
      assignmentBasis_inl_inr, stdLpMatrix_inr_inl, stdLpMatrix_inl_inr, mul_zero,
      Finset.sum_const_zero, zero_add, stdLpMatrix_inr_inr, Sum.inr.injEq]
    rw [Finset.sum_eq_single j₁]
    · by_cases h : j₁ = j₂ <;> simp [h]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₁))

/-- For every assignment `f : Fin n → Fin k`, the basic submatrix $A_B$ induced by
`assignmentBasis f` is nonsingular. -/
theorem isUnit_det_stdLpMatrix_assignmentBasis {n k : ℕ} (f : Fin n → Fin k) :
    IsUnit ((stdLpMatrix n k).submatrix id (assignmentBasis f ∘ Sum.inl)).det :=
  Matrix.isUnit_det_of_left_inverse (stdLpMatrix_assignmentBasis_sq_eq_one f)

/-- Explicit point-reassignment reduced-cost formula for `assignmentBasis f`. -/
theorem nonbasisReducedCost_assignmentBasis_stdLpCost {d n k : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (f : Fin n → Fin k) (D : Matrix (Fin (d + 1)) (Fin k) ℝ)
    (q : {p : Fin k × Fin n // p.1 ≠ f p.2}) :
    nonbasisReducedCost (stdLpMatrix n k) (assignmentBasis f) (stdLpCost X D) q =
      ((liftedData X)ᵀ * D) q.1.2 q.1.1 - ((liftedData X)ᵀ * D) q.1.2 (f q.1.2) := by
  let AB := (stdLpMatrix n k).submatrix id (assignmentBasis f ∘ Sum.inl)
  have hsq : AB * AB = 1 := stdLpMatrix_assignmentBasis_sq_eq_one f
  have hAB : IsUnit AB.det := Matrix.isUnit_det_of_left_inverse hsq
  have hinv_ABt : (ABᵀ)⁻¹ = ABᵀ := by
    rw [← Matrix.transpose_nonsing_inv]
    calc AB⁻¹ᵀ = (AB⁻¹ * (AB * AB))ᵀ := by rw [hsq, Matrix.mul_one]
      _ = ((AB⁻¹ * AB) * AB)ᵀ := by rw [Matrix.mul_assoc]
      _ = ABᵀ := by rw [Matrix.nonsing_inv_mul _ hAB, Matrix.one_mul]
  have hcost_B : basisSelectMat (assignmentBasis f) *ᵥ stdLpCost X D =
      Sum.elim (fun i ↦ ((liftedData X)ᵀ * D) i (f i)) 0 := by ext (i | j) <;> simp
  have hy_inl (i : Fin n) :
      basisDualVec (stdLpMatrix n k) (assignmentBasis f) (stdLpCost X D) (Sum.inl i) =
        ((liftedData X)ᵀ * D) i (f i) := by
    change ((ABᵀ)⁻¹ *ᵥ (basisSelectMat (assignmentBasis f) *ᵥ stdLpCost X D)) (Sum.inl i) = _
    rw [hinv_ABt, hcost_B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [AB, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply,
      assignmentBasis_inl_inl, stdLpMatrix_inl_inl, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact sum_ite_eq_mul' i (fun i' ↦ ((liftedData X)ᵀ * D) i' (f i'))
  have hy_inr (j : Fin k) :
      basisDualVec (stdLpMatrix n k) (assignmentBasis f) (stdLpCost X D) (Sum.inr j) = 0 := by
    change ((ABᵀ)⁻¹ *ᵥ (basisSelectMat (assignmentBasis f) *ᵥ stdLpCost X D)) (Sum.inr j) = 0
    rw [hinv_ABt, hcost_B]; simp [AB, Matrix.mulVec, dotProduct]
  rw [nonbasisReducedCost, Pi.sub_apply, nonbasisSelectMat_mulVec_apply]
  have hAt : (((stdLpMatrix n k).submatrix id (assignmentBasis f ∘ Sum.inr))ᵀ *ᵥ
      basisDualVec (stdLpMatrix n k) (assignmentBasis f) (stdLpCost X D)) q =
      ((liftedData X)ᵀ * D) q.1.2 (f q.1.2) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply,
      assignmentBasis_inr, stdLpMatrix_inl_inl, stdLpMatrix_inr_inl, hy_inl, hy_inr, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact sum_ite_eq_mul' q.1.2 (fun i ↦ ((liftedData X)ᵀ * D) i (f i))
  rw [hAt]; rfl

end BasisSensitivityAndTightCuts

/-! ### First-order necessary optimality conditions and linearized local search -/

section LocalOptimumAndSearch

variable {d n k : ℕ}

/-- First-order stationary assignment condition on `relaxedAssignmentSet n k`. -/
def IsStationaryAssignment (X : Matrix (Fin d) (Fin n) ℝ) (Γstar : Matrix (Fin n) (Fin k) ℝ) :
    Prop :=
  Γstar ∈ relaxedAssignmentSet n k ∧
    IsMinOn (fun Γ ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γstar)) Γ)
      (relaxedAssignmentSet n k) Γstar
lemma isStationaryAssignment_def (X : Matrix (Fin d) (Fin n) ℝ)
    (Γstar : Matrix (Fin n) (Fin k) ℝ) :
    IsStationaryAssignment X Γstar = (Γstar ∈ relaxedAssignmentSet n k ∧
      IsMinOn (fun Γ ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γstar)) Γ)
        (relaxedAssignmentSet n k) Γstar) := rfl
@[simp, grind =] lemma isStationaryAssignment_iff {X : Matrix (Fin d) (Fin n) ℝ}
    {Γstar : Matrix (Fin n) (Fin k) ℝ} :
    IsStationaryAssignment X Γstar ↔ Γstar ∈ relaxedAssignmentSet n k ∧
      IsMinOn (fun Γ ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γstar)) Γ)
        (relaxedAssignmentSet n k) Γstar := Iff.rfl

/-- Equivalent formulation of `IsStationaryAssignment` in the lifted space. -/
theorem isStationaryAssignment_iff_lifted {X : Matrix (Fin d) (Fin n) ℝ}
    {Γstar : Matrix (Fin n) (Fin k) ℝ} :
    IsStationaryAssignment X Γstar ↔ Γstar ∈ relaxedAssignmentSet n k ∧
      IsMinOn (fun Γ ↦ frobInner (localGradient (liftedData X * Γstar)) (liftedData X * Γ))
        (relaxedAssignmentSet n k) Γstar := by
  simp only [isStationaryAssignment_iff, ← frobInner_mul_right]

private noncomputable def mulLiftedCLM (k : ℕ) (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin (d + 1)) (Fin k) ℝ where
  toLinearMap := { toFun := (liftedData X * ·), map_add' := Matrix.mul_add _,
                   map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
  cont := continuous_matrix fun _ _ ↦ by simp only [Matrix.mul_apply]; fun_prop

/-- Every local minimizer of `concaveAssignObj X` on `relaxedAssignmentSet n k` is stationary. -/
theorem isStationaryAssignment_of_isLocalMinOn (X : Matrix (Fin d) (Fin n) ℝ)
    {Γstar : Matrix (Fin n) (Fin k) ℝ} (hΓstar : Γstar ∈ relaxedAssignmentSet n k)
    (hloc : IsLocalMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γstar) :
    IsStationaryAssignment X Γstar := by
  refine ⟨hΓstar, fun Γ hΓ ↦ ?_⟩
  have hZpos : ∀ j : Fin k, 0 < countPart (liftedData X * Γstar) j := fun j ↦ by
    rw [countPart_liftedData_mul]
    exact zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓstar).2.2 j)
  have hfderiv : HasFDerivAt (concaveAssignObj X)
      ((frobInnerCLM (localGradient (liftedData X * Γstar))).comp (mulLiftedCLM k X)) Γstar := by
    have hcomp := (hasFDerivAt_liftedObjective X hZpos).comp Γstar
      ((mulLiftedCLM k X).hasFDerivAt (x := Γstar))
    have heq : (liftedObjective X ∘ fun Γ : Matrix (Fin n) (Fin k) ℝ ↦ liftedData X * Γ) =
        concaveAssignObj X := funext (liftedObjective_mul_eq X)
    exact heq ▸ hcomp
  have htan : Γ - Γstar ∈ posTangentConeAt (relaxedAssignmentSet n k) Γstar :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_relaxedAssignmentSet n k).segment_subset hΓstar hΓ)
  have hnonneg : 0 ≤ frobInner (localGradient (liftedData X * Γstar))
      (liftedData X * (Γ - Γstar)) :=
    hloc.hasFDerivWithinAt_nonneg hfderiv.hasFDerivWithinAt htan
  rw [Matrix.mul_sub, frobInner_sub_right, frobInner_mul_right, frobInner_mul_right] at hnonneg
  change frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γstar)) Γstar ≤
    frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γstar)) Γ
  linarith

/-- Every global minimizer of `concaveAssignObj X` on `relaxedAssignmentSet n k` is stationary. -/
theorem isStationaryAssignment_of_isMinOn (X : Matrix (Fin d) (Fin n) ℝ)
    {Γstar : Matrix (Fin n) (Fin k) ℝ} (hΓstar : Γstar ∈ relaxedAssignmentSet n k)
    (hmin : IsMinOn (concaveAssignObj X) (relaxedAssignmentSet n k) Γstar) :
    IsStationaryAssignment X Γstar :=
  isStationaryAssignment_of_isLocalMinOn X hΓstar hmin.isLocalMinOn

/-- One step of linearized local search on `relaxedAssignmentSet n k`. -/
def IsLocalSearchStep (X : Matrix (Fin d) (Fin n) ℝ) (Γ Γ' : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Γ' ∈ relaxedAssignmentSet n k ∧
    IsMinOn (fun W ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) W)
      (relaxedAssignmentSet n k) Γ'
lemma isLocalSearchStep_def (X : Matrix (Fin d) (Fin n) ℝ) (Γ Γ' : Matrix (Fin n) (Fin k) ℝ) :
    IsLocalSearchStep X Γ Γ' = (Γ' ∈ relaxedAssignmentSet n k ∧
      IsMinOn (fun W ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) W)
        (relaxedAssignmentSet n k) Γ') := rfl
@[simp, grind =] lemma isLocalSearchStep_iff {X : Matrix (Fin d) (Fin n) ℝ}
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} :
    IsLocalSearchStep X Γ Γ' ↔ Γ' ∈ relaxedAssignmentSet n k ∧
      IsMinOn (fun W ↦ frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) W)
        (relaxedAssignmentSet n k) Γ' := Iff.rfl

/-- Fixed points of `IsLocalSearchStep X` are `IsStationaryAssignment X` points. -/
theorem isLocalSearchStep_self_iff {X : Matrix (Fin d) (Fin n) ℝ}
    {Γ : Matrix (Fin n) (Fin k) ℝ} : IsLocalSearchStep X Γ Γ ↔ IsStationaryAssignment X Γ := Iff.rfl

/-- Whenever `1 ≤ k` and `k ≤ n`, every `Γ` admits a binary successor in `assignmentSet n k`. -/
theorem exists_binary_isLocalSearchStep (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin k) ℝ) : ∃ Γ' ∈ assignmentSet n k, IsLocalSearchStep X Γ Γ' := by
  obtain ⟨Γ', hΓ'_bin, hmin_rel, -⟩ :=
    exists_min_frobInner_assignmentSet hk hkn ((liftedData X)ᵀ * localGradient (liftedData X * Γ))
  exact ⟨Γ', hΓ'_bin, assignmentSet_subset_relaxed hΓ'_bin, hmin_rel⟩

/-- Concave gradient-overestimation descent bound for feasible assignments `Γ, Γ'`. -/
theorem concaveAssignObj_sub_le_frobInner (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ relaxedAssignmentSet n k)
    (hΓ' : Γ' ∈ relaxedAssignmentSet n k) :
    concaveAssignObj X Γ' - concaveAssignObj X Γ ≤
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' -
        frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ := by
  have hZ : ∀ j, 0 < countPart (liftedData X * Γ) j := fun j ↦
    (countPart_liftedData_mul X Γ j).symm ▸
      zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓ).2.2 j)
  have hZ' : ∀ j, 0 < countPart (liftedData X * Γ') j := fun j ↦
    (countPart_liftedData_mul X Γ' j).symm ▸
      zero_lt_one.trans_le ((mem_relaxedAssignmentSet_iff.mp hΓ').2.2 j)
  have hle := liftedObjective_le_add_frobInner_localGradient X hZ hZ'
  rw [liftedObjective_mul_eq, liftedObjective_mul_eq, frobInner_sub_right,
    frobInner_mul_right, frobInner_mul_right] at hle; linarith

/-- One-step monotone descent for `IsLocalSearchStep X Γ Γ'`. -/
theorem concaveAssignObj_le_of_isLocalSearchStep (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ relaxedAssignmentSet n k)
    (hstep : IsLocalSearchStep X Γ Γ') : concaveAssignObj X Γ' ≤ concaveAssignObj X Γ := by
  have h2 : frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' ≤
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ := hstep.2 hΓ
  linarith [concaveAssignObj_sub_le_frobInner X hΓ hstep.1]

/-- Strict linearized improvement yields strict decrease of `concaveAssignObj X`. -/
theorem concaveAssignObj_lt_of_frobInner_lt (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ relaxedAssignmentSet n k)
    (hΓ' : Γ' ∈ relaxedAssignmentSet n k)
    (hlt : frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' <
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ) :
    concaveAssignObj X Γ' < concaveAssignObj X Γ := by
  linarith [concaveAssignObj_sub_le_frobInner X hΓ hΓ']

/-- Non-stationary iterates strictly decrease `concaveAssignObj X` under `IsLocalSearchStep`. -/
theorem concaveAssignObj_lt_of_isLocalSearchStep_of_not_stationary (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} (hΓ : Γ ∈ relaxedAssignmentSet n k)
    (hstep : IsLocalSearchStep X Γ Γ') (hnot : ¬ IsStationaryAssignment X Γ) :
    concaveAssignObj X Γ' < concaveAssignObj X Γ := by
  refine concaveAssignObj_lt_of_frobInner_lt X hΓ hstep.1 ?_
  have hle : frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' ≤
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ := hstep.2 hΓ
  refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨hΓ, fun W hW ↦ ?_⟩
  have hW_le : frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' ≤
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) W := hstep.2 hW
  exact heq.symm.trans_le hW_le

/-- Multi-step monotone descent: `j ↦ concaveAssignObj X (Γ j)` is antitone along local search. -/
theorem antitone_concaveAssignObj_of_localSearch (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (h0 : Γ 0 ∈ relaxedAssignmentSet n k)
    (hstep : ∀ j, IsLocalSearchStep X (Γ j) (Γ (j + 1))) :
    Antitone (fun j ↦ concaveAssignObj X (Γ j)) := by
  have hmem : ∀ j, Γ j ∈ relaxedAssignmentSet n k := fun j ↦ by
    cases j with | zero => exact h0 | succ j => exact (hstep j).1
  exact antitone_nat_of_succ_le fun j ↦
    concaveAssignObj_le_of_isLocalSearchStep X (hmem j) (hstep j)

/-- Finite binary termination: every local-search sequence in `assignmentSet n k` reaches an
`IsStationaryAssignment` iterate in at most `card(assignmentSet n k)` steps. -/
theorem exists_isStationaryAssignment_of_binary_localSearch (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ : ℕ → Matrix (Fin n) (Fin k) ℝ} (hbin : ∀ j, Γ j ∈ assignmentSet n k)
    (hstep : ∀ j, IsLocalSearchStep X (Γ j) (Γ (j + 1))) :
    ∃ j ≤ (finite_assignmentSet n k).toFinset.card, IsStationaryAssignment X (Γ j) := by
  classical
  let S := (finite_assignmentSet n k).toFinset
  by_contra hnone; push Not at hnone
  have hstrict : ∀ j ≤ S.card, concaveAssignObj X (Γ (j + 1)) < concaveAssignObj X (Γ j) :=
    fun j hj ↦ concaveAssignObj_lt_of_isLocalSearchStep_of_not_stationary X
      (assignmentSet_subset_relaxed (hbin j)) (hstep j) (hnone j hj)
  have hlt : ∀ {a b : ℕ}, a < b → b ≤ S.card →
      concaveAssignObj X (Γ b) < concaveAssignObj X (Γ a) := by
    intro a b hab hb; induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
      · exact hstrict a (by omega)
      · exact (hstrict b (by omega)).trans (ih hlt' (by omega))
  let f : Fin (S.card + 1) → Matrix (Fin n) (Fin k) ℝ := fun u ↦ Γ u.1
  have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ by
    rcases lt_trichotomy u₁.1 u₂.1 with h12 | h12 | h21
    · linarith [hlt h12 (Nat.lt_succ_iff.mp u₂.isLt), congrArg (concaveAssignObj X) heq]
    · exact Fin.ext h12
    · linarith [hlt h21 (Nat.lt_succ_iff.mp u₁.isLt), congrArg (concaveAssignObj X) heq]
  have hsub : Finset.univ.image f ⊆ S := fun _ hM ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hM
    exact (finite_assignmentSet n k).mem_toFinset.mpr (hbin u.1)
  have hcard1 : (Finset.univ.image f).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hcard2 := Finset.card_le_card hsub; omega

/-- Every `IsLocalSearchStep X Γ Γ'` yields a valid supporting hyperplane cut on
`projectedFeasibleSet X k` passing through `liftedData X * Γ'`. -/
theorem frobInner_localGradient_sub_nonneg_of_isLocalSearchStep (X : Matrix (Fin d) (Fin n) ℝ)
    {Γ Γ' : Matrix (Fin n) (Fin k) ℝ} (hstep : IsLocalSearchStep X Γ Γ')
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) :
    0 ≤ frobInner (localGradient (liftedData X * Γ)) (Z - liftedData X * Γ') := by
  obtain ⟨W, hW, rfl⟩ := hZ
  have hmin : frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) Γ' ≤
      frobInner ((liftedData X)ᵀ * localGradient (liftedData X * Γ)) W := hstep.2 hW
  rw [frobInner_sub_right, frobInner_mul_right, frobInner_mul_right]; linarith

/-- Any stationary assignment `Γstar` defines a valid tight supporting hyperplane cut on
`projectedFeasibleSet X k`. -/
theorem frobInner_localGradient_sub_nonneg_of_isStationaryAssignment (X : Matrix (Fin d) (Fin n) ℝ)
    {Γstar : Matrix (Fin n) (Fin k) ℝ} (hstat : IsStationaryAssignment X Γstar)
    {Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hZ : Z ∈ projectedFeasibleSet X k) :
    0 ≤ frobInner (localGradient (liftedData X * Γstar)) (Z - liftedData X * Γstar) :=
  frobInner_localGradient_sub_nonneg_of_isLocalSearchStep X hstat hZ

end LocalOptimumAndSearch

/-! ### Least-squares Frobenius projection and outer-approximation convergence -/

section LeastSquaresProjection

private lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by simp [← norm_toEuclideanMat]
private lemma frobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by rw [← neg_sub B A, frobNorm_neg]
private lemma continuous_toEuclideanMat {m n : Type*} :
    Continuous (toEuclideanMat : Matrix m n ℝ → EuclideanSpace ℝ (m × n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2)

variable {d n k : ℕ}

/-- Least-squares Frobenius projection of `ZN` onto `projectedFeasibleSet X k`. -/
def IsLeastSquaresProj (X : Matrix (Fin d) (Fin n) ℝ)
    (ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ) : Prop :=
  Zhat ∈ projectedFeasibleSet X k ∧
    ∀ Z ∈ projectedFeasibleSet X k, frobNorm (Zhat - ZN) ^ 2 ≤ frobNorm (Z - ZN) ^ 2
lemma isLeastSquaresProj_def (X : Matrix (Fin d) (Fin n) ℝ)
    (ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    IsLeastSquaresProj X ZN Zhat = (Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, frobNorm (Zhat - ZN) ^ 2 ≤ frobNorm (Z - ZN) ^ 2) := rfl
@[simp, grind =] lemma isLeastSquaresProj_iff {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsLeastSquaresProj X ZN Zhat ↔ Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, frobNorm (Zhat - ZN) ^ 2 ≤ frobNorm (Z - ZN) ^ 2 := Iff.rfl

/-- Unsquared Frobenius-norm reformulation of `IsLeastSquaresProj`. -/
theorem isLeastSquaresProj_iff_frobNorm_le {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsLeastSquaresProj X ZN Zhat ↔ Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, frobNorm (Zhat - ZN) ≤ frobNorm (Z - ZN) :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)

/-- Variational separating-hyperplane characterization of `IsLeastSquaresProj`. -/
theorem isLeastSquaresProj_iff_frobInner_le_zero {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    IsLeastSquaresProj X ZN Zhat ↔ Zhat ∈ projectedFeasibleSet X k ∧
      ∀ Z ∈ projectedFeasibleSet X k, frobInner (ZN - Zhat) (Z - Zhat) ≤ 0 := by
  rw [isLeastSquaresProj_iff_frobNorm_le]
  refine and_congr_right fun hZhat ↦ ?_
  let K : Set (EuclideanSpace ℝ (Fin (d + 1) × Fin k)) :=
    toEuclideanMat '' projectedFeasibleSet X k
  have hK_conv : Convex ℝ K :=
    (convex_projectedFeasibleSet X k).linear_image toEuclideanMat.toLinearMap
  have hv : toEuclideanMat Zhat ∈ K := ⟨Zhat, hZhat, rfl⟩
  let u := toEuclideanMat ZN; let v := toEuclideanMat Zhat
  have hiInf : (‖u - v‖ = ⨅ w : K, ‖u - w‖) ↔
      ∀ Z ∈ projectedFeasibleSet X k, frobNorm (Zhat - ZN) ≤ frobNorm (Z - ZN) := by
    let : Nonempty K := ⟨⟨v, hv⟩⟩
    have hbdd : BddBelow (Set.range fun w : K ↦ ‖u - w‖) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
    refine ⟨fun heq Z hZ ↦ ?_, fun hall ↦ le_antisymm (le_ciInf ?_) (ciInf_le hbdd ⟨v, hv⟩)⟩
    · have hle : ‖u - v‖ ≤ ‖u - (⟨toEuclideanMat Z, ⟨Z, hZ, rfl⟩⟩ : K)‖ :=
        heq ▸ ciInf_le hbdd ⟨toEuclideanMat Z, ⟨Z, hZ, rfl⟩⟩
      simpa [u, v, ← map_sub, frobNorm_sub_comm] using hle
    · rintro ⟨_, ⟨Z, hZ, rfl⟩⟩; simpa [u, v, ← map_sub, frobNorm_sub_comm] using hall Z hZ
  rw [← hiInf, norm_eq_iInf_iff_real_inner_le_zero hK_conv hv]
  refine ⟨fun h Z hZ ↦ by simpa [u, v, ← map_sub] using h (toEuclideanMat Z) ⟨Z, hZ, rfl⟩, ?_⟩
  rintro h _ ⟨Z, hZ, rfl⟩; simpa [u, v, ← map_sub] using h Z hZ

/-- Uniqueness of the least-squares Frobenius projection onto `projectedFeasibleSet X k`. -/
theorem eq_of_isLeastSquaresProj {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Z₁ Z₂ : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (h₁ : IsLeastSquaresProj X ZN Z₁) (h₂ : IsLeastSquaresProj X ZN Z₂) : Z₁ = Z₂ := by
  obtain ⟨hZ₁_mem, h₁_var⟩ := isLeastSquaresProj_iff_frobInner_le_zero.mp h₁
  obtain ⟨hZ₂_mem, h₂_var⟩ := isLeastSquaresProj_iff_frobInner_le_zero.mp h₂
  have hv1 := h₁_var Z₂ hZ₂_mem; have hv2 := h₂_var Z₁ hZ₁_mem
  have hident : frobInner (Z₂ - Z₁) (Z₂ - Z₁) =
      frobInner (ZN - Z₁) (Z₂ - Z₁) + frobInner (ZN - Z₂) (Z₁ - Z₂) := by
    have hsub2 : Z₁ - Z₂ = -(Z₂ - Z₁) := by abel
    have hleft : (ZN - Z₁) - (ZN - Z₂) = Z₂ - Z₁ := by abel
    rw [hsub2, ← neg_one_smul ℝ (Z₂ - Z₁), frobInner_smul_right, ← hleft,
      sub_eq_add_neg (ZN - Z₁), frobInner_add_left, ← neg_one_smul ℝ (ZN - Z₂),
      frobInner_smul_left]
  have hsq0 : frobNorm (Z₂ - Z₁) ^ 2 = 0 := by
    rw [frobNorm_sq]; exact le_antisymm (by linarith) (frobInner_self_nonneg _)
  exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- Existence and uniqueness of `IsLeastSquaresProj` whenever `1 ≤ k` and `k ≤ n`. -/
theorem existsUnique_isLeastSquaresProj (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin d) (Fin n) ℝ)
    (ZN : Matrix (Fin (d + 1)) (Fin k) ℝ) : ∃! Zhat, IsLeastSquaresProj X ZN Zhat := by
  let K : Set (EuclideanSpace ℝ (Fin (d + 1) × Fin k)) :=
    toEuclideanMat '' projectedFeasibleSet X k
  have hK_ne : K.Nonempty := (nonempty_projectedFeasibleSet X hk hkn).image _
  have hK_comp : IsCompact K := (isCompact_projectedFeasibleSet X k).image continuous_toEuclideanMat
  have hK_conv : Convex ℝ K :=
    (convex_projectedFeasibleSet X k).linear_image toEuclideanMat.toLinearMap
  obtain ⟨v, ⟨Zhat, hZhat_mem, rfl⟩, hv_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp.isComplete hK_conv (toEuclideanMat ZN)
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hK_conv ⟨Zhat, hZhat_mem, rfl⟩).mp hv_min
  have hproj : IsLeastSquaresProj X ZN Zhat :=
    isLeastSquaresProj_iff_frobInner_le_zero.mpr ⟨hZhat_mem, fun Z hZ ↦ by
      simpa [← map_sub] using hvar (toEuclideanMat Z) ⟨Z, hZ, rfl⟩⟩
  exact ⟨Zhat, hproj, fun _ hZ' ↦ eq_of_isLeastSquaresProj hZ' hproj⟩

/-- Half-space inequality $\langle Z_N - \hat{Z}, Z - \hat{Z} \rangle \le 0$. -/
def SatisfiesLeastSquaresCut (ZN Zhat Z : Matrix (Fin (d + 1)) (Fin k) ℝ) : Prop :=
  frobInner (ZN - Zhat) (Z - Zhat) ≤ 0
lemma satisfiesLeastSquaresCut_def (ZN Zhat Z : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesLeastSquaresCut ZN Zhat Z = (frobInner (ZN - Zhat) (Z - Zhat) ≤ 0) := rfl
@[simp, grind =] lemma satisfiesLeastSquaresCut_iff {ZN Zhat Z : Matrix (Fin (d + 1)) (Fin k) ℝ} :
    SatisfiesLeastSquaresCut ZN Zhat Z ↔ frobInner (ZN - Zhat) (Z - Zhat) ≤ 0 := Iff.rfl

/-- Every point of `projectedFeasibleSet X k` satisfies the least-squares cut of `Zhat`. -/
theorem satisfiesLeastSquaresCut_of_mem_projectedFeasibleSet {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat Z : Matrix (Fin (d + 1)) (Fin k) ℝ} (hproj : IsLeastSquaresProj X ZN Zhat)
    (hZ : Z ∈ projectedFeasibleSet X k) : SatisfiesLeastSquaresCut ZN Zhat Z :=
  (isLeastSquaresProj_iff_frobInner_le_zero.mp hproj).2 Z hZ

/-- Tightness of `SatisfiesLeastSquaresCut` at `Zhat`. -/
theorem satisfiesLeastSquaresCut_self_right (ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ) :
    SatisfiesLeastSquaresCut ZN Zhat Zhat := by simp [SatisfiesLeastSquaresCut]

/-- Zero projection distance occurs if and only if `ZN` lies in `projectedFeasibleSet X k`. -/
theorem frobNorm_sub_eq_zero_iff_mem_projectedFeasibleSet {X : Matrix (Fin d) (Fin n) ℝ}
    {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ} (hproj : IsLeastSquaresProj X ZN Zhat) :
    frobNorm (Zhat - ZN) = 0 ↔ ZN ∈ projectedFeasibleSet X k := by
  refine ⟨fun h0 ↦ (sub_eq_zero.mp (frobNorm_eq_zero.mp h0)) ▸ hproj.1, fun hZN ↦ ?_⟩
  have hle := hproj.2 ZN hZN
  simp only [sub_self, frobNorm_eq_zero.mpr rfl, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- Zero-distance global optimality certificate on `projectedFeasibleSet X k`. -/
theorem isGlobalOpt_of_frobNorm_sub_eq_zero {X : Matrix (Fin d) (Fin n) ℝ}
    {P : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hsub : projectedFeasibleSet X k ⊆ P) (hmin : IsMinOn (liftedObjective X) P ZN)
    (hproj : IsLeastSquaresProj X ZN Zhat) (hzero : frobNorm (Zhat - ZN) = 0) :
    Zhat = ZN ∧ IsMinOn (liftedObjective X) (projectedFeasibleSet X k) Zhat ∧
      liftedObjective X Zhat = kMeansOptVal X k := by
  have hZeq : Zhat = ZN := sub_eq_zero.mp (frobNorm_eq_zero.mp hzero); subst hZeq
  have hminF : IsMinOn (liftedObjective X) (projectedFeasibleSet X k) Zhat :=
    fun _ hZ ↦ hmin (hsub hZ)
  refine ⟨rfl, hminF, ?_⟩
  rw [← sInf_liftedObjective_projectedFeasibleSet_eq_kMeansOptVal]; symm
  refine IsLeast.csInf_eq ⟨⟨Zhat, hproj.1, rfl⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩; exact hminF hZ

/-- Strict separation: `0 < frobNorm (Zhat - ZN)` refutes `SatisfiesLeastSquaresCut ZN Zhat ZN`. -/
theorem not_satisfiesLeastSquaresCut_self {ZN Zhat : Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hpos : 0 < frobNorm (Zhat - ZN)) : ¬ SatisfiesLeastSquaresCut ZN Zhat ZN := by
  rw [satisfiesLeastSquaresCut_iff, ← frobNorm_sq, frobNorm_sub_comm]
  exact not_le_of_gt (sq_pos_of_pos hpos)

/-- Obtuse-angle Pythagorean inequality for points satisfying `SatisfiesLeastSquaresCut`. -/
theorem frobNorm_sq_add_le_of_satisfiesLeastSquaresCut
    {ZN Zhat Z' : Matrix (Fin (d + 1)) (Fin k) ℝ} (hcut : SatisfiesLeastSquaresCut ZN Zhat Z') :
    frobNorm (Zhat - ZN) ^ 2 + frobNorm (Z' - Zhat) ^ 2 ≤ frobNorm (Z' - ZN) ^ 2 := by
  have hsplit : Z' - ZN = (Z' - Zhat) - (ZN - Zhat) := by abel
  have hexp : frobNorm ((Z' - Zhat) - (ZN - Zhat)) ^ 2 =
      frobNorm (Z' - Zhat) ^ 2 + frobNorm (ZN - Zhat) ^ 2 -
        2 * frobInner (ZN - Zhat) (Z' - Zhat) := by
    simp only [← norm_toEuclideanMat, ← inner_toEuclideanMat, map_sub]
    rw [norm_sub_sq_real, real_inner_comm]; ring
  rw [hsplit, hexp, frobNorm_sub_comm Zhat ZN]
  linarith [show frobInner (ZN - Zhat) (Z' - Zhat) ≤ 0 from hcut]

/-- Distance lower bound: `SatisfiesLeastSquaresCut ZN Zhat Z'` implies
`frobNorm (Zhat - ZN) ≤ frobNorm (Z' - ZN)`. -/
theorem frobNorm_sub_ge_of_satisfiesLeastSquaresCut
    {ZN Zhat Z' : Matrix (Fin (d + 1)) (Fin k) ℝ} (hcut : SatisfiesLeastSquaresCut ZN Zhat Z') :
    frobNorm (Zhat - ZN) ≤ frobNorm (Z' - ZN) :=
  (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
    (by linarith [frobNorm_sq_add_le_of_satisfiesLeastSquaresCut hcut,
      sq_nonneg (frobNorm (Z' - Zhat))])

/-- Outer-approximation invariance under iterative least-squares separating cuts. -/
theorem projectedFeasibleSet_subset_of_leastSquaresCut {X : Matrix (Fin d) (Fin n) ℝ}
    {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hFP0 : projectedFeasibleSet X k ⊆ P 0) (hZhat : ∀ N, IsLeastSquaresProj X (ZN N) (Zhat N))
    (hPeq : ∀ N, P (N + 1) = {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    ∀ N, projectedFeasibleSet X k ⊆ P N := fun N ↦ by
  induction N with
  | zero => exact hFP0
  | succ N ih =>
    rw [hPeq N]
    exact fun Z hZ ↦ ⟨ih hZ, satisfiesLeastSquaresCut_of_mem_projectedFeasibleSet (hZhat N) hZ⟩

private lemma antitone_outerApprox {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hPstep : ∀ N, P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    Antitone P := antitone_nat_of_succ_le fun N _ hZ ↦ ((hPstep N) hZ).1

/-- Sequential-compactness convergence of the least-squares projection distance: for any compact
outer bounding set `B` with `P 0 ⊆ B`, iterates `ZN N ∈ P N`, and outer approximations refining
`P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}`,
`frobNorm (Zhat N - ZN N) → 0` as `N → ∞`. -/
theorem tendsto_leastSquares_projDist_zero {B : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    (hB : IsCompact B) {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ} (hP0 : P 0 ⊆ B) (hZN : ∀ N, ZN N ∈ P N)
    (hPstep : ∀ N, P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    Filter.Tendsto (fun N ↦ frobNorm (Zhat N - ZN N)) Filter.atTop (𝓝 0) := by
  have hanti := antitone_outerApprox hPstep
  have hZNB : ∀ N, ZN N ∈ B := fun N ↦ hP0 (hanti (Nat.zero_le N) (hZN N))
  have hsep : ∀ {N M : ℕ}, N < M →
      frobNorm (Zhat N - ZN N) ≤ dist (toEuclideanMat (ZN M)) (toEuclideanMat (ZN N)) := by
    intro N M hlt
    rw [dist_eq_norm, ← map_sub, norm_toEuclideanMat]
    exact frobNorm_sub_ge_of_satisfiesLeastSquaresCut
      ((hPstep N) (hanti (Nat.succ_le_of_lt hlt) (hZN M))).2
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ N in Filter.atTop, ε ≤ frobNorm (Zhat N - ZN N) :=
    Filter.frequently_atTop.mpr fun K ↦ by
      obtain ⟨N, hNK, hdist⟩ := hfreq K
      exact ⟨N, hNK, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hdist⟩
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨a, -, φ, hφ_mono, hconv⟩ :=
    (hB.image continuous_toEuclideanMat).tendsto_subseq (fun m ↦ ⟨ZN (ψ m), hZNB (ψ m), rfl⟩)
  let σ : ℕ → ℕ := ψ ∘ φ
  have hσ_mono : StrictMono σ := hψ_mono.comp hφ_mono
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (half_pos hε)
  have hd1 : dist (toEuclideanMat (ZN (σ K))) a < ε / 2 := hK K le_rfl
  have hd2 : dist (toEuclideanMat (ZN (σ (K + 1)))) a < ε / 2 := hK (K + 1) (Nat.le_succ K)
  have h1 : ε ≤ frobNorm (Zhat (σ K) - ZN (σ K)) := hψ_ge (φ K)
  linarith [hd1, hd2, h1, hsep (hσ_mono (Nat.lt_succ_self K)),
    dist_triangle_right (toEuclideanMat (ZN (σ (K + 1)))) (toEuclideanMat (ZN (σ K))) a]

/-- Objective-gap convergence: on any compact `B` with `0 < countPart Z j`, uniform continuity of
`liftedObjective X` yields `liftedObjective X (Zhat N) - liftedObjective X (ZN N) → 0`. -/
theorem tendsto_leastSquares_gap_zero (X : Matrix (Fin d) (Fin n) ℝ)
    {B : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hB : IsCompact B)
    (hB_pos : ∀ Z ∈ B, ∀ j, 0 < countPart Z j) {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ}
    (hP0 : P 0 ⊆ B) (hFP0 : projectedFeasibleSet X k ⊆ P 0) (hZN : ∀ N, ZN N ∈ P N)
    (hZhat : ∀ N, IsLeastSquaresProj X (ZN N) (Zhat N))
    (hPstep : ∀ N, P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    Filter.Tendsto (fun N ↦ liftedObjective X (Zhat N) - liftedObjective X (ZN N))
      Filter.atTop (𝓝 0) := by
  have hdist := tendsto_leastSquares_projDist_zero hB hP0 hZN hPstep
  have hanti := antitone_outerApprox hPstep
  have hZNB : ∀ N, ZN N ∈ B := fun N ↦ hP0 (hanti (Nat.zero_le N) (hZN N))
  have hZhatB : ∀ N, Zhat N ∈ B := fun N ↦ hP0 (hFP0 (hZhat N).1)
  have huc := hB.uniformContinuousOn_of_continuous ((continuousOn_liftedObjective X).mono hB_pos)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdist δ hδ
  refine ⟨K, fun N hNK ↦ ?_⟩
  have hN_lt : dist (Zhat N) (ZN N) < δ := by
    have h := hK N hNK
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _), ← norm_matrix_eq_frobNorm,
      ← dist_eq_norm] at h
  simpa [Real.dist_eq] using huc_δ (Zhat N) (hZhatB N) (ZN N) (hZNB N) hN_lt

/-- Global optimal-value convergence: when each `ZN N` globally minimizes `liftedObjective X` over
`P N ⊇ projectedFeasibleSet X k`, both `liftedObjective X (ZN N)` and `liftedObjective X (Zhat N)`
converge to `kMeansOptVal X k`. -/
theorem tendsto_leastSquares_optVal (X : Matrix (Fin d) (Fin n) ℝ)
    {B : Set (Matrix (Fin (d + 1)) (Fin k) ℝ)} (hB : IsCompact B)
    (hB_pos : ∀ Z ∈ B, ∀ j, 0 < countPart Z j) {P : ℕ → Set (Matrix (Fin (d + 1)) (Fin k) ℝ)}
    {ZN Zhat : ℕ → Matrix (Fin (d + 1)) (Fin k) ℝ} (hP0 : P 0 ⊆ B)
    (hFP : ∀ N, projectedFeasibleSet X k ⊆ P N) (hZN : ∀ N, ZN N ∈ P N)
    (hmin : ∀ N, IsMinOn (liftedObjective X) (P N) (ZN N))
    (hZhat : ∀ N, IsLeastSquaresProj X (ZN N) (Zhat N))
    (hPstep : ∀ N, P (N + 1) ⊆ {Z ∈ P N | SatisfiesLeastSquaresCut (ZN N) (Zhat N) Z}) :
    Filter.Tendsto (fun N ↦ liftedObjective X (ZN N)) Filter.atTop (𝓝 (kMeansOptVal X k)) ∧
      Filter.Tendsto (fun N ↦ liftedObjective X (Zhat N)) Filter.atTop (𝓝 (kMeansOptVal X k)) := by
  have hgap := tendsto_leastSquares_gap_zero X hB hB_pos hP0 (hFP 0) hZN hZhat hPstep
  have hbounds : ∀ N, liftedObjective X (ZN N) ≤ kMeansOptVal X k ∧
      kMeansOptVal X k ≤ liftedObjective X (Zhat N) := fun N ↦ by
    rw [← sInf_liftedObjective_projectedFeasibleSet_eq_kMeansOptVal]
    have hbdd : BddBelow (liftedObjective X '' projectedFeasibleSet X k) :=
      ⟨liftedObjective X (ZN N), by rintro _ ⟨Z, hZ, rfl⟩; exact hmin N (hFP N hZ)⟩
    exact ⟨le_csInf ⟨liftedObjective X (Zhat N), Zhat N, (hZhat N).1, rfl⟩
        (by rintro _ ⟨Z, hZ, rfl⟩; exact hmin N (hFP N hZ)),
      csInf_le hbdd ⟨Zhat N, (hZhat N).1, rfl⟩⟩
  have hlow : Filter.Tendsto (fun N ↦ kMeansOptVal X k -
      (liftedObjective X (Zhat N) - liftedObjective X (ZN N)))
      Filter.atTop (𝓝 (kMeansOptVal X k)) := by
    simpa using (tendsto_const_nhds (x := kMeansOptVal X k)).sub hgap
  have hZN_conv := tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun N ↦ by linarith [(hbounds N).2]) (fun N ↦ (hbounds N).1)
  have heq : (fun N ↦ liftedObjective X (Zhat N)) = fun N ↦
      liftedObjective X (ZN N) + (liftedObjective X (Zhat N) - liftedObjective X (ZN N)) :=
    funext fun _ ↦ by ring
  exact ⟨hZN_conv, heq ▸ by simpa using hZN_conv.add hgap⟩

end LeastSquaresProjection

/-! ### Joint intended-domain non-vacuity witnesses on $d = 1, n = 3, k = 2$ -/

section NonVacuityWitnesses

private lemma liftedData_fin1_mul_apply (X : Matrix (Fin 1) (Fin 3) ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 3) (j : Fin 2) :
    ((liftedData X)ᵀ * D) i j = X 0 i * D 0 j + D 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  simp only [Matrix.transpose_apply, liftedData_castSucc, liftedData_last, one_mul]; rfl

private lemma liftedData_fin1_assign (X : Matrix (Fin 1) (Fin 3) ℝ)
    (Γ : Matrix (Fin 3) (Fin 2) ℝ) (j : Fin 2) :
    (liftedData X * Γ) 0 j = X 0 0 * Γ 0 j + X 0 1 * Γ 1 j + X 0 2 * Γ 2 j ∧
      (liftedData X * Γ) 1 j = Γ 0 j + Γ 1 j + Γ 2 j := by
  refine ⟨?_, ?_⟩
  · change (liftedData X * Γ) (0 : Fin 1).castSucc j = _
    rw [liftedData_mul_castSucc, Matrix.mul_apply, Fin.sum_univ_three]
  · change (liftedData X * Γ) (Fin.last 1) j = _
    rw [liftedData_mul_last, colSum_def, Fin.sum_univ_three]

private lemma localGradient_liftedData_fin1 (X : Matrix (Fin 1) (Fin 3) ℝ)
    (Γ : Matrix (Fin 3) (Fin 2) ℝ) (j : Fin 2) :
    localGradient (liftedData X * Γ) 0 j =
      -(2 * (X 0 0 * Γ 0 j + X 0 1 * Γ 1 j + X 0 2 * Γ 2 j) / (Γ 0 j + Γ 1 j + Γ 2 j)) ∧
    localGradient (liftedData X * Γ) 1 j =
      (X 0 0 * Γ 0 j + X 0 1 * Γ 1 j + X 0 2 * Γ 2 j) ^ 2 / (Γ 0 j + Γ 1 j + Γ 2 j) ^ 2 := by
  obtain ⟨hz0, hz1⟩ := liftedData_fin1_assign X Γ j
  refine ⟨?_, ?_⟩
  · rw [← hz0, ← hz1]; exact localGradient_castSucc (liftedData X * Γ) 0 j
  · have hlast := localGradient_last (liftedData X * Γ) j
    rw [Fin.sum_univ_one] at hlast
    change localGradient (liftedData X * Γ) 1 j =
      (liftedData X * Γ) 0 j ^ 2 / (liftedData X * Γ) 1 j ^ 2 at hlast
    rwa [hz0, hz1] at hlast

/-- Non-vacuity witness on `d = 1, n = 3, k = 2` (three distinct data points `0, 1, 3` in `ℝ¹`):
exhibits a non-degenerate basic optimal assignment with strictly positive reduced costs, a nonzero
tight-cut perturbation preserving LP optimality, a strict-descent binary local-search step landing
at a stationary assignment, and a strict least-squares Frobenius projection cut. -/
theorem exists_nontrivial_sensitivity_and_leastSquares_witness :
    ∃ (X : Matrix (Fin 1) (Fin 3) ℝ) (f : Fin 3 → Fin 2)
      (Γ₀ Γstar : Matrix (Fin 3) (Fin 2) ℝ) (t : Matrix (Fin 2) (Fin 2) ℝ)
      (ZN Zhat : Matrix (Fin 2) (Fin 2) ℝ),
      dataPoint X 0 ≠ dataPoint X 1 ∧ Γ₀ ∈ assignmentSet 3 2 ∧ Γstar ∈ assignmentSet 3 2 ∧
      IsUnit ((stdLpMatrix 3 2).submatrix id (assignmentBasis f ∘ Sum.inl)).det ∧
      (∀ q, 0 < nonbasisReducedCost (stdLpMatrix 3 2) (assignmentBasis f)
        (stdLpCost X (localGradient (liftedData X * Γstar))) q) ∧
      t ≠ 0 ∧ IsTightCutPerturbation X (assignmentBasis f) ∅ 0 t ∧
      IsMinOn (fun Γ ↦ frobInner (localGradient (liftedData X * Γstar) + t) (liftedData X * Γ))
        (relaxedAssignmentSet 3 2) Γstar ∧
      IsLocalSearchStep X Γ₀ Γstar ∧ concaveAssignObj X Γstar < concaveAssignObj X Γ₀ ∧
      IsStationaryAssignment X Γstar ∧ IsLeastSquaresProj X ZN Zhat ∧
      0 < frobNorm (Zhat - ZN) ∧ ¬ SatisfiesLeastSquaresCut ZN Zhat ZN := by
  let X : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3
  let f : Fin 3 → Fin 2 := fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1
  let f₀ : Fin 3 → Fin 2 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 1
  let Γstar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = f i then 1 else 0
  let Γ₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = f₀ i then 1 else 0
  have hX_ne : dataPoint X 0 ≠ dataPoint X 1 := fun heq ↦ by
    have h01 : (dataPoint X 0).ofLp 0 = (dataPoint X 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) heq
    norm_num [X] at h01
  have hΓstar_bin : Γstar ∈ assignmentSet 3 2 := mem_assignmentSet_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Γstar, f],
      fun i ↦ by rw [rowSum_def, Fin.sum_univ_two]; fin_cases i <;> norm_num [Γstar, f],
      fun j ↦ by rw [colSum_def, Fin.sum_univ_three]; fin_cases j <;> norm_num [Γstar, f]⟩
  have hΓ₀_bin : Γ₀ ∈ assignmentSet 3 2 := mem_assignmentSet_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Γ₀, f₀],
      fun i ↦ by rw [rowSum_def, Fin.sum_univ_two]; fin_cases i <;> norm_num [Γ₀, f₀],
      fun j ↦ by rw [colSum_def, Fin.sum_univ_three]; fin_cases j <;> norm_num [Γ₀, f₀]⟩
  have hAB := isUnit_det_stdLpMatrix_assignmentBasis f
  have hnb : nonbasisSelectMat (assignmentBasis f) *ᵥ
      packStdLp Γstar (fun j ↦ colSum Γstar j - 1) = 0 := by ext ⟨⟨j, i⟩, hji⟩; simp [Γstar, hji]
  let Dstar := localGradient (liftedData X * Γstar)
  have hDstar_vals : Dstar 0 0 = -1 ∧ Dstar 1 0 = 1 / 4 ∧ Dstar 0 1 = -6 ∧ Dstar 1 1 = 9 := by
    obtain ⟨h00, h10⟩ := localGradient_liftedData_fin1 X Γstar 0
    obtain ⟨h01, h11⟩ := localGradient_liftedData_fin1 X Γstar 1
    dsimp only [Dstar]; rw [h00, h10, h01, h11]; norm_num [X, Γstar, f]
  have hrc_pos : ∀ q, 0 < nonbasisReducedCost (stdLpMatrix 3 2) (assignmentBasis f)
      (stdLpCost X Dstar) q := by
    rintro ⟨⟨j, i⟩, hji⟩
    rw [nonbasisReducedCost_assignmentBasis_stdLpCost, liftedData_fin1_mul_apply,
      liftedData_fin1_mul_apply]
    fin_cases j <;> fin_cases i <;> first | exact False.elim (hji rfl) |
      norm_num [X, f, hDstar_vals.1, hDstar_vals.2.1, hDstar_vals.2.2.1, hDstar_vals.2.2.2]
  let t : Matrix (Fin 2) (Fin 2) ℝ := 1
  have ht_rc : 0 ≤ reducedCostSensitivityOp X (assignmentBasis f) *ᵥ vecMat t := by
    rw [← nonbasisReducedCost_stdLp_eq_mulVec, Pi.le_def]; rintro ⟨⟨j, i⟩, hji⟩
    rw [nonbasisReducedCost_assignmentBasis_stdLpCost, liftedData_fin1_mul_apply,
      liftedData_fin1_mul_apply]
    fin_cases j <;> fin_cases i <;> first | exact False.elim (hji rfl) | norm_num [t, X, f]
  have hrc_Dstar_nonneg : 0 ≤ nonbasisReducedCost (stdLpMatrix 3 2) (assignmentBasis f)
      (stdLpCost X Dstar) := fun q ↦ (hrc_pos q).le
  have hΓstar_rel := assignmentSet_subset_relaxed hΓstar_bin
  have hpert_min :=
    (isMinOn_and_tightCut_of_nonneg_sensitivity_mulVec X hAB hΓstar_rel hnb hrc_Dstar_nonneg
      ht_rc).1
  have hfeas_star := isPrimalFeasible_stdLp_iff.mpr ⟨hΓstar_rel, rfl⟩
  have hstat : IsStationaryAssignment X Γstar :=
    isStationaryAssignment_iff_lifted.mpr ⟨hΓstar_rel,
      ((isPrimalOptimal_stdLp_iff X Dstar).mp
        (isPrimalOptimal_of_nonneg_nonbasisReducedCost hAB hfeas_star hnb hrc_Dstar_nonneg)).2.2⟩
  let D₀ := localGradient (liftedData X * Γ₀)
  have hD₀_vals : D₀ 0 0 = 0 ∧ D₀ 1 0 = 0 ∧ D₀ 0 1 = -4 ∧ D₀ 1 1 = 4 := by
    obtain ⟨h00, h10⟩ := localGradient_liftedData_fin1 X Γ₀ 0
    obtain ⟨h01, h11⟩ := localGradient_liftedData_fin1 X Γ₀ 1
    dsimp only [D₀]; rw [h00, h10, h01, h11]; norm_num [X, Γ₀, f₀]
  have hrc_D₀_nonneg : 0 ≤ nonbasisReducedCost (stdLpMatrix 3 2) (assignmentBasis f)
      (stdLpCost X D₀) := by
    rw [Pi.le_def]; rintro ⟨⟨j, i⟩, hji⟩
    rw [nonbasisReducedCost_assignmentBasis_stdLpCost, liftedData_fin1_mul_apply,
      liftedData_fin1_mul_apply]
    fin_cases j <;> fin_cases i <;> first | exact False.elim (hji rfl) |
      norm_num [X, f, hD₀_vals.1, hD₀_vals.2.1, hD₀_vals.2.2.1, hD₀_vals.2.2.2]
  have hstep : IsLocalSearchStep X Γ₀ Γstar := ⟨hΓstar_rel, fun W hW ↦ by
    simpa only [frobInner_mul_right] using (((isPrimalOptimal_stdLp_iff X D₀).mp
      (isPrimalOptimal_of_nonneg_nonbasisReducedCost hAB hfeas_star hnb hrc_D₀_nonneg)).2.2 hW)⟩
  have hobj_lt : concaveAssignObj X Γstar < concaveAssignObj X Γ₀ := by
    rw [← liftedObjective_mul_eq X Γstar, ← liftedObjective_mul_eq X Γ₀,
      liftedObjective_def, liftedObjective_def, Fin.sum_univ_two, Fin.sum_univ_two,
      colTerm_eq, colTerm_eq, colTerm_eq, colTerm_eq]
    simp only [Fin.sum_univ_one, zCol_apply]
    obtain ⟨hz00, hz10⟩ := liftedData_fin1_assign X Γstar 0
    obtain ⟨hz01, hz11⟩ := liftedData_fin1_assign X Γstar 1
    obtain ⟨hw00, hw10⟩ := liftedData_fin1_assign X Γ₀ 0
    obtain ⟨hw01, hw11⟩ := liftedData_fin1_assign X Γ₀ 1
    have hval1 : (-(liftedData X * Γstar) 0 0 ^ 2 / (liftedData X * Γstar) 1 0 +
        -(liftedData X * Γstar) 0 1 ^ 2 / (liftedData X * Γstar) 1 1) = -(19 / 2 : ℝ) := by
      rw [hz00, hz10, hz01, hz11]; norm_num [X, Γstar, f]
    have hval2 : (-(liftedData X * Γ₀) 0 0 ^ 2 / (liftedData X * Γ₀) 1 0 +
        -(liftedData X * Γ₀) 0 1 ^ 2 / (liftedData X * Γ₀) 1 1) = -8 := by
      rw [hw00, hw10, hw01, hw11]; norm_num [X, Γ₀, f₀]
    change dataNormSqSum X + (-(liftedData X * Γstar) 0 0 ^ 2 / (liftedData X * Γstar) 1 0 +
        -(liftedData X * Γstar) 0 1 ^ 2 / (liftedData X * Γstar) 1 1) <
      dataNormSqSum X + (-(liftedData X * Γ₀) 0 0 ^ 2 / (liftedData X * Γ₀) 1 0 +
        -(liftedData X * Γ₀) 0 1 ^ 2 / (liftedData X * Γ₀) 1 1)
    rw [hval1, hval2]; linarith
  let ZN : Matrix (Fin 2) (Fin 2) ℝ := 0
  obtain ⟨Zhat, hZhat_proj, -⟩ :=
    existsUnique_isLeastSquaresProj (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) X ZN
  have hZhat_pos : 0 < frobNorm (Zhat - ZN) := by
    refine lt_of_le_of_ne (frobNorm_nonneg _) fun h0 ↦ ?_
    have hZeq : Zhat = 0 := by simpa [ZN] using frobNorm_eq_zero.mp h0.symm
    have hc1 := one_le_countPart_of_mem_projectedFeasibleSet hZhat_proj.1 0
    rw [hZeq, countPart_apply] at hc1; norm_num at hc1
  exact ⟨X, f, Γ₀, Γstar, t, ZN, Zhat, hX_ne, hΓ₀_bin, hΓstar_bin, hAB, hrc_pos, one_ne_zero,
    ⟨ht_rc, fun _ hP ↦ False.elim hP⟩, hpert_min, hstep, hobj_lt, hstat, hZhat_proj, hZhat_pos,
    not_satisfiesLeastSquaresCut_self hZhat_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_13595
