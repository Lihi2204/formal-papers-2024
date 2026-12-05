module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "An
   information-geometric approach for network decomposition using the q-state Potts model",
   arXiv:2406.17144 (v1), https://arxiv.org/abs/2406.17144. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2406_17144.FisherInfo

/-!
# Tensorial Fisher Information and Local Shape Operator

Formalizes Section 5.2 of Alexandre L. M. Levada, *An information-geometric approach for network
decomposition using the q-state Potts model* (`arXiv:2406.17144v1`).

## Main declarations

- `matrixEntrySum`: elementwise matrix sum $\lVert M \rVert_+ = \sum_{r, c} M_{r, c}$.
- `pottsDiffVec` ($\vec{v}_i$), `pottsWeightVec` ($\vec{w}_i$), `pottsCountMat` ($A_i$),
  `pottsCountDiffMat` ($B_i$), and `pottsLambdaMat` ($\Lambda_i = A_i \odot B_i$) (Eqs. 22–24).
- `localFirstFisher_eq_tensor` and `localSecondFisher_eq_tensor`: exact Hadamard/Kronecker
  tensorial reformulations of $\Phi_i(\beta)$ (Eq. 25) and $\Psi_i(\beta)$ (Eq. 26).
- `matrixShapeOperator` and `scalarShapeOperator`: shape operator $P = -\mathbb{II}\mathbb{I}^{-1}$
  (Def. 3) and its 1D parametric specialization.
- `localShapeScore`: regularized local shape-operator curvature score $S_i(\beta)$ (Eq. 28) with
  positivity of denominator (`localShapeScore_denom_pos`), non-positivity
  (`localShapeScore_nonpos`), vanishing characterization (`localShapeScore_eq_zero_iff`), and
  zero-regularization limit (`localShapeScore_zero_reg_eq_ratio`).

## Source correspondence

- `paper.tex:229-268` (Eqs. 22–26): `matrixEntrySum`, `pottsDiffVec`, `pottsWeightVec`,
  `pottsCountMat`, `pottsCountDiffMat`, `pottsLambdaMat`, `localFirstFisher_eq_tensor`,
  `localSecondFisher_eq_tensor`.
- `paper.tex:270-281` (Def. 3, Eq. 28): `matrixShapeOperator`, `scalarShapeOperator`,
  `localShapeScore`, `paperDefaultReg`.
-/

public section

namespace Papers.arxiv_2406_17144

open Finset Matrix

section MatrixSumNorm

/-- Summation $\lVert M \rVert_+ = \sum_{r, c} M_{r, c}$ of all entries of a matrix $M$. -/
def matrixEntrySum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ r : m, ∑ c : n, M r c

lemma matrixEntrySum_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixEntrySum M = ∑ r : m, ∑ c : n, M r c := by
  unfold matrixEntrySum
  rfl

/-- If every entry of $M$ is non-negative, then $\lVert M \rVert_+ \ge 0$. -/
theorem matrixEntrySum_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : ∀ r c, 0 ≤ M r c) :
    0 ≤ matrixEntrySum M := by
  rw [matrixEntrySum_def]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ hM r c

/-- Multiplicativity of $\lVert \cdot \rVert_+$ under Kronecker products:
$\lVert A \otimes_k B \rVert_+ = \lVert A \rVert_+ \cdot \lVert B \rVert_+$. -/
theorem matrixEntrySum_kronecker {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    matrixEntrySum (Matrix.kronecker A B) = matrixEntrySum A * matrixEntrySum B := by
  simp only [matrixEntrySum_def, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_lhs =>
    arg 2
    ext r'
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_mul_sum Finset.univ Finset.univ (fun c ↦ A r c) (fun c ↦ B j c)).symm

end MatrixSumNorm

section PottsTensors

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Difference vector $\vec{v}_i \in \mathbb{R}^q$ with entries $U_i(x_i) - U_i(\ell)$ (Eq. 22). -/
def pottsDiffVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) : Fin q → ℝ :=
  fun l ↦ (neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i l : ℝ)

lemma pottsDiffVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (l : Fin q) :
    pottsDiffVec G x i l =
      (neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i l : ℝ) := by
  unfold pottsDiffVec
  rfl

/-- Exponential weight vector $\vec{w}_i \in \mathbb{R}^q$ with entries $\exp(\beta U_i(\ell))$
(Eq. 22). -/
noncomputable def pottsWeightVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : Fin q → ℝ :=
  fun l ↦ Real.exp (β * (neighborLabelCount G x i l : ℝ))

lemma pottsWeightVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) (l : Fin q) :
    pottsWeightVec G x i β l = Real.exp (β * (neighborLabelCount G x i l : ℝ)) := by
  unfold pottsWeightVec
  rfl

/-- Column matrix representation of $\vec{v}_i$. -/
def pottsDiffCol (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) : Matrix (Fin q) (Fin 1) ℝ :=
  Matrix.of fun l _ ↦ pottsDiffVec G x i l

/-- Column matrix representation of $\vec{w}_i$. -/
noncomputable def pottsWeightCol (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : Matrix (Fin q) (Fin 1) ℝ :=
  Matrix.of fun l _ ↦ pottsWeightVec G x i β l

/-- Matrix $A_i \in \mathbb{R}^{q \times q}$ with constant rows $(A_i)_{\ell, k} = U_i(\ell)$
(Eq. 23). -/
def pottsCountMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun l _ ↦ (neighborLabelCount G x i l : ℝ)

/-- Skew-symmetric difference matrix $B_i \in \mathbb{R}^{q \times q}$ with entries
$(B_i)_{\ell, k} = U_i(\ell) - U_i(k)$ (Eq. 24). -/
def pottsCountDiffMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun l k ↦ (neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)

/-- Hadamard product matrix $\Lambda_i = A_i \odot B_i$ with entries
$(\Lambda_i)_{\ell, k} = U_i(\ell)(U_i(\ell) - U_i(k))$. -/
def pottsLambdaMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.hadamard (pottsCountMat G x i) (pottsCountDiffMat G x i)

@[simp]
theorem pottsLambdaMat_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (l k : Fin q) :
    pottsLambdaMat G x i l k =
      (neighborLabelCount G x i l : ℝ) *
        ((neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)) := by
  unfold pottsLambdaMat pottsCountMat pottsCountDiffMat
  simp

/-- Outer Kronecker product $\vec{w}_i \otimes \vec{w}_i^T$. -/
noncomputable def pottsWeightOuter (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : Matrix (Fin q × Fin 1) (Fin 1 × Fin q) ℝ :=
  Matrix.kronecker (pottsWeightCol G x i β) (pottsWeightCol G x i β)ᵀ

/-- Outer Kronecker product $(\vec{v}_i \odot \vec{w}_i) \otimes (\vec{v}_i \odot \vec{w}_i)^T$. -/
noncomputable def pottsWeightedDiffOuter (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : Matrix (Fin q × Fin 1) (Fin 1 × Fin q) ℝ :=
  let u := Matrix.hadamard (pottsDiffCol G x i) (pottsWeightCol G x i β)
  Matrix.kronecker u uᵀ

/-- Hadamard product $\Lambda_i \odot (\vec{w}_i \otimes \vec{w}_i^T)$ on the outer-product index
grid. -/
noncomputable def pottsLambdaHadWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) : Matrix (Fin q × Fin 1) (Fin 1 × Fin q) ℝ :=
  Matrix.hadamard ((pottsLambdaMat G x i).submatrix Prod.fst Prod.snd)
    (pottsWeightOuter G x i β)

theorem matrixEntrySum_pottsWeightOuter (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    matrixEntrySum (pottsWeightOuter G x i β) =
      ∑ l : Fin q, ∑ k : Fin q,
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ))) := by
  unfold pottsWeightOuter pottsWeightCol pottsWeightVec
  simp only [matrixEntrySum_def, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.exp_add, ← mul_add]

theorem matrixEntrySum_pottsWeightedDiffOuter (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    matrixEntrySum (pottsWeightedDiffOuter G x i β) =
      ∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i l : ℝ)) *
        ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ))) := by
  unfold pottsWeightedDiffOuter pottsDiffCol pottsWeightCol pottsDiffVec pottsWeightVec
  simp only [matrixEntrySum_def, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, Real.exp_add]
  ring

theorem matrixEntrySum_pottsLambdaHadWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    matrixEntrySum (pottsLambdaHadWeight G x i β) =
      ∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) ^ 2 -
          (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ))) := by
  unfold pottsLambdaHadWeight pottsWeightOuter pottsWeightCol pottsWeightVec
  simp only [matrixEntrySum_def, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.hadamard_apply, Matrix.submatrix_apply, pottsLambdaMat_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.exp_add, ← mul_add]
  ring

/-- Tensorial formula for $\Phi_i(\beta)$ in terms of Hadamard and Kronecker products (Eq. 25):
$\Phi_i(\beta) = \lVert (\vec{v}_i \odot \vec{w}_i) \otimes (\vec{v}_i \odot \vec{w}_i)^T \rVert_+ /
\lVert \vec{w}_i \otimes \vec{w}_i^T \rVert_+$. -/
theorem localFirstFisher_eq_tensor [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localFirstFisher G x i β =
      matrixEntrySum (pottsWeightedDiffOuter G x i β) /
        matrixEntrySum (pottsWeightOuter G x i β) := by
  rw [localFirstFisher_eq_double_sum, matrixEntrySum_pottsWeightedDiffOuter,
    matrixEntrySum_pottsWeightOuter]

/-- Tensorial formula for $\Psi_i(\beta)$ in terms of Hadamard and Kronecker products (Eq. 26):
$\Psi_i(\beta) = \lVert \Lambda_i \odot (\vec{w}_i \otimes \vec{w}_i^T) \rVert_+ /
\lVert \vec{w}_i \otimes \vec{w}_i^T \rVert_+$. -/
theorem localSecondFisher_eq_tensor [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Fin q) (i : V) (β : ℝ) :
    localSecondFisher G x i β =
      matrixEntrySum (pottsLambdaHadWeight G x i β) /
        matrixEntrySum (pottsWeightOuter G x i β) := by
  rw [localSecondFisher_eq_double_sum, matrixEntrySum_pottsLambdaHadWeight,
    matrixEntrySum_pottsWeightOuter]

end PottsTensors

section ShapeOperator

/-- Matrix shape operator $P = -\mathbb{II} \cdot \mathbb{I}^{-1}$ of a surface or statistical
manifold with first fundamental form $\mathbb{I}$ and second fundamental form $\mathbb{II}$
(Def. 3). -/
noncomputable def matrixShapeOperator {n : Type*} [Fintype n] [DecidableEq n]
    (I II : Matrix n n ℝ) : Matrix n n ℝ :=
  -(II * I⁻¹)

/-- One-dimensional scalar shape operator $-\mathbb{II}(\theta) / \mathbb{I}(\theta)$ for a
one-parameter statistical model. -/
noncomputable def scalarShapeOperator (I II : ℝ) : ℝ :=
  -(II / I)

/-- Default regularization constant $\lambda = 0.001$ used in the local shape-operator score
(Eq. 28). -/
noncomputable def paperDefaultReg : ℝ := 1 / 1000

lemma paperDefaultReg_def : paperDefaultReg = 1 / 1000 := by
  unfold paperDefaultReg
  rfl

/-- The default regularization constant $\lambda = 0.001$ is strictly positive. -/
theorem paperDefaultReg_pos : 0 < paperDefaultReg := by
  rw [paperDefaultReg_def]
  norm_num

/-- Regularized local shape-operator curvature score $S_i(\beta)$ at vertex $i$ (Eq. 28):
$S_i(\beta) = -\lVert \Lambda_i \odot (\vec{w}_i \otimes \vec{w}_i^T) \rVert_+ /
(\lVert (\vec{v}_i \odot \vec{w}_i) \otimes (\vec{v}_i \odot \vec{w}_i)^T \rVert_+ + \lambda)$. -/
noncomputable def localShapeScore {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β lam : ℝ) : ℝ :=
  -(matrixEntrySum (pottsLambdaHadWeight G x i β) /
    (matrixEntrySum (pottsWeightedDiffOuter G x i β) + lam))

lemma localShapeScore_def {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β lam : ℝ) :
    localShapeScore G x i β lam =
      -(matrixEntrySum (pottsLambdaHadWeight G x i β) /
        (matrixEntrySum (pottsWeightedDiffOuter G x i β) + lam)) := by
  unfold localShapeScore
  rfl

/-- Numerator of the unregularized first-order tensor expression is always non-negative. -/
theorem matrixEntrySum_pottsWeightedDiffOuter_nonneg {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β : ℝ) :
    0 ≤ matrixEntrySum (pottsWeightedDiffOuter G x i β) := by
  rw [matrixEntrySum_pottsWeightedDiffOuter]
  have heq : (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i l : ℝ)) *
      ((neighborLabelCount G x i (x i) : ℝ) - (neighborLabelCount G x i k : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) =
    (∑ l : Fin q, ((neighborLabelCount G x i (x i) : ℝ) -
        (neighborLabelCount G x i l : ℝ)) *
      Real.exp (β * (neighborLabelCount G x i l : ℝ))) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.exp_add]
    ring
  rw [heq]
  exact sq_nonneg _

/-- Numerator of the second-order tensor expression is always non-negative. -/
theorem matrixEntrySum_pottsLambdaHadWeight_nonneg {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β : ℝ) :
    0 ≤ matrixEntrySum (pottsLambdaHadWeight G x i β) := by
  rw [matrixEntrySum_pottsLambdaHadWeight]
  have hswap : (∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i l : ℝ) ^ 2 -
        (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ)))) =
    (1 / 2 : ℝ) * ∑ l : Fin q, ∑ k : Fin q,
      ((neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)) ^ 2 *
      Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
        (neighborLabelCount G x i k : ℝ))) := by
    have hcomm : (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) ^ 2 -
          (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) =
      (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i k : ℝ) ^ 2 -
          (neighborLabelCount G x i k : ℝ) * (neighborLabelCount G x i l : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (neighborLabelCount G x i l : ℝ) (neighborLabelCount G x i k : ℝ)]
    linarith [show (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) - (neighborLabelCount G x i k : ℝ)) ^ 2 *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) =
      (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i l : ℝ) ^ 2 -
          (neighborLabelCount G x i l : ℝ) * (neighborLabelCount G x i k : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) +
      (∑ l : Fin q, ∑ k : Fin q,
        ((neighborLabelCount G x i k : ℝ) ^ 2 -
          (neighborLabelCount G x i k : ℝ) * (neighborLabelCount G x i l : ℝ)) *
        Real.exp (β * ((neighborLabelCount G x i l : ℝ) +
          (neighborLabelCount G x i k : ℝ)))) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring]
  rw [hswap]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- For any positive regularization $\lambda > 0$, the denominator of $S_i(\beta)$ is strictly
positive, preventing division by zero even when $\Phi_i(\beta) = 0$. -/
theorem localShapeScore_denom_pos {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β lam : ℝ)
    (hlam : 0 < lam) :
    0 < matrixEntrySum (pottsWeightedDiffOuter G x i β) + lam :=
  add_pos_of_nonneg_of_pos (matrixEntrySum_pottsWeightedDiffOuter_nonneg G x i β) hlam

/-- For any positive regularization $\lambda > 0$, the local shape-operator score satisfies
$S_i(\beta) \le 0$. -/
theorem localShapeScore_nonpos {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β lam : ℝ)
    (hlam : 0 < lam) :
    localShapeScore G x i β lam ≤ 0 := by
  rw [localShapeScore_def, neg_nonpos]
  exact div_nonneg (matrixEntrySum_pottsLambdaHadWeight_nonneg G x i β)
    (localShapeScore_denom_pos G x i β lam hlam).le

/-- For $\lambda > 0$, $S_i(\beta) = 0$ holds if and only if all labels have identical neighbor
counts $U_i(\ell) = U_i(k)$ at vertex $i$. -/
theorem localShapeScore_eq_zero_iff {V : Type*} [Fintype V] {q : ℕ} [NeZero q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β lam : ℝ)
    (hlam : 0 < lam) :
    localShapeScore G x i β lam = 0 ↔
      ∀ l k : Fin q, neighborLabelCount G x i l = neighborLabelCount G x i k := by
  have hden : 0 < matrixEntrySum (pottsWeightOuter G x i β) := by
    rw [matrixEntrySum_pottsWeightOuter]
    exact Finset.sum_pos (fun l _ ↦ Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  rw [localShapeScore_def, neg_eq_zero, div_eq_zero_iff,
    or_iff_left (localShapeScore_denom_pos G x i β lam hlam).ne', ← localSecondFisher_eq_zero_iff,
    localSecondFisher_eq_tensor, div_eq_zero_iff, or_iff_left hden.ne']

/-- At $\lambda = 0$ (where $\Phi_i(\beta) \ne 0$), $S_i(\beta)$ coincides with the exact
one-dimensional scalar shape operator $-\Psi_i(\beta) / \Phi_i(\beta)$. -/
theorem localShapeScore_zero_reg_eq_ratio {V : Type*} [Fintype V] {q : ℕ} [NeZero q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin q) (i : V) (β : ℝ)
    (hphi : localFirstFisher G x i β ≠ 0) :
    localShapeScore G x i β 0 =
      scalarShapeOperator (localFirstFisher G x i β) (localSecondFisher G x i β) := by
  rw [localShapeScore_def, add_zero, scalarShapeOperator, localFirstFisher_eq_tensor,
    localSecondFisher_eq_tensor]
  have hden : matrixEntrySum (pottsWeightOuter G x i β) ≠ 0 := by
    rw [matrixEntrySum_pottsWeightOuter]
    exact (Finset.sum_pos
      (fun l _ ↦ Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty).ne'
  have hnum : matrixEntrySum (pottsWeightedDiffOuter G x i β) ≠ 0 := by
    intro h0
    apply hphi
    rw [localFirstFisher_eq_tensor, h0, zero_div]
  field_simp [hden, hnum]

end ShapeOperator

end Papers.arxiv_2406_17144

end
