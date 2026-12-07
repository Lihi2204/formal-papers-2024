module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Ove Edfors, "Channel
   Orthogonalization in Panel-Based LIS", arXiv:2405.01919 (v2),
   https://arxiv.org/abs/2405.01919v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.StiefelTangentNormal
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Shared Matrix, Unitary, Stiefel, and Spectral Preliminaries for Panel-Based LIS

This module provides shared definitions and canonical-carrier bridges for the Lean 4 formalization
of Juan Vidal Alegría and Ove Edfors, *"Channel Orthogonalization in Panel-Based LIS"*,
`arXiv:2405.01919v2`, under standard Lean axioms.

All unitary matrices use Mathlib's canonical `Matrix.unitaryGroup`, semi-unitary matrices (the
complex Stiefel manifold) use `Matrix.semiUnitarySet` from
`PaperLib.Geometry.Manifold.StiefelTangentNormal`, generalized/Moore–Penrose inverses are
imported from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`, permutation matrices use
`Equiv.Perm.permMatrix`, squared Frobenius norms use `‖A‖ ^ 2` under `Matrix.Norms.Frobenius`
and `TauCeti.Analysis.Matrix.Frobenius`, and positive-definite / Hermitian spectral
decompositions use `Matrix.PosDef`, `Matrix.PosSemidef`, and `Matrix.IsHermitian.spectral_theorem`.

## Main declarations

- `Papers.arxiv_2405_01919.one_mem_semiUnitarySet`,
  `Papers.arxiv_2405_01919.mem_semiUnitarySet_of_mem_unitaryGroup`,
  `Papers.arxiv_2405_01919.sum_normSq_col_of_mem_semiUnitarySet`,
  `Papers.arxiv_2405_01919.sum_normSq_row_le_one_of_mem_semiUnitarySet`, and
  `Papers.arxiv_2405_01919.frobenius_norm_sq_mul_left_of_mem_semiUnitarySet`:
  Complex Stiefel manifold bridges for `Matrix.semiUnitarySet`.
- `Papers.arxiv_2405_01919.frobenius_norm_sq_eq_re_trace`: Equivalence between the squared
  Frobenius norm `‖A‖ ^ 2` (`Matrix.Norms.Frobenius`) and
  $\mathrm{Re}(\mathrm{tr}(\boldsymbol{A}^{\mathrm{H}} \boldsymbol{A}))$.
- `Papers.arxiv_2405_01919.stackVert`: Vertical block matrix concatenation of an upper
  $K \times n$ block and a lower $(M - K) \times n$ block into an $M \times n$ matrix.
- `Papers.arxiv_2405_01919.realDiag`, `Papers.arxiv_2405_01919.permMatrix_apply_eq_ite`,
  `Papers.arxiv_2405_01919.sqrtLambda0`, and `Papers.arxiv_2405_01919.sqrtBetaSubLambda0`:
  Real diagonal, Mathlib permutation-matrix evaluation, and square-root diagonal matrices.
- `Papers.arxiv_2405_01919.orderedEigenvectorUnitary` and
  `Papers.arxiv_2405_01919.spectral_theorem_antitone`: Decreasing-eigenvalue unitary
  eigendecomposition $\boldsymbol{A} = \boldsymbol{U} \mathrm{diag}(\lambda)
  \boldsymbol{U}^{\mathrm{H}}$ derived from `Matrix.IsHermitian.spectral_theorem`.
- `Papers.arxiv_2405_01919.exists_complex_svd`: Existence of the full complex singular value
  decomposition $\boldsymbol{H}_0 = \boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\
  \mathbf{0} \end{bmatrix} \boldsymbol{V}_0^{\mathrm{H}}$ for every $M \times K$ matrix with
  $K \le M$.
-/

public section

open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2405_01919

/-! ### Part 1: Unitary Group Helpers and Complex Stiefel Manifold (`Matrix.semiUnitarySet`) -/

/-- Left-inverse identity $\boldsymbol{U}^{\mathrm{H}} \boldsymbol{U} = \mathbf{I}$ for a member
of `Matrix.unitaryGroup`. -/
theorem unitaryGroup_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hU

/-- Right-inverse identity $\boldsymbol{U} \boldsymbol{U}^{\mathrm{H}} = \mathbf{I}$ for a member
of `Matrix.unitaryGroup`. -/
theorem unitaryGroup_mul_conjTranspose_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp hU

/-- Conjugate transpose preserves membership in `Matrix.unitaryGroup`. -/
theorem conjTranspose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitaryGroup_conjTranspose_mul_self hU

/-- Every Mathlib permutation matrix `π.permMatrix ℂ` belongs to `Matrix.unitaryGroup`. -/
theorem permMatrix_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) : π.permMatrix ℂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- The identity matrix belongs to `Matrix.semiUnitarySet`. -/
theorem one_mem_semiUnitarySet (n : Type*) [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℂ) ∈ Matrix.semiUnitarySet n n := by
  rw [Matrix.mem_semiUnitarySet_iff, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Every unitary matrix belongs to `Matrix.semiUnitarySet`. -/
theorem mem_semiUnitarySet_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U ∈ Matrix.semiUnitarySet n n :=
  Matrix.mem_semiUnitarySet_iff.mpr (unitaryGroup_conjTranspose_mul_self hU)

/-- Left multiplication by a unitary matrix preserves membership in `Matrix.semiUnitarySet`. -/
theorem mul_mem_semiUnitarySet_left_of_mem_unitaryGroup {n k : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq k] {U : Matrix n n ℂ} {V : Matrix n k ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.semiUnitarySet n k) :
    U * V ∈ Matrix.semiUnitarySet n k :=
  Matrix.mul_mem_semiUnitarySet (mem_semiUnitarySet_of_mem_unitaryGroup hU) hV

/-- Right multiplication by a unitary matrix preserves membership in `Matrix.semiUnitarySet`. -/
theorem mul_mem_semiUnitarySet_right_of_mem_unitaryGroup {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {U : Matrix n k ℂ} {V : Matrix k k ℂ}
    (hU : U ∈ Matrix.semiUnitarySet n k) (hV : V ∈ Matrix.unitaryGroup k ℂ) :
    U * V ∈ Matrix.semiUnitarySet n k :=
  Matrix.mul_mem_semiUnitarySet hU (mem_semiUnitarySet_of_mem_unitaryGroup hV)

/-- Any semi-unitary matrix $\boldsymbol{U} \in \mathcal{S}(n, k)$ defines an injective linear map
$\boldsymbol{v} \mapsto \boldsymbol{U} \boldsymbol{v}$. -/
theorem mulVecLin_injective_of_mem_semiUnitarySet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {U : Matrix n k ℂ} (hU : U ∈ Matrix.semiUnitarySet n k) :
    Function.Injective (Matrix.mulVecLin U) := by
  intro x y hxy
  change U.mulVec x = U.mulVec y at hxy
  have hLeft := congrArg Uᴴ.mulVec hxy
  simpa [Matrix.mulVec_mulVec, Matrix.mem_semiUnitarySet_iff.mp hU] using hLeft

/-- The complex Stiefel manifold $\mathcal{S}(n, k)$ is nonempty only when $k \le n$. -/
theorem le_of_mem_semiUnitarySet_fin {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℂ}
    (hU : U ∈ Matrix.semiUnitarySet (Fin n) (Fin k)) : k ≤ n := by
  have h := (Matrix.semiUnitarySet_nonempty_iff (Fin n) (Fin k)).mp ⟨U, hU⟩
  simpa using h

/-- For a semi-unitary matrix $\boldsymbol{W} \in \mathcal{S}(n, K)$, every column has unit
squared Euclidean norm: $\sum_{i=1}^n |W_{i,j}|^2 = 1$. -/
theorem sum_normSq_col_of_mem_semiUnitarySet {n K : ℕ} {W : Matrix (Fin n) (Fin K) ℂ}
    (hW : W ∈ Matrix.semiUnitarySet (Fin n) (Fin K)) (j : Fin K) :
    ∑ i : Fin n, Complex.normSq (W i j) = 1 := by
  have hjj : (Wᴴ * W) j j = 1 := by
    rw [Matrix.mem_semiUnitarySet_iff.mp hW, Matrix.one_apply_eq]
  have hre := congrArg Complex.re hjj
  rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]

/-- For a semi-unitary matrix $\boldsymbol{W} \in \mathcal{S}(n, K)$, every row has squared
Euclidean norm at most $1$: $\sum_{j=1}^K |W_{i,j}|^2 \le 1$. -/
theorem sum_normSq_row_le_one_of_mem_semiUnitarySet {n K : ℕ} {W : Matrix (Fin n) (Fin K) ℂ}
    (hW : W ∈ Matrix.semiUnitarySet (Fin n) (Fin K)) (i : Fin n) :
    ∑ j : Fin K, Complex.normSq (W i j) ≤ 1 := by
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - W * Wᴴ
  have hWW : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    calc W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [Matrix.mem_semiUnitarySet_iff.mp hW, Matrix.mul_one]
  have hQ_idemp : Qᴴ * Q = Q := by
    dsimp [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, sub_mul, one_mul, mul_sub, mul_one, hWW,
      sub_self, sub_zero]
  have hEntry := congrArg Complex.re (congrFun (congrFun hQ_idemp i) i)
  have hLHS : 0 ≤ ((Qᴴ * Q) i i).re := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i' _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg (Q i' i)
  have hRHS : (Q i i).re = 1 - ∑ j : Fin K, Complex.normSq (W i j) := by
    change ((1 : Matrix (Fin n) (Fin n) ℂ) i i - (W * Wᴴ) i i).re = _
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Complex.sub_re, Complex.one_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  linarith

/-! ### Part 2: Canonical Frobenius Norm Identities (`Matrix.Norms.Frobenius`) -/

/-- The complex trace $\mathrm{tr}(\boldsymbol{A}^{\mathrm{H}} \boldsymbol{A})$ equals the double
sum of squared moduli of the entries of $\boldsymbol{A}$. -/
theorem trace_conjTranspose_mul_self_eq_sum_normSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    Matrix.trace (Aᴴ * A) = ∑ i : m, ∑ j : n, (Complex.normSq (A i j) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_conj_mul_self.symm

/-- The squared Frobenius norm `‖A‖ ^ 2` equals
$\mathrm{Re}(\mathrm{tr}(\boldsymbol{A}^{\mathrm{H}} \boldsymbol{A}))$. -/
theorem frobenius_norm_sq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, trace_conjTranspose_mul_self_eq_sum_normSq]
  simp

/-- Casting `‖A‖ ^ 2` to `ℂ` recovers `Matrix.trace (Aᴴ * A)`. -/
theorem ofReal_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (Aᴴ * A) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, trace_conjTranspose_mul_self_eq_sum_normSq]
  push_cast
  rfl

/-- Left multiplication by a semi-unitary matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_left_of_mem_semiUnitarySet {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] {U : Matrix m n ℂ} (hU : U ∈ Matrix.semiUnitarySet m n)
    (A : Matrix n k ℂ) : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [Matrix.norm_mul_eq_of_mem_semiUnitarySet hU A]

/-- Right multiplication by a unitary matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_right_of_mem_unitaryGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace, Matrix.trace_mul_comm,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A V Vᴴ,
    unitaryGroup_mul_conjTranspose_self hV, Matrix.mul_one, Matrix.trace_mul_comm]

/-! ### Part 3: Vertical Block Concatenation (`stackVert`) -/

/-- Vertical block concatenation of an upper $K \times n$ matrix $\boldsymbol{A}$ and a lower
$(M - K) \times n$ matrix $\boldsymbol{B}$ into an $M \times n$ matrix
$\begin{bmatrix} \boldsymbol{A} \\ \boldsymbol{B} \end{bmatrix}$. -/
def stackVert {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) : Matrix (Fin M) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : i.val < K then A ⟨i.val, h⟩ j
    else B ⟨i.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp h) i.isLt⟩ j

/-- Definitional unfolding lemma for `stackVert`. -/
theorem stackVert_def {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) :
    stackVert A B = Matrix.of fun i j ↦
      if h : i.val < K then A ⟨i.val, h⟩ j
      else B ⟨i.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp h) i.isLt⟩ j := by rfl

/-- Entrywise evaluation of `stackVert`. -/
@[simp, grind =]
theorem stackVert_apply {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) (i : Fin M) (j : Fin n) :
    stackVert A B i j =
      if h : i.val < K then A ⟨i.val, h⟩ j
      else B ⟨i.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp h) i.isLt⟩ j := by rfl

/-- Evaluation of `stackVert A B` on a top-block row index (`i.val < K`). -/
theorem stackVert_apply_top {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) (i : Fin M) (j : Fin n) (h : i.val < K) :
    stackVert A B i j = A ⟨i.val, h⟩ j := by simp [stackVert_apply, h]

/-- Evaluation of `stackVert A B` on a bottom-block row index (`¬ i.val < K`). -/
theorem stackVert_apply_bot {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) (i : Fin M) (j : Fin n) (h : ¬ i.val < K) :
    stackVert A B i j =
      B ⟨i.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp h) i.isLt⟩ j := by
  simp [stackVert_apply, h]

/-- Stacking two zero blocks produces the $M \times n$ zero matrix. -/
@[simp]
theorem stackVert_zero (M K n : ℕ) :
    stackVert (0 : Matrix (Fin K) (Fin n) ℂ) (0 : Matrix (Fin (M - K)) (Fin n) ℂ) = 0 := by
  ext i j
  by_cases h : i.val < K <;> simp [stackVert_apply, h]

/-- Right multiplication distributes into the upper and lower blocks of `stackVert`. -/
theorem stackVert_mul {M K n p : ℕ} (A : Matrix (Fin K) (Fin n) ℂ)
    (B : Matrix (Fin (M - K)) (Fin n) ℂ) (C : Matrix (Fin n) (Fin p) ℂ) :
    stackVert A B * C = stackVert (A * C) (B * C) := by
  ext i j
  by_cases h : i.val < K <;> simp [Matrix.mul_apply, stackVert_apply, h]

/-- Block inner product identity for vertically stacked matrices when $K \le M$:
$\begin{bmatrix} \boldsymbol{A}_1 \\ \boldsymbol{B}_1 \end{bmatrix}^{\mathrm{H}}
\begin{bmatrix} \boldsymbol{A}_2 \\ \boldsymbol{B}_2 \end{bmatrix} =
\boldsymbol{A}_1^{\mathrm{H}} \boldsymbol{A}_2 +
\boldsymbol{B}_1^{\mathrm{H}} \boldsymbol{B}_2$. -/
theorem stackVert_conjTranspose_mul_stackVert {M K n₁ n₂ : ℕ} (hKM : K ≤ M)
    (A₁ : Matrix (Fin K) (Fin n₁) ℂ) (B₁ : Matrix (Fin (M - K)) (Fin n₁) ℂ)
    (A₂ : Matrix (Fin K) (Fin n₂) ℂ) (B₂ : Matrix (Fin (M - K)) (Fin n₂) ℂ) :
    (stackVert A₁ B₁)ᴴ * stackVert A₂ B₂ = A₁ᴴ * A₂ + B₁ᴴ * B₂ := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  have hEq : K + (M - K) = M := Nat.add_sub_of_le hKM
  rw [← Equiv.sum_comp (finCongr hEq), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [stackVert_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [stackVert_apply]

/-- Multiplying the bottom-subspace embedding $\begin{bmatrix} \mathbf{0} \\ \mathbf{I}_{M-K}
\end{bmatrix}$ on the right by $\boldsymbol{B}$ yields
$\begin{bmatrix} \mathbf{0} \\ \boldsymbol{B} \end{bmatrix}$. -/
@[simp]
theorem stackVert_zero_one_mul {M K n : ℕ} (B : Matrix (Fin (M - K)) (Fin n) ℂ) :
    stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ) * B =
      stackVert (0 : Matrix (Fin K) (Fin n) ℂ) B := by
  rw [stackVert_mul, Matrix.zero_mul, Matrix.one_mul]

/-- Multiplying the top-subspace embedding $\begin{bmatrix} \mathbf{I}_K \\ \mathbf{0}
\end{bmatrix}$ on the right by $\boldsymbol{A}$ yields
$\begin{bmatrix} \boldsymbol{A} \\ \mathbf{0} \end{bmatrix}$. -/
@[simp]
theorem stackVert_one_zero_mul {M K n : ℕ} (A : Matrix (Fin K) (Fin n) ℂ) :
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ)
      (0 : Matrix (Fin (M - K)) (Fin K) ℂ) * A =
      stackVert A (0 : Matrix (Fin (M - K)) (Fin n) ℂ) := by
  rw [stackVert_mul, Matrix.one_mul, Matrix.zero_mul]

/-- The bottom-block embedding $\begin{bmatrix} \mathbf{0}_{K \times (M-K)} \\
\mathbf{I}_{M-K} \end{bmatrix}$ belongs to `Matrix.semiUnitarySet` for $K \le M$. -/
theorem stackVert_zero_one_mem_semiUnitarySet {M K : ℕ} (hKM : K ≤ M) :
    stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ) ∈
      Matrix.semiUnitarySet (Fin M) (Fin (M - K)) := by
  rw [Matrix.mem_semiUnitarySet_iff, stackVert_conjTranspose_mul_stackVert hKM]
  simp

/-- The top-block embedding $\begin{bmatrix} \mathbf{I}_K \\
\mathbf{0}_{(n-K) \times K} \end{bmatrix}$ belongs to `Matrix.semiUnitarySet` for $K \le n$. -/
theorem stackVert_one_zero_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n) :
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ)
      (0 : Matrix (Fin (n - K)) (Fin K) ℂ) ∈
      Matrix.semiUnitarySet (Fin n) (Fin K) := by
  rw [Matrix.mem_semiUnitarySet_iff, stackVert_conjTranspose_mul_stackVert hKn]
  simp

/-- Multiplying an $M \times n$ matrix $\boldsymbol{C}$ on the left by
$\begin{bmatrix} \mathbf{I}_K \\ \mathbf{0} \end{bmatrix}^{\mathrm{H}}$ extracts its upper
$K \times n$ block when $K \le M$. -/
theorem stackVert_one_zero_conjTranspose_mul_apply {M K n : ℕ} (hKM : K ≤ M)
    (C : Matrix (Fin M) (Fin n) ℂ) (i : Fin K) (j : Fin n) :
    ((stackVert (1 : Matrix (Fin K) (Fin K) ℂ)
      (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ * C) i j =
      C ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKM⟩ j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let m₀ : Fin M := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hKM⟩
  rw [Finset.sum_eq_single m₀]
  · simp [m₀, stackVert_apply, i.isLt]
  · intro m _ hne
    by_cases hm : m.val < K
    · have hne' : (⟨m.val, hm⟩ : Fin K) ≠ i := fun h ↦
        hne (Fin.ext (by simpa [m₀] using congrArg Fin.val h))
      simp [stackVert_apply, hm, hne']
    · simp [stackVert_apply, hm]
  · exact fun hnot ↦ absurd (Finset.mem_univ m₀) hnot

/-- Multiplying an $M \times n$ matrix $\boldsymbol{C}$ on the left by
$\begin{bmatrix} \mathbf{0} \\ \mathbf{I}_{M-K} \end{bmatrix}^{\mathrm{H}}$ extracts its lower
$(M - K) \times n$ block when $K \le M$. -/
theorem stackVert_zero_one_conjTranspose_mul_apply {M K n : ℕ} (hKM : K ≤ M)
    (C : Matrix (Fin M) (Fin n) ℂ) (r : Fin (M - K)) (j : Fin n) :
    ((stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * C) r j =
      C ⟨K + r.val, by omega⟩ j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let m₀ : Fin M := ⟨K + r.val, by omega⟩
  rw [Finset.sum_eq_single m₀]
  · have hnot : ¬ m₀.val < K := by dsimp [m₀]; omega
    have hsub : (⟨m₀.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp hnot) m₀.isLt⟩ :
        Fin (M - K)) = r := by
      ext; dsimp [m₀]; omega
    rw [stackVert_apply_bot _ _ m₀ r hnot, hsub]
    simp [m₀]
  · intro m _ hne
    by_cases hm : m.val < K
    · simp [stackVert_apply, hm]
    · have hne' : (⟨m.val - K, Nat.sub_lt_sub_right (Nat.not_lt.mp hm) m.isLt⟩ :
          Fin (M - K)) ≠ r := by
        intro h
        apply hne
        ext
        have hv := congrArg Fin.val h
        dsimp [m₀] at hv ⊢
        omega
      simp [stackVert_apply, hm, hne']
  · exact fun hnot ↦ absurd (Finset.mem_univ m₀) hnot

/-- Any $M \times n$ matrix $\boldsymbol{C}$ is reconstructed from its upper $K \times n$ block and
lower $(M - K) \times n$ block when $K \le M$. -/
theorem stackVert_top_bot_eq_self {M K n : ℕ} (hKM : K ≤ M)
    (C : Matrix (Fin M) (Fin n) ℂ) :
    stackVert
      ((stackVert (1 : Matrix (Fin K) (Fin K) ℂ)
        (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ * C)
      ((stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
        (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * C) = C := by
  ext m j
  by_cases hm : m.val < K
  · rw [stackVert_apply_top _ _ m j hm,
      stackVert_one_zero_conjTranspose_mul_apply hKM C ⟨m.val, hm⟩ j]
  · rw [stackVert_apply_bot _ _ m j hm,
      stackVert_zero_one_conjTranspose_mul_apply hKM C _ j]
    congr 1; ext; dsimp; omega

/-! ### Part 4: Real Diagonal Matrices, Ordered Spectral Theorem, and Complex SVD -/

/-- Complex diagonal matrix with real diagonal entries $d_i \in \mathbb{R}$. -/
def realDiag {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (d i : ℂ)

/-- Definitional unfolding lemma for `realDiag`. -/
theorem realDiag_def {n : ℕ} (d : Fin n → ℝ) :
    realDiag d = Matrix.diagonal fun i ↦ (d i : ℂ) := by rfl

/-- A complex diagonal matrix with real diagonal entries is Hermitian. -/
@[simp]
theorem realDiag_conjTranspose {n : ℕ} (d : Fin n → ℝ) :
    (realDiag d)ᴴ = realDiag d := by
  ext i j
  by_cases h : i = j
  · subst h; simp [realDiag]
  · simp [realDiag, h, Ne.symm h]

/-- Entrywise evaluation of Mathlib's permutation matrix `π.permMatrix ℂ`. -/
theorem permMatrix_apply_eq_ite {n : Type*} [DecidableEq n] (π : Equiv.Perm n) (i j : n) :
    π.permMatrix ℂ i j = if j = π i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Conjugating a real diagonal matrix by a Mathlib permutation matrix `π.permMatrix ℂ`:
$\boldsymbol{P}_\pi \mathrm{diag}(d) \boldsymbol{P}_\pi^{\mathrm{H}} =
\mathrm{diag}(d \circ \pi)$. -/
theorem permMatrix_mul_realDiag_mul_conjTranspose {n : ℕ} (π : Equiv.Perm (Fin n))
    (d : Fin n → ℝ) :
    π.permMatrix ℂ * realDiag d * (π.permMatrix ℂ)ᴴ = realDiag (d ∘ π) := by
  ext i j
  rw [realDiag_def, realDiag_def, Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single (π i)]
  · rw [permMatrix_apply_eq_ite]
    simp only [↓reduceIte, one_mul, Matrix.diagonal_mul, Matrix.conjTranspose_permMatrix,
      permMatrix_apply_eq_ite]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro k _ hk
    rw [permMatrix_apply_eq_ite]
    simp [hk]
  · exact fun hnot ↦ absurd (Finset.mem_univ (π i)) hnot

/-- Intertwining a real diagonal matrix with `π.permMatrix ℂ`:
$\boldsymbol{P}_\pi \mathrm{diag}(d) = \mathrm{diag}(d \circ \pi) \boldsymbol{P}_\pi$. -/
theorem permMatrix_mul_realDiag {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    π.permMatrix ℂ * realDiag d = realDiag (d ∘ π) * π.permMatrix ℂ := by
  calc π.permMatrix ℂ * realDiag d
    _ = π.permMatrix ℂ * realDiag d * ((π.permMatrix ℂ)ᴴ * π.permMatrix ℂ) := by
      rw [unitaryGroup_conjTranspose_mul_self (permMatrix_mem_unitary π), Matrix.mul_one]
    _ = (π.permMatrix ℂ * realDiag d * (π.permMatrix ℂ)ᴴ) * π.permMatrix ℂ := by
      simp only [Matrix.mul_assoc]
    _ = realDiag (d ∘ π) * π.permMatrix ℂ := by
      rw [permMatrix_mul_realDiag_mul_conjTranspose]

/-- Diagonal singular-value matrix $\boldsymbol{\Lambda}_0^{1/2} =
\mathrm{diag}(\sqrt{\lambda_{0,1}}, \dots, \sqrt{\lambda_{0,K}})$. -/
noncomputable def sqrtLambda0 {K : ℕ} (lambda0 : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (lambda0 i) : ℂ)

/-- Definitional unfolding lemma for `sqrtLambda0`. -/
theorem sqrtLambda0_def {K : ℕ} (lambda0 : Fin K → ℝ) :
    sqrtLambda0 lambda0 = Matrix.diagonal fun i ↦ (Real.sqrt (lambda0 i) : ℂ) := by rfl

/-- `sqrtLambda0` is Hermitian since its diagonal entries are real. -/
@[simp]
theorem sqrtLambda0_conjTranspose {K : ℕ} (lambda0 : Fin K → ℝ) :
    (sqrtLambda0 lambda0)ᴴ = sqrtLambda0 lambda0 :=
  realDiag_conjTranspose fun i ↦ Real.sqrt (lambda0 i)

/-- Squaring `sqrtLambda0` when $\lambda_{0,i} \ge 0$ recovers $\mathrm{diag}(\lambda_0)$. -/
theorem sqrtLambda0_mul_self {K : ℕ} (lambda0 : Fin K → ℝ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    sqrtLambda0 lambda0 * sqrtLambda0 lambda0 = realDiag lambda0 := by
  unfold sqrtLambda0 realDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h_nonneg i)]

/-- Diagonal residual singular-value matrix
$(\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2} =
\mathrm{diag}(\sqrt{\beta - \lambda_{0,1}}, \dots, \sqrt{\beta - \lambda_{0,K}})$. -/
noncomputable def sqrtBetaSubLambda0 {K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (beta - lambda0 i) : ℂ)

/-- Definitional unfolding lemma for `sqrtBetaSubLambda0`. -/
theorem sqrtBetaSubLambda0_def {K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ) :
    sqrtBetaSubLambda0 beta lambda0 =
      Matrix.diagonal fun i ↦ (Real.sqrt (beta - lambda0 i) : ℂ) := by rfl

/-- `sqrtBetaSubLambda0` is Hermitian since its diagonal entries are real. -/
@[simp]
theorem sqrtBetaSubLambda0_conjTranspose {K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ) :
    (sqrtBetaSubLambda0 beta lambda0)ᴴ = sqrtBetaSubLambda0 beta lambda0 :=
  realDiag_conjTranspose fun i ↦ Real.sqrt (beta - lambda0 i)

/-- Squaring `sqrtBetaSubLambda0` when $\lambda_{0,i} \le \beta$ yields
$\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0$. -/
theorem sqrtBetaSubLambda0_mul_self {K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (h_beta : ∀ i : Fin K, lambda0 i ≤ beta) :
    sqrtBetaSubLambda0 beta lambda0 * sqrtBetaSubLambda0 beta lambda0 =
      (beta : ℂ) • 1 - realDiag lambda0 := by
  unfold sqrtBetaSubLambda0 realDiag
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    have hsub : 0 ≤ beta - lambda0 i := sub_nonneg.mpr (h_beta i)
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hsub, Complex.ofReal_sub]
  · simp [h]

private noncomputable def finCardEquiv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))

private noncomputable def eigenOrderPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  (finCongr (Fintype.card_fin n)).symm.trans (finCardEquiv n)

/-- Decreasing-ordered eigenvalues of an $n \times n$ Hermitian matrix indexed by `Fin n`. -/
noncomputable def orderedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional unfolding lemma for `orderedEigenvalues`. -/
theorem orderedEigenvalues_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    orderedEigenvalues hA =
      fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- The ordered eigenvalues `orderedEigenvalues hA` are decreasing (`Antitone`). -/
theorem orderedEigenvalues_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Antitone (orderedEigenvalues hA) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone hij

/-- Unitary eigenvector matrix of `A` aligned with `orderedEigenvalues hA` (decreasing order). -/
noncomputable def orderedEigenvectorUnitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * (eigenOrderPerm n)⁻¹.permMatrix ℂ

/-- `orderedEigenvectorUnitary hA` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem orderedEigenvectorUnitary_mem_unitaryGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    orderedEigenvectorUnitary hA ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Submonoid.mul_mem _ hA.eigenvectorUnitary.2 (permMatrix_mem_unitary _)

/-- Decreasing-eigenvalue spectral theorem: every Hermitian matrix $\boldsymbol{A}$ satisfies
$\boldsymbol{A} = \boldsymbol{U} \mathrm{diag}(\lambda) \boldsymbol{U}^{\mathrm{H}}$ where
$\boldsymbol{U} = \mathrm{orderedEigenvectorUnitary}(hA) \in \mathcal{U}(n)$ and
$\lambda = \mathrm{orderedEigenvalues}(hA)$ is antitone. -/
theorem spectral_theorem_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A = orderedEigenvectorUnitary hA * realDiag (orderedEigenvalues hA) *
      (orderedEigenvectorUnitary hA)ᴴ := by
  have hSpec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      realDiag hA.eigenvalues * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, realDiag_def, Function.comp_def,
      Matrix.star_eq_conjTranspose] using h
  have hComp : orderedEigenvalues hA ∘ ((eigenOrderPerm n)⁻¹ : Equiv.Perm (Fin n)) =
      hA.eigenvalues := by
    ext i
    simp only [Function.comp_apply, orderedEigenvalues, Matrix.IsHermitian.eigenvalues,
      eigenOrderPerm, finCardEquiv, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm]
    rfl
  have hDiag : (eigenOrderPerm n)⁻¹.permMatrix ℂ * realDiag (orderedEigenvalues hA) *
      ((eigenOrderPerm n)⁻¹.permMatrix ℂ)ᴴ = realDiag hA.eigenvalues := by
    rw [permMatrix_mul_realDiag_mul_conjTranspose, hComp]
  calc A
    _ = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          ((eigenOrderPerm n)⁻¹.permMatrix ℂ * realDiag (orderedEigenvalues hA) *
            ((eigenOrderPerm n)⁻¹.permMatrix ℂ)ᴴ) *
          (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [hDiag, ← hSpec]
    _ = orderedEigenvectorUnitary hA * realDiag (orderedEigenvalues hA) *
          (orderedEigenvectorUnitary hA)ᴴ := by
        unfold orderedEigenvectorUnitary
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- Every positive semi-definite matrix has nonnegative `orderedEigenvalues`. -/
theorem orderedEigenvalues_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i : Fin n) : 0 ≤ orderedEigenvalues hA.isHermitian i := by
  let j : Fin n := finCardEquiv n (Fin.cast (Fintype.card_fin n).symm i)
  have hj : hA.isHermitian.eigenvalues j = orderedEigenvalues hA.isHermitian i := by
    simp [Matrix.IsHermitian.eigenvalues, orderedEigenvalues, j, finCardEquiv]
  rw [← hj]
  exact hA.eigenvalues_nonneg j

/-- Every positive-definite matrix has strictly positive `orderedEigenvalues`. -/
theorem orderedEigenvalues_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (i : Fin n) : 0 < orderedEigenvalues hA.isHermitian i := by
  let j : Fin n := finCardEquiv n (Fin.cast (Fintype.card_fin n).symm i)
  have hj : hA.isHermitian.eigenvalues j = orderedEigenvalues hA.isHermitian i := by
    simp [Matrix.IsHermitian.eigenvalues, orderedEigenvalues, j, finCardEquiv]
  rw [← hj]
  exact hA.eigenvalues_pos j

/-- Existence of the full complex singular value decomposition for any $M \times K$ complex matrix
$\boldsymbol{H}_0$ with $K \le M$: there exist unitary $\boldsymbol{U}_0 \in \mathcal{U}(M)$ and
$\boldsymbol{V}_0 \in \mathcal{U}(K)$ such that
$\boldsymbol{H}_0 = \boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\ \mathbf{0}
\end{bmatrix} \boldsymbol{V}_0^{\mathrm{H}}$ where $\lambda_0 = \mathrm{orderedEigenvalues}
(\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0)$ is nonnegative and decreasing. -/
theorem exists_complex_svd {M K : ℕ} (hKM : K ≤ M) (H0 : Matrix (Fin M) (Fin K) ℂ) :
    let hGram := Matrix.isHermitian_conjTranspose_mul_self H0
    let lambda0 := orderedEigenvalues hGram
    ∃ (U0 : Matrix (Fin M) (Fin M) ℂ) (V0 : Matrix (Fin K) (Fin K) ℂ),
      U0 ∈ Matrix.unitaryGroup (Fin M) ℂ ∧
      V0 ∈ Matrix.unitaryGroup (Fin K) ℂ ∧
      (∀ i : Fin K, 0 ≤ lambda0 i) ∧
      Antitone lambda0 ∧
      H0 = U0 * stackVert (sqrtLambda0 lambda0) 0 * V0ᴴ := by
  intro hGram lambda0
  let V0 : Matrix (Fin K) (Fin K) ℂ := orderedEigenvectorUnitary hGram
  have hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ := orderedEigenvectorUnitary_mem_unitaryGroup hGram
  have hGramSpec : H0ᴴ * H0 = V0 * realDiag lambda0 * V0ᴴ := spectral_theorem_antitone hGram
  have hNonneg : ∀ i : Fin K, 0 ≤ lambda0 i :=
    orderedEigenvalues_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H0)
  have hAnti : Antitone lambda0 := orderedEigenvalues_antitone hGram
  let W : Matrix (Fin M) (Fin K) ℂ := H0 * V0
  have hW_gram : Wᴴ * W = realDiag lambda0 := by
    calc Wᴴ * W
      _ = V0ᴴ * (H0ᴴ * H0) * V0 := by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V0ᴴ * (V0 * realDiag lambda0 * V0ᴴ) * V0 := by rw [hGramSpec]
      _ = (V0ᴴ * V0) * realDiag lambda0 * (V0ᴴ * V0) := by simp only [Matrix.mul_assoc]
      _ = realDiag lambda0 := by
        rw [unitaryGroup_conjTranspose_mul_self hV0, Matrix.one_mul, Matrix.mul_one]
  let s : Set (Fin M) := {i : Fin M | ∃ h : i.val < K, 0 < lambda0 ⟨i.val, h⟩}
  let v : Fin M → EuclideanSpace ℂ (Fin M) := fun i ↦
    if h : i.val < K then
      ((Real.sqrt (lambda0 ⟨i.val, h⟩))⁻¹ : ℂ) •
        WithLp.toLp 2 (fun m : Fin M ↦ W m ⟨i.val, h⟩)
    else 0
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi, hpos_i⟩ ⟨j, hj, hpos_j⟩
    simp only [Set.domRestrict_apply, v, hi, hj, ↓reduceDIte]
    have hinner :
        inner ℂ (WithLp.toLp 2 fun m : Fin M ↦ W m ⟨i.val, hi⟩)
          (WithLp.toLp 2 fun m : Fin M ↦ W m ⟨j.val, hj⟩) =
          (Wᴴ * W) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Matrix.conjTranspose_apply, mul_comm]
    rw [inner_smul_left, inner_smul_right, hinner, hW_gram, realDiag_def]
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (lambda0 ⟨i.val, hi⟩) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos_i
      simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      norm_cast
      field_simp [hne]
      exact (Real.sq_sqrt (le_of_lt hpos_i)).symm
    · have hne_k : (⟨i.val, hi⟩ : Fin K) ≠ ⟨j.val, hj⟩ := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      have hsub_ne : (⟨i, ⟨hi, hpos_i⟩⟩ : s) ≠ ⟨j, ⟨hj, hpos_j⟩⟩ := fun h ↦
        hij (congrArg Subtype.val h)
      simp [hne_k, hsub_ne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = Fintype.card (Fin M) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U0 : Matrix (Fin M) (Fin M) ℂ :=
    (EuclideanSpace.basisFun (Fin M) ℂ).toBasis.toMatrix b.toBasis
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ :=
    (EuclideanSpace.basisFun (Fin M) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hU0_apply : ∀ (m r : Fin M), U0 m r = b r m := fun _ _ ↦ rfl
  refine ⟨U0, V0, hU0, hV0, hNonneg, hAnti, ?_⟩
  have hW_eq : W = U0 * stackVert (sqrtLambda0 lambda0) 0 := by
    ext m k
    rw [Matrix.mul_apply]
    let r₀ : Fin M := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKM⟩
    rw [Finset.sum_eq_single r₀]
    · rw [stackVert_apply_top _ _ r₀ k k.isLt, sqrtLambda0_def]
      have hk_eq : (⟨r₀.val, k.isLt⟩ : Fin K) = k := by ext; rfl
      rw [hk_eq, Matrix.diagonal_apply_eq, hU0_apply]
      by_cases hpos : 0 < lambda0 k
      · have hr₀_mem : r₀ ∈ s := ⟨k.isLt, hpos⟩
        have hb_eq : b r₀ = v r₀ := hb r₀ hr₀_mem
        rw [hb_eq]
        simp only [v, r₀, k.isLt, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
        have hEq : ((Real.sqrt (lambda0 k))⁻¹ : ℂ) * W m k * (Real.sqrt (lambda0 k) : ℂ) =
            W m k := by
          calc ((Real.sqrt (lambda0 k))⁻¹ : ℂ) * W m k * (Real.sqrt (lambda0 k) : ℂ)
            _ = (((Real.sqrt (lambda0 k))⁻¹ : ℂ) * (Real.sqrt (lambda0 k) : ℂ)) * W m k := by ring
            _ = W m k := by
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
                inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), Complex.ofReal_one, one_mul]
        exact hEq.symm
      · have hzero : lambda0 k = 0 := le_antisymm (not_lt.mp hpos) (hNonneg k)
        have hcol_zero : W m k = 0 := by
          have hkk := congrArg Complex.re (congrFun (congrFun hW_gram k) k)
          rw [Matrix.mul_apply, Complex.re_sum, realDiag_def, Matrix.diagonal_apply_eq,
            Complex.ofReal_re, hzero] at hkk
          have hsum : ∑ i : Fin M, Complex.normSq (W i k) = 0 := by
            rw [← hkk]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
              Complex.ofReal_re]
          have hterm : Complex.normSq (W m k) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (W i k)).mp hsum
              m (Finset.mem_univ m)
          exact Complex.normSq_eq_zero.mp hterm
        simp [hzero, hcol_zero]
    · intro r _ hr
      by_cases hlt : r.val < K
      · have hne : (⟨r.val, hlt⟩ : Fin K) ≠ k := fun h ↦
          hr (Fin.ext (by simpa [r₀] using congrArg Fin.val h))
        rw [stackVert_apply_top _ _ r k hlt, sqrtLambda0_def, Matrix.diagonal_apply_ne _ hne,
          mul_zero]
      · rw [stackVert_apply_bot _ _ r k hlt, Matrix.zero_apply, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ r₀) hnot
  calc H0
    _ = H0 * (V0 * V0ᴴ) := by rw [unitaryGroup_mul_conjTranspose_self hV0, Matrix.mul_one]
    _ = W * V0ᴴ := by simp only [W, Matrix.mul_assoc]
    _ = U0 * stackVert (sqrtLambda0 lambda0) 0 * V0ᴴ := by rw [hW_eq]

end Papers.arxiv_2405_01919
