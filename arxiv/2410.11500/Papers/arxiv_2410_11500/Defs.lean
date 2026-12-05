module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankCoveringExt
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.NumericalAnalysis.Transformer.LipschitzSensitivity
public import PaperLib.Probability.EmpiricalProcess.MaureyCovering

/-!
# Definitions for Generalization Error Bounds of Single-Layer Low-Rank Transformers

Core definitions and structural properties for the formalization of Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Vector and matrix norms**: Euclidean vector norm `vecL2Norm`, $\ell_1$ vector norm
   `vecL1Norm`, Euclidean operator norm `l2OpNorm`, mixed $(2,1)$ column norm `colL2L1Norm`, and
   row-wise $(1,\infty)$ norm `rowL1LInfNorm`.
2. **Empirical covering numbers**: sample-restricted and worst-case empirical $L_\infty$ covering
   numbers (`empSupCoveringNumber`, `worstCaseEmpSupCoveringNumber`,
   `worstCaseEmpSupL1CoveringNumber`), empirical vector $L_2$ covering numbers
   (`empVecL2CoveringNumber`), and the literal reversed-quantifier covering functional
   `literalMaxMinCoveringNumber`.
3. **Subspace-constrained and rank-constrained linear classes**: matrix and linear-map families
   under column-subspace or matrix-rank constraints paired with operator or $(2,1)$-norm bounds
   (`subspaceOpLinearClass`, `subspaceL21LinearClass`, `rankOpLinearClass`,
   `rankL21LinearClass`).
4. **Single-layer single-head `[CLS]` Transformer class and Rademacher complexity**:
   `clsRepresentation`, `clsScalarOutput`, `singleHeadTransformerClass`, and
   `paperEmpiricalRademacher`.

## Main declarations

- `Papers.«arxiv-2410.11500».vecL2Norm`, `Papers.«arxiv-2410.11500».vecL1Norm`,
  `Papers.«arxiv-2410.11500».l2OpNorm`, `Papers.«arxiv-2410.11500».colL2L1Norm`,
  `Papers.«arxiv-2410.11500».rowL1LInfNorm`.
- `Papers.«arxiv-2410.11500».empSupCoveringNumber`,
  `Papers.«arxiv-2410.11500».worstCaseEmpSupCoveringNumber`,
  `Papers.«arxiv-2410.11500».worstCaseEmpSupL1CoveringNumber`,
  `Papers.«arxiv-2410.11500».empVecL2CoveringNumber`,
  `Papers.«arxiv-2410.11500».literalMaxMinCoveringNumber`.
- `Papers.«arxiv-2410.11500».linearMapOfMatrix`,
  `Papers.«arxiv-2410.11500».subspaceOpMatrixClass`,
  `Papers.«arxiv-2410.11500».subspaceOpLinearClass`,
  `Papers.«arxiv-2410.11500».subspaceL21MatrixClass`,
  `Papers.«arxiv-2410.11500».subspaceL21LinearClass`,
  `Papers.«arxiv-2410.11500».rankOpMatrixClass`,
  `Papers.«arxiv-2410.11500».rankOpLinearClass`,
  `Papers.«arxiv-2410.11500».rankL21MatrixClass`,
  `Papers.«arxiv-2410.11500».rankL21LinearClass`.
- `Papers.«arxiv-2410.11500».clsRepresentation`,
  `Papers.«arxiv-2410.11500».clsScalarOutput`,
  `Papers.«arxiv-2410.11500».singleHeadTransformerClass`,
  `Papers.«arxiv-2410.11500».paperEmpiricalRademacher`.

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section II-A (Matrix norms, unnumbered displays at lines 137–153): `vecL2Norm`, `vecL1Norm`,
    `l2OpNorm`, `colL2L1Norm`, `rowL1LInfNorm`.
  - Section II-B (Rademacher complexity, Eq. 2): `paperEmpiricalRademacher`.
  - Section II-C (Covering numbers, unnumbered display at lines 206–213): `empSupCoveringNumber`,
    `worstCaseEmpSupCoveringNumber`, `worstCaseEmpSupL1CoveringNumber`, `empVecL2CoveringNumber`,
    `literalMaxMinCoveringNumber`.
  - Section II-D & Section V-A (Single-layer `[CLS]` Transformer, lines 256–260 & 1414–1416):
    `clsRepresentation`, `clsScalarOutput`, `singleHeadTransformerClass`.
  - Section III-A–III-B (Linear matrix and function classes): `linearMapOfMatrix`,
    `subspaceOpMatrixClass`, `subspaceOpLinearClass`, `subspaceL21MatrixClass`,
    `subspaceL21LinearClass`, `rankOpMatrixClass`, `rankOpLinearClass`, `rankL21MatrixClass`,
    `rankL21LinearClass`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements.
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2410_11500

/-! ### 1. Vector and Matrix Norms -/

section Norms

/-- Euclidean $\ell_2$ norm $\|x\|_2 = (\sum_j |x_j|^2)^{1/2}$ on $\mathbb{R}^d$. -/
def vecL2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional expansion of `vecL2Norm`. -/
lemma vecL2Norm_def {d : ℕ} (x : Fin d → ℝ) :
    vecL2Norm x = ‖WithLp.toLp 2 x‖ := by rfl

/-- Nonnegativity of `vecL2Norm`. -/
theorem vecL2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL2Norm x :=
  norm_nonneg _

/-- Vector $\ell_1$ norm $\|x\|_1 = \sum_j |x_j|$ on $\mathbb{R}^d$. -/
def vecL1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, |x j|

/-- Definitional expansion of `vecL1Norm`. -/
lemma vecL1Norm_def {d : ℕ} (x : Fin d → ℝ) :
    vecL1Norm x = ∑ j : Fin d, |x j| := by rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Equivalence between `vecL1Norm` and the `PiLp 1` norm on `WithLp.toLp 1 x`. -/
theorem vecL1Norm_eq_norm_toLp {d : ℕ} (x : Fin d → ℝ) :
    vecL1Norm x = ‖WithLp.toLp 1 x‖ := by
  rw [vecL1Norm_def, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]

/-- Euclidean norm is bounded above by the $\ell_1$ norm: $\|x\|_2 \le \|x\|_1$. -/
theorem vecL2Norm_le_vecL1Norm {d : ℕ} (x : Fin d → ℝ) : vecL2Norm x ≤ vecL1Norm x := by
  rw [vecL2Norm_def, vecL1Norm_def]
  refine (Matrix.norm_toLp2_le_piLp1 x).trans_eq ?_
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- Induced Euclidean operator norm $\|A\|_{2 \to 2}$ on $\mathbb{R}^{m \times n}$. -/
def l2OpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional expansion of `l2OpNorm`. -/
lemma l2OpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A =
      @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Nonnegativity of `l2OpNorm`. -/
theorem l2OpNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ l2OpNorm A := by
  rw [l2OpNorm_def]
  exact norm_nonneg A

/-- Mixed $(2,1)$ column norm $\|A\|_{2,1} = \sum_{j=1}^n (\sum_{i=1}^m a_{ij}^2)^{1/2}$. -/
def colL2L1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.colL2L1Norm A

/-- Definitional expansion of `colL2L1Norm`. -/
lemma colL2L1Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colL2L1Norm A = Matrix.colL2L1Norm A := by rfl

/-- Nonnegativity of `colL2L1Norm`. -/
theorem colL2L1Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ colL2L1Norm A :=
  Matrix.colL2L1Norm_nonneg A

/-- Operator norm is bounded by the $(2,1)$ column norm: $\|A\|_{2 \to 2} \le \|A\|_{2,1}$. -/
theorem l2OpNorm_le_colL2L1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l2OpNorm A ≤ colL2L1Norm A :=
  Matrix.l2_opNorm_le_colL2L1Norm A

/-- Matrix-vector $\ell_2$ bound under $(2,1)$ and $\ell_1$ norms:
$\|A x\|_2 \le \|A\|_{2,1} \|x\|_1$. -/
theorem vecL2Norm_mulVec_le_colL2L1Norm_mul_vecL1Norm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    vecL2Norm (A *ᵥ x) ≤ colL2L1Norm A * vecL1Norm x := by
  rw [vecL2Norm_def, colL2L1Norm_def, vecL1Norm_def]
  refine (Matrix.norm_toLp2_mulVec_le_colL2L1Norm_mul_piLp1 A x).trans_eq ?_
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- Row-wise $(1, \infty)$ matrix norm
$\|A\|_{1,\infty} = \max_{1 \le i \le m} \sum_{j=1}^n |a_{ij}|$. -/
def rowL1LInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.maxRowL1Norm A

/-- Definitional expansion of `rowL1LInfNorm`. -/
lemma rowL1LInfNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowL1LInfNorm A = Matrix.maxRowL1Norm A := by rfl

/-- Nonnegativity of `rowL1LInfNorm`. -/
theorem rowL1LInfNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ rowL1LInfNorm A :=
  Matrix.maxRowL1Norm_nonneg A

/-- Zero matrix has zero row $(1,\infty)$ norm. -/
@[simp]
theorem rowL1LInfNorm_zero {m n : ℕ} :
    rowL1LInfNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  Matrix.maxRowL1Norm_zero

/-- Every row $\ell_1$ sum $\sum_j |A_{ij}|$ is bounded by `rowL1LInfNorm A`. -/
theorem row_sum_abs_le_rowL1LInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, |A i j| ≤ rowL1LInfNorm A := by
  rw [rowL1LInfNorm_def]
  have h := Matrix.rowL1Norm_le_maxRowL1Norm A i
  simp only [Matrix.rowL1Norm_def, Real.norm_eq_abs] at h
  exact h

/-- Bound characterization for `rowL1LInfNorm A ≤ c` when `0 ≤ c`. -/
theorem rowL1LInfNorm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    rowL1LInfNorm A ≤ c ↔ ∀ i : Fin m, ∑ j : Fin n, |A i j| ≤ c := by
  rw [rowL1LInfNorm_def, Matrix.maxRowL1Norm_le_iff]
  simp only [hc, true_and, Matrix.rowL1Norm_def, Real.norm_eq_abs]

/-- Transpose identity relating `rowL1LInfNorm` and `Matrix.maxColL1Norm`. -/
theorem rowL1LInfNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowL1LInfNorm Aᵀ = Matrix.maxColL1Norm A :=
  Matrix.maxRowL1Norm_transpose A

/-- Every entry magnitude $|A_{ij}|$ is bounded by `rowL1LInfNorm A`. -/
theorem abs_entry_le_rowL1LInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ rowL1LInfNorm A :=
  (Finset.single_le_sum (f := fun k : Fin n ↦ |A i k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans (row_sum_abs_le_rowL1LInfNorm A i)

end Norms

/-! ### 2. Empirical Covering Numbers -/

section CoveringNumbers

/-- Empirical $L_\infty$ covering number
$N_\infty(\mathcal{F}, \varepsilon, \{x_i\}_{i=1}^n, \|\cdot\|_2)$ with the standard uniform
quantifier order $\min_{j \in [m]} \max_{i \in [n]} \|f(x_i) - g_j(x_i)\|_2 \le \varepsilon$. -/
def empSupCoveringNumber {k d n : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε : ℝ) (x : Fin n → (Fin d → ℝ)) : ℕ∞ :=
  ProbabilityTheory.empSupCoveringNumber ℱ ε x

/-- Definitional expansion of `empSupCoveringNumber`. -/
lemma empSupCoveringNumber_def {k d n : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε : ℝ) (x : Fin n → (Fin d → ℝ)) :
    empSupCoveringNumber ℱ ε x = ProbabilityTheory.empSupCoveringNumber ℱ ε x := by rfl

/-- Worst-case empirical $L_\infty$ covering number over all samples of size $n$ in the closed
$\ell_2$ ball of radius $B_x$. -/
def worstCaseEmpSupCoveringNumber {k d : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε B_x : ℝ) (n : ℕ) : ℕ∞ :=
  ⨆ (x : Fin n → (Fin d → ℝ)) (_ : ∀ i : Fin n, vecL2Norm (x i) ≤ B_x),
    empSupCoveringNumber ℱ ε x

/-- Definitional expansion of `worstCaseEmpSupCoveringNumber`. -/
lemma worstCaseEmpSupCoveringNumber_def {k d : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε B_x : ℝ) (n : ℕ) :
    worstCaseEmpSupCoveringNumber ℱ ε B_x n =
      ⨆ (x : Fin n → (Fin d → ℝ)) (_ : ∀ i : Fin n, vecL2Norm (x i) ≤ B_x),
        empSupCoveringNumber ℱ ε x := by rfl

/-- Worst-case empirical $L_\infty$ covering number over all samples of size $n$ in the closed
$\ell_1$ ball of radius $B_x$. -/
def worstCaseEmpSupL1CoveringNumber {k d : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε B_x : ℝ) (n : ℕ) : ℕ∞ :=
  ⨆ (x : Fin n → (Fin d → ℝ)) (_ : ∀ i : Fin n, vecL1Norm (x i) ≤ B_x),
    empSupCoveringNumber ℱ ε x

/-- Definitional expansion of `worstCaseEmpSupL1CoveringNumber`. -/
lemma worstCaseEmpSupL1CoveringNumber_def {k d : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε B_x : ℝ) (n : ℕ) :
    worstCaseEmpSupL1CoveringNumber ℱ ε B_x n =
      ⨆ (x : Fin n → (Fin d → ℝ)) (_ : ∀ i : Fin n, vecL1Norm (x i) ≤ B_x),
        empSupCoveringNumber ℱ ε x := by rfl

/-- Empirical $L_2(\hat{P}_x)$ covering number for vector-valued functions into
`EuclideanSpace ℝ (Fin k)`. -/
def empVecL2CoveringNumber {k d n : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε : ℝ) (x : Fin n → (Fin d → ℝ)) : ℕ∞ :=
  ProbabilityTheory.empVecL2CoveringNumber ℱ ε x

/-- Definitional expansion of `empVecL2CoveringNumber`. -/
lemma empVecL2CoveringNumber_def {k d n : ℕ}
    (ℱ : Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)))
    (ε : ℝ) (x : Fin n → (Fin d → ℝ)) :
    empVecL2CoveringNumber ℱ ε x = ProbabilityTheory.empVecL2CoveringNumber ℱ ε x := by rfl

/-- Reversed-quantifier covering functional
$\max_{i \in [n]} \min_{j \in [m]} |f(x_i) - g_j(x_i)| \le \varepsilon$
for scalar function classes. -/
def literalMaxMinCoveringNumber {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (ε : ℝ) (x : Fin n → α) : ℕ∞ :=
  sInf {(C.card : ℕ∞) | (C : Finset (α → ℝ)) (_ : C.Nonempty)
    (_ : ∀ f ∈ ℱ, ∀ i : Fin n, ∃ g ∈ C, |f (x i) - g (x i)| ≤ ε)}

/-- Definitional expansion of `literalMaxMinCoveringNumber`. -/
lemma literalMaxMinCoveringNumber_def {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (ε : ℝ) (x : Fin n → α) :
    literalMaxMinCoveringNumber ℱ ε x =
      sInf {(C.card : ℕ∞) | (C : Finset (α → ℝ)) (_ : C.Nonempty)
        (_ : ∀ f ∈ ℱ, ∀ i : Fin n, ∃ g ∈ C, |f (x i) - g (x i)| ≤ ε)} := by rfl

end CoveringNumbers

/-! ### 3. Subspace-Constrained and Rank-Constrained Linear Classes -/

section LinearClasses

/-- Linear map $x \mapsto W x$ into `EuclideanSpace ℝ (Fin k)` associated with
$W \in \mathbb{R}^{k \times d}$. -/
def linearMapOfMatrix {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ)
    (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (W *ᵥ x)

/-- Definitional expansion of `linearMapOfMatrix`. -/
lemma linearMapOfMatrix_def {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (x : Fin d → ℝ) :
    linearMapOfMatrix W x = WithLp.toLp 2 (W *ᵥ x) := by rfl

/-- Coordinate evaluation of `linearMapOfMatrix`. -/
@[simp]
lemma linearMapOfMatrix_apply {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin k) :
    (linearMapOfMatrix W x).ofLp i = (W *ᵥ x) i := by rfl

/-- Matrices $W \in \mathbb{R}^{k \times d}$ with $\mathrm{col}(W) \subseteq V_W$ and
$\|W\|_{2 \to 2} \le B_w$. -/
def subspaceOpMatrixClass (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    Set (Matrix (Fin k) (Fin d) ℝ) :=
  {W | (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin k ↦ W i j) ∈ V) ∧ l2OpNorm W ≤ Bw}

/-- Definitional expansion of `subspaceOpMatrixClass`. -/
lemma subspaceOpMatrixClass_def (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    subspaceOpMatrixClass k d V Bw =
      {W | (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin k ↦ W i j) ∈ V) ∧ l2OpNorm W ≤ Bw} := by rfl

/-- Linear function class $\mathcal{F}^{(2 \to 2)} = \{x \mapsto W x : W \in \mathcal{W}\}$. -/
def subspaceOpLinearClass (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  linearMapOfMatrix '' subspaceOpMatrixClass k d V Bw

/-- Definitional expansion of `subspaceOpLinearClass`. -/
lemma subspaceOpLinearClass_def (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    subspaceOpLinearClass k d V Bw =
      linearMapOfMatrix '' subspaceOpMatrixClass k d V Bw := by rfl

/-- Matrices $W \in \mathbb{R}^{k \times d}$ with $\mathrm{col}(W) \subseteq V_W$ and
$\|W\|_{2,1} \le B_w$. -/
def subspaceL21MatrixClass (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    Set (Matrix (Fin k) (Fin d) ℝ) :=
  {W | (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin k ↦ W i j) ∈ V) ∧ colL2L1Norm W ≤ Bw}

/-- Definitional expansion of `subspaceL21MatrixClass`. -/
lemma subspaceL21MatrixClass_def (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    subspaceL21MatrixClass k d V Bw =
      {W | (∀ j : Fin d, WithLp.toLp 2 (fun i : Fin k ↦ W i j) ∈ V) ∧ colL2L1Norm W ≤ Bw} := by
  rfl

/-- Linear function class
$\mathcal{F}^{(2,1)} = \{x \mapsto W x : \mathrm{col}(W) \subseteq V_W,
\|W\|_{2,1} \le B_w\}$. -/
def subspaceL21LinearClass (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  linearMapOfMatrix '' subspaceL21MatrixClass k d V Bw

/-- Definitional expansion of `subspaceL21LinearClass`. -/
lemma subspaceL21LinearClass_def (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    subspaceL21LinearClass k d V Bw =
      linearMapOfMatrix '' subspaceL21MatrixClass k d V Bw := by rfl

/-- Matrices $W \in \mathbb{R}^{k \times d}$ with $\mathrm{rank}(W) \le r_w$ and
$\|W\|_{2 \to 2} \le B_w$. -/
def rankOpMatrixClass (k d r_w : ℕ) (Bw : ℝ) : Set (Matrix (Fin k) (Fin d) ℝ) :=
  {W | W.rank ≤ r_w ∧ l2OpNorm W ≤ Bw}

/-- Definitional expansion of `rankOpMatrixClass`. -/
lemma rankOpMatrixClass_def (k d r_w : ℕ) (Bw : ℝ) :
    rankOpMatrixClass k d r_w Bw = {W | W.rank ≤ r_w ∧ l2OpNorm W ≤ Bw} := by rfl

/-- Linear function class
$\mathcal{F}_*^{(2 \to 2)} = \{x \mapsto W x : \mathrm{rank}(W) \le r_w,
\|W\|_{2 \to 2} \le B_w\}$. -/
def rankOpLinearClass (k d r_w : ℕ) (Bw : ℝ) :
    Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  linearMapOfMatrix '' rankOpMatrixClass k d r_w Bw

/-- Definitional expansion of `rankOpLinearClass`. -/
lemma rankOpLinearClass_def (k d r_w : ℕ) (Bw : ℝ) :
    rankOpLinearClass k d r_w Bw = linearMapOfMatrix '' rankOpMatrixClass k d r_w Bw := by rfl

/-- Matrices $W \in \mathbb{R}^{k \times d}$ with $\mathrm{rank}(W) \le r_w$ and
$\|W\|_{2,1} \le B_w$. -/
def rankL21MatrixClass (k d r_w : ℕ) (Bw : ℝ) : Set (Matrix (Fin k) (Fin d) ℝ) :=
  {W | W.rank ≤ r_w ∧ colL2L1Norm W ≤ Bw}

/-- Definitional expansion of `rankL21MatrixClass`. -/
lemma rankL21MatrixClass_def (k d r_w : ℕ) (Bw : ℝ) :
    rankL21MatrixClass k d r_w Bw = {W | W.rank ≤ r_w ∧ colL2L1Norm W ≤ Bw} := by rfl

/-- Linear function class
$\mathcal{F}_*^{(2,1)} = \{x \mapsto W x : \mathrm{rank}(W) \le r_w,
\|W\|_{2,1} \le B_w\}$. -/
def rankL21LinearClass (k d r_w : ℕ) (Bw : ℝ) :
    Set ((Fin d → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  linearMapOfMatrix '' rankL21MatrixClass k d r_w Bw

/-- Definitional expansion of `rankL21LinearClass`. -/
lemma rankL21LinearClass_def (k d r_w : ℕ) (Bw : ℝ) :
    rankL21LinearClass k d r_w Bw = linearMapOfMatrix '' rankL21MatrixClass k d r_w Bw := by rfl

/-- Inclusion $\mathcal{F}^{(2,1)} \subseteq \mathcal{F}^{(2 \to 2)}$ under identical radius
$B_w$. -/
theorem subspaceL21LinearClass_subset_subspaceOpLinearClass (k d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (Bw : ℝ) :
    subspaceL21LinearClass k d V Bw ⊆ subspaceOpLinearClass k d V Bw := by
  rintro _ ⟨W, ⟨hV, h21⟩, rfl⟩
  exact ⟨W, ⟨hV, (l2OpNorm_le_colL2L1Norm W).trans h21⟩, rfl⟩

/-- Inclusion $\mathcal{F}_*^{(2,1)} \subseteq \mathcal{F}_*^{(2 \to 2)}$ under identical radius
$B_w$. -/
theorem rankL21LinearClass_subset_rankOpLinearClass (k d r_w : ℕ) (Bw : ℝ) :
    rankL21LinearClass k d r_w Bw ⊆ rankOpLinearClass k d r_w Bw := by
  rintro _ ⟨W, ⟨hr, h21⟩, rfl⟩
  exact ⟨W, ⟨hr, (l2OpNorm_le_colL2L1Norm W).trans h21⟩, rfl⟩

end LinearClasses

/-! ### 4. Single-Layer Single-Head `[CLS]` Transformer and Rademacher Complexity -/

section TransformerArchitecture

/-- `[CLS]` representation
$Y_{\mathrm{[CLS]}} = W_c^\top \sigma(W_v^\top X^\top
\mathrm{softmax}(X W_{QK}^\top x_{\mathrm{[CLS]}})) \in \mathbb{R}^d$. -/
def clsRepresentation {T d k : ℕ} (σ : ℝ → ℝ)
    (W_c : Matrix (Fin k) (Fin d) ℝ)
    (W_v : Matrix (Fin d) (Fin k) ℝ)
    (W_qk : Matrix (Fin d) (Fin d) ℝ)
    (x_cls : Fin d → ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) : Fin d → ℝ :=
  W_cᵀ *ᵥ (fun r : Fin k ↦ σ ((W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)))) r))

/-- Definitional expansion of `clsRepresentation`. -/
lemma clsRepresentation_def {T d k : ℕ} (σ : ℝ → ℝ)
    (W_c : Matrix (Fin k) (Fin d) ℝ)
    (W_v : Matrix (Fin d) (Fin k) ℝ)
    (W_qk : Matrix (Fin d) (Fin d) ℝ)
    (x_cls : Fin d → ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) :
    clsRepresentation σ W_c W_v W_qk x_cls X =
      W_cᵀ *ᵥ (fun r : Fin k ↦
        σ ((W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)))) r)) := by rfl

/-- Scalar single-layer single-head `[CLS]` Transformer output $w^\top Y_{\mathrm{[CLS]}}$. -/
def clsScalarOutput {T d k : ℕ} (σ : ℝ → ℝ)
    (w : Fin d → ℝ)
    (W_c : Matrix (Fin k) (Fin d) ℝ)
    (W_v : Matrix (Fin d) (Fin k) ℝ)
    (W_qk : Matrix (Fin d) (Fin d) ℝ)
    (x_cls : Fin d → ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) : ℝ :=
  dotProduct w (clsRepresentation σ W_c W_v W_qk x_cls X)

/-- Definitional expansion of `clsScalarOutput`. -/
lemma clsScalarOutput_def {T d k : ℕ} (σ : ℝ → ℝ)
    (w : Fin d → ℝ)
    (W_c : Matrix (Fin k) (Fin d) ℝ)
    (W_v : Matrix (Fin d) (Fin k) ℝ)
    (W_qk : Matrix (Fin d) (Fin d) ℝ)
    (x_cls : Fin d → ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) :
    clsScalarOutput σ w W_c W_v W_qk x_cls X =
      dotProduct w (clsRepresentation σ W_c W_v W_qk x_cls X) := by rfl

/-- Norm-constrained single-layer single-head `[CLS]` Transformer hypothesis class
$\mathcal{F} = \{X \mapsto w^\top Y_{\mathrm{[CLS]}}(X)\}$. -/
def singleHeadTransformerClass (T d k : ℕ) (σ : ℝ → ℝ)
    (Bw BWc BWv : ℝ)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ))
    (x_cls : Fin d → ℝ) : Set (Matrix (Fin T) (Fin d) ℝ → ℝ) :=
  {f | ∃ (w : Fin d → ℝ) (W_c : Matrix (Fin k) (Fin d) ℝ)
      (W_v : Matrix (Fin d) (Fin k) ℝ) (W_qk : Matrix (Fin d) (Fin d) ℝ),
      vecL1Norm w ≤ Bw ∧ rowL1LInfNorm W_cᵀ ≤ BWc ∧ rowL1LInfNorm W_vᵀ ≤ BWv ∧
      W_qk ∈ 𝒲_qk ∧ f = clsScalarOutput σ w W_c W_v W_qk x_cls}

/-- Definitional expansion of `singleHeadTransformerClass`. -/
lemma singleHeadTransformerClass_def (T d k : ℕ) (σ : ℝ → ℝ)
    (Bw BWc BWv : ℝ)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ))
    (x_cls : Fin d → ℝ) :
    singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls =
      {f | ∃ (w : Fin d → ℝ) (W_c : Matrix (Fin k) (Fin d) ℝ)
          (W_v : Matrix (Fin d) (Fin k) ℝ) (W_qk : Matrix (Fin d) (Fin d) ℝ),
          vecL1Norm w ≤ Bw ∧ rowL1LInfNorm W_cᵀ ≤ BWc ∧ rowL1LInfNorm W_vᵀ ≤ BWv ∧
          W_qk ∈ 𝒲_qk ∧ f = clsScalarOutput σ w W_c W_v W_qk x_cls} := by rfl

/-- Empirical Rademacher complexity
$\mathcal{R}_n(\mathcal{F}, \{X_{(i)}\}_{i=1}^n) =
\frac{1}{n} \mathbb{E}_{\boldsymbol{\sigma}}[\sup_{f \in \mathcal{F}}
\sum_{i=1}^n \sigma_i f(X_{(i)})]$. -/
def paperEmpiricalRademacher {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (X : Fin n → α) : ℝ :=
  ProbabilityTheory.empiricalRademacherComplexity ℱ X

/-- Definitional expansion of `paperEmpiricalRademacher`. -/
lemma paperEmpiricalRademacher_def {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (X : Fin n → α) :
    paperEmpiricalRademacher ℱ X =
      ProbabilityTheory.empiricalRademacherComplexity ℱ X := by rfl

end TransformerArchitecture

end Papers.arxiv_2410_11500
