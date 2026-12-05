module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "Low-Rank Approximation,
   Adaptation, and Other Tales", arXiv:2408.05883 (v1), https://arxiv.org/abs/2408.05883.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2408_05883.SpecialMatrixProducts

/-!
# Low-Rank Kronecker Decomposition via Alternating Least Squares

This module formalizes Section 5 of Jun Lu, *"Low-Rank
Approximation, Adaptation, and Other Tales"* (`arXiv:2408.05883v1`), covering uniform-block and
stride-sliced alternating least-squares updates for low-rank Kronecker decomposition, global
coordinate optimality and uniqueness, monotone descent and objective convergence (Lemma 6,
Algorithm 6), missing-entry masked Kronecker updates (Section 5.2), and a counterexample to the
squared-Frobenius ratio formulas under standard Lean axioms.

## Main declarations

* `frobenius_norm_sq_eq_sum`, `trace_transpose_mul_self_eq_norm_sq`,
  `trace_transpose_mul_eq_sum_hadamard`, `trace_transpose_mul_comm`,
  `frobenius_norm_sq_reindex`, `frobenius_norm_reindex`: canonical Frobenius norm squared
  expansions, trace-Gram identity `(Cᵀ * C).trace = ‖C‖ ^ 2`, Hadamard-sum trace formula, and
  reindexing invariance.
* `kroneckerDecompLoss`, `kroneckerDecompLoss_nonneg`, `kroneckerBlock`,
  `kroneckerStrideSlice`, `kroneckerDecompLoss_eq_sum_block`,
  `kroneckerDecompLoss_eq_sum_strideSlice`: low-rank Kronecker approximation objective
  `‖B ⊗ₖ C - A‖ ^ 2` and its uniform-block and stride-slice decompositions.
* `scalarMatrixProj`, `norm_sub_smul_sq_eq`, `norm_sub_smul_sq_eq_add_sq`,
  `norm_sub_scalarMatrixProj_sq_le`, `norm_sub_scalarMatrixProj_le`, `norm_sub_smul_sq_eq_iff`,
  `kroneckerOptB`, `kroneckerOptC`, `kroneckerDecompLoss_kroneckerOptB_le`,
  `norm_kroneckerOptB_sub_le`, `kroneckerDecompLoss_kroneckerOptC_le`, `norm_kroneckerOptC_sub_le`,
  `kroneckerDecompLoss_eq_kroneckerOptB_iff`, `kroneckerDecompLoss_eq_kroneckerOptC_iff`,
  `kroneckerALSStep`, `kroneckerDecompLoss_kroneckerALSStep_le`,
  `kroneckerDecompLoss_iterate_kroneckerALSStep_antitone`,
  `tendsto_kroneckerDecompLoss_iterate_kroneckerALSStep`,
  `exists_kroneckerALSStep_strict_descent`: scalar matrix projection, completing the square,
  closed-form Kronecker least-squares updates, global coordinate optimality in squared and unsquared
  Frobenius norms, uniqueness when the fixed factor is nonzero, monotone descent, objective
  convergence, and strict descent witness.
* `kroneckerMaskedLoss`, `kroneckerMaskedLoss_nonneg`, `kroneckerMaskedOptB`,
  `kroneckerMaskedOptC`, `kroneckerMaskedLoss_kroneckerMaskedOptB_le`,
  `norm_kroneckerMaskedOptB_sub_le`, `kroneckerMaskedLoss_kroneckerMaskedOptC_le`,
  `norm_kroneckerMaskedOptC_sub_le`, `kroneckerMaskedOptB_apply_of_zero_or_one`,
  `kroneckerMaskedOptC_apply_of_zero_or_one`, `kroneckerMaskedALSStep`,
  `kroneckerMaskedLoss_kroneckerMaskedALSStep_le`,
  `kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep_antitone`,
  `tendsto_kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep`,
  `exists_kroneckerMaskedALSStep_strict_descent`, `exists_kroneckerMasked_paperFormula_not_optimal`:
  missing-entry Kronecker decomposition, `{0,1}` mask trace formulas, monotone masked ALS descent
  and convergence, and counterexample to the squared-Frobenius ratio formulas.

## Source correspondence

Corresponds to Section 5 (`\label{section:low_rank_kronecker}`, lines 1199–1309) of
`low_adaptation_approx.tex`:
* Objective, uniform blocking, and stride slicing (lines 1207–1236): `kroneckerDecompLoss`,
  `kroneckerBlock`, `kroneckerStrideSlice`, `kroneckerBlock_kronecker`,
  `kroneckerStrideSlice_kronecker`, `kroneckerDecompLoss_eq_sum_block`,
  `kroneckerDecompLoss_eq_sum_strideSlice`.
* Lemma 6 (`\label{lemma:lrank_kro_opt}`, Equations `\label{equation:kro_ls_1}` and
  `\label{equation:kro_ls_2}`, footnote on line 1244, and Algorithm 6
  `\label{alg:ad_Kronecker_zerograd}`, lines 1240–1294): `trace_transpose_mul_self_eq_norm_sq`,
  `trace_transpose_mul_eq_sum_hadamard`, `scalarMatrixProj`, `norm_sub_smul_sq_eq`,
  `norm_sub_smul_sq_eq_add_sq`, `norm_sub_scalarMatrixProj_sq_le`,
  `norm_sub_scalarMatrixProj_le`, `norm_sub_smul_sq_eq_iff`, `kroneckerOptB`, `kroneckerOptC`,
  `kroneckerDecompLoss_kroneckerOptB_le`, `norm_kroneckerOptB_sub_le`,
  `kroneckerDecompLoss_kroneckerOptC_le`, `norm_kroneckerOptC_sub_le`,
  `kroneckerDecompLoss_eq_kroneckerOptB_iff`, `kroneckerDecompLoss_eq_kroneckerOptC_iff`,
  `kroneckerALSStep`, `kroneckerDecompLoss_kroneckerALSStep_le`,
  `kroneckerDecompLoss_iterate_kroneckerALSStep_antitone`,
  `tendsto_kroneckerDecompLoss_iterate_kroneckerALSStep`,
  `exists_kroneckerALSStep_strict_descent`.
* Subsection 5.2 (Missing Entries, lines 1296–1309): `kroneckerMaskedLoss`,
  `kroneckerMaskedOptB`, `kroneckerMaskedOptC`, `kroneckerMaskedLoss_kroneckerMaskedOptB_le`,
  `norm_kroneckerMaskedOptB_sub_le`, `kroneckerMaskedLoss_kroneckerMaskedOptC_le`,
  `norm_kroneckerMaskedOptC_sub_le`, `trace_masked_block_of_zero_or_one`,
  `kroneckerMaskedOptB_apply_of_zero_or_one`, `kroneckerMaskedOptC_apply_of_zero_or_one`,
  `kroneckerMaskedALSStep`, `kroneckerMaskedLoss_kroneckerMaskedALSStep_le`,
  `kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep_antitone`,
  `tendsto_kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep`,
  `exists_kroneckerMaskedALSStep_strict_descent`,
  `exists_kroneckerMasked_paperFormula_not_optimal`.

## Formalization notes

* In `arXiv:2408.05883v1`, Subsection 5.2 (page 23, lines 1301 and 1306) writes the missing-entry
  Kronecker least-squares updates as the squared Frobenius-norm ratios
  $b_{ij} = \|A_{ij} \circledast C \circledast M_{ij}\|_F^2 /
  \|C \circledast C \circledast M_{ij}\|_F^2$ and
  $c_{rs} = \|\widetilde{A}_{rs} \circledast B \circledast \widetilde{M}_{rs}\|_F^2 /
  \|B \circledast B \circledast \widetilde{M}_{rs}\|_F^2$. Squaring entrywise in the numerator
  forces $b_{ij} \ge 0$ and squares $C$ a second time in the denominator; for a $\{0,1\}$-valued
  mask $M$, the true block least-squares minimizer of $\|M \circledast (B \otimes C - A)\|_F^2$ has
  numerator $\mathrm{tr}(A_{ij}^\top (C \circledast M_{ij})) = \sum_{r,s} (A_{ij} \circledast C
  \circledast M_{ij})_{rs}$ and denominator $\|C \circledast M_{ij}\|_F^2$
  (`kroneckerMaskedOptB_apply_of_zero_or_one`, `kroneckerMaskedOptC_apply_of_zero_or_one`, and
  counterexample `exists_kroneckerMasked_paperFormula_not_optimal`).
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### 1. Canonical Frobenius Norm and Trace Inner-Product Identities -/

/-- The squared Frobenius norm `‖A‖ ^ 2` of a real matrix equals the sum of squares of its
entries. -/
theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [sq_abs]

/-- Entrywise sum formula for the Frobenius trace inner product `(Aᵀ * B).trace`. -/
theorem trace_transpose_mul_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The trace of the Gram matrix `Cᵀ * C` equals the squared Frobenius norm `‖C‖ ^ 2`. -/
theorem trace_transpose_mul_self_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) : (Cᵀ * C).trace = ‖C‖ ^ 2 := by
  rw [trace_transpose_mul_eq_sum, frobenius_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (C i j)).symm

/-- The Frobenius trace inner product `(Aᵀ * B).trace` equals the sum of all entries of the
Hadamard product `A ⊙ B`. -/
theorem trace_transpose_mul_eq_sum_hadamard {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : (Aᵀ * B).trace = ∑ i : m, ∑ j : n, (A ⊙ B) i j :=
  trace_transpose_mul_eq_sum A B

/-- Symmetry of the Frobenius trace inner product `(Aᵀ * B).trace = (Bᵀ * A).trace`. -/
theorem trace_transpose_mul_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Invariance of the squared Frobenius norm under `Matrix.reindex`. -/
theorem frobenius_norm_sq_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    ‖Matrix.reindex e₁ e₂ A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  calc ∑ i : m', ∑ j : n', A (e₁.symm i) (e₂.symm j) ^ 2
      = ∑ i : m', ∑ j : n, A (e₁.symm i) j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e₂.symm fun j ↦ A (e₁.symm i) j ^ 2
    _ = ∑ i : m, ∑ j : n, A i j ^ 2 :=
          Equiv.sum_comp e₁.symm fun i ↦ ∑ j : n, A i j ^ 2

/-- Invariance of the Frobenius norm under `Matrix.reindex`. -/
theorem frobenius_norm_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    ‖Matrix.reindex e₁ e₂ A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_reindex e₁ e₂ A)

/-! ### 2. Low-Rank Kronecker Decomposition and Block Least Squares -/

/-- Objective function `L(B, C) = ‖B ⊗ₖ C - A‖ ^ 2` for low-rank Kronecker decomposition. -/
noncomputable def kroneckerDecompLoss {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) : ℝ :=
  ‖B ⊗ₖ C - A‖ ^ 2

/-- Definitional expansion of `kroneckerDecompLoss`. -/
@[simp, grind =] theorem kroneckerDecompLoss_def {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A B C = ‖B ⊗ₖ C - A‖ ^ 2 := by rfl

/-- Nonnegativity of `kroneckerDecompLoss`. -/
theorem kroneckerDecompLoss_nonneg {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    0 ≤ kroneckerDecompLoss A B C := by
  rw [kroneckerDecompLoss_def]
  exact sq_nonneg _

/-- The `(i, j)`-th uniform block `A_{ij} : Matrix m₂ n₂ ℝ` of `A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ`.
-/
def kroneckerBlock {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (i : m₁) (j : n₁) : Matrix m₂ n₂ ℝ :=
  Matrix.of fun r s ↦ A (i, r) (j, s)

/-- Definitional expansion of `kroneckerBlock`. -/
theorem kroneckerBlock_def {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (i : m₁) (j : n₁) :
    kroneckerBlock A i j = Matrix.of fun r s ↦ A (i, r) (j, s) := by rfl

/-- Entrywise evaluation of `kroneckerBlock`. -/
@[simp, grind =] theorem kroneckerBlock_apply {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (i : m₁) (j : n₁) (r : m₂) (s : n₂) :
    kroneckerBlock A i j r s = A (i, r) (j, s) := by rfl

/-- The `(i, j)`-th uniform block of `B ⊗ₖ C` is `B i j • C`. -/
@[simp, grind =] theorem kroneckerBlock_kronecker {m₁ m₂ n₁ n₂ : Type*}
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    kroneckerBlock (B ⊗ₖ C) i j = B i j • C := by
  ext r s; rfl

/-- The `(r, s)`-th stride-sliced submatrix `\widetilde{A}_{rs} : Matrix m₁ n₁ ℝ` of
`A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ`. -/
def kroneckerStrideSlice {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (r : m₂) (s : n₂) : Matrix m₁ n₁ ℝ :=
  Matrix.of fun i j ↦ A (i, r) (j, s)

/-- Definitional expansion of `kroneckerStrideSlice`. -/
theorem kroneckerStrideSlice_def {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (r : m₂) (s : n₂) :
    kroneckerStrideSlice A r s = Matrix.of fun i j ↦ A (i, r) (j, s) := by rfl

/-- Entrywise evaluation of `kroneckerStrideSlice`. -/
@[simp, grind =] theorem kroneckerStrideSlice_apply {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (r : m₂) (s : n₂) (i : m₁) (j : n₁) :
    kroneckerStrideSlice A r s i j = A (i, r) (j, s) := by rfl

/-- The `(r, s)`-th stride slice of `B ⊗ₖ C` is `C r s • B`. -/
@[simp, grind =] theorem kroneckerStrideSlice_kronecker {m₁ m₂ n₁ n₂ : Type*}
    (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) (r : m₂) (s : n₂) :
    kroneckerStrideSlice (B ⊗ₖ C) r s = C r s • B := by
  ext i j; simp [Matrix.kroneckerMap_apply, mul_comm]

/-- Uniform-block decomposition of the Kronecker approximation loss holding `C` fixed:
`kroneckerDecompLoss A B C = ∑ i, ∑ j, ‖kroneckerBlock A i j - B i j • C‖ ^ 2`. -/
theorem kroneckerDecompLoss_eq_sum_block {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A B C =
      ∑ i : m₁, ∑ j : n₁, ‖kroneckerBlock A i j - B i j • C‖ ^ 2 := by
  simp only [kroneckerDecompLoss_def, frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, kroneckerBlock_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Stride-slice decomposition of the Kronecker approximation loss holding `B` fixed:
`kroneckerDecompLoss A B C = ∑ r, ∑ s, ‖kroneckerStrideSlice A r s - C r s • B‖ ^ 2`. -/
theorem kroneckerDecompLoss_eq_sum_strideSlice {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A B C =
      ∑ r : m₂, ∑ s : n₂, ‖kroneckerStrideSlice A r s - C r s • B‖ ^ 2 := by
  rw [kroneckerDecompLoss_def,
    ← frobenius_norm_sq_reindex (Equiv.prodComm m₁ m₂) (Equiv.prodComm n₁ n₂)]
  simp only [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    kroneckerStrideSlice_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Orthogonal scalar projection `(Mᵀ * C).trace / (Cᵀ * C).trace` of a matrix `M` onto `C` with
respect to the Frobenius inner product. -/
noncomputable def scalarMatrixProj {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) : ℝ :=
  (Mᵀ * C).trace / (Cᵀ * C).trace

/-- Definitional expansion of `scalarMatrixProj`. -/
@[simp, grind =] theorem scalarMatrixProj_def {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) : scalarMatrixProj M C = (Mᵀ * C).trace / (Cᵀ * C).trace := by rfl

/-- Quadratic expansion of the block least-squares residual `‖M - b • C‖ ^ 2`. -/
theorem norm_sub_smul_sq_eq {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) (b : ℝ) :
    ‖M - b • C‖ ^ 2 = ‖M‖ ^ 2 - 2 * b * (Cᵀ * M).trace + b ^ 2 * ‖C‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    trace_transpose_mul_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Completing-the-square identity for scalar matrix projection when `C ≠ 0`:
`‖M - b • C‖ ^ 2 = ‖M - scalarMatrixProj M C • C‖ ^ 2 + (b - scalarMatrixProj M C) ^ 2 * ‖C‖ ^ 2`.
-/
theorem norm_sub_smul_sq_eq_add_sq {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) (hC : C ≠ 0) (b : ℝ) :
    ‖M - b • C‖ ^ 2 =
      ‖M - scalarMatrixProj M C • C‖ ^ 2 + (b - scalarMatrixProj M C) ^ 2 * ‖C‖ ^ 2 := by
  have hC0 : ‖C‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hC)
  rw [norm_sub_smul_sq_eq M C b, norm_sub_smul_sq_eq M C (scalarMatrixProj M C),
    scalarMatrixProj_def, trace_transpose_mul_self_eq_norm_sq, trace_transpose_mul_comm C M]
  field_simp [hC0]
  ring

/-- Global optimality of `scalarMatrixProj M C` in squared Frobenius norm for all `M, C` (including
`C = 0`) and all `b : ℝ`. -/
theorem norm_sub_scalarMatrixProj_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) (b : ℝ) :
    ‖M - scalarMatrixProj M C • C‖ ^ 2 ≤ ‖M - b • C‖ ^ 2 := by
  by_cases hC : C = 0
  · subst hC; simp
  · rw [norm_sub_smul_sq_eq_add_sq M C hC b]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Global optimality of `scalarMatrixProj M C` in unsquared Frobenius norm. -/
theorem norm_sub_scalarMatrixProj_le {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) (b : ℝ) :
    ‖M - scalarMatrixProj M C • C‖ ≤ ‖M - b • C‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sub_scalarMatrixProj_sq_le M C b)

/-- When `C ≠ 0`, `scalarMatrixProj M C` is the unique global minimizer of `b ↦ ‖M - b • C‖ ^ 2`. -/
theorem norm_sub_smul_sq_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    (M C : Matrix m n ℝ) (hC : C ≠ 0) (b : ℝ) :
    ‖M - b • C‖ ^ 2 = ‖M - scalarMatrixProj M C • C‖ ^ 2 ↔ b = scalarMatrixProj M C := by
  have hC0 : ‖C‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hC)
  rw [norm_sub_smul_sq_eq_add_sq M C hC b, add_eq_left, mul_eq_zero,
    or_iff_left hC0, sq_eq_zero_iff, sub_eq_zero]

/-- Closed-form least-squares update for `B` in low-rank Kronecker decomposition holding `C` fixed.
-/
noncomputable def kroneckerOptB {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) : Matrix m₁ n₁ ℝ :=
  Matrix.of fun i j ↦ scalarMatrixProj (kroneckerBlock A i j) C

/-- Definitional expansion of `kroneckerOptB`. -/
theorem kroneckerOptB_def {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerOptB A C = Matrix.of fun i j ↦ scalarMatrixProj (kroneckerBlock A i j) C := by rfl

/-- Entrywise evaluation of `kroneckerOptB` in terms of `scalarMatrixProj`. -/
@[simp, grind =] theorem kroneckerOptB_apply {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    kroneckerOptB A C i j = scalarMatrixProj (kroneckerBlock A i j) C := by rfl

/-- Explicit trace-ratio formula `((kroneckerBlock A i j)ᵀ * C).trace / (Cᵀ * C).trace` for
`kroneckerOptB A C i j`. -/
theorem kroneckerOptB_apply_trace {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    kroneckerOptB A C i j = ((kroneckerBlock A i j)ᵀ * C).trace / (Cᵀ * C).trace := by rfl

/-- Closed-form least-squares update for `C` in low-rank Kronecker decomposition holding `B` fixed.
-/
noncomputable def kroneckerOptC {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) : Matrix m₂ n₂ ℝ :=
  Matrix.of fun r s ↦ scalarMatrixProj (kroneckerStrideSlice A r s) B

/-- Definitional expansion of `kroneckerOptC`. -/
theorem kroneckerOptC_def {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) :
    kroneckerOptC A B = Matrix.of fun r s ↦ scalarMatrixProj (kroneckerStrideSlice A r s) B := by
  rfl

/-- Entrywise evaluation of `kroneckerOptC` in terms of `scalarMatrixProj`. -/
@[simp, grind =] theorem kroneckerOptC_apply {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (r : m₂) (s : n₂) :
    kroneckerOptC A B r s = scalarMatrixProj (kroneckerStrideSlice A r s) B := by rfl

/-- Explicit trace-ratio formula `((kroneckerStrideSlice A r s)ᵀ * B).trace / (Bᵀ * B).trace` for
`kroneckerOptC A B r s`. -/
theorem kroneckerOptC_apply_trace {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (r : m₂) (s : n₂) :
    kroneckerOptC A B r s = ((kroneckerStrideSlice A r s)ᵀ * B).trace / (Bᵀ * B).trace := by rfl

/-- Global coordinate optimality of `kroneckerOptB` in squared Frobenius loss holding `C` fixed. -/
theorem kroneckerDecompLoss_kroneckerOptB_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B' : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A (kroneckerOptB A C) C ≤ kroneckerDecompLoss A B' C := by
  rw [kroneckerDecompLoss_eq_sum_block, kroneckerDecompLoss_eq_sum_block]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    norm_sub_scalarMatrixProj_sq_le (kroneckerBlock A i j) C (B' i j)

/-- Global coordinate optimality of `kroneckerOptB` in unsquared Frobenius norm `‖B ⊗ₖ C - A‖`
holding `C` fixed. -/
theorem norm_kroneckerOptB_sub_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B' : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    ‖kroneckerOptB A C ⊗ₖ C - A‖ ≤ ‖B' ⊗ₖ C - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (kroneckerDecompLoss_kroneckerOptB_le A B' C)

/-- Global coordinate optimality of `kroneckerOptC` in squared Frobenius loss holding `B` fixed. -/
theorem kroneckerDecompLoss_kroneckerOptC_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C' : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A B (kroneckerOptC A B) ≤ kroneckerDecompLoss A B C' := by
  rw [kroneckerDecompLoss_eq_sum_strideSlice, kroneckerDecompLoss_eq_sum_strideSlice]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
    norm_sub_scalarMatrixProj_sq_le (kroneckerStrideSlice A r s) B (C' r s)

/-- Global coordinate optimality of `kroneckerOptC` in unsquared Frobenius norm `‖B ⊗ₖ C - A‖`
holding `B` fixed. -/
theorem norm_kroneckerOptC_sub_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C' : Matrix m₂ n₂ ℝ) :
    ‖B ⊗ₖ kroneckerOptC A B - A‖ ≤ ‖B ⊗ₖ C' - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (kroneckerDecompLoss_kroneckerOptC_le A B C')

/-- Uniqueness of `kroneckerOptB A C` when `C ≠ 0`: `B'` achieves the minimum Kronecker loss if and
only if `B' = kroneckerOptB A C`. -/
theorem kroneckerDecompLoss_eq_kroneckerOptB_iff {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B' : Matrix m₁ n₁ ℝ) {C : Matrix m₂ n₂ ℝ} (hC : C ≠ 0) :
    kroneckerDecompLoss A B' C = kroneckerDecompLoss A (kroneckerOptB A C) C ↔
      B' = kroneckerOptB A C := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [kroneckerDecompLoss_eq_sum_block, kroneckerDecompLoss_eq_sum_block] at heq
  have h1 : ∀ i ∈ (Finset.univ : Finset m₁),
      ∑ j : n₁, ‖kroneckerBlock A i j - kroneckerOptB A C i j • C‖ ^ 2 =
        ∑ j : n₁, ‖kroneckerBlock A i j - B' i j • C‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_sub_scalarMatrixProj_sq_le (kroneckerBlock A i j) C (B' i j)).mp heq.symm
  ext i j
  have h2 := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
    norm_sub_scalarMatrixProj_sq_le (kroneckerBlock A i k) C (B' i k)).mp (h1 i (Finset.mem_univ i))
    j (Finset.mem_univ j)
  exact (norm_sub_smul_sq_eq_iff (kroneckerBlock A i j) C hC (B' i j)).mp h2.symm

/-- Uniqueness of `kroneckerOptC A B` when `B ≠ 0`: `C'` achieves the minimum Kronecker loss if and
only if `C' = kroneckerOptC A B`. -/
theorem kroneckerDecompLoss_eq_kroneckerOptC_iff {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) {B : Matrix m₁ n₁ ℝ} (hB : B ≠ 0) (C' : Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A B C' = kroneckerDecompLoss A B (kroneckerOptC A B) ↔
      C' = kroneckerOptC A B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [kroneckerDecompLoss_eq_sum_strideSlice, kroneckerDecompLoss_eq_sum_strideSlice] at heq
  have h1 : ∀ r ∈ (Finset.univ : Finset m₂),
      ∑ s : n₂, ‖kroneckerStrideSlice A r s - kroneckerOptC A B r s • B‖ ^ 2 =
        ∑ s : n₂, ‖kroneckerStrideSlice A r s - C' r s • B‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun r _ ↦ Finset.sum_le_sum fun s _ ↦
      norm_sub_scalarMatrixProj_sq_le (kroneckerStrideSlice A r s) B (C' r s)).mp heq.symm
  ext r s
  have h2 := (Finset.sum_eq_sum_iff_of_le fun l _ ↦
    norm_sub_scalarMatrixProj_sq_le (kroneckerStrideSlice A r l) B (C' r l)).mp
    (h1 r (Finset.mem_univ r)) s (Finset.mem_univ s)
  exact (norm_sub_smul_sq_eq_iff (kroneckerStrideSlice A r s) B hB (C' r s)).mp h2.symm

/-- One full alternating descent iteration `(B, C) ↦ (B', C')` for low-rank Kronecker
decomposition, updating `B' = kroneckerOptB A C` and then `C' = kroneckerOptC A B'`. -/
noncomputable def kroneckerALSStep {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ :=
  let B' := kroneckerOptB A BC.2
  (B', kroneckerOptC A B')

/-- Definitional expansion of `kroneckerALSStep`. -/
theorem kroneckerALSStep_def {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    kroneckerALSStep A BC = (kroneckerOptB A BC.2, kroneckerOptC A (kroneckerOptB A BC.2)) := by
  rfl

/-- First component of `kroneckerALSStep A BC`. -/
@[simp, grind =] theorem kroneckerALSStep_fst {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    (kroneckerALSStep A BC).1 = kroneckerOptB A BC.2 := by rfl

/-- Second component of `kroneckerALSStep A BC`. -/
@[simp, grind =] theorem kroneckerALSStep_snd {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    (kroneckerALSStep A BC).2 = kroneckerOptC A (kroneckerOptB A BC.2) := by rfl

/-- Each alternating least-squares iteration `kroneckerALSStep` monotonically decreases (or
preserves) `kroneckerDecompLoss`. -/
theorem kroneckerDecompLoss_kroneckerALSStep_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    kroneckerDecompLoss A (kroneckerALSStep A BC).1 (kroneckerALSStep A BC).2 ≤
      kroneckerDecompLoss A BC.1 BC.2 :=
  (kroneckerDecompLoss_kroneckerOptC_le A (kroneckerOptB A BC.2) BC.2).trans
    (kroneckerDecompLoss_kroneckerOptB_le A BC.1 BC.2)

/-- Iterates of `kroneckerALSStep` have antitone (monotonically nonincreasing) Kronecker
approximation loss. -/
theorem kroneckerDecompLoss_iterate_kroneckerALSStep_antitone {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    Antitone fun k : ℕ ↦
      kroneckerDecompLoss A ((kroneckerALSStep A)^[k] BC).1 ((kroneckerALSStep A)^[k] BC).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact kroneckerDecompLoss_kroneckerALSStep_le A ((kroneckerALSStep A)^[k] BC)

/-- Objective-value convergence of Algorithm 6 (`kroneckerALSStep`): the monotone nonincreasing,
nonnegative loss sequence converges to a finite limit `0 ≤ L_inf`. -/
theorem tendsto_kroneckerDecompLoss_iterate_kroneckerALSStep {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    ∃ L_inf : ℝ, 0 ≤ L_inf ∧ Filter.Tendsto
      (fun k : ℕ ↦
        kroneckerDecompLoss A ((kroneckerALSStep A)^[k] BC).1 ((kroneckerALSStep A)^[k] BC).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, le_ciInf fun k ↦ kroneckerDecompLoss_nonneg A _ _,
    tendsto_atTop_ciInf (kroneckerDecompLoss_iterate_kroneckerALSStep_antitone A BC) ⟨0, ?_⟩⟩
  rintro y ⟨k, rfl⟩
  exact kroneckerDecompLoss_nonneg A _ _

/-- Non-vacuity strict-descent witness for Algorithm 6 (`kroneckerALSStep`) on non-diagonal
`2 × 2` blocks: `kroneckerALSStep A (B₀, C₀)` strictly reduces the positive initial loss to `0`. -/
theorem exists_kroneckerALSStep_strict_descent :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (B₀ C₀ : Matrix (Fin 2) (Fin 2) ℝ),
      B₀ ≠ 0 ∧ C₀ ≠ 0 ∧ 0 < kroneckerDecompLoss A B₀ C₀ ∧
      kroneckerDecompLoss A (kroneckerALSStep A (B₀, C₀)).1 (kroneckerALSStep A (B₀, C₀)).2 <
        kroneckerDecompLoss A B₀ C₀ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 1]]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := B₁ ⊗ₖ C₀
  have hB₀ : B₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun h 0) 0)
  have hC₀ : C₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun h 0) 0)
  have hpos : 0 < kroneckerDecompLoss A B₀ C₀ := by
    have hne : B₀ ⊗ₖ C₀ - A ≠ 0 := fun h ↦ by
      have h00 := congr_fun (congr_fun h (0, 0)) (0, 0)
      norm_num [A, B₀, B₁, C₀] at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hopt : kroneckerDecompLoss A (kroneckerOptB A C₀) C₀ = 0 := by
    have h0 : kroneckerDecompLoss A B₁ C₀ = 0 := by simp [kroneckerDecompLoss_def, A]
    exact le_antisymm ((kroneckerDecompLoss_kroneckerOptB_le A B₁ C₀).trans_eq h0)
      (kroneckerDecompLoss_nonneg _ _ _)
  have hstep : kroneckerDecompLoss A (kroneckerALSStep A (B₀, C₀)).1
      (kroneckerALSStep A (B₀, C₀)).2 = 0 := by
    refine le_antisymm ?_ (kroneckerDecompLoss_nonneg _ _ _)
    calc kroneckerDecompLoss A (kroneckerALSStep A (B₀, C₀)).1 (kroneckerALSStep A (B₀, C₀)).2
        ≤ kroneckerDecompLoss A (kroneckerOptB A C₀) C₀ :=
          kroneckerDecompLoss_kroneckerOptC_le A (kroneckerOptB A C₀) C₀
      _ = 0 := hopt
  exact ⟨A, B₀, C₀, hB₀, hC₀, hpos, hstep.symm ▸ hpos⟩

/-! ### 3. Missing-Entry Kronecker Decomposition and Counterexample -/

/-- Masked objective function `‖M ⊙ (B ⊗ₖ C - A)‖ ^ 2` for low-rank Kronecker decomposition with
observation mask `M`. -/
noncomputable def kroneckerMaskedLoss {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) : ℝ :=
  ‖M ⊙ (B ⊗ₖ C - A)‖ ^ 2

/-- Definitional expansion of `kroneckerMaskedLoss`. -/
@[simp, grind =] theorem kroneckerMaskedLoss_def {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A B C = ‖M ⊙ (B ⊗ₖ C - A)‖ ^ 2 := by rfl

/-- Nonnegativity of `kroneckerMaskedLoss`. -/
theorem kroneckerMaskedLoss_nonneg {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    0 ≤ kroneckerMaskedLoss M A B C := by
  rw [kroneckerMaskedLoss_def]
  exact sq_nonneg _

/-- Closed-form masked least-squares update for `B` in Kronecker decomposition with missing
entries. -/
noncomputable def kroneckerMaskedOptB {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) : Matrix m₁ n₁ ℝ :=
  Matrix.of fun i j ↦
    scalarMatrixProj (kroneckerBlock M i j ⊙ kroneckerBlock A i j) (kroneckerBlock M i j ⊙ C)

/-- Definitional expansion of `kroneckerMaskedOptB`. -/
theorem kroneckerMaskedOptB_def {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedOptB M A C = Matrix.of fun i j ↦
      scalarMatrixProj (kroneckerBlock M i j ⊙ kroneckerBlock A i j)
        (kroneckerBlock M i j ⊙ C) := by rfl

/-- Entrywise evaluation of `kroneckerMaskedOptB`. -/
@[simp, grind =] theorem kroneckerMaskedOptB_apply {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    kroneckerMaskedOptB M A C i j =
      scalarMatrixProj (kroneckerBlock M i j ⊙ kroneckerBlock A i j)
        (kroneckerBlock M i j ⊙ C) := by rfl

/-- Closed-form masked least-squares update for `C` in Kronecker decomposition with missing
entries. -/
noncomputable def kroneckerMaskedOptC {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) : Matrix m₂ n₂ ℝ :=
  Matrix.of fun r s ↦
    scalarMatrixProj (kroneckerStrideSlice M r s ⊙ kroneckerStrideSlice A r s)
      (kroneckerStrideSlice M r s ⊙ B)

/-- Definitional expansion of `kroneckerMaskedOptC`. -/
theorem kroneckerMaskedOptC_def {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) :
    kroneckerMaskedOptC M A B = Matrix.of fun r s ↦
      scalarMatrixProj (kroneckerStrideSlice M r s ⊙ kroneckerStrideSlice A r s)
        (kroneckerStrideSlice M r s ⊙ B) := by rfl

/-- Entrywise evaluation of `kroneckerMaskedOptC`. -/
@[simp, grind =] theorem kroneckerMaskedOptC_apply {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (r : m₂) (s : n₂) :
    kroneckerMaskedOptC M A B r s =
      scalarMatrixProj (kroneckerStrideSlice M r s ⊙ kroneckerStrideSlice A r s)
        (kroneckerStrideSlice M r s ⊙ B) := by rfl

/-- Block-sum decomposition of `kroneckerMaskedLoss` with respect to `B`. -/
theorem kroneckerMaskedLoss_eq_sum_block {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A B C =
      ∑ i : m₁, ∑ j : n₁,
        ‖(kroneckerBlock M i j ⊙ kroneckerBlock A i j) -
          B i j • (kroneckerBlock M i j ⊙ C)‖ ^ 2 := by
  simp only [kroneckerMaskedLoss_def, frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    kroneckerBlock_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Stride-slice sum decomposition of `kroneckerMaskedLoss` with respect to `C`. -/
theorem kroneckerMaskedLoss_eq_sum_strideSlice {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A B C =
      ∑ r : m₂, ∑ s : n₂,
        ‖(kroneckerStrideSlice M r s ⊙ kroneckerStrideSlice A r s) -
          C r s • (kroneckerStrideSlice M r s ⊙ B)‖ ^ 2 := by
  rw [kroneckerMaskedLoss_def,
    ← frobenius_norm_sq_reindex (Equiv.prodComm m₁ m₂) (Equiv.prodComm n₁ n₂)]
  simp only [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.hadamard_apply, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, kroneckerStrideSlice_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Global coordinate optimality of `kroneckerMaskedOptB` in squared masked Frobenius loss. -/
theorem kroneckerMaskedLoss_kroneckerMaskedOptB_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B' : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A (kroneckerMaskedOptB M A C) C ≤ kroneckerMaskedLoss M A B' C := by
  rw [kroneckerMaskedLoss_eq_sum_block, kroneckerMaskedLoss_eq_sum_block]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    norm_sub_scalarMatrixProj_sq_le
      (kroneckerBlock M i j ⊙ kroneckerBlock A i j) (kroneckerBlock M i j ⊙ C) (B' i j)

/-- Global coordinate optimality of `kroneckerMaskedOptB` in unsquared masked Frobenius norm. -/
theorem norm_kroneckerMaskedOptB_sub_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B' : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ) :
    ‖M ⊙ (kroneckerMaskedOptB M A C ⊗ₖ C - A)‖ ≤ ‖M ⊙ (B' ⊗ₖ C - A)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (kroneckerMaskedLoss_kroneckerMaskedOptB_le M A B' C)

/-- Global coordinate optimality of `kroneckerMaskedOptC` in squared masked Frobenius loss. -/
theorem kroneckerMaskedLoss_kroneckerMaskedOptC_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C' : Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A B (kroneckerMaskedOptC M A B) ≤ kroneckerMaskedLoss M A B C' := by
  rw [kroneckerMaskedLoss_eq_sum_strideSlice, kroneckerMaskedLoss_eq_sum_strideSlice]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
    norm_sub_scalarMatrixProj_sq_le
      (kroneckerStrideSlice M r s ⊙ kroneckerStrideSlice A r s)
      (kroneckerStrideSlice M r s ⊙ B) (C' r s)

/-- Global coordinate optimality of `kroneckerMaskedOptC` in unsquared masked Frobenius norm. -/
theorem norm_kroneckerMaskedOptC_sub_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (C' : Matrix m₂ n₂ ℝ) :
    ‖M ⊙ (B ⊗ₖ kroneckerMaskedOptC M A B - A)‖ ≤ ‖M ⊙ (B ⊗ₖ C' - A)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (kroneckerMaskedLoss_kroneckerMaskedOptC_le M A B C')

/-- One alternating least-squares iteration `(B, C) ↦ (B', C')` for masked low-rank Kronecker
decomposition. -/
noncomputable def kroneckerMaskedALSStep {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ)
    (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ :=
  let B' := kroneckerMaskedOptB M A BC.2
  (B', kroneckerMaskedOptC M A B')

/-- Definitional expansion of `kroneckerMaskedALSStep`. -/
theorem kroneckerMaskedALSStep_def {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    kroneckerMaskedALSStep M A BC =
      (kroneckerMaskedOptB M A BC.2, kroneckerMaskedOptC M A (kroneckerMaskedOptB M A BC.2)) := by
  rfl

/-- First component of `kroneckerMaskedALSStep M A BC`. -/
@[simp, grind =] theorem kroneckerMaskedALSStep_fst {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    (kroneckerMaskedALSStep M A BC).1 = kroneckerMaskedOptB M A BC.2 := by rfl

/-- Second component of `kroneckerMaskedALSStep M A BC`. -/
@[simp, grind =] theorem kroneckerMaskedALSStep_snd {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    (kroneckerMaskedALSStep M A BC).2 =
      kroneckerMaskedOptC M A (kroneckerMaskedOptB M A BC.2) := by rfl

/-- Each masked alternating least-squares iteration `kroneckerMaskedALSStep` monotonically decreases
(or preserves) `kroneckerMaskedLoss`. -/
theorem kroneckerMaskedLoss_kroneckerMaskedALSStep_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    kroneckerMaskedLoss M A (kroneckerMaskedALSStep M A BC).1 (kroneckerMaskedALSStep M A BC).2 ≤
      kroneckerMaskedLoss M A BC.1 BC.2 :=
  (kroneckerMaskedLoss_kroneckerMaskedOptC_le M A (kroneckerMaskedOptB M A BC.2) BC.2).trans
    (kroneckerMaskedLoss_kroneckerMaskedOptB_le M A BC.1 BC.2)

/-- Iterates of `kroneckerMaskedALSStep` have antitone masked Kronecker approximation loss. -/
theorem kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep_antitone {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    Antitone fun k : ℕ ↦ kroneckerMaskedLoss M A
      ((kroneckerMaskedALSStep M A)^[k] BC).1 ((kroneckerMaskedALSStep M A)^[k] BC).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact kroneckerMaskedLoss_kroneckerMaskedALSStep_le M A ((kroneckerMaskedALSStep M A)^[k] BC)

/-- Objective-value convergence of masked Kronecker ALS (`kroneckerMaskedALSStep`). -/
theorem tendsto_kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (BC : Matrix m₁ n₁ ℝ × Matrix m₂ n₂ ℝ) :
    ∃ L_inf : ℝ, 0 ≤ L_inf ∧ Filter.Tendsto
      (fun k : ℕ ↦ kroneckerMaskedLoss M A
        ((kroneckerMaskedALSStep M A)^[k] BC).1 ((kroneckerMaskedALSStep M A)^[k] BC).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, le_ciInf fun k ↦ kroneckerMaskedLoss_nonneg M A _ _,
    tendsto_atTop_ciInf
      (kroneckerMaskedLoss_iterate_kroneckerMaskedALSStep_antitone M A BC) ⟨0, ?_⟩⟩
  rintro y ⟨k, rfl⟩
  exact kroneckerMaskedLoss_nonneg M A _ _

/-- Strict-descent witness for `kroneckerMaskedALSStep` under a partial `{0,1}` observation mask.
-/
theorem exists_kroneckerMaskedALSStep_strict_descent :
    ∃ (M A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (B₀ C₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ij kl, M ij kl = 0 ∨ M ij kl = 1) ∧
      (∃ ij kl, M ij kl = 0) ∧ (∃ ij kl, M ij kl = 1) ∧
      0 < kroneckerMaskedLoss M A B₀ C₀ ∧
      kroneckerMaskedLoss M A (kroneckerMaskedALSStep M A (B₀, C₀)).1
          (kroneckerMaskedALSStep M A (B₀, C₀)).2 <
        kroneckerMaskedLoss M A B₀ C₀ := by
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun ij kl ↦ if ij.2 = kl.2 then 1 else 0
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 1]]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := B₁ ⊗ₖ C₀
  have hM01 : ∀ ij kl, M ij kl = 0 ∨ M ij kl = 1 := fun ij kl ↦ by
    dsimp [M]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hpos : 0 < kroneckerMaskedLoss M A B₀ C₀ := by
    have hne : M ⊙ (B₀ ⊗ₖ C₀ - A) ≠ 0 := fun h ↦ by
      have h00 := congr_fun (congr_fun h (0, 0)) (0, 0)
      norm_num [M, A, B₀, B₁, C₀] at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hopt : kroneckerMaskedLoss M A (kroneckerMaskedOptB M A C₀) C₀ = 0 := by
    have h0 : kroneckerMaskedLoss M A B₁ C₀ = 0 := by simp [kroneckerMaskedLoss_def, A]
    exact le_antisymm ((kroneckerMaskedLoss_kroneckerMaskedOptB_le M A B₁ C₀).trans_eq h0)
      (kroneckerMaskedLoss_nonneg _ _ _ _)
  have hstep : kroneckerMaskedLoss M A (kroneckerMaskedALSStep M A (B₀, C₀)).1
      (kroneckerMaskedALSStep M A (B₀, C₀)).2 = 0 := by
    refine le_antisymm ?_ (kroneckerMaskedLoss_nonneg _ _ _ _)
    calc kroneckerMaskedLoss M A (kroneckerMaskedALSStep M A (B₀, C₀)).1
          (kroneckerMaskedALSStep M A (B₀, C₀)).2
        ≤ kroneckerMaskedLoss M A (kroneckerMaskedOptB M A C₀) C₀ :=
          kroneckerMaskedLoss_kroneckerMaskedOptC_le M A (kroneckerMaskedOptB M A C₀) C₀
      _ = 0 := hopt
  exact ⟨M, A, B₀, C₀, hM01, ⟨(0, 0), (0, 1), by simp [M]⟩, ⟨(0, 0), (0, 0), rfl⟩,
    hpos, hstep.symm ▸ hpos⟩

/-- For a `{0, 1}`-valued observation mask `M`, the masked block inner product simplifies to
`((kroneckerBlock A i j)ᵀ * (C ⊙ kroneckerBlock M i j)).trace` and the masked Gram trace equals
`‖C ⊙ kroneckerBlock M i j‖ ^ 2`. -/
theorem trace_masked_block_of_zero_or_one {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    {M : Matrix (m₁ × m₂) (n₁ × n₂) ℝ} (hM : ∀ ij kl, M ij kl = 0 ∨ M ij kl = 1)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    ((kroneckerBlock M i j ⊙ kroneckerBlock A i j)ᵀ * (kroneckerBlock M i j ⊙ C)).trace =
        ((kroneckerBlock A i j)ᵀ * (C ⊙ kroneckerBlock M i j)).trace ∧
      ((kroneckerBlock M i j ⊙ C)ᵀ * (kroneckerBlock M i j ⊙ C)).trace =
        ‖C ⊙ kroneckerBlock M i j‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.hadamard_apply, kroneckerBlock_apply]
    rcases hM (i, r) (j, s) with h | h <;> simp [h]
  · rw [trace_transpose_mul_self_eq_norm_sq, Matrix.hadamard_comm]

/-- Simplified trace-over-norm-squared formula for `kroneckerMaskedOptB` when `M` takes values in
`{0, 1}`. -/
theorem kroneckerMaskedOptB_apply_of_zero_or_one {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    {M : Matrix (m₁ × m₂) (n₁ × n₂) ℝ} (hM : ∀ ij kl, M ij kl = 0 ∨ M ij kl = 1)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (C : Matrix m₂ n₂ ℝ) (i : m₁) (j : n₁) :
    kroneckerMaskedOptB M A C i j =
      ((kroneckerBlock A i j)ᵀ * (C ⊙ kroneckerBlock M i j)).trace /
        ‖C ⊙ kroneckerBlock M i j‖ ^ 2 := by
  obtain ⟨hnum, hden⟩ := trace_masked_block_of_zero_or_one hM A C i j
  rw [kroneckerMaskedOptB_apply, scalarMatrixProj_def, hnum, hden]

/-- Simplified trace-over-norm-squared formula for `kroneckerMaskedOptC` when `M` takes values in
`{0, 1}`. -/
theorem kroneckerMaskedOptC_apply_of_zero_or_one {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    {M : Matrix (m₁ × m₂) (n₁ × n₂) ℝ} (hM : ∀ ij kl, M ij kl = 0 ∨ M ij kl = 1)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B : Matrix m₁ n₁ ℝ) (r : m₂) (s : n₂) :
    kroneckerMaskedOptC M A B r s =
      ((kroneckerStrideSlice A r s)ᵀ * (B ⊙ kroneckerStrideSlice M r s)).trace /
        ‖B ⊙ kroneckerStrideSlice M r s‖ ^ 2 := by
  rw [kroneckerMaskedOptC_apply, scalarMatrixProj_def, trace_transpose_mul_self_eq_norm_sq,
    Matrix.hadamard_comm (kroneckerStrideSlice M r s) B]
  congr 1
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.hadamard_apply, kroneckerStrideSlice_apply]
  rcases hM (i, r) (j, s) with h | h <;> simp [h, mul_comm]

/-- Counterexample on `2 × 2` blocks showing that for a partial-observation `{0, 1}`-valued mask `M`
with both missing (`0`) and observed (`1`) entries, nonzero factors
`B₀, C : Matrix (Fin 2) (Fin 2) ℝ`, and exact target `A = B₀ ⊗ₖ C`, the repaired updates
`kroneckerMaskedOptB M A C` and `kroneckerMaskedOptC M A B₀` achieve zero masked loss, whereas the
squared-Frobenius ratio formulas produce strictly positive masked loss for both `B` and `C`. -/
theorem exists_kroneckerMasked_paperFormula_not_optimal :
    ∃ (M A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (B₀ C : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ij kl, M ij kl = 0 ∨ M ij kl = 1) ∧
      (∃ ij kl, M ij kl = 0) ∧ (∃ ij kl, M ij kl = 1) ∧
      B₀ ≠ 0 ∧ C ≠ 0 ∧ A = B₀ ⊗ₖ C ∧
      kroneckerMaskedLoss M A (kroneckerMaskedOptB M A C) C = 0 ∧
      kroneckerMaskedLoss M A B₀ (kroneckerMaskedOptC M A B₀) = 0 ∧
      0 < kroneckerMaskedLoss M A
        (Matrix.of fun i j ↦
          ‖kroneckerBlock A i j ⊙ C ⊙ kroneckerBlock M i j‖ ^ 2 /
            ‖C ⊙ C ⊙ kroneckerBlock M i j‖ ^ 2) C ∧
      0 < kroneckerMaskedLoss M A B₀
        (Matrix.of fun r s ↦
          ‖kroneckerStrideSlice A r s ⊙ B₀ ⊙ kroneckerStrideSlice M r s‖ ^ 2 /
            ‖B₀ ⊙ B₀ ⊙ kroneckerStrideSlice M r s‖ ^ 2) := by
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun ij kl ↦ if ij.2 = kl.2 then 1 else 0
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := B₀ ⊗ₖ C
  have hM01 : ∀ ij kl, M ij kl = 0 ∨ M ij kl = 1 := fun ij kl ↦ by
    dsimp [M]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hB₀ : B₀ ≠ 0 := fun h ↦ by
    have h00 : B₀ 0 0 = 0 := congr_fun (congr_fun h 0) 0
    norm_num [B₀] at h00
  have hC : C ≠ 0 := fun h ↦ by
    have h00 : C 0 0 = 0 := congr_fun (congr_fun h 0) 0
    norm_num [C] at h00
  have hloss0 : kroneckerMaskedLoss M A B₀ C = 0 := by simp [kroneckerMaskedLoss_def, A]
  have hOptB0 : kroneckerMaskedLoss M A (kroneckerMaskedOptB M A C) C = 0 :=
    le_antisymm ((kroneckerMaskedLoss_kroneckerMaskedOptB_le M A B₀ C).trans_eq hloss0)
      (sq_nonneg _)
  have hOptC0 : kroneckerMaskedLoss M A B₀ (kroneckerMaskedOptC M A B₀) = 0 :=
    le_antisymm ((kroneckerMaskedLoss_kroneckerMaskedOptC_le M A B₀ C).trans_eq hloss0)
      (sq_nonneg _)
  let Bp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    ‖kroneckerBlock A i j ⊙ C ⊙ kroneckerBlock M i j‖ ^ 2 /
      ‖C ⊙ C ⊙ kroneckerBlock M i j‖ ^ 2
  have hBp_pos : 0 < kroneckerMaskedLoss M A Bp C := by
    have hBp_nonneg : 0 ≤ Bp 0 0 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hne : M ⊙ (Bp ⊗ₖ C - A) ≠ 0 := fun h ↦ by
      have h00 : (M ⊙ (Bp ⊗ₖ C - A)) (0, 0) (0, 0) = 0 :=
        congr_fun (congr_fun h (0, 0)) (0, 0)
      simp only [M, A, B₀, C, Matrix.hadamard_apply, Matrix.of_apply, Matrix.sub_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        ↓reduceIte] at h00
      linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let Cp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦
    ‖kroneckerStrideSlice A r s ⊙ B₀ ⊙ kroneckerStrideSlice M r s‖ ^ 2 /
      ‖B₀ ⊙ B₀ ⊙ kroneckerStrideSlice M r s‖ ^ 2
  have hCp_val : Cp 0 0 = 4 := by
    simp only [Cp, Matrix.of_apply, frobenius_norm_sq_eq_sum, Fin.sum_univ_two,
      Matrix.hadamard_apply, kroneckerStrideSlice_apply, A, B₀, C, M,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
  have hCp_pos : 0 < kroneckerMaskedLoss M A B₀ Cp := by
    have hne : M ⊙ (B₀ ⊗ₖ Cp - A) ≠ 0 := fun h ↦ by
      have h00 : (M ⊙ (B₀ ⊗ₖ Cp - A)) (0, 0) (0, 0) = 0 :=
        congr_fun (congr_fun h (0, 0)) (0, 0)
      simp only [M, A, B₀, C, Matrix.hadamard_apply, Matrix.of_apply, Matrix.sub_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        ↓reduceIte, hCp_val] at h00
      norm_num at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact ⟨M, A, B₀, C, hM01, ⟨(0, 0), (0, 1), by simp [M]⟩, ⟨(0, 0), (0, 0), rfl⟩,
    hB₀, hC, rfl, hOptB0, hOptC0, hBp_pos, hCp_pos⟩

end Papers.arxiv_2408_05883
