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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Alternating Least Squares for Low-Rank Matrix Approximation

This module formalizes Section 1 (matrix completion formulation) and Section 2 ("Alternating Least
Squares") of Jun Lu, *Low-Rank Approximation, Adaptation, and Other Tales* (`arXiv:2408.05883v1`),
under standard Lean axioms. Given a data matrix $A \in \mathbb{R}^{m \times n}$ and inner
dimension $k$, alternating least squares (ALS) seeks factor matrices
$W \in \mathbb{R}^{m \times k}$ and $Z \in \mathbb{R}^{k \times n}$ minimizing the squared
Frobenius reconstruction error
$L(W, Z) = \sum_{j=1}^n \sum_{i=1}^m (a_{ij} - w_i^\top z_j)^2 = \|W Z - A\|_F^2$.
Sections 2.1–2.2 (regularized and masked ALS) live in
`Papers.arxiv_2408_05883.RegularizedALS`.

## Main declarations

* `Papers.arxiv_2408_05883.alsLoss`: the per-example squared reconstruction error
  $\sum_j \sum_i (A_{ij} - w_i^\top z_j)^2$, proved equal to $\|W Z - A\|_F^2$,
  $\mathrm{tr}((W Z - A)(W Z - A)^\top)$, and $\sum_j \|W z_j - a_j\|_2^2$.
* `Papers.arxiv_2408_05883.alsTildeW`: the block-diagonal Kronecker lift
  $\widetilde{W} = I_n \otimes W$ reducing the $Z$-subproblem to ordinary least squares on
  column-stacked vectors (`alsTildeW_mulVec_vec_sub_vec`, `alsLoss_eq_tildeW_norm_sq`,
  `vec_alsUpdateZ`).
* `Papers.arxiv_2408_05883.alsCompletionObj`,
  `Papers.arxiv_2408_05883.alsCompletionObj_rank_le_equivalence`,
  `Papers.arxiv_2408_05883.alsCompletion_rank_le_equivalence`: Section 1 matrix completion
  equivalence between rank-$\le k$ matrices and unconstrained factor pairs $(W, Z)$.
* `Papers.arxiv_2408_05883.convexOn_alsLoss_right`,
  `Papers.arxiv_2408_05883.convexOn_alsLoss_left`,
  `Papers.arxiv_2408_05883.not_convexOn_alsLoss_joint`,
  `Papers.arxiv_2408_05883.not_convexOn_alsLoss_joint_of_nonempty`: marginal convexity in each
  factor separately and lack of joint convexity in $(W, Z)$ simultaneously for arbitrary nonempty
  dimensions and arbitrary $A$.
* `Papers.arxiv_2408_05883.alsGradZ`, `Papers.arxiv_2408_05883.alsUpdateZ`,
  `Papers.arxiv_2408_05883.alsHessianZ`: gradient $2 W^\top (W Z - A)$, candidate least-squares
  update $(W^\top W)^{-1} W^\top A$, and vectorized Hessian $2 \widetilde{W}^\top \widetilde{W}$,
  with positive definiteness, unique global optimality, and full row rank preservation
  (`rank_alsUpdateZ_eq_of_full_rank`, `rank_alsUpdateZ_eq`).
* `Papers.arxiv_2408_05883.alsGradW`, `Papers.arxiv_2408_05883.alsUpdateW`,
  `Papers.arxiv_2408_05883.alsTildeZ`, `Papers.arxiv_2408_05883.alsHessianW`,
  `Papers.arxiv_2408_05883.alsStep`: dual $W$-subproblem gradient $2 (W Z - A) Z^\top$,
  least-squares update $((Z Z^\top)^{-1} Z A^\top)^\top$, Hessian
  $2 \widetilde{Z} \widetilde{Z}^\top$, full column rank preservation
  (`rank_alsUpdateW_eq_of_full_rank`, `rank_alsUpdateW_eq`), one full alternating step with rank
  preservation, monotone loss descent, objective convergence (`tendsto_alsLoss_iterate_alsStep`),
  a strict saddle-point counterexample to Remark 1 (`exists_alsStep_fixedPoint_not_localMin`), and
  a concrete $3 \times 3$, rank-$2$ witness (`exists_als_intended_domain_witness`).

## Source correspondence

* Section 1, Matrix Completion equivalence (lines 137–147): `alsCompletionObj`,
  `alsCompletionObj_eq_norm_sq_of_zero_or_one`, `alsCompletionObj_rank_le_equivalence`,
  `alsCompletion_rank_le_equivalence`.
* Section 2, Equation (1) (`\label{equation:als-per-example-loss}`, lines 204–212, 239–277):
  `alsLoss`, `alsLoss_eq_frobenius_norm_sq`, `alsLoss_eq_trace_mul_transpose`,
  `alsLoss_eq_sum_col_norm_sq`, `alsTildeW`, `alsLoss_eq_tildeW_norm_sq`, `vec_alsUpdateZ`.
* Section 2, Remark 1 (lines 213, 226, 229–233): `convexOn_alsLoss_right`,
  `convexOn_alsLoss_left`, `not_convexOn_alsLoss_joint`,
  `not_convexOn_alsLoss_joint_of_nonempty`, `alsLoss_iterate_alsStep_antitone`,
  `tendsto_alsLoss_iterate_alsStep`, `exists_alsStep_fixedPoint_not_localMin`.
* Section 2, Equations (2)–(4), Footnote (line 304), Remark 2, Lemma 1
  (`\label{lemma:als-update-z-rank}`, lines 280–364): `alsGradZ`, `alsUpdateZ`, `alsHessianZ`,
  `strictConvexOn_pow_six_and_second_deriv_zero`,
  `dotProduct_two_smul_transpose_mul_self_mulVec_pos`, `posDef_alsHessianZ`,
  `posDef_alsHessianZ_of_lt`, `alsLoss_sub_alsUpdateZ`, `alsLoss_alsUpdateZ_le`,
  `ker_mulVecLin_inv_transpose_mul_self_mul_transpose`, `ker_mulVecLin_transpose_mul_transpose`,
  `rank_alsUpdateZ_eq_of_full_rank`, `rank_alsUpdateZ_eq`.
* Section 2, Equations (7)–(8), Lemma 2,
  Algorithm 1 (`\label{alg:als}`, lines 368–433): `alsGradW`, `alsUpdateW`, `alsTildeZ`,
  `alsHessianW`, `alsHessianW_eq`, `posDef_alsHessianW`, `posDef_alsHessianW_of_lt`,
  `alsLoss_sub_alsUpdateW`, `rank_alsUpdateW_eq_of_full_rank`, `rank_alsUpdateW_eq`, `alsStep`,
  `rank_alsStep`, `alsLoss_alsStep_le`, `rank_fst_iterate_alsStep`,
  `rank_iterate_alsStep_succ`, `exists_als_intended_domain_witness`.

## Formalization notes

* In `arXiv:2408.05883v1`, Remark 1 (line 232) claims that convergence of ALS to a local minimum is
  assured. While the objective sequence $L(W_t, Z_t)$ converges (`tendsto_alsLoss_iterate_alsStep`),
  `exists_alsStep_fixedPoint_not_localMin` exhibits a full-rank $3 \times 3$ matrix $A$ and
  full-rank initializations $(W_0, Z_0)$ (`k = 2 < 3 = m = n`) forming a fixed point of `alsStep A`
  that is a strict saddle point rather than a local minimum.
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius

variable {m n k : Type*}

/-! ### Private Frobenius norm and Euclidean norm squared helpers -/
private theorem frobenius_norm_sq_eq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
private theorem frobenius_norm_sq_eq_trace_transpose_mul [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq, Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
private theorem frobenius_norm_sq_eq_trace_mul_transpose [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
private theorem frobenius_norm_add_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E + D‖ ^ 2 = ‖E‖ ^ 2 + 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_trace_transpose_mul]
  have htr : (Dᵀ * E).trace = (Eᵀ * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]; ring
private theorem toLp_norm_sq_eq [Fintype m] (v : m → ℝ) : ‖toLp 2 v‖ ^ 2 = ∑ i : m, (v i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (toLp 2 v)
private theorem toLp_norm_sq_eq_dotProduct [Fintype m] (v : m → ℝ) : ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [toLp_norm_sq_eq]; simp [dotProduct, sq]

/-! ### Section 2: Per-example loss and Frobenius reconstruction objective -/
/-- Per-example squared reconstruction error $\sum_j \sum_i (A_{ij} - w_i^\top z_j)^2$. -/
def alsLoss [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : ℝ :=
  ∑ j : n, ∑ i : m, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2
theorem alsLoss_def [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ∑ j : n, ∑ i : m, (A i j - W.row i ⬝ᵥ Z.col j) ^ 2 := by rfl
/-- Entrywise expansion of `alsLoss` in terms of the matrix product `W * Z`. -/
theorem alsLoss_eq_sum_sub_sq [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ∑ i : m, ∑ j : n, ((W * Z) i j - A i j) ^ 2 := by
  rw [alsLoss_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : W.row i ⬝ᵥ Z.col j = (W * Z) i j := by
    simp [Matrix.mul_apply, dotProduct, Matrix.row, Matrix.col]
  rw [hmul]; ring
/-- The per-example loss equals the squared Frobenius norm $\|W Z - A\|_F^2$. -/
theorem alsLoss_eq_frobenius_norm_sq [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ‖W * Z - A‖ ^ 2 := by rw [alsLoss_eq_sum_sub_sq, frobenius_norm_sq_eq]; rfl
/-- Trace representation $L(W, Z) = \mathrm{tr}((W Z - A)(W Z - A)^\top)$. -/
theorem alsLoss_eq_trace_mul_transpose [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ((W * Z - A) * (W * Z - A)ᵀ).trace := by
  rw [alsLoss_eq_frobenius_norm_sq, frobenius_norm_sq_eq_trace_mul_transpose]
/-- Trace representation $L(W, Z) = \mathrm{tr}((W Z - A)^\top (W Z - A))$. -/
theorem alsLoss_eq_trace_transpose_mul [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ((W * Z - A)ᵀ * (W * Z - A)).trace := by
  rw [alsLoss_eq_frobenius_norm_sq, frobenius_norm_sq_eq_trace_transpose_mul]
/-- Transpose duality for the ALS objective: $L(A^\top, Z^\top, W^\top) = L(A, W, Z)$. -/
theorem alsLoss_transpose [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss Aᵀ Zᵀ Wᵀ = alsLoss A W Z := by
  rw [alsLoss_eq_frobenius_norm_sq, alsLoss_eq_frobenius_norm_sq]
  have h : Zᵀ * Wᵀ - Aᵀ = (W * Z - A)ᵀ := by rw [← Matrix.transpose_mul, Matrix.transpose_sub]
  rw [h, frobenius_norm_transpose]
/-- The ALS reconstruction loss is everywhere nonnegative. -/
theorem alsLoss_nonneg [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : 0 ≤ alsLoss A W Z := by
  rw [alsLoss_eq_frobenius_norm_sq]; positivity
/-- The ALS reconstruction loss vanishes if and only if $W Z = A$. -/
theorem alsLoss_eq_zero_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsLoss A W Z = 0 ↔ W * Z = A := by
  rw [alsLoss_eq_frobenius_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
@[simp] theorem alsLoss_self_mul [Fintype m] [Fintype n] [Fintype k]
    (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : alsLoss (W * Z) W Z = 0 :=
  (alsLoss_eq_zero_iff (W * Z) W Z).mpr rfl
/-- Column-by-column decomposition $L(W, Z) = \sum_{j \in n} \|W z_j - a_j\|_2^2$. -/
theorem alsLoss_eq_sum_col_norm_sq [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ∑ j : n, ‖toLp 2 (W *ᵥ Z.col j - A.col j)‖ ^ 2 := by
  rw [alsLoss_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toLp_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (W *ᵥ Z.col j) i = W.row i ⬝ᵥ Z.col j := rfl
  have hcol : A.col j i = A i j := rfl; rw [Pi.sub_apply, hrow, hcol]; ring
/-- Block-diagonal Kronecker lift $\widetilde{W} = I_n \otimes W$ stacking the column problems. -/
def alsTildeW (n : Type*) [DecidableEq n] (W : Matrix m k ℝ) : Matrix (n × m) (n × k) ℝ :=
  (1 : Matrix n n ℝ) ⊗ₖ W
theorem alsTildeW_def (n : Type*) [DecidableEq n] (W : Matrix m k ℝ) :
    alsTildeW n W = (1 : Matrix n n ℝ) ⊗ₖ W := by rfl
/-- Action of $\widetilde{W}$ on $\mathrm{vec}(Z)$ recovers $\mathrm{vec}(W Z - A)$. -/
theorem alsTildeW_mulVec_vec_sub_vec [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsTildeW n W *ᵥ Z.vec - A.vec = (W * Z - A).vec := by
  rw [alsTildeW_def, ← Matrix.vec_mul_eq_mulVec, Matrix.vec_sub]
/-- Vectorized OLS loss $L(W, Z) = \|\widetilde{W} \mathrm{vec}(Z) - \mathrm{vec}(A)\|_2^2$. -/
theorem alsLoss_eq_tildeW_norm_sq [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A W Z = ‖toLp 2 (alsTildeW n W *ᵥ Z.vec - A.vec)‖ ^ 2 := by
  rw [alsTildeW_mulVec_vec_sub_vec, toLp_norm_sq_eq, alsLoss_eq_sum_sub_sq,
    Fintype.sum_prod_type, Finset.sum_comm]; rfl

/-! ### Section 1: Matrix Completion Rank-Constrained vs. Factorized Equivalence -/
/-- Masked squared error $\sum_{i,j} (X_{ij} - A_{ij})^2 M_{ij}$ from Section 1. -/
def alsCompletionObj [Fintype m] [Fintype n] (M A X : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (X i j - A i j) ^ 2 * M i j
theorem alsCompletionObj_def [Fintype m] [Fintype n] (M A X : Matrix m n ℝ) :
    alsCompletionObj M A X = ∑ i : m, ∑ j : n, (X i j - A i j) ^ 2 * M i j := by rfl
/-- For a $\{0, 1\}$-valued mask `M`, `alsCompletionObj M A X` equals `‖M ⊙ A - M ⊙ X‖ ^ 2`. -/
theorem alsCompletionObj_eq_norm_sq_of_zero_or_one [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (A X : Matrix m n ℝ) :
    alsCompletionObj M A X = ‖M ⊙ A - M ⊙ X‖ ^ 2 := by
  rw [alsCompletionObj_def, frobenius_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hM i j with h | h <;> simp [h]; ring
/-- Every matrix `X` of rank at most `k` factors as `W * Z` (`m × k` times `k × n`), and
conversely every `W * Z` has rank at most `k`, equating the rank-constrained completion objective
set and global minimizers with unconstrained factorized optimization over `(W, Z)` directly on
`alsCompletionObj`. -/
theorem alsCompletionObj_rank_le_equivalence [Fintype m] [Fintype n]
    (M A : Matrix m n ℝ) (k : ℕ) :
    (∀ X : Matrix m n ℝ, X.rank ≤ k →
      ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        W * Z = X ∧ alsCompletionObj M A X = alsCompletionObj M A (W * Z)) ∧
    (∀ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), (W * Z).rank ≤ k) ∧
    (sInf {v : ℝ | ∃ X : Matrix m n ℝ, X.rank ≤ k ∧ v = alsCompletionObj M A X} =
      sInf {v : ℝ | ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        v = alsCompletionObj M A (W * Z)}) ∧
    (∀ X : Matrix m n ℝ, X.rank ≤ k →
      ((∀ Y : Matrix m n ℝ, Y.rank ≤ k → alsCompletionObj M A X ≤ alsCompletionObj M A Y) ↔
        ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), X = W * Z ∧
          ∀ (W' : Matrix m (Fin k) ℝ) (Z' : Matrix (Fin k) n ℝ),
            alsCompletionObj M A (W * Z) ≤ alsCompletionObj M A (W' * Z'))) := by
  have hfac : ∀ X : Matrix m n ℝ, X.rank ≤ k →
      ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), X = W * Z := fun X hX ↦
    (Matrix.rank_le_iff_exists_eq_mul X k).mp hX
  have hmul : ∀ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), (W * Z).rank ≤ k := fun W Z ↦
    (Matrix.rank_mul_le_left W Z).trans (by simpa using Matrix.rank_le_card_width W)
  have hset : {v : ℝ | ∃ X : Matrix m n ℝ, X.rank ≤ k ∧ v = alsCompletionObj M A X} =
      {v : ℝ | ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        v = alsCompletionObj M A (W * Z)} := by
    ext v; constructor
    · rintro ⟨X, hX, rfl⟩; obtain ⟨W, Z, hWZ⟩ := hfac X hX; exact ⟨W, Z, hWZ ▸ rfl⟩
    · rintro ⟨W, Z, rfl⟩; exact ⟨W * Z, hmul W Z, rfl⟩
  refine ⟨fun X hX ↦ ?_, hmul, congrArg sInf hset, fun X hX ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · obtain ⟨W, Z, hWZ⟩ := hfac X hX; exact ⟨W, Z, hWZ.symm, hWZ ▸ rfl⟩
  · obtain ⟨W, Z, hWZ⟩ := hfac X hX
    exact ⟨W, Z, hWZ, fun W' Z' ↦ hWZ ▸ hmin (W' * Z') (hmul W' Z')⟩
  · rintro ⟨W, Z, rfl, hmin⟩ Y hY
    obtain ⟨W', Z', hWZ'⟩ := hfac Y hY
    exact hWZ' ▸ hmin W' Z'

/-- Section 1 matrix completion equivalence on the masked Frobenius objective
`‖M ⊙ A - M ⊙ X‖ ^ 2`. -/
theorem alsCompletion_rank_le_equivalence [Fintype m] [Fintype n]
    (M A : Matrix m n ℝ) (k : ℕ) :
    (∀ X : Matrix m n ℝ, X.rank ≤ k →
      ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        W * Z = X ∧ ‖M ⊙ A - M ⊙ X‖ ^ 2 = ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2) ∧
    (∀ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), (W * Z).rank ≤ k) ∧
    (sInf {v : ℝ | ∃ X : Matrix m n ℝ, X.rank ≤ k ∧ v = ‖M ⊙ A - M ⊙ X‖ ^ 2} =
      sInf {v : ℝ | ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        v = ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2}) ∧
    (∀ X : Matrix m n ℝ, X.rank ≤ k →
      ((∀ Y : Matrix m n ℝ, Y.rank ≤ k → ‖M ⊙ A - M ⊙ X‖ ^ 2 ≤ ‖M ⊙ A - M ⊙ Y‖ ^ 2) ↔
        ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), X = W * Z ∧
          ∀ (W' : Matrix m (Fin k) ℝ) (Z' : Matrix (Fin k) n ℝ),
            ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2 ≤ ‖M ⊙ A - M ⊙ (W' * Z')‖ ^ 2)) := by
  have hfac : ∀ X : Matrix m n ℝ, X.rank ≤ k →
      ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), X = W * Z := fun X hX ↦
    (Matrix.rank_le_iff_exists_eq_mul X k).mp hX
  have hmul : ∀ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ), (W * Z).rank ≤ k := fun W Z ↦
    (Matrix.rank_mul_le_left W Z).trans (by simpa using Matrix.rank_le_card_width W)
  have hset : {v : ℝ | ∃ X : Matrix m n ℝ, X.rank ≤ k ∧ v = ‖M ⊙ A - M ⊙ X‖ ^ 2} =
      {v : ℝ | ∃ (W : Matrix m (Fin k) ℝ) (Z : Matrix (Fin k) n ℝ),
        v = ‖M ⊙ A - M ⊙ (W * Z)‖ ^ 2} := by
    ext v; constructor
    · rintro ⟨X, hX, rfl⟩; obtain ⟨W, Z, hWZ⟩ := hfac X hX; exact ⟨W, Z, hWZ ▸ rfl⟩
    · rintro ⟨W, Z, rfl⟩; exact ⟨W * Z, hmul W Z, rfl⟩
  refine ⟨fun X hX ↦ ?_, hmul, congrArg sInf hset, fun X hX ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · obtain ⟨W, Z, hWZ⟩ := hfac X hX; exact ⟨W, Z, hWZ.symm, hWZ ▸ rfl⟩
  · obtain ⟨W, Z, hWZ⟩ := hfac X hX
    exact ⟨W, Z, hWZ, fun W' Z' ↦ hWZ ▸ hmin (W' * Z') (hmul W' Z')⟩
  · rintro ⟨W, Z, rfl, hmin⟩ Y hY
    obtain ⟨W', Z', hWZ'⟩ := hfac Y hY
    exact hWZ' ▸ hmin W' Z'

/-! ### Marginal convexity and lack of joint convexity -/
/-- For fixed $W$, the loss $Z \mapsto L(W, Z)$ is convex on $\mathbb{R}^{k \times n}$. -/
theorem convexOn_alsLoss_right [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) :
    ConvexOn ℝ Set.univ (fun Z : Matrix k n ℝ ↦ alsLoss A W Z) := by
  refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
  simp_rw [alsLoss_eq_sum_sub_sq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hb_eq : b = 1 - a := by linarith
  have hlin : (W * (a • Z₁ + b • Z₂)) i j - A i j =
      a * ((W * Z₁) i j - A i j) + b * ((W * Z₂) i j - A i j) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb_eq]; ring
  rw [hlin]
  set u := (W * Z₁) i j - A i j; set v := (W * Z₂) i j - A i j
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith
/-- For fixed $Z$, the loss $W \mapsto L(W, Z)$ is convex on $\mathbb{R}^{m \times k}$. -/
theorem convexOn_alsLoss_left [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) :
    ConvexOn ℝ Set.univ (fun W : Matrix m k ℝ ↦ alsLoss A W Z) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp_rw [alsLoss_eq_sum_sub_sq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hb_eq : b = 1 - a := by linarith
  have hlin : ((a • W₁ + b • W₂) * Z) i j - A i j =
      a * ((W₁ * Z) i j - A i j) + b * ((W₂ * Z) i j - A i j) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb_eq]; ring
  rw [hlin]
  set u := (W₁ * Z) i j - A i j; set v := (W₂ * Z) i j - A i j
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith
/-- The ALS objective $(W, Z) \mapsto L(W, Z)$ is not jointly convex in $(W, Z)$ simultaneously. -/
theorem not_convexOn_alsLoss_joint : ¬ ConvexOn ℝ Set.univ
      (fun WZ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ alsLoss 1 WZ.1 WZ.2) := by
  intro hconv
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Z₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let p₁ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (I₁, I₁)
  let p₂ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (-I₁, -I₁)
  have hmid := @hconv.2 p₁ trivial p₂ trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : alsLoss I₁ I₁ I₁ = 0 := by rw [alsLoss_eq_zero_iff, Matrix.mul_one]
  have h2 : alsLoss I₁ (-I₁) (-I₁) = 0 := by rw [alsLoss_eq_zero_iff, neg_mul_neg, Matrix.mul_one]
  have hsum : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (Z₀, Z₀) := by ext <;> simp [p₁, p₂, I₁, Z₀]
  have h0 : alsLoss I₁ Z₀ Z₀ = 1 := by
    simp [I₁, Z₀, alsLoss_def, Matrix.row, Matrix.col, dotProduct]
  change alsLoss I₁ ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 ≤
    (1 / 2 : ℝ) • alsLoss I₁ I₁ I₁ + (1 / 2 : ℝ) • alsLoss I₁ (-I₁) (-I₁) at hmid
  rw [hsum, h1, h2, h0] at hmid; norm_num at hmid
/-- For arbitrary nonempty finite dimensions and any $A$, the ALS objective fails to be jointly
convex on $\mathbb{R}^{m \times k} \times \mathbb{R}^{k \times n}$. -/
theorem not_convexOn_alsLoss_joint_of_nonempty
    [Fintype m] [Fintype n] [Fintype k] [Nonempty m] [Nonempty n] [Nonempty k]
    (A : Matrix m n ℝ) :
    ¬ ConvexOn ℝ Set.univ (fun WZ : Matrix m k ℝ × Matrix k n ℝ ↦ alsLoss A WZ.1 WZ.2) := by
  classical
  intro hconv
  let i₀ : m := Classical.arbitrary m; let j₀ : n := Classical.arbitrary n
  let l₀ : k := Classical.arbitrary k; let s : ℝ := 2 * (|A i₀ j₀| + 2)
  let E₁ : Matrix m k ℝ := Matrix.of fun i l ↦ if i = i₀ ∧ l = l₀ then s else 0
  let E₂ : Matrix k n ℝ := Matrix.of fun l j ↦ if l = l₀ ∧ j = j₀ then s else 0
  have hmid := @hconv.2 (E₁, 0) trivial (0, E₂) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  change alsLoss A ((1 / 2 : ℝ) • E₁ + (1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • E₂) ≤
    (1 / 2 : ℝ) * alsLoss A E₁ 0 + (1 / 2 : ℝ) * alsLoss A 0 E₂ at hmid
  have hp1 : alsLoss A E₁ 0 = alsLoss A (0 : Matrix m k ℝ) 0 := by
    simp [alsLoss_eq_frobenius_norm_sq]
  have hp2 : alsLoss A 0 E₂ = alsLoss A (0 : Matrix m k ℝ) 0 := by
    simp [alsLoss_eq_frobenius_norm_sq]
  simp only [smul_zero, add_zero, zero_add, hp1, hp2] at hmid
  have hprod : ∀ i j, (((1 / 2 : ℝ) • E₁) * ((1 / 2 : ℝ) • E₂)) i j =
      if i = i₀ ∧ j = j₀ then (|A i₀ j₀| + 2) ^ 2 else 0 := fun i j ↦ by
    rw [Matrix.mul_apply]; split_ifs with hij
    · rw [Finset.sum_eq_single l₀]
      · simp [E₁, E₂, s, hij.1, hij.2]; ring
      · intro l _ hl; simp [E₁, E₂, hl]
      · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hi : i = i₀
      · have hj : j ≠ j₀ := fun hj ↦ hij ⟨hi, hj⟩; simp [E₂, hj]
      · simp [E₁, hi]
  have hdiff :
      alsLoss A ((1 / 2 : ℝ) • E₁) ((1 / 2 : ℝ) • E₂) - alsLoss A (0 : Matrix m k ℝ) 0 =
        (((|A i₀ j₀| + 2) ^ 2 - A i₀ j₀) ^ 2 - (0 - A i₀ j₀) ^ 2) := by
    simp_rw [alsLoss_eq_sum_sub_sq, Matrix.zero_mul, Matrix.zero_apply, ← Finset.sum_sub_distrib,
      hprod]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  nlinarith [abs_nonneg (A i₀ j₀), le_abs_self (A i₀ j₀), sq_nonneg (|A i₀ j₀|)]

/-! ### ALS1: Given `W`, Optimizing `Z` -/
/-- Gradient $\nabla_Z L(Z \mid W) = 2 W^\top (W Z - A) \in \mathbb{R}^{k \times n}$. -/
def alsGradZ [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : Matrix k n ℝ :=
  (2 : ℝ) • (Wᵀ * (W * Z - A))
theorem alsGradZ_def [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsGradZ A W Z = (2 : ℝ) • (Wᵀ * (W * Z - A)) := by rfl
@[simp, grind =] theorem alsGradZ_apply [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) (l : k) (j : n) :
    alsGradZ A W Z l j = 2 * (Wᵀ * (W * Z - A)) l j := by rfl
/-- Taylor expansion $L(W, Z + H) = L(W, Z) + \mathrm{tr}(\nabla_Z L^\top H) + \|W H\|_F^2$. -/
theorem alsLoss_add_right [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z H : Matrix k n ℝ) :
    alsLoss A W (Z + H) = alsLoss A W Z + ((alsGradZ A W Z)ᵀ * H).trace + ‖W * H‖ ^ 2 := by
  rw [alsLoss_eq_frobenius_norm_sq, alsLoss_eq_frobenius_norm_sq]
  have hsplit : W * (Z + H) - A = (W * Z - A) + W * H := by rw [Matrix.mul_add, sub_add_eq_add_sub]
  rw [hsplit, frobenius_norm_add_sq]
  have htr : ((alsGradZ A W Z)ᵀ * H).trace = 2 * ((W * Z - A)ᵀ * (W * H)).trace := by
    rw [alsGradZ_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [htr]
/-- Candidate least-squares update $Z = (W^\top W)^{-1} W^\top A \in \mathbb{R}^{k \times n}$. -/
noncomputable def alsUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) : Matrix k n ℝ := (Wᵀ * W)⁻¹ * Wᵀ * A
theorem alsUpdateZ_def [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) : alsUpdateZ A W = (Wᵀ * W)⁻¹ * Wᵀ * A := by rfl
/-- Vectorized Hessian $\nabla^2 L(Z \mid W) = 2 \widetilde{W}^\top \widetilde{W}$. -/
def alsHessianZ (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m k ℝ) :
    Matrix (n × k) (n × k) ℝ := (2 : ℝ) • ((alsTildeW n W)ᵀ * alsTildeW n W)
theorem alsHessianZ_def (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m k ℝ) :
    alsHessianZ n W = (2 : ℝ) • ((alsTildeW n W)ᵀ * alsTildeW n W) := by rfl
/-- Kronecker factorization $\nabla^2 L(Z \mid W) = I_n \otimes (2 W^\top W)$. -/
theorem alsHessianZ_eq (n : Type*) [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m k ℝ) :
    alsHessianZ n W = (1 : Matrix n n ℝ) ⊗ₖ ((2 : ℝ) • (Wᵀ * W)) := by
  rw [alsHessianZ_def, alsTildeW_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext; simp [Matrix.kroneckerMap_apply, mul_left_comm]
/-- When $W$ has full column rank $k$, the Gram matrix $W^\top W$ is positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq_card [Fintype m] [Fintype k]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) : (Wᵀ * W).PosDef := by
  have hinj : Function.Injective W.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective W).mp hW
  simpa using Matrix.PosDef.conjTranspose_mul_self W hinj
/-- When $W$ has full column rank $k$, $2 W^\top W$ is positive definite. -/
theorem posDef_two_smul_transpose_mul_self_of_rank_eq_card [Fintype m] [Fintype k]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) : ((2 : ℝ) • (Wᵀ * W)).PosDef :=
  (posDef_transpose_mul_self_of_rank_eq_card hW).smul (by norm_num)
/-- Quadratic form positivity $x^\top (2 W^\top W) x > 0$ for $x \ne 0$ at full column rank. -/
theorem dotProduct_two_smul_transpose_mul_self_mulVec_pos [Fintype m] [Fintype k]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) {x : k → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (((2 : ℝ) • (Wᵀ * W)) *ᵥ x) := by
  simpa using (posDef_two_smul_transpose_mul_self_of_rank_eq_card hW).dotProduct_mulVec_pos hx
/-- When $W$ has full column rank $k$, the Hessian $\nabla^2 L(Z \mid W)$ is positive definite. -/
theorem posDef_alsHessianZ [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) : (alsHessianZ n W).PosDef := by
  rw [alsHessianZ_eq]; exact (posDef_two_smul_transpose_mul_self_of_rank_eq_card hW).one_kronecker
/-- Remark 2 full-rank form: when $k < m$ and $W$ has full rank $\min(m, k) = k$,
`alsHessianZ n W` is positive definite. -/
theorem posDef_alsHessianZ_of_lt [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    {W : Matrix m k ℝ} (hkm : Fintype.card k < Fintype.card m)
    (hW : W.rank = min (Fintype.card m) (Fintype.card k)) : (alsHessianZ n W).PosDef :=
  posDef_alsHessianZ (by omega)
/-- Footnote (line 304) remark: $\nabla^2 f > 0$ is sufficient but not necessary for strict
convexity, as $f(x) = x^6$ is strictly convex on $\mathbb{R}$ while $f''(0) = 0$. -/
theorem strictConvexOn_pow_six_and_second_deriv_zero :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 6) ∧
      deriv (deriv (fun x : ℝ ↦ x ^ 6)) 0 = 0 := by
  refine ⟨(by decide : Even 6).strictConvexOn_pow (by decide), ?_⟩
  have h1 : deriv (fun x : ℝ ↦ x ^ 6) = fun x : ℝ ↦ 6 * x ^ 5 := by
    ext x; simp
  rw [h1]
  simp
/-- Normal equations satisfied by `alsUpdateZ` when $W$ has full column rank. -/
theorem transpose_mul_self_mul_alsUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) :
    Wᵀ * W * alsUpdateZ A W = Wᵀ * A := by
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq_card hW).isUnit
  rw [alsUpdateZ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (Wᵀ * W) hunit, Matrix.one_mul]
/-- Vectorized OLS form $\mathrm{vec}(Z^\star) = (\widetilde{W}^\top \widetilde{W})^{-1}
\widetilde{W}^\top \mathrm{vec}(A)$ when $W$ has full column rank. -/
theorem vec_alsUpdateZ [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) :
    (alsUpdateZ A W).vec =
      ((alsTildeW n W)ᵀ * alsTildeW n W)⁻¹ *ᵥ ((alsTildeW n W)ᵀ *ᵥ A.vec) := by
  let M : Matrix (n × k) (n × k) ℝ := (alsTildeW n W)ᵀ * alsTildeW n W
  have hM : M = (1 : Matrix n n ℝ) ⊗ₖ (Wᵀ * W) := by
    dsimp [M]; rw [alsTildeW_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (hM ▸ (posDef_transpose_mul_self_of_rank_eq_card hW).one_kronecker).isUnit
  have hWtildeT : (alsTildeW n W)ᵀ = (1 : Matrix n n ℝ) ⊗ₖ Wᵀ := by
    rw [alsTildeW_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hnormal : M *ᵥ (alsUpdateZ A W).vec = (alsTildeW n W)ᵀ *ᵥ A.vec := by
    dsimp [M]; rw [← Matrix.mulVec_mulVec, hWtildeT, alsTildeW_def, ← Matrix.vec_mul_eq_mulVec,
      ← Matrix.vec_mul_eq_mulVec, ← Matrix.vec_mul_eq_mulVec, ← Matrix.mul_assoc,
      transpose_mul_self_mul_alsUpdateZ A hW]
  change (alsUpdateZ A W).vec = M⁻¹ *ᵥ ((alsTildeW n W)ᵀ *ᵥ A.vec)
  rw [← hnormal, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
/-- When $W$ has full column rank, `alsUpdateZ A W` is a stationary point of $Z \mapsto L(W, Z)$. -/
theorem alsGradZ_alsUpdateZ [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) :
    alsGradZ A W (alsUpdateZ A W) = 0 := by
  rw [alsGradZ_def, Matrix.mul_sub, ← Matrix.mul_assoc,
    transpose_mul_self_mul_alsUpdateZ A hW, sub_self, smul_zero]
/-- When $W$ has full column rank, `alsUpdateZ A W` is the unique root of $\nabla_Z L = 0$. -/
theorem alsGradZ_eq_zero_iff [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) (Z : Matrix k n ℝ) :
    alsGradZ A W Z = 0 ↔ Z = alsUpdateZ A W := by
  refine ⟨fun hgrad ↦ ?_, fun hZ ↦ hZ ▸ alsGradZ_alsUpdateZ A hW⟩
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq_card hW).isUnit
  have h0 : Wᵀ * (W * Z - A) = 0 := (smul_eq_zero.mp hgrad).resolve_left (by norm_num)
  have h1 : Wᵀ * W * Z = Wᵀ * A :=
    sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.mul_assoc] using h0)
  calc Z = 1 * Z := (Matrix.one_mul Z).symm
    _ = (Wᵀ * W)⁻¹ * (Wᵀ * W) * Z := by rw [Matrix.nonsing_inv_mul (Wᵀ * W) hunit]
    _ = (Wᵀ * W)⁻¹ * (Wᵀ * W * Z) := by rw [Matrix.mul_assoc]
    _ = alsUpdateZ A W := by rw [h1, alsUpdateZ_def, Matrix.mul_assoc]
/-- Quadratic excess $L(W, Z) - L(W, Z^\star) = \|W (Z - Z^\star)\|_F^2$ at full column rank. -/
theorem alsLoss_sub_alsUpdateZ [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) (Z : Matrix k n ℝ) :
    alsLoss A W Z - alsLoss A W (alsUpdateZ A W) = ‖W * (Z - alsUpdateZ A W)‖ ^ 2 := by
  have h := alsLoss_add_right A W (alsUpdateZ A W) (Z - alsUpdateZ A W)
  rw [add_sub_cancel, alsGradZ_alsUpdateZ A hW, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.trace_zero, add_zero] at h; linarith
/-- Global optimality of `alsUpdateZ A W` for the $Z$-subproblem when $W$ has full column rank. -/
theorem alsLoss_alsUpdateZ_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) (Z : Matrix k n ℝ) :
    alsLoss A W (alsUpdateZ A W) ≤ alsLoss A W Z := by
  have h := alsLoss_sub_alsUpdateZ A hW Z
  have hnonneg : 0 ≤ ‖W * (Z - alsUpdateZ A W)‖ ^ 2 := by positivity
  linarith
/-- Uniqueness of the global minimizer `alsUpdateZ A W` when $W$ has full column rank. -/
theorem alsLoss_eq_alsLoss_alsUpdateZ_iff [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) (Z : Matrix k n ℝ) :
    alsLoss A W Z = alsLoss A W (alsUpdateZ A W) ↔ Z = alsUpdateZ A W := by
  refine ⟨fun heq ↦ ?_, fun hZ ↦ by rw [hZ]⟩
  have hsq : ‖W * (Z - alsUpdateZ A W)‖ ^ 2 = 0 := by linarith [alsLoss_sub_alsUpdateZ A hW Z]
  have hmul : W * (Z - alsUpdateZ A W) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq_card hW).isUnit
  have hdiff : Z - alsUpdateZ A W = 0 := by
    calc Z - alsUpdateZ A W = 1 * (Z - alsUpdateZ A W) := (Matrix.one_mul _).symm
      _ = (Wᵀ * W)⁻¹ * (Wᵀ * W) * (Z - alsUpdateZ A W) := by
        rw [Matrix.nonsing_inv_mul (Wᵀ * W) hunit]
      _ = (Wᵀ * W)⁻¹ * Wᵀ * (W * (Z - alsUpdateZ A W)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul, Matrix.mul_zero]
  exact sub_eq_zero.mp hdiff

/-! ### Lemma 1: Rank of `Z` after updating -/
/-- Null-space identity $\mathcal{N}((W^\top W)^{-1} W^\top) = \mathcal{N}(W^\top)$. -/
theorem ker_mulVecLin_inv_transpose_mul_self_mul_transpose [Fintype m] [Fintype k] [DecidableEq k]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) :
    LinearMap.ker (((Wᵀ * W)⁻¹ * Wᵀ).mulVecLin) = LinearMap.ker Wᵀ.mulVecLin := by
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq_card hW).isUnit
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
  calc Wᵀ *ᵥ x = (1 : Matrix k k ℝ) *ᵥ (Wᵀ *ᵥ x) := (Matrix.one_mulVec _).symm
    _ = ((Wᵀ * W) * (Wᵀ * W)⁻¹) *ᵥ (Wᵀ *ᵥ x) := by rw [Matrix.mul_nonsing_inv (Wᵀ * W) hunit]
    _ = (Wᵀ * W) *ᵥ ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hx, Matrix.mulVec_zero]
/-- When $W$ has full column rank $k$, $(W^\top W)^{-1} W^\top$ has rank $k$. -/
theorem rank_inv_transpose_mul_self_mul_transpose [Fintype m] [Fintype k] [DecidableEq k]
    {W : Matrix m k ℝ} (hW : W.rank = Fintype.card k) :
    ((Wᵀ * W)⁻¹ * Wᵀ).rank = Fintype.card k := by
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_of_rank_eq_card hW).isUnit
  have hinv : IsUnit ((Wᵀ * W)⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hunit
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hinv, Matrix.rank_transpose, hW]
/-- Null-space identity $\mathcal{N}(A^\top T^\top) = \mathcal{N}(T^\top)$ at full row rank. -/
theorem ker_mulVecLin_transpose_mul_transpose [Fintype m] [Fintype n] [Fintype k]
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) (T : Matrix k m ℝ) :
    LinearMap.ker ((Aᵀ * Tᵀ).mulVecLin) = LinearMap.ker Tᵀ.mulVecLin := by
  have hAt : Aᵀ.rank = Fintype.card m := by rw [Matrix.rank_transpose, hA]
  have hinj : Function.Injective Aᵀ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Aᵀ).mp hAt
  ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  refine ⟨fun hx ↦ hinj (by rw [hx, Matrix.mulVec_zero]),
    fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
/-- When $A$ has rank $m$ and $W$ has rank $k$, `alsUpdateZ A W` has rank $k$. -/
theorem rank_alsUpdateZ_eq_of_full_rank [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {W : Matrix m k ℝ}
    (hA : A.rank = Fintype.card m) (hW : W.rank = Fintype.card k) :
    (alsUpdateZ A W).rank = Fintype.card k := by
  have hAt : Aᵀ.rank = Fintype.card m := by rw [Matrix.rank_transpose, hA]
  have hT : (((Wᵀ * W)⁻¹ * Wᵀ)ᵀ).rank = Fintype.card k := by
    rw [Matrix.rank_transpose, rank_inv_transpose_mul_self_mul_transpose hW]
  rw [← Matrix.rank_transpose, alsUpdateZ_def, Matrix.transpose_mul,
    Matrix.rank_mul_eq_right_of_rank_eq_card Aᵀ _ hAt, hT]
/-- Full-rank preservation for `alsUpdateZ A W` under $k < m \le n$. -/
theorem rank_alsUpdateZ_eq [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {W : Matrix m k ℝ}
    (hmn : Fintype.card m ≤ Fintype.card n) (hkm : Fintype.card k < Fintype.card m)
    (hA : A.rank = min (Fintype.card m) (Fintype.card n))
    (hW : W.rank = min (Fintype.card m) (Fintype.card k)) :
    (alsUpdateZ A W).rank = min (Fintype.card k) (Fintype.card n) ∧
      (alsUpdateZ A W).rank = Fintype.card k := by
  have hA' : A.rank = Fintype.card m := by omega
  have hW' : W.rank = Fintype.card k := by omega
  have hZ := rank_alsUpdateZ_eq_of_full_rank hA' hW'; exact ⟨by omega, hZ⟩

/-! ### ALS2: Given `Z`, Optimizing `W` -/
/-- Gradient $\nabla_W L(W \mid Z) = 2 (W Z - A) Z^\top \in \mathbb{R}^{m \times k}$. -/
def alsGradW [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) : Matrix m k ℝ :=
  (2 : ℝ) • ((W * Z - A) * Zᵀ)
theorem alsGradW_def [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsGradW A W Z = (2 : ℝ) • ((W * Z - A) * Zᵀ) := by rfl
@[simp, grind =] theorem alsGradW_apply [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) (i : m) (l : k) :
    alsGradW A W Z i l = 2 * ((W * Z - A) * Zᵀ) i l := by rfl
/-- Transpose duality $\nabla_W L(A, W, Z)^\top = \nabla_Z L(A^\top, Z^\top, W^\top)$. -/
theorem transpose_alsGradW [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    (alsGradW A W Z)ᵀ = alsGradZ Aᵀ Zᵀ Wᵀ := by
  rw [alsGradW_def, alsGradZ_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Taylor expansion $L(W + H, Z) = L(W, Z) + \mathrm{tr}(\nabla_W L^\top H) + \|H Z\|_F^2$. -/
theorem alsLoss_add_left [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (W H : Matrix m k ℝ) (Z : Matrix k n ℝ) :
    alsLoss A (W + H) Z = alsLoss A W Z + ((alsGradW A W Z)ᵀ * H).trace + ‖H * Z‖ ^ 2 := by
  rw [← alsLoss_transpose A (W + H) Z, Matrix.transpose_add]
  have h := alsLoss_add_right Aᵀ Zᵀ Wᵀ Hᵀ; rw [alsLoss_transpose] at h
  have htr : ((alsGradZ Aᵀ Zᵀ Wᵀ)ᵀ * Hᵀ).trace = ((alsGradW A W Z)ᵀ * H).trace := by
    rw [← transpose_alsGradW, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  have hnorm : ‖Zᵀ * Hᵀ‖ = ‖H * Z‖ := by rw [← Matrix.transpose_mul, frobenius_norm_transpose]
  rw [htr, hnorm] at h; exact h
/-- Candidate least-squares update $W = ((Z Z^\top)^{-1} Z A^\top)^\top$. -/
noncomputable def alsUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) : Matrix m k ℝ := ((Z * Zᵀ)⁻¹ * Z * Aᵀ)ᵀ
theorem alsUpdateW_def [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) : alsUpdateW A Z = ((Z * Zᵀ)⁻¹ * Z * Aᵀ)ᵀ := by rfl
@[simp] theorem transpose_alsUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) : (alsUpdateW A Z)ᵀ = (Z * Zᵀ)⁻¹ * Z * Aᵀ := by
  rw [alsUpdateW_def, Matrix.transpose_transpose]
/-- Transpose duality $(W^\star)^\top = \mathrm{alsUpdateZ}(A^\top, Z^\top)$. -/
theorem transpose_alsUpdateW_eq_alsUpdateZ [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) : (alsUpdateW A Z)ᵀ = alsUpdateZ Aᵀ Zᵀ := by
  rw [transpose_alsUpdateW, alsUpdateZ_def, Matrix.transpose_transpose]
/-- Explicit right-inverse expression $W^\star = A Z^\top (Z Z^\top)^{-1}$ for `alsUpdateW A Z`. -/
theorem alsUpdateW_eq_mul_inv [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (Z : Matrix k n ℝ) : alsUpdateW A Z = A * Zᵀ * (Z * Zᵀ)⁻¹ := by
  have hsymm : (Z * Zᵀ)ᵀ = Z * Zᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [alsUpdateW_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc]
/-- When $Z \in \mathbb{R}^{k \times n}$ has full row rank $k$, $Z Z^\top$ is positive definite. -/
theorem posDef_self_mul_transpose_of_rank_eq_card [Fintype n] [Fintype k]
    {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) : (Z * Zᵀ).PosDef := by
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  simpa using posDef_transpose_mul_self_of_rank_eq_card hZt
/-- When $Z$ has full row rank $k$, $2 Z Z^\top$ is positive definite. -/
theorem posDef_two_smul_self_mul_transpose_of_rank_eq_card [Fintype n] [Fintype k]
    {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) : ((2 : ℝ) • (Z * Zᵀ)).PosDef :=
  (posDef_self_mul_transpose_of_rank_eq_card hZ).smul (by norm_num)
/-- Block-diagonal Kronecker lift $\widetilde{Z} = I_m \otimes Z$ for the $W$-subproblem. -/
def alsTildeZ (m : Type*) [DecidableEq m] (Z : Matrix k n ℝ) : Matrix (m × k) (m × n) ℝ :=
  (1 : Matrix m m ℝ) ⊗ₖ Z
theorem alsTildeZ_def (m : Type*) [DecidableEq m] (Z : Matrix k n ℝ) :
    alsTildeZ m Z = (1 : Matrix m m ℝ) ⊗ₖ Z := by rfl
/-- Vectorized Hessian $\nabla^2 L(W \mid Z) = 2 \widetilde{Z} \widetilde{Z}^\top$. -/
def alsHessianW (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] (Z : Matrix k n ℝ) :
    Matrix (m × k) (m × k) ℝ := (2 : ℝ) • (alsTildeZ m Z * (alsTildeZ m Z)ᵀ)
theorem alsHessianW_def (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] (Z : Matrix k n ℝ) :
    alsHessianW m Z = (2 : ℝ) • (alsTildeZ m Z * (alsTildeZ m Z)ᵀ) := by rfl
/-- Kronecker factorization $\nabla^2 L(W \mid Z) = I_m \otimes (2 Z Z^\top)$. -/
theorem alsHessianW_eq (m : Type*) [Fintype m] [Fintype n] [DecidableEq m] (Z : Matrix k n ℝ) :
    alsHessianW m Z = (1 : Matrix m m ℝ) ⊗ₖ ((2 : ℝ) • (Z * Zᵀ)) := by
  rw [alsHessianW_def, alsTildeZ_def, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext; simp [Matrix.kroneckerMap_apply, mul_left_comm]
/-- When $Z$ has full row rank $k$, the Hessian $\nabla^2 L(W \mid Z)$ is positive definite. -/
theorem posDef_alsHessianW [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) : (alsHessianW m Z).PosDef := by
  rw [alsHessianW_eq]; exact (posDef_two_smul_self_mul_transpose_of_rank_eq_card hZ).one_kronecker
/-- Dual Remark 2 full-rank form: when $k < n$ and $Z$ has full rank $\min(k, n) = k$,
`alsHessianW m Z` is positive definite. -/
theorem posDef_alsHessianW_of_lt [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    {Z : Matrix k n ℝ} (hkn : Fintype.card k < Fintype.card n)
    (hZ : Z.rank = min (Fintype.card k) (Fintype.card n)) : (alsHessianW m Z).PosDef :=
  posDef_alsHessianW (by omega)
/-- When $Z$ has full row rank, `alsUpdateW A Z` is a stationary point of $W \mapsto L(W, Z)$. -/
theorem alsGradW_alsUpdateW [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) :
    alsGradW A (alsUpdateW A Z) Z = 0 := by
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  rw [← Matrix.transpose_eq_zero, transpose_alsGradW, transpose_alsUpdateW_eq_alsUpdateZ]
  exact alsGradZ_alsUpdateZ Aᵀ hZt
/-- When $Z$ has full row rank, `alsUpdateW A Z` is the unique root of $\nabla_W L = 0$. -/
theorem alsGradW_eq_zero_iff [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) (W : Matrix m k ℝ) :
    alsGradW A W Z = 0 ↔ W = alsUpdateW A Z := by
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  rw [← Matrix.transpose_eq_zero, transpose_alsGradW, alsGradZ_eq_zero_iff Aᵀ hZt Wᵀ,
    ← transpose_alsUpdateW_eq_alsUpdateZ, Matrix.transpose_inj]
/-- Quadratic excess $L(W, Z) - L(W^\star, Z) = \|(W - W^\star) Z\|_F^2$ at full row rank. -/
theorem alsLoss_sub_alsUpdateW [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) (W : Matrix m k ℝ) :
    alsLoss A W Z - alsLoss A (alsUpdateW A Z) Z = ‖(W - alsUpdateW A Z) * Z‖ ^ 2 := by
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  rw [← alsLoss_transpose A W Z, ← alsLoss_transpose A (alsUpdateW A Z) Z,
    transpose_alsUpdateW_eq_alsUpdateZ, alsLoss_sub_alsUpdateZ Aᵀ hZt Wᵀ,
    ← transpose_alsUpdateW_eq_alsUpdateZ]
  have hnorm : ‖Zᵀ * (Wᵀ - (alsUpdateW A Z)ᵀ)‖ = ‖(W - alsUpdateW A Z) * Z‖ := by
    rw [← Matrix.transpose_sub, ← Matrix.transpose_mul, frobenius_norm_transpose]
  rw [hnorm]
/-- Global optimality of `alsUpdateW A Z` for the $W$-subproblem when $Z$ has full row rank. -/
theorem alsLoss_alsUpdateW_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) (W : Matrix m k ℝ) :
    alsLoss A (alsUpdateW A Z) Z ≤ alsLoss A W Z := by
  have h := alsLoss_sub_alsUpdateW A hZ W
  have hnonneg : 0 ≤ ‖(W - alsUpdateW A Z) * Z‖ ^ 2 := by positivity
  linarith
/-- Uniqueness of the global minimizer `alsUpdateW A Z` when $Z$ has full row rank. -/
theorem alsLoss_eq_alsLoss_alsUpdateW_iff [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {Z : Matrix k n ℝ} (hZ : Z.rank = Fintype.card k) (W : Matrix m k ℝ) :
    alsLoss A W Z = alsLoss A (alsUpdateW A Z) Z ↔ W = alsUpdateW A Z := by
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  rw [← alsLoss_transpose A W Z, ← alsLoss_transpose A (alsUpdateW A Z) Z,
    transpose_alsUpdateW_eq_alsUpdateZ, alsLoss_eq_alsLoss_alsUpdateZ_iff Aᵀ hZt Wᵀ,
    ← transpose_alsUpdateW_eq_alsUpdateZ, Matrix.transpose_inj]

/-! ### Lemma 2 and Algorithm 1: Rank of `W` after updating and full ALS step -/
/-- When $A$ has rank $n$ and $Z$ has rank $k$, `alsUpdateW A Z` and its transpose have rank $k$. -/
theorem rank_alsUpdateW_eq_of_full_rank [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {Z : Matrix k n ℝ}
    (hA : A.rank = Fintype.card n) (hZ : Z.rank = Fintype.card k) :
    ((alsUpdateW A Z)ᵀ).rank = Fintype.card k ∧ (alsUpdateW A Z).rank = Fintype.card k := by
  have hAt : Aᵀ.rank = Fintype.card n := by rw [Matrix.rank_transpose, hA]
  have hZt : Zᵀ.rank = Fintype.card k := by rw [Matrix.rank_transpose, hZ]
  have h1 : ((alsUpdateW A Z)ᵀ).rank = Fintype.card k := by
    rw [transpose_alsUpdateW_eq_alsUpdateZ]; exact rank_alsUpdateZ_eq_of_full_rank hAt hZt
  refine ⟨h1, ?_⟩; rwa [Matrix.rank_transpose] at h1
/-- Full-rank preservation for `alsUpdateW A Z` under $k < n \le m$. -/
theorem rank_alsUpdateW_eq [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {Z : Matrix k n ℝ}
    (hnm : Fintype.card n ≤ Fintype.card m) (hkn : Fintype.card k < Fintype.card n)
    (hA : A.rank = min (Fintype.card m) (Fintype.card n))
    (hZ : Z.rank = min (Fintype.card k) (Fintype.card n)) :
    (alsUpdateW A Z).rank = min (Fintype.card m) (Fintype.card k) ∧
      (alsUpdateW A Z).rank = Fintype.card k := by
  have hA' : A.rank = Fintype.card n := by omega
  have hZ' : Z.rank = Fintype.card k := by omega
  have hW := (rank_alsUpdateW_eq_of_full_rank hA' hZ').2; exact ⟨by omega, hW⟩
/-- One full iteration of unregularized Alternating Least Squares on a square matrix $A$. -/
noncomputable def alsStep [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℝ) (WZ : Matrix m k ℝ × Matrix k m ℝ) : Matrix m k ℝ × Matrix k m ℝ :=
  let Z' := alsUpdateZ A WZ.1; (alsUpdateW A Z', Z')
theorem alsStep_def [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℝ) (WZ : Matrix m k ℝ × Matrix k m ℝ) :
    alsStep A WZ = (alsUpdateW A (alsUpdateZ A WZ.1), alsUpdateZ A WZ.1) := by rfl
/-- An unregularized ALS step preserves rank $k$ of both factors when $A$ and $W$ have full rank. -/
theorem rank_alsStep [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) :
    (alsStep A WZ).1.rank = Fintype.card k ∧ (alsStep A WZ).2.rank = Fintype.card k := by
  have hZ' : (alsUpdateZ A WZ.1).rank = Fintype.card k := rank_alsUpdateZ_eq_of_full_rank hA hW
  have hW' : (alsUpdateW A (alsUpdateZ A WZ.1)).rank = Fintype.card k :=
    (rank_alsUpdateW_eq_of_full_rank hA hZ').2
  exact ⟨hW', hZ'⟩
/-- Each unregularized ALS iteration monotonically decreases the reconstruction loss $L(W, Z)$. -/
theorem alsLoss_alsStep_le [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) :
    alsLoss A (alsStep A WZ).1 (alsStep A WZ).2 ≤ alsLoss A WZ.1 WZ.2 := by
  have hZ' : (alsUpdateZ A WZ.1).rank = Fintype.card k := rank_alsUpdateZ_eq_of_full_rank hA hW
  calc alsLoss A (alsUpdateW A (alsUpdateZ A WZ.1)) (alsUpdateZ A WZ.1)
      ≤ alsLoss A WZ.1 (alsUpdateZ A WZ.1) := alsLoss_alsUpdateW_le A hZ' WZ.1
    _ ≤ alsLoss A WZ.1 WZ.2 := alsLoss_alsUpdateZ_le A hW WZ.2
/-- Full column rank $k$ of the $W$-factor is preserved along all iterations of `alsStep`. -/
theorem rank_fst_iterate_alsStep [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) (t : ℕ) :
    ((alsStep A)^[t] WZ).1.rank = Fintype.card k := by
  induction t with
  | zero => exact hW
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (rank_alsStep hA ih).1
/-- For every positive step `t + 1`, both factors produced by `alsStep` have full rank $k$. -/
theorem rank_iterate_alsStep_succ [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) (t : ℕ) :
    ((alsStep A)^[t + 1] WZ).1.rank = Fintype.card k ∧
      ((alsStep A)^[t + 1] WZ).2.rank = Fintype.card k := by
  rw [Function.iterate_succ_apply']
  exact rank_alsStep hA (rank_fst_iterate_alsStep hA hW t)
/-- Under full rank of $A$ and initial $W_0$, the ALS loss along iterations of `alsStep` is
antitone (monotonically nonincreasing). -/
theorem alsLoss_iterate_alsStep_antitone [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) :
    Antitone fun t : ℕ ↦ alsLoss A ((alsStep A)^[t] WZ).1 ((alsStep A)^[t] WZ).2 :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact alsLoss_alsStep_le hA (rank_fst_iterate_alsStep hA hW t)
/-- Under full rank of $A$ and initial $W_0$, the ALS objective sequence converges to a limit. -/
theorem tendsto_alsLoss_iterate_alsStep [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {WZ : Matrix m k ℝ × Matrix k m ℝ}
    (hA : A.rank = Fintype.card m) (hW : WZ.1.rank = Fintype.card k) :
    ∃ L_inf : ℝ, Filter.Tendsto
      (fun t : ℕ ↦ alsLoss A ((alsStep A)^[t] WZ).1 ((alsStep A)^[t] WZ).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, tendsto_atTop_ciInf (alsLoss_iterate_alsStep_antitone hA hW) ⟨0, ?_⟩⟩
  intro y ⟨t, ht⟩
  subst ht
  exact alsLoss_nonneg _ _ _
/-- Counterexample refuting Remark 1 ("convergence to a local minimum is assured"): even when all
Algorithm 1 hypotheses hold ($2 < 3 = m = n$, full-rank $A$, full-rank $W_0, Z_0$), `(W₀, Z₀)` can
be a fixed point of `alsStep A` (so the iterates converge to `(W₀, Z₀)`) that is a strict saddle
point rather than a local minimum of `(W, Z) ↦ alsLoss A W Z`. -/
theorem exists_alsStep_fixedPoint_not_localMin :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ)
      (Z₀ : Matrix (Fin 2) (Fin 3) ℝ),
      A.rank = 3 ∧ W₀.rank = 2 ∧ Z₀.rank = 2 ∧
      alsStep A (W₀, Z₀) = (W₀, Z₀) ∧
      (∀ t : ℕ, (alsStep A)^[t] (W₀, Z₀) = (W₀, Z₀)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ (W : Matrix (Fin 3) (Fin 2) ℝ) (Z : Matrix (Fin 2) (Fin 3) ℝ),
        ‖W - W₀‖ < δ ∧ ‖Z - Z₀‖ < δ ∧ alsLoss A W Z < alsLoss A W₀ Z₀) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 1, 1]
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10⁻¹, 1, 1]
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  let Z₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1]]
  have hAAinv : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hA : A.rank = 3 := by
    refine le_antisymm (by simpa using A.rank_le_card_height) ?_
    calc (3 : ℕ) = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := by simp
      _ = (A * Ainv).rank := by rw [hAAinv]
      _ ≤ A.rank := Matrix.rank_mul_le_left A Ainv
  have hWgram : W₀ᵀ * W₀ = 1 := by
    ext l₁ l₂; fin_cases l₁ <;> fin_cases l₂ <;> simp [W₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hW₀ : W₀.rank = 2 := by
    refine le_antisymm (by simpa using W₀.rank_le_card_width) ?_
    simpa [Fintype.card_fin] using ((Matrix.rank_eq_card_iff_mulVec_injective W₀).mpr fun x y hxy ↦
      by simpa [Matrix.mulVec_mulVec, hWgram] using congrArg W₀ᵀ.mulVec hxy).ge
  have hZtW : Z₀ᵀ = W₀ := by ext i l; fin_cases i <;> fin_cases l <;> rfl
  have hZ₀ : Z₀.rank = 2 := by rw [← Matrix.rank_transpose, hZtW, hW₀]
  have hZup : alsUpdateZ A W₀ = Z₀ := by
    ext l j
    rw [alsUpdateZ_def, hWgram, inv_one, Matrix.one_mul]
    fin_cases l <;> fin_cases j <;> simp [W₀, A, Z₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hWup : alsUpdateW A Z₀ = W₀ := by
    have hZgram : Z₀ * Z₀ᵀ = 1 := by
      ext l₁ l₂; fin_cases l₁ <;> fin_cases l₂ <;> simp [Z₀, Matrix.mul_apply, Fin.sum_univ_three]
    ext i l
    rw [alsUpdateW_eq_mul_inv, hZgram, inv_one, Matrix.mul_one]
    fin_cases i <;> fin_cases l <;> simp [W₀, A, Z₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hfix : alsStep A (W₀, Z₀) = (W₀, Z₀) := by rw [alsStep_def, hZup, hWup]
  refine ⟨A, W₀, Z₀, hA, hW₀, hZ₀, hfix, fun t ↦ Function.iterate_fixed hfix t, fun δ hδ ↦ ?_⟩
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  let EW : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![ε, 0], ![0, 0], ![0, 0]]
  let EZ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![ε, 0, 0], ![0, 0, 0]]
  let W := W₀ + EW
  let Z := Z₀ + EZ
  have hNW : ‖W - W₀‖ = ε := by
    have hsq : ‖W - W₀‖ ^ 2 = ε ^ 2 := by
      rw [add_sub_cancel_left, frobenius_norm_sq_eq]
      simp [EW, Fin.sum_univ_three, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) hε_pos.le).mp hsq
  have hNZ : ‖Z - Z₀‖ = ε := by
    have hsq : ‖Z - Z₀‖ ^ 2 = ε ^ 2 := by
      rw [add_sub_cancel_left, frobenius_norm_sq_eq]
      simp [EZ, Fin.sum_univ_three, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) hε_pos.le).mp hsq
  have hL0 : alsLoss A W₀ Z₀ = 100 := by
    rw [alsLoss_eq_sum_sub_sq]
    simp [W₀, Z₀, A, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  have hLε : alsLoss A W Z = (ε ^ 2 - 10) ^ 2 + 2 * ε ^ 2 := by
    rw [alsLoss_eq_sum_sub_sq]
    simp [W, Z, W₀, Z₀, EW, EZ, A, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  refine ⟨W, Z, hNW ▸ hε_lt_δ, hNZ ▸ hε_lt_δ, ?_⟩
  rw [hL0, hLε]
  have hprod : ε ^ 2 * (ε ^ 2 - 18) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) (by nlinarith)
  linarith

/-! ### Intended-domain non-vacuity witnesses -/
/-- Non-degenerate witness on $m = n = \mathrm{Fin}\,3$ and $k = \mathrm{Fin}\,2$ ($k < m = n$)
realizing full rank preservation, positive-definite Hessian, and strict single-step loss descent. -/
theorem exists_als_intended_domain_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ),
      let Z₀ : Matrix (Fin 2) (Fin 3) ℝ := 0
      A.rank = 3 ∧ W₀.rank = 2 ∧ (alsHessianZ (Fin 3) W₀).PosDef ∧
      (alsStep A (W₀, Z₀)).1.rank = 2 ∧ (alsStep A (W₀, Z₀)).2.rank = 2 ∧
      alsLoss A (alsStep A (W₀, Z₀)).1 (alsStep A (W₀, Z₀)).2 < alsLoss A W₀ Z₀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i l ↦ if i.val = l.val then 1 else 0
  let Z₀ : Matrix (Fin 2) (Fin 3) ℝ := 0
  have hA : A.rank = Fintype.card (Fin 3) := Matrix.rank_one
  have hgram : W₀ᵀ * W₀ = 1 := by
    ext l₁ l₂; fin_cases l₁ <;> fin_cases l₂ <;> simp [W₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hW₀ : W₀.rank = Fintype.card (Fin 2) := by
    refine (Matrix.rank_eq_card_iff_mulVec_injective W₀).mpr fun x y hxy ↦ ?_
    simpa [Matrix.mulVec_mulVec, hgram] using congrArg W₀ᵀ.mulVec hxy
  have hstep := rank_alsStep (WZ := (W₀, Z₀)) hA hW₀
  have hZ_ne : Z₀ ≠ alsUpdateZ A W₀ := fun heq ↦ by
    have hr : (0 : ℕ) = (alsStep A (W₀, Z₀)).2.rank := by
      simpa [Z₀, alsStep_def] using congrArg Matrix.rank heq
    exact absurd (hr.trans hstep.2) (by decide)
  have hltZ : alsLoss A W₀ (alsUpdateZ A W₀) < alsLoss A W₀ Z₀ :=
    lt_of_le_of_ne (alsLoss_alsUpdateZ_le A hW₀ Z₀)
      (Ne.symm ((alsLoss_eq_alsLoss_alsUpdateZ_iff A hW₀ Z₀).not.mpr hZ_ne))
  have hleW : alsLoss A (alsStep A (W₀, Z₀)).1 (alsStep A (W₀, Z₀)).2 ≤
      alsLoss A W₀ (alsUpdateZ A W₀) := alsLoss_alsUpdateW_le A hstep.2 W₀
  exact ⟨A, W₀, hA, hW₀, posDef_alsHessianZ hW₀, hstep.1, hstep.2, hleW.trans_lt hltZ⟩

end Papers.arxiv_2408_05883
