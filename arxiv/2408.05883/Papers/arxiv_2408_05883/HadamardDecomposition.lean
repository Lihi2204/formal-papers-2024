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
# Low-Rank Hadamard Decomposition

This module formalizes the introductory analysis and Algorithm 4 of Section 4 ("Low-Rank Hadamard
Decomposition") of Jun Lu, *Low-Rank Approximation,
Adaptation, and Other Tales* (`arXiv:2408.05883v1`), under standard Lean axioms. Rank-one updates
and missing-entry gradients (Sections 4.1–4.2, Algorithm 5) live in
`Papers.arxiv_2408_05883.HadamardMaskedDecomposition`. Given $A \in \mathbb{R}^{m \times n}$
and inner rank parameter $k$, low-rank Hadamard decomposition seeks factor pairs
$(C_1, D_1), (C_2, D_2) \in \mathbb{R}^{m \times k} \times \mathbb{R}^{k \times n}$ minimizing
$L(C_1, D_1, C_2, D_2) = \|(C_1 D_1) \odot (C_2 D_2) - A\|_F^2$ on the canonical Frobenius norm.

## Main declarations

* `Papers.arxiv_2408_05883.kronecker_ones_hadamard_ones_kronecker`,
  `Papers.arxiv_2408_05883.rank_kronecker_ones_le`,
  `Papers.arxiv_2408_05883.rank_kronecker_ones_eq`,
  `Papers.arxiv_2408_05883.rank_hadamard_kronecker_ones_eq`,
  `Papers.arxiv_2408_05883.hadamard_factor_vars_lt_entries`,
  `Papers.arxiv_2408_05883.hadamardDecompParamCount`,
  `Papers.arxiv_2408_05883.hadamard_two_factor_var_count_eq`,
  `Papers.arxiv_2408_05883.hadamard_factor_vars_lt_entries_iff`,
  `Papers.arxiv_2408_05883.hadamard_two_factor_vars_not_lt_at_three_four`,
  `Papers.arxiv_2408_05883.exists_hadamard_decomp_with_single_nonzero_per_row_and_col`,
  `Papers.arxiv_2408_05883.exists_not_hadamard_decomp_of_rank_gt_sq`,
  `Papers.arxiv_2408_05883.exists_rank_le_sq_not_hadamard_decomp`:
  achievability of rank $d^2$ from two rank-$d$ Hadamard factors
  $(I_d \otimes \mathbf{1}_d) \odot (\mathbf{1}_d \otimes I_d) = I_{d^2}$, exact single-factor
  vs. two-factor variable count ($4 d^3 < d^4 \iff d > 4$), counterexample to the Section 4
  single-nonzero-entry claim, and non-factorizability of matrices with rank $> k^2$ as well as
  explicit rank-$(k^2 - k + 2) \le k^2$ matrices into two rank-$k$ Hadamard factors.
* `Papers.arxiv_2408_05883.hadamardResidual`, `Papers.arxiv_2408_05883.hadamardDecompLoss`,
  `Papers.arxiv_2408_05883.hadamardAuxLoss`, `Papers.arxiv_2408_05883.hadamardAuxGrad`,
  `Papers.arxiv_2408_05883.hadamardAuxLoss_eq_trace`,
  `Papers.arxiv_2408_05883.hadamardAuxLoss_add`: residual
  $\Delta = (C_1 D_1) \odot (C_2 D_2) - A$, reconstruction loss, and the three-term trace
  decomposition and exact second-order perturbation identity for the auxiliary objective
  $f(X) = \|(X B) \odot C - D\|_F^2$.
* `Papers.arxiv_2408_05883.hadamardGradC₁`, `Papers.arxiv_2408_05883.hadamardGradD₁`,
  `Papers.arxiv_2408_05883.hadamardGradC₂`, `Papers.arxiv_2408_05883.hadamardGradD₂`,
  `Papers.arxiv_2408_05883.hadamardDecompLoss_add_C₁`,
  `Papers.arxiv_2408_05883.hadamardDecompLoss_add_D₁`,
  `Papers.arxiv_2408_05883.hadamardDecompLoss_add_C₂`,
  `Papers.arxiv_2408_05883.hadamardDecompLoss_add_D₂`,
  `Papers.arxiv_2408_05883.transpose_hadamardResidual_transpose_mul_C₁`,
  `Papers.arxiv_2408_05883.hadamardGDStep`,
  `Papers.arxiv_2408_05883.exists_hadamardGDStep_strict_descent`,
  `Papers.arxiv_2408_05883.exists_hadamardGDStep_strict_descent_witness`,
  `Papers.arxiv_2408_05883.exists_hadamardGradC₁_untransposed_ne`: factor gradients, exact
  second-order perturbation expansions, transposed formula equivalence, Algorithm 4 alternating
  gradient descent with strict descent and non-vacuity witness, and a $2 \times 2$ counterexample
  refuting the untransposed display formula.

## Source correspondence

Corresponds to Section 4 (`\label{section:low_rank_hadamard}`, lines 1006–1098) of
`low_adaptation_approx.tex`:
* Non-factorizability, parameter-count comparison, and rank-$n^2$ achievability (lines 1009–1017):
  `kronecker_ones_hadamard_ones_kronecker`, `rank_kronecker_ones_le`, `rank_kronecker_ones_eq`,
  `rank_hadamard_kronecker_ones_eq`, `hadamard_factor_vars_lt_entries`,
  `hadamardDecompParamCount`, `hadamard_two_factor_var_count_eq`,
  `hadamard_factor_vars_lt_entries_iff`, `hadamard_two_factor_vars_not_lt_at_three_four`,
  `exists_hadamard_decomp_with_single_nonzero_per_row_and_col`,
  `exists_not_hadamard_decomp_of_rank_gt_sq`, `exists_rank_le_sq_not_hadamard_decomp`.
* Objective, auxiliary gradient proof, and Algorithm 4 (`\label{alg:ad_hadamad_svd}`,
  lines 1024–1098): `hadamardResidual`, `hadamardDecompLoss`, `hadamardAuxLoss`,
  `hadamardAuxLoss_eq_trace`, `hadamardAuxGrad`, `hadamardAuxGrad_eq_sub`, `hadamardAuxLoss_add`,
  `hadamardGradC₁`, `hadamardGradD₁`, `hadamardGradC₂`, `hadamardGradD₂`,
  `hadamardDecompLoss_add_C₁`, `hadamardDecompLoss_add_D₁`, `hadamardDecompLoss_add_C₂`,
  `hadamardDecompLoss_add_D₂`, `transpose_hadamardResidual_transpose_mul_C₁`,
  `transpose_hadamardResidual_transpose_mul_C₂`, `hadamardGDStep`,
  `hadamardDecompLoss_sub_smul_hadamardGradC₁_lt`, `exists_hadamardGDStep_strict_descent`,
  `exists_hadamardGDStep_strict_descent_witness`, `exists_hadamardGradC₁_untransposed_ne`.

## Formalization notes

* Line 1013 counts only $(n^2 n + n n^2) = 2n^3$ variables for one factor pair and compares $2n^3$
  against $n^4$ to obtain $n > 2$, whereas two rank-$n$ Hadamard factors carry $4n^3$ variables
  ($4n^3 < n^4 \iff n > 4$).
* Line 1015 states that any matrix having a row or column with all but one entry equal to $0$
  cannot be factored as a Hadamard product of two lower-rank matrices, whereas
  `exists_hadamard_decomp_with_single_nonzero_per_row_and_col` shows $I_{d^2}$ ($d \ge 2$) admits
  exact rank-$d$ Hadamard factors.
* Display line 1038 and Algorithm 4 lines 1090 and 1092 write the right-hand factor of
  $\nabla L(C_1)$ and $\nabla L(C_2)$ as $D_1$ and $D_2$ without transposition, whereas the proof
  on lines 1055, 1062, and 1066 derives $D_1^\top$ and $D_2^\top$. Theorem
  `exists_hadamardGradC₁_untransposed_ne` exhibits non-symmetric $2 \times 2$ real matrices where
  the untransposed expression disagrees with `hadamardGradC₁` and fails the perturbation identity.
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius

variable {m n k : Type*}

/-! ### Private Frobenius and Euclidean norm squared helpers -/
private theorem frobenius_norm_sq_eq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
private theorem trace_transpose_mul_eq_sum [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
private theorem frobenius_norm_sq_eq_trace_transpose_mul [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq, trace_transpose_mul_eq_sum]; simp [sq]
private theorem frobenius_norm_add_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E + D‖ ^ 2 = ‖E‖ ^ 2 + 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_trace_transpose_mul]
  have htr : (Dᵀ * E).trace = (Eᵀ * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]; ring
private theorem frobenius_norm_sub_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E - D‖ ^ 2 = ‖E‖ ^ 2 - 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  rw [sub_eq_add_neg, frobenius_norm_add_sq, Matrix.mul_neg, Matrix.trace_neg, norm_neg]; ring
private theorem trace_transpose_hadamard_mul [Fintype m] [Fintype n] (X Y Z : Matrix m n ℝ) :
    ((X ⊙ Y)ᵀ * Z).trace = (Xᵀ * (Z ⊙ Y)).trace := by
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.hadamard_apply]; ring
private theorem toLp_norm_sq_eq [Fintype m] (v : m → ℝ) : ‖toLp 2 v‖ ^ 2 = ∑ i : m, (v i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (toLp 2 v)
private theorem frobenius_norm_hadamard_sq_le [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    ‖X ⊙ Y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Y i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (Y i' j'))
      (Finset.mem_univ i))
private theorem frobenius_norm_mul_sq_le [Fintype m] [Fintype k] [Fintype n]
    (X : Matrix m k ℝ) (Y : Matrix k n ℝ) : ‖X * Y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq]
  have hY : (∑ r : k, ∑ j : n, Y r j ^ 2) = ∑ j : n, ∑ r : k, Y r j ^ 2 := Finset.sum_comm
  rw [hY, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [Matrix.mul_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ X i r) (fun r ↦ Y r j)
private theorem frobenius_norm_sub_smul_sq_le [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) {η : ℝ} (hη₁ : η ≤ 1) (hη₀ : 0 ≤ η) :
    ‖X - η • Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
  have h0 : 0 ≤ ‖X + η • Y‖ ^ 2 := sq_nonneg _
  have hadd := frobenius_norm_add_sq X (η • Y)
  have hsub := frobenius_norm_sub_sq X (η • Y)
  have hsmul : ‖η • Y‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  linarith

/-! ### Hadamard rank-$n^2$ achievability and parameter-count comparison -/
private theorem rank_ones_le_one (d : ℕ) : (Matrix.of fun _ _ : Fin d ↦ (1 : ℝ)).rank ≤ 1 := by
  let L : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let R : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ _ ↦ 1
  have hmul : (Matrix.of fun _ _ : Fin d ↦ (1 : ℝ)) = L * R := by
    ext i j; simp [L, R, Matrix.mul_apply]
  rw [hmul]; exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)
private theorem rank_ones_eq_one {d : ℕ} (hd : 0 < d) :
    (Matrix.of fun _ _ : Fin d ↦ (1 : ℝ)).rank = 1 := by
  refine le_antisymm (rank_ones_le_one d) ?_
  let i₀ : Fin d := ⟨0, hd⟩
  let J : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun _ _ ↦ 1
  have hsub : J.submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀) = 1 := by
    ext a b; fin_cases a; fin_cases b; rfl
  calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp
    _ = (J.submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀)).rank := by rw [hsub]
    _ ≤ J.rank := Matrix.rank_submatrix_le J _ _

/-- The Hadamard product $(I_d \otimes \mathbf{1}_d) \odot (\mathbf{1}_d \otimes I_d)$ equals the
identity matrix $I_{d \times d}$. -/
theorem kronecker_ones_hadamard_ones_kronecker (d : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ))) ⊙
      (Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.hadamard_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_one, one_mul]
  split_ifs <;> simp_all
/-- Both Kronecker factors $I_d \otimes \mathbf{1}_d$ and $\mathbf{1}_d \otimes I_d$ have rank at
most $d$. -/
theorem rank_kronecker_ones_le (d : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ))).rank ≤ d ∧
      (Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).rank ≤ d := by
  have hJ := rank_ones_le_one d
  rw [rank_kronecker_eq, rank_kronecker_eq, Matrix.rank_one, Fintype.card_fin]
  exact ⟨by nlinarith, by nlinarith⟩
/-- For $d > 0$, both Kronecker factors $I_d \otimes \mathbf{1}_d$ and $\mathbf{1}_d \otimes I_d$
have rank $d$. -/
theorem rank_kronecker_ones_eq {d : ℕ} (hd : 0 < d) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ))).rank = d ∧
      (Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).rank = d := by
  rw [rank_kronecker_eq, rank_kronecker_eq, Matrix.rank_one, Fintype.card_fin,
    rank_ones_eq_one hd, mul_one, one_mul]; exact ⟨rfl, rfl⟩
/-- The Hadamard product $(I_d \otimes \mathbf{1}_d) \odot (\mathbf{1}_d \otimes I_d)$ has rank
$d^2 = d \cdot d$. -/
theorem rank_hadamard_kronecker_ones_eq (d : ℕ) :
    (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ))) ⊙
      (Matrix.of (fun _ _ : Fin d ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).rank =
      d * d := by
  rw [kronecker_ones_hadamard_ones_kronecker, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin]
/-- For $d > 2$, a single rank-$d$ factor $(C_1, D_1) \in \mathbb{R}^{d^2 \times d} \times
\mathbb{R}^{d \times d^2}$ has $2 d^3 < d^4$ scalar variables (two factors have $4 d^3$
variables; see `hadamard_two_factor_var_count_eq`). -/
theorem hadamard_factor_vars_lt_entries {d : ℕ} (hd : 2 < d) : 2 * d ^ 3 < d ^ 4 := by
  have h1 : 0 < d ^ 3 := by positivity
  nlinarith

/-- Total number of scalar variables $(m k + k n) + (m k + k n)$ in the two rank-$k$ Hadamard
factor pairs $(C_1, D_1)$ and $(C_2, D_2)$ for an $m \times n$ matrix. -/
def hadamardDecompParamCount (m n k : ℕ) : ℕ :=
  (m * k + k * n) + (m * k + k * n)

theorem hadamardDecompParamCount_def (m n k : ℕ) :
    hadamardDecompParamCount m n k = (m * k + k * n) + (m * k + k * n) := by rfl

@[simp, grind =]
theorem hadamardDecompParamCount_apply (m n k : ℕ) :
    hadamardDecompParamCount m n k = 2 * (m + n) * k := by
  rw [hadamardDecompParamCount_def]; ring

/-- Section 4 parameter-count correction (`L1013`): for two rank-$d$ Hadamard factors in
$\mathbb{R}^{d^2 \times d^2}$, the four factor matrices $(C_1, D_1, C_2, D_2)$ have $4 d^3$
total scalar variables (twice the single-factor figure $2 d^3$ stated on line 1013). -/
theorem hadamard_two_factor_var_count_eq (d : ℕ) :
    hadamardDecompParamCount (d ^ 2) (d ^ 2) d = 4 * d ^ 3 := by
  rw [hadamardDecompParamCount_apply]; ring

/-- The two-factor parameter count $4 d^3$ is strictly less than the $d^4$ matrix entries if and
only if $d > 4$ (rather than $d > 2$). -/
theorem hadamard_factor_vars_lt_entries_iff (d : ℕ) :
    hadamardDecompParamCount (d ^ 2) (d ^ 2) d < d ^ 4 ↔ 4 < d := by
  rw [hadamard_two_factor_var_count_eq]
  constructor
  · intro h
    by_contra hd
    have hle : d ≤ 4 := Nat.le_of_not_lt hd
    have hpow : d ^ 4 ≤ 4 * d ^ 3 := by
      calc d ^ 4 = d * d ^ 3 := by ring
        _ ≤ 4 * d ^ 3 := Nat.mul_le_mul_right _ hle
    omega
  · intro hd
    have hpos : 0 < d ^ 3 := Nat.pow_pos (by omega)
    calc 4 * d ^ 3 < d * d ^ 3 := Nat.mul_lt_mul_of_pos_right hd hpos
      _ = d ^ 4 := by ring

/-- Concrete failures of the $2 d^3$ / $d > 2$ threshold at $d = 3$ ($108 \ge 81$) and $d = 4$
($256 \ge 256$): two rank-$d$ Hadamard factors have at least as many variables as matrix entries. -/
theorem hadamard_two_factor_vars_not_lt_at_three_four :
    hadamardDecompParamCount (3 ^ 2) (3 ^ 2) 3 = 108 ∧
      3 ^ 4 ≤ hadamardDecompParamCount (3 ^ 2) (3 ^ 2) 3 ∧
      hadamardDecompParamCount (4 ^ 2) (4 ^ 2) 4 = 256 ∧
      4 ^ 4 ≤ hadamardDecompParamCount (4 ^ 2) (4 ^ 2) 4 := by
  decide

/-- Counterexample to the sweeping claim (Section 4, line 1015) that any matrix having a row or
column with all but one entry equal to $0$ cannot be represented as the Hadamard product of two
lower-rank factors: for every $d \ge 2$, the full-rank identity matrix $I_{d^2}$ has a unique
nonzero entry in every row and every column, yet decomposes exactly as $(C_1 D_1) \odot (C_2 D_2)$
with both factors of strictly lower rank $d < d^2$. -/
theorem exists_hadamard_decomp_with_single_nonzero_per_row_and_col {d : ℕ} (hd : 2 ≤ d) :
    ∃ (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
      (C₁ C₂ : Matrix (Fin d × Fin d) (Fin d) ℝ)
      (D₁ D₂ : Matrix (Fin d) (Fin d × Fin d) ℝ),
      A.rank = d * d ∧
      (C₁ * D₁).rank = d ∧ (C₂ * D₂).rank = d ∧ d < d * d ∧
      (C₁ * D₁) ⊙ (C₂ * D₂) = A ∧
      (∀ i, ∃! j, A i j ≠ 0) ∧ (∀ j, ∃! i, A i j ≠ 0) := by
  let C₁ : Matrix (Fin d × Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ if i.1 = k then 1 else 0
  let D₁ : Matrix (Fin d) (Fin d × Fin d) ℝ := Matrix.of fun k j ↦ if k = j.1 then 1 else 0
  let C₂ : Matrix (Fin d × Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ if i.2 = k then 1 else 0
  let D₂ : Matrix (Fin d) (Fin d × Fin d) ℝ := Matrix.of fun k j ↦ if k = j.2 then 1 else 0
  let ones : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun _ _ ↦ 1
  have h1 : C₁ * D₁ = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ ones := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [C₁, D₁, ones, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h2 : C₂ * D₂ = ones ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [C₂, D₂, ones, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hrk := rank_kronecker_ones_eq (by omega : 0 < d)
  refine ⟨1, C₁, C₂, D₁, D₂, ?_, ?_, ?_, by nlinarith, ?_, ?_, ?_⟩
  · simp [Matrix.rank_one]
  · rw [h1]; exact hrk.1
  · rw [h2]; exact hrk.2
  · rw [h1, h2]; exact kronecker_ones_hadamard_ones_kronecker d
  · intro i
    refine ⟨i, by simp, fun j hj ↦ ?_⟩
    by_contra hne
    exact hj (Matrix.one_apply_ne (Ne.symm hne))
  · intro j
    refine ⟨j, by simp, fun i hi ↦ ?_⟩
    by_contra hne
    exact hi (Matrix.one_apply_ne hne)

/-- If `A : Matrix m n ℝ` has rank strictly greater than `k ^ 2`, then `A` cannot be written as
the Hadamard product `(C₁ * D₁) ⊙ (C₂ * D₂)` of two rank-at-most-`k` factors. -/
theorem exists_not_hadamard_decomp_of_rank_gt_sq {m n : Type*} [Fintype n] (k : ℕ)
    (A : Matrix m n ℝ) (hA : k ^ 2 < A.rank) :
    ∀ (C₁ C₂ : Matrix m (Fin k) ℝ) (D₁ D₂ : Matrix (Fin k) n ℝ), (C₁ * D₁) ⊙ (C₂ * D₂) ≠ A := by
  intro C₁ C₂ D₁ D₂ h
  have h1 : (C₁ * D₁).rank ≤ k :=
    (Matrix.rank_mul_le_left C₁ D₁).trans (by simpa using C₁.rank_le_card_width)
  have h2 : (C₂ * D₂).rank ≤ k :=
    (Matrix.rank_mul_le_left C₂ D₂).trans (by simpa using C₂.rank_le_card_width)
  have hle : A.rank ≤ k ^ 2 := by
    calc A.rank = ((C₁ * D₁) ⊙ (C₂ * D₂)).rank := by rw [h]
      _ ≤ (C₁ * D₁).rank * (C₂ * D₂).rank := rank_hadamard_le (C₁ * D₁) (C₂ * D₂)
      _ ≤ k * k := Nat.mul_le_mul h1 h2
      _ = k ^ 2 := (sq k).symm
  omega

private def hadamardCounterexampleMatrix (q : ℕ) :
    Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if h : 1 ≤ i.1 ∧ i.1 ≤ q ∧ 1 ≤ j.1 then
      TauCeti.vandermondeVec q (j.1 : ℝ) ⟨i.1 - 1, by omega⟩
    else 0

private theorem hadamardCounterexampleMatrix_zero_zero (q : ℕ) (hq : 1 ≤ q) :
    hadamardCounterexampleMatrix q ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  simp only [hadamardCounterexampleMatrix, Matrix.of_apply, and_self, ↓reduceIte]

private theorem hadamardCounterexampleMatrix_zero_row (q : ℕ) (hq : 1 ≤ q)
    (j : Fin (2 * q)) (hj : j.1 ≠ 0) :
    hadamardCounterexampleMatrix q ⟨0, by omega⟩ j = 0 := by
  simp only [hadamardCounterexampleMatrix, Matrix.of_apply, hj, and_false, ↓reduceIte]
  split_ifs with h
  · omega
  · rfl

private theorem hadamardCounterexampleMatrix_succ_apply (q : ℕ)
    (r : Fin q) (j : Fin (2 * q)) (hj : 1 ≤ j.1) :
    hadamardCounterexampleMatrix q ⟨r.1 + 1, by omega⟩ j =
      TauCeti.vandermondeVec q (j.1 : ℝ) r := by
  have hne : r.1 + 1 ≠ 0 := by omega
  have hle1 : 1 ≤ r.1 + 1 := by omega
  have hleq : r.1 + 1 ≤ q := by omega
  simp only [hadamardCounterexampleMatrix, Matrix.of_apply, hne, false_and, ↓reduceIte,
    hle1, hleq, hj, and_self, ↓reduceDIte, Nat.add_sub_cancel]

private theorem hadamardCounterexampleMatrix_rank (q : ℕ) (hq : 1 ≤ q) :
    (hadamardCounterexampleMatrix q).rank = q + 1 := by
  refine le_antisymm ?_ ?_
  · let L : Matrix (Fin (2 * q)) (Fin (q + 1)) ℝ :=
      Matrix.of fun i r ↦ if i.1 = r.1 then 1 else 0
    let R : Matrix (Fin (q + 1)) (Fin (2 * q)) ℝ :=
      Matrix.of fun r j ↦ hadamardCounterexampleMatrix q ⟨r.1, by omega⟩ j
    have hmul : hadamardCounterexampleMatrix q = L * R := by
      ext i j
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
      by_cases hi : i.1 < q + 1
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp
        · intro r _ hne
          have hne' : i.1 ≠ r.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hne']
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · have hzero : hadamardCounterexampleMatrix q i j = 0 := by
          simp only [hadamardCounterexampleMatrix, Matrix.of_apply]
          split_ifs with h1 h2
          · omega
          · omega
          · rfl
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : i.1 ≠ r.1 := by omega
        simp [hne]
    rw [hmul]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  · have hqN : q + 1 ≤ 2 * q := by omega
    let emb : Fin (q + 1) → Fin (2 * q) := Fin.castLE hqN
    let S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (hadamardCounterexampleMatrix q).submatrix emb emb
    have hS_li : LinearIndependent ℝ S.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 = 0 := by
        have h0 := congr_fun hg 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_succ, Matrix.col_apply] at h0
        have hS00 : S 0 0 = 1 := hadamardCounterexampleMatrix_zero_zero q hq
        have hS0u : ∀ u : Fin q, S 0 u.succ = 0 := fun u ↦
          hadamardCounterexampleMatrix_zero_row q hq (emb u.succ) (by simp [emb])
        simp only [hS00, mul_one, hS0u, mul_zero, Finset.sum_const_zero, add_zero] at h0
        exact h0
      let t : Fin q → ℝ := fun u ↦ ((u.1 + 1 : ℕ) : ℝ)
      have ht : Function.Injective t := by
        intro u₁ u₂ hu
        have hnat : u₁.1 + 1 = u₂.1 + 1 := Nat.cast_injective hu
        exact Fin.ext (by omega)
      have hkr : Module.kruskalRank ℝ (fun u : Fin q ↦ TauCeti.vandermondeVec q (t u)) =
          Fintype.card (Fin q) := by
        rw [Module.kruskalRank_vandermondeVec ht, Fintype.card_fin, min_self]
      have hli : LinearIndependent ℝ (fun u : Fin q ↦ TauCeti.vandermondeVec q (t u)) :=
        Module.kruskalRank_eq_card_iff_linearIndependent.mp hkr
      have hsum : ∑ u : Fin q, g u.succ • TauCeti.vandermondeVec q (t u) = 0 := by
        ext v
        have hv := congr_fun hg v.succ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_succ, hg0, zero_mul, zero_add, Matrix.col_apply] at hv ⊢
        refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hv
        have hSvu : S v.succ u.succ = TauCeti.vandermondeVec q (t u) v :=
          hadamardCounterexampleMatrix_succ_apply q v (emb u.succ) (by simp [emb])
        rw [hSvu]
      have hgu : ∀ u : Fin q, g u.succ = 0 :=
        Fintype.linearIndependent_iff.mp hli (fun u ↦ g u.succ) hsum
      intro c
      exact Fin.cases hg0 hgu c
    have hS_rank : S.rank = q + 1 := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hS_li, Fintype.card_fin]
    calc q + 1 = S.rank := hS_rank.symm
      _ ≤ (hadamardCounterexampleMatrix q).rank :=
          Matrix.rank_submatrix_le (hadamardCounterexampleMatrix q) emb emb

private theorem hadamardCounterexampleMatrix_submatrix_vandermonde_rank (q : ℕ)
    (colIdx : Fin q → Fin (2 * q)) (hcol_inj : Function.Injective colIdx)
    (hcol_ne : ∀ c : Fin q, (colIdx c).1 ≠ 0) :
    ((hadamardCounterexampleMatrix q).submatrix
      (fun r : Fin q ↦ (⟨r.1 + 1, by omega⟩ : Fin (2 * q))) colIdx).rank = q := by
  let rowIdx : Fin q → Fin (2 * q) := fun r ↦ ⟨r.1 + 1, by omega⟩
  let B : Matrix (Fin q) (Fin q) ℝ := (hadamardCounterexampleMatrix q).submatrix rowIdx colIdx
  let t : Fin q → ℝ := fun c ↦ ((colIdx c).1 : ℝ)
  have ht : Function.Injective t := by
    intro c₁ c₂ hc
    have hnat : (colIdx c₁).1 = (colIdx c₂).1 := Nat.cast_injective hc
    exact hcol_inj (Fin.ext hnat)
  have hkr : Module.kruskalRank ℝ (fun c : Fin q ↦ TauCeti.vandermondeVec q (t c)) =
      Fintype.card (Fin q) := by
    rw [Module.kruskalRank_vandermondeVec ht, Fintype.card_fin, min_self]
  have hli : LinearIndependent ℝ (fun c : Fin q ↦ TauCeti.vandermondeVec q (t c)) :=
    Module.kruskalRank_eq_card_iff_linearIndependent.mp hkr
  have hcol_eq : B.col = fun c : Fin q ↦ TauCeti.vandermondeVec q (t c) := by
    ext c r
    exact hadamardCounterexampleMatrix_succ_apply q r (colIdx c) (by have := hcol_ne c; omega)
  have hB_li : LinearIndependent ℝ B.col := hcol_eq ▸ hli
  change B.rank = q
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hB_li, Fintype.card_fin]

private theorem rank_submatrix_succ_add_one_le {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (h00 : M 0 0 ≠ 0) (h0_row : ∀ c : Fin q, M 0 c.succ = 0) :
    (M.submatrix Fin.succ Fin.succ).rank + 1 ≤ M.rank := by
  classical
  let B : Matrix (Fin q) (Fin q) ℝ := M.submatrix Fin.succ Fin.succ
  obtain ⟨b, hb_sub, _, hrange_span, hb_li⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty ℝ id)
      (Set.empty_subset (Set.range Bᵀ.col))
  have hb_fin : b.Finite := (Set.finite_range Bᵀ.col).subset hb_sub
  let : Fintype b := hb_fin.fintype
  let idx : b → Fin q := fun v ↦ Classical.choose (hb_sub v.2)
  have hidx : ∀ v : b, Bᵀ.col (idx v) = v.1 := fun v ↦ Classical.choose_spec (hb_sub v.2)
  have hspan_eq : Submodule.span ℝ (Set.range Bᵀ.col) = Submodule.span ℝ b :=
    le_antisymm (Submodule.span_le.mpr hrange_span) (Submodule.span_mono hb_sub)
  have hB_rank : B.rank = Fintype.card b := by
    rw [← Matrix.rank_transpose B, Matrix.rank_eq_finrank_span_cols, hspan_eq,
      finrank_span_set_eq_card hb_li, Set.toFinset_card]
  let rows : Option b → (Fin (q + 1) → ℝ) := fun x ↦
    Option.elim x (Mᵀ.col 0) (fun v ↦ Mᵀ.col (idx v).succ)
  have hrows_li : LinearIndependent ℝ rows := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsucc : ∑ v : b, g (some v) • Bᵀ.col (idx v) = 0 := by
      ext c
      have hc := congr_fun hg c.succ
      simp only [Fintype.sum_option, rows, Option.elim_none, Option.elim_some,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.col_apply, Matrix.transpose_apply, h0_row c, mul_zero, zero_add] at hc ⊢
      exact hc
    have hidx_li : LinearIndependent ℝ (fun v : b ↦ Bᵀ.col (idx v)) :=
      funext hidx ▸ hb_li.linearIndependent
    have hg_some : ∀ v : b, g (some v) = 0 :=
      Fintype.linearIndependent_iff.mp hidx_li (fun v ↦ g (some v)) hsucc
    have hg_none : g none = 0 := by
      have h0 := congr_fun hg 0
      simp only [Fintype.sum_option, rows, Option.elim_none, Option.elim_some,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.col_apply, Matrix.transpose_apply, hg_some, zero_mul, Finset.sum_const_zero,
        add_zero] at h0
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero h00 h0
    intro x
    cases x with
    | none => exact hg_none
    | some v => exact hg_some v
  have hfin_M : Module.Finite ℝ (Submodule.span ℝ (Set.range Mᵀ.col)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hsub_rows : Submodule.span ℝ (Set.range rows) ≤
      Submodule.span ℝ (Set.range Mᵀ.col) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨x, rfl⟩
    cases x with
    | none => exact ⟨0, rfl⟩
    | some v => exact ⟨(idx v).succ, rfl⟩
  calc B.rank + 1
      = Fintype.card b + 1 := by rw [hB_rank]
    _ = Fintype.card (Option b) := (Fintype.card_option (α := b)).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) :=
          (finrank_span_eq_card hrows_li).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range Mᵀ.col)) :=
          Submodule.finrank_mono hsub_rows
    _ = Mᵀ.rank := (Matrix.rank_eq_finrank_span_cols Mᵀ).symm
    _ = M.rank := Matrix.rank_transpose M

/-- For every `k ≥ 2`, there exists an `N × N` real matrix `A` with `N = 2 * (k ^ 2 - k + 1)`
such that `A.rank = k ^ 2 - k + 2 ≤ k ^ 2`, yet `A` cannot be expressed as `M₁ ⊙ M₂` for any
matrices `M₁, M₂` of rank at most `k` (nor as `(C₁ * D₁) ⊙ (C₂ * D₂)` with inner dimension `k`).
-/
theorem exists_rank_le_sq_not_hadamard_decomp {k : ℕ} (hk : 2 ≤ k) :
    let N := 2 * (k ^ 2 - k + 1)
    ∃ A : Matrix (Fin N) (Fin N) ℝ,
      A.rank = k ^ 2 - k + 2 ∧ A.rank ≤ k ^ 2 ∧
      (∀ M₁ M₂ : Matrix (Fin N) (Fin N) ℝ, M₁.rank ≤ k → M₂.rank ≤ k → M₁ ⊙ M₂ ≠ A) ∧
      (∀ (C₁ C₂ : Matrix (Fin N) (Fin k) ℝ) (D₁ D₂ : Matrix (Fin k) (Fin N) ℝ),
        (C₁ * D₁) ⊙ (C₂ * D₂) ≠ A) := by
  let q := k ^ 2 - k + 1
  change ∃ A : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ,
    A.rank = k ^ 2 - k + 2 ∧ A.rank ≤ k ^ 2 ∧
    (∀ M₁ M₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ, M₁.rank ≤ k → M₂.rank ≤ k → M₁ ⊙ M₂ ≠ A) ∧
    (∀ (C₁ C₂ : Matrix (Fin (2 * q)) (Fin k) ℝ) (D₁ D₂ : Matrix (Fin k) (Fin (2 * q)) ℝ),
      (C₁ * D₁) ⊙ (C₂ * D₂) ≠ A)
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have hq : 1 ≤ q := by omega
  have hq_mul : (k - 1) * k = q - 1 := by
    have h1 : (k - 1) * k = k ^ 2 - k := by rw [Nat.sub_mul, one_mul, sq]
    omega
  have : NeZero (2 * q) := ⟨by omega⟩
  let A : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ := hadamardCounterexampleMatrix q
  have hA_rank : A.rank = k ^ 2 - k + 2 := by
    rw [hadamardCounterexampleMatrix_rank q hq]
  have hA_le : A.rank ≤ k ^ 2 := by omega
  have hWLOG : ∀ (P₁ P₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ),
      P₁.rank ≤ k → P₂.rank ≤ k → P₁ ⊙ P₂ = A →
      q ≤ ((Finset.univ.erase (0 : Fin (2 * q))).filter (fun j ↦ P₁ 0 j = 0)).card →
      False := by
    intro P₁ P₂ hP₁ hP₂ hP_prod hJ
    have h00_prod : P₁ 0 0 * P₂ 0 0 = 1 := by
      calc P₁ 0 0 * P₂ 0 0 = (P₁ ⊙ P₂) 0 0 := rfl
        _ = A 0 0 := congr_fun (congr_fun hP_prod 0) 0
        _ = 1 := hadamardCounterexampleMatrix_zero_zero q hq
    have hP₁_00 : P₁ 0 0 ≠ 0 := left_ne_zero_of_mul (h00_prod.trans_ne one_ne_zero)
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hJ
    let colIdx : Fin q → Fin (2 * q) := fun c ↦ (S.orderIsoOfFin hS_card c).1
    have hcol_inj : Function.Injective colIdx :=
      Subtype.val_injective.comp (S.orderIsoOfFin hS_card).injective
    have hcol_mem : ∀ c : Fin q, colIdx c ∈ S := fun c ↦ (S.orderIsoOfFin hS_card c).2
    have hcol_ne : ∀ c : Fin q, (colIdx c).1 ≠ 0 := fun c ↦
      Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_sub (hcol_mem c))).1).1
    have hP₁_zero : ∀ c : Fin q, P₁ 0 (colIdx c) = 0 := fun c ↦
      (Finset.mem_filter.mp (hS_sub (hcol_mem c))).2
    let rowIdx : Fin q → Fin (2 * q) := fun r ↦ ⟨r.1 + 1, by omega⟩
    let B₁ : Matrix (Fin q) (Fin q) ℝ := P₁.submatrix rowIdx colIdx
    let B₂ : Matrix (Fin q) (Fin q) ℝ := P₂.submatrix rowIdx colIdx
    have hB_prod : B₁ ⊙ B₂ = A.submatrix rowIdx colIdx := by
      ext r c
      exact congr_fun (congr_fun hP_prod (rowIdx r)) (colIdx c)
    have hB_prod_rank : (B₁ ⊙ B₂).rank = q := by
      rw [hB_prod]
      exact hadamardCounterexampleMatrix_submatrix_vandermonde_rank q colIdx hcol_inj hcol_ne
    let P₁' : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      P₁.submatrix (Fin.cons 0 rowIdx) (Fin.cons 0 colIdx)
    have hP₁'_sub : P₁'.submatrix Fin.succ Fin.succ = B₁ := by
      ext r c
      simp [P₁', B₁]
    have hP₁'_00 : P₁' 0 0 ≠ 0 := hP₁_00
    have hP₁'_0row : ∀ c : Fin q, P₁' 0 c.succ = 0 := fun c ↦ hP₁_zero c
    have hB₁_lt : B₁.rank + 1 ≤ k := by
      calc B₁.rank + 1
          = (P₁'.submatrix Fin.succ Fin.succ).rank + 1 := by rw [hP₁'_sub]
        _ ≤ P₁'.rank := rank_submatrix_succ_add_one_le P₁' hP₁'_00 hP₁'_0row
        _ ≤ P₁.rank := Matrix.rank_submatrix_le P₁ _ _
        _ ≤ k := hP₁
    have hB₂_le : B₂.rank ≤ k := (Matrix.rank_submatrix_le P₂ _ _).trans hP₂
    have hmul_le : B₁.rank * B₂.rank ≤ (k - 1) * k := Nat.mul_le_mul (by omega) hB₂_le
    have hcontra := (rank_hadamard_le B₁ B₂).trans hmul_le
    omega
  have h_no_mat : ∀ M₁ M₂ : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ,
      M₁.rank ≤ k → M₂.rank ≤ k → M₁ ⊙ M₂ ≠ A := by
    intro M₁ M₂ hM₁ hM₂ hprod
    let J : Finset (Fin (2 * q)) := Finset.univ.erase (0 : Fin (2 * q))
    let J₁ : Finset (Fin (2 * q)) := J.filter (fun j ↦ M₁ 0 j = 0)
    let J₂ : Finset (Fin (2 * q)) := J.filter (fun j ↦ M₂ 0 j = 0)
    have hJ_card : J.card = 2 * q - 1 := by simp [J]
    have hJ_sub : J ⊆ J₁ ∪ J₂ := by
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hA0 : A 0 j = 0 :=
        hadamardCounterexampleMatrix_zero_row q hq j (Fin.val_ne_of_ne hj0)
      have hmul0 : M₁ 0 j * M₂ 0 j = 0 := by
        calc M₁ 0 j * M₂ 0 j = (M₁ ⊙ M₂) 0 j := rfl
          _ = A 0 j := congr_fun (congr_fun hprod 0) j
          _ = 0 := hA0
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h2⟩)
    have hcard_le : 2 * q - 1 ≤ J₁.card + J₂.card := by
      calc 2 * q - 1 = J.card := hJ_card.symm
        _ ≤ (J₁ ∪ J₂).card := Finset.card_le_card hJ_sub
        _ ≤ J₁.card + J₂.card := Finset.card_union_le J₁ J₂
    have h_pigeon : q ≤ J₁.card ∨ q ≤ J₂.card := by omega
    rcases h_pigeon with hJ₁ | hJ₂
    · exact hWLOG M₁ M₂ hM₁ hM₂ hprod hJ₁
    · have hprod' : M₂ ⊙ M₁ = A := by
        ext i j
        rw [Matrix.hadamard_apply, mul_comm, ← Matrix.hadamard_apply, hprod]
      exact hWLOG M₂ M₁ hM₂ hM₁ hprod' hJ₂
  refine ⟨A, hA_rank, hA_le, h_no_mat, fun C₁ C₂ D₁ D₂ ↦ ?_⟩
  have hCD₁ : (C₁ * D₁).rank ≤ k :=
    (Matrix.rank_mul_le_left C₁ D₁).trans (by simpa using C₁.rank_le_card_width)
  have hCD₂ : (C₂ * D₂).rank ≤ k :=
    (Matrix.rank_mul_le_left C₂ D₂).trans (by simpa using C₂.rank_le_card_width)
  exact h_no_mat (C₁ * D₁) (C₂ * D₂) hCD₁ hCD₂

/-! ### Objective, residual, auxiliary gradient identity, and factor gradients -/
/-- Residual matrix $\Delta = (C_1 D_1) \odot (C_2 D_2) - A$ of low-rank Hadamard decomposition. -/
def hadamardResidual [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    Matrix m n ℝ := (C₁ * D₁) ⊙ (C₂ * D₂) - A
theorem hadamardResidual_def [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardResidual A C₁ D₁ C₂ D₂ = (C₁ * D₁) ⊙ (C₂ * D₂) - A := by rfl
@[simp, grind =] theorem hadamardResidual_apply [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (i : m) (j : n) :
    hadamardResidual A C₁ D₁ C₂ D₂ i j = (C₁ * D₁) i j * (C₂ * D₂) i j - A i j := by rfl
/-- Swapping the two Hadamard factor pairs $(C_1, D_1)$ and $(C_2, D_2)$ preserves the residual. -/
theorem hadamardResidual_comm_factors [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardResidual A C₂ D₂ C₁ D₁ = hadamardResidual A C₁ D₁ C₂ D₂ := by ext i j; simp [mul_comm]
/-- Transpose identity for `hadamardResidual`. -/
theorem transpose_hadamardResidual [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    (hadamardResidual A C₁ D₁ C₂ D₂)ᵀ = hadamardResidual Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ := by
  ext j i; simp [hadamardResidual_def, ← Matrix.transpose_mul]

/-- Objective $L(C_1, D_1, C_2, D_2) = \|(C_1 D_1) \odot (C_2 D_2) - A\|_F^2$. -/
noncomputable def hadamardDecompLoss [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) : ℝ :=
  ‖(C₁ * D₁) ⊙ (C₂ * D₂) - A‖ ^ 2
theorem hadamardDecompLoss_def [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ D₁ C₂ D₂ = ‖(C₁ * D₁) ⊙ (C₂ * D₂) - A‖ ^ 2 := by rfl
/-- The Hadamard decomposition loss is the squared Frobenius norm of `hadamardResidual`. -/
theorem hadamardDecompLoss_eq_norm_residual_sq [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ D₁ C₂ D₂ = ‖hadamardResidual A C₁ D₁ C₂ D₂‖ ^ 2 := by rfl
/-- Nonnegativity of `hadamardDecompLoss`. -/
theorem hadamardDecompLoss_nonneg [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    0 ≤ hadamardDecompLoss A C₁ D₁ C₂ D₂ := by rw [hadamardDecompLoss_def]; positivity
/-- `hadamardDecompLoss` vanishes if and only if $(C_1 D_1) \odot (C_2 D_2) = A$. -/
theorem hadamardDecompLoss_eq_zero_iff [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ D₁ C₂ D₂ = 0 ↔ (C₁ * D₁) ⊙ (C₂ * D₂) = A := by
  rw [hadamardDecompLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
/-- Symmetry of `hadamardDecompLoss` under swapping $(C_1, D_1)$ and $(C_2, D_2)$. -/
theorem hadamardDecompLoss_comm_factors [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₂ D₂ C₁ D₁ = hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  rw [hadamardDecompLoss_eq_norm_residual_sq, hadamardResidual_comm_factors,
    hadamardDecompLoss_eq_norm_residual_sq]
/-- Transpose duality for `hadamardDecompLoss`. -/
theorem hadamardDecompLoss_transpose [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ = hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  rw [hadamardDecompLoss_eq_norm_residual_sq, ← transpose_hadamardResidual,
    frobenius_norm_transpose, hadamardDecompLoss_eq_norm_residual_sq]

/-- Auxiliary objective $f(X) = \|(X B) \odot C - D\|_F^2$ used to derive the factor gradients. -/
noncomputable def hadamardAuxLoss [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) : ℝ := ‖(X * B) ⊙ C - D‖ ^ 2
theorem hadamardAuxLoss_def [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) :
    hadamardAuxLoss X B C D = ‖(X * B) ⊙ C - D‖ ^ 2 := by rfl
/-- Three-term trace decomposition of the auxiliary objective $f(X) = \|(X B) \odot C - D\|_F^2$. -/
theorem hadamardAuxLoss_eq_trace [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) :
    hadamardAuxLoss X B C D =
      (((X * B) ⊙ C)ᵀ * ((X * B) ⊙ C)).trace -
        2 * (((X * B) ⊙ C)ᵀ * D).trace + (Dᵀ * D).trace := by
  rw [hadamardAuxLoss_def, frobenius_norm_sub_sq, frobenius_norm_sq_eq_trace_transpose_mul,
    frobenius_norm_sq_eq_trace_transpose_mul]
/-- Gradient $2 (((X B) \odot C - D) \odot C) B^\top$ of `hadamardAuxLoss` with respect to $X$. -/
def hadamardAuxGrad [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) : Matrix m k ℝ :=
  (2 : ℝ) • ((((X * B) ⊙ C - D) ⊙ C) * Bᵀ)
theorem hadamardAuxGrad_def [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) :
    hadamardAuxGrad X B C D = (2 : ℝ) • ((((X * B) ⊙ C - D) ⊙ C) * Bᵀ) := by rfl
@[simp, grind =] theorem hadamardAuxGrad_apply [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) (i : m) (l : k) :
    hadamardAuxGrad X B C D i l = 2 * ((((X * B) ⊙ C - D) ⊙ C) * Bᵀ) i l := by rfl
/-- Difference-of-terms identity $2 ((X B) \odot C \odot C) B^\top - 2 (D \odot C) B^\top$
for `hadamardAuxGrad`. -/
theorem hadamardAuxGrad_eq_sub [Fintype n] [Fintype k]
    (X : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) :
    (2 : ℝ) • (((X * B) ⊙ C ⊙ C) * Bᵀ) - (2 : ℝ) • ((D ⊙ C) * Bᵀ) =
      hadamardAuxGrad X B C D := by
  have hsub : (X * B) ⊙ C ⊙ C - D ⊙ C = ((X * B) ⊙ C - D) ⊙ C := by ext i j; simp [sub_mul]
  rw [hadamardAuxGrad_def, ← hsub, Matrix.sub_mul, smul_sub]
/-- Exact second-order perturbation identity for $f(X) = \|(X B) \odot C - D\|_F^2$ in
$X + \Delta X$. -/
theorem hadamardAuxLoss_add [Fintype m] [Fintype n] [Fintype k]
    (X ΔX : Matrix m k ℝ) (B : Matrix k n ℝ) (C D : Matrix m n ℝ) :
    hadamardAuxLoss (X + ΔX) B C D =
      hadamardAuxLoss X B C D +
        ((hadamardAuxGrad X B C D)ᵀ * ΔX).trace + ‖(ΔX * B) ⊙ C‖ ^ 2 := by
  have hsplit : ((X + ΔX) * B) ⊙ C - D = ((X * B) ⊙ C - D) + (ΔX * B) ⊙ C := by
    ext i j; simp [Matrix.add_mul, add_mul]; ring
  rw [hadamardAuxLoss_def, hadamardAuxLoss_def, hsplit, frobenius_norm_add_sq]
  congr 1; congr 1
  have hcomm : (((X * B) ⊙ C - D)ᵀ * ((ΔX * B) ⊙ C)).trace =
      (((ΔX * B) ⊙ C)ᵀ * ((X * B) ⊙ C - D)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hcomm, trace_transpose_hadamard_mul]
  simp only [hadamardAuxGrad_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc]

/-- Gradient $\nabla_{C_1} L = 2 (\Delta \odot (C_2 D_2)) D_1^\top \in \mathbb{R}^{m \times k}$. -/
def hadamardGradC₁ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    Matrix m k ℝ := (2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁ᵀ)
theorem hadamardGradC₁_def [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradC₁ A C₁ D₁ C₂ D₂ =
      (2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁ᵀ) := by rfl
@[simp, grind =] theorem hadamardGradC₁_apply [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (i : m) (l : k) :
    hadamardGradC₁ A C₁ D₁ C₂ D₂ i l =
      2 * ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁ᵀ) i l := by rfl
/-- Gradient $\nabla_{D_1} L = 2 C_1^\top (\Delta \odot (C_2 D_2)) \in \mathbb{R}^{k \times n}$. -/
def hadamardGradD₁ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    Matrix k n ℝ := (2 : ℝ) • (C₁ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)))
theorem hadamardGradD₁_def [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradD₁ A C₁ D₁ C₂ D₂ =
      (2 : ℝ) • (C₁ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂))) := by rfl
@[simp, grind =] theorem hadamardGradD₁_apply [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (l : k) (j : n) :
    hadamardGradD₁ A C₁ D₁ C₂ D₂ l j =
      2 * (C₁ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂))) l j := by rfl
/-- Gradient $\nabla_{C_2} L = 2 (\Delta \odot (C_1 D_1)) D_2^\top \in \mathbb{R}^{m \times k}$. -/
def hadamardGradC₂ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    Matrix m k ℝ := (2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁)) * D₂ᵀ)
theorem hadamardGradC₂_def [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradC₂ A C₁ D₁ C₂ D₂ =
      (2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁)) * D₂ᵀ) := by rfl
@[simp, grind =] theorem hadamardGradC₂_apply [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (i : m) (l : k) :
    hadamardGradC₂ A C₁ D₁ C₂ D₂ i l =
      2 * ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁)) * D₂ᵀ) i l := by rfl
/-- Gradient $\nabla_{D_2} L = 2 C_2^\top (\Delta \odot (C_1 D_1)) \in \mathbb{R}^{k \times n}$. -/
def hadamardGradD₂ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    Matrix k n ℝ := (2 : ℝ) • (C₂ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁)))
theorem hadamardGradD₂_def [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradD₂ A C₁ D₁ C₂ D₂ =
      (2 : ℝ) • (C₂ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁))) := by rfl
@[simp, grind =] theorem hadamardGradD₂_apply [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (l : k) (j : n) :
    hadamardGradD₂ A C₁ D₁ C₂ D₂ l j =
      2 * (C₂ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁))) l j := by rfl

/-- Exact second-order perturbation expansion of `hadamardDecompLoss` in $C_1 + \Delta C_1$. -/
theorem hadamardDecompLoss_add_C₁ [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ ΔC₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A (C₁ + ΔC₁) D₁ C₂ D₂ =
      hadamardDecompLoss A C₁ D₁ C₂ D₂ +
        ((hadamardGradC₁ A C₁ D₁ C₂ D₂)ᵀ * ΔC₁).trace + ‖(ΔC₁ * D₁) ⊙ (C₂ * D₂)‖ ^ 2 := by
  simpa [hadamardDecompLoss_def, hadamardAuxLoss_def, hadamardGradC₁_def,
    hadamardAuxGrad_def, hadamardResidual_def] using hadamardAuxLoss_add C₁ ΔC₁ D₁ (C₂ * D₂) A
/-- Exact second-order perturbation expansion of `hadamardDecompLoss` in $D_1 + \Delta D_1$. -/
theorem hadamardDecompLoss_add_D₁ [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ ΔD₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ (D₁ + ΔD₁) C₂ D₂ =
      hadamardDecompLoss A C₁ D₁ C₂ D₂ +
        ((hadamardGradD₁ A C₁ D₁ C₂ D₂)ᵀ * ΔD₁).trace + ‖(C₁ * ΔD₁) ⊙ (C₂ * D₂)‖ ^ 2 := by
  rw [← hadamardDecompLoss_transpose A C₁ (D₁ + ΔD₁) C₂ D₂, Matrix.transpose_add,
    hadamardDecompLoss_add_C₁, hadamardDecompLoss_transpose]
  have hgrad : (hadamardGradC₁ Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ)ᵀ = hadamardGradD₁ A C₁ D₁ C₂ D₂ := by
    rw [hadamardGradC₁_def, hadamardGradD₁_def, ← transpose_hadamardResidual]
    ext l j; simp [Matrix.mul_apply, ← Matrix.transpose_mul, mul_comm]
  have htr : ((hadamardGradC₁ Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ)ᵀ * ΔD₁ᵀ).trace =
      ((hadamardGradD₁ A C₁ D₁ C₂ D₂)ᵀ * ΔD₁).trace := by
    rw [hgrad, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm,
      Matrix.transpose_transpose]
  have hnorm : ‖(ΔD₁ᵀ * C₁ᵀ) ⊙ (D₂ᵀ * C₂ᵀ)‖ = ‖(C₁ * ΔD₁) ⊙ (C₂ * D₂)‖ := by
    have hT : (ΔD₁ᵀ * C₁ᵀ) ⊙ (D₂ᵀ * C₂ᵀ) = ((C₁ * ΔD₁) ⊙ (C₂ * D₂))ᵀ := by
      ext j i; simp [← Matrix.transpose_mul]
    rw [hT, frobenius_norm_transpose]
  rw [htr, hnorm]
/-- Exact second-order perturbation expansion of `hadamardDecompLoss` in $C_2 + \Delta C_2$. -/
theorem hadamardDecompLoss_add_C₂ [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ ΔC₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ D₁ (C₂ + ΔC₂) D₂ =
      hadamardDecompLoss A C₁ D₁ C₂ D₂ +
        ((hadamardGradC₂ A C₁ D₁ C₂ D₂)ᵀ * ΔC₂).trace + ‖(C₁ * D₁) ⊙ (ΔC₂ * D₂)‖ ^ 2 := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ (C₂ + ΔC₂) D₂, hadamardDecompLoss_add_C₁,
    hadamardDecompLoss_comm_factors]
  have hgrad : hadamardGradC₁ A C₂ D₂ C₁ D₁ = hadamardGradC₂ A C₁ D₁ C₂ D₂ := by
    rw [hadamardGradC₁_def, hadamardGradC₂_def, hadamardResidual_comm_factors]
  have hcomm : (ΔC₂ * D₂) ⊙ (C₁ * D₁) = (C₁ * D₁) ⊙ (ΔC₂ * D₂) := by ext; simp [mul_comm]
  rw [hgrad, hcomm]
/-- Exact second-order perturbation expansion of `hadamardDecompLoss` in $D_2 + \Delta D_2$. -/
theorem hadamardDecompLoss_add_D₂ [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ ΔD₂ : Matrix k n ℝ) :
    hadamardDecompLoss A C₁ D₁ C₂ (D₂ + ΔD₂) =
      hadamardDecompLoss A C₁ D₁ C₂ D₂ +
        ((hadamardGradD₂ A C₁ D₁ C₂ D₂)ᵀ * ΔD₂).trace + ‖(C₁ * D₁) ⊙ (C₂ * ΔD₂)‖ ^ 2 := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ (D₂ + ΔD₂), hadamardDecompLoss_add_D₁,
    hadamardDecompLoss_comm_factors]
  have hgrad : hadamardGradD₁ A C₂ D₂ C₁ D₁ = hadamardGradD₂ A C₁ D₁ C₂ D₂ := by
    rw [hadamardGradD₁_def, hadamardGradD₂_def, hadamardResidual_comm_factors]
  have hcomm : (C₂ * ΔD₂) ⊙ (C₁ * D₁) = (C₁ * D₁) ⊙ (C₂ * ΔD₂) := by ext; simp [mul_comm]
  rw [hgrad, hcomm]

/-- Equivalence of $((\Delta^\top \odot (C_2 D_2)^\top) C_1)^\top$ with
$C_1^\top (\Delta \odot (C_2 D_2))$ for the $D_1$-gradient. -/
theorem transpose_hadamardResidual_transpose_mul_C₁ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    (((hadamardResidual A C₁ D₁ C₂ D₂)ᵀ ⊙ (C₂ * D₂)ᵀ) * C₁)ᵀ =
      C₁ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) := by
  ext l j; simp [Matrix.mul_apply, mul_comm]
/-- Equivalence of $((\Delta^\top \odot (C_1 D_1)^\top) C_2)^\top$ with
$C_2^\top (\Delta \odot (C_1 D_1))$ for the $D_2$-gradient. -/
theorem transpose_hadamardResidual_transpose_mul_C₂ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    (((hadamardResidual A C₁ D₁ C₂ D₂)ᵀ ⊙ (C₁ * D₁)ᵀ) * C₂)ᵀ =
      C₂ᵀ * (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₁ * D₁)) := by
  ext l j; simp [Matrix.mul_apply, mul_comm]

/-- Sequential alternating gradient-descent step on $(C_1, D_1, C_2, D_2)$ with step size $\eta$. -/
def hadamardGDStep [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ) (η : ℝ)
    (F : Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ) :
    Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ :=
  let (C₁, D₁, C₂, D₂) := F
  let C₁' := C₁ - η • hadamardGradC₁ A C₁ D₁ C₂ D₂
  let D₁' := D₁ - η • hadamardGradD₁ A C₁' D₁ C₂ D₂
  let C₂' := C₂ - η • hadamardGradC₂ A C₁' D₁' C₂ D₂
  (C₁', D₁', C₂', D₂ - η • hadamardGradD₂ A C₁' D₁' C₂' D₂)
theorem hadamardGDStep_def [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ) (η : ℝ)
    (F : Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ) :
    hadamardGDStep A η F =
      (let (C₁, D₁, C₂, D₂) := F
       let C₁' := C₁ - η • hadamardGradC₁ A C₁ D₁ C₂ D₂
       let D₁' := D₁ - η • hadamardGradD₁ A C₁' D₁ C₂ D₂
       let C₂' := C₂ - η • hadamardGradC₂ A C₁' D₁' C₂ D₂
       (C₁', D₁', C₂', D₂ - η • hadamardGradD₂ A C₁' D₁' C₂' D₂)) := by rfl

/-- Any non-stationary $C_1$-gradient step strictly decreases `hadamardDecompLoss` for sufficiently
small positive step size $\eta$. -/
theorem hadamardDecompLoss_sub_smul_hadamardGradC₁_lt [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(hadamardGradC₁ A C₁ D₁ C₂ D₂ * D₁) ⊙ (C₂ * D₂)‖ ^ 2 <
      ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2) :
    hadamardDecompLoss A (C₁ - η • hadamardGradC₁ A C₁ D₁ C₂ D₂) D₁ C₂ D₂ <
      hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  set G := hadamardGradC₁ A C₁ D₁ C₂ D₂
  have hexp := hadamardDecompLoss_add_C₁ A C₁ (-(η • G)) D₁ C₂ D₂
  rw [← sub_eq_add_neg] at hexp
  have htr : (Gᵀ * -(η • G)).trace = -η * ‖G‖ ^ 2 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      frobenius_norm_sq_eq_trace_transpose_mul]; ring
  have hquad : ‖(-(η • G) * D₁) ⊙ (C₂ * D₂)‖ ^ 2 = η ^ 2 * ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2 := by
    have hsmul : (-(η • G) * D₁) ⊙ (C₂ * D₂) = (-η) • ((G * D₁) ⊙ (C₂ * D₂)) := by
      ext i j; simp [Matrix.smul_mul, mul_assoc]
    rw [hsmul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [htr, hquad] at hexp; nlinarith

private theorem transpose_hadamardGradC₁_transpose [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    (hadamardGradC₁ Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ)ᵀ = hadamardGradD₁ A C₁ D₁ C₂ D₂ := by
  rw [hadamardGradC₁_def, hadamardGradD₁_def, ← transpose_hadamardResidual]
  ext l j; simp [Matrix.mul_apply, ← Matrix.transpose_mul, mul_comm]

private theorem hadamardGradC₁_comm_factors [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradC₁ A C₂ D₂ C₁ D₁ = hadamardGradC₂ A C₁ D₁ C₂ D₂ := by
  rw [hadamardGradC₁_def, hadamardGradC₂_def, hadamardResidual_comm_factors]

private theorem hadamardGradD₁_comm_factors [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardGradD₁ A C₂ D₂ C₁ D₁ = hadamardGradD₂ A C₁ D₁ C₂ D₂ := by
  rw [hadamardGradD₁_def, hadamardGradD₂_def, hadamardResidual_comm_factors]

private theorem hadamardDecompLoss_sub_smul_hadamardGradC₁_bound
    [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    {η : ℝ} (hη : 0 < η) (hη_le : η * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2) :
    hadamardDecompLoss A (C₁ - η • hadamardGradC₁ A C₁ D₁ C₂ D₂) D₁ C₂ D₂ ≤
      hadamardDecompLoss A C₁ D₁ C₂ D₂ - η / 2 * ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2 := by
  set G := hadamardGradC₁ A C₁ D₁ C₂ D₂
  have hexp := hadamardDecompLoss_add_C₁ A C₁ (-(η • G)) D₁ C₂ D₂
  rw [← sub_eq_add_neg] at hexp
  have htr : (Gᵀ * -(η • G)).trace = -η * ‖G‖ ^ 2 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      frobenius_norm_sq_eq_trace_transpose_mul]; ring
  have hquad : ‖(-(η • G) * D₁) ⊙ (C₂ * D₂)‖ ^ 2 = η ^ 2 * ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2 := by
    have hsmul : (-(η • G) * D₁) ⊙ (C₂ * D₂) = (-η) • ((G * D₁) ⊙ (C₂ * D₂)) := by
      ext i j; simp [Matrix.smul_mul, mul_assoc]
    rw [hsmul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hsub : ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2 ≤ ‖G‖ ^ 2 * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) := by
    calc ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2
        ≤ ‖G * D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 := frobenius_norm_hadamard_sq_le _ _
      _ ≤ (‖G‖ ^ 2 * ‖D₁‖ ^ 2) * ‖C₂ * D₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (frobenius_norm_mul_sq_le _ _) (sq_nonneg _)
      _ = ‖G‖ ^ 2 * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) := by ring
  have hη_quad : η ^ 2 * ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2 ≤ η / 2 * ‖G‖ ^ 2 := by
    calc η ^ 2 * ‖(G * D₁) ⊙ (C₂ * D₂)‖ ^ 2
        ≤ η ^ 2 * (‖G‖ ^ 2 * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ = η * (η * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2)) * ‖G‖ ^ 2 := by ring
      _ ≤ η * (1 / 2) * ‖G‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hη.le) (sq_nonneg _)
      _ = η / 2 * ‖G‖ ^ 2 := by ring
  rw [htr, hquad] at hexp; linarith

/-- Any non-stationary $D_1$-gradient step strictly decreases `hadamardDecompLoss` for
sufficiently small positive step size $\eta$. -/
theorem hadamardDecompLoss_sub_smul_hadamardGradD₁_lt [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(C₁ * hadamardGradD₁ A C₁ D₁ C₂ D₂) ⊙ (C₂ * D₂)‖ ^ 2 <
      ‖hadamardGradD₁ A C₁ D₁ C₂ D₂‖ ^ 2) :
    hadamardDecompLoss A C₁ (D₁ - η • hadamardGradD₁ A C₁ D₁ C₂ D₂) C₂ D₂ <
      hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  set G := hadamardGradD₁ A C₁ D₁ C₂ D₂
  have hexp := hadamardDecompLoss_add_D₁ A C₁ D₁ (-(η • G)) C₂ D₂
  rw [← sub_eq_add_neg] at hexp
  have htr : (Gᵀ * -(η • G)).trace = -η * ‖G‖ ^ 2 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      frobenius_norm_sq_eq_trace_transpose_mul]; ring
  have hquad : ‖(C₁ * -(η • G)) ⊙ (C₂ * D₂)‖ ^ 2 = η ^ 2 * ‖(C₁ * G) ⊙ (C₂ * D₂)‖ ^ 2 := by
    have hsmul : (C₁ * -(η • G)) ⊙ (C₂ * D₂) = (-η) • ((C₁ * G) ⊙ (C₂ * D₂)) := by
      ext i j; simp [Matrix.mul_smul, mul_assoc]
    rw [hsmul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [htr, hquad] at hexp; nlinarith

/-- Any non-stationary $C_2$-gradient step strictly decreases `hadamardDecompLoss` for
sufficiently small positive step size $\eta$. -/
theorem hadamardDecompLoss_sub_smul_hadamardGradC₂_lt [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(C₁ * D₁) ⊙ (hadamardGradC₂ A C₁ D₁ C₂ D₂ * D₂)‖ ^ 2 <
      ‖hadamardGradC₂ A C₁ D₁ C₂ D₂‖ ^ 2) :
    hadamardDecompLoss A C₁ D₁ (C₂ - η • hadamardGradC₂ A C₁ D₁ C₂ D₂) D₂ <
      hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ _ D₂,
    ← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ D₂, ← hadamardGradC₁_comm_factors]
  apply hadamardDecompLoss_sub_smul_hadamardGradC₁_lt A C₂ D₂ C₁ D₁ hη
  rwa [hadamardGradC₁_comm_factors,
    show ((hadamardGradC₂ A C₁ D₁ C₂ D₂ * D₂) ⊙ (C₁ * D₁)) =
      ((C₁ * D₁) ⊙ (hadamardGradC₂ A C₁ D₁ C₂ D₂ * D₂)) by ext; simp [mul_comm]]

/-- Any non-stationary $D_2$-gradient step strictly decreases `hadamardDecompLoss` for
sufficiently small positive step size $\eta$. -/
theorem hadamardDecompLoss_sub_smul_hadamardGradD₂_lt [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(C₁ * D₁) ⊙ (C₂ * hadamardGradD₂ A C₁ D₁ C₂ D₂)‖ ^ 2 <
      ‖hadamardGradD₂ A C₁ D₁ C₂ D₂‖ ^ 2) :
    hadamardDecompLoss A C₁ D₁ C₂ (D₂ - η • hadamardGradD₂ A C₁ D₁ C₂ D₂) <
      hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ _,
    ← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ D₂, ← hadamardGradD₁_comm_factors]
  apply hadamardDecompLoss_sub_smul_hadamardGradD₁_lt A C₂ D₂ C₁ D₁ hη
  rwa [hadamardGradD₁_comm_factors,
    show ((C₂ * hadamardGradD₂ A C₁ D₁ C₂ D₂) ⊙ (C₁ * D₁)) =
      ((C₁ * D₁) ⊙ (C₂ * hadamardGradD₂ A C₁ D₁ C₂ D₂)) by ext; simp [mul_comm]]

private theorem hadamardDecompLoss_sub_smul_hadamardGradD₁_bound
    [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    {η : ℝ} (hη : 0 < η) (hη_le : η * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2) :
    hadamardDecompLoss A C₁ (D₁ - η • hadamardGradD₁ A C₁ D₁ C₂ D₂) C₂ D₂ ≤
      hadamardDecompLoss A C₁ D₁ C₂ D₂ - η / 2 * ‖hadamardGradD₁ A C₁ D₁ C₂ D₂‖ ^ 2 := by
  rw [← hadamardDecompLoss_transpose A C₁ _ C₂ D₂,
    ← hadamardDecompLoss_transpose A C₁ D₁ C₂ D₂,
    Matrix.transpose_sub, Matrix.transpose_smul, ← transpose_hadamardGradC₁_transpose,
    Matrix.transpose_transpose]
  have h := hadamardDecompLoss_sub_smul_hadamardGradC₁_bound Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ hη
    (by
      have hT : D₂ᵀ * C₂ᵀ = (C₂ * D₂)ᵀ := (Matrix.transpose_mul C₂ D₂).symm
      rwa [frobenius_norm_transpose, hT, frobenius_norm_transpose])
  rw [frobenius_norm_transpose]; exact h

private theorem hadamardDecompLoss_sub_smul_hadamardGradC₂_bound
    [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    {η : ℝ} (hη : 0 < η) (hη_le : η * (‖D₂‖ ^ 2 * ‖C₁ * D₁‖ ^ 2) ≤ 1 / 2) :
    hadamardDecompLoss A C₁ D₁ (C₂ - η • hadamardGradC₂ A C₁ D₁ C₂ D₂) D₂ ≤
      hadamardDecompLoss A C₁ D₁ C₂ D₂ - η / 2 * ‖hadamardGradC₂ A C₁ D₁ C₂ D₂‖ ^ 2 := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ _ D₂,
    ← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ D₂, ← hadamardGradC₁_comm_factors]
  exact hadamardDecompLoss_sub_smul_hadamardGradC₁_bound A C₂ D₂ C₁ D₁ hη hη_le

private theorem hadamardDecompLoss_sub_smul_hadamardGradD₂_bound
    [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    {η : ℝ} (hη : 0 < η) (hη_le : η * (‖C₂‖ ^ 2 * ‖C₁ * D₁‖ ^ 2) ≤ 1 / 2) :
    hadamardDecompLoss A C₁ D₁ C₂ (D₂ - η • hadamardGradD₂ A C₁ D₁ C₂ D₂) ≤
      hadamardDecompLoss A C₁ D₁ C₂ D₂ - η / 2 * ‖hadamardGradD₂ A C₁ D₁ C₂ D₂‖ ^ 2 := by
  rw [← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ _,
    ← hadamardDecompLoss_comm_factors A C₁ D₁ C₂ D₂, ← hadamardGradD₁_comm_factors]
  exact hadamardDecompLoss_sub_smul_hadamardGradD₁_bound A C₂ D₂ C₁ D₁ hη hη_le

private theorem norm_sq_hadamardGradC₁_le [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2 ≤
      4 * ((2 * (‖C₁‖ ^ 2 * ‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2) *
        ‖C₂ * D₂‖ ^ 2) * ‖D₁‖ ^ 2 := by
  rw [hadamardGradC₁_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  norm_num
  have h1 := frobenius_norm_mul_sq_le (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) D₁ᵀ
  rw [frobenius_norm_transpose] at h1
  have h2 := frobenius_norm_hadamard_sq_le (hadamardResidual A C₁ D₁ C₂ D₂) (C₂ * D₂)
  have hres : ‖hadamardResidual A C₁ D₁ C₂ D₂‖ ^ 2 ≤
      2 * (‖C₁‖ ^ 2 * ‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2 := by
    rw [hadamardResidual_def]
    have h0 := frobenius_norm_sub_smul_sq_le ((C₁ * D₁) ⊙ (C₂ * D₂)) A (η := 1)
      le_rfl zero_le_one
    simp only [one_smul] at h0
    have h3 : ‖(C₁ * D₁) ⊙ (C₂ * D₂)‖ ^ 2 ≤ ‖C₁‖ ^ 2 * ‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 :=
      (frobenius_norm_hadamard_sq_le _ _).trans
        (mul_le_mul_of_nonneg_right (frobenius_norm_mul_sq_le _ _) (sq_nonneg _))
    linarith
  have h2' : ‖hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)‖ ^ 2 ≤
      (2 * (‖C₁‖ ^ 2 * ‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2) * ‖C₂ * D₂‖ ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_right hres (sq_nonneg _))
  nlinarith [sq_nonneg ‖D₁‖]

private theorem norm_sq_hadamardGradD₁_le [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    ‖hadamardGradD₁ A C₁ D₁ C₂ D₂‖ ^ 2 ≤
      4 * ((2 * (‖D₁‖ ^ 2 * ‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2) *
        ‖C₂ * D₂‖ ^ 2) * ‖C₁‖ ^ 2 := by
  rw [← transpose_hadamardGradC₁_transpose, frobenius_norm_transpose]
  have h := norm_sq_hadamardGradC₁_le Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ
  have hT : D₂ᵀ * C₂ᵀ = (C₂ * D₂)ᵀ := (Matrix.transpose_mul C₂ D₂).symm
  simpa only [frobenius_norm_transpose, hT] using h

private theorem norm_sq_hadamardGradC₂_le [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    ‖hadamardGradC₂ A C₁ D₁ C₂ D₂‖ ^ 2 ≤
      4 * ((2 * (‖C₂‖ ^ 2 * ‖D₂‖ ^ 2 * ‖C₁ * D₁‖ ^ 2) + 2 * ‖A‖ ^ 2) *
        ‖C₁ * D₁‖ ^ 2) * ‖D₂‖ ^ 2 := by
  rw [← hadamardGradC₁_comm_factors]
  exact norm_sq_hadamardGradC₁_le A C₂ D₂ C₁ D₁

/-- If at least one factor gradient at $(C_1, D_1, C_2, D_2)$ is nonzero, then one sequential sweep
`hadamardGDStep A η (C₁, D₁, C₂, D₂)` (Algorithm 4) strictly decreases `hadamardDecompLoss` for
all sufficiently small step sizes $\eta > 0$. -/
theorem exists_hadamardGDStep_strict_descent [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (hne : hadamardGradC₁ A C₁ D₁ C₂ D₂ ≠ 0 ∨ hadamardGradD₁ A C₁ D₁ C₂ D₂ ≠ 0 ∨
      hadamardGradC₂ A C₁ D₁ C₂ D₂ ≠ 0 ∨ hadamardGradD₂ A C₁ D₁ C₂ D₂ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧
      let (C₁', D₁', C₂', D₂') := hadamardGDStep A η (C₁, D₁, C₂, D₂)
      hadamardDecompLoss A C₁' D₁' C₂' D₂' < hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  set B₁ : ℝ := 2 * ‖C₁‖ ^ 2 + 2 * ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2
  set BG₂ : ℝ := 4 * ((2 * (‖D₁‖ ^ 2 * B₁ * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2) *
    ‖C₂ * D₂‖ ^ 2) * B₁
  set B₂ : ℝ := 2 * ‖D₁‖ ^ 2 + 2 * BG₂
  set BG₃ : ℝ := 4 * ((2 * (‖C₂‖ ^ 2 * ‖D₂‖ ^ 2 * (B₁ * B₂)) + 2 * ‖A‖ ^ 2) *
    (B₁ * B₂)) * ‖D₂‖ ^ 2
  set B₃ : ℝ := 2 * ‖C₂‖ ^ 2 + 2 * BG₃
  set K : ℝ := max (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2)
    (max (B₁ * ‖C₂ * D₂‖ ^ 2) (max (‖D₂‖ ^ 2 * (B₁ * B₂)) (B₃ * (B₁ * B₂))))
  have hB₁ : 0 ≤ B₁ := by positivity
  have hBG₂ : 0 ≤ BG₂ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hBG₃ : 0 ≤ BG₃ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  have hK : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  let η : ℝ := 1 / (2 * K + 2)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hK₁ : η * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 ≤ K := le_max_left _ _
    calc η * (‖D₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set C₁' := C₁ - η • hadamardGradC₁ A C₁ D₁ C₂ D₂
  set D₁' := D₁ - η • hadamardGradD₁ A C₁' D₁ C₂ D₂
  set C₂' := C₂ - η • hadamardGradC₂ A C₁' D₁' C₂ D₂
  set D₂' := D₂ - η • hadamardGradD₂ A C₁' D₁' C₂' D₂
  have hC₁' : ‖C₁'‖ ^ 2 ≤ B₁ := frobenius_norm_sub_smul_sq_le _ _ hη₁ hη.le
  have hG₂_le : ‖hadamardGradD₁ A C₁' D₁ C₂ D₂‖ ^ 2 ≤ BG₂ := by
    refine (norm_sq_hadamardGradD₁_le A C₁' D₁ C₂ D₂).trans ?_
    dsimp only [BG₂]; gcongr
  have hD₁' : ‖D₁'‖ ^ 2 ≤ B₂ :=
    (frobenius_norm_sub_smul_sq_le _ _ hη₁ hη.le).trans (by linarith)
  have hC₁D₁' : ‖C₁' * D₁'‖ ^ 2 ≤ B₁ * B₂ :=
    (frobenius_norm_mul_sq_le C₁' D₁').trans (mul_le_mul hC₁' hD₁' (sq_nonneg _) hB₁)
  have hG₃_le : ‖hadamardGradC₂ A C₁' D₁' C₂ D₂‖ ^ 2 ≤ BG₃ := by
    refine (norm_sq_hadamardGradC₂_le A C₁' D₁' C₂ D₂).trans ?_
    dsimp only [BG₃]; gcongr
  have hC₂' : ‖C₂'‖ ^ 2 ≤ B₃ :=
    (frobenius_norm_sub_smul_sq_le _ _ hη₁ hη.le).trans (by linarith)
  have hK₂ : η * (‖C₁'‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖C₁'‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 ≤ K :=
      (mul_le_mul_of_nonneg_right hC₁' (sq_nonneg _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc η * (‖C₁'‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hK₃ : η * (‖D₂‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖D₂‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2 ≤ K :=
      (mul_le_mul_of_nonneg_left hC₁D₁' (sq_nonneg _)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc η * (‖D₂‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2) ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hK₄ : η * (‖C₂'‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖C₂'‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2 ≤ K :=
      (mul_le_mul hC₂' hC₁D₁' (sq_nonneg _) hB₃).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc η * (‖C₂'‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2) ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstep1 := hadamardDecompLoss_sub_smul_hadamardGradC₁_bound A C₁ D₁ C₂ D₂ hη hK₁
  have hstep2 := hadamardDecompLoss_sub_smul_hadamardGradD₁_bound A C₁' D₁ C₂ D₂ hη hK₂
  have hstep3 := hadamardDecompLoss_sub_smul_hadamardGradC₂_bound A C₁' D₁' C₂ D₂ hη hK₃
  have hstep4 := hadamardDecompLoss_sub_smul_hadamardGradD₂_bound A C₁' D₁' C₂' D₂ hη hK₄
  change hadamardDecompLoss A C₁' D₁ C₂ D₂ ≤ _ at hstep1
  change hadamardDecompLoss A C₁' D₁' C₂ D₂ ≤ _ at hstep2
  change hadamardDecompLoss A C₁' D₁' C₂' D₂ ≤ _ at hstep3
  change hadamardDecompLoss A C₁' D₁' C₂' D₂' ≤ _ at hstep4
  have hn1 : 0 ≤ η / 2 * ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (sq_nonneg _)
  have hn2 : 0 ≤ η / 2 * ‖hadamardGradD₁ A C₁' D₁ C₂ D₂‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (sq_nonneg _)
  have hn3 : 0 ≤ η / 2 * ‖hadamardGradC₂ A C₁' D₁' C₂ D₂‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (sq_nonneg _)
  have hn4 : 0 ≤ η / 2 * ‖hadamardGradD₂ A C₁' D₁' C₂' D₂‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (sq_nonneg _)
  refine ⟨η, hη, ?_⟩
  change hadamardDecompLoss A C₁' D₁' C₂' D₂' < hadamardDecompLoss A C₁ D₁ C₂ D₂
  by_cases h1 : hadamardGradC₁ A C₁ D₁ C₂ D₂ ≠ 0
  · have hpos : 0 < η / 2 * ‖hadamardGradC₁ A C₁ D₁ C₂ D₂‖ ^ 2 :=
      mul_pos (half_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr h1))
    linarith
  · rw [not_not] at h1
    have hC1eq : C₁' = C₁ := by simp [C₁', h1]
    by_cases h2 : hadamardGradD₁ A C₁ D₁ C₂ D₂ ≠ 0
    · have hpos : 0 < η / 2 * ‖hadamardGradD₁ A C₁' D₁ C₂ D₂‖ ^ 2 := by
        rw [hC1eq]; exact mul_pos (half_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr h2))
      linarith
    · rw [not_not] at h2
      have hD1eq : D₁' = D₁ := by simp [D₁', hC1eq, h2]
      by_cases h3 : hadamardGradC₂ A C₁ D₁ C₂ D₂ ≠ 0
      · have hpos : 0 < η / 2 * ‖hadamardGradC₂ A C₁' D₁' C₂ D₂‖ ^ 2 := by
          rw [hC1eq, hD1eq]; exact mul_pos (half_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr h3))
        linarith
      · rw [not_not] at h3
        have hC2eq : C₂' = C₂ := by simp [C₂', hC1eq, hD1eq, h3]
        have h4 : hadamardGradD₂ A C₁ D₁ C₂ D₂ ≠ 0 := by
          rcases hne with ha | ha | ha | ha <;> [exact False.elim (ha h1);
            exact False.elim (ha h2); exact False.elim (ha h3); exact ha]
        have hpos : 0 < η / 2 * ‖hadamardGradD₂ A C₁' D₁' C₂' D₂‖ ^ 2 := by
          rw [hC1eq, hD1eq, hC2eq]
          exact mul_pos (half_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr h4))
        linarith

/-- Non-vacuity witness for Algorithm 4 (`hadamardGDStep`): starting from non-stationary
$2 \times 2$ factors, `hadamardGDStep` strictly decreases `hadamardDecompLoss`. -/
theorem exists_hadamardGDStep_strict_descent_witness :
    ∃ (A C₁ D₁ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ), 0 < η ∧
      let (C₁', D₁', C₂', D₂') := hadamardGDStep A η (C₁, D₁, C₂, D₂)
      hadamardDecompLoss A C₁' D₁' C₂' D₂' < hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  have hne : hadamardGradC₁ (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [hadamardResidual_def] at h00
  obtain ⟨η, hη, hlt⟩ := exists_hadamardGDStep_strict_descent
    (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 (Or.inl hne)
  exact ⟨0, 1, 1, 1, 1, η, hη, hlt⟩

/-- Concrete $2 \times 2$ counterexample with nonsingular factors and non-symmetric $D_1$ showing
that the untransposed expression $2 (\Delta \odot (C_2 D_2)) D_1$ strictly disagrees with
`hadamardGradC₁` and fails the second-order perturbation identity. -/
theorem exists_hadamardGradC₁_untransposed_ne :
    ∃ (A C₁ D₁ C₂ D₂ ΔC₁ : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit C₁ ∧ IsUnit D₁ ∧ IsUnit C₂ ∧ IsUnit D₂ ∧ ¬ D₁.IsSymm ∧
      (2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁) ≠
        hadamardGradC₁ A C₁ D₁ C₂ D₂ ∧
      hadamardDecompLoss A (C₁ + ΔC₁) D₁ C₂ D₂ ≠
        hadamardDecompLoss A C₁ D₁ C₂ D₂ +
          (((2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁))ᵀ * ΔC₁).trace +
          ‖(ΔC₁ * D₁) ⊙ (C₂ * D₂)‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  let C₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ΔC₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
  have hD₁ : IsUnit D₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [D₁]
  refine ⟨A, C₁, D₁, C₂, D₂, ΔC₁, isUnit_one, hD₁, isUnit_one, isUnit_one, ?_, ?_, ?_⟩
  · intro hsymm
    have h01 := congr_fun (congr_fun hsymm.eq 0) 1
    norm_num [D₁] at h01
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [A, C₁, D₁, C₂, D₂, hadamardResidual_def, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [hadamardDecompLoss_add_C₁]; intro heq
    have htr : (((2 : ℝ) • ((hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)) * D₁))ᵀ * ΔC₁).trace =
        ((hadamardGradC₁ A C₁ D₁ C₂ D₂)ᵀ * ΔC₁).trace := by linarith
    simp [A, C₁, D₁, C₂, D₂, ΔC₁, hadamardGradC₁_def, hadamardResidual_def,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] at htr


end Papers.arxiv_2408_05883
