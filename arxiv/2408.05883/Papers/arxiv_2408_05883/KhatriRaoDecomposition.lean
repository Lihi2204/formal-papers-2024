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

public import Papers.arxiv_2408_05883.KroneckerDecomposition

/-!
# Low-Rank Khatri–Rao and Cascaded Khatri–Rao Decomposition

This module formalizes Section 6 of Jun Lu, *"Low-Rank
Approximation, Adaptation, and Other Tales"* (`arXiv:2408.05883v1`), covering two-factor low-rank
Khatri–Rao decomposition via column-block and stride-sliced least squares (Lemma 7), three-factor
cascaded Khatri–Rao decomposition (Lemma 8), monotone ALS descent and objective convergence for
both two-factor and three-factor decompositions, multi-factor cascaded Khatri–Rao decomposition on
canonical `Matrix.piKhatriRao`, and counterexamples to the typographical index and column errors
in Lemma 8 under standard Lean axioms.

## Main declarations

* `khatriRaoDecompLoss`, `khatriRaoDecompLoss_nonneg`, `khatriRaoBlock`, `khatriRaoStrideSlice`,
  `scalarVecProj`, `norm_toLp_sub_scalarVecProj_sq_le`, `norm_toLp_sub_scalarVecProj_le`,
  `norm_toLp_sub_smul_sq_eq_iff`, `khatriRaoOptB`, `khatriRaoOptC`,
  `khatriRaoDecompLoss_khatriRaoOptB_le`, `norm_khatriRaoOptB_sub_le`,
  `khatriRaoDecompLoss_khatriRaoOptC_le`, `norm_khatriRaoOptC_sub_le`,
  `khatriRaoDecompLoss_eq_khatriRaoOptB_iff`, `khatriRaoDecompLoss_eq_khatriRaoOptC_iff`,
  `khatriRaoALSStep`, `khatriRaoDecompLoss_khatriRaoALSStep_le`,
  `khatriRaoDecompLoss_iterate_khatriRaoALSStep_antitone`,
  `tendsto_khatriRaoDecompLoss_iterate_khatriRaoALSStep`,
  `exists_khatriRaoALSStep_strict_descent`: two-factor Khatri–Rao least-squares updates (Lemma 7),
  uniqueness when columns are nonzero, monotone ALS descent, and objective convergence.
* `threeFactorKhatriRaoLoss`, `threeFactorKhatriRaoLoss_nonneg`, `threeFactorKhatriRao_apply`,
  `threeFactorKhatriRao_col`, `threeFactorSliceB`, `threeFactorSliceW`,
  `threeFactorKhatriRaoOptB`, `threeFactorKhatriRaoOptC`, `threeFactorKhatriRaoOptW`,
  `threeFactorKhatriRaoLoss_optB_le`, `threeFactorKhatriRaoLoss_optC_le`,
  `threeFactorKhatriRaoLoss_optW_le`, `threeFactorKhatriRaoLoss_eq_optB_iff`,
  `threeFactorKhatriRaoLoss_eq_optC_iff`, `threeFactorKhatriRaoLoss_eq_optW_iff`,
  `threeFactorKhatriRaoALSStep`, `threeFactorKhatriRaoLoss_threeFactorKhatriRaoALSStep_le`,
  `threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep_antitone`,
  `tendsto_threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep`,
  `exists_threeFactorKhatriRaoALSStep_strict_descent`,
  `exists_threeFactorKhatriRao_paperC_not_optimal`,
  `exists_threeFactorKhatriRao_paperIs_wrong`: three-factor cascaded Khatri–Rao updates (Lemma 8),
  monotone ALS descent, and counterexamples to both typographical errors in Lemma 8.
* `piKhatriRaoComplVec`, `piKhatriRaoSlice`, `piKhatriRaoOptFactor`,
  `piKhatriRao_update_reindex`, `norm_piKhatriRaoOptFactor_sub_sq_le`,
  `norm_piKhatriRaoOptFactor_sub_le`, `norm_piKhatriRao_sub_eq_optFactor_iff`: general multi-factor
  cascaded Khatri–Rao least-squares updates on canonical `Matrix.piKhatriRao`.

## Source correspondence

Corresponds to Section 6 (`\label{section:lrank_khatri_decom}`, lines 1311–1405) of
`low_adaptation_approx.tex`:
* Two-factor Khatri–Rao objective and Lemma 7 (`\label{lemma:lrank_khatri_opt}`, Equations
  `\label{equation:khatri_opt_1}` and `\label{equation:khatri_opt_2}`, lines 1318–1349):
  `khatriRaoDecompLoss`, `khatriRaoBlock`, `khatriRaoStrideSlice`, `scalarVecProj`,
  `khatriRaoOptB`, `khatriRaoOptC`, `khatriRaoDecompLoss_khatriRaoOptB_le`,
  `norm_khatriRaoOptB_sub_le`, `khatriRaoDecompLoss_khatriRaoOptC_le`,
  `norm_khatriRaoOptC_sub_le`, `khatriRaoDecompLoss_eq_khatriRaoOptB_iff`,
  `khatriRaoDecompLoss_eq_khatriRaoOptC_iff`, `khatriRaoALSStep`,
  `tendsto_khatriRaoDecompLoss_iterate_khatriRaoALSStep`.
* Three-factor cascaded Khatri–Rao decomposition and Lemma 8
  (`\label{lemma:casc_lrank_khatri_opt}`, Equations `\label{equation:cas_khatri_opt_1}`–
  `\label{equation:cas_khatri_opt_3}`, lines 1351–1400): `threeFactorKhatriRaoLoss`,
  `threeFactorKhatriRao_apply`, `threeFactorKhatriRao_col`, `threeFactorSliceB`,
  `threeFactorSliceW`, `threeFactorKhatriRaoOptB`, `threeFactorKhatriRaoOptC`,
  `threeFactorKhatriRaoOptW`, `threeFactorKhatriRaoLoss_optB_le`,
  `threeFactorKhatriRaoLoss_optC_le`, `threeFactorKhatriRaoLoss_optW_le`,
  `threeFactorKhatriRaoALSStep`,
  `tendsto_threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep`,
  `exists_threeFactorKhatriRao_paperC_not_optimal`, `exists_threeFactorKhatriRao_paperIs_wrong`.
* Multi-factor cascaded extension (lines 1402–1404): `piKhatriRaoComplVec`, `piKhatriRaoSlice`,
  `piKhatriRaoOptFactor`, `piKhatriRao_update_reindex`, `norm_piKhatriRaoOptFactor_sub_sq_le`,
  `norm_piKhatriRaoOptFactor_sub_le`, `norm_piKhatriRao_sub_eq_optFactor_iff`.

## Formalization notes

* In `arXiv:2408.05883v1`, Lemma 8 (`\label{lemma:casc_lrank_khatri_opt}`, page 25, line 1367)
  defines $\widetilde{\mathbf{b}}_j$ in Equation `\eqref{equation:cas_khatri_opt_2}` for updating
  $\mathbf{C}$ (with $\mathbf{B}$ and $\mathbf{W}$ fixed) as the $j$-th column of
  $\mathbf{B} \odot \mathbf{C}$ rather than the $j$-th column of the fixed Khatri–Rao factor
  $\mathbf{B} \odot \mathbf{W}$. Theorem `exists_threeFactorKhatriRao_paperC_not_optimal` gives a
  $2 \times 2$ counterexample with nonzero factor columns where the repaired update
  `threeFactorKhatriRaoOptC` achieves zero loss while the printed projection yields strictly
  positive loss.
* In `arXiv:2408.05883v1`, Lemma 8 (page 25, lines 1383–1385) writes the slice index set $I_s$ for
  updating $w_{ij}$ as $m_1$ blocks `{(j : j + m₂ - 1), (j + n : j + n + m₂ - 1), ...}`, using the
  column index $j$ and stride $n$ rather than the row index $i$ of $\mathbf{W}$ and block stride
  $n m_2$ matching the column expansion in the proof (lines 1394–1397). Theorem
  `exists_threeFactorKhatriRao_paperIs_wrong` shows on $m_1 = n = m_2 = N = 2$ (flattened row space
  $\mathrm{Fin}\ 8$) that the repaired slice `threeFactorSliceW` gives zero loss whereas indexing
  by $I_s$ yields strictly positive loss.
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

/-! ### 1. Two-Factor Low-Rank Khatri–Rao Decomposition (Lemma 7) -/

/-- Objective function `L(B, C) = ‖B.khatriRao C - A‖ ^ 2` for two-factor low-rank Khatri–Rao
decomposition. -/
noncomputable def khatriRaoDecompLoss {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) : ℝ :=
  ‖B.khatriRao C - A‖ ^ 2

/-- Definitional expansion of `khatriRaoDecompLoss`. -/
@[simp, grind =] theorem khatriRaoDecompLoss_def {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A B C = ‖B.khatriRao C - A‖ ^ 2 := by rfl

/-- Nonnegativity of `khatriRaoDecompLoss`. -/
theorem khatriRaoDecompLoss_nonneg {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    0 ≤ khatriRaoDecompLoss A B C := by
  rw [khatriRaoDecompLoss_def]
  exact sq_nonneg _

/-- The `(i, j)`-th column-block slice `a_{ij} : m₂ → ℝ` of `A : Matrix (m₁ × m₂) n ℝ`. -/
def khatriRaoBlock {m₁ m₂ n : Type*} (A : Matrix (m₁ × m₂) n ℝ) (i : m₁) (j : n) : m₂ → ℝ :=
  fun r ↦ A (i, r) j

/-- Definitional expansion of `khatriRaoBlock`. -/
theorem khatriRaoBlock_def {m₁ m₂ n : Type*} (A : Matrix (m₁ × m₂) n ℝ) (i : m₁) (j : n) :
    khatriRaoBlock A i j = fun r ↦ A (i, r) j := by rfl

/-- Coordinate evaluation of `khatriRaoBlock`. -/
@[simp, grind =] theorem khatriRaoBlock_apply {m₁ m₂ n : Type*}
    (A : Matrix (m₁ × m₂) n ℝ) (i : m₁) (j : n) (r : m₂) :
    khatriRaoBlock A i j r = A (i, r) j := by rfl

/-- The `(r, j)`-th stride-sliced column vector `\widetilde{a}_{rj} : m₁ → ℝ` of
`A : Matrix (m₁ × m₂) n ℝ`. -/
def khatriRaoStrideSlice {m₁ m₂ n : Type*} (A : Matrix (m₁ × m₂) n ℝ) (r : m₂) (j : n) : m₁ → ℝ :=
  fun i ↦ A (i, r) j

/-- Definitional expansion of `khatriRaoStrideSlice`. -/
theorem khatriRaoStrideSlice_def {m₁ m₂ n : Type*} (A : Matrix (m₁ × m₂) n ℝ) (r : m₂) (j : n) :
    khatriRaoStrideSlice A r j = fun i ↦ A (i, r) j := by rfl

/-- Coordinate evaluation of `khatriRaoStrideSlice`. -/
@[simp, grind =] theorem khatriRaoStrideSlice_apply {m₁ m₂ n : Type*}
    (A : Matrix (m₁ × m₂) n ℝ) (r : m₂) (j : n) (i : m₁) :
    khatriRaoStrideSlice A r j i = A (i, r) j := by rfl

/-- Orthogonal scalar projection `(c ⬝ᵥ a) / (c ⬝ᵥ c)` of a vector `a : m → ℝ` onto `c : m → ℝ`. -/
noncomputable def scalarVecProj {m : Type*} [Fintype m] (a c : m → ℝ) : ℝ :=
  (c ⬝ᵥ a) / (c ⬝ᵥ c)

/-- Definitional expansion of `scalarVecProj`. -/
@[simp, grind =] theorem scalarVecProj_def {m : Type*} [Fintype m] (a c : m → ℝ) :
    scalarVecProj a c = (c ⬝ᵥ a) / (c ⬝ᵥ c) := by rfl

/-- Self dot product of a real vector equals its squared Euclidean `L²` norm `‖toLp 2 c‖ ^ 2`. -/
theorem dotProduct_self_eq_norm_toLp_sq {m : Type*} [Fintype m] (c : m → ℝ) :
    c ⬝ᵥ c = ‖toLp 2 c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Quadratic expansion of the squared Euclidean `L²` residual `‖toLp 2 (a - b • c)‖ ^ 2`. -/
theorem norm_toLp_sub_smul_sq_eq {m : Type*} [Fintype m] (a c : m → ℝ) (b : ℝ) :
    ‖toLp 2 (a - b • c)‖ ^ 2 = b ^ 2 * (c ⬝ᵥ c) - 2 * (c ⬝ᵥ a) * b + (a ⬝ᵥ a) := by
  rw [← dotProduct_self_eq_norm_toLp_sq]
  simp [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_comm a c]
  ring

/-- Completing-the-square identity on Euclidean `L²` norm for scalar vector projection when
`c ≠ 0`. -/
theorem norm_toLp_sub_smul_sq_eq_add_sq {m : Type*} [Fintype m]
    (a c : m → ℝ) (hc : c ≠ 0) (b : ℝ) :
    ‖toLp 2 (a - b • c)‖ ^ 2 =
      ‖toLp 2 (a - scalarVecProj a c • c)‖ ^ 2 +
        (b - scalarVecProj a c) ^ 2 * ‖toLp 2 c‖ ^ 2 := by
  have hc0 : c ⬝ᵥ c ≠ 0 := dotProduct_self_eq_zero.not.mpr hc
  rw [norm_toLp_sub_smul_sq_eq a c b, norm_toLp_sub_smul_sq_eq a c (scalarVecProj a c),
    ← dotProduct_self_eq_norm_toLp_sq c, scalarVecProj_def]
  field_simp [hc0]
  ring

/-- Global optimality of `scalarVecProj a c` in squared Euclidean `L²` norm for all `a, c`
(including `c = 0`) and all `b : ℝ`. -/
theorem norm_toLp_sub_scalarVecProj_sq_le {m : Type*} [Fintype m] (a c : m → ℝ) (b : ℝ) :
    ‖toLp 2 (a - scalarVecProj a c • c)‖ ^ 2 ≤ ‖toLp 2 (a - b • c)‖ ^ 2 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [norm_toLp_sub_smul_sq_eq_add_sq a c hc b]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Global optimality of `scalarVecProj a c` in unsquared Euclidean `L²` norm. -/
theorem norm_toLp_sub_scalarVecProj_le {m : Type*} [Fintype m] (a c : m → ℝ) (b : ℝ) :
    ‖toLp 2 (a - scalarVecProj a c • c)‖ ≤ ‖toLp 2 (a - b • c)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_toLp_sub_scalarVecProj_sq_le a c b)

/-- When `c ≠ 0`, `scalarVecProj a c` is the unique global minimizer of
`b ↦ ‖toLp 2 (a - b • c)‖ ^ 2`. -/
theorem norm_toLp_sub_smul_sq_eq_iff {m : Type*} [Fintype m]
    (a c : m → ℝ) (hc : c ≠ 0) (b : ℝ) :
    ‖toLp 2 (a - b • c)‖ ^ 2 = ‖toLp 2 (a - scalarVecProj a c • c)‖ ^ 2 ↔
      b = scalarVecProj a c := by
  have hc_lp : toLp 2 c ≠ 0 := fun h ↦ hc (congr_arg WithLp.ofLp h)
  have hc0 : ‖toLp 2 c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc_lp)
  rw [norm_toLp_sub_smul_sq_eq_add_sq a c hc b, add_eq_left, mul_eq_zero,
    or_iff_left hc0, sq_eq_zero_iff, sub_eq_zero]

/-- Column-block sum decomposition of `khatriRaoDecompLoss` holding `C` fixed. -/
theorem khatriRaoDecompLoss_eq_sum_block {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A B C =
      ∑ i : m₁, ∑ j : n, ‖toLp 2 (khatriRaoBlock A i j - B i j • C.col j)‖ ^ 2 := by
  simp only [khatriRaoDecompLoss_def, frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← dotProduct_self_eq_norm_toLp_sq]
  simp only [dotProduct, Matrix.sub_apply, Matrix.khatriRao_apply, Pi.sub_apply, Pi.smul_apply,
    khatriRaoBlock_apply, Matrix.col_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Stride-slice sum decomposition of `khatriRaoDecompLoss` holding `B` fixed. -/
theorem khatriRaoDecompLoss_eq_sum_strideSlice {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A B C =
      ∑ r : m₂, ∑ j : n, ‖toLp 2 (khatriRaoStrideSlice A r j - C r j • B.col j)‖ ^ 2 := by
  simp only [khatriRaoDecompLoss_def, frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← dotProduct_self_eq_norm_toLp_sq]
  simp only [dotProduct, Matrix.sub_apply, Matrix.khatriRao_apply, Pi.sub_apply, Pi.smul_apply,
    khatriRaoStrideSlice_apply, Matrix.col_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Closed-form least-squares update for `B` in two-factor Khatri–Rao decomposition holding `C`
fixed. -/
noncomputable def khatriRaoOptB {m₁ m₂ n : Type*} [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (C : Matrix m₂ n ℝ) : Matrix m₁ n ℝ :=
  Matrix.of fun i j ↦ scalarVecProj (khatriRaoBlock A i j) (C.col j)

/-- Definitional expansion of `khatriRaoOptB`. -/
theorem khatriRaoOptB_def {m₁ m₂ n : Type*} [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (C : Matrix m₂ n ℝ) :
    khatriRaoOptB A C = Matrix.of fun i j ↦ scalarVecProj (khatriRaoBlock A i j) (C.col j) := by
  rfl

/-- Entrywise evaluation of `khatriRaoOptB`. -/
@[simp, grind =] theorem khatriRaoOptB_apply {m₁ m₂ n : Type*} [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (C : Matrix m₂ n ℝ) (i : m₁) (j : n) :
    khatriRaoOptB A C i j = scalarVecProj (khatriRaoBlock A i j) (C.col j) := by rfl

/-- Closed-form least-squares update for `C` in two-factor Khatri–Rao decomposition holding `B`
fixed. -/
noncomputable def khatriRaoOptC {m₁ m₂ n : Type*} [Fintype m₁]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) : Matrix m₂ n ℝ :=
  Matrix.of fun r j ↦ scalarVecProj (khatriRaoStrideSlice A r j) (B.col j)

/-- Definitional expansion of `khatriRaoOptC`. -/
theorem khatriRaoOptC_def {m₁ m₂ n : Type*} [Fintype m₁]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) :
    khatriRaoOptC A B =
      Matrix.of fun r j ↦ scalarVecProj (khatriRaoStrideSlice A r j) (B.col j) := by rfl

/-- Entrywise evaluation of `khatriRaoOptC`. -/
@[simp, grind =] theorem khatriRaoOptC_apply {m₁ m₂ n : Type*} [Fintype m₁]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (r : m₂) (j : n) :
    khatriRaoOptC A B r j = scalarVecProj (khatriRaoStrideSlice A r j) (B.col j) := by rfl

/-- Global coordinate optimality of `khatriRaoOptB` in squared Frobenius loss holding `C` fixed. -/
theorem khatriRaoDecompLoss_khatriRaoOptB_le {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B' : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A (khatriRaoOptB A C) C ≤ khatriRaoDecompLoss A B' C := by
  rw [khatriRaoDecompLoss_eq_sum_block, khatriRaoDecompLoss_eq_sum_block]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    norm_toLp_sub_scalarVecProj_sq_le (khatriRaoBlock A i j) (C.col j) (B' i j)

/-- Global coordinate optimality of `khatriRaoOptB` in unsquared Frobenius norm
`‖B.khatriRao C - A‖` holding `C` fixed. -/
theorem norm_khatriRaoOptB_sub_le {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B' : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    ‖(khatriRaoOptB A C).khatriRao C - A‖ ≤ ‖B'.khatriRao C - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (khatriRaoDecompLoss_khatriRaoOptB_le A B' C)

/-- Global coordinate optimality of `khatriRaoOptC` in squared Frobenius loss holding `B` fixed. -/
theorem khatriRaoDecompLoss_khatriRaoOptC_le {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C' : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A B (khatriRaoOptC A B) ≤ khatriRaoDecompLoss A B C' := by
  rw [khatriRaoDecompLoss_eq_sum_strideSlice, khatriRaoDecompLoss_eq_sum_strideSlice]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦
    norm_toLp_sub_scalarVecProj_sq_le (khatriRaoStrideSlice A r j) (B.col j) (C' r j)

/-- Global coordinate optimality of `khatriRaoOptC` in unsquared Frobenius norm
`‖B.khatriRao C - A‖` holding `B` fixed. -/
theorem norm_khatriRaoOptC_sub_le {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C' : Matrix m₂ n ℝ) :
    ‖B.khatriRao (khatriRaoOptC A B) - A‖ ≤ ‖B.khatriRao C' - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (khatriRaoDecompLoss_khatriRaoOptC_le A B C')

/-- Uniqueness of `khatriRaoOptB A C` when every column of `C` is nonzero. -/
theorem khatriRaoDecompLoss_eq_khatriRaoOptB_iff {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (B' : Matrix m₁ n ℝ) {C : Matrix m₂ n ℝ}
    (hC : ∀ j : n, C.col j ≠ 0) :
    khatriRaoDecompLoss A B' C = khatriRaoDecompLoss A (khatriRaoOptB A C) C ↔
      B' = khatriRaoOptB A C := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [khatriRaoDecompLoss_eq_sum_block, khatriRaoDecompLoss_eq_sum_block] at heq
  have h1 : ∀ i ∈ (Finset.univ : Finset m₁),
      ∑ j : n, ‖toLp 2 (khatriRaoBlock A i j - khatriRaoOptB A C i j • C.col j)‖ ^ 2 =
        ∑ j : n, ‖toLp 2 (khatriRaoBlock A i j - B' i j • C.col j)‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_toLp_sub_scalarVecProj_sq_le (khatriRaoBlock A i j) (C.col j) (B' i j)).mp heq.symm
  ext i j
  have h2 := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
    norm_toLp_sub_scalarVecProj_sq_le (khatriRaoBlock A i k) (C.col k) (B' i k)).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact (norm_toLp_sub_smul_sq_eq_iff (khatriRaoBlock A i j) (C.col j) (hC j) (B' i j)).mp h2.symm

/-- Uniqueness of `khatriRaoOptC A B` when every column of `B` is nonzero. -/
theorem khatriRaoDecompLoss_eq_khatriRaoOptC_iff {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) {B : Matrix m₁ n ℝ} (hB : ∀ j : n, B.col j ≠ 0)
    (C' : Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A B C' = khatriRaoDecompLoss A B (khatriRaoOptC A B) ↔
      C' = khatriRaoOptC A B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [khatriRaoDecompLoss_eq_sum_strideSlice, khatriRaoDecompLoss_eq_sum_strideSlice] at heq
  have h1 : ∀ r ∈ (Finset.univ : Finset m₂),
      ∑ j : n, ‖toLp 2 (khatriRaoStrideSlice A r j - khatriRaoOptC A B r j • B.col j)‖ ^ 2 =
        ∑ j : n, ‖toLp 2 (khatriRaoStrideSlice A r j - C' r j • B.col j)‖ ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun r _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_toLp_sub_scalarVecProj_sq_le (khatriRaoStrideSlice A r j) (B.col j) (C' r j)).mp
      heq.symm
  ext r j
  have h2 := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
    norm_toLp_sub_scalarVecProj_sq_le (khatriRaoStrideSlice A r k) (B.col k) (C' r k)).mp
    (h1 r (Finset.mem_univ r)) j (Finset.mem_univ j)
  exact (norm_toLp_sub_smul_sq_eq_iff (khatriRaoStrideSlice A r j) (B.col j) (hB j) (C' r j)).mp
    h2.symm

/-- One full alternating least-squares iteration `(B, C) ↦ (B', C')` for two-factor low-rank
Khatri–Rao decomposition, updating `B' = khatriRaoOptB A C` and then `C' = khatriRaoOptC A B'`. -/
noncomputable def khatriRaoALSStep {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    Matrix m₁ n ℝ × Matrix m₂ n ℝ :=
  let B' := khatriRaoOptB A BC.2
  (B', khatriRaoOptC A B')

/-- Definitional expansion of `khatriRaoALSStep`. -/
theorem khatriRaoALSStep_def {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    khatriRaoALSStep A BC = (khatriRaoOptB A BC.2, khatriRaoOptC A (khatriRaoOptB A BC.2)) := by
  rfl

/-- First component of `khatriRaoALSStep A BC`. -/
@[simp, grind =] theorem khatriRaoALSStep_fst {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    (khatriRaoALSStep A BC).1 = khatriRaoOptB A BC.2 := by rfl

/-- Second component of `khatriRaoALSStep A BC`. -/
@[simp, grind =] theorem khatriRaoALSStep_snd {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    (khatriRaoALSStep A BC).2 = khatriRaoOptC A (khatriRaoOptB A BC.2) := by rfl

/-- Each two-factor Khatri–Rao ALS step monotonically decreases (or preserves)
`khatriRaoDecompLoss`. -/
theorem khatriRaoDecompLoss_khatriRaoALSStep_le {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    khatriRaoDecompLoss A (khatriRaoALSStep A BC).1 (khatriRaoALSStep A BC).2 ≤
      khatriRaoDecompLoss A BC.1 BC.2 :=
  (khatriRaoDecompLoss_khatriRaoOptC_le A (khatriRaoOptB A BC.2) BC.2).trans
    (khatriRaoDecompLoss_khatriRaoOptB_le A BC.1 BC.2)

/-- Iterates of `khatriRaoALSStep` have antitone Khatri–Rao approximation loss. -/
theorem khatriRaoDecompLoss_iterate_khatriRaoALSStep_antitone {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    Antitone fun k : ℕ ↦
      khatriRaoDecompLoss A ((khatriRaoALSStep A)^[k] BC).1 ((khatriRaoALSStep A)^[k] BC).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact khatriRaoDecompLoss_khatriRaoALSStep_le A ((khatriRaoALSStep A)^[k] BC)

/-- Objective-value convergence of two-factor Khatri–Rao ALS (`khatriRaoALSStep`). -/
theorem tendsto_khatriRaoDecompLoss_iterate_khatriRaoALSStep {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix (m₁ × m₂) n ℝ) (BC : Matrix m₁ n ℝ × Matrix m₂ n ℝ) :
    ∃ L_inf : ℝ, 0 ≤ L_inf ∧ Filter.Tendsto
      (fun k : ℕ ↦
        khatriRaoDecompLoss A ((khatriRaoALSStep A)^[k] BC).1 ((khatriRaoALSStep A)^[k] BC).2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, le_ciInf fun k ↦ khatriRaoDecompLoss_nonneg A _ _,
    tendsto_atTop_ciInf (khatriRaoDecompLoss_iterate_khatriRaoALSStep_antitone A BC) ⟨0, ?_⟩⟩
  rintro y ⟨k, rfl⟩
  exact khatriRaoDecompLoss_nonneg A _ _

/-- Strict-descent witness for `khatriRaoALSStep` on `2 × 2` matrices with nonzero columns. -/
theorem exists_khatriRaoALSStep_strict_descent :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) (B₀ C₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, B₀.col j ≠ 0) ∧ (∀ j, C₀.col j ≠ 0) ∧ 0 < khatriRaoDecompLoss A B₀ C₀ ∧
      khatriRaoDecompLoss A (khatriRaoALSStep A (B₀, C₀)).1 (khatriRaoALSStep A (B₀, C₀)).2 <
        khatriRaoDecompLoss A B₀ C₀ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 1]]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := B₁.khatriRao C₀
  have hB₀ : ∀ j, B₀.col j ≠ 0 := fun j h ↦ by
    have hjj : B₀ j j = 0 := congr_fun h j
    simp [B₀] at hjj
  have hC₀ : ∀ j, C₀.col j ≠ 0 := fun j h ↦ by
    have h0j : C₀ 0 j = 0 := congr_fun h 0
    fin_cases j <;> simp [C₀] at h0j
  have hpos : 0 < khatriRaoDecompLoss A B₀ C₀ := by
    have hne : B₀.khatriRao C₀ - A ≠ 0 := fun h ↦ by
      have h00 := congr_fun (congr_fun h (0, 0)) 0
      norm_num [A, B₀, B₁, C₀, Matrix.khatriRao_apply] at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hopt : khatriRaoDecompLoss A (khatriRaoOptB A C₀) C₀ = 0 := by
    have h0 : khatriRaoDecompLoss A B₁ C₀ = 0 := by simp [khatriRaoDecompLoss_def, A]
    exact le_antisymm ((khatriRaoDecompLoss_khatriRaoOptB_le A B₁ C₀).trans_eq h0)
      (khatriRaoDecompLoss_nonneg _ _ _)
  have hstep : khatriRaoDecompLoss A
      (khatriRaoALSStep A (B₀, C₀)).1 (khatriRaoALSStep A (B₀, C₀)).2 = 0 := by
    refine le_antisymm ?_ (khatriRaoDecompLoss_nonneg _ _ _)
    calc khatriRaoDecompLoss A (khatriRaoALSStep A (B₀, C₀)).1 (khatriRaoALSStep A (B₀, C₀)).2
        ≤ khatriRaoDecompLoss A (khatriRaoOptB A C₀) C₀ :=
          khatriRaoDecompLoss_khatriRaoOptC_le A (khatriRaoOptB A C₀) C₀
      _ = 0 := hopt
  exact ⟨A, B₀, C₀, hB₀, hC₀, hpos, hstep.symm ▸ hpos⟩

/-! ### 2. Three-Factor Cascaded Khatri–Rao Decomposition (Lemma 8) and Statement Refinements -/

/-- Three-factor cascaded Khatri–Rao objective `‖(B.khatriRao W).khatriRao C - A‖ ^ 2`. -/
noncomputable def threeFactorKhatriRaoLoss {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) : ℝ :=
  ‖(B.khatriRao W).khatriRao C - A‖ ^ 2

/-- Definitional expansion of `threeFactorKhatriRaoLoss`. -/
@[simp, grind =] theorem threeFactorKhatriRaoLoss_def {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B W C = ‖(B.khatriRao W).khatriRao C - A‖ ^ 2 := by rfl

/-- Nonnegativity of `threeFactorKhatriRaoLoss`. -/
theorem threeFactorKhatriRaoLoss_nonneg {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    0 ≤ threeFactorKhatriRaoLoss A B W C := by
  rw [threeFactorKhatriRaoLoss_def]
  exact sq_nonneg _

/-- Entrywise expansion `((B.khatriRao W).khatriRao C) ((i, r), s) j = B i j * W r j * C s j` of
the three-factor cascaded Khatri–Rao product. -/
theorem threeFactorKhatriRao_apply {m₁ κ m₂ n : Type*}
    (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) (i : m₁) (r : κ) (s : m₂) (j : n) :
    ((B.khatriRao W).khatriRao C) ((i, r), s) j = B i j * W r j * C s j := by
  simp [Matrix.khatriRao_apply]

/-- Column `j` of `(B.khatriRao W).khatriRao C` is the iterated vector Kronecker product
`vecKronecker (vecKronecker (B.col j) (W.col j)) (C.col j)`. -/
theorem threeFactorKhatriRao_col {m₁ κ m₂ n : Type*}
    (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) (j : n) :
    ((B.khatriRao W).khatriRao C).col j =
      vecKronecker (vecKronecker (B.col j) (W.col j)) (C.col j) := by
  ext ⟨⟨i, r⟩, s⟩
  simp [vecKronecker_apply, Matrix.khatriRao_apply]

/-- Column-block slice `(r, s) ↦ A ((i, r), s) j` of `A : Matrix ((m₁ × κ) × m₂) n ℝ` associated
with entry `B i j`. -/
def threeFactorSliceB {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (i : m₁) (j : n) : κ × m₂ → ℝ :=
  fun rs ↦ A ((i, rs.1), rs.2) j

/-- Definitional expansion of `threeFactorSliceB`. -/
theorem threeFactorSliceB_def {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (i : m₁) (j : n) :
    threeFactorSliceB A i j = fun rs ↦ A ((i, rs.1), rs.2) j := by rfl

/-- Evaluation of `threeFactorSliceB`. -/
@[simp, grind =] theorem threeFactorSliceB_apply {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (i : m₁) (j : n) (rs : κ × m₂) :
    threeFactorSliceB A i j rs = A ((i, rs.1), rs.2) j := by rfl

/-- Middle-factor slice `(p, s) ↦ A ((p, r), s) j` of `A : Matrix ((m₁ × κ) × m₂) n ℝ` associated
with entry `W r j`. -/
def threeFactorSliceW {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (r : κ) (j : n) : m₁ × m₂ → ℝ :=
  fun ps ↦ A ((ps.1, r), ps.2) j

/-- Definitional expansion of `threeFactorSliceW`. -/
theorem threeFactorSliceW_def {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (r : κ) (j : n) :
    threeFactorSliceW A r j = fun ps ↦ A ((ps.1, r), ps.2) j := by rfl

/-- Evaluation of `threeFactorSliceW`. -/
@[simp, grind =] theorem threeFactorSliceW_apply {m₁ κ m₂ n : Type*}
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (r : κ) (j : n) (ps : m₁ × m₂) :
    threeFactorSliceW A r j ps = A ((ps.1, r), ps.2) j := by rfl

/-- Closed-form least-squares update for `B` in the three-factor cascaded Khatri–Rao decomposition
holding `W` and `C` fixed. -/
noncomputable def threeFactorKhatriRaoOptB {m₁ κ m₂ n : Type*} [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) : Matrix m₁ n ℝ :=
  Matrix.of fun i j ↦ scalarVecProj (threeFactorSliceB A i j) ((W.khatriRao C).col j)

/-- Definitional expansion of `threeFactorKhatriRaoOptB`. -/
theorem threeFactorKhatriRaoOptB_def {m₁ κ m₂ n : Type*} [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoOptB A W C =
      Matrix.of fun i j ↦ scalarVecProj (threeFactorSliceB A i j) ((W.khatriRao C).col j) := by
  rfl

/-- Entrywise evaluation of `threeFactorKhatriRaoOptB`. -/
@[simp, grind =] theorem threeFactorKhatriRaoOptB_apply {m₁ κ m₂ n : Type*} [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) (i : m₁) (j : n) :
    threeFactorKhatriRaoOptB A W C i j =
      scalarVecProj (threeFactorSliceB A i j) ((W.khatriRao C).col j) := by rfl

/-- Closed-form least-squares update for `C` in the three-factor cascaded Khatri–Rao decomposition
holding `B` and `W` fixed, projecting onto `(B.khatriRao W).col j`. -/
noncomputable def threeFactorKhatriRaoOptC {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype κ]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) : Matrix m₂ n ℝ :=
  Matrix.of fun s j ↦ scalarVecProj (khatriRaoStrideSlice A s j) ((B.khatriRao W).col j)

/-- Definitional expansion of `threeFactorKhatriRaoOptC`. -/
theorem threeFactorKhatriRaoOptC_def {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype κ]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) :
    threeFactorKhatriRaoOptC A B W =
      Matrix.of fun s j ↦ scalarVecProj (khatriRaoStrideSlice A s j) ((B.khatriRao W).col j) := by
  rfl

/-- Entrywise evaluation of `threeFactorKhatriRaoOptC`. -/
@[simp, grind =] theorem threeFactorKhatriRaoOptC_apply {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype κ]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (W : Matrix κ n ℝ) (s : m₂) (j : n) :
    threeFactorKhatriRaoOptC A B W s j =
      scalarVecProj (khatriRaoStrideSlice A s j) ((B.khatriRao W).col j) := by rfl

/-- Closed-form least-squares update for the middle factor `W` in the three-factor cascaded
Khatri–Rao decomposition holding `B` and `C` fixed, projecting `threeFactorSliceW A r j` onto
`(B.khatriRao C).col j`. -/
noncomputable def threeFactorKhatriRaoOptW {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) : Matrix κ n ℝ :=
  Matrix.of fun r j ↦ scalarVecProj (threeFactorSliceW A r j) ((B.khatriRao C).col j)

/-- Definitional expansion of `threeFactorKhatriRaoOptW`. -/
theorem threeFactorKhatriRaoOptW_def {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoOptW A B C =
      Matrix.of fun r j ↦ scalarVecProj (threeFactorSliceW A r j) ((B.khatriRao C).col j) := by
  rfl

/-- Entrywise evaluation of `threeFactorKhatriRaoOptW`. -/
@[simp, grind =] theorem threeFactorKhatriRaoOptW_apply {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (r : κ) (j : n) :
    threeFactorKhatriRaoOptW A B C r j =
      scalarVecProj (threeFactorSliceW A r j) ((B.khatriRao C).col j) := by rfl

private theorem threeFactorKhatriRaoLoss_eq_reindexB {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B W C =
      khatriRaoDecompLoss (Matrix.reindex (Equiv.prodAssoc m₁ κ m₂) (Equiv.refl n) A)
        B (W.khatriRao C) := by
  rw [threeFactorKhatriRaoLoss_def, khatriRaoDecompLoss_def,
    ← frobenius_norm_sq_reindex (Equiv.prodAssoc m₁ κ m₂) (Equiv.refl n)]
  congr 2
  ext ⟨i, r, s⟩ j
  simp [Matrix.khatriRao_apply, mul_assoc]

private theorem threeFactorKhatriRaoLoss_eq_reindexW {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B W C =
      khatriRaoDecompLoss
        (Matrix.reindex
          ((Equiv.prodCongr (Equiv.prodComm m₁ κ) (Equiv.refl m₂)).trans (Equiv.prodAssoc κ m₁ m₂))
          (Equiv.refl n) A)
        W (B.khatriRao C) := by
  let eW := (Equiv.prodCongr (Equiv.prodComm m₁ κ) (Equiv.refl m₂)).trans (Equiv.prodAssoc κ m₁ m₂)
  rw [threeFactorKhatriRaoLoss_def, khatriRaoDecompLoss_def,
    ← frobenius_norm_sq_reindex eW (Equiv.refl n)]
  congr 2
  ext ⟨r, i, s⟩ j
  simp [eW, Matrix.khatriRao_apply]
  ring

/-- Global coordinate optimality of `threeFactorKhatriRaoOptB` in squared Frobenius loss holding
`W` and `C` fixed. -/
theorem threeFactorKhatriRaoLoss_optB_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B' : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A (threeFactorKhatriRaoOptB A W C) W C ≤
      threeFactorKhatriRaoLoss A B' W C := by
  rw [threeFactorKhatriRaoLoss_eq_reindexB, threeFactorKhatriRaoLoss_eq_reindexB]
  exact khatriRaoDecompLoss_khatriRaoOptB_le
    (Matrix.reindex (Equiv.prodAssoc m₁ κ m₂) (Equiv.refl n) A) B' (W.khatriRao C)

/-- Global coordinate optimality of `threeFactorKhatriRaoOptB` in unsquared Frobenius norm. -/
theorem norm_threeFactorKhatriRaoOptB_sub_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B' : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    ‖((threeFactorKhatriRaoOptB A W C).khatriRao W).khatriRao C - A‖ ≤
      ‖(B'.khatriRao W).khatriRao C - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (threeFactorKhatriRaoLoss_optB_le A B' W C)

/-- Global coordinate optimality of `threeFactorKhatriRaoOptC` in squared Frobenius loss holding
`B` and `W` fixed. -/
theorem threeFactorKhatriRaoLoss_optC_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C' : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B W (threeFactorKhatriRaoOptC A B W) ≤
      threeFactorKhatriRaoLoss A B W C' :=
  khatriRaoDecompLoss_khatriRaoOptC_le A (B.khatriRao W) C'

/-- Global coordinate optimality of `threeFactorKhatriRaoOptC` in unsquared Frobenius norm. -/
theorem norm_threeFactorKhatriRaoOptC_sub_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W : Matrix κ n ℝ) (C' : Matrix m₂ n ℝ) :
    ‖(B.khatriRao W).khatriRao (threeFactorKhatriRaoOptC A B W) - A‖ ≤
      ‖(B.khatriRao W).khatriRao C' - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (threeFactorKhatriRaoLoss_optC_le A B W C')

/-- Global coordinate optimality of `threeFactorKhatriRaoOptW` in squared Frobenius loss holding
`B` and `C` fixed. -/
theorem threeFactorKhatriRaoLoss_optW_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W' : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B (threeFactorKhatriRaoOptW A B C) C ≤
      threeFactorKhatriRaoLoss A B W' C := by
  rw [threeFactorKhatriRaoLoss_eq_reindexW, threeFactorKhatriRaoLoss_eq_reindexW]
  exact khatriRaoDecompLoss_khatriRaoOptB_le _ W' (B.khatriRao C)

/-- Global coordinate optimality of `threeFactorKhatriRaoOptW` in unsquared Frobenius norm. -/
theorem norm_threeFactorKhatriRaoOptW_sub_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B : Matrix m₁ n ℝ)
    (W' : Matrix κ n ℝ) (C : Matrix m₂ n ℝ) :
    ‖(B.khatriRao (threeFactorKhatriRaoOptW A B C)).khatriRao C - A‖ ≤
      ‖(B.khatriRao W').khatriRao C - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (threeFactorKhatriRaoLoss_optW_le A B W' C)

/-- Uniqueness of `threeFactorKhatriRaoOptB A W C` when `W` and `C` have nonzero columns. -/
theorem threeFactorKhatriRaoLoss_eq_optB_iff {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) (B' : Matrix m₁ n ℝ)
    {W : Matrix κ n ℝ} {C : Matrix m₂ n ℝ}
    (hW : ∀ j : n, W.col j ≠ 0) (hC : ∀ j : n, C.col j ≠ 0) :
    threeFactorKhatriRaoLoss A B' W C =
        threeFactorKhatriRaoLoss A (threeFactorKhatriRaoOptB A W C) W C ↔
      B' = threeFactorKhatriRaoOptB A W C := by
  rw [threeFactorKhatriRaoLoss_eq_reindexB, threeFactorKhatriRaoLoss_eq_reindexB]
  exact khatriRaoDecompLoss_eq_khatriRaoOptB_iff _ B' fun j ↦ by
    rw [khatriRao_col]; exact vecKronecker_ne_zero (hW j) (hC j)

/-- Uniqueness of `threeFactorKhatriRaoOptC A B W` when `B` and `W` have nonzero columns. -/
theorem threeFactorKhatriRaoLoss_eq_optC_iff {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) {B : Matrix m₁ n ℝ} {W : Matrix κ n ℝ}
    (hB : ∀ j : n, B.col j ≠ 0) (hW : ∀ j : n, W.col j ≠ 0) (C' : Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A B W C' =
        threeFactorKhatriRaoLoss A B W (threeFactorKhatriRaoOptC A B W) ↔
      C' = threeFactorKhatriRaoOptC A B W :=
  khatriRaoDecompLoss_eq_khatriRaoOptC_iff A (fun j ↦ by
    rw [khatriRao_col]; exact vecKronecker_ne_zero (hB j) (hW j)) C'

/-- Uniqueness of `threeFactorKhatriRaoOptW A B C` when `B` and `C` have nonzero columns. -/
theorem threeFactorKhatriRaoLoss_eq_optW_iff {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ) {B : Matrix m₁ n ℝ} (W' : Matrix κ n ℝ)
    {C : Matrix m₂ n ℝ} (hB : ∀ j : n, B.col j ≠ 0) (hC : ∀ j : n, C.col j ≠ 0) :
    threeFactorKhatriRaoLoss A B W' C =
        threeFactorKhatriRaoLoss A B (threeFactorKhatriRaoOptW A B C) C ↔
      W' = threeFactorKhatriRaoOptW A B C := by
  rw [threeFactorKhatriRaoLoss_eq_reindexW, threeFactorKhatriRaoLoss_eq_reindexW]
  exact khatriRaoDecompLoss_eq_khatriRaoOptB_iff _ W' fun j ↦ by
    rw [khatriRao_col]; exact vecKronecker_ne_zero (hB j) (hC j)

/-- One full three-factor alternating least-squares cycle `(B, W, C) ↦ (B', W', C')`,
sequentially updating `B' = threeFactorKhatriRaoOptB A W C`, `W' = threeFactorKhatriRaoOptW A B' C`,
and `C' = threeFactorKhatriRaoOptC A B' W'`. -/
noncomputable def threeFactorKhatriRaoALSStep {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ :=
  let B' := threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2
  let W' := threeFactorKhatriRaoOptW A B' BWC.2.2
  (B', W', threeFactorKhatriRaoOptC A B' W')

/-- Definitional expansion of `threeFactorKhatriRaoALSStep`. -/
theorem threeFactorKhatriRaoALSStep_def {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    threeFactorKhatriRaoALSStep A BWC =
      (let B' := threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2
       let W' := threeFactorKhatriRaoOptW A B' BWC.2.2
       (B', W', threeFactorKhatriRaoOptC A B' W')) := by rfl

/-- First factor `B'` of `threeFactorKhatriRaoALSStep A BWC`. -/
@[simp, grind =] theorem threeFactorKhatriRaoALSStep_fst {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    (threeFactorKhatriRaoALSStep A BWC).1 =
      threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2 := by rfl

/-- Middle factor `W'` of `threeFactorKhatriRaoALSStep A BWC`. -/
@[simp, grind =] theorem threeFactorKhatriRaoALSStep_snd_fst {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    (threeFactorKhatriRaoALSStep A BWC).2.1 =
      threeFactorKhatriRaoOptW A (threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2) BWC.2.2 := by rfl

/-- Third factor `C'` of `threeFactorKhatriRaoALSStep A BWC`. -/
@[simp, grind =] theorem threeFactorKhatriRaoALSStep_snd_snd {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    (threeFactorKhatriRaoALSStep A BWC).2.2 =
      threeFactorKhatriRaoOptC A
        (threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2)
        (threeFactorKhatriRaoOptW A (threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2) BWC.2.2) := by rfl

/-- Each three-factor cascaded Khatri–Rao ALS cycle monotonically decreases (or preserves)
`threeFactorKhatriRaoLoss`. -/
theorem threeFactorKhatriRaoLoss_threeFactorKhatriRaoALSStep_le {m₁ κ m₂ n : Type*}
    [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    threeFactorKhatriRaoLoss A
        (threeFactorKhatriRaoALSStep A BWC).1
        (threeFactorKhatriRaoALSStep A BWC).2.1
        (threeFactorKhatriRaoALSStep A BWC).2.2 ≤
      threeFactorKhatriRaoLoss A BWC.1 BWC.2.1 BWC.2.2 := by
  let B' := threeFactorKhatriRaoOptB A BWC.2.1 BWC.2.2
  let W' := threeFactorKhatriRaoOptW A B' BWC.2.2
  calc threeFactorKhatriRaoLoss A B' W' (threeFactorKhatriRaoOptC A B' W')
      ≤ threeFactorKhatriRaoLoss A B' W' BWC.2.2 :=
        threeFactorKhatriRaoLoss_optC_le A B' W' BWC.2.2
    _ ≤ threeFactorKhatriRaoLoss A B' BWC.2.1 BWC.2.2 :=
        threeFactorKhatriRaoLoss_optW_le A B' BWC.2.1 BWC.2.2
    _ ≤ threeFactorKhatriRaoLoss A BWC.1 BWC.2.1 BWC.2.2 :=
        threeFactorKhatriRaoLoss_optB_le A BWC.1 BWC.2.1 BWC.2.2

/-- Iterates of `threeFactorKhatriRaoALSStep` have antitone approximation loss. -/
theorem threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep_antitone
    {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    Antitone fun k : ℕ ↦
      threeFactorKhatriRaoLoss A
        ((threeFactorKhatriRaoALSStep A)^[k] BWC).1
        ((threeFactorKhatriRaoALSStep A)^[k] BWC).2.1
        ((threeFactorKhatriRaoALSStep A)^[k] BWC).2.2 :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact threeFactorKhatriRaoLoss_threeFactorKhatriRaoALSStep_le A
      ((threeFactorKhatriRaoALSStep A)^[k] BWC)

/-- Objective-value convergence of three-factor cascaded Khatri–Rao ALS
(`threeFactorKhatriRaoALSStep`). -/
theorem tendsto_threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep
    {m₁ κ m₂ n : Type*} [Fintype m₁] [Fintype κ] [Fintype m₂] [Fintype n]
    (A : Matrix ((m₁ × κ) × m₂) n ℝ)
    (BWC : Matrix m₁ n ℝ × Matrix κ n ℝ × Matrix m₂ n ℝ) :
    ∃ L_inf : ℝ, 0 ≤ L_inf ∧ Filter.Tendsto
      (fun k : ℕ ↦
        threeFactorKhatriRaoLoss A
          ((threeFactorKhatriRaoALSStep A)^[k] BWC).1
          ((threeFactorKhatriRaoALSStep A)^[k] BWC).2.1
          ((threeFactorKhatriRaoALSStep A)^[k] BWC).2.2)
      Filter.atTop (nhds L_inf) := by
  refine ⟨_, le_ciInf fun k ↦ threeFactorKhatriRaoLoss_nonneg A _ _ _,
    tendsto_atTop_ciInf
      (threeFactorKhatriRaoLoss_iterate_threeFactorKhatriRaoALSStep_antitone A BWC) ⟨0, ?_⟩⟩
  rintro y ⟨k, rfl⟩
  exact threeFactorKhatriRaoLoss_nonneg A _ _ _

/-- Strict-descent witness for `threeFactorKhatriRaoALSStep` on `2 × 2` factors with nonzero
columns. -/
theorem exists_threeFactorKhatriRaoALSStep_strict_descent :
    ∃ (A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ) (B₀ W₀ C₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j, B₀.col j ≠ 0) ∧ (∀ j, W₀.col j ≠ 0) ∧ (∀ j, C₀.col j ≠ 0) ∧
      0 < threeFactorKhatriRaoLoss A B₀ W₀ C₀ ∧
      threeFactorKhatriRaoLoss A
          (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).1
          (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).2.1
          (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).2.2 <
        threeFactorKhatriRaoLoss A B₀ W₀ C₀ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 1]]
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ := (B₁.khatriRao W₀).khatriRao C₀
  have hB₀ : ∀ j, B₀.col j ≠ 0 := fun j h ↦ by
    have hjj : B₀ j j = 0 := congr_fun h j
    simp [B₀] at hjj
  have hW₀ : ∀ j, W₀.col j ≠ 0 := fun j h ↦ by
    have h0j : W₀ 0 j = 0 := congr_fun h 0
    fin_cases j <;> simp [W₀] at h0j
  have hC₀ : ∀ j, C₀.col j ≠ 0 := fun j h ↦ by
    have h0j : C₀ 0 j = 0 := congr_fun h 0
    fin_cases j <;> simp [C₀] at h0j
  have hpos : 0 < threeFactorKhatriRaoLoss A B₀ W₀ C₀ := by
    have hne : (B₀.khatriRao W₀).khatriRao C₀ - A ≠ 0 := fun h ↦ by
      have h00 := congr_fun (congr_fun h ((0, 0), 0)) 0
      norm_num [A, B₀, B₁, W₀, C₀, Matrix.khatriRao_apply] at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hoptB : threeFactorKhatriRaoLoss A (threeFactorKhatriRaoOptB A W₀ C₀) W₀ C₀ = 0 := by
    have h0 : threeFactorKhatriRaoLoss A B₁ W₀ C₀ = 0 := by simp [threeFactorKhatriRaoLoss_def, A]
    exact le_antisymm ((threeFactorKhatriRaoLoss_optB_le A B₁ W₀ C₀).trans_eq h0)
      (threeFactorKhatriRaoLoss_nonneg _ _ _ _)
  have hstep : threeFactorKhatriRaoLoss A
      (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).1
      (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).2.1
      (threeFactorKhatriRaoALSStep A (B₀, W₀, C₀)).2.2 = 0 := by
    refine le_antisymm ?_ (threeFactorKhatriRaoLoss_nonneg _ _ _ _)
    let B' := threeFactorKhatriRaoOptB A W₀ C₀
    let W' := threeFactorKhatriRaoOptW A B' C₀
    calc threeFactorKhatriRaoLoss A B' W' (threeFactorKhatriRaoOptC A B' W')
        ≤ threeFactorKhatriRaoLoss A B' W' C₀ := threeFactorKhatriRaoLoss_optC_le A B' W' C₀
      _ ≤ threeFactorKhatriRaoLoss A B' W₀ C₀ := threeFactorKhatriRaoLoss_optW_le A B' W₀ C₀
      _ = 0 := hoptB
  exact ⟨A, B₀, W₀, C₀, hB₀, hW₀, hC₀, hpos, hstep.symm ▸ hpos⟩

/-- Counterexample on `2 × 2` factor matrices with nonzero columns showing that for an exact target
`A = (B.khatriRao W).khatriRao C₀`, `threeFactorKhatriRaoOptC A B W` achieves zero loss, whereas
projecting onto `(B.khatriRao C₀).col j` in place of `(B.khatriRao W).col j` yields strictly
positive loss. -/
theorem exists_threeFactorKhatriRao_paperC_not_optimal :
    ∃ (B W C₀ : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ),
      (∀ j, B.col j ≠ 0) ∧ (∀ j, W.col j ≠ 0) ∧ (∀ j, C₀.col j ≠ 0) ∧
      A = (B.khatriRao W).khatriRao C₀ ∧
      threeFactorKhatriRaoLoss A B W (threeFactorKhatriRaoOptC A B W) = 0 ∧
      0 < threeFactorKhatriRaoLoss A B W
        (Matrix.of fun s j ↦
          scalarVecProj (khatriRaoStrideSlice A s j) ((B.khatriRao C₀).col j)) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s _ ↦ if s = 0 then 0 else 1
  let A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ := (B.khatriRao W).khatriRao C₀
  have hB : ∀ j, B.col j ≠ 0 := fun j h ↦ one_ne_zero (congr_fun h 0)
  have hW : ∀ j, W.col j ≠ 0 := fun j h ↦ one_ne_zero (congr_fun h 0)
  have hC₀ : ∀ j, C₀.col j ≠ 0 := fun j h ↦ one_ne_zero (congr_fun h 1)
  have hloss0 : threeFactorKhatriRaoLoss A B W C₀ = 0 := by simp [threeFactorKhatriRaoLoss_def, A]
  have hOpt0 : threeFactorKhatriRaoLoss A B W (threeFactorKhatriRaoOptC A B W) = 0 :=
    le_antisymm ((threeFactorKhatriRaoLoss_optC_le A B W C₀).trans_eq hloss0) (sq_nonneg _)
  let Cp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s j ↦
    scalarVecProj (khatriRaoStrideSlice A s j) ((B.khatriRao C₀).col j)
  have hCp_zero : ∀ s j, Cp s j = 0 := fun s j ↦ by
    have hdot : (B.khatriRao C₀).col j ⬝ᵥ khatriRaoStrideSlice A s j = 0 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.col_apply,
        Matrix.khatriRao_apply, khatriRaoStrideSlice_apply, A, B, W, C₀, Matrix.of_apply]
      norm_num
    simp [Cp, scalarVecProj_def, hdot]
  have hCp_pos : 0 < threeFactorKhatriRaoLoss A B W Cp := by
    have hne : (B.khatriRao W).khatriRao Cp - A ≠ 0 := fun h ↦ by
      have hval : ((B.khatriRao W).khatriRao Cp - A) ((0, 0), 1) 0 = 0 :=
        congr_fun (congr_fun h ((0, 0), 1)) 0
      simp only [Matrix.sub_apply, Matrix.khatriRao_apply, hCp_zero, mul_zero, A, B, W, C₀,
        Matrix.of_apply] at hval
      norm_num at hval
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact ⟨B, W, C₀, A, hB, hW, hC₀, rfl, hOpt0, hCp_pos⟩

/-- Counterexample on `m₁ = n = m₂ = N = 2` (with lexicographically flattened `Fin 8` row space
`e : ((Fin 2 × Fin 2) × Fin 2) ≃ Fin 8`) refuting Lemma 8's printed index set
`I_s = {(j : j + m₂ - 1), (j + n : j + n + m₂ - 1), ...}` (in 0-based indexing,
`(p, s) ↦ j + p * 2 + s`) for updating `W`: for an exact target
`A = (B.khatriRao W₀).khatriRao C` with nonzero factor columns, `threeFactorKhatriRaoOptW A B C`
achieves zero loss, whereas slicing the flattened matrix `A_flat` along `I_s` yields strictly
positive loss. -/
theorem exists_threeFactorKhatriRao_paperIs_wrong :
    ∃ (B W₀ C : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ)
      (A_flat : Matrix (Fin 8) (Fin 2) ℝ),
      let e : ((Fin 2 × Fin 2) × Fin 2) ≃ Fin 8 :=
        (Equiv.prodCongrLeft fun _ ↦ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans
          finProdFinEquiv
      (∀ j, B.col j ≠ 0) ∧ (∀ j, W₀.col j ≠ 0) ∧ (∀ j, C.col j ≠ 0) ∧
      A = (B.khatriRao W₀).khatriRao C ∧
      A_flat = Matrix.reindex e (Equiv.refl (Fin 2)) A ∧
      threeFactorKhatriRaoLoss A B (threeFactorKhatriRaoOptW A B C) C = 0 ∧
      0 < threeFactorKhatriRaoLoss A B
        (Matrix.of fun _ rj ↦
          scalarVecProj
            (fun ps : Fin 2 × Fin 2 ↦
              A_flat ⟨rj.1 + ps.1.1 * 2 + ps.2.1, by omega⟩ rj)
            ((B.khatriRao C).col rj)) C := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let A : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2) ℝ := (B.khatriRao W₀).khatriRao C
  let e : ((Fin 2 × Fin 2) × Fin 2) ≃ Fin 8 :=
    (Equiv.prodCongrLeft fun _ ↦ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans finProdFinEquiv
  let A_flat : Matrix (Fin 8) (Fin 2) ℝ := Matrix.reindex e (Equiv.refl (Fin 2)) A
  have hB : ∀ j, B.col j ≠ 0 := fun j h ↦ one_ne_zero (congr_fun h 0)
  have hW₀ : ∀ j, W₀.col j ≠ 0 := fun j h ↦ by
    have hjj : W₀ j j = 0 := congr_fun h j
    simp [W₀] at hjj
  have hC : ∀ j, C.col j ≠ 0 := fun j h ↦ one_ne_zero (congr_fun h 0)
  have hloss0 : threeFactorKhatriRaoLoss A B W₀ C = 0 := by simp [threeFactorKhatriRaoLoss_def, A]
  have hOpt0 : threeFactorKhatriRaoLoss A B (threeFactorKhatriRaoOptW A B C) C = 0 :=
    le_antisymm ((threeFactorKhatriRaoLoss_optW_le A B W₀ C).trans_eq hloss0) (sq_nonneg _)
  let Wp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦
    scalarVecProj
      (fun ps : Fin 2 × Fin 2 ↦ A_flat ⟨j.1 + ps.1.1 * 2 + ps.2.1, by omega⟩ j)
      ((B.khatriRao C).col j)
  have hWp00 : Wp 0 0 = 1 / 2 := by
    have hnum : ((B.khatriRao C).col 0) ⬝ᵥ (fun ps : Fin 2 × Fin 2 ↦
        A_flat ⟨(0 : Fin 2).1 + ps.1.1 * 2 + ps.2.1, by omega⟩ 0) = 2 := by
      have h0 : A_flat 0 0 = 1 := by
        have he0 : e.symm 0 = ((0, 0), 0) := by decide
        simp [A_flat, A, B, W₀, C, he0]
      have h1 : A_flat 1 0 = 1 := by
        have he1 : e.symm 1 = ((0, 0), 1) := by decide
        simp [A_flat, A, B, W₀, C, he1]
      have h2 : A_flat 2 0 = 0 := by
        have he2 : e.symm 2 = ((0, 1), 0) := by decide
        simp [A_flat, A, B, W₀, C, he2]
      have h3 : A_flat 3 0 = 0 := by
        have he3 : e.symm 3 = ((0, 1), 1) := by decide
        simp [A_flat, A, B, W₀, C, he3]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.col_apply,
        Matrix.khatriRao_apply, B, C, Matrix.of_apply, one_mul]
      change A_flat 0 0 + A_flat 1 0 + (A_flat 2 0 + A_flat 3 0) = 2
      rw [h0, h1, h2, h3]
      norm_num
    have hden : (B.khatriRao C).col 0 ⬝ᵥ (B.khatriRao C).col 0 = 4 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.col_apply,
        Matrix.khatriRao_apply, B, C, Matrix.of_apply]
      norm_num
    simp only [Wp, Matrix.of_apply, scalarVecProj_def]
    rw [hnum, hden]
    norm_num
  have hWp_pos : 0 < threeFactorKhatriRaoLoss A B Wp C := by
    have hne : (B.khatriRao Wp).khatriRao C - A ≠ 0 := fun h ↦ by
      have h00 : ((B.khatriRao Wp).khatriRao C - A) ((0, 0), 0) 0 = 0 :=
        congr_fun (congr_fun h ((0, 0), 0)) 0
      simp only [Matrix.sub_apply, Matrix.khatriRao_apply, hWp00, A, B, W₀, C,
        Matrix.of_apply, Matrix.one_apply_eq] at h00
      norm_num at h00
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact ⟨B, W₀, C, A, A_flat, hB, hW₀, hC, rfl, rfl, hOpt0, hWp_pos⟩

/-! ### 3. Multi-Factor Cascaded Khatri–Rao Decomposition on `Matrix.piKhatriRao` -/

/-- Product vector `rest ↦ ∏ t : {t // t ≠ t₀}, F t.1 (rest t) j` of the `j`-th columns of all
factors complementary to mode `t₀` in a multi-factor Khatri–Rao family `F`. -/
def piKhatriRaoComplVec {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {n : Type*}
    (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) (j : n) : (∀ t : {t // t ≠ t₀}, α t.1) → ℝ :=
  fun rest ↦ ∏ t : {t // t ≠ t₀}, F t.1 (rest t) j

/-- Definitional expansion of `piKhatriRaoComplVec`. -/
theorem piKhatriRaoComplVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {n : Type*} (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) (j : n) :
    piKhatriRaoComplVec F t₀ j = fun rest ↦ ∏ t : {t // t ≠ t₀}, F t.1 (rest t) j := by rfl

/-- Evaluation of `piKhatriRaoComplVec`. -/
@[simp, grind =] theorem piKhatriRaoComplVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {n : Type*} (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) (j : n)
    (rest : ∀ t : {t // t ≠ t₀}, α t.1) :
    piKhatriRaoComplVec F t₀ j rest = ∏ t : {t // t ≠ t₀}, F t.1 (rest t) j := by rfl

/-- Slice of `A : Matrix (∀ t, α t) n ℝ` fixing coordinate `t₀` to `r : α t₀` at column `j : n`.
-/
def piKhatriRaoSlice {ι : Type*} [DecidableEq ι] {α : ι → Type*} {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (t₀ : ι) (r : α t₀) (j : n) :
    (∀ t : {t // t ≠ t₀}, α t.1) → ℝ :=
  fun rest ↦ A ((Equiv.piSplitAt t₀ α).symm (r, rest)) j

/-- Definitional expansion of `piKhatriRaoSlice`. -/
theorem piKhatriRaoSlice_def {ι : Type*} [DecidableEq ι] {α : ι → Type*} {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (t₀ : ι) (r : α t₀) (j : n) :
    piKhatriRaoSlice A t₀ r j =
      fun rest ↦ A ((Equiv.piSplitAt t₀ α).symm (r, rest)) j := by rfl

/-- Evaluation of `piKhatriRaoSlice`. -/
@[simp, grind =] theorem piKhatriRaoSlice_apply {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {n : Type*} (A : Matrix (∀ t, α t) n ℝ) (t₀ : ι) (r : α t₀) (j : n)
    (rest : ∀ t : {t // t ≠ t₀}, α t.1) :
    piKhatriRaoSlice A t₀ r j rest = A ((Equiv.piSplitAt t₀ α).symm (r, rest)) j := by rfl

/-- Closed-form coordinate least-squares update for mode `t₀` in a multi-factor cascaded Khatri–Rao
decomposition `Matrix.piKhatriRao F` of `A : Matrix (∀ t, α t) n ℝ`. -/
noncomputable def piKhatriRaoOptFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) : Matrix (α t₀) n ℝ :=
  Matrix.of fun r j ↦ scalarVecProj (piKhatriRaoSlice A t₀ r j) (piKhatriRaoComplVec F t₀ j)

/-- Definitional expansion of `piKhatriRaoOptFactor`. -/
theorem piKhatriRaoOptFactor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) :
    piKhatriRaoOptFactor A F t₀ = Matrix.of fun r j ↦
      scalarVecProj (piKhatriRaoSlice A t₀ r j) (piKhatriRaoComplVec F t₀ j) := by rfl

/-- Entrywise evaluation of `piKhatriRaoOptFactor`. -/
@[simp, grind =] theorem piKhatriRaoOptFactor_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) (r : α t₀) (j : n) :
    piKhatriRaoOptFactor A F t₀ r j =
      scalarVecProj (piKhatriRaoSlice A t₀ r j) (piKhatriRaoComplVec F t₀ j) := by rfl

/-- Splitting mode `t₀` via `Equiv.piSplitAt t₀ α` identifies `Matrix.piKhatriRao` of a
single-mode update `Function.update F t₀ G` with the two-factor Khatri–Rao product of `G` and the
complementary `Matrix.piKhatriRao`. -/
theorem piKhatriRao_update_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {n : Type*}
    (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) (G : Matrix (α t₀) n ℝ) :
    Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n)
        (Matrix.piKhatriRao (Function.update F t₀ G)) =
      G.khatriRao (Matrix.piKhatriRao fun t : {t // t ≠ t₀} ↦ F t.1) := by
  ext ⟨r, rest⟩ j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Matrix.piKhatriRao_apply, Matrix.khatriRao_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ t₀]
  congr 1
  · simp [Equiv.piSplitAt_symm_apply]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Equiv.piSplitAt_symm_apply, t.2]

private theorem piKhatriRaoOptFactor_eq_khatriRaoOptB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*}
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι) :
    piKhatriRaoOptFactor A F t₀ =
      khatriRaoOptB (Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n) A)
        (Matrix.piKhatriRao fun t : {t // t ≠ t₀} ↦ F t.1) := by
  ext r j
  simp only [piKhatriRaoOptFactor_apply, khatriRaoOptB_apply]
  congr 1

private theorem norm_piKhatriRao_update_sub_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*} [Fintype n]
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι)
    (H : Matrix (α t₀) n ℝ) :
    ‖Matrix.piKhatriRao (Function.update F t₀ H) - A‖ ^ 2 =
      khatriRaoDecompLoss (Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n) A) H
        (Matrix.piKhatriRao fun t : {t // t ≠ t₀} ↦ F t.1) := by
  rw [← frobenius_norm_sq_reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n), khatriRaoDecompLoss_def]
  congr 2
  calc Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n)
        (Matrix.piKhatriRao (Function.update F t₀ H) - A)
      = Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n)
          (Matrix.piKhatriRao (Function.update F t₀ H)) -
        Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n) A := by rfl
    _ = H.khatriRao (Matrix.piKhatriRao fun t : {t // t ≠ t₀} ↦ F t.1) -
        Matrix.reindex (Equiv.piSplitAt t₀ α) (Equiv.refl n) A := by
          rw [piKhatriRao_update_reindex]

/-- Global coordinate optimality of `piKhatriRaoOptFactor A F t₀` in squared Frobenius loss for any
factor family `F` and replacement factor `G : Matrix (α t₀) n ℝ`. -/
theorem norm_piKhatriRaoOptFactor_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*} [Fintype n]
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι)
    (G : Matrix (α t₀) n ℝ) :
    ‖Matrix.piKhatriRao (Function.update F t₀ (piKhatriRaoOptFactor A F t₀)) - A‖ ^ 2 ≤
      ‖Matrix.piKhatriRao (Function.update F t₀ G) - A‖ ^ 2 := by
  rw [norm_piKhatriRao_update_sub_sq_eq, norm_piKhatriRao_update_sub_sq_eq,
    piKhatriRaoOptFactor_eq_khatriRaoOptB]
  exact khatriRaoDecompLoss_khatriRaoOptB_le _ G _

/-- Global coordinate optimality of `piKhatriRaoOptFactor A F t₀` in unsquared Frobenius norm for
multi-factor cascaded Khatri–Rao decomposition. -/
theorem norm_piKhatriRaoOptFactor_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*} [Fintype n]
    (A : Matrix (∀ t, α t) n ℝ) (F : ∀ t, Matrix (α t) n ℝ) (t₀ : ι)
    (G : Matrix (α t₀) n ℝ) :
    ‖Matrix.piKhatriRao (Function.update F t₀ (piKhatriRaoOptFactor A F t₀)) - A‖ ≤
      ‖Matrix.piKhatriRao (Function.update F t₀ G) - A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_piKhatriRaoOptFactor_sub_sq_le A F t₀ G)

/-- Uniqueness of `piKhatriRaoOptFactor A F t₀` when every complementary factor `F t` (`t ≠ t₀`)
has no zero columns. -/
theorem norm_piKhatriRao_sub_eq_optFactor_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {n : Type*} [Fintype n]
    (A : Matrix (∀ t, α t) n ℝ) {F : ∀ t, Matrix (α t) n ℝ} (t₀ : ι)
    (hF : ∀ t, t ≠ t₀ → ∀ j : n, (F t).col j ≠ 0) (G : Matrix (α t₀) n ℝ) :
    ‖Matrix.piKhatriRao (Function.update F t₀ G) - A‖ ^ 2 =
        ‖Matrix.piKhatriRao (Function.update F t₀ (piKhatriRaoOptFactor A F t₀)) - A‖ ^ 2 ↔
      G = piKhatriRaoOptFactor A F t₀ := by
  have hcol : ∀ j : n, (Matrix.piKhatriRao fun t : {t // t ≠ t₀} ↦ F t.1).col j ≠ 0 := by
    intro j hzero
    classical
    let rest : ∀ t : {t // t ≠ t₀}, α t.1 :=
      fun t ↦ Classical.choose (Function.ne_iff.mp (hF t.1 t.2 j))
    have hprod : ∏ t : {t // t ≠ t₀}, F t.1 (rest t) j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ ↦
        Classical.choose_spec (Function.ne_iff.mp (hF t.1 t.2 j))
    exact hprod (by simpa [Matrix.col_apply, Matrix.piKhatriRao_apply] using congr_fun hzero rest)
  rw [norm_piKhatriRao_update_sub_sq_eq, norm_piKhatriRao_update_sub_sq_eq,
    piKhatriRaoOptFactor_eq_khatriRaoOptB]
  exact khatriRaoDecompLoss_eq_khatriRaoOptB_iff _ G hcol

end Papers.arxiv_2408_05883
