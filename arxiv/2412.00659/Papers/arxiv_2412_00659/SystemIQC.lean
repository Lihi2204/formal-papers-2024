module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00659.LinearSystems
public import Papers.arxiv_2412_00659.Preliminaries
public import Papers.arxiv_2412_00659.SmallGain

/-!
# Dynamical System Reformulation and Nonlinear Sector Inequalities

This module formalizes under standard Lean axioms Section 3.1 and the upper/lower quadratic
inequalities of Section 3.2 of `arXiv:2412.00659v1`:
the two-block Euclidean decomposition and two-block diagonal matrix calculus, the coordinate-shifted
dynamical system representation $[P, K]$ of the single-loop bilevel algorithm, and the upper- and
lower-level integral quadratic constraints (IQCs) for the nonlinear feedback operator $\phi$.

## Main declarations

* Two-block Euclidean decomposition and two-block diagonal matrices:
  `blockFst`, `blockSnd`, `blockJoin`, `inner_blockJoin`, `norm_sq_blockJoin`, `twoBlockDiagMat`,
  `toEuclideanLin_twoBlockDiagMat_blockJoin`, `twoBlockDiagMat_mul_twoBlockDiagMat`,
  `norm_toEuclideanLin_twoBlockDiagMat_le`, `twoBlockDiagLTI_A`, `twoBlockDiagLTI_B`.
* Shifted state, nonlinear feedback map $\phi$, and plant $P$:
  `statePoint`, `stateIter`, `controlPhi1`, `controlPhi2`, `controlPhi`, `bilevelPlant`,
  `controlPhi1_zero`, `controlPhi2_zero`, `controlPhi_zero`, `stateIter_succ`,
  `isWellPosed_bilevelPlant`, `closedLoopState_bilevelPlant_eq_stateIter`.
* Upper- and lower-level quadratic inequalities:
  `upper_iqc_1`, `upper_iqc_2`, `upper_iqc`, `lower_iqc_1`, `lower_iqc_2`, `lower_iqc`,
  `controlPhi1_inner_ge`, `controlPhi1_inner_ge_sharp`, `controlPhi1_norm_sq_le`,
  `controlPhi2_inner_ge`, `controlPhi2_inner_ge_sharp`, `controlPhi2_norm_sq_le`.

## Source correspondence

* `main.tex`, Section 3.1 (`\eqref{equ:state_def}`,
  `\eqref{equ:control_inputs}`, `\eqref{equ:update_process_modified}`, `\eqref{eqn:system_P}`):
  `statePoint`, `stateIter`, `controlPhi1`, `controlPhi2`, `controlPhi`, `bilevelPlant`,
  `stateIter_succ`, `isWellPosed_bilevelPlant`, `closedLoopState_bilevelPlant_eq_stateIter`.
* `main.tex`, Section 3.2: `upper_iqc_1`, `upper_iqc_2`, `upper_iqc`, `lower_iqc_1`,
  `lower_iqc_2`, `lower_iqc`, `controlPhi1_inner_ge`, `controlPhi1_norm_sq_le`,
  `controlPhi2_inner_ge`, `controlPhi2_norm_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00659

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Two-Block Euclidean Decomposition and Two-Block Diagonal Matrices -/

section BlockDecomposition

/-- First $m$-dimensional Euclidean block projection on `EuclideanSpace ℝ (Fin (m + n))`. -/
def blockFst {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd n i)

/-- Defining formula for `blockFst`. -/
theorem blockFst_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst x = WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd n i) := rfl

/-- Coordinate evaluation of `blockFst`. -/
@[simp, grind =]
lemma blockFst_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) (i : Fin m) :
    blockFst x i = x (Fin.castAdd n i) := rfl

/-- Second $n$-dimensional Euclidean block projection on `EuclideanSpace ℝ (Fin (m + n))`. -/
def blockSnd {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ x (Fin.natAdd m j)

/-- Defining formula for `blockSnd`. -/
theorem blockSnd_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd x = WithLp.toLp 2 fun j : Fin n ↦ x (Fin.natAdd m j) := rfl

/-- Coordinate evaluation of `blockSnd`. -/
@[simp, grind =]
lemma blockSnd_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    blockSnd x j = x (Fin.natAdd m j) := rfl

/-- Concatenation of blocks `x₁ : EuclideanSpace ℝ (Fin m)` and `x₂ : EuclideanSpace ℝ (Fin n)`
into `EuclideanSpace ℝ (Fin (m + n))`. -/
def blockJoin {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 fun k : Fin (m + n) ↦
    if h : (k : ℕ) < m then x₁ ⟨k, h⟩ else x₂ ⟨(k : ℕ) - m, by omega⟩

/-- Defining formula for `blockJoin`. -/
theorem blockJoin_def {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n)) :
    blockJoin x₁ x₂ = WithLp.toLp 2 fun k : Fin (m + n) ↦
      if h : (k : ℕ) < m then x₁ ⟨k, h⟩ else x₂ ⟨(k : ℕ) - m, by omega⟩ := rfl

/-- Coordinate evaluation of `blockJoin`. -/
@[simp, grind =]
lemma blockJoin_apply {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n))
    (k : Fin (m + n)) :
    blockJoin x₁ x₂ k =
      if h : (k : ℕ) < m then x₁ ⟨k, h⟩ else x₂ ⟨(k : ℕ) - m, by omega⟩ := rfl

/-- Coordinate evaluation of `blockJoin` on the first block `Fin.castAdd n i`. -/
theorem blockJoin_castAdd {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : blockJoin x₁ x₂ (Fin.castAdd n i) = x₁ i := by
  simp [blockJoin_apply, i.isLt]

/-- Coordinate evaluation of `blockJoin` on the second block `Fin.natAdd m j`. -/
theorem blockJoin_natAdd {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : blockJoin x₁ x₂ (Fin.natAdd m j) = x₂ j := by
  simp [blockJoin_apply]

/-- First projection of `blockJoin x₁ x₂`. -/
@[simp, grind =]
lemma blockFst_blockJoin {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) : blockFst (blockJoin x₁ x₂) = x₁ := by
  ext i; simp

/-- Second projection of `blockJoin x₁ x₂`. -/
@[simp, grind =]
lemma blockSnd_blockJoin {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) : blockSnd (blockJoin x₁ x₂) = x₂ := by
  ext j; simp

/-- Reconstruction of `x` from `blockFst x` and `blockSnd x`. -/
@[simp, grind =]
lemma blockJoin_blockFst_blockSnd {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockJoin (blockFst x) (blockSnd x) = x := by
  ext k; simp only [blockJoin_apply, blockFst_apply, blockSnd_apply]
  split_ifs with hk
  · rfl
  · exact congrArg x (Fin.ext (by dsimp; omega))

@[simp] lemma blockFst_zero (m n : ℕ) : blockFst (0 : EuclideanSpace ℝ (Fin (m + n))) = 0 := by
  ext i; rfl

@[simp] lemma blockSnd_zero (m n : ℕ) : blockSnd (0 : EuclideanSpace ℝ (Fin (m + n))) = 0 := by
  ext j; rfl

@[simp] lemma blockJoin_zero_zero (m n : ℕ) :
    blockJoin (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext k; simp [blockJoin_apply]

@[simp] lemma blockFst_add {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst (x + y) = blockFst x + blockFst y := by ext i; rfl

@[simp] lemma blockSnd_add {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd (x + y) = blockSnd x + blockSnd y := by ext j; rfl

@[simp] lemma blockJoin_add {m n : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin m))
    (x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    blockJoin (x₁ + y₁) (x₂ + y₂) = blockJoin x₁ x₂ + blockJoin y₁ y₂ := by
  ext k; simp only [blockJoin_apply, PiLp.add_apply]; split_ifs <;> rfl

@[simp] lemma blockFst_sub {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst (x - y) = blockFst x - blockFst y := by ext i; rfl

@[simp] lemma blockSnd_sub {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd (x - y) = blockSnd x - blockSnd y := by ext j; rfl

@[simp] lemma blockJoin_sub {m n : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin m))
    (x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    blockJoin (x₁ - y₁) (x₂ - y₂) = blockJoin x₁ x₂ - blockJoin y₁ y₂ := by
  ext k; simp only [blockJoin_apply, PiLp.sub_apply]; split_ifs <;> rfl

@[simp] lemma blockFst_neg {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst (-x) = -blockFst x := by ext i; rfl

@[simp] lemma blockSnd_neg {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd (-x) = -blockSnd x := by ext j; rfl

@[simp] lemma blockJoin_neg {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) :
    blockJoin (-x₁) (-x₂) = -blockJoin x₁ x₂ := by
  ext k; simp only [blockJoin_apply, PiLp.neg_apply]; split_ifs <;> rfl

@[simp] lemma blockFst_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst (c • x) = c • blockFst x := by ext i; rfl

@[simp] lemma blockSnd_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd (c • x) = c • blockSnd x := by ext j; rfl

@[simp] lemma blockJoin_smul {m n : ℕ} (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) :
    blockJoin (c • x₁) (c • x₂) = c • blockJoin x₁ x₂ := by
  ext k; simp only [blockJoin_apply, PiLp.smul_apply]; split_ifs <;> rfl

/-- Real inner product decomposition of `blockJoin`. -/
theorem inner_blockJoin {m n : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin m))
    (x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪blockJoin x₁ x₂, blockJoin y₁ y₂⟫_ℝ = ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_add,
    blockJoin_castAdd, blockJoin_natAdd]

/-- Euclidean norm squared decomposition of `blockJoin`. -/
theorem norm_sq_blockJoin {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖blockJoin x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockJoin,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Norm bound `‖blockFst x‖ ≤ ‖x‖`. -/
theorem norm_blockFst_le {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    ‖blockFst x‖ ≤ ‖x‖ := by
  have hsq : ‖blockFst x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_blockJoin (blockFst x) (blockSnd x)
    rw [blockJoin_blockFst_blockSnd] at hx
    linarith [sq_nonneg ‖blockSnd x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Norm bound `‖blockSnd x‖ ≤ ‖x‖`. -/
theorem norm_blockSnd_le {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m + n))) :
    ‖blockSnd x‖ ≤ ‖x‖ := by
  have hsq : ‖blockSnd x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_blockJoin (blockFst x) (blockSnd x)
    rw [blockJoin_blockFst_blockSnd] at hx
    linarith [sq_nonneg ‖blockFst x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Triangle-like norm bound `‖blockJoin x₁ x₂‖ ≤ ‖x₁‖ + ‖x₂‖`. -/
theorem norm_blockJoin_le_add {m n : ℕ} (x₁ : EuclideanSpace ℝ (Fin m))
    (x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖blockJoin x₁ x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := by
  have hsq : ‖blockJoin x₁ x₂‖ ^ 2 ≤ (‖x₁‖ + ‖x₂‖) ^ 2 := by
    rw [norm_sq_blockJoin]; nlinarith [norm_nonneg x₁, norm_nonneg x₂]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Two-block scalar diagonal matrix $\mathrm{diag}(c_1 I_m, c_2 I_n)$ on `Fin (m + n)`. -/
def twoBlockDiagMat (m n : ℕ) (c₁ c₂ : ℝ) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.diagonal fun i : Fin (m + n) ↦ if (i : ℕ) < m then c₁ else c₂

/-- Defining formula for `twoBlockDiagMat`. -/
theorem twoBlockDiagMat_def (m n : ℕ) (c₁ c₂ : ℝ) :
    twoBlockDiagMat m n c₁ c₂ =
      Matrix.diagonal fun i : Fin (m + n) ↦ if (i : ℕ) < m then c₁ else c₂ := rfl

/-- Action of `Matrix.toEuclideanLin (twoBlockDiagMat m n c₁ c₂)` on `blockJoin x₁ x₂`. -/
@[simp]
lemma toEuclideanLin_twoBlockDiagMat_blockJoin {m n : ℕ} (c₁ c₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (twoBlockDiagMat m n c₁ c₂) (blockJoin x₁ x₂) =
      blockJoin (c₁ • x₁) (c₂ • x₂) := by
  ext k
  change ((twoBlockDiagMat m n c₁ c₂) *ᵥ
      (WithLp.equiv 2 (Fin (m + n) → ℝ) (blockJoin x₁ x₂))) k =
    blockJoin (c₁ • x₁) (c₂ • x₂) k
  rw [twoBlockDiagMat_def, Matrix.mulVec_diagonal]
  simp only [WithLp.equiv_apply, blockJoin_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with hk <;> rfl

/-- Product of two `twoBlockDiagMat` matrices multiplies diagonal entries blockwise. -/
theorem twoBlockDiagMat_mul_twoBlockDiagMat (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    twoBlockDiagMat m n a₁ a₂ * twoBlockDiagMat m n b₁ b₂ =
      twoBlockDiagMat m n (a₁ * b₁) (a₂ * b₂) := by
  simp only [twoBlockDiagMat_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> rfl

/-- Identity specialization `twoBlockDiagMat m n 1 1 = 1`. -/
@[simp]
lemma twoBlockDiagMat_one_one (m n : ℕ) : twoBlockDiagMat m n 1 1 = 1 := by
  ext i j; simp [twoBlockDiagMat_def, Matrix.diagonal_apply, Matrix.one_apply]

/-- Operator-norm bound for `twoBlockDiagMat m n c₁ c₂` when `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem norm_toEuclideanLin_twoBlockDiagMat_le {m n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (x : EuclideanSpace ℝ (Fin (m + n))) :
    ‖Matrix.toEuclideanLin (twoBlockDiagMat m n c₁ c₂) x‖ ≤ max c₁ c₂ * ‖x‖ := by
  have hx : x = blockJoin (blockFst x) (blockSnd x) := (blockJoin_blockFst_blockSnd x).symm
  have hmax : 0 ≤ max c₁ c₂ := hc₁.trans (le_max_left _ _)
  have hsq : ‖Matrix.toEuclideanLin (twoBlockDiagMat m n c₁ c₂) x‖ ^ 2 ≤
      (max c₁ c₂ * ‖x‖) ^ 2 := by
    nth_rw 1 [hx]
    rw [toEuclideanLin_twoBlockDiagMat_blockJoin, norm_sq_blockJoin, norm_smul, norm_smul,
      Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂, mul_pow, mul_pow, mul_pow]
    have hnorm_x : ‖blockFst x‖ ^ 2 + ‖blockSnd x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← norm_sq_blockJoin, blockJoin_blockFst_blockSnd]
    have h1 : c₁ ^ 2 * ‖blockFst x‖ ^ 2 ≤ max c₁ c₂ ^ 2 * ‖blockFst x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁ (le_max_left _ _) 2) (sq_nonneg _)
    have h2 : c₂ ^ 2 * ‖blockSnd x‖ ^ 2 ≤ max c₁ c₂ ^ 2 * ‖blockSnd x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₂ (le_max_right _ _) 2) (sq_nonneg _)
    calc
      c₁ ^ 2 * ‖blockFst x‖ ^ 2 + c₂ ^ 2 * ‖blockSnd x‖ ^ 2
        ≤ max c₁ c₂ ^ 2 * ‖blockFst x‖ ^ 2 + max c₁ c₂ ^ 2 * ‖blockSnd x‖ ^ 2 := by linarith
      _ = max c₁ c₂ ^ 2 * (‖blockFst x‖ ^ 2 + ‖blockSnd x‖ ^ 2) := by ring
      _ = max c₁ c₂ ^ 2 * ‖x‖ ^ 2 := by rw [hnorm_x]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax (norm_nonneg _))).mp hsq

/-- State matrix $A$ of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` as `twoBlockDiagMat m n a₁ a₂`. -/
theorem twoBlockDiagLTI_A (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).A = twoBlockDiagMat m n a₁ a₂ := rfl

/-- Input matrix $B$ of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` as `twoBlockDiagMat m n b₁ b₂`. -/
theorem twoBlockDiagLTI_B (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).B = twoBlockDiagMat m n b₁ b₂ := rfl

/-- Output matrix $C$ of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` equals `1`. -/
@[simp]
lemma twoBlockDiagLTI_C (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).C = 1 := rfl

/-- Direct feedthrough matrix $D$ of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` equals `0`. -/
@[simp]
lemma twoBlockDiagLTI_D (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).D = 0 := rfl

end BlockDecomposition

/-! ### 2. Coordinate-Shifted Dynamical System, Control Map $\phi$, and Plant $P$ -/

section DynamicalSystem

variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

/-- Coordinate-shifted state vector `blockJoin (ω - upperMin f g) (v - lowerSol g ω)`. -/
noncomputable def statePoint (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  blockJoin (ω - upperMin f g) (v - lowerSol g ω)

/-- Defining formula for `statePoint`. -/
theorem statePoint_def (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    statePoint f g ω v = blockJoin (ω - upperMin f g) (v - lowerSol g ω) := rfl

@[simp, grind =]
lemma blockFst_statePoint (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    blockFst (statePoint f g ω v) = ω - upperMin f g := by simp [statePoint_def]

@[simp, grind =]
lemma blockSnd_statePoint (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    blockSnd (statePoint f g ω v) = v - lowerSol g ω := by simp [statePoint_def]

/-- Coordinate-shifted iterate $x_k = [\omega_k - \omega^*; v_k - v_*(\omega_k)]$ of the
single-loop algorithm. -/
noncomputable def stateIter (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin (m + n)) :=
  statePoint f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)

/-- Defining formula for `stateIter`. -/
theorem stateIter_def (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    stateIter f g α β ω₀ v₀ k =
      statePoint f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) := rfl

@[simp, grind =]
lemma stateIter_zero (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) :
    stateIter f g α β ω₀ v₀ 0 = statePoint f g ω₀ v₀ := by
  simp [stateIter_def]

@[simp, grind =]
lemma blockFst_stateIter (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockFst (stateIter f g α β ω₀ v₀ k) = omegaIter f g α β ω₀ v₀ k - upperMin f g := by
  simp [stateIter_def]

@[simp, grind =]
lemma blockSnd_stateIter (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockSnd (stateIter f g α β ω₀ v₀ k) =
      vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k) := by
  simp [stateIter_def]

/-- Upper-level nonlinear feedback block $\phi_1(x) = \tilde{\nabla} f(x_1 + \omega^*,
x_2 + v_*(x_1 + \omega^*))$. -/
noncomputable def controlPhi1 (x : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin m) :=
  approxGrad f g (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g))

/-- Defining formula for `controlPhi1`. -/
theorem controlPhi1_def (x : EuclideanSpace ℝ (Fin (m + n))) :
    controlPhi1 f g x = approxGrad f g (blockFst x + upperMin f g)
      (blockSnd x + lowerSol g (blockFst x + upperMin f g)) := rfl

/-- Evaluation of `controlPhi1` at a shifted state `statePoint f g ω v`. -/
@[simp, grind =]
lemma controlPhi1_statePoint (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    controlPhi1 f g (statePoint f g ω v) = approxGrad f g ω v := by
  simp [controlPhi1_def]

/-- Evaluation of `controlPhi1` at the shifted iterate `stateIter f g α β ω₀ v₀ k`. -/
@[simp, grind =]
lemma controlPhi1_stateIter (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    controlPhi1 f g (stateIter f g α β ω₀ v₀ k) =
      approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) := by
  rw [stateIter_def, controlPhi1_statePoint]

/-- Lower-level nonlinear feedback block $\phi_2(x) = \nabla_v g(x_1 + \omega^*, x_2 +
v_*(x_1 + \omega^*)) + \beta^{-1} (v_*(x_1 + \omega^* - \alpha \phi_1(x)) -
v_*(x_1 + \omega^*))$. -/
noncomputable def controlPhi2 (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin n) :=
  gradV g (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) +
    β⁻¹ • (lowerSol g (blockFst x + upperMin f g - α • controlPhi1 f g x) -
      lowerSol g (blockFst x + upperMin f g))

/-- Defining formula for `controlPhi2`. -/
theorem controlPhi2_def (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    controlPhi2 f g α β x =
      gradV g (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) +
        β⁻¹ • (lowerSol g (blockFst x + upperMin f g - α • controlPhi1 f g x) -
          lowerSol g (blockFst x + upperMin f g)) := rfl

/-- Evaluation of `controlPhi2` at a shifted state `statePoint f g ω v`. -/
@[simp, grind =]
lemma controlPhi2_statePoint (α β : ℝ) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    controlPhi2 f g α β (statePoint f g ω v) =
      gradV g ω v + β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω) := by
  simp [controlPhi2_def]

/-- Evaluation of `controlPhi2` at the shifted iterate `stateIter f g α β ω₀ v₀ k`. -/
@[simp, grind =]
lemma controlPhi2_stateIter (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    controlPhi2 f g α β (stateIter f g α β ω₀ v₀ k) =
      gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k)) := by
  rw [stateIter_def, controlPhi2_statePoint, omegaIter_succ]

/-- Joint nonlinear feedback map $\phi(x) = [\phi_1(x); \phi_2(x)]$ on
`EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def controlPhi (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  blockJoin (controlPhi1 f g x) (controlPhi2 f g α β x)

/-- Defining formula for `controlPhi`. -/
theorem controlPhi_def (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    controlPhi f g α β x = blockJoin (controlPhi1 f g x) (controlPhi2 f g α β x) := rfl

@[simp, grind =]
lemma blockFst_controlPhi (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockFst (controlPhi f g α β x) = controlPhi1 f g x := by simp [controlPhi_def]

@[simp, grind =]
lemma blockSnd_controlPhi (α β : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    blockSnd (controlPhi f g α β x) = controlPhi2 f g α β x := by simp [controlPhi_def]

/-- Linear plant $P$ of the single-loop bilevel feedback interconnection: $A = I_{m+n}$,
$B = \mathrm{diag}(\alpha I_m, \beta I_n)$, $C = I_{m+n}$, $D = 0$. -/
def bilevelPlant (m n : ℕ) (α β : ℝ) : DiscreteLTI (m + n) (m + n) (m + n) :=
  twoBlockDiagLTI m n 1 1 α β

/-- Defining formula for `bilevelPlant`. -/
theorem bilevelPlant_def (m n : ℕ) (α β : ℝ) :
    bilevelPlant m n α β = twoBlockDiagLTI m n 1 1 α β := rfl

@[simp] lemma bilevelPlant_A (m n : ℕ) (α β : ℝ) : (bilevelPlant m n α β).A = 1 := by
  rw [bilevelPlant_def, twoBlockDiagLTI_A, twoBlockDiagMat_one_one]

@[simp] lemma bilevelPlant_B (m n : ℕ) (α β : ℝ) :
    (bilevelPlant m n α β).B = twoBlockDiagMat m n α β := rfl

@[simp] lemma bilevelPlant_C (m n : ℕ) (α β : ℝ) : (bilevelPlant m n α β).C = 1 := rfl

@[simp] lemma bilevelPlant_D (m n : ℕ) (α β : ℝ) : (bilevelPlant m n α β).D = 0 := rfl

/-- Vanishing of `controlPhi1` at the origin under standing smoothness and strong convexity. -/
theorem controlPhi1_zero {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v) :
    controlPhi1 f g 0 = 0 := by
  rw [controlPhi1_def, blockFst_zero, blockSnd_zero, zero_add, zero_add]
  exact approxGrad_upperMin_lowerSol hf hg hLower hUpper

/-- Vanishing of `controlPhi2` at the origin under standing smoothness and strong convexity. -/
theorem controlPhi2_zero {μ_g μ_f H_ω H_v : ℝ} (α β : ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v) :
    controlPhi2 f g α β 0 = 0 := by
  have h1 : controlPhi1 f g 0 = 0 := controlPhi1_zero f g hf hg hLower hUpper
  rw [controlPhi2_def, blockFst_zero, blockSnd_zero, zero_add, zero_add, h1, smul_zero, sub_zero,
    sub_self, smul_zero, add_zero]
  have hd : Differentiable ℝ (g (upperMin f g)) := by
    change Differentiable ℝ (fun v ↦ Function.uncurry g (upperMin f g, v))
    exact (hg.differentiable two_ne_zero).comp (differentiable_const _ |>.prodMk differentiable_id)
  exact gradV_lowerSol hd hLower

/-- Vanishing of the full feedback map `controlPhi f g α β 0 = 0`. -/
theorem controlPhi_zero {μ_g μ_f H_ω H_v : ℝ} (α β : ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v) :
    controlPhi f g α β 0 = 0 := by
  rw [controlPhi_def, controlPhi1_zero f g hf hg hLower hUpper,
    controlPhi2_zero f g α β hf hg hLower hUpper, blockJoin_zero_zero]

/-- Compact state-space recurrence $x_{k+1} = x_k - B \phi(x_k)$ for `stateIter` when
$\beta \neq 0$. -/
theorem stateIter_succ (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (ω₀ : EuclideanSpace ℝ (Fin m))
    (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stateIter f g α β ω₀ v₀ (k + 1) =
      stateIter f g α β ω₀ v₀ k -
        Matrix.toEuclideanLin (bilevelPlant m n α β).B
          (controlPhi f g α β (stateIter f g α β ω₀ v₀ k)) := by
  have h1 : controlPhi1 f g (stateIter f g α β ω₀ v₀ k) =
      approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) :=
    controlPhi1_stateIter f g α β ω₀ v₀ k
  have h2 : controlPhi2 f g α β (stateIter f g α β ω₀ v₀ k) =
      gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k)) :=
    controlPhi2_stateIter f g α β ω₀ v₀ k
  have hfst : blockFst (stateIter f g α β ω₀ v₀ k) = omegaIter f g α β ω₀ v₀ k - upperMin f g :=
    blockFst_stateIter f g α β ω₀ v₀ k
  have hsnd : blockSnd (stateIter f g α β ω₀ v₀ k) =
      vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k) :=
    blockSnd_stateIter f g α β ω₀ v₀ k
  rw [stateIter_def, statePoint_def, bilevelPlant_B, controlPhi_def,
    toEuclideanLin_twoBlockDiagMat_blockJoin, h1, h2,
    ← blockJoin_blockFst_blockSnd (stateIter f g α β ω₀ v₀ k), hfst, hsnd, ← blockJoin_sub]
  congr 1
  · rw [omegaIter_succ]; abel
  · rw [vIter_succ, smul_add, smul_smul, mul_inv_cancel₀ hβ, one_smul]; abel

/-- Well-posedness of the feedback interconnection `[bilevelPlant m n α β,
memorylessOp (controlPhi f g α β)]`. -/
theorem isWellPosed_bilevelPlant (α β : ℝ) :
    IsWellPosed (bilevelPlant m n α β) (memorylessOp (controlPhi f g α β)) :=
  isWellPosed_of_D_eq_zero (bilevelPlant_D m n α β) (isCausal_memorylessOp _)

/-- Equivalence between `closedLoopState (bilevelPlant m n α β) (memorylessOp (controlPhi f g α β))`
with zero exogenous inputs and `stateIter f g α β ω₀ v₀` when $\beta \neq 0$. -/
theorem closedLoopState_bilevelPlant_eq_stateIter (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) :
    closedLoopState (bilevelPlant m n α β) (memorylessOp (controlPhi f g α β))
      (statePoint f g ω₀ v₀) 0 0 = stateIter f g α β ω₀ v₀ := by
  set P := bilevelPlant m n α β
  set K := memorylessOp (controlPhi f g α β)
  let x := stateIter f g α β ω₀ v₀
  let u : ℕ → EuclideanSpace ℝ (Fin (m + n)) := fun k ↦ controlPhi f g α β (x k)
  have hx_traj : x = P.stateTraj (statePoint f g ω₀ v₀) (fun k ↦ 0 - u k) := by
    funext k; induction k with
    | zero => simp [x]
    | succ k ih =>
      change stateIter f g α β ω₀ v₀ (k + 1) = _
      rw [stateIter_succ f g α hβ ω₀ v₀ k, DiscreteLTI.stateTraj_succ, ← ih]
      change x k - Matrix.toEuclideanLin P.B (u k) =
        Matrix.toEuclideanLin P.A (x k) + Matrix.toEuclideanLin P.B (0 - u k)
      rw [bilevelPlant_A]
      simp [P, u, sub_eq_add_neg]
  have hy_traj : x = P.outTraj (statePoint f g ω₀ v₀) (fun k ↦ 0 - u k) := by
    funext k
    rw [DiscreteLTI.outTraj_def, ← hx_traj]
    simp [P]
  have hSol : IsClosedLoopSol P K (statePoint f g ω₀ v₀) 0 0 x u x := by
    refine ⟨hx_traj, hy_traj, funext fun k ↦ ?_⟩
    simp [K, u]
  exact (hSol.eq_closedLoop (isWellPosed_bilevelPlant f g α β)).1.symm

end DynamicalSystem

/-! ### 3. Upper- and Lower-Level Quadratic Inequalities -/

section IQCLemmata

variable {m n : ℕ} {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}

private lemma differentiable_lower_slice
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (ω : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (g ω) := by
  change Differentiable ℝ (fun v ↦ Function.uncurry g (ω, v))
  exact (hg.differentiable two_ne_zero).comp (differentiable_const ω |>.prodMk differentiable_id)

private lemma four_thirds_young_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hμ : 0 < μ) (u w : E) :
    ⟪u, w⟫_ℝ ≤ (2 / μ) * ‖u‖ ^ 2 + (μ / 8) * ‖w‖ ^ 2 := by
  have hcs : ⟪u, w⟫_ℝ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
  have hsq : 0 ≤ (Real.sqrt (4 / μ) * ‖u‖ - Real.sqrt (μ / 4) * ‖w‖) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (4 / μ) * Real.sqrt (μ / 4) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (4 / μ) * (μ / 4) = 1 := by field_simp [hμ.ne']
    rw [h1, Real.sqrt_one]
  have hmul : 2 * (‖u‖ * ‖w‖) ≤ (4 / μ) * ‖u‖ ^ 2 + (μ / 4) * ‖w‖ ^ 2 := by
    have hexp : 2 * ((Real.sqrt (4 / μ) * ‖u‖) * (Real.sqrt (μ / 4) * ‖w‖)) ≤
        (Real.sqrt (4 / μ) * ‖u‖) ^ 2 + (Real.sqrt (μ / 4) * ‖w‖) ^ 2 := by linarith
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hexp
    have hleft : (Real.sqrt (4 / μ) * ‖u‖) * (Real.sqrt (μ / 4) * ‖w‖) = ‖u‖ * ‖w‖ := by
      calc
        (Real.sqrt (4 / μ) * ‖u‖) * (Real.sqrt (μ / 4) * ‖w‖) =
            (Real.sqrt (4 / μ) * Real.sqrt (μ / 4)) * (‖u‖ * ‖w‖) := by ring
        _ = ‖u‖ * ‖w‖ := by rw [hprod, one_mul]
    rw [hleft] at hexp
    exact hexp
  have hdiv : ‖u‖ * ‖w‖ ≤ (2 / μ) * ‖u‖ ^ 2 + (μ / 8) * ‖w‖ ^ 2 := by
    calc
      ‖u‖ * ‖w‖ = (1 / 2 : ℝ) * (2 * (‖u‖ * ‖w‖)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((4 / μ) * ‖u‖ ^ 2 + (μ / 4) * ‖w‖ ^ 2) := by linarith
      _ = (2 / μ) * ‖u‖ ^ 2 + (μ / 8) * ‖w‖ ^ 2 := by ring
  exact hcs.trans hdiv

private lemma two_sum_sq_norm_add_le {E : Type*} [NormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact h1.trans h2

private lemma upper_iqc_1_pointwise_of_sc {μ_f H_ω H_v c : ℝ}
    (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (hsc : ⟪approxGrad f g ω (lowerSol g ω), upperMin f g - ω⟫_ℝ ≤
      -c * ‖ω - upperMin f g‖ ^ 2) :
    ⟪approxGrad f g ω v, ω - upperMin f g⟫_ℝ ≥
      (c - μ_f / 8) * ‖ω - upperMin f g‖ ^ 2 - (2 * H_v ^ 2 / μ_f) * ‖v - lowerSol g ω‖ ^ 2 := by
  have hμ_pos : 0 < μ_f := hUpper.1
  have hyoung := four_thirds_young_sq μ_f hμ_pos
    (approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)) (upperMin f g - ω)
  have hdiff_sq : ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
      H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by
    calc
      ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
          (H_v * ‖v - lowerSol g ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hUpper.2.2.2.2.2 ω v (lowerSol g ω)) 2
      _ = H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by ring
  have hdecomp : -⟪approxGrad f g ω v, ω - upperMin f g⟫_ℝ =
      ⟪approxGrad f g ω (lowerSol g ω), upperMin f g - ω⟫_ℝ +
        ⟪approxGrad f g ω v - approxGrad f g ω (lowerSol g ω), upperMin f g - ω⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
    have hsub : upperMin f g - ω = -(ω - upperMin f g) := by abel
    rw [hsub, inner_neg_right]
  rw [norm_sub_rev (upperMin f g) ω] at hyoung
  have hmul_young : (2 / μ_f) * ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
      (2 * H_v ^ 2 / μ_f) * ‖v - lowerSol g ω‖ ^ 2 := by
    have hdiv : 0 ≤ 2 / μ_f := by positivity
    calc
      (2 / μ_f) * ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
          (2 / μ_f) * (H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq hdiv
      _ = (2 * H_v ^ 2 / μ_f) * ‖v - lowerSol g ω‖ ^ 2 := by ring
  linarith

private lemma upper_iqc_2_pointwise {μ_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖approxGrad f g ω v‖ ^ 2 ≤
      2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖ω - upperMin f g‖ ^ 2 +
        4 * H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by
  have h0 : approxGrad f g (upperMin f g) (lowerSol g (upperMin f g)) = 0 :=
    approxGrad_upperMin_lowerSol hf hg hLower hUpper
  have h1 : approxGrad f g ω v =
      (approxGrad f g ω (lowerSol g ω) - approxGrad f g (upperMin f g) (lowerSol g ω)) +
        ((approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)) +
          (approxGrad f g (upperMin f g) (lowerSol g ω) -
            approxGrad f g (upperMin f g) (lowerSol g (upperMin f g)))) := by
    rw [h0]; abel
  have hsplit1 : ‖approxGrad f g ω v‖ ^ 2 ≤
      2 * ‖approxGrad f g ω (lowerSol g ω) - approxGrad f g (upperMin f g) (lowerSol g ω)‖ ^ 2 +
        2 * ‖(approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)) +
          (approxGrad f g (upperMin f g) (lowerSol g ω) -
            approxGrad f g (upperMin f g) (lowerSol g (upperMin f g)))‖ ^ 2 := by
    nth_rw 1 [h1]
    exact two_sum_sq_norm_add_le _ _
  have hsplit2 := two_sum_sq_norm_add_le
    (approxGrad f g ω v - approxGrad f g ω (lowerSol g ω))
    (approxGrad f g (upperMin f g) (lowerSol g ω) -
      approxGrad f g (upperMin f g) (lowerSol g (upperMin f g)))
  have hv_le : ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
      H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by
    calc
      ‖approxGrad f g ω v - approxGrad f g ω (lowerSol g ω)‖ ^ 2 ≤
          (H_v * ‖v - lowerSol g ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hUpper.2.2.2.2.2 ω v (lowerSol g ω)) 2
      _ = H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by ring
  have hω_le : ‖approxGrad f g ω (lowerSol g ω) -
      approxGrad f g (upperMin f g) (lowerSol g ω)‖ ^ 2 ≤
      H_ω ^ 2 * ‖ω - upperMin f g‖ ^ 2 := by
    calc
      ‖approxGrad f g ω (lowerSol g ω) - approxGrad f g (upperMin f g) (lowerSol g ω)‖ ^ 2 ≤
          (H_ω * ‖ω - upperMin f g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hUpper.2.2.2.2.1 ω (upperMin f g) (lowerSol g ω)) 2
      _ = H_ω ^ 2 * ‖ω - upperMin f g‖ ^ 2 := by ring
  have hsol_le : ‖approxGrad f g (upperMin f g) (lowerSol g ω) -
      approxGrad f g (upperMin f g) (lowerSol g (upperMin f g))‖ ^ 2 ≤
      (H_v ^ 2 * H ^ 2 / μ_g ^ 2) * ‖ω - upperMin f g‖ ^ 2 := by
    have hlip1 := hUpper.2.2.2.2.2 (upperMin f g) (lowerSol g ω) (lowerSol g (upperMin f g))
    have hlip2 := lowerSol_lipschitz hg hLower hCross ω (upperMin f g)
    have hbound : ‖approxGrad f g (upperMin f g) (lowerSol g ω) -
        approxGrad f g (upperMin f g) (lowerSol g (upperMin f g))‖ ≤
        (H_v * H / μ_g) * ‖ω - upperMin f g‖ := by
      calc
        ‖approxGrad f g (upperMin f g) (lowerSol g ω) -
            approxGrad f g (upperMin f g) (lowerSol g (upperMin f g))‖ ≤
            H_v * ‖lowerSol g ω - lowerSol g (upperMin f g)‖ := hlip1
        _ ≤ H_v * ((H / μ_g) * ‖ω - upperMin f g‖) :=
            mul_le_mul_of_nonneg_left hlip2 hUpper.2.2.1.le
        _ = (H_v * H / μ_g) * ‖ω - upperMin f g‖ := by ring
    calc
      ‖approxGrad f g (upperMin f g) (lowerSol g ω) -
          approxGrad f g (upperMin f g) (lowerSol g (upperMin f g))‖ ^ 2 ≤
          ((H_v * H / μ_g) * ‖ω - upperMin f g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = (H_v ^ 2 * H ^ 2 / μ_g ^ 2) * ‖ω - upperMin f g‖ ^ 2 := by ring
  calc
    ‖approxGrad f g ω v‖ ^ 2
      ≤ 2 * (H_ω ^ 2 * ‖ω - upperMin f g‖ ^ 2) +
          2 * (2 * (H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2) +
            2 * ((H_v ^ 2 * H ^ 2 / μ_g ^ 2) * ‖ω - upperMin f g‖ ^ 2)) := by
        linarith
    _ = 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖ω - upperMin f g‖ ^ 2 +
          4 * H_v ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by
        ring

private lemma lower_sol_step_norm_sq_le {μ_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H) {α β : ℝ} (hβ : β ≠ 0)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2 ≤
      (α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2 := by
  have hμ_pos : 0 < μ_g := hLower.1
  have hlip := lowerSol_lipschitz hg hLower hCross (ω - α • approxGrad f g ω v) ω
  have hstep_norm : ‖ω - α • approxGrad f g ω v - ω‖ = |α| * ‖approxGrad f g ω v‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [hstep_norm] at hlip
  have hnorm : ‖β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ≤
      |β|⁻¹ * (H / μ_g * (|α| * ‖approxGrad f g ω v‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg β))
  calc
    ‖β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2 ≤
        (|β|⁻¹ * (H / μ_g * (|α| * ‖approxGrad f g ω v‖))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs]; field_simp [hβ, hμ_pos.ne']

private lemma lower_iqc_1_pointwise_of_sc {μ_g H c : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H) {α β : ℝ} (hβ : β ≠ 0)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n))
    (hsc : ⟪gradV g ω v, lowerSol g ω - v⟫_ℝ ≤ -c * ‖v - lowerSol g ω‖ ^ 2) :
    ⟪gradV g ω v + β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω),
        v - lowerSol g ω⟫_ℝ ≥
      (c - μ_g / 8) * ‖v - lowerSol g ω‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖approxGrad f g ω v‖ ^ 2 := by
  have hμ_pos : 0 < μ_g := hLower.1
  have hyoung := four_thirds_young_sq μ_g hμ_pos
    (β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)) (lowerSol g ω - v)
  have hdiff_sq := lower_sol_step_norm_sq_le (f := f) (α := α) hg hLower hCross hβ ω v
  have hmul_young : (2 / μ_g) *
      ‖β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2 ≤
      (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖approxGrad f g ω v‖ ^ 2 := by
    calc
      (2 / μ_g) * ‖β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2 ≤
          (2 / μ_g) * ((α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ = (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖approxGrad f g ω v‖ ^ 2 := by
        field_simp [hβ, hμ_pos.ne']
  have hdecomp : -⟪gradV g ω v + β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω),
      v - lowerSol g ω⟫_ℝ =
      ⟪gradV g ω v, lowerSol g ω - v⟫_ℝ +
        ⟪β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω), lowerSol g ω - v⟫_ℝ := by
    rw [← inner_add_left]
    have hsub : lowerSol g ω - v = -(v - lowerSol g ω) := by abel
    rw [hsub, inner_neg_right]
  rw [norm_sub_rev (lowerSol g ω) v] at hyoung
  linarith

private lemma lower_iqc_2_pointwise {μ_g L_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLower g μ_g L_g)
    (hCross : AssumptionCrossHessianBound g H) {α β : ℝ} (hβ : β ≠ 0)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖gradV g ω v + β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2 ≤
      2 * L_g ^ 2 * ‖v - lowerSol g ω‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2 := by
  have hd : Differentiable ℝ (g ω) := differentiable_lower_slice hg ω
  have hv0 : gradV g ω (lowerSol g ω) = 0 := gradV_lowerSol hd hLower.1
  have hsplit := two_sum_sq_norm_add_le (gradV g ω v)
    (β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω))
  have h1 : ‖gradV g ω v‖ ^ 2 ≤ L_g ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by
    have hlip_g : ‖gradV g ω v‖ ≤ L_g * ‖v - lowerSol g ω‖ := by
      simpa [hv0] using hLower.2.2 ω v (lowerSol g ω)
    calc
      ‖gradV g ω v‖ ^ 2 ≤ (L_g * ‖v - lowerSol g ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip_g 2
      _ = L_g ^ 2 * ‖v - lowerSol g ω‖ ^ 2 := by ring
  have h2 := lower_sol_step_norm_sq_le (f := f) (α := α) hg hLower.1 hCross hβ ω v
  calc
    ‖gradV g ω v + β⁻¹ • (lowerSol g (ω - α • approxGrad f g ω v) - lowerSol g ω)‖ ^ 2
      ≤ 2 * (L_g ^ 2 * ‖v - lowerSol g ω‖ ^ 2) +
          2 * ((α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2) := by
        linarith
    _ = 2 * L_g ^ 2 * ‖v - lowerSol g ω‖ ^ 2 +
          (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖approxGrad f g ω v‖ ^ 2 := by
        ring

/-- First upper-level IQC inequality on the iterates $(\omega_k, v_k)$. -/
theorem upper_iqc_1 {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ⟪approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k),
        omegaIter f g α β ω₀ v₀ k - upperMin f g⟫_ℝ ≥
      (3 * μ_f / 8) * ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ^ 2 -
        (2 * H_v ^ 2 / μ_f) *
          ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 := by
  have hsc := inner_approxGrad_lowerSol_upperMin_sub_le hf hg hLower hUpper
    (omegaIter f g α β ω₀ v₀ k)
  have h := upper_iqc_1_pointwise_of_sc hUpper
    (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) hsc
  linarith

/-- Second upper-level IQC inequality on the iterates $(\omega_k, v_k)$. -/
theorem upper_iqc_2 {μ_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2 ≤
      2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) *
          ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ^ 2 +
        4 * H_v ^ 2 * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 :=
  upper_iqc_2_pointwise hf hg hLower hUpper hCross _ _

/-- Combined upper-level IQC inequalities on the iterates $(\omega_k, v_k)$. -/
theorem upper_iqc {μ_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    (α β : ℝ) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (⟪approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k),
        omegaIter f g α β ω₀ v₀ k - upperMin f g⟫_ℝ ≥
      (3 * μ_f / 8) * ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ^ 2 -
        (2 * H_v ^ 2 / μ_f) *
          ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2) ∧
    (‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2 ≤
      2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) *
          ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ^ 2 +
        4 * H_v ^ 2 * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2) :=
  ⟨upper_iqc_1 hf hg hLower hUpper α β ω₀ v₀ k,
    upper_iqc_2 hf hg hLower hUpper hCross α β ω₀ v₀ k⟩

/-- First lower-level IQC inequality on the iterates $(\omega_k, v_k)$ when $\beta \neq 0$. -/
theorem lower_iqc_1 {μ_g L_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLower g μ_g L_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ⟪gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k)),
        vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)⟫_ℝ ≥
      (3 * μ_g / 8) * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) *
          ‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2 := by
  rw [omegaIter_succ]
  have hd := differentiable_lower_slice hg (omegaIter f g α β ω₀ v₀ k)
  have hsc := inner_gradV_lowerSol_sub_le hd hLower.1 (vIter f g α β ω₀ v₀ k)
  have h := lower_iqc_1_pointwise_of_sc (f := f) (α := α) hg hLower.1 hCross hβ
    (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) hsc
  linarith

/-- Second lower-level IQC inequality on the iterates $(\omega_k, v_k)$ when $\beta \neq 0$. -/
theorem lower_iqc_2 {μ_g L_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLower g μ_g L_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k))‖ ^ 2 ≤
      2 * L_g ^ 2 * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) *
          ‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2 := by
  rw [omegaIter_succ]
  exact lower_iqc_2_pointwise hg hLower hCross hβ _ _

/-- Combined lower-level IQC inequalities on the iterates $(\omega_k, v_k)$ when $\beta \neq 0$. -/
theorem lower_iqc {μ_g L_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLower g μ_g L_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (⟪gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k)),
        vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)⟫_ℝ ≥
      (3 * μ_g / 8) * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) *
          ‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2) ∧
    (‖gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) +
        β⁻¹ • (lowerSol g (omegaIter f g α β ω₀ v₀ (k + 1)) -
          lowerSol g (omegaIter f g α β ω₀ v₀ k))‖ ^ 2 ≤
      2 * L_g ^ 2 * ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) *
          ‖approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k)‖ ^ 2) :=
  ⟨lower_iqc_1 hg hLower hCross α hβ ω₀ v₀ k, lower_iqc_2 hg hLower hCross α hβ ω₀ v₀ k⟩

/-- Shifted-state upper-level inner product inequality for `controlPhi1` on arbitrary $x$. -/
theorem controlPhi1_inner_ge {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪controlPhi1 f g x, blockFst x⟫_ℝ ≥
      (3 * μ_f / 8) * ‖blockFst x‖ ^ 2 - (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2 := by
  have hsc := inner_approxGrad_lowerSol_upperMin_sub_le hf hg hLower hUpper
    (blockFst x + upperMin f g)
  have h := upper_iqc_1_pointwise_of_sc hUpper
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) hsc
  simp only [add_sub_cancel_right] at h
  rw [controlPhi1_def]
  linarith

/-- Full-modulus shifted-state upper-level inner product inequality (`7 * μ_f / 8`) for
`controlPhi1` on arbitrary $x$. -/
theorem controlPhi1_inner_ge_sharp {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪controlPhi1 f g x, blockFst x⟫_ℝ ≥
      (7 * μ_f / 8) * ‖blockFst x‖ ^ 2 - (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2 := by
  have hsc := inner_approxGrad_lowerSol_upperMin_sub_le_neg_mul hf hg hLower hUpper
    (blockFst x + upperMin f g)
  have h := upper_iqc_1_pointwise_of_sc hUpper
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) hsc
  simp only [add_sub_cancel_right] at h
  rw [controlPhi1_def]
  linarith

/-- Shifted-state upper-level norm-squared bound for `controlPhi1` on arbitrary $x$. -/
theorem controlPhi1_norm_sq_le {μ_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H) (x : EuclideanSpace ℝ (Fin (m + n))) :
    ‖controlPhi1 f g x‖ ^ 2 ≤
      2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖blockFst x‖ ^ 2 +
        4 * H_v ^ 2 * ‖blockSnd x‖ ^ 2 := by
  have h := upper_iqc_2_pointwise hf hg hLower hUpper hCross
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g))
  simpa [controlPhi1_def] using h

/-- Shifted-state lower-level inner product inequality for `controlPhi2` on arbitrary $x$. -/
theorem controlPhi2_inner_ge {μ_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ ≥
      (3 * μ_g / 8) * ‖blockSnd x‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2 := by
  have hd := differentiable_lower_slice hg (blockFst x + upperMin f g)
  have hsc := inner_gradV_lowerSol_sub_le hd hLower
    (blockSnd x + lowerSol g (blockFst x + upperMin f g))
  have h := lower_iqc_1_pointwise_of_sc (f := f) (α := α) hg hLower hCross hβ
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) hsc
  simp only [add_sub_cancel_right] at h
  rw [controlPhi2_def, controlPhi1_def]
  linarith

/-- Full-modulus shifted-state lower-level inner product inequality (`7 * μ_g / 8`) for
`controlPhi2` on arbitrary $x$. -/
theorem controlPhi2_inner_ge_sharp {μ_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ ≥
      (7 * μ_g / 8) * ‖blockSnd x‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2 := by
  have hd := differentiable_lower_slice hg (blockFst x + upperMin f g)
  have hsc := inner_gradV_lowerSol_sub_le_neg_mul hd hLower
    (blockSnd x + lowerSol g (blockFst x + upperMin f g))
  have h := lower_iqc_1_pointwise_of_sc (f := f) (α := α) hg hLower hCross hβ
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g)) hsc
  simp only [add_sub_cancel_right] at h
  rw [controlPhi2_def, controlPhi1_def]
  linarith

/-- Shifted-state lower-level norm-squared bound for `controlPhi2` on arbitrary $x$. -/
theorem controlPhi2_norm_sq_le {μ_g L_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLower g μ_g L_g)
    (hCross : AssumptionCrossHessianBound g H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ‖controlPhi2 f g α β x‖ ^ 2 ≤
      2 * L_g ^ 2 * ‖blockSnd x‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖controlPhi1 f g x‖ ^ 2 := by
  have h := lower_iqc_2_pointwise (f := f) hg hLower hCross (α := α) hβ
    (blockFst x + upperMin f g) (blockSnd x + lowerSol g (blockFst x + upperMin f g))
  simpa [controlPhi2_def, controlPhi1_def] using h

end IQCLemmata

end Papers.arxiv_2412_00659
