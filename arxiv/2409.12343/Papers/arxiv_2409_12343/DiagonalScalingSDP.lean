module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Diagonal Scaling Semidefinite Programs and Block-Coordinate Maximization

This module formalizes the diagonal scaling matrix (DSM) semidefinite programming (SDP) models,
application Hessian majorization bounds, primal recovery formulas, and Burer–Monteiro
block-coordinate maximization (BCM) updates from Section 5 and Appendix C of Aktas and Pinar
(`arXiv:2409.12343v2`):

1. **Hessian majorization bounds for applications**:
   - Quadratic majorization for least-squares objectives `leastSquares_diag_smooth_of_posSemidef`.
   - Worst-case logistic regression Hessian bound `posSemidef_logistic_hessian_le`.
   - Simplex-weighted log-sum-exp Hessian bound `posSemidef_logSumExp_hessian_le`.
2. **Three primal–dual SDP models for diagonal scaling matrices**:
   - Linear-cost model: `DLPrimalFeasible`, `dlPrimalObj`, `DLDualFeasible`, `dlDualObj`, weak
     duality `dl_weak_duality`, Slater strong duality and attainment
     `exists_dl_primal_dual_optimal`, and complementary-slackness primal recovery
     `dl_primal_recovery` and `dl_primal_optimal_of_dual_optimal`.
   - Quadratic-cost model: `DQPrimalFeasible`, `dqPrimalObj`, `DQDualFeasible`, `dqDualObj`,
     exact gap identity `dq_duality_gap_eq`, weak duality `dq_weak_duality`, primal attainment
     and linearized conic strong duality `exists_dq_primal_dual_optimal`, and diagonal primal
     recovery `dq_primal_recovery` and `dq_primal_optimal_of_dual_optimal`.
   - Minimax Lipschitz model: `MinimaxPrimalFeasible`,
     `minimaxPrimalFeasible_iff_exists_diagonal`, `MinimaxDualFeasible`, `minimaxDualObj`,
     weak duality `minimax_weak_duality`, and Slater strong duality
     `exists_minimax_primal_dual_optimal`.
3. **Block-coordinate maximization (BCM) row updates**:
   - Unit-sphere row update `bcmLRowUpdate` with `norm_bcmLRowUpdate` and `bcmLRowUpdate_optimal`.
   - Depressed cubic root existence and uniqueness `existsUnique_pos_cubic_root`, `posCubicRoot`,
     and unconstrained quartic-cubic row update `bcmQRowUpdate` with `bcmQRowUpdate_optimal`,
     together with Burer–Monteiro Gram-matrix row decompositions and `Fin 2` witnesses.

## Source correspondence

- Section 5 (applications): `leastSquares_diag_smooth_of_posSemidef`,
  `posSemidef_logistic_hessian_le`, `posSemidef_logSumExp_hessian_le`.
- Section 5, linear-cost SDP: `DLPrimalFeasible`, `dlPrimalObj`, `DLDualFeasible`, `dlDualObj`,
  `dl_weak_duality`, `exists_dl_primal_dual_optimal`.
- Section 5, quadratic-cost SDP: `DQPrimalFeasible`, `dqPrimalObj`, `DQDualFeasible`, `dqDualObj`,
  `dq_duality_gap_eq`, `dq_weak_duality`, `exists_dq_primal_dual_optimal`.
- Section 5, minimax Lipschitz SDP: `MinimaxPrimalFeasible`,
  `minimaxPrimalFeasible_iff_exists_diagonal`, `MinimaxDualFeasible`, `minimaxDualObj`,
  `minimax_weak_duality`, `exists_minimax_primal_dual_optimal`.
- Section 5, BCM updates: `bcmLRowUpdate`, `norm_bcmLRowUpdate`, `bcmLRowUpdate_optimal`,
  `existsUnique_pos_cubic_root`, `posCubicRoot`, `bcmQRowUpdate`, `bcmQRowUpdate_optimal`.
- Appendix C, primal recovery: `dl_primal_recovery`, `dl_primal_optimal_of_dual_optimal`,
  `dq_primal_recovery`, and `dq_primal_optimal_of_dual_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_12343

open scoped Matrix

/-! ### Hessian majorization bounds for applications -/

section Applications

private lemma dotProduct_transpose_mul_diagonal_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * Matrix.diagonal d * A) *ᵥ x) = ∑ r, d r * (A *ᵥ x) r ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : ∀ u : m → ℝ, x ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ x) := by
    intro u
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Quadratic majorization for least-squares objectives: whenever `Matrix.diagonal d - Aᵀ * A`
is positive semidefinite, the objective `(1 / 2) * ∑ r, ((A *ᵥ x) r - b r) ^ 2` satisfies the
weighted quadratic upper bound with diagonal weights `d`. -/
theorem leastSquares_diag_smooth_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (d : n → ℝ)
    (hd : (Matrix.diagonal d - Aᵀ * A).PosSemidef) (x y : n → ℝ) :
    (1 / 2 : ℝ) * ∑ r, ((A *ᵥ y) r - b r) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ r, ((A *ᵥ x) r - b r) ^ 2 +
        (Aᵀ *ᵥ (A *ᵥ x - b)) ⬝ᵥ (y - x) +
        (1 / 2 : ℝ) * ∑ i, d i * (y i - x i) ^ 2 := by
  classical
  let z : n → ℝ := y - x
  have hy : y = x + z := by ext i; simp [z]
  have hquad : 0 ≤ star z ⬝ᵥ ((Matrix.diagonal d - Aᵀ * A) *ᵥ z) :=
    hd.dotProduct_mulVec_nonneg z
  have hdiag_quad :
      star z ⬝ᵥ ((Matrix.diagonal d - Aᵀ * A) *ᵥ z) =
        (∑ i, d i * z i ^ 2) - ∑ r, (A *ᵥ z) r ^ 2 := by
    have h1 : z ⬝ᵥ (Matrix.diagonal d *ᵥ z) = ∑ i, d i * z i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : z ⬝ᵥ ((Aᵀ * A) *ᵥ z) = ∑ r, (A *ᵥ z) r ^ 2 := by
      simpa using dotProduct_transpose_mul_diagonal_mul_mulVec A (fun _ ↦ 1) z
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  have hquad_le : ∑ r, (A *ᵥ z) r ^ 2 ≤ ∑ i, d i * z i ^ 2 := by linarith
  have hgrad :
      (Aᵀ *ᵥ (A *ᵥ x - b)) ⬝ᵥ z = ∑ r, ((A *ᵥ x) r - b r) * (A *ᵥ z) r := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.sub_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp :
      (1 / 2 : ℝ) * ∑ r, ((A *ᵥ y) r - b r) ^ 2 =
        (1 / 2 : ℝ) * ∑ r, ((A *ᵥ x) r - b r) ^ 2 +
          ∑ r, ((A *ᵥ x) r - b r) * (A *ᵥ z) r +
          (1 / 2 : ℝ) * ∑ r, (A *ᵥ z) r ^ 2 := by
    rw [hy, Matrix.mulVec_add]
    have hterm : ∀ r, ((A *ᵥ x + A *ᵥ z) r - b r) ^ 2 =
        ((A *ᵥ x) r - b r) ^ 2 + 2 * (((A *ᵥ x) r - b r) * (A *ᵥ z) r) + (A *ᵥ z) r ^ 2 :=
      fun r ↦ by simp only [Pi.add_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hexp, hgrad]; dsimp only [z] at *; simp only [Pi.sub_apply] at hquad_le; linarith

/-- Bernoulli variance bound: for any probability vector `p : m → ℝ` with `0 ≤ p r ≤ 1`, the
logistic diagonal weights `p r * (1 - p r)` lie in `[0, 1 / 4]`. -/
theorem logistic_prob_weight_mem {m : Type*} (p : m → ℝ) (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1) (r : m) :
    0 ≤ p r * (1 - p r) ∧ p r * (1 - p r) ≤ 1 / 4 := by
  obtain ⟨h0, h1⟩ := hp r
  refine ⟨mul_nonneg h0 (sub_nonneg.mpr h1), ?_⟩
  nlinarith [sq_nonneg (p r - 1 / 2)]

/-- Logistic regression Hessian upper bound: for any design matrix `A : Matrix m n ℝ` and
diagonal weight vector `w : m → ℝ` with `0 ≤ w r ≤ 1 / 4`, the matrix
`(1 / 4) • (Aᵀ * A) - Aᵀ * Matrix.diagonal w * A` is positive semidefinite. -/
theorem posSemidef_logistic_hessian_le {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    (A : Matrix m n ℝ) (w : m → ℝ) (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1 / 4) :
    ((1 / 4 : ℝ) • (Aᵀ * A) - Aᵀ * Matrix.diagonal w * A).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  have hSymm : ((1 / 4 : ℝ) • (Aᵀ * A) - Aᵀ * Matrix.diagonal w * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ (((1 / 4 : ℝ) • (Aᵀ * A) - Aᵀ * Matrix.diagonal w * A) *ᵥ x) =
        ∑ r, (1 / 4 - w r) * (A *ᵥ x) r ^ 2 := by
    have hmat : (1 / 4 : ℝ) • (Aᵀ * A) - Aᵀ * Matrix.diagonal w * A =
        Aᵀ * Matrix.diagonal (fun r ↦ 1 / 4 - w r) * A := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply (M := Aᵀ) (N := A), Matrix.mul_apply (M := Aᵀ * Matrix.diagonal w),
        Matrix.mul_apply (M := Aᵀ * Matrix.diagonal _)]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [star_trivial, hmat, dotProduct_transpose_mul_diagonal_mul_mulVec]
  rw [hquad]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hw r).2) (sq_nonneg _)

/-- Log-sum-exp Hessian upper bound: for any probability simplex vector `w : n → ℝ` (`0 ≤ w i`
and `∑ i, w i = 1`), the matrix `(1 / 2) • 1 - (Matrix.diagonal w - Matrix.vecMulVec w w)` is
positive semidefinite. -/
theorem posSemidef_logSumExp_hessian_le {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ((1 / 2 : ℝ) • (1 : Matrix n n ℝ) - (Matrix.diagonal w - Matrix.vecMulVec w w)).PosSemidef := by
  have hSymm :
      ((1 / 2 : ℝ) • (1 : Matrix n n ℝ) - (Matrix.diagonal w - Matrix.vecMulVec w w)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  have hquad :
      star v ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix n n ℝ) -
          (Matrix.diagonal w - Matrix.vecMulVec w w)) *ᵥ v) =
        (∑ i, (1 / 2 - w i) * v i ^ 2) + (∑ i, w i * v i) ^ 2 := by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : (∑ i, v i * v i) = ∑ i, v i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
    have h2 : v ⬝ᵥ (Matrix.diagonal w *ᵥ v) = ∑ i, w i * v i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : v ⬝ᵥ (Matrix.vecMulVec w w *ᵥ v) = (∑ i, w i * v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      calc ∑ i, v i * ∑ j, w i * w j * v j
        _ = ∑ i, (w i * v i) * ∑ j, w j * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i, w i * v i) * ∑ j, w j * v j := (Finset.sum_mul _ _ _).symm
        _ = (∑ i, w i * v i) ^ 2 := (sq _).symm
    have hvv : v ⬝ᵥ v = ∑ i, v i ^ 2 := h1
    rw [hvv, h2, h3]
    have hsub : (1 / 2 : ℝ) * (∑ i, v i ^ 2) - ∑ i, w i * v i ^ 2 =
        ∑ i, (1 / 2 - w i) * v i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hquad]
  by_cases hhalf : ∀ i, w i ≤ 1 / 2
  · exact add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hhalf i)) (sq_nonneg _)) (sq_nonneg _)
  · push Not at hhalf
    obtain ⟨i₀, hi₀⟩ := hhalf
    let s := Finset.univ.erase i₀
    let p : ℝ := w i₀
    let A : ℝ := 1 / 2 - p + p ^ 2
    let B : ℝ := ∑ i ∈ s, w i * v i
    have hA_pos : 0 < A := by
      dsimp [A]
      nlinarith [sq_nonneg (p - 1 / 2)]
    have hp_le_one : p ≤ 1 := by
      have hle := Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ i₀)
      linarith
    have hs_sum : ∑ i ∈ s, w i = 1 - p := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
      linarith
    have hsplit_wv : ∑ i, w i * v i = p * v i₀ + B := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ w i * v i) (Finset.mem_univ i₀)
      exact hadd.symm
    have hsplit_diag : ∑ i, (1 / 2 - w i) * v i ^ 2 =
        (1 / 2 - p) * v i₀ ^ 2 + ∑ i ∈ s, (1 / 2 - w i) * v i ^ 2 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ (1 / 2 - w i) * v i ^ 2)
        (Finset.mem_univ i₀)
      exact hadd.symm
    have hdecomp :
        (∑ i, (1 / 2 - w i) * v i ^ 2) + (∑ i, w i * v i) ^ 2 =
          (A * v i₀ ^ 2 + 2 * p * v i₀ * B + B ^ 2) +
            ∑ i ∈ s, (1 / 2 - w i) * v i ^ 2 := by
      rw [hsplit_diag, hsplit_wv]
      dsimp [A]
      ring
    have hsq1 : -(p - 1 / 2) * B ^ 2 ≤ A * (A * v i₀ ^ 2 + 2 * p * v i₀ * B + B ^ 2) := by
      have hid : A * (A * v i₀ ^ 2 + 2 * p * v i₀ * B + B ^ 2) + (p - 1 / 2) * B ^ 2 =
          (A * v i₀ + p * B) ^ 2 := by
        dsimp [A]
        ring
      nlinarith [sq_nonneg (A * v i₀ + p * B)]
    have hcs : B ^ 2 ≤ (1 - p) * ∑ i ∈ s, w i * v i ^ 2 := by
      have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (sq_nonneg _)
      have hid :
          ∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2 =
            2 * (1 - p) * (∑ i ∈ s, w i * v i ^ 2) - 2 * B ^ 2 := by
        have hexp : ∀ i j, w i * w j * (v i - v j) ^ 2 =
            w j * (w i * v i ^ 2) - 2 * ((w i * v i) * (w j * v j)) +
              w i * (w j * v j ^ 2) := fun i j ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ i ∈ s, ∑ j ∈ s, w j * (w i * v i ^ 2) =
            (1 - p) * ∑ i ∈ s, w i * v i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, hs_sum]
        have hs2 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((w i * v i) * (w j * v j)) = 2 * B ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          dsimp [B]
          ring
        have hs3 : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * v j ^ 2) =
            (1 - p) * ∑ j ∈ s, w j * v j ^ 2 := by
          rw [Finset.sum_comm]
          exact hs1
        linarith
      linarith
    have hterm_le :
        (p - 1 / 2) * (1 - p) * (∑ i ∈ s, w i * v i ^ 2) ≤
          A * ∑ i ∈ s, (1 / 2 - w i) * v i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hwi_le : w i ≤ 1 - p := by
        have hle := Finset.single_le_sum (fun j _ ↦ hw0 j) hi
        linarith
      have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_le_one
      have hp_half : 0 < p - 1 / 2 := sub_pos.mpr hi₀
      have h1p_sq_le_A : (1 - p) ^ 2 ≤ A := by
        have hdiff : A - (1 - p) ^ 2 = p - 1 / 2 := by dsimp [A]; ring
        linarith
      have hcoeff : (p - 1 / 2) * (1 - p) * w i ≤ A * (1 / 2 - w i) := by
        calc (p - 1 / 2) * (1 - p) * w i
          _ ≤ (p - 1 / 2) * (1 - p) * (1 - p) :=
              mul_le_mul_of_nonneg_left hwi_le (mul_nonneg hp_half.le h1p_nonneg)
          _ = (p - 1 / 2) * (1 - p) ^ 2 := by ring
          _ ≤ (p - 1 / 2) * A := mul_le_mul_of_nonneg_left h1p_sq_le_A hp_half.le
          _ = A * (p - 1 / 2) := by ring
          _ ≤ A * (1 / 2 - w i) := mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
      calc (p - 1 / 2) * (1 - p) * (w i * v i ^ 2)
        _ = ((p - 1 / 2) * (1 - p) * w i) * v i ^ 2 := by ring
        _ ≤ (A * (1 / 2 - w i)) * v i ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = A * ((1 / 2 - w i) * v i ^ 2) := by ring
    have hprod_nonneg :
        0 ≤ A * ((∑ i, (1 / 2 - w i) * v i ^ 2) + (∑ i, w i * v i) ^ 2) := by
      rw [hdecomp, mul_add]
      have hp_half : 0 < p - 1 / 2 := sub_pos.mpr hi₀
      have hcs' : (p - 1 / 2) * B ^ 2 ≤ (p - 1 / 2) * (1 - p) * ∑ i ∈ s, w i * v i ^ 2 := by
        calc (p - 1 / 2) * B ^ 2
          _ ≤ (p - 1 / 2) * ((1 - p) * ∑ i ∈ s, w i * v i ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hp_half.le
          _ = (p - 1 / 2) * (1 - p) * ∑ i ∈ s, w i * v i ^ 2 := by ring
      linarith [hsq1, hcs', hterm_le]
    exact nonneg_of_mul_nonneg_right hprod_nonneg hA_pos

end Applications

/-! ### Conic duality helpers for diagonal scaling SDPs -/

section ConicHelpers

private lemma isSymm_diagonal_sub {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (w : n → ℝ) :
    (Matrix.diagonal w - C).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.diagonal_transpose, hC.eq]

private lemma posDef_diagonal_sub_of_one_add_sum_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {w : n → ℝ} (hw : ∀ i, 1 + ∑ j, |C i j| ≤ w i) :
    (Matrix.diagonal w - C).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_diagonal_sub hC w)) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hi₀' : x i₀ ≠ 0 := hi₀
  have hquad :
      star x ⬝ᵥ ((Matrix.diagonal w - C) *ᵥ x) =
        (∑ i, w i * x i ^ 2) - ∑ i, ∑ j, C i j * x i * x j := by
    have h1 : x ⬝ᵥ (Matrix.diagonal w *ᵥ x) = ∑ i, w i * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : x ⬝ᵥ (C *ᵥ x) = ∑ i, ∑ j, C i j * x i * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h1, h2]
  have hw_le : (∑ i, x i ^ 2) + (∑ i, ∑ j, |C i j| * x i ^ 2) ≤ ∑ i, w i * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (x i))
    linarith
  have hsymm_abs :
      ∑ i, ∑ j, |C i j| * x i ^ 2 = ∑ i, ∑ j, |C i j| * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hCij : C j i = C i j := congrFun (congrFun hC i) j
    rw [hCij]
  have hdom :
      0 ≤ (∑ i, ∑ j, |C i j| * x i ^ 2) - ∑ i, ∑ j, C i j * x i * x j := by
    have hdouble :
        2 * ((∑ i, ∑ j, |C i j| * x i ^ 2) - ∑ i, ∑ j, C i j * x i * x j) =
          ∑ i, ∑ j, (|C i j| * (x i ^ 2 + x j ^ 2) - 2 * C i j * x i * x j) := by
      calc 2 * ((∑ i, ∑ j, |C i j| * x i ^ 2) - ∑ i, ∑ j, C i j * x i * x j)
        _ = (∑ i, ∑ j, |C i j| * x i ^ 2) + (∑ i, ∑ j, |C i j| * x j ^ 2) -
              2 * ∑ i, ∑ j, C i j * x i * x j := by
            rw [← hsymm_abs]; ring
        _ = ∑ i, ∑ j, (|C i j| * (x i ^ 2 + x j ^ 2) - 2 * C i j * x i * x j) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hnonneg :
        0 ≤ ∑ i, ∑ j, (|C i j| * (x i ^ 2 + x j ^ 2) - 2 * C i j * x i * x j) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hsq : 0 ≤ |C i j| * (|x i| - |x j|) ^ 2 :=
        mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have habs : C i j * x i * x j ≤ |C i j| * |x i| * |x j| := by
        simpa [abs_mul] using le_abs_self (C i j * x i * x j)
      have hxi : x i ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
      have hxj : x j ^ 2 = |x j| ^ 2 := (sq_abs (x j)).symm
      have hident :
          |C i j| * (x i ^ 2 + x j ^ 2) =
            |C i j| * (|x i| - |x j|) ^ 2 + 2 * (|C i j| * |x i| * |x j|) := by
        rw [hxi, hxj]; ring
      linarith
    linarith
  have hx_pos : 0 < ∑ i, x i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀'⟩
  linarith

private noncomputable def negDiagCLM (n : Type*) [Fintype n] :
    Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ n :=
  let L : Matrix.SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ n :=
    { toFun Z := WithLp.toLp 2 (fun i ↦ -(Z.toMatrix i i))
      map_add' Z₁ Z₂ := by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add, Matrix.add_apply]
        ring
      map_smul' r Z := by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_smul, Matrix.smul_apply,
          RingHom.id_apply]
        ring }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

private lemma negDiagCLM_apply {n : Type*} [Fintype n] (Z : Matrix.SymmFrobenius n) (i : n) :
    (negDiagCLM n Z).ofLp i = -(Z.toMatrix i i) := rfl

private lemma isSymm_neg_diagonal {n : Type*} [DecidableEq n] (w : n → ℝ) :
    (-Matrix.diagonal w).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.diagonal_transpose]

private lemma adjoint_negDiagCLM_toMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (w : EuclideanSpace ℝ n) :
    ((negDiagCLM n).adjoint w).toMatrix = -Matrix.diagonal w.ofLp := by
  let S : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (-Matrix.diagonal w.ofLp) (isSymm_neg_diagonal w.ofLp)
  have hAdj : (negDiagCLM n).adjoint w = S := by
    refine ext_inner_right ℝ fun Z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
      Matrix.SymmFrobenius.inner_eq_trace_mul]
    dsimp only [S]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, negDiagCLM_apply, RCLike.inner_apply,
      conj_trivial]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hAdj]
  rfl

end ConicHelpers

/-! ### Three primal–dual SDP models for diagonal scaling matrices -/

section SDPModels

/-! #### Model 1 (`D_L`): Linear cost -/

/-- Primal feasibility for the linear-cost diagonal scaling SDP:
`Matrix.diagonal w - C` is positive semidefinite. -/
def DLPrimalFeasible {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) : Prop :=
  (Matrix.diagonal w - C).PosSemidef

/-- Definitional equality for `DLPrimalFeasible`. -/
lemma dlPrimalFeasible_def {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) :
    DLPrimalFeasible C w = (Matrix.diagonal w - C).PosSemidef := rfl

/-- Characterization of `DLPrimalFeasible`: `Matrix.diagonal w - C` is positive semidefinite. -/
@[simp, grind =] lemma dlPrimalFeasible_iff {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} :
    DLPrimalFeasible C w ↔ (Matrix.diagonal w - C).PosSemidef := .rfl

/-- Primal objective `∑ i, w i` for the linear-cost diagonal scaling SDP. -/
def dlPrimalObj {n : Type*} [Fintype n] (w : n → ℝ) : ℝ :=
  ∑ i, w i

/-- Definitional formula for `dlPrimalObj`. -/
lemma dlPrimalObj_def {n : Type*} [Fintype n] (w : n → ℝ) :
    dlPrimalObj w = ∑ i, w i := rfl

/-- Dual feasibility for the linear-cost diagonal scaling SDP:
`Z` is positive semidefinite with unit diagonal `∀ i, Z i i = 1`. -/
def DLDualFeasible {n : Type*} (Z : Matrix n n ℝ) : Prop :=
  Z.PosSemidef ∧ ∀ i, Z i i = 1

/-- Definitional equality for `DLDualFeasible`. -/
lemma dlDualFeasible_def {n : Type*} (Z : Matrix n n ℝ) :
    DLDualFeasible Z = (Z.PosSemidef ∧ ∀ i, Z i i = 1) := rfl

/-- Characterization of `DLDualFeasible`: `Z.PosSemidef` and `∀ i, Z i i = 1`. -/
@[simp, grind =] lemma dlDualFeasible_iff {n : Type*} {Z : Matrix n n ℝ} :
    DLDualFeasible Z ↔ Z.PosSemidef ∧ ∀ i, Z i i = 1 := .rfl

/-- Dual objective `(C * Z).trace` for the linear-cost diagonal scaling SDP. -/
noncomputable def dlDualObj {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) : ℝ :=
  (C * Z).trace

/-- Definitional formula for `dlDualObj`. -/
lemma dlDualObj_def {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) :
    dlDualObj C Z = (C * Z).trace := rfl

private lemma trace_diagonal_sub_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) (Z : Matrix n n ℝ) :
    ((Matrix.diagonal w - C) * Z).trace = (∑ i, w i * Z i i) - (C * Z).trace := by
  rw [Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- Weak duality for the linear-cost diagonal scaling SDP: for every primal-feasible `w` and
dual-feasible `Z`, `dlDualObj C Z ≤ dlPrimalObj w`. -/
theorem dl_weak_duality {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} {Z : Matrix n n ℝ}
    (hw : DLPrimalFeasible C w) (hZ : DLDualFeasible Z) :
    dlDualObj C Z ≤ dlPrimalObj w := by
  have hnonneg : 0 ≤ ((Matrix.diagonal w - C) * Z).trace := hw.trace_mul_nonneg hZ.1
  rw [trace_diagonal_sub_mul_eq] at hnonneg
  have hdiag : ∑ i, w i * Z i i = dlPrimalObj w := by
    rw [dlPrimalObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hZ.2 i, mul_one]
  rw [hdiag, ← dlDualObj_def] at hnonneg
  linarith

/-- Strong duality and primal–dual attainment for the linear-cost diagonal scaling SDP: for every
symmetric matrix `C`, primal and dual optimal solutions `(w, Z)` exist with zero duality gap. -/
theorem exists_dl_primal_dual_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) :
    ∃ (w : n → ℝ) (Z : Matrix n n ℝ),
      DLPrimalFeasible C w ∧ DLDualFeasible Z ∧
        (∀ w', DLPrimalFeasible C w' → dlPrimalObj w ≤ dlPrimalObj w') ∧
        (∀ Z', DLDualFeasible Z' → dlDualObj C Z' ≤ dlDualObj C Z) ∧
        dlDualObj C Z = dlPrimalObj w := by
  let K := ProperCone.psdCone n; let A := negDiagCLM n
  let b : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let c : Matrix.SymmFrobenius n := -(Matrix.SymmFrobenius.ofIsSymm C hC)
  have hP : K.HasPrimalSlater A b := by
    refine ⟨Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one, ?_, ?_⟩
    · rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one
    · ext i; simp [A, b, negDiagCLM_apply]
  have hD : K.HasDualSlater A c := by
    let w₀ : n → ℝ := fun i ↦ 1 + ∑ j, |C i j|
    refine ⟨WithLp.toLp 2 w₀, ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff, map_sub,
      adjoint_negDiagCLM_toMatrix, WithLp.ofLp_toLp]
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-Matrix.diagonal w₀) =
        Matrix.diagonal w₀ - C := by
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; abel
    rw [hmat]; exact posDef_diagonal_sub_of_one_add_sum_abs_le hC fun _ ↦ le_rfl
  obtain ⟨_, _, _, Z, w, hZopt, hwopt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hw_feas : DLPrimalFeasible C w.ofLp := by
    have hmem := hwopt.1
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
      ProperCone.mem_psdCone_iff, map_sub, adjoint_negDiagCLM_toMatrix] at hmem
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-Matrix.diagonal w.ofLp) =
        Matrix.diagonal w.ofLp - C := by
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; abel
    rwa [hmat] at hmem
  have hZ_feas : DLDualFeasible Z.toMatrix := ⟨hZopt.1.1, fun i ↦ by
    have hi : (A Z).ofLp i = b.ofLp i := congrFun (congrArg WithLp.ofLp hZopt.1.2) i
    simp only [A, b, negDiagCLM_apply] at hi; linarith⟩
  have hgap : dlDualObj C Z.toMatrix = dlPrimalObj w.ofLp := by
    have h1 := (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hZopt).2
    have h2 := (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hwopt).2
    have heq := ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal (c := c) hP
    have hinner : inner ℝ b w = inner ℝ c Z :=
      EReal.coe_eq_coe_iff.mp (h2.symm.trans (heq.trans h1))
    have hbw : inner ℝ b w = -dlPrimalObj w.ofLp := by
      rw [PiLp.inner_apply, dlPrimalObj_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [b]
    have hcZ : inner ℝ c Z = -dlDualObj C Z.toMatrix := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, dlDualObj_def]; simp [c]
    linarith
  exact ⟨w.ofLp, Z.toMatrix, hw_feas, hZ_feas,
    fun w' hw' ↦ hgap ▸ dl_weak_duality hw' hZ_feas,
    fun Z' hZ' ↦ hgap.symm ▸ dl_weak_duality hw_feas hZ', hgap⟩

/-- Complementary-slackness primal recovery for the linear-cost SDP: for any primal-feasible
`w` and dual-feasible `Z` with zero duality gap `dlDualObj C Z = dlPrimalObj w`, every column of
`Z` has squared Euclidean norm at least `1` and `w i` is recovered by least-squares division. -/
theorem dl_primal_recovery {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} {Z : Matrix n n ℝ}
    (hw : DLPrimalFeasible C w) (hZ : DLDualFeasible Z)
    (hgap : dlDualObj C Z = dlPrimalObj w) (i : n) :
    1 ≤ ∑ j, (Z j i) ^ 2 ∧ w i = (∑ j, Z j i * (Z * C) j i) / (∑ j, (Z j i) ^ 2) := by
  have hnorm_ge : 1 ≤ ∑ j, (Z j i) ^ 2 := by
    have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (Z j i)) (Finset.mem_univ i)
    rwa [hZ.2 i, one_pow] at hle
  refine ⟨hnorm_ge, ?_⟩
  let Zs : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm Z (Matrix.isHermitian_iff_isSymm.mp hZ.1.isHermitian)
  let Ss : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal w - C)
      (Matrix.isHermitian_iff_isSymm.mp hw.isHermitian)
  have hZs : Zs ∈ ProperCone.psdCone n := ProperCone.mem_psdCone_iff.mpr hZ.1
  have hSs : Ss ∈ ProperCone.psdCone n := ProperCone.mem_psdCone_iff.mpr hw
  have hinner0 : inner ℝ Zs Ss = 0 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_mul_comm, trace_diagonal_sub_mul_eq]
    have hdiag : ∑ k, w k * Z k k = dlPrimalObj w := by
      rw [dlPrimalObj_def]; refine Finset.sum_congr rfl fun k _ ↦ by rw [hZ.2 k, mul_one]
    rw [hdiag, ← dlDualObj_def, hgap, sub_self]
  have hmul0 : Z * (Matrix.diagonal w - C) = 0 := by
    simpa [Zs, Ss] using
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hZs hSs).mp hinner0
  have hmul_eq : Z * Matrix.diagonal w = Z * C := sub_eq_zero.mp (Matrix.mul_sub Z _ C ▸ hmul0)
  have hsum_eq : w i * (∑ j, (Z j i) ^ 2) = ∑ j, Z j i * (Z * C) j i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Z j i * w i = (Z * C) j i := by
      simpa [Matrix.mul_diagonal] using congrFun (congrFun hmul_eq j) i
    calc w i * (Z j i) ^ 2 = Z j i * (Z j i * w i) := by ring
      _ = Z j i * (Z * C) j i := by rw [hij]
  exact eq_div_of_mul_eq (by linarith) hsum_eq

/-- Primal optimal solution recovery from any dual optimal matrix `Z` of the linear-cost SDP: for
symmetric `C`, if `Z` is dual feasible and maximizes `dlDualObj C`, then
`w i = (∑ j, Z j i * (Z * C) j i) / (∑ j, (Z j i) ^ 2)` has denominators `≥ 1`, is primal
feasible, minimizes `dlPrimalObj`, and attains zero gap `dlDualObj C Z = dlPrimalObj w`. -/
theorem dl_primal_optimal_of_dual_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {Z : Matrix n n ℝ} (hZ : DLDualFeasible Z)
    (hZ_opt : ∀ Z', DLDualFeasible Z' → dlDualObj C Z' ≤ dlDualObj C Z) :
    let w : n → ℝ := fun i ↦ (∑ j, Z j i * (Z * C) j i) / (∑ j, (Z j i) ^ 2)
    (∀ i, 1 ≤ ∑ j, (Z j i) ^ 2) ∧ DLPrimalFeasible C w ∧
      (∀ w', DLPrimalFeasible C w' → dlPrimalObj w ≤ dlPrimalObj w') ∧
      dlDualObj C Z = dlPrimalObj w := by
  intro w
  obtain ⟨wStar, ZStar, hwStar, hZStar, hwStar_opt, _, hgapStar⟩ := exists_dl_primal_dual_optimal hC
  have hgap : dlDualObj C Z = dlPrimalObj wStar :=
    le_antisymm (dl_weak_duality hwStar hZ) (hgapStar ▸ hZ_opt ZStar hZStar)
  have hw_eq : w = wStar := funext fun i ↦ ((dl_primal_recovery hwStar hZ hgap i).2).symm
  rw [hw_eq]
  exact ⟨fun i ↦ (dl_primal_recovery hwStar hZ hgap i).1, hwStar, hwStar_opt, hgap⟩

/-! #### Model 2 (`D_Q`): Quadratic cost -/

/-- Primal feasibility for the quadratic-cost diagonal scaling SDP:
`Matrix.diagonal w - C` is positive semidefinite. -/
def DQPrimalFeasible {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) : Prop :=
  (Matrix.diagonal w - C).PosSemidef

/-- Definitional equality for `DQPrimalFeasible`. -/
lemma dqPrimalFeasible_def {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) :
    DQPrimalFeasible C w = (Matrix.diagonal w - C).PosSemidef := rfl

/-- Characterization of `DQPrimalFeasible`: `Matrix.diagonal w - C` is positive semidefinite. -/
@[simp, grind =] lemma dqPrimalFeasible_iff {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} :
    DQPrimalFeasible C w ↔ (Matrix.diagonal w - C).PosSemidef := .rfl

/-- Primal objective `(1 / 2) * ∑ i, (w i) ^ 2` for the quadratic-cost diagonal scaling SDP. -/
noncomputable def dqPrimalObj {n : Type*} [Fintype n] (w : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (w i) ^ 2

/-- Definitional formula for `dqPrimalObj`. -/
lemma dqPrimalObj_def {n : Type*} [Fintype n] (w : n → ℝ) :
    dqPrimalObj w = (1 / 2 : ℝ) * ∑ i, (w i) ^ 2 := rfl

/-- Dual feasibility for the quadratic-cost diagonal scaling SDP:
`Z` is positive semidefinite. -/
def DQDualFeasible {n : Type*} (Z : Matrix n n ℝ) : Prop :=
  Z.PosSemidef

/-- Definitional equality for `DQDualFeasible`. -/
lemma dqDualFeasible_def {n : Type*} (Z : Matrix n n ℝ) :
    DQDualFeasible Z = Z.PosSemidef := rfl

/-- Characterization of `DQDualFeasible`: `Z.PosSemidef`. -/
@[simp, grind =] lemma dqDualFeasible_iff {n : Type*} {Z : Matrix n n ℝ} :
    DQDualFeasible Z ↔ Z.PosSemidef := .rfl

/-- Dual objective `(C * Z).trace - (1 / 2) * ∑ i, (Z i i) ^ 2` for the quadratic-cost
diagonal scaling SDP. -/
noncomputable def dqDualObj {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) : ℝ :=
  (C * Z).trace - (1 / 2 : ℝ) * ∑ i, (Z i i) ^ 2

/-- Definitional formula for `dqDualObj`. -/
lemma dqDualObj_def {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) :
    dqDualObj C Z = (C * Z).trace - (1 / 2 : ℝ) * ∑ i, (Z i i) ^ 2 := rfl

/-- Exact duality gap identity for the quadratic-cost diagonal scaling SDP. -/
theorem dq_duality_gap_eq {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (w : n → ℝ) (Z : Matrix n n ℝ) :
    dqPrimalObj w - dqDualObj C Z =
      ((Matrix.diagonal w - C) * Z).trace + (1 / 2 : ℝ) * ∑ i, (w i - Z i i) ^ 2 := by
  rw [dqPrimalObj_def, dqDualObj_def, trace_diagonal_sub_mul_eq]
  have hsq : ∀ i, (w i - Z i i) ^ 2 = w i ^ 2 - 2 * (w i * Z i i) + Z i i ^ 2 := fun i ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Weak duality for the quadratic-cost diagonal scaling SDP: for every primal-feasible `w` and
dual-feasible `Z`, `dqDualObj C Z ≤ dqPrimalObj w`. -/
theorem dq_weak_duality {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} {Z : Matrix n n ℝ}
    (hw : DQPrimalFeasible C w) (hZ : DQDualFeasible Z) :
    dqDualObj C Z ≤ dqPrimalObj w := by
  have hgap := dq_duality_gap_eq C w Z
  have h1 : 0 ≤ ((Matrix.diagonal w - C) * Z).trace := hw.trace_mul_nonneg hZ
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i, (w i - Z i i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

private lemma exists_dq_primal_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) :
    ∃ wStar : n → ℝ, DQPrimalFeasible C wStar ∧
      ∀ w, DQPrimalFeasible C w → dqPrimalObj wStar ≤ dqPrimalObj w := by
  let S : Set (EuclideanSpace ℝ n) := {w | DQPrimalFeasible C w.ofLp}
  have hS_closed : IsClosed S := by
    have hcont : Continuous fun w : EuclideanSpace ℝ n ↦ Matrix.diagonal w.ofLp - C := by
      have hlin : Continuous fun w : EuclideanSpace ℝ n ↦ Matrix.diagonal w.ofLp := by
        let L : EuclideanSpace ℝ n →ₗ[ℝ] Matrix n n ℝ :=
          { toFun w := Matrix.diagonal w.ofLp
            map_add' u v := by
              ext i j
              simp only [Matrix.diagonal_apply, WithLp.ofLp_add, Pi.add_apply, Matrix.add_apply]
              split_ifs <;> ring
            map_smul' r u := by
              ext i j
              simp only [Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Matrix.smul_apply]
              split_ifs <;> ring }
        exact LinearMap.continuous_of_finiteDimensional L
      exact hlin.sub continuous_const
    exact isClosed_setOfPred_posSemidef.preimage hcont
  let w₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ 1 + ∑ j, |C i j|)
  have hw₀_mem : w₀ ∈ S :=
    (posDef_diagonal_sub_of_one_add_sum_abs_le hC fun _ ↦ le_rfl).posSemidef
  let B : Set (EuclideanSpace ℝ n) := Metric.closedBall 0 ‖w₀‖
  have hSB_compact : IsCompact (S ∩ B) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ n) ‖w₀‖).inter_left hS_closed
  have hw₀_ball : w₀ ∈ B := Metric.mem_closedBall.mpr (by rw [dist_zero_right])
  have hSB_ne : (S ∩ B).Nonempty := ⟨w₀, hw₀_mem, hw₀_ball⟩
  have hobj_eq : ∀ w : EuclideanSpace ℝ n, dqPrimalObj w.ofLp = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    intro w
    rw [dqPrimalObj_def, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hobj_cont : Continuous fun w : EuclideanSpace ℝ n ↦ dqPrimalObj w.ofLp := by
    simp_rw [hobj_eq]
    fun_prop
  obtain ⟨wStarE, ⟨hwStar_mem, _⟩, hwStar_min⟩ :=
    hSB_compact.exists_isMinOn hSB_ne hobj_cont.continuousOn
  refine ⟨wStarE.ofLp, hwStar_mem, fun w hw ↦ ?_⟩
  let wE : EuclideanSpace ℝ n := WithLp.toLp 2 w
  by_cases hwB : wE ∈ B
  · have hwB' : wE ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) ‖w₀‖ := hwB
    exact hwStar_min ⟨hw, hwB'⟩
  · have hlt : ‖w₀‖ < ‖wE‖ := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hwB
    have hwStar_le_w₀ : dqPrimalObj wStarE.ofLp ≤ dqPrimalObj w₀.ofLp :=
      hwStar_min ⟨hw₀_mem, hw₀_ball⟩
    have hw₀_le_wE : dqPrimalObj w₀.ofLp ≤ dqPrimalObj wE.ofLp := by
      rw [hobj_eq w₀, hobj_eq wE]
      nlinarith [norm_nonneg w₀]
    exact hwStar_le_w₀.trans hw₀_le_wE

private lemma sum_sq_le_sum_mul_of_dq_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {wStar : n → ℝ} (hwStar : DQPrimalFeasible C wStar)
    (hmin : ∀ w, DQPrimalFeasible C w → dqPrimalObj wStar ≤ dqPrimalObj w)
    {w : n → ℝ} (hw : DQPrimalFeasible C w) :
    ∑ i, (wStar i) ^ 2 ≤ ∑ i, wStar i * w i := by
  have hcomb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      DQPrimalFeasible C (fun i ↦ (1 - t) * wStar i + t * w i) := by
    intro t ht0 ht1
    have hmat :
        Matrix.diagonal (fun i ↦ (1 - t) * wStar i + t * w i) - C =
          (1 - t) • (Matrix.diagonal wStar - C) + t • (Matrix.diagonal w - C) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [Matrix.diagonal_apply_ne _ hij]; ring
    rw [dqPrimalFeasible_def, hmat]
    exact (hwStar.smul (sub_nonneg.mpr ht1)).add (hw.smul ht0)
  let a : ℝ := ∑ i, wStar i * (w i - wStar i)
  let b : ℝ := (1 / 2 : ℝ) * ∑ i, (w i - wStar i) ^ 2
  have ha_nonneg : 0 ≤ a := by
    by_contra ha_neg
    push Not at ha_neg
    let t : ℝ := min (1 / 2 : ℝ) ((-a / 2) / (b + 1))
    have hb_nonneg : 0 ≤ b :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hle := hmin _ (hcomb t ht_pos.le ht_le_one)
    have hexp :
        dqPrimalObj (fun i ↦ (1 - t) * wStar i + t * w i) - dqPrimalObj wStar =
          t * (a + t * b) := by
      simp only [dqPrimalObj_def, a, b]
      have hterm : ∀ i,
          ((1 - t) * wStar i + t * w i) ^ 2 - (wStar i) ^ 2 =
            2 * t * (wStar i * (w i - wStar i)) + t ^ 2 * (w i - wStar i) ^ 2 := by
        intro i
        ring
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hatb_nonneg : 0 ≤ a + t * b := by
      have hmul : 0 ≤ t * (a + t * b) := by linarith
      exact nonneg_of_mul_nonneg_right hmul ht_pos
    have htb_le : t * b ≤ -a / 2 := by
      have ht_le : t ≤ (-a / 2) / (b + 1) := min_le_right _ _
      have h1 : t * (b + 1) ≤ -a / 2 := (le_div_iff₀ (by linarith)).mp ht_le
      nlinarith
    linarith
  have hasum : a = (∑ i, wStar i * w i) - ∑ i, (wStar i) ^ 2 := by
    dsimp [a]
    have hterm : ∀ i, wStar i * (w i - wStar i) = wStar i * w i - (wStar i) ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  linarith

/-- Strong duality and primal–dual attainment for the quadratic-cost diagonal scaling SDP: for
every symmetric matrix `C`, primal and dual optimal solutions `(w, Z)` exist with zero duality
gap. -/
theorem exists_dq_primal_dual_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) :
    ∃ (w : n → ℝ) (Z : Matrix n n ℝ),
      DQPrimalFeasible C w ∧ DQDualFeasible Z ∧
        (∀ w', DQPrimalFeasible C w' → dqPrimalObj w ≤ dqPrimalObj w') ∧
        (∀ Z', DQDualFeasible Z' → dqDualObj C Z' ≤ dqDualObj C Z) ∧
        dqDualObj C Z = dqPrimalObj w := by
  obtain ⟨wStar, hwStar, hmin⟩ := exists_dq_primal_optimal hC
  let K := ProperCone.psdCone n
  let A := negDiagCLM n
  let b : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ -wStar i)
  let c : Matrix.SymmFrobenius n := -(Matrix.SymmFrobenius.ofIsSymm C hC)
  have hD : K.HasDualSlater A c := by
    let w₀ : n → ℝ := fun i ↦ 1 + ∑ j, |C i j|
    refine ⟨WithLp.toLp 2 w₀, ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff, map_sub,
      adjoint_negDiagCLM_toMatrix, WithLp.ofLp_toLp]
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-Matrix.diagonal w₀) =
        Matrix.diagonal w₀ - C := by
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      abel
    rw [hmat]
    exact posDef_diagonal_sub_of_one_add_sum_abs_le hC fun _ ↦ le_rfl
  have hdual_mem : ∀ w : EuclideanSpace ℝ n,
      w ∈ K.dualFeasible A c ↔ DQPrimalFeasible C w.ofLp := by
    intro w
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
      map_sub, adjoint_negDiagCLM_toMatrix, dqPrimalFeasible_def]
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-Matrix.diagonal w.ofLp) =
        Matrix.diagonal w.ofLp - C := by
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      abel
    rw [hmat]
  have hdual_le : K.dualOptVal A b c ≤ ((-∑ i, (wStar i) ^ 2 : ℝ) : EReal) := by
    rw [ProperCone.dualOptVal_le_iff]; intro w hw; rw [hdual_mem] at hw
    have hlin := sum_sq_le_sum_mul_of_dq_optimal hwStar hmin hw
    have hbw : inner ℝ b w = -∑ i, wStar i * w.ofLp i := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [b, RCLike.inner_apply, conj_trivial]; ring
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hdual_ge : ((-∑ i, (wStar i) ^ 2 : ℝ) : EReal) ≤ K.dualOptVal A b c := by
    let wStarE : EuclideanSpace ℝ n := WithLp.toLp 2 wStar
    have hwStarE_feas : wStarE ∈ K.dualFeasible A c := (hdual_mem wStarE).mpr hwStar
    have hbw : inner ℝ b wStarE = -∑ i, (wStar i) ^ 2 := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [b, wStarE, RCLike.inner_apply, conj_trivial]; ring
    simpa [hbw] using ProperCone.le_dualOptVal_of_mem (b := b) hwStarE_feas
  have hdual_eq : K.dualOptVal A b c = ((-∑ i, (wStar i) ^ 2 : ℝ) : EReal) :=
    le_antisymm hdual_le hdual_ge
  obtain ⟨Z, hZopt, hZval⟩ :=
    hD.exists_isPrimalOptimal_of_dualOptVal_lt_top (hdual_le.trans_lt (EReal.coe_lt_top _))
  have hZ_feas : DQDualFeasible Z.toMatrix := hZopt.1.1
  have hZ_diag : ∀ i, Z.toMatrix i i = wStar i := fun i ↦ by
    have hi : (A Z).ofLp i = b.ofLp i := congrFun (congrArg WithLp.ofLp hZopt.1.2) i
    simp only [A, b, negDiagCLM_apply] at hi; linarith
  have hCZ : (C * Z.toMatrix).trace = ∑ i, (wStar i) ^ 2 := by
    have hcoe : (inner ℝ c Z : EReal) = ((-∑ i, (wStar i) ^ 2 : ℝ) : EReal) := hZval.trans hdual_eq
    have hcZ : inner ℝ c Z = -(C * Z.toMatrix).trace := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; simp [c]
    linarith [EReal.coe_eq_coe_iff.mp hcoe]
  have hgap : dqDualObj C Z.toMatrix = dqPrimalObj wStar := by
    rw [dqDualObj_def, dqPrimalObj_def, hCZ]; simp_rw [hZ_diag]; ring
  exact ⟨wStar, Z.toMatrix, hwStar, hZ_feas, hmin,
    fun Z' hZ' ↦ hgap.symm ▸ dq_weak_duality hwStar hZ', hgap⟩

/-- Complementary-slackness primal recovery for the quadratic-cost SDP: for any
primal-feasible `w` and dual-feasible `Z` with zero duality gap `dqPrimalObj w = dqDualObj C Z`,
the primal vector satisfies `w i = Z i i` for every `i`. -/
theorem dq_primal_recovery {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {w : n → ℝ} {Z : Matrix n n ℝ}
    (hw : DQPrimalFeasible C w) (hZ : DQDualFeasible Z)
    (hgap : dqPrimalObj w = dqDualObj C Z) : ∀ i, w i = Z i i := by
  have hid := dq_duality_gap_eq C w Z
  have h1 : 0 ≤ ((Matrix.diagonal w - C) * Z).trace := hw.trace_mul_nonneg hZ
  have hsum0 : ∑ i, (w i - Z i i) ^ 2 = 0 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (w i - Z i i)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (w i - Z i i))] at hsum0
  exact fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i)))

/-- Primal optimal solution recovery from any dual optimal matrix `Z` of the quadratic-cost SDP:
for symmetric `C`, if `Z` is dual feasible and maximizes `dqDualObj C`, then `w i = Z i i` is
primal feasible, minimizes `dqPrimalObj`, and attains zero duality gap
`dqPrimalObj w = dqDualObj C Z`. -/
theorem dq_primal_optimal_of_dual_optimal {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {Z : Matrix n n ℝ} (hZ : DQDualFeasible Z)
    (hZ_opt : ∀ Z', DQDualFeasible Z' → dqDualObj C Z' ≤ dqDualObj C Z) :
    let w : n → ℝ := fun i ↦ Z i i
    DQPrimalFeasible C w ∧
      (∀ w', DQPrimalFeasible C w' → dqPrimalObj w ≤ dqPrimalObj w') ∧
      dqPrimalObj w = dqDualObj C Z := by
  intro w
  obtain ⟨wStar, ZStar, hwStar, hZStar, hwStar_opt, _, hgapStar⟩ := exists_dq_primal_dual_optimal hC
  have hgap : dqPrimalObj wStar = dqDualObj C Z :=
    le_antisymm (hgapStar.symm.trans_le (hZ_opt ZStar hZStar)) (dq_weak_duality hwStar hZ)
  have hw_eq : w = wStar := funext fun i ↦ (dq_primal_recovery hwStar hZ hgap i).symm
  rw [hw_eq]; exact ⟨hwStar, hwStar_opt, hgap⟩

/-! #### Model 3 (`L`): Minimax / Lipschitz constant model -/

/-- Primal feasibility for the minimax Lipschitz SDP: `t • 1 - C` is positive semidefinite. -/
def MinimaxPrimalFeasible {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (t : ℝ) : Prop :=
  (t • (1 : Matrix n n ℝ) - C).PosSemidef

/-- Definitional equality for `MinimaxPrimalFeasible`. -/
lemma minimaxPrimalFeasible_def {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (t : ℝ) :
    MinimaxPrimalFeasible C t = (t • (1 : Matrix n n ℝ) - C).PosSemidef := rfl

/-- Characterization of `MinimaxPrimalFeasible`: `(t • 1 - C).PosSemidef`. -/
@[simp, grind =] lemma minimaxPrimalFeasible_iff {n : Type*} [DecidableEq n]
    {C : Matrix n n ℝ} {t : ℝ} :
    MinimaxPrimalFeasible C t ↔ (t • (1 : Matrix n n ℝ) - C).PosSemidef := .rfl

/-- Epigraph equivalence for the minimax Lipschitz SDP: `t • 1 - C` is positive semidefinite
if and only if there exists `w` bounded above by `t` with `Matrix.diagonal w - C` positive
semidefinite. -/
theorem minimaxPrimalFeasible_iff_exists_diagonal {n : Type*} [DecidableEq n]
    (C : Matrix n n ℝ) (t : ℝ) :
    MinimaxPrimalFeasible C t ↔
      ∃ w : n → ℝ, (∀ i, w i ≤ t) ∧ (Matrix.diagonal w - C).PosSemidef := by
  refine ⟨fun ht ↦ ⟨fun _ ↦ t, fun _ ↦ le_rfl, ?_⟩, fun ⟨w, hwt, hw⟩ ↦ ?_⟩
  · have hdiag : Matrix.diagonal (fun _ : n ↦ t) = t • (1 : Matrix n n ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rwa [minimaxPrimalFeasible_def, ← hdiag] at ht
  · have hmat : t • (1 : Matrix n n ℝ) - C =
        Matrix.diagonal (fun i ↦ t - w i) + (Matrix.diagonal w - C) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [minimaxPrimalFeasible_def, hmat]
    exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hwt i)).add hw

/-- Dual feasibility for the minimax Lipschitz SDP:
`Z` is positive semidefinite with unit trace `Z.trace = 1`. -/
def MinimaxDualFeasible {n : Type*} [Fintype n] (Z : Matrix n n ℝ) : Prop :=
  Z.PosSemidef ∧ Z.trace = 1

/-- Definitional equality for `MinimaxDualFeasible`. -/
lemma minimaxDualFeasible_def {n : Type*} [Fintype n] (Z : Matrix n n ℝ) :
    MinimaxDualFeasible Z = (Z.PosSemidef ∧ Z.trace = 1) := rfl

/-- Characterization of `MinimaxDualFeasible`: `Z.PosSemidef` and `Z.trace = 1`. -/
@[simp, grind =] lemma minimaxDualFeasible_iff {n : Type*} [Fintype n] {Z : Matrix n n ℝ} :
    MinimaxDualFeasible Z ↔ Z.PosSemidef ∧ Z.trace = 1 :=
  Iff.rfl

/-- Dual objective `(C * Z).trace` for the minimax Lipschitz SDP. -/
noncomputable def minimaxDualObj {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) : ℝ :=
  (C * Z).trace

/-- Definitional formula for `minimaxDualObj`. -/
lemma minimaxDualObj_def {n : Type*} [Fintype n] (C Z : Matrix n n ℝ) :
    minimaxDualObj C Z = (C * Z).trace := rfl

/-- Weak duality for the minimax Lipschitz SDP: for every primal-feasible `t` and dual-feasible
`Z`, `minimaxDualObj C Z ≤ t`. -/
theorem minimax_weak_duality {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {t : ℝ} {Z : Matrix n n ℝ}
    (ht : MinimaxPrimalFeasible C t) (hZ : MinimaxDualFeasible Z) :
    minimaxDualObj C Z ≤ t := by
  have hnonneg : 0 ≤ ((t • (1 : Matrix n n ℝ) - C) * Z).trace := ht.trace_mul_nonneg hZ.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hZ.2, mul_one, ← minimaxDualObj_def] at hnonneg
  linarith

private noncomputable def negTraceCLM (n : Type*) [Fintype n] :
    Matrix.SymmFrobenius n →L[ℝ] ℝ :=
  let L : Matrix.SymmFrobenius n →ₗ[ℝ] ℝ :=
    { toFun Z := -(Z.toMatrix.trace)
      map_add' Z₁ Z₂ := by
        simp only [map_add, Matrix.trace_add]
        ring
      map_smul' r Z := by
        simp only [map_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

private lemma negTraceCLM_apply {n : Type*} [Fintype n] (Z : Matrix.SymmFrobenius n) :
    negTraceCLM n Z = -(Z.toMatrix.trace) := rfl

private lemma isSymm_neg_smul_one {n : Type*} [DecidableEq n] (t : ℝ) :
    (-(t • (1 : Matrix n n ℝ))).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one]

private lemma adjoint_negTraceCLM_toMatrix {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ) :
    ((negTraceCLM n).adjoint t).toMatrix = -(t • (1 : Matrix n n ℝ)) := by
  let S : Matrix.SymmFrobenius n :=
    Matrix.SymmFrobenius.ofIsSymm (-(t • (1 : Matrix n n ℝ))) (isSymm_neg_smul_one t)
  have hAdj : (negTraceCLM n).adjoint t = S := by
    refine ext_inner_right ℝ fun Z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, Matrix.SymmFrobenius.inner_eq_trace_mul]
    dsimp only [S]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, negTraceCLM_apply, RCLike.inner_apply,
      conj_trivial]
    ring
  rw [hAdj]
  rfl

/-- Strong duality and primal–dual attainment for the minimax Lipschitz SDP: when `n` is nonempty,
for every symmetric matrix `C`, primal and dual optimal solutions `(t, Z)` exist with zero
duality gap. -/
theorem exists_minimax_primal_dual_optimal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) :
    ∃ (t : ℝ) (Z : Matrix n n ℝ),
      MinimaxPrimalFeasible C t ∧ MinimaxDualFeasible Z ∧
        (∀ t', MinimaxPrimalFeasible C t' → t ≤ t') ∧
        (∀ Z', MinimaxDualFeasible Z' → minimaxDualObj C Z' ≤ minimaxDualObj C Z) ∧
        minimaxDualObj C Z = t := by
  let K := ProperCone.psdCone n
  let A := negTraceCLM n
  let b : ℝ := -1
  let c : Matrix.SymmFrobenius n := -(Matrix.SymmFrobenius.ofIsSymm C hC)
  let N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hP : K.HasPrimalSlater A b := by
    refine ⟨N⁻¹ • Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one, ?_, ?_⟩
    · rw [ProperCone.mem_interior_psdCone_iff, map_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one.smul (inv_pos.mpr hN_pos)
    · rw [negTraceCLM_apply, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hN_pos.ne']
  have hD : K.HasDualSlater A c := by
    let t₀ : ℝ := 1 + ∑ i, ∑ j, |C i j|
    refine ⟨t₀, ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff, map_sub,
      adjoint_negTraceCLM_toMatrix]
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-(t₀ • (1 : Matrix n n ℝ))) =
        Matrix.diagonal (fun _ ↦ t₀) - C := by
      ext i j
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hmat]
    refine posDef_diagonal_sub_of_one_add_sum_abs_le hC fun i ↦ ?_
    have hle := Finset.single_le_sum (f := fun k ↦ ∑ j, |C k j|)
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (C k j)) (Finset.mem_univ i)
    linarith
  obtain ⟨_, _, _, Z, t, hZopt, htopt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have ht_feas : MinimaxPrimalFeasible C t := by
    have hmem := htopt.1
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
      ProperCone.mem_psdCone_iff] at hmem
    dsimp only [c] at hmem
    rw [map_sub, adjoint_negTraceCLM_toMatrix] at hmem
    have hmat : (-Matrix.SymmFrobenius.ofIsSymm C hC).toMatrix - (-(t • (1 : Matrix n n ℝ))) =
        t • (1 : Matrix n n ℝ) - C := by
      simp only [map_neg, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      abel
    rwa [hmat, ← minimaxPrimalFeasible_def] at hmem
  have hZ_feas : MinimaxDualFeasible Z.toMatrix := by
    refine ⟨hZopt.1.1, ?_⟩
    have htr : -(Z.toMatrix.trace) = -1 := hZopt.1.2
    linarith
  have hgap : minimaxDualObj C Z.toMatrix = t := by
    have h1 := (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hZopt).2
    have h2 := (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp htopt).2
    have heq := ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal (c := c) hP
    have hinner : inner ℝ b t = inner ℝ c Z :=
      EReal.coe_eq_coe_iff.mp (h2.symm.trans (heq.trans h1))
    have hbt : inner ℝ b t = -t := by
      rw [RCLike.inner_apply, conj_trivial]
      ring
    have hcZ : inner ℝ c Z = -minimaxDualObj C Z.toMatrix := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, minimaxDualObj_def]
      simp [c]
    linarith
  exact ⟨t, Z.toMatrix, ht_feas, hZ_feas,
    fun t' ht' ↦ hgap ▸ minimax_weak_duality ht' hZ_feas,
    fun Z' hZ' ↦ hgap.symm ▸ minimax_weak_duality ht_feas hZ', hgap⟩

end SDPModels

/-! ### Block-coordinate maximization (BCM) row updates -/

section BCMUpdates

/-- Row update `g ↦ ‖g‖⁻¹ • g` for the block-coordinate maximization algorithm on the linear-cost
SDP dual. -/
noncomputable def bcmLRowUpdate {k : ℕ} (g : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  (‖g‖⁻¹ : ℝ) • g

/-- Definitional formula for `bcmLRowUpdate`. -/
lemma bcmLRowUpdate_def {k : ℕ} (g : EuclideanSpace ℝ (Fin k)) :
    bcmLRowUpdate g = (‖g‖⁻¹ : ℝ) • g := rfl

/-- When `g ≠ 0`, `bcmLRowUpdate g` has unit Euclidean norm `‖bcmLRowUpdate g‖ = 1`. -/
theorem norm_bcmLRowUpdate {k : ℕ} {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0) :
    ‖bcmLRowUpdate g‖ = 1 := by
  rw [bcmLRowUpdate_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

/-- Optimality of `bcmLRowUpdate g`: for any `g ≠ 0`, `bcmLRowUpdate g` maximizes `b ↦ inner ℝ g b`
over the unit sphere `{b | ‖b‖ = 1}`. -/
theorem bcmLRowUpdate_optimal {k : ℕ} {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0)
    {b : EuclideanSpace ℝ (Fin k)} (hb : ‖b‖ = 1) :
    inner ℝ g b ≤ inner ℝ g (bcmLRowUpdate g) := by
  have hval : inner ℝ g (bcmLRowUpdate g) = ‖g‖ := by
    rw [bcmLRowUpdate_def, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  have hcs : inner ℝ g b ≤ ‖g‖ * ‖b‖ := real_inner_le_norm g b
  rw [hb, mul_one] at hcs
  linarith

/-- Existence and uniqueness of a positive root of the depressed cubic `t ^ 3 - c * t - r = 0`
for any `c : ℝ` and `r > 0`. -/
theorem existsUnique_pos_cubic_root (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃! t : ℝ, 0 < t ∧ t ^ 3 - c * t - r = 0 := by
  let p : ℝ → ℝ := fun t ↦ t ^ 3 - c * t - r
  let M : ℝ := |c| + r + 1
  have hM_gt_one : 1 < M := by
    dsimp [M]
    linarith [abs_nonneg c]
  have hM_pos : 0 < M := by linarith
  have hp0 : p 0 = -r := by dsimp [p]; ring
  have hpM_pos : 0 < p M := by
    have hcM : c * M ≤ |c| * M := mul_le_mul_of_nonneg_right (le_abs_self c) hM_pos.le
    have hrM : r < r * M := lt_mul_of_one_lt_right hr hM_gt_one
    have hM2 : (|c| + r) * M < M * M := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hM_pos
    have hM3 : M * M < M ^ 3 := by
      calc M * M = M ^ 2 * 1 := by ring
        _ < M ^ 2 * M := mul_lt_mul_of_pos_left hM_gt_one (sq_pos_of_pos hM_pos)
        _ = M ^ 3 := by ring
    dsimp [p]
    linarith
  have hcont : ContinuousOn p (Set.Icc 0 M) := by
    dsimp [p]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (p 0) (p M) := ⟨by linarith, hpM_pos.le⟩
  obtain ⟨t₁, ⟨ht₁_ge, _⟩, ht₁_eq⟩ := intermediate_value_Icc hM_pos.le hcont hmem
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_ge fun h0 ↦ ?_
    rw [← h0, hp0] at ht₁_eq
    linarith
  refine ⟨t₁, ⟨ht₁_pos, ht₁_eq⟩, fun t₂ ⟨ht₂_pos, ht₂_eq⟩ ↦ ?_⟩
  have hc_eq : c = t₁ ^ 2 - r / t₁ := by
    have hne : t₁ ≠ 0 := ht₁_pos.ne'
    dsimp [p] at ht₁_eq
    field_simp
    linarith
  have hfac :
      (t₂ - t₁) * (t₂ ^ 2 + t₁ * t₂ + r / t₁) = 0 := by
    have hne : t₁ ≠ 0 := ht₁_pos.ne'
    have hpoly :
        (t₂ - t₁) * (t₂ ^ 2 + t₁ * t₂ + r / t₁) =
          t₂ ^ 3 - (t₁ ^ 2 - r / t₁) * t₂ - r := by
      field_simp
      ring
    rw [hpoly, ← hc_eq]
    exact ht₂_eq
  have hpos_fac : 0 < t₂ ^ 2 + t₁ * t₂ + r / t₁ := by positivity
  have hsub : t₂ - t₁ = 0 := (mul_eq_zero.mp hfac).resolve_right hpos_fac.ne'
  linarith

/-- Unique positive root of `t ^ 3 - c * t - r = 0` for `r > 0` (and `0` otherwise). -/
noncomputable def posCubicRoot (c r : ℝ) : ℝ :=
  if hr : 0 < r then Classical.choose (existsUnique_pos_cubic_root c hr).exists else 0

/-- Definitional formula for `posCubicRoot`. -/
lemma posCubicRoot_def (c r : ℝ) :
    posCubicRoot c r =
      if hr : 0 < r then Classical.choose (existsUnique_pos_cubic_root c hr).exists else 0 :=
  rfl

/-- For `r > 0`, `posCubicRoot c r` is strictly positive. -/
theorem posCubicRoot_pos (c : ℝ) {r : ℝ} (hr : 0 < r) : 0 < posCubicRoot c r := by
  simp only [posCubicRoot_def, hr, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_pos_cubic_root c hr).exists).1

/-- For `r > 0`, `posCubicRoot c r` satisfies
`(posCubicRoot c r) ^ 3 - c * posCubicRoot c r - r = 0`. -/
theorem posCubicRoot_spec (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (posCubicRoot c r) ^ 3 - c * posCubicRoot c r - r = 0 := by
  simp only [posCubicRoot_def, hr, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_pos_cubic_root c hr).exists).2

/-- Any positive root `t > 0` of `t ^ 3 - c * t - r = 0` equals `posCubicRoot c r`. -/
theorem posCubicRoot_eq_of_root {c r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hroot : t ^ 3 - c * t - r = 0) :
    posCubicRoot c r = t :=
  (existsUnique_pos_cubic_root c hr).unique ⟨posCubicRoot_pos c hr, posCubicRoot_spec c hr⟩
    ⟨ht, hroot⟩

/-- Row update `(c, g) ↦ (posCubicRoot c ‖g‖ / ‖g‖) • g` for the block-coordinate maximization
algorithm on the quadratic-cost SDP dual. -/
noncomputable def bcmQRowUpdate {k : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  (posCubicRoot c ‖g‖ / ‖g‖) • g

/-- Definitional formula for `bcmQRowUpdate`. -/
lemma bcmQRowUpdate_def {k : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin k)) :
    bcmQRowUpdate c g = (posCubicRoot c ‖g‖ / ‖g‖) • g := rfl

/-- When `g ≠ 0` and `tStar > 0` solves `tStar ^ 3 - c * tStar - ‖g‖ = 0`, `bcmQRowUpdate c g`
equals `(tStar / ‖g‖) • g`. -/
theorem bcmQRowUpdate_eq_of_root {k : ℕ} {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0)
    {c tStar : ℝ} (ht : 0 < tStar) (hroot : tStar ^ 3 - c * tStar - ‖g‖ = 0) :
    bcmQRowUpdate c g = (tStar / ‖g‖) • g := by
  rw [bcmQRowUpdate_def, posCubicRoot_eq_of_root (norm_pos_iff.mpr hg) ht hroot]

/-- When `g ≠ 0`, `‖bcmQRowUpdate c g‖ = posCubicRoot c ‖g‖`. -/
theorem norm_bcmQRowUpdate {k : ℕ} (c : ℝ) {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0) :
    ‖bcmQRowUpdate c g‖ = posCubicRoot c ‖g‖ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have ht_pos : 0 < posCubicRoot c ‖g‖ := posCubicRoot_pos c hg_pos
  rw [bcmQRowUpdate_def, norm_smul, Real.norm_of_nonneg (div_pos ht_pos hg_pos).le,
    div_mul_cancel₀ _ hg_pos.ne']

/-- Global optimality of the scaled vector `(tStar / ‖g‖) • g` for the BCM subproblem of the
quadratic-cost SDP dual, proved via the exact sum-of-squares gap identity. -/
theorem bcmQRowUpdate_optimal_of_root {k : ℕ} {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0)
    {c tStar : ℝ} (ht : 0 < tStar) (hroot : tStar ^ 3 - c * tStar - ‖g‖ = 0)
    (b : EuclideanSpace ℝ (Fin k)) :
    2 * inner ℝ g b + c * ‖b‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 4 ≤
      2 * inner ℝ g ((tStar / ‖g‖) • g) + c * ‖(tStar / ‖g‖) • g‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(tStar / ‖g‖) • g‖ ^ 4 := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let bStar : EuclideanSpace ℝ (Fin k) := (tStar / ‖g‖) • g
  have hbStar_norm : ‖bStar‖ = tStar := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos ht hg_pos).le, div_mul_cancel₀ _ hg_pos.ne']
  have hbStar_inner : inner ℝ g bStar = tStar * ‖g‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hg_pos.ne']
  have hc_eq : c = tStar ^ 2 - ‖g‖ / tStar := by
    field_simp [ht.ne']
    linarith
  have hgap :
      (2 * inner ℝ g bStar + c * ‖bStar‖ ^ 2 - (1 / 2 : ℝ) * ‖bStar‖ ^ 4) -
        (2 * inner ℝ g b + c * ‖b‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 4) =
        2 * (‖g‖ * ‖b‖ - inner ℝ g b) + (‖g‖ / tStar) * (tStar - ‖b‖) ^ 2 +
          (1 / 2 : ℝ) * (tStar ^ 2 - ‖b‖ ^ 2) ^ 2 := by
    rw [hbStar_norm, hbStar_inner, hc_eq]
    field_simp [ht.ne']
    ring
  have h1 : 0 ≤ 2 * (‖g‖ * ‖b‖ - inner ℝ g b) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (real_inner_le_norm g b))
  have h2 : 0 ≤ (‖g‖ / tStar) * (tStar - ‖b‖) ^ 2 :=
    mul_nonneg (div_nonneg hg_pos.le ht.le) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * (tStar ^ 2 - ‖b‖ ^ 2) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-- Global optimality of `bcmQRowUpdate c g` for the unconstrained block-coordinate maximization
subproblem of the quadratic-cost SDP dual. -/
theorem bcmQRowUpdate_optimal {k : ℕ} {g : EuclideanSpace ℝ (Fin k)} (hg : g ≠ 0)
    (c : ℝ) (b : EuclideanSpace ℝ (Fin k)) :
    2 * inner ℝ g b + c * ‖b‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 4 ≤
      2 * inner ℝ g (bcmQRowUpdate c g) + c * ‖bcmQRowUpdate c g‖ ^ 2 -
        (1 / 2 : ℝ) * ‖bcmQRowUpdate c g‖ ^ 4 := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  exact bcmQRowUpdate_optimal_of_root hg (posCubicRoot_pos c hg_pos) (posCubicRoot_spec c hg_pos) b

/-- Gram matrix `Z_{i j} = inner ℝ (B i) (B j)` associated with a row-factorization family
`B : n → EuclideanSpace ℝ (Fin k)` in the Burer–Monteiro parameterization `Z = B Bᵀ`. -/
noncomputable def bmGramMatrix {n : Type*} {k : ℕ} (B : n → EuclideanSpace ℝ (Fin k)) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ inner ℝ (B i) (B j)

/-- Definitional formula for `bmGramMatrix`. -/
lemma bmGramMatrix_def {n : Type*} {k : ℕ} (B : n → EuclideanSpace ℝ (Fin k)) :
    bmGramMatrix B = Matrix.of fun i j ↦ inner ℝ (B i) (B j) := rfl

/-- Entry `(i, j)` of `bmGramMatrix B` equals `inner ℝ (B i) (B j)`. -/
@[simp, grind =] lemma bmGramMatrix_apply {n : Type*} {k : ℕ}
    (B : n → EuclideanSpace ℝ (Fin k)) (i j : n) :
    bmGramMatrix B i j = inner ℝ (B i) (B j) := rfl

/-- Every Burer–Monteiro Gram matrix `bmGramMatrix B` is positive semidefinite. -/
theorem posSemidef_bmGramMatrix {n : Type*} [Finite n] {k : ℕ}
    (B : n → EuclideanSpace ℝ (Fin k)) :
    (bmGramMatrix B).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  have hSymm : (bmGramMatrix B).IsSymm := by ext i j; simp [real_inner_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  have hsum :
      star x ⬝ᵥ ((bmGramMatrix B) *ᵥ x) = ‖∑ i, x i • B i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [star_trivial, dotProduct, Matrix.mulVec, bmGramMatrix_apply, Finset.mul_sum,
      inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sq_nonneg _

/-- Row gradient vector `g_j = ∑ i ≠ j, C j i • B i` in Algorithms 3 and 4. -/
noncomputable def bmRowGrad {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (C : Matrix n n ℝ) (B : n → EuclideanSpace ℝ (Fin k)) (j : n) :
    EuclideanSpace ℝ (Fin k) :=
  ∑ i ∈ Finset.univ.erase j, C j i • B i

/-- Definitional formula for `bmRowGrad`. -/
lemma bmRowGrad_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (C : Matrix n n ℝ) (B : n → EuclideanSpace ℝ (Fin k)) (j : n) :
    bmRowGrad C B j = ∑ i ∈ Finset.univ.erase j, C j i • B i := rfl

private lemma trace_mul_bmGramMatrix_update_sub {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {C : Matrix n n ℝ} (hC : C.IsSymm) (B : n → EuclideanSpace ℝ (Fin k))
    (j : n) (b : EuclideanSpace ℝ (Fin k)) :
    (C * bmGramMatrix (Function.update B j b)).trace - (C * bmGramMatrix B).trace =
      (2 * inner ℝ (bmRowGrad C B j) b + C j j * ‖b‖ ^ 2) -
        (2 * inner ℝ (bmRowGrad C B j) (B j) + C j j * ‖B j‖ ^ 2) := by
  let B' := Function.update B j b
  have htr : ∀ M : n → EuclideanSpace ℝ (Fin k),
      (C * bmGramMatrix M).trace = ∑ p, ∑ q, C p q * inner ℝ (M p) (M q) := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bmGramMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_comm (M q) (M p)]
  have hsplit : ∀ M : n → EuclideanSpace ℝ (Fin k),
      (∀ i ≠ j, M i = B i) →
        ∑ p, ∑ q, C p q * inner ℝ (M p) (M q) =
          (∑ p ∈ Finset.univ.erase j, ∑ q ∈ Finset.univ.erase j, C p q * inner ℝ (B p) (B q)) +
            (2 * inner ℝ (bmRowGrad C B j) (M j) + C j j * ‖M j‖ ^ 2) := by
    intro M hM
    have hp := Finset.add_sum_erase Finset.univ
      (fun p ↦ ∑ q, C p q * inner ℝ (M p) (M q)) (Finset.mem_univ j)
    have hq_j := Finset.add_sum_erase Finset.univ
      (fun q ↦ C j q * inner ℝ (M j) (M q)) (Finset.mem_univ j)
    have hq_other : ∀ p ∈ Finset.univ.erase j,
        ∑ q, C p q * inner ℝ (M p) (M q) =
          C p j * inner ℝ (B p) (M j) +
            ∑ q ∈ Finset.univ.erase j, C p q * inner ℝ (B p) (B q) := by
      intro p hp_mem
      have hp_ne : p ≠ j := Finset.ne_of_mem_erase hp_mem
      have hq := Finset.add_sum_erase Finset.univ
        (fun q ↦ C p q * inner ℝ (M p) (M q)) (Finset.mem_univ j)
      rw [← hq, hM p hp_ne]
      congr 1
      refine Finset.sum_congr rfl fun q hq_mem ↦ ?_
      rw [hM q (Finset.ne_of_mem_erase hq_mem)]
    have hrow_grad1 :
        ∑ q ∈ Finset.univ.erase j, C j q * inner ℝ (M j) (M q) =
          inner ℝ (bmRowGrad C B j) (M j) := by
      rw [bmRowGrad_def, sum_inner]
      refine Finset.sum_congr rfl fun q hq_mem ↦ ?_
      rw [hM q (Finset.ne_of_mem_erase hq_mem), inner_smul_left, RCLike.conj_to_real,
        real_inner_comm]
    have hrow_grad2 :
        ∑ p ∈ Finset.univ.erase j, C p j * inner ℝ (B p) (M j) =
          inner ℝ (bmRowGrad C B j) (M j) := by
      rw [bmRowGrad_def, sum_inner]
      refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
      have hCpj : C p j = C j p := congrFun (congrFun hC j) p
      rw [hCpj, inner_smul_left, RCLike.conj_to_real]
    rw [← hp, ← hq_j, Finset.sum_congr rfl hq_other, Finset.sum_add_distrib, hrow_grad1,
      hrow_grad2, real_inner_self_eq_norm_sq]
    ring
  rw [htr B', htr B, hsplit B' (fun i hi ↦ Function.update_of_ne hi b B),
    hsplit B (fun _ _ ↦ rfl)]
  have hBj : B' j = b := Function.update_self j b B
  rw [hBj]
  ring

/-- Single-row BCM step optimality for `D_L`: updating row `j` of `B` to
`bcmLRowUpdate (bmRowGrad C B j)` maximizes `dlDualObj C (bmGramMatrix (Function.update B j b))`
over all unit-norm rows `‖b‖ = 1`. -/
theorem dlDualObj_bmGramMatrix_update_le {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {C : Matrix n n ℝ} (hC : C.IsSymm) (B : n → EuclideanSpace ℝ (Fin k))
    (j : n) (hg : bmRowGrad C B j ≠ 0) {b : EuclideanSpace ℝ (Fin k)} (hb : ‖b‖ = 1) :
    dlDualObj C (bmGramMatrix (Function.update B j b)) ≤
      dlDualObj C (bmGramMatrix (Function.update B j (bcmLRowUpdate (bmRowGrad C B j)))) := by
  have hopt := bcmLRowUpdate_optimal hg hb
  have hnorm_opt := norm_bcmLRowUpdate hg
  have h1 := trace_mul_bmGramMatrix_update_sub hC B j b
  have h2 := trace_mul_bmGramMatrix_update_sub hC B j (bcmLRowUpdate (bmRowGrad C B j))
  simp only [dlDualObj_def]
  rw [hb] at h1
  rw [hnorm_opt] at h2
  linarith

/-- Single-row BCM step optimality for `D_Q`: updating row `j` of `B` to
`bcmQRowUpdate (C j j) (bmRowGrad C B j)` maximizes
`dqDualObj C (bmGramMatrix (Function.update B j b))` over all `b : EuclideanSpace ℝ (Fin k)`. -/
theorem dqDualObj_bmGramMatrix_update_le {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {C : Matrix n n ℝ} (hC : C.IsSymm) (B : n → EuclideanSpace ℝ (Fin k))
    (j : n) (hg : bmRowGrad C B j ≠ 0) (b : EuclideanSpace ℝ (Fin k)) :
    dqDualObj C (bmGramMatrix (Function.update B j b)) ≤
      dqDualObj C
        (bmGramMatrix (Function.update B j (bcmQRowUpdate (C j j) (bmRowGrad C B j)))) := by
  have hopt := bcmQRowUpdate_optimal hg (C j j) b
  have htr1 := trace_mul_bmGramMatrix_update_sub hC B j b
  have htr2 :=
    trace_mul_bmGramMatrix_update_sub hC B j (bcmQRowUpdate (C j j) (bmRowGrad C B j))
  have hdiag_diff : ∀ M : n → EuclideanSpace ℝ (Fin k),
      (∀ i ≠ j, M i = B i) →
        (∑ i, (bmGramMatrix M i i) ^ 2) - (∑ i, (bmGramMatrix B i i) ^ 2) =
          ‖M j‖ ^ 4 - ‖B j‖ ^ 4 := by
    intro M hM
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i ↦ (bmGramMatrix M i i) ^ 2) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun i ↦ (bmGramMatrix B i i) ^ 2) (Finset.mem_univ j)
    have hrest :
        ∑ i ∈ Finset.univ.erase j, (bmGramMatrix M i i) ^ 2 =
          ∑ i ∈ Finset.univ.erase j, (bmGramMatrix B i i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [bmGramMatrix_apply, bmGramMatrix_apply, hM i (Finset.ne_of_mem_erase hi)]
    have hdiag_norm : ∀ v : EuclideanSpace ℝ (Fin k), (inner ℝ v v) ^ 2 = ‖v‖ ^ 4 := by
      intro v
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [← h1, ← h2, hrest, bmGramMatrix_apply, bmGramMatrix_apply, hdiag_norm, hdiag_norm]
    ring
  have hd1 := hdiag_diff (Function.update B j b) (fun i hi ↦ Function.update_of_ne hi b B)
  have hd2 := hdiag_diff (Function.update B j (bcmQRowUpdate (C j j) (bmRowGrad C B j)))
    (fun i hi ↦ Function.update_of_ne hi _ B)
  rw [Function.update_self] at hd1 hd2
  simp only [dqDualObj_def]
  linarith

end BCMUpdates

/-! ### Concrete 2 × 2 benchmark witness -/

section BenchmarkWitness

/-- Concrete `2 × 2` symmetric cost matrix `C = Matrix.of ![![2, 1], ![1, 2]]` with exact
primal–dual optimal solutions `(w*, Z*)` for all three SDP models and exact BCM cubic update
`t* = 2` for `c = 1, ‖g‖ = 6`. -/
theorem fin2_diagonalScaling_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let w : Fin 2 → ℝ := fun _ ↦ 3
    let ZL : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let ZQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 3], ![3, 3]]
    let ZM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
    DLPrimalFeasible C w ∧ DLDualFeasible ZL ∧ dlDualObj C ZL = dlPrimalObj w ∧
      DQPrimalFeasible C w ∧ DQDualFeasible ZQ ∧ dqDualObj C ZQ = dqPrimalObj w ∧
      MinimaxPrimalFeasible C 3 ∧ MinimaxDualFeasible ZM ∧ minimaxDualObj C ZM = 3 ∧
      posCubicRoot 1 6 = 2 := by
  intro C w ZL ZQ ZM
  have hSymm_diag : (Matrix.diagonal w - C).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, w]
  have hpsd_diag : (Matrix.diagonal w - C).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hSymm_diag) fun x ↦ ?_
    have hq : star x ⬝ᵥ ((Matrix.diagonal w - C) *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_apply, Fin.sum_univ_two, C, w]
      ring
    rw [hq]; positivity
  have hpsd_ZL : ZL.PosSemidef := by
    have hS : ZL.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [ZL]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ ?_
    have hq : star x ⬝ᵥ (ZL *ᵥ x) = (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_apply, Fin.sum_univ_two, ZL]
      ring
    rw [hq]; positivity
  have hpsd_ZQ : ZQ.PosSemidef := by
    have hS : ZQ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [ZQ]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ ?_
    have hq : star x ⬝ᵥ (ZQ *ᵥ x) = 3 * (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_apply, Fin.sum_univ_two, ZQ]
      ring
    rw [hq]; positivity
  have hpsd_ZM : ZM.PosSemidef := by
    have hS : ZM.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [ZM]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ ?_
    have hq : star x ⬝ᵥ (ZM *ᵥ x) = (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_apply, Fin.sum_univ_two, ZM]
      ring
    rw [hq]; positivity
  have hminimax_eq : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - C = Matrix.diagonal w - C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, w]
  refine ⟨hpsd_diag, ⟨hpsd_ZL, fun i ↦ by fin_cases i <;> simp [ZL]⟩, ?_,
    hpsd_diag, hpsd_ZQ, ?_, ?_, ⟨hpsd_ZM, ?_⟩, ?_, ?_⟩
  · simp [dlDualObj_def, dlPrimalObj_def, Matrix.trace, Fin.sum_univ_two, C, w, ZL]
    norm_num
  · simp [dqDualObj_def, dqPrimalObj_def, Matrix.trace, Fin.sum_univ_two, C, w, ZQ]
    norm_num
  · rw [minimaxPrimalFeasible_def, hminimax_eq]
    exact hpsd_diag
  · simp [Matrix.trace, Fin.sum_univ_two, ZM]
    norm_num
  · simp [minimaxDualObj_def, Matrix.trace, Fin.sum_univ_two, C, ZM]
    norm_num
  · exact posCubicRoot_eq_of_root (by norm_num) (by norm_num) (by norm_num)

end BenchmarkWitness

end Papers.arxiv_2409_12343
