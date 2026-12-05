module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2405_11590.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Network Mixing Contractions, Tracking Invariants, and Lemma 4.2 (`arXiv:2405.11590v1`)

Decentralized mixing, gradient-tracking conservation, and LTI consensus stability for DRFGT from
`arXiv:2405.11590v1` (`root.tex`, Sections 3.1 and 4.1–4.2; `appendix.tex`, Sections A.2–A.3),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_11590.frobenius_norm_sq_stackMat`, `frobenius_norm_sq_stackAvg`,
  `frobenius_inner_sub_stackAvg_stackAvg`, `norm_stackMat_sub_stackAvg_le`,
  `norm_agent_sub_netAvg_le`, `sum_norm_sub_netAvg_le`.
* `Papers.arxiv_2405_11590.spectralNorm_sub_ones_div_eq_mixingSecondSingularValue`,
  `isConnectedMixingNetwork_of_pos_diag_and_edges`, `norm_stackedMix_mul_sub_stackAvg_le`,
  `norm_stackedMix_sub_one_mul_sub_stackAvg_le`.
* `Papers.arxiv_2405_11590.stackMat_drfgtStep_x`, `stackMat_drfgtStep_y`, `netAvg_drfgtStep_x`,
  `netAvg_drfgtStep_y`, `netAvg_drfgtIter_y`, `drfgtWarmIter_succ_toState_eq_drfgtIter`.
* `Papers.arxiv_2405_11590.consensus_x_sq_step_le`, `drfgtIter_consensus_x_sq_le`,
  `perronRoot_stabilityMatrix_lt_one`, `lti_two_sum_second_le`.

## Source correspondence

* Network model (`root.tex:286-291`):
  `isConnectedMixingNetwork_of_pos_diag_and_edges`, `norm_stackedMix_mul_sub_stackAvg_le`.
* Stacked updates and Algorithm 1 (`root.tex:394-438`):
  `stackMat_drfgtStep_x`, `stackMat_drfgtStep_y`, `netAvg_drfgtIter_y`,
  `drfgtWarmIter_succ_toState_eq_drfgtIter`.
* Consensus projection (`appendix.tex:274-278`):
  `norm_stackMat_sub_stackAvg_le`.
* Lemma 4.2 (`root.tex:476-485`): `consensus_x_sq_step_le`,
  `drfgtIter_consensus_x_sq_le`.
* Theorem 4.4 & Corollary 4.6 (`root.tex:526-530`, `appendix.tex:625-701`):
  `perronRoot_stabilityMatrix_lt_one`, `lti_two_sum_second_le`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for Algorithm 1's warm-start index
shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius Kronecker

/-! ### 1. Stacked Matrix Algebra and Frobenius Consensus Identities -/

private theorem frobenius_norm_sq_eq_sum_sq {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : p, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Stacking the zero family produces the zero matrix. -/
@[simp] theorem stackMat_zero {n d r : ℕ} :
    stackMat (0 : Fin n → Matrix (Fin d) (Fin r) ℝ) = 0 := by
  ext ⟨i, a⟩ b; simp

/-- Stacking commutes with addition of agent matrix families. -/
@[simp] theorem stackMat_add {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackMat (z + w) = stackMat z + stackMat w := by ext ⟨i, a⟩ b; simp

/-- Stacking commutes with negation of agent matrix families. -/
@[simp] theorem stackMat_neg {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackMat (-z) = -stackMat z := by ext ⟨i, a⟩ b; simp

/-- Stacking commutes with subtraction of agent matrix families. -/
@[simp] theorem stackMat_sub {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackMat (z - w) = stackMat z - stackMat w := by ext ⟨i, a⟩ b; simp

/-- Stacking commutes with real scalar multiplication. -/
@[simp] theorem stackMat_smul {n d r : ℕ} (c : ℝ) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackMat (c • z) = c • stackMat z := by ext ⟨i, a⟩ b; simp

/-- Network average of the zero family vanishes. -/
@[simp] theorem netAvg_zero {n d r : ℕ} : netAvg (0 : Fin n → Matrix (Fin d) (Fin r) ℝ) = 0 := by
  simp [netAvg_def]

/-- Network averaging commutes with addition. -/
theorem netAvg_add {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    netAvg (z + w) = netAvg z + netAvg w := by simp [netAvg_def, Finset.sum_add_distrib, smul_add]

/-- Network averaging commutes with subtraction. -/
theorem netAvg_sub {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    netAvg (z - w) = netAvg z - netAvg w := by simp [netAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Network averaging commutes with scalar multiplication. -/
theorem netAvg_smul {n d r : ℕ} (c : ℝ) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    netAvg (c • z) = c • netAvg z := by
  rw [netAvg_def, netAvg_def, Pi.smul_def, ← Finset.smul_sum, smul_comm]

/-- Network average of a constant agent family on `0 < n` agents equals the constant. -/
theorem netAvg_const {n d r : ℕ} (hn : 0 < n) (x : Matrix (Fin d) (Fin r) ℝ) :
    netAvg (fun _ : Fin n ↦ x) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [netAvg_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    one_div_mul_cancel hn', one_smul]

/-- Stacked average of the zero family vanishes. -/
@[simp] theorem stackAvg_zero {n d r : ℕ} :
    stackAvg (0 : Fin n → Matrix (Fin d) (Fin r) ℝ) = 0 := by
  rw [stackAvg_def, netAvg_zero]; exact stackMat_zero

/-- Stacked averaging commutes with addition. -/
theorem stackAvg_add {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackAvg (z + w) = stackAvg z + stackAvg w := by
  rw [stackAvg_def, stackAvg_def, stackAvg_def, netAvg_add]; exact stackMat_add _ _

/-- Stacked averaging commutes with subtraction. -/
theorem stackAvg_sub {n d r : ℕ} (z w : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackAvg (z - w) = stackAvg z - stackAvg w := by
  rw [stackAvg_def, stackAvg_def, stackAvg_def, netAvg_sub]; exact stackMat_sub _ _

/-- Stacked averaging commutes with scalar multiplication. -/
theorem stackAvg_smul {n d r : ℕ} (c : ℝ) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackAvg (c • z) = c • stackAvg z := by
  rw [stackAvg_def, stackAvg_def, netAvg_smul]; exact stackMat_smul _ _

/-- Squared Frobenius norm of `stackMat z` equals the sum of squared agent Frobenius norms. -/
theorem frobenius_norm_sq_stackMat {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖stackMat z‖ ^ 2 = ∑ i : Fin n, ‖z i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum_sq]; simp only [stackMat_apply]

/-- Squared Frobenius norm of `stackAvg z` equals `n * ‖netAvg z‖ ^ 2`. -/
theorem frobenius_norm_sq_stackAvg {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖stackAvg z‖ ^ 2 = (n : ℝ) * ‖netAvg z‖ ^ 2 := by
  rw [stackAvg_def, frobenius_norm_sq_stackMat, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Frobenius orthogonality between the zero-sum consensus residual and the network average. -/
theorem frobenius_inner_sub_stackAvg_stackAvg {n d r : ℕ} (hn : 0 < n)
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) : ⟪stackMat z - stackAvg z, stackAvg z⟫_ℝ = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  simp only [Matrix.sub_apply, stackAvg_def, stackMat_apply]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hsum : ∑ i : Fin n, z i a b = (n : ℝ) * netAvg z a b := by
    rw [netAvg_def]; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_div]
    rw [mul_inv_cancel_left₀ hn']
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]; ring

/-- Pythagorean decomposition `‖stackMat z‖² = ‖stackMat z - stackAvg z‖² + n ‖netAvg z‖²`. -/
theorem frobenius_norm_sq_stackMat_eq_sub_stackAvg_add {n d r : ℕ}
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖stackMat z‖ ^ 2 = ‖stackMat z - stackAvg z‖ ^ 2 + (n : ℝ) * ‖netAvg z‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (stackMat z) 0, Subsingleton.elim (stackAvg z) 0]
  · calc ‖stackMat z‖ ^ 2 = ‖(stackMat z - stackAvg z) + stackAvg z‖ ^ 2 := by rw [sub_add_cancel]
      _ = ‖stackMat z - stackAvg z‖ ^ 2 + 2 * ⟪stackMat z - stackAvg z, stackAvg z⟫_ℝ +
            ‖stackAvg z‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖stackMat z - stackAvg z‖ ^ 2 + (n : ℝ) * ‖netAvg z‖ ^ 2 := by
            rw [frobenius_inner_sub_stackAvg_stackAvg hn z, frobenius_norm_sq_stackAvg]; ring

/-- Consensus projection contraction `‖stackMat z - stackAvg z‖ ≤ ‖stackMat z‖`. -/
theorem norm_stackMat_sub_stackAvg_le {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖stackMat z - stackAvg z‖ ≤ ‖stackMat z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_stackMat_eq_sub_stackAvg_add]
  linarith [show 0 ≤ (n : ℝ) * ‖netAvg z‖ ^ 2 by positivity]

/-- Each agent's consensus error is bounded by the stacked consensus error. -/
theorem norm_agent_sub_netAvg_le {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    ‖z i - netAvg z‖ ≤ ‖stackMat z - stackAvg z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [stackAvg_def, ← stackMat_sub, frobenius_norm_sq_stackMat]
  simp only [Pi.sub_apply]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖z j - netAvg z‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Cauchy-Schwarz bound `∑ i, ‖z i - netAvg z‖ ≤ √n * ‖stackMat z - stackAvg z‖`. -/
theorem sum_norm_sub_netAvg_le {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ∑ i : Fin n, ‖z i - netAvg z‖ ≤ Real.sqrt n * ‖stackMat z - stackAvg z‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp ?_
  calc (∑ i : Fin n, ‖z i - netAvg z‖) ^ 2
      = (∑ i : Fin n, (1 : ℝ) * ‖z i - netAvg z‖) ^ 2 := by simp
    _ ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, ‖z i - netAvg z‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (n : ℝ) * ‖stackMat z - stackAvg z‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, one_pow, nsmul_eq_mul, mul_one,
          stackAvg_def, ← stackMat_sub, frobenius_norm_sq_stackMat]; rfl
    _ = (Real.sqrt n * ‖stackMat z - stackAvg z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-! ### 2. Doubly Stochastic Kronecker Mixing and Spectral-Gap Contractions -/

/-- Blockwise action of `stackedMix d W = W ⊗ₖ I_d` on `stackMat z`. -/
theorem stackedMix_mul_stackMat {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackedMix d W * stackMat z = stackMat (fun i ↦ ∑ j : Fin n, W i j • z j) := by
  ext ⟨i, a⟩ b
  rw [stackedMix_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, stackMat_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha'.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private theorem row_sum_eq_one_of_doublyStochastic {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (i : Fin n) : ∑ j : Fin n, W i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (mem_doublyStochastic.mp hW).2.1 i

private theorem col_sum_eq_one_of_doublyStochastic {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) : ∑ i : Fin n, W i j = 1 := by
  simpa [Matrix.vecMul, dotProduct] using congrFun (mem_doublyStochastic.mp hW).2.2 j

/-- Doubly stochastic mixing preserves the network average `netAvg`. -/
theorem netAvg_sum_smul_of_doublyStochastic {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    netAvg (fun i ↦ ∑ j : Fin n, W i j • z j) = netAvg z := by
  rw [netAvg_def, netAvg_def, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul, col_sum_eq_one_of_doublyStochastic hW j, one_smul]

/-- Doubly stochastic Kronecker mixing fixes `stackAvg z`. -/
theorem stackedMix_mul_stackAvg {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackedMix d W * stackAvg z = stackAvg z := by
  rw [stackAvg_def, stackedMix_mul_stackMat]; congr 1; ext i a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, row_sum_eq_one_of_doublyStochastic hW i, one_mul]

/-- Mixing commutes with consensus centering `z ↦ stackMat z - stackAvg z`. -/
theorem stackedMix_mul_sub_stackAvg {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackedMix d W * stackMat z - stackAvg (fun i ↦ ∑ j : Fin n, W i j • z j) =
      stackedMix d W * (stackMat z - stackAvg z) := by
  rw [stackAvg_def, netAvg_sum_smul_of_doublyStochastic hW z, ← stackAvg_def, Matrix.mul_sub,
    stackedMix_mul_stackAvg hW z]

/-- `(stackedMix d W - 1)` annihilates `stackAvg z`, so centering the input is invariant. -/
theorem stackedMix_sub_one_mul_stackMat {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    (stackedMix d W - 1) * stackMat z = (stackedMix d W - 1) * (stackMat z - stackAvg z) := by
  symm; rw [Matrix.mul_sub, Matrix.sub_mul _ _ (stackAvg z), stackedMix_mul_stackAvg hW z,
    Matrix.one_mul, sub_self, sub_zero]

/-- Nonnegativity of the second largest singular value `σ_W`. -/
theorem mixingSecondSingularValue_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ mixingSecondSingularValue W := by
  rw [mixingSecondSingularValue_def]; exact W.singularValue_nonneg 1

private theorem norm_toEuclideanLin_le_of_doublyStochastic {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖W.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hnn := (mem_doublyStochastic.mp hW).1
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin n, ‖(W.toEuclideanLin x).ofLp i‖ ^ 2 ≤
      ∑ j : Fin n, W i j * ‖x.ofLp j‖ ^ 2 := fun i ↦ by
    have h1 : ‖(W.toEuclideanLin x).ofLp i‖ ^ 2 =
        (∑ j : Fin n, Real.sqrt (W i j) * (Real.sqrt (W i j) * x.ofLp j)) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; congr 1; change (W *ᵥ x.ofLp) i = _
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hnn i j)]
    rw [h1]; refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    have hs1 : ∑ j : Fin n, Real.sqrt (W i j) ^ 2 = 1 := by
      rw [← row_sum_eq_one_of_doublyStochastic hW i]
      exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hnn i j)
    rw [hs1, one_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hnn i j), Real.norm_eq_abs, sq_abs]
  calc ∑ i : Fin n, ‖(W.toEuclideanLin x).ofLp i‖ ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, W i j * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : Fin n, (∑ i : Fin n, W i j) * ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [col_sum_eq_one_of_doublyStochastic hW j, one_mul]

/-- Every doubly stochastic matrix has `mixingSecondSingularValue W ≤ 1`. -/
theorem mixingSecondSingularValue_le_one_of_doublyStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    mixingSecondSingularValue W ≤ 1 := by
  rw [mixingSecondSingularValue_def]
  exact (W.singularValue_antitone (Nat.zero_le 1)).trans <|
    W.singularValue_zero_eq_spectralNorm.trans_le <|
      (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
        simpa using norm_toEuclideanLin_le_of_doublyStochastic hW x

private def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (n : ℝ)) • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))

private def unitOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 / Real.sqrt n : ℝ))

private theorem norm_unitOnes {n : ℕ} (hn : 0 < n) : ‖unitOnes n‖ = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (unitOnes n)])
  rw [EuclideanSpace.norm_sq_eq]
  simp only [unitOnes, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact mul_one_div_cancel hn0

private theorem adjoint_toEuclideanLin_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
  have hconj : Aᴴ = A := by ext i j; simp [Matrix.conjTranspose_apply, hA.apply]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]

private theorem exists_consensus_eigenbasis {n : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hSym : W.IsSymm) (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      (∀ i : Fin n, 0 < (i : ℕ) → e i ∈ (ℝ ∙ unitOnes n)ᗮ) ∧
      (∀ i : Fin n, |lam i| ≤ 1) ∧
      Antitone (fun i : Fin n ↦ (lam i) ^ 2) ∧
      (∀ i : Fin n, W.toEuclideanLin (e i) = lam i • e i) ∧
      (∀ i : Fin n, (W - onesMat n).toEuclideanLin (e i) =
        (if (i : ℕ) = 0 then (0 : ℝ) else lam i) • e i) ∧
      (∀ hn2 : 1 < n, W.singularValue 1 = |lam ⟨1, hn2⟩|) := by
  set E := EuclideanSpace ℝ (Fin n); set u₀ : E := unitOnes n
  have hu₀_norm : ‖u₀‖ = 1 := norm_unitOnes hn
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
  set T : E →ₗ[ℝ] E := W.toEuclideanLin
  have hTsym : T.IsSymmetric := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin_of_isSymm hSym]
  have hTu₀ : T u₀ = u₀ := by
    ext i; change (W *ᵥ u₀.ofLp) i = u₀.ofLp i
    simp [u₀, unitOnes, Matrix.mulVec, dotProduct, ← Finset.sum_mul,
      row_sum_eq_one_of_doublyStochastic hW i]
  set U : Submodule ℝ E := (ℝ ∙ u₀)ᗮ
  have hTU : ∀ x ∈ U, T x ∈ U := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢; rw [hTsym x u₀, hTu₀, hx]
  set TU : U →ₗ[ℝ] U := T.restrict hTU
  have hTUsym : TU.IsSymmetric := fun x y ↦ hTsym x y
  have hfinU : Module.finrank ℝ U = n - 1 := by
    have hsum : Module.finrank ℝ (ℝ ∙ u₀) + Module.finrank ℝ U = Module.finrank ℝ E :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    rw [finrank_span_singleton hu₀_ne, show Module.finrank ℝ E = n by
      simp [E, finrank_euclideanSpace]] at hsum
    omega
  set b : OrthonormalBasis (Fin (n - 1)) ℝ U := hTUsym.eigenvectorBasis hfinU
  set μ₀ : Fin (n - 1) → ℝ := hTUsym.eigenvalues hfinU
  set π : Equiv.Perm (Fin (n - 1)) := Tuple.sort (fun k ↦ -(μ₀ k) ^ 2)
  set v : Fin n → E := fun i ↦
    if hi : (i : ℕ) = 0 then u₀ else U.subtype (b (π ⟨(i : ℕ) - 1, by omega⟩))
  set lam : Fin n → ℝ := fun i ↦
    if hi : (i : ℕ) = 0 then 1 else μ₀ (π ⟨(i : ℕ) - 1, by omega⟩)
  have hv_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : (i : ℕ) = 0
    · by_cases hj : (j : ℕ) = 0
      · have hij : i = j := Fin.ext (by omega); subst hij; simp [v, hi, hu₀_norm]
      · have hij : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
        simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (b (π ⟨(j : ℕ) - 1, by omega⟩)).2
    · by_cases hj : (j : ℕ) = 0
      · have hij : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
        simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
          (b (π ⟨(i : ℕ) - 1, by omega⟩)).2
      · simp only [v, hi, hj, ↓reduceDIte, Submodule.coe_subtype]
        change ⟪b (π ⟨(i : ℕ) - 1, by omega⟩), b (π ⟨(j : ℕ) - 1, by omega⟩)⟫_ℝ = _
        rw [orthonormal_iff_ite.mp b.orthonormal]
        have heq : (π ⟨(i : ℕ) - 1, by omega⟩ = π ⟨(j : ℕ) - 1, by omega⟩) ↔ i = j := by
          refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
          have hv := congrArg Fin.val (π.injective h); dsimp at hv
          exact Fin.ext (by have := i.2; have := j.2; omega)
        simp [heq]
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hw_orth : ∀ i : Fin n, ⟪v i, w⟫_ℝ = 0 := fun i ↦
      (Submodule.mem_orthogonal _ w).mp hw (v i) (Submodule.subset_span ⟨i, rfl⟩)
    have hwU : w ∈ U := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by simpa [v] using hw_orth ⟨0, hn⟩)
    refine congrArg Subtype.val (show (⟨w, hwU⟩ : U) = 0 from b.repr.injective ?_)
    ext r; rw [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply]
    set k := π.symm r; simpa [v, k] using hw_orth ⟨(k : ℕ) + 1, by omega⟩
  set e : OrthonormalBasis (Fin n) ℝ E := OrthonormalBasis.mkOfOrthogonalEqBot hv_on hv_bot
  have he_apply : ∀ i : Fin n, e i = v i := fun _ ↦ by
    rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  have hTe : ∀ i : Fin n, T (e i) = lam i • e i := fun i ↦ by
    rw [he_apply]; by_cases hi : (i : ℕ) = 0
    · simp [v, lam, hi, hTu₀]
    · simp only [v, lam, hi, ↓reduceDIte]
      exact congrArg Subtype.val (hTUsym.apply_eigenvectorBasis hfinU (π ⟨(i : ℕ) - 1, by omega⟩))
  have hlam_le : ∀ i : Fin n, |lam i| ≤ 1 := fun i ↦ by
    have h1 := norm_toEuclideanLin_le_of_doublyStochastic hW (e i)
    rwa [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one] at h1
  have hanti : Antitone (fun i : Fin n ↦ (lam i) ^ 2) := fun i j hij ↦ by
    by_cases hi : (i : ℕ) = 0
    · simpa [lam, hi] using (show (lam j) ^ 2 ≤ 1 by nlinarith [abs_le.mp (hlam_le j)])
    · have hj : (j : ℕ) ≠ 0 := by rw [Fin.le_iff_val_le_val] at hij; omega
      simp only [lam, hi, hj, ↓reduceDIte]
      refine neg_le_neg_iff.mp (Tuple.monotone_sort (fun k ↦ -(μ₀ k) ^ 2) ?_)
      rw [Fin.le_iff_val_le_val] at hij ⊢; dsimp; omega
  have hJe : ∀ i : Fin n, (onesMat n).toEuclideanLin (e i) =
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) • e i := fun i ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi; subst hi0
      rw [he_apply]; simp only [v, ↓reduceDIte, ↓reduceIte, one_smul]
      ext a; change (onesMat n *ᵥ u₀.ofLp) a = u₀.ofLp a
      simp [onesMat, u₀, unitOnes, Matrix.mulVec, dotProduct, mul_inv_cancel_left₀ hn0]
    · simp only [hi, ↓reduceIte, zero_smul]
      have hmem : e i ∈ (ℝ ∙ u₀)ᗮ := by
        rw [he_apply]; simp only [v, hi, ↓reduceDIte]; exact (b _).2
      have hinner : ⟪u₀, e i⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
      have hsum : ∑ x : Fin n, (e i).ofLp x = 0 := by
        rw [PiLp.inner_apply] at hinner
        simp only [u₀, unitOnes, RCLike.inner_apply, conj_trivial] at hinner
        exact (mul_eq_zero.mp (show (∑ x : Fin n, (e i).ofLp x) * (1 / Real.sqrt n) = 0 by
          simpa [Finset.sum_mul] using hinner)).resolve_right
          (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)))
      ext a; change (onesMat n *ᵥ (e i).ofLp) a = 0
      simp only [onesMat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, ← Finset.mul_sum, hsum, mul_zero]
  have hσ1 : ∀ hn2 : 1 < n, W.singularValue 1 = |lam ⟨1, hn2⟩| := fun hn2 ↦ by
    have hadj : ∀ i : Fin n, (LinearMap.adjoint T ∘ₗ T) (e i) = ((lam i) ^ 2) • e i := fun i ↦ by
      rw [LinearMap.comp_apply, adjoint_toEuclideanLin_of_isSymm hSym, hTe i, map_smul, hTe i,
        smul_smul, sq]
    have hsq1 : W.singularValue 1 ^ 2 = (lam ⟨1, hn2⟩) ^ 2 := by
      rw [Matrix.singularValue_def]
      exact T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti hadj ⟨1, hn2⟩
    have h1 := congrArg Real.sqrt hsq1
    rwa [Real.sqrt_sq (W.singularValue_nonneg 1), Real.sqrt_sq_eq_abs] at h1
  refine ⟨e, lam, fun i hi ↦ ?_, hlam_le, hanti, hTe, fun i ↦ ?_, hσ1⟩
  · rw [he_apply]; simp only [v, Nat.ne_of_gt hi, ↓reduceDIte]; exact (b _).2
  · rw [map_sub, LinearMap.sub_apply, hTe i, hJe i, ← sub_smul]
    by_cases hi : (i : ℕ) = 0 <;> simp [lam, hi]

/-- For any symmetric doubly stochastic matrix `W` on `n > 0` agents, the spectral norm of
`W - (1 / n) • 11ᵀ` equals `mixingSecondSingularValue W`. -/
theorem spectralNorm_sub_ones_div_eq_mixingSecondSingularValue {n : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hSym : W.IsSymm) (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    Matrix.spectralNorm (W - (1 / (n : ℝ)) • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))) =
      mixingSecondSingularValue W := by
  change Matrix.spectralNorm (W - onesMat n) = mixingSecondSingularValue W
  rw [mixingSecondSingularValue_def]
  obtain ⟨e, lam, _, _, hanti, _, hSe, hσ1⟩ := exists_consensus_eigenbasis hn hSym hW
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · subst hn1
    rw [Matrix.singularValue_eq_zero_of_rank_le
      (W.rank_le_card_height.trans_eq (Fintype.card_fin 1))]
    have hsub : W - onesMat 1 = 0 := by
      ext i j; fin_cases i; fin_cases j
      have hrow := row_sum_eq_one_of_doublyStochastic hW 0
      simp only [Fin.sum_univ_one] at hrow; simp [onesMat, hrow]
    rw [hsub, Matrix.spectralNorm_zero]
  · refine le_antisymm ?_ ?_
    · refine (Matrix.spectralNorm_le_iff (W.singularValue_nonneg 1)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (W.singularValue_nonneg 1) (norm_nonneg x))).mp ?_
      rw [mul_pow, hσ1 hn2, sq_abs, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ e hSe x,
        ← e.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hi : (i : ℕ) = 0
      · simp [hi, sq_nonneg]
      · simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        exact hanti (by rw [Fin.le_iff_val_le_val]; dsimp; omega)
    · have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (W - onesMat n) (e ⟨1, hn2⟩)
      rw [hSe ⟨1, hn2⟩] at h1
      simp only [Nat.one_ne_zero, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        e.orthonormal.1 ⟨1, hn2⟩, mul_one] at h1
      rwa [← hσ1 hn2] at h1

/-- A symmetric doubly stochastic matrix `W` with positive diagonal and positive off-diagonal
weights along the edges of a connected graph `G` satisfies `IsConnectedMixingNetwork G W`. -/
theorem isConnectedMixingNetwork_of_pos_diag_and_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hconn : G.Connected) (hSym : W.IsSymm)
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (hdiag : ∀ i : Fin n, 0 < W i i)
    (hedge : ∀ i j : Fin n, i ≠ j → (G.Adj i j ↔ 0 < W i j)) :
    IsConnectedMixingNetwork G W := by
  have hn : 0 < n := Fin.pos hconn.nonempty.some
  have hnn := (mem_doublyStochastic.mp hW).1
  rw [isConnectedMixingNetwork_def]
  refine ⟨hconn, hSym, hW, fun i j hij hadj ↦ le_antisymm
    (not_lt.mp fun hp ↦ hadj ((hedge i j hij).mpr hp)) (hnn i j), ?_⟩
  rw [mixingSecondSingularValue_def]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · subst hn1
    rw [Matrix.singularValue_eq_zero_of_rank_le
      (W.rank_le_card_height.trans_eq (Fintype.card_fin 1))]
    exact zero_lt_one
  · obtain ⟨e, lam, he_orth, hlam_le, _, hTe, _, hσ1⟩ := exists_consensus_eigenbasis hn hSym hW
    rw [hσ1 hn2]
    set v := e ⟨1, hn2⟩; set μ := lam ⟨1, hn2⟩
    have hv_norm : ‖v‖ = 1 := e.orthonormal.1 ⟨1, hn2⟩
    have hv_orth : v ∈ (ℝ ∙ unitOnes n)ᗮ := he_orth ⟨1, hn2⟩ Nat.zero_lt_one
    have hWv : ∀ i : Fin n, ∑ j : Fin n, W i j * v.ofLp j = μ * v.ofLp i := fun i ↦ by
      simpa [v, μ, Matrix.mulVec, dotProduct] using
        congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) (hTe ⟨1, hn2⟩)
    refine lt_of_le_of_ne (hlam_le ⟨1, hn2⟩) fun habs ↦ ?_
    rcases eq_or_eq_neg_of_abs_eq habs with hμ1 | hμneg1
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ v.ofLp i)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hstep : ∀ {i j : Fin n}, v.ofLp i = v.ofLp i₀ → G.Adj i j → v.ofLp j = v.ofLp i₀ := by
        intro i j hvi hadj_ij
        have hWij : 0 < W i j := (hedge i j (G.ne_of_adj hadj_ij)).mp hadj_ij
        have hsum0 : ∑ k : Fin n, W i k * (v.ofLp i₀ - v.ofLp k) = 0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, row_sum_eq_one_of_doublyStochastic hW i,
            one_mul, hWv i, hμ1, one_mul, hvi, sub_self]
        by_contra hne_j
        have hpos_j : 0 < W i j * (v.ofLp i₀ - v.ofLp j) :=
          mul_pos hWij (sub_pos.mpr (lt_of_le_of_ne (hi₀ j (Finset.mem_univ j)) hne_j))
        linarith [Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn i k)
          (sub_nonneg.mpr (hi₀ k (Finset.mem_univ k)))) ⟨j, Finset.mem_univ j, hpos_j⟩]
      have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), v.ofLp a = v.ofLp i₀ →
          v.ofLp b = v.ofLp i₀ := by
        intro a b p; induction p with
        | nil => exact id
        | cons hadj_ab _ ih => exact fun ha ↦ ih (hstep ha hadj_ab)
      have hconst : ∀ j : Fin n, v.ofLp j = v.ofLp i₀ := fun j ↦ hwalk (hconn i₀ j).some rfl
      have hv_span : v ∈ ℝ ∙ unitOnes n := by
        rw [Submodule.mem_span_singleton]; refine ⟨v.ofLp i₀ * Real.sqrt n, ?_⟩; ext j
        simp [unitOnes, hconst j,
          mul_inv_cancel_right₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))]
      have hv0 : v = 0 := Submodule.mem_bot ℝ |>.mp
        ((Submodule.inf_orthogonal_eq_bot (ℝ ∙ unitOnes n)) ▸ ⟨hv_span, hv_orth⟩)
      rw [hv0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |v.ofLp i|)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hvi₀_ne : v.ofLp i₀ ≠ 0 := fun h0 ↦ by
        have hall0 : v = 0 := by
          ext j; have hj := hi₀ j (Finset.mem_univ j); rw [h0, abs_zero] at hj
          exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
        rw [hall0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hsum_eq : ∑ j : Fin n, W i₀ j * (v.ofLp i₀ + v.ofLp j) = 0 := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, row_sum_eq_one_of_doublyStochastic hW i₀,
          one_mul, hWv i₀, hμneg1]; ring
      rcases lt_or_gt_of_ne hvi₀_ne with hneg | hpos
      · have hle_all : ∀ j : Fin n, W i₀ j * (v.ofLp i₀ + v.ofLp j) ≤ 0 := fun j ↦ by
          have hj := hi₀ j (Finset.mem_univ j); rw [abs_of_neg hneg] at hj
          exact mul_nonpos_of_nonneg_of_nonpos (hnn i₀ j) (by linarith [(abs_le.mp hj).2])
        have hlt_diag : W i₀ i₀ * (v.ofLp i₀ + v.ofLp i₀) < 0 :=
          mul_neg_of_pos_of_neg (hdiag i₀) (by linarith)
        have hlt_sum := Finset.sum_lt_sum (f := fun j ↦ W i₀ j * (v.ofLp i₀ + v.ofLp j))
          (g := fun _ ↦ (0 : ℝ)) (fun j _ ↦ hle_all j) ⟨i₀, Finset.mem_univ i₀, hlt_diag⟩
        simp only [Finset.sum_const_zero] at hlt_sum; linarith
      · have hge_all : ∀ j : Fin n, 0 ≤ W i₀ j * (v.ofLp i₀ + v.ofLp j) := fun j ↦ by
          have hj := hi₀ j (Finset.mem_univ j); rw [abs_of_pos hpos] at hj
          exact mul_nonneg (hnn i₀ j) (by linarith [(abs_le.mp hj).1])
        linarith [Finset.sum_pos' (fun j _ ↦ hge_all j)
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hdiag i₀) (by linarith)⟩]

/-- Any connected mixing network has `0 < n` agents. -/
theorem hn_pos_of_isConnectedMixingNetwork {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W) : 0 < n := by
  exact Fin.pos ((isConnectedMixingNetwork_def G W).mp hnet).1.nonempty.some

/-- Positivity of `mixingRatio σW = (1 + σW²) / (1 - σW²)` for `0 ≤ σW < 1`. -/
theorem mixingRatio_pos {σW : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) : 0 < mixingRatio σW := by
  rw [mixingRatio_def]; have : 0 < 1 - σW ^ 2 := by nlinarith
  positivity

/-- Lower bound `1 ≤ mixingRatio σW` for `0 ≤ σW < 1`. -/
theorem one_le_mixingRatio {σW : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) : 1 ≤ mixingRatio σW := by
  rw [mixingRatio_def, le_div_iff₀ (by nlinarith)]; nlinarith [sq_nonneg σW]

private theorem sum_prod_swap {n d r : ℕ} (f : Fin n → Fin d → Fin r → ℝ) :
    ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin r, f i a b =
      ∑ a : Fin d, ∑ b : Fin r, ∑ i : Fin n, f i a b := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Core Frobenius contraction of `stackedMix d W` on the consensus subspace. -/
theorem norm_stackedMix_mul_sub_stackAvg_le {n d r : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W)
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖stackedMix d W * (stackMat z - stackAvg z)‖ ≤
      mixingSecondSingularValue W * ‖stackMat z - stackAvg z‖ := by
  obtain ⟨hconn, hSym, hW, _, _⟩ := (isConnectedMixingNetwork_def G W).mp hnet
  have hn : 0 < n := Fin.pos hconn.nonempty.some
  have hσ0 : 0 ≤ mixingSecondSingularValue W := mixingSecondSingularValue_nonneg W
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_prod_swap (fun i a b ↦ (stackedMix d W * (stackMat z - stackAvg z)) (i, a) b ^ 2),
    sum_prod_swap (fun i a b ↦ (stackMat z - stackAvg z) (i, a) b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  set col : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ (stackMat z - stackAvg z) (i, a) b)
  have hslice : ∀ i : Fin n, (stackedMix d W * (stackMat z - stackAvg z)) (i, a) b =
      ((W - onesMat n).toEuclideanLin col).ofLp i := fun i ↦ by
    have h1 : (stackedMix d W * (stackMat z - stackAvg z)) (i, a) b =
        ∑ j : Fin n, W i j * col.ofLp j := by
      rw [stackAvg_def, ← stackMat_sub, stackedMix_mul_stackMat, stackMat_apply]
      simp [col, stackAvg_def, Matrix.sum_apply, Matrix.smul_apply]
    have h2 : (onesMat n *ᵥ col.ofLp) i = 0 := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsum : ∑ j : Fin n, col.ofLp j = 0 := by
        simp only [col, Matrix.sub_apply, stackAvg_def, stackMat_apply, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have havg : ∑ j : Fin n, z j a b = (n : ℝ) * netAvg z a b := by
          rw [netAvg_def]; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_div]
          rw [mul_inv_cancel_left₀ hn']
        linarith
      simp only [onesMat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, ← Finset.mul_sum, hsum, mul_zero]
    change _ = ((W - onesMat n) *ᵥ col.ofLp) i
    rw [Matrix.sub_mulVec, Pi.sub_apply, h2, sub_zero, h1]; rfl
  have hnorm_le : ‖(W - onesMat n).toEuclideanLin col‖ ≤ mixingSecondSingularValue W * ‖col‖ := by
    rw [← spectralNorm_sub_ones_div_eq_mixingSecondSingularValue hn hSym hW]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm (W - onesMat n) col
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ0 (norm_nonneg _))).mpr hnorm_le
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [hslice, Real.norm_eq_abs, sq_abs] using hsq

/-- Consensus bound
`‖(stackedMix d W - 1) * (stackMat z - stackAvg z)‖ ≤ 2 * ‖stackMat z - stackAvg z‖`. -/
theorem norm_stackedMix_sub_one_mul_sub_stackAvg_le {n d r : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W)
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    ‖(stackedMix d W - 1) * (stackMat z - stackAvg z)‖ ≤ 2 * ‖stackMat z - stackAvg z‖ := by
  have hσ1 : mixingSecondSingularValue W ≤ 1 :=
    ((isConnectedMixingNetwork_def G W).mp hnet).2.2.2.2.le
  rw [Matrix.sub_mul, Matrix.one_mul]
  calc ‖stackedMix d W * (stackMat z - stackAvg z) - (stackMat z - stackAvg z)‖
      ≤ ‖stackedMix d W * (stackMat z - stackAvg z)‖ + ‖stackMat z - stackAvg z‖ :=
        norm_sub_le _ _
    _ ≤ mixingSecondSingularValue W * ‖stackMat z - stackAvg z‖ + ‖stackMat z - stackAvg z‖ :=
        add_le_add (norm_stackedMix_mul_sub_stackAvg_le hnet z) le_rfl
    _ ≤ 1 * ‖stackMat z - stackAvg z‖ + ‖stackMat z - stackAvg z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hσ1 (norm_nonneg _)) le_rfl
    _ = 2 * ‖stackMat z - stackAvg z‖ := by ring

/-! ### 3. DRFGT Matrix Updates, Gradient-Tracking Conservation, and Warm-Start Equivalence -/

/-- Stacked primal update identity `X_{k+1} = (W ⊗ₖ I_d) X_k - α Y_k`. -/
theorem stackMat_drfgtStep_x {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    stackMat (drfgtStep W α lam f st).x =
      stackedMix d W * stackMat st.x - α • stackMat st.y := by
  ext ⟨i, a⟩ b; rw [stackedMix_mul_stackMat]; simp

/-- Stacked tracking update identity `Y_{k+1} = (W ⊗ₖ I_d) Y_k + Λ_{k+1} - Λ_k`. -/
theorem stackMat_drfgtStep_y {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    stackMat (drfgtStep W α lam f st).y =
      stackedMix d W * stackMat st.y +
        stackMat (fun i ↦ landingField lam (f i) ((drfgtStep W α lam f st).x i)) -
        stackMat (fun i ↦ landingField lam (f i) (st.x i)) := by
  ext ⟨i, a⟩ b; rw [stackedMix_mul_stackMat]; simp

/-- Network-average primal update `\bar{x}_{k+1} = \bar{x}_k - α \bar{y}_k`. -/
theorem netAvg_drfgtStep_x {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    netAvg (drfgtStep W α lam f st).x = netAvg st.x - α • netAvg st.y := by
  have hx : (drfgtStep W α lam f st).x = (fun i ↦ ∑ j : Fin n, W i j • st.x j) - α • st.y := by
    ext i a b; simp
  rw [hx, netAvg_sub, netAvg_smul, netAvg_sum_smul_of_doublyStochastic hW]

/-- Stacked-average primal update `\bar{X}_{k+1} = \bar{X}_k - α \bar{Y}_k`. -/
theorem stackAvg_drfgtStep_x {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    stackAvg (drfgtStep W α lam f st).x = stackAvg st.x - α • stackAvg st.y := by
  rw [stackAvg_def, netAvg_drfgtStep_x hW]; ext ⟨i, a⟩ b; simp [stackAvg_def]

/-- Gradient-tracking conservation across a single DRFGT step. -/
theorem netAvg_drfgtStep_y {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) {st : DRFGTState n d r}
    (hy : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) :
    netAvg (drfgtStep W α lam f st).y =
      netAvg (fun i ↦ landingField lam (f i) ((drfgtStep W α lam f st).x i)) := by
  have hstep : (drfgtStep W α lam f st).y =
      (fun i ↦ ∑ j : Fin n, W i j • st.y j) +
        (fun i ↦ landingField lam (f i) ((drfgtStep W α lam f st).x i)) -
        (fun i ↦ landingField lam (f i) (st.x i)) := by ext i a b; simp
  rw [hstep, netAvg_sub, netAvg_add, netAvg_sum_smul_of_doublyStochastic hW, hy,
    add_sub_cancel_left]

/-- Exact gradient-tracking conservation `\bar{y}_k = \frac{1}{n}\sum_i Λ_i(x_{i,k})` for all
`k : ℕ` along `drfgtIter`. -/
theorem netAvg_drfgtIter_y {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    netAvg (drfgtIter W α lam f x₀ k).y =
      netAvg (fun i ↦ landingField lam (f i) ((drfgtIter W α lam f x₀ k).x i)) := by
  induction k with
  | zero => rw [drfgtIter_zero]; congr 1; ext i a b; simp
  | succ k ih => rw [drfgtIter_succ]; exact netAvg_drfgtStep_y hW α lam f ih

/-- At step `k + 1` of `drfgtWarmIter`, the cached register `lamReg` equals `Λ_i(x_{i,k+1})`. -/
theorem drfgtWarmIter_succ_lamReg {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ)
    (k : ℕ) (i : Fin n) :
    (drfgtWarmIter W α lam f x₀ (k + 1)).lamReg i =
      landingField lam (f i) ((drfgtWarmIter W α lam f x₀ (k + 1)).x i) := by
  simp

/-- Exact index-shifted equivalence between the warm-started register trajectory `drfgtWarmIter`
(initialized with `y_{i,0} = 0, Λ_{i,0} = 0`) and `drfgtIter`: for every `k : ℕ`,
`(drfgtWarmIter W α lam f x₀ (k + 1)).toState = drfgtIter W α lam f x₀ k`. -/
theorem drfgtWarmIter_succ_toState_eq_drfgtIter {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    (drfgtWarmIter W α lam f x₀ (k + 1)).toState = drfgtIter W α lam f x₀ k := by
  induction k with
  | zero =>
    have hx : ∀ i : Fin n, ∑ j : Fin n, W i j • x₀ = x₀ := fun i ↦ by
      rw [← Finset.sum_smul, row_sum_eq_one_of_doublyStochastic hW i, one_smul]
    ext i a b <;> simp [hx i]
  | succ k ih =>
    have hstate_x : (drfgtWarmIter W α lam f x₀ (k + 1)).x = (drfgtIter W α lam f x₀ k).x := by
      simpa using congrArg DRFGTState.x ih
    have hstate_y : (drfgtWarmIter W α lam f x₀ (k + 1)).y = (drfgtIter W α lam f x₀ k).y := by
      simpa using congrArg DRFGTState.y ih
    have hlam : ∀ i : Fin n, (drfgtWarmIter W α lam f x₀ (k + 1)).lamReg i =
        landingField lam (f i) ((drfgtIter W α lam f x₀ k).x i) := fun i ↦ by
      rw [drfgtWarmIter_succ_lamReg, hstate_x]
    have hx_next : ∀ i : Fin n,
        (drfgtWarmStep W α lam f (drfgtWarmIter W α lam f x₀ (k + 1))).x i =
          (drfgtStep W α lam f (drfgtIter W α lam f x₀ k)).x i := fun i ↦ by
      rw [drfgtWarmStep_x, drfgtStep_x, hstate_x, hstate_y]
    ext i a b
    · rw [DRFGTWarmState.toState_x, drfgtWarmIter_succ (k := k + 1), hx_next i, drfgtIter_succ]
    · rw [DRFGTWarmState.toState_y, drfgtWarmIter_succ (k := k + 1), drfgtIter_succ,
        drfgtWarmStep_y, hx_next i, hlam i, hstate_y, drfgtStep_y]

/-- Cached landing-field register of `drfgtWarmIter` at step `k + 1` in terms of `drfgtIter`. -/
theorem drfgtWarmIter_succ_lamReg_eq_drfgtIter {n d r : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ)
    (k : ℕ) (i : Fin n) :
    (drfgtWarmIter W α lam f x₀ (k + 1)).lamReg i =
      landingField lam (f i) ((drfgtIter W α lam f x₀ k).x i) := by
  have hx := congrArg DRFGTState.x (drfgtWarmIter_succ_toState_eq_drfgtIter hW α lam f x₀ k)
  rw [drfgtWarmIter_succ_lamReg, ← DRFGTWarmState.toState_x, hx]

/-! ### 4. Primal Consensus Contraction, Spectral Stability, and `2 × 2` LTI Telescoping -/

/-- Young + mixing contraction bound on `‖stackedMix d W * (stackMat z - stackAvg z) + B‖²`
with factor `(1 + σ_W²) / 2` and perturbation weight `mixingRatio σ_W` (`0 ≤ σ_W < 1`). -/
theorem norm_stackedMix_mul_sub_stackAvg_add_sq_le {n d r : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W)
    (z : Fin n → Matrix (Fin d) (Fin r) ℝ) (B : Matrix (Fin n × Fin d) (Fin r) ℝ) :
    ‖stackedMix d W * (stackMat z - stackAvg z) + B‖ ^ 2 ≤
      (1 + mixingSecondSingularValue W ^ 2) / 2 * ‖stackMat z - stackAvg z‖ ^ 2 +
        mixingRatio (mixingSecondSingularValue W) * ‖B‖ ^ 2 := by
  set σ := mixingSecondSingularValue W
  have hσ1 : σ < 1 := ((isConnectedMixingNetwork_def G W).mp hnet).2.2.2.2
  have hσ0 : 0 ≤ σ := mixingSecondSingularValue_nonneg W
  have h1σ : 0 < 1 - σ ^ 2 := by nlinarith
  set u := ‖stackMat z - stackAvg z‖; set b := ‖B‖
  have htri : ‖stackedMix d W * (stackMat z - stackAvg z) + B‖ ≤ σ * u + b :=
    (norm_add_le _ _).trans (add_le_add (norm_stackedMix_mul_sub_stackAvg_le hnet z) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  rw [mixingRatio_def]
  have hid : 2 * (1 - σ ^ 2) *
      ((1 + σ ^ 2) / 2 * u ^ 2 + (1 + σ ^ 2) / (1 - σ ^ 2) * b ^ 2 - (σ * u + b) ^ 2) =
      ((1 - σ ^ 2) * u - 2 * σ * b) ^ 2 := by field_simp [h1σ.ne']; ring
  have hprod : 0 ≤ 2 * (1 - σ ^ 2) *
      ((1 + σ ^ 2) / 2 * u ^ 2 + (1 + σ ^ 2) / (1 - σ ^ 2) * b ^ 2 - (σ * u + b) ^ 2) := by
    rw [hid]; exact sq_nonneg _
  linarith [nonneg_of_mul_nonneg_right hprod (by positivity)]

/-- Single-step squared primal consensus contraction under `IsConnectedMixingNetwork G W`. -/
theorem consensus_x_sq_step_le {n d r : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W)
    (α lam : ℝ) (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    ‖stackMat (drfgtStep W α lam f st).x - stackAvg (drfgtStep W α lam f st).x‖ ^ 2 ≤
      (1 + mixingSecondSingularValue W ^ 2) / 2 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
        mixingRatio (mixingSecondSingularValue W) * α ^ 2 *
          ‖stackMat st.y - stackAvg st.y‖ ^ 2 := by
  have hW : W ∈ doublyStochastic ℝ (Fin n) := ((isConnectedMixingNetwork_def G W).mp hnet).2.2.1
  have hstep : stackMat (drfgtStep W α lam f st).x - stackAvg (drfgtStep W α lam f st).x =
      stackedMix d W * (stackMat st.x - stackAvg st.x) +
        (-(α • (stackMat st.y - stackAvg st.y))) := by
    rw [stackMat_drfgtStep_x, stackAvg_drfgtStep_x hW, Matrix.mul_sub,
      stackedMix_mul_stackAvg hW st.x]
    ext ⟨i, a⟩ b; simp; ring
  rw [hstep]
  refine (norm_stackedMix_mul_sub_stackAvg_add_sq_le hnet st.x _).trans_eq ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Squared primal consensus error recurrence along `drfgtIter W α lam f x₀` under
`IsConnectedMixingNetwork G W`. -/
theorem drfgtIter_consensus_x_sq_le {n d r : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G W)
    (α lam : ℝ) (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    ‖stackMat (drfgtIter W α lam f x₀ (k + 1)).x -
        stackAvg (drfgtIter W α lam f x₀ (k + 1)).x‖ ^ 2 ≤
      (1 + mixingSecondSingularValue W ^ 2) / 2 *
          ‖stackMat (drfgtIter W α lam f x₀ k).x - stackAvg (drfgtIter W α lam f x₀ k).x‖ ^ 2 +
        mixingRatio (mixingSecondSingularValue W) * α ^ 2 *
          ‖stackMat (drfgtIter W α lam f x₀ k).y -
            stackAvg (drfgtIter W α lam f x₀ k).y‖ ^ 2 := by
  rw [drfgtIter_succ]; exact consensus_x_sq_step_le hnet α lam f (drfgtIter W α lam f x₀ k)

/-- Entrywise nonnegativity of `stabilityMatrix σW α Lp` for `0 ≤ σW < 1`. -/
theorem stabilityMatrix_isEntrywiseNonneg {σW α Lp : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) :
    (stabilityMatrix σW α Lp).IsEntrywiseNonneg := by
  have hΘ : 0 < mixingRatio σW := mixingRatio_pos hσ0 hσ1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, stabilityMatrix_00, stabilityMatrix_01,
      stabilityMatrix_10, stabilityMatrix_11] <;> positivity

private theorem perronRoot_lt_of_pos_mulVec_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hLw : ∀ i, (L *ᵥ w) i < w i) : Matrix.perronRoot L < 1 := by
  set c := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L *ᵥ w) i / w i)
  have hc_lt : c < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (div_lt_one (hw i)).mpr (hLw i)
  have hLw_le : L *ᵥ w ≤ c • w := fun i ↦
    (div_le_iff₀ (hw i)).mp (Finset.le_sup' (f := fun j ↦ (L *ᵥ w) j / w j) (Finset.mem_univ i))
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hLv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hL i j)
  have hr_eq : Matrix.perronRoot L = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  linarith [Matrix.le_of_smul_le_mulVec (fun i j ↦ hL i j) hw hLw_le hv0 hvne hLv.ge]

private theorem stability_step_bounds {σW α Lp : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hα0 : 0 ≤ α)
    (hα : α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp))) :
    (α * Lp) ^ 2 < ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 ∧
      4 * Lp ^ 2 * α ^ 2 * mixingRatio σW < (1 - σW ^ 2) / 4 := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1plus : 0 < 1 + σW ^ 2 := by positivity
  have hαLp : α * Lp < (1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2)) := by
    have := mul_lt_mul_of_pos_right hα hLp; field_simp [hLp.ne'] at this ⊢; linarith
  have hsq : (α * Lp) ^ 2 < ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 :=
    pow_lt_pow_left₀ hαLp (mul_nonneg hα0 hLp.le) (by decide)
  refine ⟨hsq, ?_⟩
  rw [mixingRatio_def]
  calc 4 * Lp ^ 2 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2))
      = 4 * (α * Lp) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) := by ring
    _ < 4 * ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) := by
          gcongr
    _ = (1 - σW ^ 2) ^ 3 / (64 * (1 + σW ^ 2)) := by field_simp [h1σ.ne', h1plus.ne']; ring
    _ ≤ (1 - σW ^ 2) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg σW]

/-- When `0 ≤ σW < 1`, `0 < Lp`, and `0 ≤ α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp))`,
the transition matrix `stabilityMatrix σW α Lp` has Perron root strictly less than `1`. -/
theorem perronRoot_stabilityMatrix_lt_one {σW α Lp : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hα0 : 0 ≤ α)
    (hα : α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp))) :
    Matrix.perronRoot (stabilityMatrix σW α Lp) < 1 := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1plus : 0 < 1 + σW ^ 2 := by positivity
  have hΘ : 0 < mixingRatio σW := mixingRatio_pos hσ0 hσ1
  obtain ⟨hsq, h4⟩ := stability_step_bounds hσ0 hσ1 hLp hα0 hα
  set w : Fin 2 → ℝ := ![(1 : ℝ), (1 - σW ^ 2) / (32 * mixingRatio σW)]
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, w, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> positivity
  refine perronRoot_lt_of_pos_mulVec_lt (stabilityMatrix_isEntrywiseNonneg hσ0 hσ1) hw_pos ?_
  intro i; fin_cases i
  · change (stabilityMatrix σW α Lp *ᵥ w) 0 < w 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, stabilityMatrix_00,
      stabilityMatrix_01, w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have h8 : 8 * mixingRatio σW * ((1 - σW ^ 2) / (32 * mixingRatio σW)) = (1 - σW ^ 2) / 4 := by
      field_simp [hΘ.ne']; ring
    linarith
  · change (stabilityMatrix σW α Lp *ᵥ w) 1 < w 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, stabilityMatrix_10,
      stabilityMatrix_11, w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hterm : mixingRatio σW * α ^ 2 * Lp ^ 2 <
        (1 - σW ^ 2) / 2 * ((1 - σW ^ 2) / (32 * mixingRatio σW)) := by
      rw [mixingRatio_def]
      calc (1 + σW ^ 2) / (1 - σW ^ 2) * α ^ 2 * Lp ^ 2
          = (α * Lp) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) := by ring
        _ < ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 *
              ((1 + σW ^ 2) / (1 - σW ^ 2)) := by gcongr
        _ = (1 - σW ^ 2) ^ 3 / (256 * (1 + σW ^ 2)) := by field_simp [h1σ.ne', h1plus.ne']; ring
        _ ≤ (1 - σW ^ 2) ^ 3 / (64 * (1 + σW ^ 2)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos h1σ 3]
        _ = (1 - σW ^ 2) / 2 * ((1 - σW ^ 2) / (32 * ((1 + σW ^ 2) / (1 - σW ^ 2)))) := by
              field_simp [h1σ.ne', h1plus.ne']; ring
    linarith

/-- Cumulative telescoping bound on `∑_{k=1}^K ξ k 1` for nonnegative `2`-vector sequences
satisfying `ξ (k + 1) ≤ stabilityMatrix σW α Lp *ᵥ ξ k + u k` with `u k 1 = 0`. -/
theorem lti_two_sum_second_le {σW α Lp : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hα0 : 0 ≤ α)
    (hα : α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp)))
    {ξ u : ℕ → Fin 2 → ℝ} (hξ : ∀ k i, 0 ≤ ξ k i) (hu1 : ∀ k, u k 1 = 0)
    (hstep : ∀ k i, ξ (k + 1) i ≤ (stabilityMatrix σW α Lp *ᵥ ξ k) i + u k i) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ξ k 1 ≤
      8 * α ^ 2 * Lp ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
        (ξ 0 0 + ∑ k ∈ Finset.range K, u k 0) +
      (4 / (1 - σW ^ 2)) * ξ 0 1 := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1plus : 0 < 1 + σW ^ 2 := by positivity
  obtain ⟨hsq, h4⟩ := stability_step_bounds hσ0 hσ1 hLp hα0 hα
  set G := stabilityMatrix σW α Lp
  have hGnn := stabilityMatrix_isEntrywiseNonneg (α := α) (Lp := Lp) hσ0 hσ1
  set S₀ := ∑ k ∈ Finset.Icc 1 K, ξ k 0; set S₁ := ∑ k ∈ Finset.Icc 1 K, ξ k 1
  set U₀ := ∑ k ∈ Finset.range K, u k 0
  have hshift : ∀ (m : ℕ) (i : Fin 2),
      ∑ k ∈ Finset.range m, ξ (k + 1) i = ∑ k ∈ Finset.Icc 1 m, ξ k i := by
    intro m i; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
  have hrange_le : ∀ i : Fin 2,
      ∑ k ∈ Finset.range K, ξ k i ≤ ξ 0 i + ∑ k ∈ Finset.Icc 1 K, ξ k i := fun i ↦ by
    rcases K with _ | K'
    · simp [hξ 0 i]
    · rw [Finset.sum_range_succ', hshift K' i, Finset.sum_Icc_succ_top (Nat.succ_pos K')]
      linarith [hξ (K' + 1) i]
  have hsum0 : S₀ ≤ G 0 0 * (ξ 0 0 + S₀) + G 0 1 * (ξ 0 1 + S₁) + U₀ := by
    calc S₀ = ∑ k ∈ Finset.range K, ξ (k + 1) 0 := (hshift K 0).symm
      _ ≤ ∑ k ∈ Finset.range K, ((G *ᵥ ξ k) 0 + u k 0) := Finset.sum_le_sum fun k _ ↦ hstep k 0
      _ = G 0 0 * (∑ k ∈ Finset.range K, ξ k 0) + G 0 1 * (∑ k ∈ Finset.range K, ξ k 1) + U₀ := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_add_distrib,
            Finset.mul_sum, U₀]
      _ ≤ G 0 0 * (ξ 0 0 + S₀) + G 0 1 * (ξ 0 1 + S₁) + U₀ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hrange_le 0) (hGnn 0 0))
            (mul_le_mul_of_nonneg_left (hrange_le 1) (hGnn 0 1))) le_rfl
  have hsum1 : S₁ ≤ G 1 0 * (ξ 0 0 + S₀) + G 1 1 * (ξ 0 1 + S₁) := by
    calc S₁ = ∑ k ∈ Finset.range K, ξ (k + 1) 1 := (hshift K 1).symm
      _ ≤ ∑ k ∈ Finset.range K, ((G *ᵥ ξ k) 1 + u k 1) := Finset.sum_le_sum fun k _ ↦ hstep k 1
      _ = G 1 0 * (∑ k ∈ Finset.range K, ξ k 0) + G 1 1 * (∑ k ∈ Finset.range K, ξ k 1) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu1, Finset.sum_add_distrib,
            Finset.mul_sum]
      _ ≤ G 1 0 * (ξ 0 0 + S₀) + G 1 1 * (ξ 0 1 + S₁) :=
          add_le_add (mul_le_mul_of_nonneg_left (hrange_le 0) (hGnn 1 0))
            (mul_le_mul_of_nonneg_left (hrange_le 1) (hGnn 1 1))
  have h1G00_pos : 0 < 1 - G 0 0 := by simp only [G, stabilityMatrix_00]; linarith
  set det := (1 - G 0 0) * (1 - G 1 1) - G 0 1 * G 1 0
  have hdet_lb : (1 - σW ^ 2) ^ 2 / 8 ≤ det := by
    simp only [det, G, stabilityMatrix_00, stabilityMatrix_01, stabilityMatrix_10,
      stabilityMatrix_11, mixingRatio_def]
    have hb1 : 2 * (α * Lp) ^ 2 * (1 + σW ^ 2) ≤ (1 - σW ^ 2) ^ 2 / 128 := by
      calc 2 * (α * Lp) ^ 2 * (1 + σW ^ 2)
          ≤ 2 * ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 * (1 + σW ^ 2) := by gcongr
        _ = (1 - σW ^ 2) ^ 4 / (128 * (1 + σW ^ 2)) := by field_simp [h1plus.ne']; ring
        _ ≤ (1 - σW ^ 2) ^ 2 / 128 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hle1 : (1 - σW ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg σW]
              nlinarith [sq_nonneg (1 - σW ^ 2), sq_nonneg σW]
    have hb2 : 8 * (α * Lp) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) ^ 2 ≤ (1 - σW ^ 2) ^ 2 / 32 := by
      calc 8 * (α * Lp) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) ^ 2
          ≤ 8 * ((1 - σW ^ 2) ^ 2 / (16 * (1 + σW ^ 2))) ^ 2 *
              ((1 + σW ^ 2) / (1 - σW ^ 2)) ^ 2 := by gcongr
        _ = (1 - σW ^ 2) ^ 2 / 32 := by field_simp [h1σ.ne', h1plus.ne']; ring
    have hid : (1 - ((1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)))) *
          (1 - (1 + σW ^ 2) / 2) -
        8 * ((1 + σW ^ 2) / (1 - σW ^ 2)) * ((1 + σW ^ 2) / (1 - σW ^ 2) * α ^ 2 * Lp ^ 2) =
        (1 - σW ^ 2) ^ 2 / 4 - (2 * (α * Lp) ^ 2 * (1 + σW ^ 2) +
          8 * (α * Lp) ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2)) ^ 2) := by
      field_simp [h1σ.ne']; ring
    linarith [sq_nonneg (1 - σW ^ 2)]
  have helim : det * S₁ ≤ G 1 0 * (ξ 0 0 + U₀) + ((1 - G 0 0) - det) * ξ 0 1 := by
    linarith [mul_le_mul_of_nonneg_left hsum0 (hGnn 1 0),
      mul_le_mul_of_nonneg_left hsum1 h1G00_pos.le]
  have hcoeff1 : (1 - G 0 0) - det ≤ (1 - σW ^ 2) / 2 := by
    have hG00_ge : (1 + σW ^ 2) / 2 ≤ G 0 0 := by
      simp only [G, stabilityMatrix_00]
      have hΘ : 0 < mixingRatio σW := mixingRatio_pos hσ0 hσ1
      linarith [show 0 ≤ 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW by positivity]
    linarith [show 0 < det from lt_of_lt_of_le (by positivity) hdet_lb]
  have hdet_S1 : ((1 - σW ^ 2) ^ 2 / 8) * S₁ ≤
      G 1 0 * (ξ 0 0 + U₀) + ((1 - σW ^ 2) / 2) * ξ 0 1 :=
    (mul_le_mul_of_nonneg_right hdet_lb (Finset.sum_nonneg fun k _ ↦ hξ k 1)).trans <|
      helim.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff1 (hξ 0 1)))
  have hdiv : S₁ ≤ (G 1 0 * (ξ 0 0 + U₀) + ((1 - σW ^ 2) / 2) * ξ 0 1) /
      ((1 - σW ^ 2) ^ 2 / 8) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hdet_S1]
  refine hdiv.trans_eq ?_
  simp only [G, stabilityMatrix_10, mixingRatio_def]
  field_simp [h1σ.ne']; ring

end Papers.arxiv_2405_11590

end

end
