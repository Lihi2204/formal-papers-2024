module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.MatrixMultPower
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Sparse ReLU Neural Network Approximation of Matrix Inversion

This module formalizes Section 4.2's sparse ReLU neural network approximation of the matrix
inversion map $A \mapsto (I_n - A)^{-1}$ on $\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 1 -
\delta\}$ under standard Lean axioms, using Euler's dyadic factorization of truncated Neumann
series to achieve $\mathcal{O}(2^l n^2 (n + l))$ nonzero parameters rather than $4^l$ blowup.

## Main declarations

* `Papers.arxiv_2404_06834.nnzCount_sparseConcat_parallelNet₂_le`:
  reusable sharp $\ell_0$ parameter bound for sparsely concatenating a network after a binary
  parallelization `parallelNet₂`, avoiding double-counting of depth-extended junction layers.
* `Papers.arxiv_2404_06834.invIterLevel`, `Papers.arxiv_2404_06834.invIterLevel_def`,
  `Papers.arxiv_2404_06834.one_le_invIterLevel`:
  dyadic Neumann truncation level
  $l(\varepsilon, \delta) := \lceil \log_2(\log_{1-\delta}(\delta \varepsilon / 2) + 1) \rceil$
  and its positivity on $\varepsilon, \delta \in (0, 1)$.
* `Papers.arxiv_2404_06834.geom_sum_two_pow_succ`,
  `Papers.arxiv_2404_06834.isUnit_one_sub_of_opNorm_le`,
  `Papers.arxiv_2404_06834.norm_one_sub_inv_sub_geom_sum_le`:
  noncommutative Euler dyadic factorization
  $\sum_{k < 2^{m+1}} A^k = (\sum_{k < 2^m} A^k)(A^{2^m} + 1)$, spectral-norm invertibility and
  resolvent bound $\|(I_n - A)^{-1}\|_2 \le \delta^{-1}$, and Neumann truncation bound
  $\|(I_n - A)^{-1} - \sum_{k < 2^{l(\varepsilon,\delta)}} A^k\|_2 \le \varepsilon / 2$.
* `Papers.arxiv_2404_06834.cInv`, `Papers.arxiv_2404_06834.cInv_pos`,
  `Papers.arxiv_2404_06834.matAddIdNet`, `Papers.arxiv_2404_06834.matInvBound`,
  `Papers.arxiv_2404_06834.matInvStage`, `Papers.arxiv_2404_06834.matInvNet`,
  `Papers.arxiv_2404_06834.inDim_matInvNet`, `Papers.arxiv_2404_06834.outDim_matInvNet`,
  `Papers.arxiv_2404_06834.norm_one_sub_inv_sub_matInvNet_le`,
  `Papers.arxiv_2404_06834.length_matInvNet_le`,
  `Papers.arxiv_2404_06834.nnzCount_matInvNet_le`,
  `Papers.arxiv_2404_06834.exists_reluNet_matInv`:
  explicit ReLU matrix inversion network $\Phi_{\mathrm{inv}; \varepsilon}^{1-\delta, n}$ and
  universal constant $C_{\mathrm{inv}} > 0$ with spectral-norm error at most $\varepsilon$, depth
  at most $C_{\mathrm{inv}} l (\log_2(1/\varepsilon) + \log_2(1/\delta) + \log_2 n + l)$, and
  $\ell_0$ nonzero parameter count at most
  $C_{\mathrm{inv}} 2^l n^2 (n + l) (\log_2(1/\varepsilon) + \log_2(1/\delta) + \log_2 n + l)$.

## Source correspondence

* Section 4.1, Lemmas 3–4 (`lemma: sparse concatenation`, `lemma: parallelization`):
  `nnzCount_sparseConcat_parallelNet₂_le`.
* Section 4.2, Proposition 2 (`prop: matrix inverse`): `invIterLevel`, `one_le_invIterLevel`,
  `geom_sum_two_pow_succ`, `isUnit_one_sub_of_opNorm_le`, `norm_one_sub_inv_sub_geom_sum_le`,
  `cInv`, `matAddIdNet`, `matInvBound`, `matInvStage`, `matInvNet`,
  `norm_one_sub_inv_sub_matInvNet_le`, `length_matInvNet_le`, `nnzCount_matInvNet_le`,
  `exists_reluNet_matInv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### Sharp Sparsity Bound for `sparseConcat` Composed with `parallelNet₂` -/

private lemma nnzLayer_reluIdTailChain_last (d : ℕ) :
    ∀ k : ℕ, nnzLayer (NeuralNetwork.ANN.mk (d + d) d (reluIdTailChain d k)) k = 2 * d
  | 0 => by
    change nnzLayer (NeuralNetwork.ANN.mk (d + d) d
      (NeuralNetwork.ANNChain.single ⟨posNegOutMatrix d, 0⟩)) 0 = 2 * d
    rw [nnzLayer_mk_single, ite_eq_left rfl, layerNnz_mk, nnzMatrix_posNegOutMatrix,
      nnzVec_zero, add_zero]
  | k + 1 => by
    change nnzLayer (NeuralNetwork.ANN.mk (d + d) d
      (NeuralNetwork.ANNChain.cons
        ⟨(1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ), 0⟩ (reluIdTailChain d k))) (k + 1) = 2 * d
    rw [nnzLayer_mk_cons_succ]
    exact nnzLayer_reluIdTailChain_last d k

private lemma nnzLayer_reluIdNet_last_of_two_le (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    nnzLayer (reluIdNet d m) (m - 1) = 2 * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change nnzLayer (NeuralNetwork.ANN.mk d d
    (NeuralNetwork.ANNChain.cons ⟨posNegInMatrix d, 0⟩ (reluIdTailChain d k))) (k + 1) = 2 * d
  rw [nnzLayer_mk_cons_succ]
  exact nnzLayer_reluIdTailChain_last d k

private lemma nnzLayer_reluIdTwo_comp_chain_last {a d : ℕ} :
    ∀ c : NeuralNetwork.ANNChain a d,
      nnzLayer (NeuralNetwork.ANN.mk a d
        ((NeuralNetwork.ANNChain.cons ⟨posNegInMatrix d, 0⟩
          (NeuralNetwork.ANNChain.single ⟨posNegOutMatrix d, 0⟩)).comp c)) c.length = 2 * d
  | NeuralNetwork.ANNChain.single L => by
    change nnzLayer (NeuralNetwork.ANN.mk a d
      (NeuralNetwork.ANNChain.cons
        ((⟨posNegInMatrix d, 0⟩ : NeuralNetwork.AffineLayer d (d + d)).comp L)
        (NeuralNetwork.ANNChain.single ⟨posNegOutMatrix d, 0⟩))) (0 + 1) = 2 * d
    rw [nnzLayer_mk_cons_succ, nnzLayer_mk_single, ite_eq_left rfl, layerNnz_mk,
      nnzMatrix_posNegOutMatrix, nnzVec_zero, add_zero]
  | NeuralNetwork.ANNChain.cons head tail => by
    change nnzLayer (NeuralNetwork.ANN.mk a d
      (NeuralNetwork.ANNChain.cons head
        ((NeuralNetwork.ANNChain.cons ⟨posNegInMatrix d, 0⟩
          (NeuralNetwork.ANNChain.single ⟨posNegOutMatrix d, 0⟩)).comp tail)))
      (tail.length + 1) = 2 * d
    rw [nnzLayer_mk_cons_succ]
    exact nnzLayer_reluIdTwo_comp_chain_last tail

private lemma isColAtMostOneNonzero_one (d : ℕ) :
    IsColAtMostOneNonzero (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = (1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (one_smul ℝ _).symm
  rw [h1]
  exact isColAtMostOneNonzero_smul_one d 1

private lemma nnzLayer_extendLayers_last_of_lt_le (Ψ : NeuralNetwork.ANN) {L : ℕ}
    (hlt : Ψ.length < L) :
    nnzLayer (extendLayers Ψ L) (L - 1) ≤ 2 * Ψ.outDim := by
  let d := Ψ.outDim
  let m := L - Ψ.length
  have hm_pos : 1 ≤ m := by omega
  rw [extendLayers_of_lt Ψ hlt]
  by_cases hm1 : m = 1
  · have hLm : L - Ψ.length = 1 := hm1
    have hidx : L - 1 = Ψ.length := by omega
    rw [hLm, hidx, sparseConcat_def]
    have hassoc : ((reluIdNet d 1).comp (reluIdNet d 2)
        ((inDim_reluIdNet d 1).trans (outDim_reluIdNet d 2).symm)).comp Ψ
        (inDim_reluIdNet d 2) =
      (NeuralNetwork.ANN.matrixANN (1 : Matrix (Fin d) (Fin d) ℝ)).comp
        ((reluIdNet d 2).comp Ψ (inDim_reluIdNet d 2))
        ((NeuralNetwork.ANN.inDim_matrixANN _).trans (outDim_reluIdNet d 2).symm) :=
      NeuralNetwork.ANN.comp_assoc (reluIdNet d 1) (reluIdNet d 2) Ψ _ _
    rw [hassoc]
    refine (nnzLayer_colSparse_comp_le (isColAtMostOneNonzero_one d)
      ((reluIdNet d 2).comp Ψ (inDim_reluIdNet d 2)) _ Ψ.length).trans ?_
    rcases Ψ with ⟨a, b, c⟩
    exact le_of_eq (nnzLayer_reluIdTwo_comp_chain_last c)
  · have hm2 : 2 ≤ m := by omega
    have hlenR : (reluIdNet d m).length = m := length_reluIdNet d m hm_pos
    have hlenS : (sparseConcat (reluIdNet d m) Ψ (inDim_reluIdNet d m)).length = L := by
      rw [length_sparseConcat, hlenR]
      omega
    have hlast := nnzLayer_sparseConcat_last_of_two_le (reluIdNet d m) Ψ
      (inDim_reluIdNet d m) (by rw [hlenR]; exact hm2)
    rw [hlenS, hlenR] at hlast
    rw [hlast]
    exact le_of_eq (nnzLayer_reluIdNet_last_of_two_le d hm2)

private lemma nnzCount_extendLayers_add_last_le (Ψ : NeuralNetwork.ANN) {L : ℕ}
    (hL : Ψ.length ≤ L) :
    nnzCount (extendLayers Ψ L) + nnzLayer (extendLayers Ψ L) (L - 1) ≤
      2 * nnzCount Ψ + 4 * Ψ.outDim * L := by
  have hΨ_pos := Ψ.one_le_length
  have hlast_Ψ : nnzLayer Ψ (Ψ.length - 1) ≤ nnzCount Ψ :=
    Finset.single_le_sum (f := nnzLayer Ψ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_lt hΨ_pos Nat.zero_lt_one))
  rcases eq_or_lt_of_le hL with heq | hlt
  · rw [extendLayers_of_eq Ψ heq, ← heq]
    omega
  · have hc := nnzCount_extendLayers_of_lt_le Ψ hlt
    have hl := nnzLayer_extendLayers_last_of_lt_le Ψ hlt
    have hsub : L - Ψ.length ≤ L - 1 := by omega
    have hmul : 4 * Ψ.outDim * (L - Ψ.length) ≤ 4 * Ψ.outDim * (L - 1) :=
      Nat.mul_le_mul_left _ hsub
    have hsplit : 4 * Ψ.outDim * (L - 1) + 4 * Ψ.outDim = 4 * Ψ.outDim * L := by
      calc 4 * Ψ.outDim * (L - 1) + 4 * Ψ.outDim
          = 4 * Ψ.outDim * (L - 1 + 1) := by ring
        _ = 4 * Ψ.outDim * L := by rw [show L - 1 + 1 = L by omega]
    omega

/-- Sharp total $\ell_0$ nonzero parameter bound for sparsely concatenating `A` after a binary
parallelization `parallelNet₂ B C`, avoiding double-counting of the extended branches' final
layers so that recursive binary trees double rather than quadruple parameter counts per stage. -/
theorem nnzCount_sparseConcat_parallelNet₂_le (A B C : NeuralNetwork.ANN)
    (h : A.inDim = (parallelNet₂ B C).outDim) :
    nnzCount (sparseConcat A (parallelNet₂ B C) h) ≤
      2 * nnzCount A + 2 * nnzCount B + 2 * nnzCount C +
        4 * (B.outDim + C.outDim) * max B.length C.length := by
  let L := max B.length C.length
  have hsc := nnzCount_sparseConcat_le_add_two_mul A (parallelNet₂ B C) h
  rw [length_parallelNet₂, nnzCount_parallelNet₂_eq_add, nnzLayer_parallelNet₂] at hsc
  have hB := nnzCount_extendLayers_add_last_le B (le_max_left B.length C.length)
  have hC := nnzCount_extendLayers_add_last_le C (le_max_right B.length C.length)
  have hout : 4 * B.outDim * L + 4 * C.outDim * L = 4 * (B.outDim + C.outDim) * L := by ring
  linarith

/-! ### Neumann Series Truncation Level and Euler Dyadic Factorization -/

/-- Dyadic iteration depth
$l(\varepsilon, \delta) := \lceil \log_2(\log_{1-\delta}(\delta \varepsilon / 2) + 1) \rceil$
controlling the Neumann partial sum of length $2^{l(\varepsilon, \delta)}$. -/
noncomputable def invIterLevel (ε δ : ℝ) : ℕ :=
  ⌈Real.logb 2 (Real.logb (1 - δ) (δ * ε / 2) + 1)⌉₊

lemma invIterLevel_def (ε δ : ℝ) :
    invIterLevel ε δ = ⌈Real.logb 2 (Real.logb (1 - δ) (δ * ε / 2) + 1)⌉₊ := rfl

/-- For $\varepsilon \in (0, 1)$ and $\delta \in (0, 1)$, the Neumann iteration depth satisfies
$1 \le l(\varepsilon, \delta)$. -/
theorem one_le_invIterLevel {ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 ≤ invIterLevel ε δ := by
  have hu_pos : 0 < Real.logb (1 - δ) (δ * ε / 2) :=
    Real.logb_pos_of_base_lt_one (by linarith) (by linarith) (by positivity) (by nlinarith)
  have hlog_pos : 0 < Real.logb 2 (Real.logb (1 - δ) (δ * ε / 2) + 1) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
  exact Nat.ceil_pos.mpr hlog_pos

/-- Noncommutative Euler dyadic factorization step: in any semiring, the geometric partial sum of
length $2^{m+1}$ factors as $(\sum_{k < 2^m} A^k) (A^{2^m} + 1)$. -/
theorem geom_sum_two_pow_succ {R : Type*} [Semiring R] (A : R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (m + 1)), A ^ k =
      (∑ k ∈ Finset.range (2 ^ m), A ^ k) * (A ^ (2 ^ m) + 1) := by
  have htwo : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  rw [htwo, Finset.sum_range_add]
  have hshift : ∑ k ∈ Finset.range (2 ^ m), A ^ (2 ^ m + k) =
      (∑ k ∈ Finset.range (2 ^ m), A ^ k) * A ^ (2 ^ m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (2 ^ m) k, pow_add]
  rw [hshift, mul_add, mul_one, add_comm]

private lemma opNorm_one_le (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hx : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
      (1 : Matrix (Fin n) (Fin n) ℝ)) x) = x := by
    apply PiLp.ext; intro i
    change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = x.ofLp i
    rw [Matrix.one_mulVec]
  rw [hx, one_mul]

private lemma opNorm_pow_le_of_opNorm_le {n : ℕ} {q : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ q) :
    ∀ k : ℕ, ‖A ^ k‖ ≤ q ^ k
  | 0 => by simpa using opNorm_one_le n
  | k + 1 =>
    (norm_pow_le' A (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg A) hA (k + 1))

private lemma mul_geom_sum_one_sub (δ : ℝ) :
    ∀ N : ℕ, δ * ∑ k ∈ Finset.range N, (1 - δ) ^ k = 1 - (1 - δ) ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, mul_geom_sum_one_sub δ N, pow_succ]
    ring

private lemma opNorm_geom_sum_le_inv_delta {δ : ℝ} {n : ℕ}
    (hδ₀ : 0 < δ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, A ^ k‖ ≤ 1 / δ := by
  have h1d_nn : 0 ≤ 1 - δ := le_trans (norm_nonneg A) hA
  have hsum_norm : ‖∑ k ∈ Finset.range N, A ^ k‖ ≤ ∑ k ∈ Finset.range N, (1 - δ) ^ k :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ opNorm_pow_le_of_opNorm_le A hA k)
  have hpow_nn : 0 ≤ (1 - δ) ^ N := pow_nonneg h1d_nn N
  have hmul : δ * ∑ k ∈ Finset.range N, (1 - δ) ^ k ≤ 1 := by
    rw [mul_geom_sum_one_sub δ N]
    linarith
  have hgeom_le : ∑ k ∈ Finset.range N, (1 - δ) ^ k ≤ 1 / δ := by
    rw [le_div_iff₀' hδ₀]
    exact hmul
  exact hsum_norm.trans hgeom_le

/-- For $\delta > 0$ and any $A \in \mathbb{R}^{n \times n}$ with $\|A\|_2 \le 1 - \delta$, the
matrix $I_n - A$ is invertible and its nonsingular inverse satisfies
$\|(I_n - A)^{-1}\|_2 \le \delta^{-1}$. -/
theorem isUnit_one_sub_of_opNorm_le {δ : ℝ} {n : ℕ}
    (hδ₀ : 0 < δ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - A) ∧
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹‖ ≤ δ⁻¹ := by
  have hlt1 : ‖A‖ < 1 := by linarith
  refine ⟨isUnit_one_sub_of_norm_lt_one hlt1, ?_⟩
  rw [Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse A hlt1]
  have htsum := tsum_geometric_le_of_norm_lt_one A hlt1
  have hone := opNorm_one_le n
  have hinv_le : (1 - ‖A‖)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ₀ (by linarith)
  linarith

/-- Truncated Neumann series error bound: for $\varepsilon, \delta \in (0, 1)$ and any
$A \in \mathbb{R}^{n \times n}$ with $\|A\|_2 \le 1 - \delta$, truncating the Neumann series at
$2^{l(\varepsilon, \delta)}$ approximates $(I_n - A)^{-1}$ within $\varepsilon / 2$ in spectral
norm. -/
theorem norm_one_sub_inv_sub_geom_sum_le {ε δ : ℝ} {n : ℕ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) :
    ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ -
      ∑ k ∈ Finset.range (2 ^ invIterLevel ε δ), A ^ k‖ ≤ ε / 2 := by
  let l := invIterLevel ε δ
  have hlt1 : ‖A‖ < 1 := by linarith
  have hrem : ((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ -
      ∑ k ∈ Finset.range (2 ^ l), A ^ k =
      A ^ (2 ^ l) * ((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ := by
    conv_lhs =>
      rw [Matrix.nonsing_inv_eq_ringInverse,
        NormedRing.inverse_one_sub_nth_order' (2 ^ l) hlt1]
    rw [add_sub_cancel_left, ← Matrix.nonsing_inv_eq_ringInverse]
  have hinv_norm : ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹‖ ≤ δ⁻¹ :=
    (isUnit_one_sub_of_opNorm_le hδ₀ A hA).2
  have h1d_pos : 0 < 1 - δ := by linarith
  have h1d_lt1 : 1 - δ < 1 := by linarith
  have hpow_norm : ‖A ^ (2 ^ l)‖ ≤ (1 - δ) ^ (2 ^ l) :=
    opNorm_pow_le_of_opNorm_le A hA (2 ^ l)
  let u := Real.logb (1 - δ) (δ * ε / 2)
  have hu_pos : 0 < u :=
    Real.logb_pos_of_base_lt_one h1d_pos h1d_lt1 (by positivity) (by nlinarith)
  have hceil : Real.logb 2 (u + 1) ≤ (l : ℝ) := Nat.le_ceil _
  have hu_le_pow : u ≤ ((2 ^ l : ℕ) : ℝ) := by
    have hup1 : u + 1 ≤ ((2 ^ l : ℕ) : ℝ) := by
      calc u + 1
          = (2 : ℝ) ^ Real.logb 2 (u + 1) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ (l : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
        _ = ((2 ^ l : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hdecay : (1 - δ) ^ (2 ^ l) ≤ δ * ε / 2 := by
    have hrpow : (1 - δ) ^ ((2 ^ l : ℕ) : ℝ) ≤ δ * ε / 2 :=
      (Real.logb_le_iff_le_rpow_of_base_lt_one h1d_pos h1d_lt1 (by positivity)).mp hu_le_pow
    rwa [Real.rpow_natCast] at hrpow
  rw [hrem]
  calc ‖A ^ (2 ^ l) * ((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹‖
      ≤ ‖A ^ (2 ^ l)‖ * ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹‖ := norm_mul_le _ _
    _ ≤ (1 - δ) ^ (2 ^ l) * δ⁻¹ :=
        mul_le_mul hpow_norm hinv_norm (norm_nonneg _) (pow_nonneg (le_of_lt h1d_pos) _)
    _ ≤ (δ * ε / 2) * δ⁻¹ :=
        mul_le_mul_of_nonneg_right hdecay (inv_nonneg.mpr (le_of_lt hδ₀))
    _ = ε / 2 := by
        have hδne : δ ≠ 0 := ne_of_gt hδ₀
        field_simp

/-! ### Explicit ReLU Matrix Inversion Network (`matInvNet`) -/

/-- Universal constant $C_{\mathrm{inv}} > 0$ governing both the depth and the $\ell_0$ nonzero
parameter count of the ReLU matrix inversion network `matInvNet`. -/
def cInv : ℝ := 110000

lemma cInv_def : cInv = 110000 := rfl

/-- Strict positivity of the universal matrix inversion constant `cInv`. -/
theorem cInv_pos : 0 < cInv := by norm_num [cInv]

/-- Depth-$1$ affine ReLU network realizing the matrix shift $M \mapsto M + I_n$ in column-major
coordinates on $\mathbb{R}^{n^2}$. -/
noncomputable def matAddIdNet (n : ℕ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp

@[simp, grind =] lemma inDim_matAddIdNet (n : ℕ) : (matAddIdNet n).inDim = n * n := rfl

@[simp, grind =] lemma outDim_matAddIdNet (n : ℕ) : (matAddIdNet n).outDim = n * n := rfl

@[simp, grind =] lemma length_matAddIdNet (n : ℕ) : (matAddIdNet n).length = 1 :=
  NeuralNetwork.ANN.length_affineANN _ _

@[simp, grind =] lemma nnzCount_matAddIdNet (n : ℕ) :
    nnzCount (matAddIdNet n) = n * n + n := by
  rw [matAddIdNet, nnzCount_affineANN, nnzMatrix_one, nnzVec_vecMat_one]

private lemma matrVec_realizeReluAt_matAddIdNet (n : ℕ) (v : EuclideanSpace ℝ (Fin (n * n))) :
    matrVec (realizeReluAt (matAddIdNet n) (inDim_matAddIdNet n) (outDim_matAddIdNet n) v) =
      matrVec v + (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have heq : realizeReluAt (matAddIdNet n) (inDim_matAddIdNet n) (outDim_matAddIdNet n) v =
      v + vecMat (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply PiLp.ext; intro idx
    change ((NeuralNetwork.ANN.affineANN (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
      (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp).realize NeuralNetwork.relu v.ofLp) idx =
      v.ofLp idx + (vecMat (1 : Matrix (Fin n) (Fin n) ℝ)).ofLp idx
    rw [NeuralNetwork.ANN.realize_affineANN, Matrix.one_mulVec]
    rfl
  rw [heq, matrVec_add, matrVec_vecMat]

/-- Uniform spectral-norm cap $Z_2(\varepsilon, \delta) := 3 + \varepsilon + 1 / \delta$ bounding
both matrix operands fed into `matMulNet` at every stage of the Neumann product recursion. -/
noncomputable def matInvBound (ε δ : ℝ) : ℝ :=
  3 + ε + 1 / δ

lemma matInvBound_def (ε δ : ℝ) : matInvBound ε δ = 3 + ε + 1 / δ := rfl

/-- Dimension-bundled stage-$i$ ReLU network approximating the dyadic Neumann partial sum
$\sum_{k < 2^i} A^k$ via Euler's factorization
$\Phi^i = \Phi_{\mathrm{mult}} \odot P(\Phi^{i-1}, \Phi^1 \odot \Phi_{2^{i-1}}) \circ D_2$. -/
noncomputable def matInvStage (ε δ : ℝ) (n l : ℕ) :
    ℕ → { Φ : NeuralNetwork.ANN // Φ.inDim = n * n ∧ Φ.outDim = n * n }
  | 0 => ⟨matAddIdNet n, rfl, rfl⟩
  | 1 => ⟨matAddIdNet n, rfl, rfl⟩
  | m + 2 =>
    let prev := matInvStage ε δ n l (m + 1)
    let η := ε / (2 * (5 : ℝ) ^ (l - (m + 1)))
    let powNet := matPowTwoNet (δ * η) n (m + 1)
    let powBranch := sparseConcat (matAddIdNet n) powNet
      ((inDim_matAddIdNet n).trans (outDim_matPowTwoNet _ _ _).symm)
    let par := parallelNet₂ prev.1 powBranch
    let mul := matMulNet (matInvBound ε δ) η n n n
    let hhmul : mul.inDim = par.outDim :=
      (inDim_matMulNet _ _ _ _ _).trans
        ((outDim_parallelNet₂ prev.1 powBranch).trans
          (congrArg₂ (· + ·) prev.2.2
            ((outDim_sparseConcat _ _ _).trans (outDim_matAddIdNet n)))).symm
    let cat := sparseConcat mul par hhmul
    let hcat_in : cat.inDim = (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n))).outDim :=
      ((inDim_sparseConcat mul par hhmul).trans
        ((inDim_parallelNet₂ prev.1 powBranch).trans
          (congrArg₂ (· + ·) prev.2.1
            ((inDim_sparseConcat _ _ _).trans (inDim_matPowTwoNet _ _ _))))).trans
        (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix (n * n))).symm
    ⟨cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n))) hcat_in,
      (NeuralNetwork.ANN.inDim_comp _ _ _).trans
        (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix (n * n))),
      (NeuralNetwork.ANN.outDim_comp _ _ _).trans
        ((outDim_sparseConcat mul par hhmul).trans (outDim_matMulNet _ _ _ _ _))⟩

/-- Explicit ReLU neural network $\Phi_{\mathrm{inv}; \varepsilon}^{1-\delta, n}$ approximating
matrix inversion $A \mapsto (I_n - A)^{-1}$ on $\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 1 -
\delta\}$ at truncation depth $l(\varepsilon, \delta)$. -/
noncomputable def matInvNet (ε δ : ℝ) (n : ℕ) : NeuralNetwork.ANN :=
  (matInvStage ε δ n (invIterLevel ε δ) (invIterLevel ε δ)).1

lemma matInvNet_def (ε δ : ℝ) (n : ℕ) :
    matInvNet ε δ n = (matInvStage ε δ n (invIterLevel ε δ) (invIterLevel ε δ)).1 := rfl

/-- Input dimension of `matInvNet ε δ n` is `n * n`. -/
@[simp, grind =]
theorem inDim_matInvNet (ε δ : ℝ) (n : ℕ) :
    (matInvNet ε δ n).inDim = n * n :=
  (matInvStage ε δ n (invIterLevel ε δ) (invIterLevel ε δ)).2.1

/-- Output dimension of `matInvNet ε δ n` is `n * n`. -/
@[simp, grind =]
theorem outDim_matInvNet (ε δ : ℝ) (n : ℕ) :
    (matInvNet ε δ n).outDim = n * n :=
  (matInvStage ε δ n (invIterLevel ε δ) (invIterLevel ε δ)).2.2

private lemma realizeReluAt_parallelNet₂_of_eq (Φ₁ Φ₂ : NeuralNetwork.ANN)
    {d₁ m₁ d₂ m₂ : ℕ}
    (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = m₁)
    (hin₂ : Φ₂.inDim = d₂) (hout₂ : Φ₂.outDim = m₂)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    realizeReluAt (parallelNet₂ Φ₁ Φ₂)
      ((inDim_parallelNet₂ Φ₁ Φ₂).trans (congrArg₂ (· + ·) hin₁ hin₂))
      ((outDim_parallelNet₂ Φ₁ Φ₂).trans (congrArg₂ (· + ·) hout₁ hout₂))
      (WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp)) =
      WithLp.toLp 2 (Fin.append
        (realizeReluAt Φ₁ hin₁ hout₁ x₁).ofLp
        (realizeReluAt Φ₂ hin₂ hout₂ x₂).ofLp) := by
  rcases Φ₁ with ⟨i₁, o₁, c₁⟩
  rcases Φ₂ with ⟨i₂, o₂, c₂⟩
  change i₁ = d₁ at hin₁; change o₁ = m₁ at hout₁
  change i₂ = d₂ at hin₂; change o₂ = m₂ at hout₂
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact realizeReluAt_parallelNet₂ ⟨i₁, o₁, c₁⟩ ⟨i₂, o₂, c₂⟩ x₁ x₂

private lemma realizeReluAt_comp_dup₂Matrix (Φ : NeuralNetwork.ANN) {d m : ℕ}
    (hin : Φ.inDim = d + d) (hout : Φ.outDim = m) (x : EuclideanSpace ℝ (Fin d)) :
    realizeReluAt (Φ.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix d))
      (hin.trans (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix d)).symm))
      ((NeuralNetwork.ANN.inDim_comp _ _ _).trans
        (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix d))) hout x =
      realizeReluAt Φ hin hout (WithLp.toLp 2 (Fin.append x.ofLp x.ofLp)) := by
  have hcomp := realizeReluAt_comp Φ (NeuralNetwork.ANN.matrixANN (dup₂Matrix d))
    (hin.trans (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix d)).symm)
    (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix d))
    (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix d)) hin hout x
  refine hcomp.trans ?_
  congr 1
  apply PiLp.ext; intro idx
  change ((NeuralNetwork.ANN.matrixANN (dup₂Matrix d)).realize NeuralNetwork.relu x.ofLp) idx =
    Fin.append x.ofLp x.ofLp idx
  rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_dup₂Matrix]

private lemma matrVec_matInvStage_succ (ε δ : ℝ) (n l m : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let prev := matInvStage ε δ n l (m + 1)
    let η := ε / (2 * (5 : ℝ) ^ (l - (m + 1)))
    let powNet := matPowTwoNet (δ * η) n (m + 1)
    let S_hat := matrVec (realizeReluAt prev.1 prev.2.1 prev.2.2 (vecMat A))
    let P_hat := matrVec (realizeReluAt powNet
      (inDim_matPowTwoNet _ _ _) (outDim_matPowTwoNet _ _ _) (vecMat A))
    matrVec (realizeReluAt (matInvStage ε δ n l (m + 2)).1
      (matInvStage ε δ n l (m + 2)).2.1 (matInvStage ε δ n l (m + 2)).2.2 (vecMat A)) =
      matrVec (realizeReluAt (matMulNet (matInvBound ε δ) η n n n)
        (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
        (WithLp.toLp 2 (Fin.append (vecMat S_hat).ofLp
          (vecMat (P_hat + (1 : Matrix (Fin n) (Fin n) ℝ))).ofLp))) := by
  let prev := matInvStage ε δ n l (m + 1)
  let η := ε / (2 * (5 : ℝ) ^ (l - (m + 1)))
  let powNet := matPowTwoNet (δ * η) n (m + 1)
  let powBranch := sparseConcat (matAddIdNet n) powNet
    ((inDim_matAddIdNet n).trans (outDim_matPowTwoNet _ _ _).symm)
  let par := parallelNet₂ prev.1 powBranch
  let mul := matMulNet (matInvBound ε δ) η n n n
  have hpowB_in : powBranch.inDim = n * n :=
    (inDim_sparseConcat _ _ _).trans (inDim_matPowTwoNet _ _ _)
  have hpowB_out : powBranch.outDim = n * n :=
    (outDim_sparseConcat _ _ _).trans (outDim_matAddIdNet n)
  have hpar_in : par.inDim = n * n + n * n :=
    (inDim_parallelNet₂ prev.1 powBranch).trans (congrArg₂ (· + ·) prev.2.1 hpowB_in)
  have hpar_out : par.outDim = n * n + n * n :=
    (outDim_parallelNet₂ prev.1 powBranch).trans (congrArg₂ (· + ·) prev.2.2 hpowB_out)
  have hhmul : mul.inDim = par.outDim := (inDim_matMulNet _ _ _ _ _).trans hpar_out.symm
  let cat := sparseConcat mul par hhmul
  have hcat_in : cat.inDim = n * n + n * n := (inDim_sparseConcat mul par hhmul).trans hpar_in
  have hcat_out : cat.outDim = n * n :=
    (outDim_sparseConcat mul par hhmul).trans (outDim_matMulNet _ _ _ _ _)
  have h1 := realizeReluAt_comp_dup₂Matrix cat hcat_in hcat_out (vecMat A)
  have h2 := realizeReluAt_sparseConcat mul par hhmul hpar_in hpar_out
    (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
    (WithLp.toLp 2 (Fin.append (vecMat A).ofLp (vecMat A).ofLp))
  have h3 := realizeReluAt_parallelNet₂_of_eq prev.1 powBranch
    prev.2.1 prev.2.2 hpowB_in hpowB_out (vecMat A) (vecMat A)
  have hpowB_vec : realizeReluAt powBranch hpowB_in hpowB_out (vecMat A) =
      vecMat (matrVec (realizeReluAt powNet
        (inDim_matPowTwoNet _ _ _) (outDim_matPowTwoNet _ _ _) (vecMat A)) +
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hsc := realizeReluAt_sparseConcat (matAddIdNet n) powNet
      ((inDim_matAddIdNet n).trans (outDim_matPowTwoNet _ _ _).symm)
      (inDim_matPowTwoNet _ _ _) (outDim_matPowTwoNet _ _ _)
      (inDim_matAddIdNet n) (outDim_matAddIdNet n) (vecMat A)
    have hm := matrVec_realizeReluAt_matAddIdNet n
      (realizeReluAt powNet (inDim_matPowTwoNet _ _ _) (outDim_matPowTwoNet _ _ _) (vecMat A))
    rw [hsc, ← hm, vecMat_matrVec]
  have hprev_vec : realizeReluAt prev.1 prev.2.1 prev.2.2 (vecMat A) =
      vecMat (matrVec (realizeReluAt prev.1 prev.2.1 prev.2.2 (vecMat A))) :=
    (vecMat_matrVec _).symm
  dsimp only
  change matrVec (realizeReluAt (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n)))
    (hcat_in.trans (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix (n * n))).symm))
    ((NeuralNetwork.ANN.inDim_comp _ _ _).trans
      (NeuralNetwork.ANN.inDim_matrixANN (dup₂Matrix (n * n)))) hcat_out (vecMat A)) = _
  rw [h1, h2, h3, hprev_vec, matrVec_vecMat, hpowB_vec]

private lemma norm_matInvStage_sub_geom_sum_le {ε δ : ℝ} {n l : ℕ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) :
    ∀ {i : ℕ}, 1 ≤ i → i ≤ l →
      ‖matrVec (realizeReluAt (matInvStage ε δ n l i).1
          (matInvStage ε δ n l i).2.1 (matInvStage ε δ n l i).2.2 (vecMat A)) -
        ∑ k ∈ Finset.range (2 ^ i), A ^ k‖ ≤ ε / (2 * (5 : ℝ) ^ (l - i))
  | 0, hi, _ => by omega
  | 1, _, _ => by
    dsimp only [matInvStage]
    rw [matrVec_realizeReluAt_matAddIdNet, matrVec_vecMat]
    have hsum2 : ∑ k ∈ Finset.range (2 ^ 1), A ^ k = A + (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        pow_zero, pow_one, add_comm]
    rw [hsum2, sub_self, norm_zero]
    positivity
  | m + 2, _, hil => by
    let j := m + 1
    have hj_pos : 1 ≤ j := Nat.succ_pos m
    have hjl : j ≤ l := by omega
    have hr_pos : 1 ≤ l - j := by omega
    let η : ℝ := ε / (2 * (5 : ℝ) ^ (l - j))
    have h5_ge5 : (5 : ℝ) ≤ (5 : ℝ) ^ (l - j) := by
      calc (5 : ℝ) = (5 : ℝ) ^ 1 := (pow_one 5).symm
        _ ≤ (5 : ℝ) ^ (l - j) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hr_pos
    have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (l - j) := by positivity
    have hη_pos : 0 < η := div_pos hε₀ (by positivity)
    have hη_le : η ≤ 1 / 40 := by
      dsimp [η]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (5 : ℝ) ^ (l - j))]
      linarith
    have hdη_pos : 0 < δ * η := mul_pos hδ₀ hη_pos
    have hdη_le : δ * η ≤ 1 / 4 := by nlinarith
    have ih := norm_matInvStage_sub_geom_sum_le hn hε₀ hε₁ hδ₀ hδ₁ A hA hj_pos hjl
    set prev := matInvStage ε δ n l j
    set S_hat := matrVec (realizeReluAt prev.1 prev.2.1 prev.2.2 (vecMat A))
    set S := ∑ k ∈ Finset.range (2 ^ j), A ^ k
    set powNet := matPowTwoNet (δ * η) n j
    set P_hat := matrVec (realizeReluAt powNet
      (inDim_matPowTwoNet _ _ _) (outDim_matPowTwoNet _ _ _) (vecMat A))
    set P := A ^ (2 ^ j)
    set Q_hat := P_hat + (1 : Matrix (Fin n) (Fin n) ℝ)
    set M_hat := matrVec (realizeReluAt (matMulNet (matInvBound ε δ) η n n n)
      (inDim_matMulNet _ _ _ _ _) (outDim_matMulNet _ _ _ _ _)
      (WithLp.toLp 2 (Fin.append (vecMat S_hat).ofLp (vecMat Q_hat).ofLp)))
    have hih : ‖S_hat - S‖ ≤ η := ih
    have hS_norm : ‖S‖ ≤ 1 / δ := opNorm_geom_sum_le_inv_delta hδ₀ A hA (2 ^ j)
    have hP_err : ‖P - P_hat‖ ≤ δ * η :=
      norm_pow_two_sub_matPowTwoNet_le hn hj_pos hδ₀ hdη_pos hdη_le A hA
    have hQ_err : ‖Q_hat - (P + 1)‖ ≤ δ * η := by
      have hsub : Q_hat - (P + 1) = P_hat - P := by simp [Q_hat]
      rw [hsub, norm_sub_rev]
      exact hP_err
    have hP_norm : ‖P‖ ≤ 1 := by
      have hp := opNorm_pow_le_of_opNorm_le A (by linarith : ‖A‖ ≤ 1) (2 ^ j)
      rwa [one_pow] at hp
    have hQ_norm : ‖Q_hat‖ ≤ 3 := by
      have h1 := opNorm_one_le n
      have hPhat_eq : Q_hat = (P_hat - P) + P + 1 := by dsimp only [Q_hat]; abel
      rw [hPhat_eq]
      have hp_rev : ‖P_hat - P‖ ≤ δ * η := by rwa [norm_sub_rev]
      have ha1 := norm_add_le ((P_hat - P) + P) (1 : Matrix (Fin n) (Fin n) ℝ)
      have ha2 := norm_add_le (P_hat - P) P
      linarith
    have hZ_pos : 0 < matInvBound ε δ := by rw [matInvBound_def]; positivity
    have hShat_le_Z : ‖S_hat‖ ≤ matInvBound ε δ := by
      have hShat_eq : S_hat = (S_hat - S) + S := by abel
      have hη_le_eps : η ≤ ε := by
        dsimp [η]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (5 : ℝ) ^ (l - j))]
        nlinarith
      calc ‖S_hat‖
          = ‖(S_hat - S) + S‖ := congrArg norm hShat_eq
        _ ≤ ‖S_hat - S‖ + ‖S‖ := norm_add_le _ _
        _ ≤ η + 1 / δ := add_le_add hih hS_norm
        _ ≤ matInvBound ε δ := by rw [matInvBound_def]; linarith
    have hQhat_le_Z : ‖Q_hat‖ ≤ matInvBound ε δ := by
      rw [matInvBound_def]
      have : 0 < 1 / δ := by positivity
      linarith
    have hmul_err : ‖M_hat - S_hat * Q_hat‖ ≤ η := by
      rw [norm_sub_rev]
      exact norm_matMul_sub_matMulNet_le hn hn hn hZ_pos hη_pos S_hat Q_hat hShat_le_Z hQhat_le_Z
    have hterm1 : ‖S * (Q_hat - (P + 1))‖ ≤ η := by
      calc ‖S * (Q_hat - (P + 1))‖
          ≤ ‖S‖ * ‖Q_hat - (P + 1)‖ := norm_mul_le _ _
        _ ≤ (1 / δ) * (δ * η) :=
            mul_le_mul hS_norm hQ_err (norm_nonneg _) (by positivity)
        _ = η := by
            have hδne : δ ≠ 0 := ne_of_gt hδ₀
            field_simp
    have hterm2 : ‖(S_hat - S) * Q_hat‖ ≤ 3 * η := by
      calc ‖(S_hat - S) * Q_hat‖
          ≤ ‖S_hat - S‖ * ‖Q_hat‖ := norm_mul_le _ _
        _ ≤ η * 3 := mul_le_mul hih hQ_norm (norm_nonneg _) (le_of_lt hη_pos)
        _ = 3 * η := by ring
    have hstage_eq := matrVec_matInvStage_succ ε δ n l m A
    have hgeom_next : ∑ k ∈ Finset.range (2 ^ (m + 2)), A ^ k = S * (P + 1) :=
      geom_sum_two_pow_succ A j
    have hdecomp : M_hat - S * (P + 1) =
        (M_hat - S_hat * Q_hat) + ((S_hat - S) * Q_hat + S * (Q_hat - (P + 1))) := by
      simp [sub_mul, mul_sub]
    have h5_split : (5 : ℝ) ^ (l - j) = (5 : ℝ) ^ (l - (m + 2)) * 5 := by
      conv_lhs => rw [show l - j = (l - (m + 2)) + 1 by omega, pow_succ]
    have h5η : 5 * η = ε / (2 * (5 : ℝ) ^ (l - (m + 2))) := by
      dsimp [η]
      rw [h5_split]
      have hne : (5 : ℝ) ^ (l - (m + 2)) ≠ 0 := by positivity
      field_simp
    rw [hstage_eq, hgeom_next]
    change ‖M_hat - S * (P + 1)‖ ≤ _
    rw [hdecomp]
    have htri1 := norm_add_le (M_hat - S_hat * Q_hat)
      ((S_hat - S) * Q_hat + S * (Q_hat - (P + 1)))
    have htri2 := norm_add_le ((S_hat - S) * Q_hat) (S * (Q_hat - (P + 1)))
    linarith

/-- Spectral-norm approximation bound for `matInvNet ε δ n`: for $n \ge 1$,
$\varepsilon \in (0, 1/4]$, $\delta \in (0, 1)$, and every $A \in \mathbb{R}^{n \times n}$ with
$\|A\|_2 \le 1 - \delta$, the matricized ReLU realization approximates $(I_n - A)^{-1}$ within
$\varepsilon$. -/
theorem norm_one_sub_inv_sub_matInvNet_le {ε δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) :
    ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ -
      matrVec (realizeReluAt (matInvNet ε δ n)
        (inDim_matInvNet ε δ n) (outDim_matInvNet ε δ n) (vecMat A))‖ ≤ ε := by
  let l := invIterLevel ε δ
  have hl_pos : 1 ≤ l := one_le_invIterLevel hε₀ (by linarith) hδ₀ hδ₁
  have htrunc := norm_one_sub_inv_sub_geom_sum_le hε₀ (by linarith) hδ₀ hδ₁ A hA
  have hnet := norm_matInvStage_sub_geom_sum_le (l := l) hn hε₀ hε₁ hδ₀ hδ₁ A hA hl_pos le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hnet
  set S := ∑ k ∈ Finset.range (2 ^ l), A ^ k
  set R_mat := matrVec (realizeReluAt (matInvNet ε δ n)
    (inDim_matInvNet ε δ n) (outDim_matInvNet ε δ n) (vecMat A))
  have hnet' : ‖S - R_mat‖ ≤ ε / 2 := by
    rw [norm_sub_rev]
    exact hnet
  calc ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ - R_mat‖
      = ‖(((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ - S) + (S - R_mat)‖ := by abel_nf
    _ ≤ ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ - S‖ + ‖S - R_mat‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add htrunc hnet'
    _ = ε := add_halves ε

/-! ### Depth and $\ell_0$ Parameter Complexity of `matInvNet` -/

private lemma invStep_log_bounds {ε δ : ℝ} {n l j : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) (hjl : j < l)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let η := ε / (2 * (5 : ℝ) ^ (l - j))
    let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
    (0 < η ∧ η ≤ 1 / 2) ∧
    (0 < δ * η ∧ δ * η ≤ 1 / 4) ∧
    3 ≤ Λ ∧
    (Real.logb 2 (1 / η) + Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (matInvBound ε δ)) ≤ 3 * Λ) ∧
    (Real.logb 2 (1 / (δ * η)) + Real.logb 2 (n : ℝ) + (j : ℝ) ≤ 3 * Λ) := by
  let r := l - j
  have hr_pos : 1 ≤ r := by omega
  let η : ℝ := ε / (2 * (5 : ℝ) ^ r)
  let Λ : ℝ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
  have hb : (1 : ℝ) < 2 := by norm_num
  have hb0 : (0 : ℝ) < 2 := by norm_num
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one hb
  have hlog2_8 : Real.logb 2 8 = 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.logb_pow, hlog2_2]
    norm_num
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
  have h5_ge5 : (5 : ℝ) ≤ (5 : ℝ) ^ r := by
    calc (5 : ℝ) = (5 : ℝ) ^ 1 := (pow_one 5).symm
      _ ≤ (5 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hr_pos
  have hη_pos : 0 < η := div_pos hε₀ (by positivity)
  have hη_40 : η ≤ 1 / 40 := by
    dsimp [η]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (5 : ℝ) ^ r)]
    linarith
  have hη_half : η ≤ 1 / 2 := by linarith
  have hdη_pos : 0 < δ * η := mul_pos hδ₀ hη_pos
  have hdη_quarter : δ * η ≤ 1 / 4 := by nlinarith
  have hlog_eps_2 : 2 ≤ Real.logb 2 (1 / ε) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hlog4 : Real.logb 2 4 = 2 := by rw [h4, Real.logb_pow, hlog2_2]; norm_num
    have h4_le : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
    calc (2 : ℝ) = Real.logb 2 4 := hlog4.symm
      _ ≤ Real.logb 2 (1 / ε) := Real.logb_le_logb_of_le hb (by norm_num) h4_le
  have h1d_one : 1 ≤ 1 / δ := one_le_one_div hδ₀ (le_of_lt hδ₁)
  have hlog_del_nn : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg hb h1d_one
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg hb hn_one
  have hl_one : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hΛ_3 : 3 ≤ Λ := by dsimp [Λ]; linarith
  have hlog_eta : Real.logb 2 (1 / η) ≤ Real.logb 2 (1 / ε) + 3 * (r : ℝ) + 1 := by
    have h58 : (5 : ℝ) ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have hinv_eta : 1 / η ≤ (1 / ε) * (2 * (8 : ℝ) ^ r) := by
      have heq : 1 / η = (1 / ε) * (2 * (5 : ℝ) ^ r) := by dsimp [η]; field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hlog_rhs : Real.logb 2 ((1 / ε) * (2 * (8 : ℝ) ^ r)) =
        Real.logb 2 (1 / ε) + 3 * (r : ℝ) + 1 := by
      rw [Real.logb_mul (ne_of_gt (div_pos zero_lt_one hε₀)) (by positivity),
        Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hlog2_2, hlog2_8]
      ring
    exact (Real.logb_le_logb_of_le hb (div_pos zero_lt_one hη_pos) hinv_eta).trans
      (le_of_eq hlog_rhs)
  have hlog_dim : Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) =
      2 * Real.logb 2 (n : ℝ) := by
    have hsq : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_mul, ← sq, Real.sqrt_sq (le_of_lt hn_pos)]
    rw [hsq, ← sq, Real.logb_pow, Nat.cast_ofNat]
  have hlog_Z : Real.logb 2 (max 1 (matInvBound ε δ)) ≤ 3 + Real.logb 2 (1 / δ) := by
    have hZ_ge1 : 1 ≤ matInvBound ε δ := by rw [matInvBound_def]; linarith
    have hZ_pos : 0 < matInvBound ε δ := lt_of_lt_of_le zero_lt_one hZ_ge1
    have hZ_le : matInvBound ε δ ≤ 8 * (1 / δ) := by rw [matInvBound_def]; linarith
    rw [max_eq_right hZ_ge1]
    have hlog8d : Real.logb 2 (8 * (1 / δ)) = 3 + Real.logb 2 (1 / δ) := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt (div_pos zero_lt_one hδ₀)), hlog2_8]
    exact (Real.logb_le_logb_of_le hb hZ_pos hZ_le).trans (le_of_eq hlog8d)
  have hr_add_j : (r : ℝ) + (j : ℝ) = (l : ℝ) := by exact_mod_cast Nat.sub_add_cancel (le_of_lt hjl)
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlog_deta : Real.logb 2 (1 / (δ * η)) = Real.logb 2 (1 / δ) + Real.logb 2 (1 / η) := by
    have hdiv : 1 / (δ * η) = (1 / δ) * (1 / η) := by field_simp
    rw [hdiv, Real.logb_mul (ne_of_gt (div_pos zero_lt_one hδ₀))
      (ne_of_gt (div_pos zero_lt_one hη_pos))]
  dsimp only [η, r] at hlog_eta hlog_deta hr_add_j hr_nn
  refine ⟨⟨hη_pos, hη_half⟩, ⟨hdη_pos, hdη_quarter⟩, hΛ_3, ?_, ?_⟩
  · linarith
  · linarith

private lemma one_le_invLogFactor {ε δ : ℝ} {n l : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 ≤ Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h1 : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg hb (one_le_one_div hε₀ (by linarith))
  have h2 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg hb (one_le_one_div hδ₀ (le_of_lt hδ₁))
  have h3 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg hb (by exact_mod_cast hn)
  have h4 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  linarith

private lemma one_add_length_matPowTwoNet_le {ε δ : ℝ} {n l j : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l) (hj : 1 ≤ j) (hjl : j < l)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 + ((matPowTwoNet (δ * (ε / (2 * (5 : ℝ) ^ (l - j)))) n j).length : ℝ) ≤
      (3 * cMult + 3 * cSq) * (j : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)) := by
  let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
  let η := ε / (2 * (5 : ℝ) ^ (l - j))
  obtain ⟨_, ⟨hdη_pos, hdη_q⟩, hΛ_3, _, hL_pow⟩ :=
    invStep_log_bounds hn hl hjl hε₀ hε₁ hδ₀ hδ₁
  have hp0 := length_matPowTwoNet_le hn hj hdη_pos hdη_q
  have hcS := cSq_pos
  have hp1 : ((matPowTwoNet (δ * η) n j).length : ℝ) ≤ 3 * cSq * (j : ℝ) * Λ := by
    calc ((matPowTwoNet (δ * η) n j).length : ℝ)
        ≤ (cSq * (j : ℝ)) *
            (Real.logb 2 (1 / (δ * η)) + Real.logb 2 (n : ℝ) + (j : ℝ)) := hp0
      _ ≤ (cSq * (j : ℝ)) * (3 * Λ) := mul_le_mul_of_nonneg_left hL_pow (by positivity)
      _ = 3 * cSq * (j : ℝ) * Λ := by ring
  have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h3cM : (1 : ℝ) ≤ 3 * cMult := by rw [cMult_def]; norm_num
  have hΛ_3' : 3 ≤ Λ := hΛ_3
  have hjΛ : (1 : ℝ) ≤ (j : ℝ) * Λ := by nlinarith only [hj_one, hΛ_3']
  have h1_le : (1 : ℝ) ≤ 3 * cMult * (j : ℝ) * Λ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (3 * cMult) * ((j : ℝ) * Λ) :=
          mul_le_mul h3cM hjΛ zero_le_one (by linarith only [h3cM])
      _ = 3 * cMult * (j : ℝ) * Λ := by ring
  change 1 + ((matPowTwoNet (δ * η) n j).length : ℝ) ≤ (3 * cMult + 3 * cSq) * (j : ℝ) * Λ
  linarith only [hp1, h1_le]

private lemma length_matInvStage_succ (ε δ : ℝ) (n l m : ℕ) :
    (matInvStage ε δ n l (m + 2)).1.length =
      (matMulNet (matInvBound ε δ) (ε / (2 * (5 : ℝ) ^ (l - (m + 1)))) n n n).length +
        max (matInvStage ε δ n l (m + 1)).1.length
          (1 + (matPowTwoNet (δ * (ε / (2 * (5 : ℝ) ^ (l - (m + 1))))) n (m + 1)).length) := by
  dsimp only [matInvStage]
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN,
    length_sparseConcat, length_parallelNet₂, length_sparseConcat, length_matAddIdNet]
  have h1 := (matMulNet (matInvBound ε δ) (ε / (2 * (5 : ℝ) ^ (l - (m + 1)))) n n n).one_le_length
  omega

private lemma length_matInvStage_le {ε δ : ℝ} {n l : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ {i : ℕ}, 1 ≤ i → i ≤ l →
      ((matInvStage ε δ n l i).1.length : ℝ) ≤
        (3 * cMult + 3 * cSq) * (i : ℝ) *
          (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ))
  | 0, hi, _ => by omega
  | 1, _, _ => by
    have hΛ_1 := one_le_invLogFactor hn hl hε₀ hε₁ hδ₀ hδ₁
    have hc : 1 ≤ 3 * cMult + 3 * cSq := by rw [cSq_def, cMult_def]; norm_num
    dsimp only [matInvStage]
    rw [length_matAddIdNet, Nat.cast_one]
    nlinarith only [hΛ_1, hc]
  | m + 2, _, hil => by
    let j := m + 1
    let c₀ : ℝ := 3 * cMult + 3 * cSq
    let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
    have hj_pos : 1 ≤ j := Nat.succ_pos m
    have hj_lt : j < l := by omega
    obtain ⟨⟨hη_pos, hη_half⟩, _, hΛ_3, hL_mul, _⟩ :=
      invStep_log_bounds hn hl hj_lt hε₀ hε₁ hδ₀ hδ₁
    let η := ε / (2 * (5 : ℝ) ^ (l - j))
    have hZ_pos : 0 < matInvBound ε δ := by rw [matInvBound_def]; positivity
    have hmul_len := length_matMulNet_le hn hn hn hZ_pos hη_pos hη_half
    have ih := length_matInvStage_le hn hl hε₀ hε₁ hδ₀ hδ₁ hj_pos (le_of_lt hj_lt)
    have hcM := cMult_pos
    have hcS := cSq_pos
    have hmul_bound : ((matMulNet (matInvBound ε δ) η n n n).length : ℝ) ≤ 3 * cMult * Λ := by
      calc ((matMulNet (matInvBound ε δ) η n n n).length : ℝ)
          ≤ cMult * (Real.logb 2 (1 / η) +
              Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) +
              Real.logb 2 (max 1 (matInvBound ε δ))) := hmul_len
        _ ≤ cMult * (3 * Λ) := mul_le_mul_of_nonneg_left hL_mul (le_of_lt hcM)
        _ = 3 * cMult * Λ := by ring
    have hpow_bound : 1 + ((matPowTwoNet (δ * η) n j).length : ℝ) ≤ c₀ * (j : ℝ) * Λ :=
      one_add_length_matPowTwoNet_le hn hl hj_pos hj_lt hε₀ hε₁ hδ₀ hδ₁
    have hmax_le : ((max (matInvStage ε δ n l j).1.length
        (1 + (matPowTwoNet (δ * η) n j).length) : ℕ) : ℝ) ≤ c₀ * (j : ℝ) * Λ := by
      rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
      exact max_le ih hpow_bound
    have hstep := length_matInvStage_succ ε δ n l m
    rw [hstep, Nat.cast_add]
    have hj_succ : ((m + 2 : ℕ) : ℝ) = (j : ℝ) + 1 := by dsimp [j]; push_cast; ring
    rw [hj_succ]
    change ((matMulNet (matInvBound ε δ) η n n n).length : ℝ) +
      ((max (matInvStage ε δ n l j).1.length
        (1 + (matPowTwoNet (δ * η) n j).length) : ℕ) : ℝ) ≤
      (3 * cMult + 3 * cSq) * ((j : ℝ) + 1) * Λ
    dsimp only [c₀] at hmax_le
    nlinarith only [hmul_bound, hmax_le, hcS, hΛ_3]

private lemma nnzCount_matInvStage_succ_le (ε δ : ℝ) (n l m : ℕ) :
    nnzCount (matInvStage ε δ n l (m + 2)).1 ≤
      2 * nnzCount (matInvStage ε δ n l (m + 1)).1 +
        2 * nnzCount (matMulNet (matInvBound ε δ) (ε / (2 * (5 : ℝ) ^ (l - (m + 1)))) n n n) +
        4 * (n * n + n) +
        4 * nnzCount (matPowTwoNet (δ * (ε / (2 * (5 : ℝ) ^ (l - (m + 1))))) n (m + 1)) +
        8 * (n * n) * max (matInvStage ε δ n l (m + 1)).1.length
          (1 + (matPowTwoNet (δ * (ε / (2 * (5 : ℝ) ^ (l - (m + 1))))) n (m + 1)).length) := by
  let prev := matInvStage ε δ n l (m + 1)
  let η := ε / (2 * (5 : ℝ) ^ (l - (m + 1)))
  let powNet := matPowTwoNet (δ * η) n (m + 1)
  let powBranch := sparseConcat (matAddIdNet n) powNet
    ((inDim_matAddIdNet n).trans (outDim_matPowTwoNet _ _ _).symm)
  let par := parallelNet₂ prev.1 powBranch
  let mul := matMulNet (matInvBound ε δ) η n n n
  have hpowB_out : powBranch.outDim = n * n :=
    (outDim_sparseConcat _ _ _).trans (outDim_matAddIdNet n)
  have hpowB_in : powBranch.inDim = n * n :=
    (inDim_sparseConcat _ _ _).trans (inDim_matPowTwoNet _ _ _)
  have hhmul : mul.inDim = par.outDim :=
    (inDim_matMulNet _ _ _ _ _).trans
      ((outDim_parallelNet₂ prev.1 powBranch).trans
        (congrArg₂ (· + ·) prev.2.2 hpowB_out)).symm
  let cat := sparseConcat mul par hhmul
  have hcat_in : cat.inDim = (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n))).outDim :=
    ((inDim_sparseConcat mul par hhmul).trans
      ((inDim_parallelNet₂ prev.1 powBranch).trans
        (congrArg₂ (· + ·) prev.2.1 hpowB_in))).trans
      (NeuralNetwork.ANN.outDim_matrixANN (dup₂Matrix (n * n))).symm
  have hdup := nnzCount_comp_rowSparse_le cat (isRowAtMostOneNonzero_dup₂Matrix (n * n)) hcat_in
  have hcat := nnzCount_sparseConcat_parallelNet₂_le mul prev.1 powBranch hhmul
  have hpowB := nnzCount_sparseConcat_le (matAddIdNet n) powNet
    ((inDim_matAddIdNet n).trans (outDim_matPowTwoNet _ _ _).symm)
  rw [nnzCount_matAddIdNet] at hpowB
  have hout_prev : prev.1.outDim = n * n := prev.2.2
  have hlen_powB : powBranch.length = 1 + powNet.length :=
    (length_sparseConcat _ _ _).trans (congrArg (· + powNet.length) (length_matAddIdNet n))
  rw [hout_prev, hpowB_out, hlen_powB] at hcat
  change nnzCount (cat.comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n))) hcat_in) ≤ _
  linarith only [hdup, hcat, hpowB]

private lemma nnzCount_matInvStage_le {ε δ : ℝ} {n l : ℕ}
    (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ {i : ℕ}, 1 ≤ i → i ≤ l →
      (nnzCount (matInvStage ε δ n l i).1 : ℝ) ≤
        (2 : ℝ) ^ i * (n : ℝ) ^ 2 +
          (6 * cMult + 8) * ((2 : ℝ) ^ i - 1) * (n : ℝ) ^ 3 *
            (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)) +
          (12 * cSq + 8 * (3 * cMult + 3 * cSq)) * ((2 : ℝ) ^ i - (i : ℝ) - 1) * (n : ℝ) ^ 3 *
            (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ))
  | 0, hi, _ => by omega
  | 1, _, _ => by
    let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
    have hΛ_1 : 1 ≤ Λ := one_le_invLogFactor hn hl hε₀ hε₁ hδ₀ hδ₁
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hK₁_nn : 0 ≤ 6 * cMult + 8 := by rw [cMult_def]; norm_num
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_one]
    have hterm_nn : 0 ≤ (6 * cMult + 8) * (n : ℝ) ^ 3 * Λ := by positivity
    dsimp only [matInvStage]
    rw [nnzCount_matAddIdNet]
    have hlhs : ((n * n + n : ℕ) : ℝ) = (n : ℝ) ^ 2 + (n : ℝ) := by push_cast; ring
    rw [hlhs, pow_one, Nat.cast_one]
    change (n : ℝ) ^ 2 + (n : ℝ) ≤
      2 * (n : ℝ) ^ 2 + (6 * cMult + 8) * (2 - 1) * (n : ℝ) ^ 3 * Λ +
        (12 * cSq + 8 * (3 * cMult + 3 * cSq)) * (2 - 1 - 1) * (n : ℝ) ^ 3 * Λ
    linarith only [hn_le_sq, hterm_nn]
  | m + 2, _, hil => by
    let j := m + 1
    let c₀ := 3 * cMult + 3 * cSq
    let K₁ := 6 * cMult + 8
    let K₂ := 12 * cSq + 8 * c₀
    let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
    have hj_pos : 1 ≤ j := Nat.succ_pos m
    have hj_lt : j < l := by omega
    obtain ⟨⟨hη_pos, hη_half⟩, ⟨hdη_pos, hdη_q⟩, hΛ_3, hL_mul, hL_pow⟩ :=
      invStep_log_bounds hn hl hj_lt hε₀ hε₁ hδ₀ hδ₁
    let η := ε / (2 * (5 : ℝ) ^ (l - j))
    have hZ_pos : 0 < matInvBound ε δ := by rw [matInvBound_def]; positivity
    have ih := nnzCount_matInvStage_le hn hl hε₀ hε₁ hδ₀ hδ₁ hj_pos (le_of_lt hj_lt)
    have hstep_cast := (Nat.cast_le (α := ℝ)).mpr (nnzCount_matInvStage_succ_le ε δ n l m)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hstep_cast
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_one]
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_one]
    have hmul_nnz := nnzCount_matMulNet_le hn hn hn hZ_pos hη_pos hη_half
    have hn3_cast : ((n * n * n : ℕ) : ℝ) = (n : ℝ) ^ 3 := by push_cast; ring
    rw [hn3_cast] at hmul_nnz
    have hcM := cMult_pos
    have hcS := cSq_pos
    have hmul_term : 2 * (nnzCount (matMulNet (matInvBound ε δ) η n n n) : ℝ) ≤
        6 * cMult * (n : ℝ) ^ 3 * Λ := by
      have h1 : (nnzCount (matMulNet (matInvBound ε δ) η n n n) : ℝ) ≤
          (cMult * (n : ℝ) ^ 3) * (3 * Λ) :=
        hmul_nnz.trans (mul_le_mul_of_nonneg_left hL_mul (by positivity))
      linarith only [h1]
    have hid_term : 4 * ((n : ℝ) * (n : ℝ) + (n : ℝ)) ≤ 8 * (n : ℝ) ^ 3 * Λ := by
      nlinarith only [hn_one, hn2_le_n3, hn_le_n2, hΛ_3]
    have hpow_nnz := nnzCount_matPowTwoNet_le hn hj_pos hdη_pos hdη_q
    have hpow_term : 4 * (nnzCount (matPowTwoNet (δ * η) n j) : ℝ) ≤
        12 * cSq * (j : ℝ) * (n : ℝ) ^ 3 * Λ := by
      have h1 : (nnzCount (matPowTwoNet (δ * η) n j) : ℝ) ≤
          (cSq * (j : ℝ) * (n : ℝ) ^ 3) * (3 * Λ) :=
        hpow_nnz.trans (mul_le_mul_of_nonneg_left hL_pow (by positivity))
      linarith only [h1]
    have hlen_prev := length_matInvStage_le hn hl hε₀ hε₁ hδ₀ hδ₁ hj_pos (le_of_lt hj_lt)
    have hlen_pow : 1 + ((matPowTwoNet (δ * η) n j).length : ℝ) ≤ c₀ * (j : ℝ) * Λ :=
      one_add_length_matPowTwoNet_le hn hl hj_pos hj_lt hε₀ hε₁ hδ₀ hδ₁
    have hmax_len : ((max (matInvStage ε δ n l j).1.length
        (1 + (matPowTwoNet (δ * η) n j).length) : ℕ) : ℝ) ≤ c₀ * (j : ℝ) * Λ := by
      rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
      exact max_le hlen_prev hlen_pow
    have hpar_term : 8 * ((n : ℝ) * (n : ℝ)) *
        ((max (matInvStage ε δ n l j).1.length
          (1 + (matPowTwoNet (δ * η) n j).length) : ℕ) : ℝ) ≤
        8 * c₀ * (j : ℝ) * (n : ℝ) ^ 3 * Λ := by
      have hc0_nn : 0 ≤ c₀ * (j : ℝ) * Λ := by
        have hc0_pos : 0 < c₀ := by positivity
        positivity
      calc 8 * ((n : ℝ) * (n : ℝ)) *
            ((max (matInvStage ε δ n l j).1.length
              (1 + (matPowTwoNet (δ * η) n j).length) : ℕ) : ℝ)
          ≤ 8 * ((n : ℝ) * (n : ℝ)) * (c₀ * (j : ℝ) * Λ) :=
            mul_le_mul_of_nonneg_left hmax_len (by positivity)
        _ ≤ 8 * (n : ℝ) ^ 3 * (c₀ * (j : ℝ) * Λ) := by nlinarith only [hn2_le_n3, hc0_nn]
        _ = 8 * c₀ * (j : ℝ) * (n : ℝ) ^ 3 * Λ := by ring
    have hpow2_succ : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ j := by
      change (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j
      rw [pow_succ]; ring
    have hj_succ : ((m + 2 : ℕ) : ℝ) = (j : ℝ) + 1 := by dsimp [j]; push_cast; ring
    have hcomb : 2 * ((2 : ℝ) ^ j * (n : ℝ) ^ 2 +
          K₁ * ((2 : ℝ) ^ j - 1) * (n : ℝ) ^ 3 * Λ +
          K₂ * ((2 : ℝ) ^ j - (j : ℝ) - 1) * (n : ℝ) ^ 3 * Λ) +
        K₁ * (n : ℝ) ^ 3 * Λ + K₂ * (j : ℝ) * (n : ℝ) ^ 3 * Λ =
        (2 : ℝ) ^ (m + 2) * (n : ℝ) ^ 2 +
          K₁ * ((2 : ℝ) ^ (m + 2) - 1) * (n : ℝ) ^ 3 * Λ +
          K₂ * ((2 : ℝ) ^ (m + 2) - ((m + 2 : ℕ) : ℝ) - 1) * (n : ℝ) ^ 3 * Λ := by
      rw [hpow2_succ, hj_succ]
      ring
    change (nnzCount (matInvStage ε δ n l (m + 2)).1 : ℝ) ≤
      (2 : ℝ) ^ (m + 2) * (n : ℝ) ^ 2 +
        K₁ * ((2 : ℝ) ^ (m + 2) - 1) * (n : ℝ) ^ 3 * Λ +
        K₂ * ((2 : ℝ) ^ (m + 2) - ((m + 2 : ℕ) : ℝ) - 1) * (n : ℝ) ^ 3 * Λ
    change (nnzCount (matInvStage ε δ n l j).1 : ℝ) ≤
      (2 : ℝ) ^ j * (n : ℝ) ^ 2 +
        K₁ * ((2 : ℝ) ^ j - 1) * (n : ℝ) ^ 3 * Λ +
        K₂ * ((2 : ℝ) ^ j - (j : ℝ) - 1) * (n : ℝ) ^ 3 * Λ at ih
    dsimp only [K₁, K₂, c₀] at hcomb ih hmul_term hid_term hpow_term hpar_term ⊢
    dsimp only [j, η] at hstep_cast ih hmul_term hpow_term hpar_term
    linarith only [hstep_cast, ih, hmul_term, hid_term, hpow_term, hpar_term, hcomb]

/-- Depth bound for `matInvNet ε δ n`: for $n \ge 1$, $\varepsilon \in (0, 1/4]$, and
$\delta \in (0, 1)$, the network depth is bounded by
$C_{\mathrm{inv}} l (\log_2(1/\varepsilon) + \log_2(1/\delta) + \log_2 n + l)$, where
$l = l(\varepsilon, \delta)$. -/
theorem length_matInvNet_le {ε δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ((matInvNet ε δ n).length : ℝ) ≤
      cInv * (invIterLevel ε δ : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) +
          Real.logb 2 (n : ℝ) + (invIterLevel ε δ : ℝ)) := by
  let l := invIterLevel ε δ
  let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
  have hl_pos : 1 ≤ l := one_le_invIterLevel hε₀ (by linarith) hδ₀ hδ₁
  have hmain := length_matInvStage_le (l := l) hn hl_pos hε₀ hε₁ hδ₀ hδ₁ hl_pos le_rfl
  have hΛ_1 : 1 ≤ Λ := one_le_invLogFactor hn hl_pos hε₀ hε₁ hδ₀ hδ₁
  have hc_le : 3 * cMult + 3 * cSq ≤ cInv := by rw [cSq_def, cMult_def, cInv_def]; norm_num
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  calc ((matInvNet ε δ n).length : ℝ)
      ≤ (3 * cMult + 3 * cSq) * (l : ℝ) * Λ := hmain
    _ ≤ cInv * (l : ℝ) * Λ := by nlinarith [mul_nonneg hl_nn (by linarith : 0 ≤ Λ)]

/-- $\ell_0$ nonzero parameter count bound for `matInvNet ε δ n`: for $n \ge 1$,
$\varepsilon \in (0, 1/4]$, and $\delta \in (0, 1)$, the number of nonzero parameters is at most
$C_{\mathrm{inv}} 2^l n^2 (n + l) (\log_2(1/\varepsilon) + \log_2(1/\delta) + \log_2 n + l)$, where
$l = l(\varepsilon, \delta)$. -/
theorem nnzCount_matInvNet_le {ε δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (nnzCount (matInvNet ε δ n) : ℝ) ≤
      cInv * ((2 : ℝ) ^ invIterLevel ε δ) * ((n : ℝ) ^ 2) *
        ((n : ℝ) + (invIterLevel ε δ : ℝ)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) +
          Real.logb 2 (n : ℝ) + (invIterLevel ε δ : ℝ)) := by
  let l := invIterLevel ε δ
  let c₀ := 3 * cMult + 3 * cSq
  let K₁ := 6 * cMult + 8
  let K₂ := 12 * cSq + 8 * c₀
  let Λ := Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) + Real.logb 2 (n : ℝ) + (l : ℝ)
  have hl_pos : 1 ≤ l := one_le_invIterLevel hε₀ (by linarith) hδ₀ hδ₁
  have hmain := nnzCount_matInvStage_le (l := l) hn hl_pos hε₀ hε₁ hδ₀ hδ₁ hl_pos le_rfl
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΛ_1 : 1 ≤ Λ := one_le_invLogFactor hn hl_pos hε₀ hε₁ hδ₀ hδ₁
  have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h1_term : (2 : ℝ) ^ l * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by
    have hstep1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * Λ := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hstep1 (le_of_lt h2l_pos)
    linarith
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; rw [cMult_def]; norm_num
  have hK₂_pos : 0 < K₂ := by dsimp [K₂, c₀]; rw [cSq_def, cMult_def]; norm_num
  have h2_term : K₁ * ((2 : ℝ) ^ l - 1) * (n : ℝ) ^ 3 * Λ ≤
      K₁ * (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by
    have hsub : (2 : ℝ) ^ l - 1 ≤ (2 : ℝ) ^ l := by linarith
    have hfac : 0 ≤ K₁ * (n : ℝ) ^ 3 * Λ := by positivity
    nlinarith
  have h3_term : K₂ * ((2 : ℝ) ^ l - (l : ℝ) - 1) * (n : ℝ) ^ 3 * Λ ≤
      K₂ * (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by
    have hsub : (2 : ℝ) ^ l - (l : ℝ) - 1 ≤ (2 : ℝ) ^ l := by linarith
    have hfac : 0 ≤ K₂ * (n : ℝ) ^ 3 * Λ := by positivity
    nlinarith
  have hc_le : 1 + K₁ + K₂ ≤ cInv := by
    dsimp [K₁, K₂, c₀]; rw [cSq_def, cMult_def, cInv_def]; norm_num
  have hn3_le : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + (l : ℝ)) := by
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  calc (nnzCount (matInvNet ε δ n) : ℝ)
      ≤ (2 : ℝ) ^ l * (n : ℝ) ^ 2 +
          K₁ * ((2 : ℝ) ^ l - 1) * (n : ℝ) ^ 3 * Λ +
          K₂ * ((2 : ℝ) ^ l - (l : ℝ) - 1) * (n : ℝ) ^ 3 * Λ := hmain
    _ ≤ (1 + K₁ + K₂) * (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by linarith
    _ ≤ cInv * (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by
        have hfac : 0 ≤ (2 : ℝ) ^ l * (n : ℝ) ^ 3 * Λ := by positivity
        nlinarith
    _ ≤ cInv * (2 : ℝ) ^ l * ((n : ℝ) ^ 2 * ((n : ℝ) + (l : ℝ))) * Λ := by
        have hcI := cInv_pos
        have hleft : 0 ≤ cInv * (2 : ℝ) ^ l := by positivity
        have hright : 0 ≤ Λ := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn3_le hleft) hright
    _ = cInv * (2 : ℝ) ^ l * (n : ℝ) ^ 2 * ((n : ℝ) + (l : ℝ)) * Λ := by ring

/-- Existence of a sparse ReLU neural network approximating matrix inversion
$A \mapsto (I_n - A)^{-1}$ on $\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 1 - \delta\}$ within
spectral-norm error $\varepsilon \in (0, 1/4)$ for $\delta \in (0, 1)$ and $n \ge 1$, with input
and output dimensions $n^2$ and depth and $\ell_0$ nonzero parameter count controlled by the
universal constant `cInv`. -/
theorem exists_reluNet_matInv {ε δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n * n) (hout : Φ.outDim = n * n),
      (∀ A : Matrix (Fin n) (Fin n) ℝ, ‖A‖ ≤ 1 - δ →
        ‖((1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ -
          matrVec (realizeReluAt Φ hin hout (vecMat A))‖ ≤ ε) ∧
      (Φ.length : ℝ) ≤ cInv * (invIterLevel ε δ : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) +
          Real.logb 2 (n : ℝ) + (invIterLevel ε δ : ℝ)) ∧
      (nnzCount Φ : ℝ) ≤ cInv * ((2 : ℝ) ^ invIterLevel ε δ) * ((n : ℝ) ^ 2) *
        ((n : ℝ) + (invIterLevel ε δ : ℝ)) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (1 / δ) +
          Real.logb 2 (n : ℝ) + (invIterLevel ε δ : ℝ)) :=
  ⟨matInvNet ε δ n, inDim_matInvNet ε δ n, outDim_matInvNet ε δ n,
    fun A hA ↦ norm_one_sub_inv_sub_matInvNet_le hn hε.1 (le_of_lt hε.2) hδ.1 hδ.2 A hA,
    length_matInvNet_le hn hε.1 (le_of_lt hε.2) hδ.1 hδ.2,
    nnzCount_matInvNet_le hn hε.1 (le_of_lt hε.2) hδ.1 hδ.2⟩

end Papers.arxiv_2404_06834
