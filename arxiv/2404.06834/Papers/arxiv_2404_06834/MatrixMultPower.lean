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

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_06834.NeuralNetParallel

/-!
# Sparse ReLU Matrix Multiplication and Dyadic Matrix Power Networks

This module formalizes Section 4.2's ReLU neural network approximations for rectangular matrix
multiplication $(A, B) \mapsto A B$ and iterated dyadic matrix squaring $A \mapsto A^{2^i}$ in
standard Lean axioms, using column-major vectorization/matricization (`vecMat`, `matrVec`),
spectral ($\ell^2$-operator) matrix norms, and exact $\ell_0$ nonzero parameter counts (`nnzCount`).

## Main declarations

* `Papers.arxiv_2404_06834.errata_lemma5_mult_near_one_disproof`:
  universal disproof showing that for every $C > 0$, there exists $\varepsilon \in (0, 1)$ at
  $m = n = k = 1$, $Z = 1$ for which no neural network $\Phi$ can satisfy
  $L(\Phi) \le C (\log_2(1/\varepsilon) + \log_2(n\sqrt{mk}) + \log_2(\max\{1, Z\}))$.
* `Papers.arxiv_2404_06834.cMult`, `Papers.arxiv_2404_06834.cMult_pos`,
  `Papers.arxiv_2404_06834.matMulTripleEquiv`, `Papers.arxiv_2404_06834.matMulInMatrix`,
  `Papers.arxiv_2404_06834.matMulOutMatrix`, `Papers.arxiv_2404_06834.matMulLevel`,
  `Papers.arxiv_2404_06834.matMulNet`, `Papers.arxiv_2404_06834.inDim_matMulNet`,
  `Papers.arxiv_2404_06834.outDim_matMulNet`,
  `Papers.arxiv_2404_06834.two_le_length_matMulNet`,
  `Papers.arxiv_2404_06834.norm_matMul_sub_matMulNet_le`,
  `Papers.arxiv_2404_06834.length_matMulNet_le_of_lt_one`,
  `Papers.arxiv_2404_06834.nnzCount_matMulNet_le_of_lt_one`,
  `Papers.arxiv_2404_06834.length_matMulNet_le`,
  `Papers.arxiv_2404_06834.nnzCount_matMulNet_le`,
  `Papers.arxiv_2404_06834.exists_reluNet_matMul`:
  explicit ReLU matrix multiplication network $\Phi_{\mathrm{mult}; \varepsilon}^{Z, m, n, k}$
  and universal constant $C_{\mathrm{mult}} > 0$ with spectral-norm approximation error at most
  $\varepsilon$, shifted complexity bounds on $\varepsilon \in (0, 1)$, and unshifted complexity
  bounds on $\varepsilon \in (0, 1/2]$.
* `Papers.arxiv_2404_06834.cSq`, `Papers.arxiv_2404_06834.cSq_pos`,
  `Papers.arxiv_2404_06834.matSqStep`, `Papers.arxiv_2404_06834.matSqIterAux`,
  `Papers.arxiv_2404_06834.matPowTwoNet`, `Papers.arxiv_2404_06834.inDim_matPowTwoNet`,
  `Papers.arxiv_2404_06834.outDim_matPowTwoNet`,
  `Papers.arxiv_2404_06834.two_le_length_matPowTwoNet`,
  `Papers.arxiv_2404_06834.norm_pow_two_sub_matPowTwoNet_le_of_norm_le_one`,
  `Papers.arxiv_2404_06834.norm_pow_two_sub_matPowTwoNet_le`,
  `Papers.arxiv_2404_06834.length_matPowTwoNet_le`,
  `Papers.arxiv_2404_06834.nnzCount_matPowTwoNet_le`,
  `Papers.arxiv_2404_06834.exists_reluNet_matPowTwo`:
  explicit dyadic matrix power ReLU network $\Phi_{2^i; \varepsilon}^{1-\delta, n}$ and universal
  constant $C_{\mathrm{sq}} > 0$ approximating $A \mapsto A^{2^i}$ via $i$-fold `sparseConcat`
  squaring without $2^i$ parameter blowup.

## Source correspondence

* Section 4.2, Lemma 5 (`mult_mnk`): `cMult`, `matMulNet`, `norm_matMul_sub_matMulNet_le`,
  `length_matMulNet_le_of_lt_one`, `nnzCount_matMulNet_le_of_lt_one`, `length_matMulNet_le`,
  `nnzCount_matMulNet_le`, `exists_reluNet_matMul`.
* Section 4.2, Lemma 6 (`power`): `cSq`, `matPowTwoNet`,
  `norm_pow_two_sub_matPowTwoNet_le_of_norm_le_one`, `norm_pow_two_sub_matPowTwoNet_le`,
  `length_matPowTwoNet_le`, `nnzCount_matPowTwoNet_le`, `exists_reluNet_matPowTwo`.

## Formalization Notes

* Lemma 5 (`mult_mnk`, `arXiv:2404.06834`) relaxes $\varepsilon \in (0, 1/2)$ from Kutyniok et
  al. (2022, Proposition 3.7) to $\varepsilon \in (0, 1)$ without adding $+ 1$ inside the
  logarithmic factor. At $m = n = k = 1$ and $Z = 1$, the unshifted bound equals
  $C_{\mathrm{mult}} \log_2(1/\varepsilon) \to 0$ as $\varepsilon \to 1^-$, contradicting
  $L(\Phi) \ge 1$ (`errata_lemma5_mult_near_one_disproof`). Both the $+ 1$-shifted estimate on
  $\varepsilon \in (0, 1)$ and the unshifted estimate on $\varepsilon \in (0, 1/2]$ are proved.
* Lemma 6 (`power`, `arXiv:2404.06834`) lists an unused parameter $Z > 0$ in its preamble; this
  vestigial binder is omitted from `matPowTwoNet` and `exists_reluNet_matPowTwo`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_06834

/-! ### Source-Errata Disproof for Unshifted Matrix Multiplication Depth Near $\varepsilon = 1$ -/

/-- For every candidate constant $C > 0$, there exists $\varepsilon \in (0, 1)$ such that at
$m = n = k = 1$ and $Z = 1$, no neural network $\Phi$ satisfies the unshifted depth inequality
$L(\Phi) \le C (\log_2(1/\varepsilon) + \log_2(1 \cdot \sqrt{1 \cdot 1}) + \log_2(\max\{1, 1\}))$,
because the right-hand side equals $1/2$ while every neural network has depth $L(\Phi) \ge 1$. -/
theorem errata_lemma5_mult_near_one_disproof (C : ℝ) (hC : 0 < C) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ Φ : NeuralNetwork.ANN,
      ¬ ((Φ.length : ℝ) ≤ C * (Real.logb 2 (1 / ε) +
        Real.logb 2 ((1 : ℝ) * Real.sqrt (1 * 1)) + Real.logb 2 (max 1 1))) := by
  have h2C : 0 < 2 * C := by positivity
  let e : ℝ := 1 / (2 * C)
  have he_pos : 0 < e := div_pos zero_lt_one h2C
  let r : ℝ := (2 : ℝ) ^ e
  have hr_gt_one : 1 < r := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) he_pos
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  refine ⟨r⁻¹, ⟨inv_pos.mpr hr_pos, inv_lt_one_of_one_lt₀ hr_gt_one⟩, fun Φ hle ↦ ?_⟩
  have hdiv : 1 / r⁻¹ = r := by rw [one_div, inv_inv]
  have hlog_eps : Real.logb 2 (1 / r⁻¹) = e := by
    rw [hdiv]
    exact Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hlog_dim : Real.logb 2 ((1 : ℝ) * Real.sqrt (1 * 1)) = 0 := by simp
  have hlog_Z : Real.logb 2 (max (1 : ℝ) 1) = 0 := by simp
  have hrhs : C * (Real.logb 2 (1 / r⁻¹) +
      Real.logb 2 ((1 : ℝ) * Real.sqrt (1 * 1)) + Real.logb 2 (max 1 1)) = 1 / 2 := by
    rw [hlog_eps, hlog_dim, hlog_Z, add_zero, add_zero]
    dsimp [e]
    have hCne : C ≠ 0 := ne_of_gt hC
    field_simp
  have hlen : (1 : ℝ) ≤ (Φ.length : ℝ) := by exact_mod_cast Φ.one_le_length
  linarith

/-! ### Explicit ReLU Matrix Multiplication Network (`matMulNet`) -/

/-- Universal constant $C_{\mathrm{mult}} > 0$ governing the depth and $\ell_0$ parameter
complexity of the ReLU matrix multiplication network `matMulNet`. -/
def cMult : ℝ := 440

lemma cMult_def : cMult = 440 := rfl

/-- Strict positivity of the universal matrix multiplication constant `cMult`. -/
theorem cMult_pos : 0 < cMult := by norm_num [cMult]

/-- Bijection between triple matrix-multiplication indices $((r, s), c)$ and `Fin (m * n * k)`. -/
def matMulTripleEquiv (m n k : ℕ) : (Fin m × Fin n) × Fin k ≃ Fin (m * n * k) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin k))).trans finProdFinEquiv

/-- Row-sparse zero-one routing matrix extracting all $(A_{r, s}, B_{s, c})$ entry pairs from
$(\mathrm{vec}(A), \mathrm{vec}(B)) \in \mathbb{R}^{m n + n k}$. -/
def matMulInMatrix (m n k : ℕ) : Matrix (Fin ((m * n * k) * 2)) (Fin (m * n + n * k)) ℝ :=
  Matrix.of fun idx j ↦
    let tb := finProdFinEquiv.symm idx
    let rsc := (matMulTripleEquiv m n k).symm tb.1
    let col :=
      if tb.2 = (0 : Fin 2) then
        Fin.castAdd (n * k) (colMajorEquiv m n (rsc.1.2, rsc.1.1))
      else
        Fin.natAdd (m * n) (colMajorEquiv n k (rsc.2, rsc.1.2))
    if j = col then (1 : ℝ) else 0

/-- Column-sparse zero-one summation matrix routing each $(r, s, c)$ scalar product into the
column-major output coordinate $(c, r)$ of $A B \in \mathbb{R}^{m \times k}$. -/
def matMulOutMatrix (m n k : ℕ) : Matrix (Fin (m * k)) (Fin ((m * n * k) * 1)) ℝ :=
  Matrix.of fun i idx ↦
    let rsc := (matMulTripleEquiv m n k).symm (finProdFinEquiv.symm idx).1
    if i = colMajorEquiv m k (rsc.2, rsc.1.1) then (1 : ℝ) else 0

/-- Yarotsky refinement level $q$ chosen for scalar multiplications inside `matMulNet`. -/
noncomputable def matMulLevel (Z ε : ℝ) (m n k : ℕ) : ℕ :=
  ⌈Real.logb 2 (((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) * (max 1 Z) ^ 2) / ε)⌉₊

lemma matMulLevel_def (Z ε : ℝ) (m n k : ℕ) :
    matMulLevel Z ε m n k =
      ⌈Real.logb 2 (((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) * (max 1 Z) ^ 2) / ε)⌉₊ := rfl

private lemma isRowAtMostOneNonzero_matMulInMatrix (m n k : ℕ) :
    IsRowAtMostOneNonzero (matMulInMatrix m n k) := by
  rw [isRowAtMostOneNonzero_iff]
  intro idx j₁ j₂ h₁ h₂
  simp only [matMulInMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h₁ h₂
  exact h₁.trans h₂.symm

private lemma isColAtMostOneNonzero_matMulOutMatrix (m n k : ℕ) :
    IsColAtMostOneNonzero (matMulOutMatrix m n k) := by
  rw [isColAtMostOneNonzero_iff]
  intro idx i₁ i₂ h₁ h₂
  simp only [matMulOutMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h₁ h₂
  exact h₁.trans h₂.symm

private lemma sum_const_two (P : ℕ) : (∑ _i : Fin P, (2 : ℕ)) = P * 2 := by
  simp

private lemma sum_const_one_mul (P : ℕ) : (∑ _i : Fin P, (1 : ℕ)) = P * 1 := by
  simp

/-- Explicit ReLU neural network $\Phi_{\mathrm{mult}; \varepsilon}^{Z, m, n, k}$ approximating
rectangular matrix multiplication $(A, B) \mapsto A B$ for $A \in \mathbb{R}^{m \times n}$ and
$B \in \mathbb{R}^{n \times k}$ by routing input entries through $m n k$ parallel scalar
multiplication subnetworks `NeuralNetwork.ANN.mulRelu` and summing inner-dimension products into
column-major output coordinates. -/
noncomputable def matMulNet (Z ε : ℝ) (m n k : ℕ) : NeuralNetwork.ANN :=
  let P := m * n * k
  let q := matMulLevel Z ε m n k
  let M := max 1 Z
  let par := parallelNet (fun _ : Fin P ↦ NeuralNetwork.ANN.mulRelu M q)
  let step1 := par.comp (NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k))
    (by exact (inDim_parallelNet _).trans (sum_const_two P))
  (NeuralNetwork.ANN.matrixANN (matMulOutMatrix m n k)).comp step1
    (by exact ((outDim_parallelNet _).trans (sum_const_one_mul P)).symm)

/-- Input dimension of `matMulNet Z ε m n k` is `m * n + n * k`. -/
@[simp, grind =]
theorem inDim_matMulNet (Z ε : ℝ) (m n k : ℕ) :
    (matMulNet Z ε m n k).inDim = m * n + n * k := rfl

/-- Output dimension of `matMulNet Z ε m n k` is `m * k`. -/
@[simp, grind =]
theorem outDim_matMulNet (Z ε : ℝ) (m n k : ℕ) :
    (matMulNet Z ε m n k).outDim = m * k := rfl

private lemma length_matMulNet_eq (Z ε : ℝ) {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (matMulNet Z ε m n k).length = matMulLevel Z ε m n k + 2 := by
  have hP : 1 ≤ m * n * k := Nat.mul_pos (Nat.mul_pos hm hn) hk
  let P := m * n * k
  let q := matMulLevel Z ε m n k
  let M := max 1 Z
  let branch : Fin P → NeuralNetwork.ANN := fun _ ↦ NeuralNetwork.ANN.mulRelu M q
  have hmax : maxNetLength branch = q + 2 := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ ↦ le_of_eq (NeuralNetwork.ANN.length_mulRelu M q)
    · have h0 := le_maxNetLength branch ⟨0, hP⟩
      rwa [NeuralNetwork.ANN.length_mulRelu] at h0
  have hpar_len : (parallelNet branch).length = q + 2 := by
    rw [length_parallelNet hP branch, hmax]
  dsimp [matMulNet]
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_comp,
    NeuralNetwork.ANN.length_matrixANN, NeuralNetwork.ANN.length_matrixANN, hpar_len]
  omega

/-- For positive matrix dimensions $m, n, k \ge 1$, `matMulNet Z ε m n k` has depth at least $2$. -/
theorem two_le_length_matMulNet (Z ε : ℝ) {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 ≤ (matMulNet Z ε m n k).length := by
  rw [length_matMulNet_eq Z ε hm hn hk]
  omega

private lemma nnzCount_mulRelu_le (B : ℝ) (q : ℕ) :
    nnzCount (NeuralNetwork.ANN.mulRelu B q) ≤ 110 * q + 41 := by
  have hh : 1 ≤ (NeuralNetwork.ANN.mulRelu B q).hiddenLength := by
    rw [NeuralNetwork.ANN.hiddenLength_def, NeuralNetwork.ANN.length_mulRelu]
    omega
  have hw : (NeuralNetwork.ANN.mulRelu B q).maxHiddenWidth ≤ 10 :=
    NeuralNetwork.ANN.maxHiddenWidth_mulRelu_le B q
  have hp := (NeuralNetwork.ANN.mulRelu B q).paramCount_le_of_maxHiddenWidth
    (NeuralNetwork.ANN.outDim_mulRelu B q) hh
  rw [NeuralNetwork.ANN.inDim_mulRelu, NeuralNetwork.ANN.hiddenLength_def,
    NeuralNetwork.ANN.length_mulRelu,
    show q + 2 - 1 - 1 = q by omega] at hp
  have hw2 : (NeuralNetwork.ANN.mulRelu B q).maxHiddenWidth ^ 2 +
      (NeuralNetwork.ANN.mulRelu B q).maxHiddenWidth ≤ 110 := by nlinarith
  have hmul : ((NeuralNetwork.ANN.mulRelu B q).maxHiddenWidth ^ 2 +
      (NeuralNetwork.ANN.mulRelu B q).maxHiddenWidth) * q ≤ 110 * q :=
    Nat.mul_le_mul_right q hw2
  have hpc : (NeuralNetwork.ANN.mulRelu B q).paramCount ≤ 110 * q + 41 := by omega
  exact (nnzCount_le_paramCount _).trans hpc

private lemma nnzCount_matMulNet_le_nat (Z ε : ℝ) {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    nnzCount (matMulNet Z ε m n k) ≤
      (m * n * k) * (110 * matMulLevel Z ε m n k + 41) := by
  have hP : 1 ≤ m * n * k := Nat.mul_pos (Nat.mul_pos hm hn) hk
  let P := m * n * k
  let q := matMulLevel Z ε m n k
  let M := max 1 Z
  let branch : Fin P → NeuralNetwork.ANN := fun _ ↦ NeuralNetwork.ANN.mulRelu M q
  have hcol : IsColAtMostOneNonzero (matMulOutMatrix m n k) :=
    isColAtMostOneNonzero_matMulOutMatrix m n k
  have hrow : IsRowAtMostOneNonzero (matMulInMatrix m n k) :=
    isRowAtMostOneNonzero_matMulInMatrix m n k
  have h1 := nnzCount_colSparse_comp_le hcol
    ((parallelNet branch).comp (NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k))
      ((inDim_parallelNet _).trans (sum_const_two P)))
    ((outDim_parallelNet _).trans (sum_const_one_mul P)).symm
  have h2 := nnzCount_comp_rowSparse_le (parallelNet branch) hrow
    ((inDim_parallelNet _).trans (sum_const_two P))
  have h3 : nnzCount (parallelNet branch) = P * nnzCount (NeuralNetwork.ANN.mulRelu M q) := by
    rw [nnzCount_parallelNet_of_length_eq hP branch (fun _ _ ↦ rfl)]
    simp [branch, P]
  calc nnzCount (matMulNet Z ε m n k)
      ≤ nnzCount (parallelNet branch) := h1.trans h2
    _ = P * nnzCount (NeuralNetwork.ANN.mulRelu M q) := h3
    _ ≤ P * (110 * q + 41) := Nat.mul_le_mul_left P (nnzCount_mulRelu_le M q)

private lemma mulVec_matMulInMatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (matMulInMatrix m n k).mulVec (Fin.append (vecMat A).ofLp (vecMat B).ofLp) =
      NeuralNetwork.concatVec (fun t : Fin (m * n * k) ↦
        let rsc := (matMulTripleEquiv m n k).symm t
        ![A rsc.1.1 rsc.1.2, B rsc.1.2 rsc.2]) := by
  ext idx
  rw [Matrix.mulVec, dotProduct]
  obtain ⟨⟨t, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [NeuralNetwork.concatVec_apply]
  dsimp only [matMulInMatrix, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]
  let rsc := (matMulTripleEquiv m n k).symm t
  fin_cases b
  · have hb0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [ite_eq_left hb0,
      Finset.sum_eq_single (Fin.castAdd (n * k) (colMajorEquiv m n (rsc.1.2, rsc.1.1)))]
    · rw [ite_eq_left rfl, one_mul, Fin.append_left]
      exact vecMat_apply_colMajorEquiv A _ _
    · intro j _ hj
      rw [ite_eq_right hj, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hb1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right hb1,
      Finset.sum_eq_single (Fin.natAdd (m * n) (colMajorEquiv n k (rsc.2, rsc.1.2)))]
    · rw [ite_eq_left rfl, one_mul, Fin.append_right]
      exact vecMat_apply_colMajorEquiv B _ _
    · intro j _ hj
      rw [ite_eq_right hj, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim

private lemma mulVec_matMulOutMatrix_apply {m n k : ℕ}
    (y : Fin (m * n * k) → Fin 1 → ℝ) (r : Fin m) (c : Fin k) :
    (matMulOutMatrix m n k).mulVec (NeuralNetwork.concatVec y) (colMajorEquiv m k (c, r)) =
      ∑ s : Fin n, y (matMulTripleEquiv m n k ((r, s), c)) 0 := by
  classical
  rw [matMulOutMatrix, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, Matrix.of_apply, Equiv.symm_apply_apply,
    NeuralNetwork.concatVec_apply, Equiv.apply_eq_iff_eq]
  rw [← Equiv.sum_comp (matMulTripleEquiv m n k), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Prod.mk.injEq]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single c]
  · simp only [true_and]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hr'.symm]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun rs _ ↦ by simp [hc'.symm]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

private lemma realizeAt_matrixANN_eq {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    (NeuralNetwork.ANN.matrixANN W).realizeAt NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_matrixANN W) (NeuralNetwork.ANN.outDim_matrixANN W) v =
      W.mulVec v := by
  ext i
  exact congrFun (NeuralNetwork.ANN.realize_matrixANN W NeuralNetwork.relu v) i

private lemma matrVec_realizeReluAt_matMulNet_apply (Z ε : ℝ) {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin m) (c : Fin k) :
    matrVec (realizeReluAt (matMulNet Z ε m n k)
      (inDim_matMulNet Z ε m n k) (outDim_matMulNet Z ε m n k)
      (WithLp.toLp 2 (Fin.append (vecMat A).ofLp (vecMat B).ofLp))) r c =
      ∑ s : Fin n, (NeuralNetwork.ANN.mulRelu (max 1 Z) (matMulLevel Z ε m n k)).realizeAt
        NeuralNetwork.relu
        (NeuralNetwork.ANN.inDim_mulRelu _ _)
        (NeuralNetwork.ANN.outDim_mulRelu _ _)
        ![A r s, B s c] 0 := by
  let P := m * n * k
  let q := matMulLevel Z ε m n k
  let M := max 1 Z
  let branch : Fin P → NeuralNetwork.ANN := fun _ ↦ NeuralNetwork.ANN.mulRelu M q
  let x : Fin (m * n + n * k) → ℝ := Fin.append (vecMat A).ofLp (vecMat B).ofLp
  let u : Fin P → Fin 2 → ℝ := fun t ↦
    let rsc := (matMulTripleEquiv m n k).symm t
    ![A rsc.1.1 rsc.1.2, B rsc.1.2 rsc.2]
  have hbranch_in : ∀ i : Fin P, (branch i).inDim = 2 :=
    fun _ ↦ NeuralNetwork.ANN.inDim_mulRelu M q
  have hbranch_out : ∀ i : Fin P, (branch i).outDim = 1 :=
    fun _ ↦ NeuralNetwork.ANN.outDim_mulRelu M q
  let u' : (i : Fin P) → Fin (branch i).inDim → ℝ :=
    fun i ↦ NeuralNetwork.castVec (hbranch_in i) (u i)
  let y' : (i : Fin P) → Fin (branch i).outDim → ℝ :=
    fun i ↦ (branch i).realize NeuralNetwork.relu (u' i)
  let y : Fin P → Fin 1 → ℝ :=
    fun i ↦ NeuralNetwork.castVec (hbranch_out i).symm (y' i)
  have hin_par : (parallelNet branch).inDim = P * 2 :=
    (inDim_parallelNet branch).trans ((Finset.sum_congr rfl fun i _ ↦ hbranch_in i).trans
      (sum_const_two P))
  have hout_par : (parallelNet branch).outDim = P * 1 :=
    (outDim_parallelNet branch).trans ((Finset.sum_congr rfl fun i _ ↦ hbranch_out i).trans
      (sum_const_one_mul P))
  let step1 := (parallelNet branch).comp
    (NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k)) hin_par
  have hin_in := NeuralNetwork.ANN.inDim_matrixANN (matMulInMatrix m n k)
  have hout_in := NeuralNetwork.ANN.outDim_matrixANN (matMulInMatrix m n k)
  have hin_out := NeuralNetwork.ANN.inDim_matrixANN (matMulOutMatrix m n k)
  have hout_out := NeuralNetwork.ANN.outDim_matrixANN (matMulOutMatrix m n k)
  have h1 := NeuralNetwork.ANN.realizeAt_comp
    (NeuralNetwork.ANN.matrixANN (matMulOutMatrix m n k)) step1 hout_par.symm
    NeuralNetwork.relu hin_in hout_par hin_out hout_out x
  have h2 := NeuralNetwork.ANN.realizeAt_comp
    (parallelNet branch) (NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k)) hin_par
    NeuralNetwork.relu hin_in hout_in hin_par hout_par x
  have hpar_eval : (parallelNet branch).realizeAt NeuralNetwork.relu hin_par hout_par
      ((NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k)).realizeAt
        NeuralNetwork.relu hin_in hout_in x) =
      NeuralNetwork.concatVec y := by
    have hx_in : (NeuralNetwork.ANN.matrixANN (matMulInMatrix m n k)).realizeAt
        NeuralNetwork.relu hin_in hout_in x = NeuralNetwork.concatVec u :=
      (realizeAt_matrixANN_eq (matMulInMatrix m n k) x).trans (mulVec_matMulInMatrix A B)
    rw [hx_in, NeuralNetwork.ANN.realizeAt_def]
    have hsum_in : (∑ i : Fin P, (branch i).inDim) = P * 2 :=
      (Finset.sum_congr rfl fun i _ ↦ hbranch_in i).trans (sum_const_two P)
    have hsum_out : P * 1 = ∑ i : Fin P, (branch i).outDim :=
      ((Finset.sum_congr rfl fun i _ ↦ hbranch_out i).trans (sum_const_one_mul P)).symm
    have hin_eq : NeuralNetwork.castVec hin_par (NeuralNetwork.concatVec u) =
        NeuralNetwork.castVec (inDim_parallelNet branch)
          (NeuralNetwork.sigmaConcatVec u') := by
      rw [← NeuralNetwork.castVec_concatVec_eq_sigmaConcatVec hbranch_in hsum_in u,
        NeuralNetwork.castVec_castVec]
    rw [hin_eq, realize_parallelNet, NeuralNetwork.castVec_castVec]
    exact NeuralNetwork.castVec_sigmaConcatVec_eq_concatVec hbranch_out hsum_out y'
  have hreal : (matMulNet Z ε m n k).realizeAt NeuralNetwork.relu
      (inDim_matMulNet Z ε m n k) (outDim_matMulNet Z ε m n k) x =
      (matMulOutMatrix m n k).mulVec (NeuralNetwork.concatVec y) := by
    have hstep : ((NeuralNetwork.ANN.matrixANN (matMulOutMatrix m n k)).comp step1
        hout_par.symm).realizeAt NeuralNetwork.relu hin_in hout_out x =
        (matMulOutMatrix m n k).mulVec (NeuralNetwork.concatVec y) :=
      ((h1.trans (congrArg _ h2)).trans (congrArg _ hpar_eval)).trans
        (realizeAt_matrixANN_eq (matMulOutMatrix m n k) (NeuralNetwork.concatVec y))
    exact hstep
  rw [matrVec_apply, ofLp_realizeReluAt]
  change (matMulNet Z ε m n k).realizeAt NeuralNetwork.relu
    (inDim_matMulNet Z ε m n k) (outDim_matMulNet Z ε m n k) x
    (colMajorEquiv m k (c, r)) = _
  rw [hreal, mulVec_matMulOutMatrix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (NeuralNetwork.ANN.mulRelu M q).realizeAt NeuralNetwork.relu
      (NeuralNetwork.ANN.inDim_mulRelu M q) (NeuralNetwork.ANN.outDim_mulRelu M q)
      (u (matMulTripleEquiv m n k ((r, s), c))) 0 = _
  simp only [u, Equiv.symm_apply_apply]
  rfl

/-- Spectral-norm approximation bound for `matMulNet Z ε m n k`: for $m, n, k \ge 1$, $Z > 0$,
$\varepsilon > 0$, and all $A \in \mathbb{R}^{m \times n}$, $B \in \mathbb{R}^{n \times k}$ with
$\|A\|_2 \le Z$ and $\|B\|_2 \le Z$, the matricized ReLU realization approximates $A B$ within
$\varepsilon$ in spectral ($\ell^2$-operator) norm. -/
theorem norm_matMul_sub_matMulNet_le {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : ‖A‖ ≤ Z) (hB : ‖B‖ ≤ Z) :
    ‖A * B - matrVec (realizeReluAt (matMulNet Z ε m n k)
      (inDim_matMulNet Z ε m n k) (outDim_matMulNet Z ε m n k)
      (WithLp.toLp 2 (Fin.append (vecMat A).ofLp (vecMat B).ofLp)))‖ ≤ ε := by
  let M : ℝ := max 1 Z
  let q : ℕ := matMulLevel Z ε m n k
  have hM_pos : 0 < M := lt_max_of_lt_right hZ
  have hM_one : 1 ≤ M := le_max_left 1 Z
  have hMZ : Z ≤ M := le_max_right 1 Z
  set C := matrVec (realizeReluAt (matMulNet Z ε m n k)
    (inDim_matMulNet Z ε m n k) (outDim_matMulNet Z ε m n k)
    (WithLp.toLp 2 (Fin.append (vecMat A).ofLp (vecMat B).ofLp)))
  let E_entry : ℝ := (n : ℝ) * (2 * M ^ 2 * (4⁻¹ : ℝ) ^ (q + 1))
  have hE_nonneg : 0 ≤ E_entry := by positivity
  have hentry : ∀ (r : Fin m) (c : Fin k), |(A * B - C) r c| ≤ E_entry := fun r c ↦ by
    have hCr := matrVec_realizeReluAt_matMulNet_apply Z ε A B r c
    have hdiff : (A * B - C) r c =
        ∑ s : Fin n, (A r s * B s c -
          (NeuralNetwork.ANN.mulRelu M q).realizeAt NeuralNetwork.relu
            (NeuralNetwork.ANN.inDim_mulRelu M q)
            (NeuralNetwork.ANN.outDim_mulRelu M q) ![A r s, B s c] 0) :=
      ((Matrix.sub_apply (A * B) C r c).trans
        (congrArg₂ Sub.sub Matrix.mul_apply hCr)).trans
        (Finset.sum_sub_distrib _ _).symm
    rw [hdiff]
    calc |∑ s : Fin n, (A r s * B s c -
            (NeuralNetwork.ANN.mulRelu M q).realizeAt NeuralNetwork.relu
              (NeuralNetwork.ANN.inDim_mulRelu M q)
              (NeuralNetwork.ANN.outDim_mulRelu M q) ![A r s, B s c] 0)|
        ≤ ∑ s : Fin n, |A r s * B s c -
            (NeuralNetwork.ANN.mulRelu M q).realizeAt NeuralNetwork.relu
              (NeuralNetwork.ANN.inDim_mulRelu M q)
              (NeuralNetwork.ANN.outDim_mulRelu M q) ![A r s, B s c] 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin n, (2 * M ^ 2 * (4⁻¹ : ℝ) ^ (q + 1)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_sub_comm]
          exact NeuralNetwork.ANN.abs_realizeAt_mulRelu_sub_le hM_pos q
            ((abs_entry_le_opNorm A r s).trans (hA.trans hMZ))
            ((abs_entry_le_opNorm B s c).trans (hB.trans hMZ))
      _ = E_entry := by simp [E_entry]
  have hvec_norm : ‖vecMat (A * B - C)‖ ≤ Real.sqrt ((m * k : ℕ) : ℝ) * E_entry := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hE_nonneg)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (m * k)), norm_sq_vecMat]
    calc ∑ r : Fin m, ∑ c : Fin k, ((A * B - C) r c) ^ 2
        ≤ ∑ _r : Fin m, ∑ _c : Fin k, E_entry ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq₀ (abs_nonneg _) hE_nonneg |>.mpr (hentry r c)
      _ = ((m * k : ℕ) : ℝ) * E_entry ^ 2 := by simp [Nat.cast_mul, mul_assoc]
  let R : ℝ := (n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) * M ^ 2
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmk_one : (1 : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have hsqrt_one : 1 ≤ Real.sqrt ((m * k : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hmk_one
  have hR_one : 1 ≤ R := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have h12 : 1 ≤ (n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) := by nlinarith
    dsimp [R]
    nlinarith
  have hpow4 : R / ε ≤ (4 : ℝ) ^ q := by
    rcases le_total (R / ε) 1 with hle1 | hge1
    · have h4q : (1 : ℝ) ≤ (4 : ℝ) ^ q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
      exact hle1.trans h4q
    · have hRpos : 0 < R / ε := lt_of_lt_of_le zero_lt_one hge1
      have hceil : Real.logb 2 (R / ε) ≤ (q : ℝ) := Nat.le_ceil _
      calc R / ε
          = (2 : ℝ) ^ Real.logb 2 (R / ε) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hRpos).symm
        _ ≤ (2 : ℝ) ^ (q : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
        _ = (2 : ℝ) ^ q := Real.rpow_natCast 2 q
        _ ≤ (4 : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have hR_bound : R * (4⁻¹ : ℝ) ^ q ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_right hpow4 (le_of_lt hε)
    rw [div_mul_cancel₀ R (ne_of_gt hε)] at hmul
    have hinv : (4⁻¹ : ℝ) ^ q = ((4 : ℝ) ^ q)⁻¹ := inv_pow 4 q
    rw [hinv]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ q := by positivity
    exact (mul_inv_le_iff₀ h4pos).mpr (by linarith)
  calc ‖A * B - C‖
      ≤ ‖vecMat (A * B - C)‖ := opNorm_le_norm_vecMat _
    _ ≤ Real.sqrt ((m * k : ℕ) : ℝ) * E_entry := hvec_norm
    _ = (1 / 2 : ℝ) * (R * (4⁻¹ : ℝ) ^ q) := by
        dsimp [E_entry, R]
        rw [pow_succ]
        ring
    _ ≤ (1 / 2 : ℝ) * ε :=
        mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    _ ≤ ε := by linarith

private lemma matMulLevel_cast_le_of_lt_one {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (matMulLevel Z ε m n k : ℝ) ≤
      2 * (Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
        Real.logb 2 (max 1 Z)) + 1 ∧
    0 ≤ Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
      Real.logb 2 (max 1 Z) := by
  let M : ℝ := max 1 Z
  have hM_pos : 0 < M := lt_max_of_lt_right hZ
  have hM_one : 1 ≤ M := le_max_left 1 Z
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmk_one : (1 : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have hsqrt_one : 1 ≤ Real.sqrt ((m * k : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmk_one
  have hdim_one : 1 ≤ (n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) := by nlinarith
  have heps_one : 1 ≤ 1 / ε := one_le_one_div hε₀ (le_of_lt hε₁)
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog_eps_nn : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg hb heps_one
  have hlog_dim_nn : 0 ≤ Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) :=
    Real.logb_nonneg hb hdim_one
  have hlog_M_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg hb hM_one
  let R : ℝ := (n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ) * M ^ 2
  have hR_eq : R / ε = (1 / ε) * ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) * M ^ 2 := by
    dsimp [R]; ring
  have hlog_R : Real.logb 2 (R / ε) =
      Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
        2 * Real.logb 2 M := by
    rw [hR_eq, Real.logb_mul (by positivity) (ne_of_gt hM_pos |> pow_ne_zero 2),
      Real.logb_mul (ne_of_gt (div_pos zero_lt_one hε₀)) (by positivity),
      Real.logb_pow, Nat.cast_ofNat]
  have hlog_R_nn : 0 ≤ Real.logb 2 (R / ε) := by linarith
  have hceil : (matMulLevel Z ε m n k : ℝ) ≤ Real.logb 2 (R / ε) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hlog_R_nn)
  exact ⟨by linarith, by linarith⟩

/-- Shifted depth bound on $\varepsilon \in (0, 1)$ for `matMulNet Z ε m n k`. -/
theorem length_matMulNet_le_of_lt_one {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((matMulNet Z ε m n k).length : ℝ) ≤
      cMult * (Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
        Real.logb 2 (max 1 Z) + 1) := by
  obtain ⟨hq, hnn⟩ := matMulLevel_cast_le_of_lt_one hm hn hk hZ hε₀ hε₁
  rw [length_matMulNet_eq Z ε hm hn hk, Nat.cast_add, Nat.cast_ofNat, cMult]
  linarith

/-- Shifted $\ell_0$ nonzero parameter bound on $\varepsilon \in (0, 1)$ for
`matMulNet Z ε m n k`. -/
theorem nnzCount_matMulNet_le_of_lt_one {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (nnzCount (matMulNet Z ε m n k) : ℝ) ≤
      cMult * ((m * n * k : ℕ) : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
          Real.logb 2 (max 1 Z) + 1) := by
  obtain ⟨hq, hnn⟩ := matMulLevel_cast_le_of_lt_one hm hn hk hZ hε₀ hε₁
  have hnat : (nnzCount (matMulNet Z ε m n k) : ℝ) ≤
      ((m * n * k : ℕ) : ℝ) * (110 * (matMulLevel Z ε m n k : ℝ) + 41) := by
    exact_mod_cast nnzCount_matMulNet_le_nat Z ε hm hn hk
  have hP_nn : (0 : ℝ) ≤ ((m * n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  let L := Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
    Real.logb 2 (max 1 Z)
  have hfactor : 110 * (matMulLevel Z ε m n k : ℝ) + 41 ≤ cMult * (L + 1) := by
    rw [cMult]; dsimp [L]; linarith
  calc (nnzCount (matMulNet Z ε m n k) : ℝ)
      ≤ ((m * n * k : ℕ) : ℝ) * (110 * (matMulLevel Z ε m n k : ℝ) + 41) := hnat
    _ ≤ ((m * n * k : ℕ) : ℝ) * (cMult * (L + 1)) :=
        mul_le_mul_of_nonneg_left hfactor hP_nn
    _ = cMult * ((m * n * k : ℕ) : ℝ) * (L + 1) := by ring

private lemma one_le_logb_one_div_of_le_half {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    1 ≤ Real.logb 2 (1 / ε) := by
  have h2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε₀]; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
    _ ≤ Real.logb 2 (1 / ε) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2

/-- Unshifted depth bound on $\varepsilon \in (0, 1/2]$ for `matMulNet Z ε m n k`. -/
theorem length_matMulNet_le {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ((matMulNet Z ε m n k).length : ℝ) ≤
      cMult * (Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
        Real.logb 2 (max 1 Z)) := by
  have hlt1 : ε < 1 := by linarith
  obtain ⟨hq, hnn⟩ := matMulLevel_cast_le_of_lt_one hm hn hk hZ hε₀ hlt1
  have h1 := one_le_logb_one_div_of_le_half hε₀ hε₁
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmk_one : (1 : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have hsqrt_one : 1 ≤ Real.sqrt ((m * k : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmk_one
  have hlog_dim : 0 ≤ Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hlog_M : 0 ≤ Real.logb 2 (max 1 Z) :=
    Real.logb_nonneg (by norm_num) (le_max_left 1 Z)
  rw [length_matMulNet_eq Z ε hm hn hk, Nat.cast_add, Nat.cast_ofNat, cMult]
  linarith

/-- Unshifted $\ell_0$ nonzero parameter bound on $\varepsilon \in (0, 1/2]$ for
`matMulNet Z ε m n k`. -/
theorem nnzCount_matMulNet_le {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    (nnzCount (matMulNet Z ε m n k) : ℝ) ≤
      cMult * ((m * n * k : ℕ) : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
          Real.logb 2 (max 1 Z)) := by
  have hlt1 : ε < 1 := by linarith
  obtain ⟨hq, _⟩ := matMulLevel_cast_le_of_lt_one hm hn hk hZ hε₀ hlt1
  have h1 := one_le_logb_one_div_of_le_half hε₀ hε₁
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmk_one : (1 : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have hsqrt_one : 1 ≤ Real.sqrt ((m * k : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmk_one
  have hlog_dim : 0 ≤ Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hlog_M : 0 ≤ Real.logb 2 (max 1 Z) :=
    Real.logb_nonneg (by norm_num) (le_max_left 1 Z)
  have hnat : (nnzCount (matMulNet Z ε m n k) : ℝ) ≤
      ((m * n * k : ℕ) : ℝ) * (110 * (matMulLevel Z ε m n k : ℝ) + 41) := by
    exact_mod_cast nnzCount_matMulNet_le_nat Z ε hm hn hk
  have hP_nn : (0 : ℝ) ≤ ((m * n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  let L := Real.logb 2 (1 / ε) + Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) +
    Real.logb 2 (max 1 Z)
  have hfactor : 110 * (matMulLevel Z ε m n k : ℝ) + 41 ≤ cMult * L := by
    rw [cMult]; dsimp [L]; linarith
  calc (nnzCount (matMulNet Z ε m n k) : ℝ)
      ≤ ((m * n * k : ℕ) : ℝ) * (110 * (matMulLevel Z ε m n k : ℝ) + 41) := hnat
    _ ≤ ((m * n * k : ℕ) : ℝ) * (cMult * L) :=
        mul_le_mul_of_nonneg_left hfactor hP_nn
    _ = cMult * ((m * n * k : ℕ) : ℝ) * L := by ring

/-- Existence of a ReLU neural network approximating rectangular matrix multiplication
$(A, B) \mapsto A B$ on $\{A \in \mathbb{R}^{m \times n} : \|A\|_2 \le Z\} \times
\{B \in \mathbb{R}^{n \times k} : \|B\|_2 \le Z\}$ within spectral-norm error $\varepsilon \in
(0, 1/2]$, with input dimension $m n + n k$, output dimension $m k$, and depth and $\ell_0$
parameter count controlled by the universal constant `cMult`. -/
theorem exists_reluNet_matMul {Z ε : ℝ} {m n k : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hZ : 0 < Z) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m * n + n * k) (hout : Φ.outDim = m * k),
      (∀ (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ),
        ‖A‖ ≤ Z → ‖B‖ ≤ Z →
        ‖A * B - matrVec (realizeReluAt Φ hin hout
          (WithLp.toLp 2 (Fin.append (vecMat A).ofLp (vecMat B).ofLp)))‖ ≤ ε) ∧
      (Φ.length : ℝ) ≤ cMult * (Real.logb 2 (1 / ε) +
        Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) + Real.logb 2 (max 1 Z)) ∧
      (nnzCount Φ : ℝ) ≤ cMult * ((m * n * k : ℕ) : ℝ) * (Real.logb 2 (1 / ε) +
        Real.logb 2 ((n : ℝ) * Real.sqrt ((m * k : ℕ) : ℝ)) + Real.logb 2 (max 1 Z)) :=
  ⟨matMulNet Z ε m n k, inDim_matMulNet Z ε m n k, outDim_matMulNet Z ε m n k,
    fun A B hA hB ↦ norm_matMul_sub_matMulNet_le hm hn hk hZ hε₀ A B hA hB,
    length_matMulNet_le hm hn hk hZ hε₀ hε₁,
    nnzCount_matMulNet_le hm hn hk hZ hε₀ hε₁⟩

/-! ### Explicit Dyadic Matrix Power Network (`matPowTwoNet`) -/

/-- Universal constant $C_{\mathrm{sq}} > 0$ governing the depth and $\ell_0$ parameter
complexity of the dyadic matrix power ReLU network `matPowTwoNet`. -/
def cSq : ℝ := 6 * cMult

lemma cSq_def : cSq = 6 * cMult := rfl

/-- Strict positivity of the universal dyadic matrix power constant `cSq`. -/
theorem cSq_pos : 0 < cSq := by norm_num [cSq, cMult]

/-- Single matrix-squaring ReLU network approximating $A \mapsto A^2$ on
$\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 2\}$ to accuracy $\eta$ by duplicating
$\mathrm{vec}(A)$ via `dup₂Matrix` into `matMulNet 2 η n n n`. -/
noncomputable def matSqStep (η : ℝ) (n : ℕ) : NeuralNetwork.ANN :=
  (matMulNet 2 η n n n).comp (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n)))
    (by exact inDim_matMulNet 2 η n n n)

private lemma inDim_matSqStep (η : ℝ) (n : ℕ) : (matSqStep η n).inDim = n * n := rfl

private lemma outDim_matSqStep (η : ℝ) (n : ℕ) : (matSqStep η n).outDim = n * n := rfl

private lemma length_matSqStep (η : ℝ) (n : ℕ) :
    (matSqStep η n).length = (matMulNet 2 η n n n).length := by
  dsimp [matSqStep]
  have := (matMulNet 2 η n n n).one_le_length
  rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
  omega

private lemma two_le_length_matSqStep (η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (matSqStep η n).length := by
  rw [length_matSqStep]
  exact two_le_length_matMulNet 2 η hn hn hn

private lemma nnzCount_matSqStep_le (η : ℝ) (n : ℕ) :
    nnzCount (matSqStep η n) ≤ nnzCount (matMulNet 2 η n n n) :=
  nnzCount_comp_rowSparse_le (matMulNet 2 η n n n)
    (isRowAtMostOneNonzero_dup₂Matrix (n * n))
    (inDim_matMulNet 2 η n n n)

private lemma realizeReluAt_matSqStep (η : ℝ) (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    realizeReluAt (matSqStep η n) (inDim_matSqStep η n) (outDim_matSqStep η n) (vecMat M) =
      realizeReluAt (matMulNet 2 η n n n)
        (inDim_matMulNet 2 η n n n) (outDim_matMulNet 2 η n n n)
        (WithLp.toLp 2 (Fin.append (vecMat M).ofLp (vecMat M).ofLp)) := by
  have hcomp := realizeReluAt_comp (matMulNet 2 η n n n)
    (NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n)))
    (inDim_matMulNet 2 η n n n)
    rfl rfl (inDim_matMulNet 2 η n n n) (outDim_matMulNet 2 η n n n) (vecMat M)
  refine hcomp.trans ?_
  congr 1
  apply PiLp.ext
  intro idx
  change ((NeuralNetwork.ANN.matrixANN (dup₂Matrix (n * n))).realize
    NeuralNetwork.relu (vecMat M).ofLp) idx =
    Fin.append (vecMat M).ofLp (vecMat M).ofLp idx
  rw [NeuralNetwork.ANN.realize_matrixANN, mulVec_dup₂Matrix]

private lemma norm_matSqStep_sub_sq_le {η : ℝ} {n : ℕ} (hn : 1 ≤ n) (hη : 0 < η)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ‖M‖ ≤ 2) :
    ‖matrVec (realizeReluAt (matSqStep η n)
      (inDim_matSqStep η n) (outDim_matSqStep η n) (vecMat M)) - M ^ 2‖ ≤ η := by
  rw [norm_sub_rev, sq, realizeReluAt_matSqStep]
  exact norm_matMul_sub_matMulNet_le hn hn hn (by norm_num : (0 : ℝ) < 2) hη M M hM hM

/-- Dimension-bundled `m`-fold `sparseConcat` iteration of `matSqStep η n` on $\mathbb{R}^{n^2}$. -/
noncomputable def matSqIterAux (η : ℝ) (n : ℕ) :
    ℕ → { Φ : NeuralNetwork.ANN // Φ.inDim = n * n ∧ Φ.outDim = n * n }
  | 0 => ⟨NeuralNetwork.ANN.matrixANN (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℝ), by rfl, by rfl⟩
  | 1 => ⟨matSqStep η n, by rfl, by rfl⟩
  | m + 2 =>
    let prev := matSqIterAux η n (m + 1)
    ⟨sparseConcat (matSqStep η n) prev.1 (by exact prev.2.2.symm), by exact prev.2.1, by rfl⟩

/-- Explicit ReLU neural network $\Phi_{2^i; \varepsilon}^{1-\delta, n}$ approximating the dyadic
matrix power $A \mapsto A^{2^i}$ on $\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 1\}$ by
iterating `sparseConcat` $i$ times on the single-squaring network with step tolerance
$\eta = \varepsilon / 4^i$. -/
noncomputable def matPowTwoNet (ε : ℝ) (n i : ℕ) : NeuralNetwork.ANN :=
  (matSqIterAux (ε / (4 : ℝ) ^ i) n i).1

lemma matPowTwoNet_def (ε : ℝ) (n i : ℕ) :
    matPowTwoNet ε n i = (matSqIterAux (ε / (4 : ℝ) ^ i) n i).1 := rfl

/-- Input dimension of `matPowTwoNet ε n i` is `n * n`. -/
@[simp, grind =]
theorem inDim_matPowTwoNet (ε : ℝ) (n i : ℕ) :
    (matPowTwoNet ε n i).inDim = n * n :=
  (matSqIterAux (ε / (4 : ℝ) ^ i) n i).2.1

/-- Output dimension of `matPowTwoNet ε n i` is `n * n`. -/
@[simp, grind =]
theorem outDim_matPowTwoNet (ε : ℝ) (n i : ℕ) :
    (matPowTwoNet ε n i).outDim = n * n :=
  (matSqIterAux (ε / (4 : ℝ) ^ i) n i).2.2

private lemma length_matSqIterAux (η : ℝ) (n : ℕ) :
    ∀ {m : ℕ}, 1 ≤ m →
      (matSqIterAux η n m).1.length = m * (matSqStep η n).length
  | 0, hm => by omega
  | 1, _ => by simp [matSqIterAux]
  | m + 2, _ => by
    have ih := length_matSqIterAux η n (m := m + 1) (by omega)
    simp only [matSqIterAux, length_sparseConcat, ih]
    ring

/-- For $n \ge 1$ and $i \ge 1$, `matPowTwoNet ε n i` has depth at least $2$. -/
theorem two_le_length_matPowTwoNet (ε : ℝ) {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    2 ≤ (matPowTwoNet ε n i).length := by
  dsimp [matPowTwoNet]
  rw [length_matSqIterAux _ n hi]
  have h2 := two_le_length_matSqStep (ε / (4 : ℝ) ^ i) hn
  calc 2 = 1 * 2 := by ring
    _ ≤ i * (matSqStep (ε / (4 : ℝ) ^ i) n).length := Nat.mul_le_mul hi h2

private lemma nnzLayer_last_matSqIterAux (η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ {m : ℕ}, 1 ≤ m →
      nnzLayer (matSqIterAux η n m).1 ((matSqIterAux η n m).1.length - 1) =
        nnzLayer (matSqStep η n) ((matSqStep η n).length - 1)
  | 0, hm => by omega
  | 1, _ => rfl
  | m + 2, _ =>
    nnzLayer_sparseConcat_last_of_two_le (matSqStep η n) (matSqIterAux η n (m + 1)).1
      (matSqIterAux η n (m + 1)).2.2.symm (two_le_length_matSqStep η hn)

private lemma nnzCount_matSqIterAux_le (η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ {m : ℕ}, 1 ≤ m →
      nnzCount (matSqIterAux η n m).1 ≤ 3 * m * nnzCount (matSqStep η n)
  | 0, hm => by omega
  | 1, _ => by
    change nnzCount (matSqStep η n) ≤ 3 * 1 * nnzCount (matSqStep η n)
    omega
  | m + 2, _ => by
    have ih := nnzCount_matSqIterAux_le η hn (m := m + 1) (by omega)
    have hlast_eq := nnzLayer_last_matSqIterAux η hn (m := m + 1) (Nat.succ_pos m)
    have hlast_le : nnzLayer (matSqStep η n) ((matSqStep η n).length - 1) ≤
        nnzCount (matSqStep η n) :=
      Finset.single_le_sum (f := nnzLayer (matSqStep η n)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr
          (Nat.sub_lt (matSqStep η n).one_le_length Nat.zero_lt_one))
    have hsc := nnzCount_sparseConcat_le_add_two_mul (matSqStep η n)
      (matSqIterAux η n (m + 1)).1 (matSqIterAux η n (m + 1)).2.2.symm
    dsimp only [matSqIterAux]
    calc nnzCount (sparseConcat (matSqStep η n) (matSqIterAux η n (m + 1)).1
          (matSqIterAux η n (m + 1)).2.2.symm)
        ≤ nnzCount (matSqIterAux η n (m + 1)).1 +
            nnzLayer (matSqIterAux η n (m + 1)).1
              ((matSqIterAux η n (m + 1)).1.length - 1) +
            2 * nnzCount (matSqStep η n) := hsc
      _ = nnzCount (matSqIterAux η n (m + 1)).1 +
            nnzLayer (matSqStep η n) ((matSqStep η n).length - 1) +
            2 * nnzCount (matSqStep η n) := by rw [hlast_eq]
      _ ≤ 3 * (m + 1) * nnzCount (matSqStep η n) +
            nnzCount (matSqStep η n) + 2 * nnzCount (matSqStep η n) := by omega
      _ = 3 * (m + 2) * nnzCount (matSqStep η n) := by ring

private lemma norm_matSqIterAux_sub_pow_le {ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ i →
      ‖matrVec (realizeReluAt (matSqIterAux (ε / (4 : ℝ) ^ i) n m).1
          (matSqIterAux (ε / (4 : ℝ) ^ i) n m).2.1
          (matSqIterAux (ε / (4 : ℝ) ^ i) n m).2.2 (vecMat A)) -
        A ^ (2 ^ m)‖ ≤ (4 : ℝ) ^ (m - 1) * (ε / (4 : ℝ) ^ i)
  | 0, hm, _ => by omega
  | 1, _, _ => by
    let η := ε / (4 : ℝ) ^ i
    have hη : 0 < η := div_pos hε₀ (by positivity)
    dsimp only [matSqIterAux]
    rw [Nat.sub_self, pow_zero, one_mul, pow_one]
    exact norm_matSqStep_sub_sq_le hn hη A (by linarith)
  | m + 2, _, hmi => by
    let η := ε / (4 : ℝ) ^ i
    have hη : 0 < η := div_pos hε₀ (by positivity)
    have ih := norm_matSqIterAux_sub_pow_le (i := i) hn hε₀ hε₁ A hA
      (m := m + 1) (Nat.succ_pos m) (by omega)
    set prev := matSqIterAux η n (m + 1)
    set B_prev := matrVec (realizeReluAt prev.1 prev.2.1 prev.2.2 (vecMat A))
    set P := A ^ (2 ^ (m + 1))
    have hih : ‖B_prev - P‖ ≤ (4 : ℝ) ^ m * η := by simpa using ih
    have hP_le_one : ‖P‖ ≤ 1 := by
      have hpos : 0 < 2 ^ (m + 1) := by positivity
      exact (norm_pow_le' A hpos).trans (pow_le_one₀ (norm_nonneg A) hA)
    have hm_eta_le : (4 : ℝ) ^ m * η ≤ 1 := by
      have hpow_le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (i - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      have hpow_split : (4 : ℝ) ^ i = (4 : ℝ) ^ (i - 1) * 4 := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      calc (4 : ℝ) ^ m * η
          ≤ (4 : ℝ) ^ (i - 1) * (ε / (4 : ℝ) ^ i) :=
            mul_le_mul_of_nonneg_right hpow_le (le_of_lt hη)
        _ = ε / 4 := by
            rw [hpow_split]
            have hne : (4 : ℝ) ^ (i - 1) ≠ 0 := by positivity
            field_simp
        _ ≤ 1 := by linarith
    have hB_prev_le : ‖B_prev‖ ≤ 2 := by
      calc ‖B_prev‖ = ‖(B_prev - P) + P‖ := by abel_nf
        _ ≤ ‖B_prev - P‖ + ‖P‖ := norm_add_le _ _
        _ ≤ (4 : ℝ) ^ m * η + 1 := add_le_add hih hP_le_one
        _ ≤ 2 := by linarith
    have hreal_step : realizeReluAt (matSqIterAux η n (m + 2)).1
        (matSqIterAux η n (m + 2)).2.1 (matSqIterAux η n (m + 2)).2.2 (vecMat A) =
        realizeReluAt (matSqStep η n) (inDim_matSqStep η n) (outDim_matSqStep η n)
          (vecMat B_prev) := by
      have hsc := realizeReluAt_sparseConcat (matSqStep η n) prev.1 prev.2.2.symm
        prev.2.1 prev.2.2 (inDim_matSqStep η n) (outDim_matSqStep η n) (vecMat A)
      refine hsc.trans ?_
      rw [vecMat_matrVec]
    set B_next := matrVec (realizeReluAt (matSqStep η n)
      (inDim_matSqStep η n) (outDim_matSqStep η n) (vecMat B_prev))
    have hstep1 : ‖B_next - B_prev ^ 2‖ ≤ η :=
      norm_matSqStep_sub_sq_le hn hη B_prev hB_prev_le
    have hsq_diff : B_prev ^ 2 - P ^ 2 = (B_prev - P) * B_prev + P * (B_prev - P) := by
      simp [sq, sub_mul, mul_sub]
    have hstep2 : ‖B_prev ^ 2 - P ^ 2‖ ≤ 3 * (4 : ℝ) ^ m * η := by
      rw [hsq_diff]
      have h1 : ‖(B_prev - P) * B_prev‖ ≤ ((4 : ℝ) ^ m * η) * 2 :=
        (norm_mul_le _ _).trans (mul_le_mul hih hB_prev_le (norm_nonneg _) (by positivity))
      have h2 : ‖P * (B_prev - P)‖ ≤ 1 * ((4 : ℝ) ^ m * η) :=
        (norm_mul_le _ _).trans (mul_le_mul hP_le_one hih (norm_nonneg _) zero_le_one)
      calc ‖(B_prev - P) * B_prev + P * (B_prev - P)‖
          ≤ ‖(B_prev - P) * B_prev‖ + ‖P * (B_prev - P)‖ := norm_add_le _ _
        _ ≤ ((4 : ℝ) ^ m * η) * 2 + 1 * ((4 : ℝ) ^ m * η) := add_le_add h1 h2
        _ = 3 * (4 : ℝ) ^ m * η := by ring
    have hpow_next : A ^ (2 ^ (m + 2)) = P ^ 2 := by
      change A ^ (2 ^ ((m + 1) + 1)) = (A ^ (2 ^ (m + 1))) ^ 2
      rw [pow_succ 2 (m + 1), pow_mul]
    have h4m_one : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    rw [hreal_step, hpow_next, show m + 2 - 1 = m + 1 by omega]
    calc ‖B_next - P ^ 2‖
        = ‖(B_next - B_prev ^ 2) + (B_prev ^ 2 - P ^ 2)‖ := by abel_nf
      _ ≤ ‖B_next - B_prev ^ 2‖ + ‖B_prev ^ 2 - P ^ 2‖ := norm_add_le _ _
      _ ≤ η + 3 * (4 : ℝ) ^ m * η := add_le_add hstep1 hstep2
      _ ≤ (4 : ℝ) ^ m * η + 3 * (4 : ℝ) ^ m * η := by nlinarith
      _ = (4 : ℝ) ^ (m + 1) * η := by rw [pow_succ]; ring

/-- Spectral-norm approximation bound for `matPowTwoNet ε n i` on the closed unit spectral ball
$\|A\|_2 \le 1$: for $n \ge 1$, $i \ge 1$, and $\varepsilon \in (0, 1/4]$, the matricized ReLU
realization approximates $A^{2^i}$ within $\varepsilon$. -/
theorem norm_pow_two_sub_matPowTwoNet_le_of_norm_le_one {ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1) :
    ‖A ^ (2 ^ i) - matrVec (realizeReluAt (matPowTwoNet ε n i)
      (inDim_matPowTwoNet ε n i) (outDim_matPowTwoNet ε n i) (vecMat A))‖ ≤ ε := by
  rw [norm_sub_rev]
  dsimp only [matPowTwoNet, inDim_matPowTwoNet, outDim_matPowTwoNet]
  have hmain := norm_matSqIterAux_sub_pow_le hn hε₀ hε₁ A hA hi le_rfl
  have hpow_split : (4 : ℝ) ^ i = (4 : ℝ) ^ (i - 1) * 4 := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  have hrhs : (4 : ℝ) ^ (i - 1) * (ε / (4 : ℝ) ^ i) = ε / 4 := by
    rw [hpow_split]
    have hne : (4 : ℝ) ^ (i - 1) ≠ 0 := by positivity
    field_simp
  linarith

/-- Spectral-norm approximation bound for `matPowTwoNet ε n i` on $\|A\|_2 \le 1 - \delta$
($\delta > 0$, $\varepsilon \in (0, 1/4]$). -/
theorem norm_pow_two_sub_matPowTwoNet_le {δ ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hδ : 0 < δ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1 - δ) :
    ‖A ^ (2 ^ i) - matrVec (realizeReluAt (matPowTwoNet ε n i)
      (inDim_matPowTwoNet ε n i) (outDim_matPowTwoNet ε n i) (vecMat A))‖ ≤ ε :=
  norm_pow_two_sub_matPowTwoNet_le_of_norm_le_one hn hi hε₀ hε₁ A (by linarith)

private lemma sqStep_log_factor_le {ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    (0 < ε / (4 : ℝ) ^ i ∧ ε / (4 : ℝ) ^ i ≤ 1 / 2) ∧
    (Real.logb 2 (1 / (ε / (4 : ℝ) ^ i)) +
      Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) +
      Real.logb 2 (max 1 (2 : ℝ)) ≤
      2 * (Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ))) ∧
    0 ≤ Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ) := by
  let η : ℝ := ε / (4 : ℝ) ^ i
  have h4i_pos : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
  have hη_pos : 0 < η := div_pos hε₀ h4i_pos
  have h4i_ge4 : (4 : ℝ) ≤ (4 : ℝ) ^ i := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hi
  have hη_half : η ≤ 1 / 2 := by
    dsimp [η]
    rw [div_le_iff₀ h4i_pos]
    nlinarith
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one hb
  have hlog2_4 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.logb_pow, hlog2_2]
    norm_num
  have h2_le_log_eps : 2 ≤ Real.logb 2 (1 / ε) := by
    have h4_le : (4 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε₀]; linarith
    calc (2 : ℝ) = Real.logb 2 4 := hlog2_4.symm
      _ ≤ Real.logb 2 (1 / ε) := Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 4) h4_le
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg hb hn_one
  have hlog_eta : Real.logb 2 (1 / (ε / (4 : ℝ) ^ i)) = Real.logb 2 (1 / ε) + 2 * (i : ℝ) := by
    have hdiv : 1 / (ε / (4 : ℝ) ^ i) = (1 / ε) * (4 : ℝ) ^ i := by field_simp
    rw [hdiv, Real.logb_mul (ne_of_gt (div_pos zero_lt_one hε₀)) (ne_of_gt h4i_pos),
      Real.logb_pow, hlog2_4]
    ring
  have hlog_dim : Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) =
      2 * Real.logb 2 (n : ℝ) := by
    have hsq : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_mul, ← sq, Real.sqrt_sq (le_of_lt hn_pos)]
    rw [hsq, ← sq, Real.logb_pow, Nat.cast_ofNat]
  have hlog_max : Real.logb 2 (max 1 (2 : ℝ)) = 1 := by
    rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), hlog2_2]
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  exact ⟨⟨hη_pos, hη_half⟩, by linarith, by linarith⟩

/-- Depth bound for `matPowTwoNet ε n i` ($n \ge 1$, $i \ge 1$, $\varepsilon \in (0, 1/4]$). -/
theorem length_matPowTwoNet_le {ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    ((matPowTwoNet ε n i).length : ℝ) ≤
      cSq * (i : ℝ) * (Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)) := by
  obtain ⟨⟨hη_pos, hη_half⟩, hlog_le, hT_nn⟩ := sqStep_log_factor_le hn hi hε₀ hε₁
  let η : ℝ := ε / (4 : ℝ) ^ i
  let T : ℝ := Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)
  have hlen_eq : ((matPowTwoNet ε n i).length : ℝ) =
      (i : ℝ) * ((matMulNet 2 η n n n).length : ℝ) := by
    dsimp [matPowTwoNet]
    rw [length_matSqIterAux η n hi, length_matSqStep, Nat.cast_mul]
  have hmul_len := length_matMulNet_le hn hn hn (by norm_num : (0 : ℝ) < 2) hη_pos hη_half
  have hstep_le : ((matMulNet 2 η n n n).length : ℝ) ≤ 2 * cMult * T := by
    have hcM := cMult_pos
    nlinarith
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  rw [hlen_eq, cSq]
  have hcM := cMult_pos
  calc (i : ℝ) * ((matMulNet 2 η n n n).length : ℝ)
      ≤ (i : ℝ) * (2 * cMult * T) := mul_le_mul_of_nonneg_left hstep_le hi_nn
    _ ≤ 6 * cMult * (i : ℝ) * T := by nlinarith [mul_nonneg hi_nn hT_nn]

/-- $\ell_0$ nonzero parameter count bound for `matPowTwoNet ε n i` ($n \ge 1$, $i \ge 1$,
$\varepsilon \in (0, 1/4]$). -/
theorem nnzCount_matPowTwoNet_le {ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    (nnzCount (matPowTwoNet ε n i) : ℝ) ≤
      cSq * (i : ℝ) * ((n : ℝ) ^ 3) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)) := by
  obtain ⟨⟨hη_pos, hη_half⟩, hlog_le, _⟩ := sqStep_log_factor_le hn hi hε₀ hε₁
  let η : ℝ := ε / (4 : ℝ) ^ i
  let T : ℝ := Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)
  have hnnz_nat : nnzCount (matPowTwoNet ε n i) ≤ 3 * i * nnzCount (matMulNet 2 η n n n) :=
    (nnzCount_matSqIterAux_le η hn hi).trans
      (Nat.mul_le_mul_left (3 * i) (nnzCount_matSqStep_le η n))
  have hnnz_cast : (nnzCount (matPowTwoNet ε n i) : ℝ) ≤
      3 * (i : ℝ) * (nnzCount (matMulNet 2 η n n n) : ℝ) := by
    exact_mod_cast hnnz_nat
  have hmul_nnz := nnzCount_matMulNet_le hn hn hn (by norm_num : (0 : ℝ) < 2) hη_pos hη_half
  have hn3 : ((n * n * n : ℕ) : ℝ) = (n : ℝ) ^ 3 := by push_cast; ring
  rw [hn3] at hmul_nnz
  have hstep_le : (nnzCount (matMulNet 2 η n n n) : ℝ) ≤ 2 * cMult * (n : ℝ) ^ 3 * T := by
    have hcn : 0 ≤ cMult * (n : ℝ) ^ 3 := by
      have := cMult_pos; positivity
    calc (nnzCount (matMulNet 2 η n n n) : ℝ)
        ≤ (cMult * (n : ℝ) ^ 3) *
            (Real.logb 2 (1 / η) + Real.logb 2 ((n : ℝ) * Real.sqrt ((n * n : ℕ) : ℝ)) +
              Real.logb 2 (max 1 (2 : ℝ))) := hmul_nnz
      _ ≤ (cMult * (n : ℝ) ^ 3) * (2 * T) := mul_le_mul_of_nonneg_left hlog_le hcn
      _ = 2 * cMult * (n : ℝ) ^ 3 * T := by ring
  have h3i_nn : (0 : ℝ) ≤ 3 * (i : ℝ) := by positivity
  rw [cSq]
  calc (nnzCount (matPowTwoNet ε n i) : ℝ)
      ≤ (3 * (i : ℝ)) * (nnzCount (matMulNet 2 η n n n) : ℝ) := hnnz_cast
    _ ≤ (3 * (i : ℝ)) * (2 * cMult * (n : ℝ) ^ 3 * T) :=
        mul_le_mul_of_nonneg_left hstep_le h3i_nn
    _ = 6 * cMult * (i : ℝ) * (n : ℝ) ^ 3 * T := by ring

/-- Existence of a ReLU neural network approximating the dyadic matrix power $A \mapsto A^{2^i}$
on $\{A \in \mathbb{R}^{n \times n} : \|A\|_2 \le 1 - \delta\}$ within spectral-norm error
$\varepsilon \in (0, 1/4)$ for $\delta \in (0, 1)$, $n \ge 1$, and $i \ge 1$, with input and
output dimensions $n^2$ and depth and $\ell_0$ parameter count controlled by `cSq`. -/
theorem exists_reluNet_matPowTwo {δ ε : ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n * n) (hout : Φ.outDim = n * n),
      (∀ A : Matrix (Fin n) (Fin n) ℝ, ‖A‖ ≤ 1 - δ →
        ‖A ^ (2 ^ i) - matrVec (realizeReluAt Φ hin hout (vecMat A))‖ ≤ ε) ∧
      (Φ.length : ℝ) ≤ cSq * (i : ℝ) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)) ∧
      (nnzCount Φ : ℝ) ≤ cSq * (i : ℝ) * ((n : ℝ) ^ 3) *
        (Real.logb 2 (1 / ε) + Real.logb 2 (n : ℝ) + (i : ℝ)) :=
  ⟨matPowTwoNet ε n i, inDim_matPowTwoNet ε n i, outDim_matPowTwoNet ε n i,
    fun A hA ↦ norm_pow_two_sub_matPowTwoNet_le hn hi hδ.1 hε.1 (le_of_lt hε.2) A hA,
    length_matPowTwoNet_le hn hi hε.1 (le_of_lt hε.2),
    nnzCount_matPowTwoNet_le hn hi hε.1 (le_of_lt hε.2)⟩

end Papers.arxiv_2404_06834
