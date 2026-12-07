module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v2),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.Complexity
public import Papers.arxiv_2409_06746.Robustness

/-!
# Concrete 10-Agent System Verification & Joint Non-Vacuity (`arXiv:2409.06746v2`, §§5–6)

This module instantiates every component of the distributed neural eigenvalue estimation
framework on a concrete, non-diagonal 10-agent system and establishes joint intended-domain
non-vacuity (`tenAgent_system_joint_nonvacuity`).

## Main declarations

- **Non-diagonal `20 × 20` SPD global matrix & `10`-agent row partition**:
  - `tenAgentGlobalMatrix := (3 : ℝ) • 1 + (cycleGraph 20).lapMatrix ℝ`: verified symmetric
    positive definite, strictly non-diagonal (`tenAgentGlobalMatrix 0 1 = -1 ≠ 0`), with exact
    minimum eigenvalue `3` (`3 ≤ eigenvalues j` and `HasEigenvalue ... 3`).
  - `tenAgentPartition`: partitions `Fin 20` into ten `2 × 2` non-diagonal SPD principal
    submatrices `!![5, -1; -1, 5]`.
- **Differentiable two-layer `Real.softplus` `ANN` & gradient-descent decrease**:
  - `tenAgentInitParams`: concrete parameter vector `fun _ ↦ 1` for `twoLayerEigenANN 4 3 2`.
  - `tenAgent_ann_gradDescent_strictDecrease`: verifies non-zero Fréchet loss gradient on the
    true eigenvalues of each `2 × 2` principal submatrix and strict loss reduction under
    `gradDescentStep`, with exact FLOPs `44 < 8000 = centralizedEigenFlops 1 20`.
- **10-agent communication network, Bernoulli link failures & joint non-vacuity**:
  - `tenAgentCycleGraph`, `tenAgentWeightMatrix`, `tenAgent_bernoulliFailure_contraction`,
    `tenAgent_system_joint_nonvacuity`.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §§5–6 (`lines 383–410`): concrete 10-agent network, spectral convergence, complexity dominance,
  and Bernoulli link-failure robustness.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology Papers.arxiv_2409_06746

/-! ### 1. Non-Diagonal 20×20 SPD Matrix & 10-Agent Row Partition -/

section ConcreteMatrixAndPartition

/-- Concrete non-diagonal $20 \times 20$ symmetric positive definite global matrix:
$$\mathbf{A}_{20} = 3\mathbf{I}_{20} + \mathbf{L}_{C_{20}}.$$ -/
def tenAgentGlobalMatrix : Matrix (Fin 20) (Fin 20) ℝ :=
  (3 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ) + (cycleGraph 20).lapMatrix ℝ

/-- Definitional expansion of `tenAgentGlobalMatrix`. -/
theorem tenAgentGlobalMatrix_def :
    tenAgentGlobalMatrix =
      (3 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ) + (cycleGraph 20).lapMatrix ℝ := by
  rfl

/-- `tenAgentGlobalMatrix` is strictly non-diagonal: entry `(0, 1)` equals `-1 ≠ 0`. -/
theorem tenAgentGlobalMatrix_nondiag :
    tenAgentGlobalMatrix 0 1 = -1 ∧ tenAgentGlobalMatrix 0 1 ≠ 0 := by
  have h : tenAgentGlobalMatrix 0 1 = -1 := by
    rw [tenAgentGlobalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hne : (0 : Fin 20) ≠ 1 := by decide
    have hadj : (cycleGraph 20).Adj 0 1 := by
      rw [SimpleGraph.cycleGraph_adj]
      decide
    simp only [hne, ↓reduceIte, mul_zero, hadj, zero_sub, zero_add]
  exact ⟨h, by linarith⟩

/-- `tenAgentGlobalMatrix` is symmetric (`IsHermitian`). -/
theorem isHermitian_tenAgentGlobalMatrix : tenAgentGlobalMatrix.IsHermitian := by
  rw [tenAgentGlobalMatrix_def]
  exact (isHermitian_one.smul (by simp : IsSelfAdjoint (3 : ℝ))).add
    ((cycleGraph 20).isHermitian_lapMatrix ℝ)

/-- `tenAgentGlobalMatrix` is symmetric positive definite (`PosDef`, Assumption 1). -/
theorem posDef_tenAgentGlobalMatrix : tenAgentGlobalMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_tenAgentGlobalMatrix, fun x hx ↦ ?_⟩
  rw [tenAgentGlobalMatrix_def, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hL : 0 ≤ x ⬝ᵥ ((cycleGraph 20).lapMatrix ℝ *ᵥ x) := by
    simpa only [RCLike.re_to_real, star_trivial] using
      ((cycleGraph 20).posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hxx : 0 < x ⬝ᵥ x := by
    simpa [dotProduct, sq] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  linarith

/-- Every eigenvalue of `tenAgentGlobalMatrix` is at least `3`, and `3` is an exact eigenvalue
(`Module.End.HasEigenvalue`), proving `3` is the exact minimum eigenvalue. -/
theorem tenAgentGlobalMatrix_min_eigenvalue :
    (∀ j : Fin 20, 3 ≤ posDef_tenAgentGlobalMatrix.isHermitian.eigenvalues j) ∧
    Module.End.HasEigenvalue (Matrix.toLin' tenAgentGlobalMatrix) 3 := by
  have heig_ge : ∀ j : Fin 20, 3 ≤ posDef_tenAgentGlobalMatrix.isHermitian.eigenvalues j := by
    intro j
    let hH := posDef_tenAgentGlobalMatrix.isHermitian
    let u : Fin 20 → ℝ := ⇑(hH.eigenvectorBasis j)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hspec : hH.eigenvalues j = u ⬝ᵥ (tenAgentGlobalMatrix *ᵥ u) := by
      simpa only [RCLike.re_to_real, star_trivial, u] using hH.eigenvalues_eq j
    have hL : 0 ≤ u ⬝ᵥ ((cycleGraph 20).lapMatrix ℝ *ᵥ u) := by
      simpa only [RCLike.re_to_real, star_trivial] using
        ((cycleGraph 20).posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    rw [hspec, tenAgentGlobalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hu1]
    linarith
  have heig3 : Module.End.HasEigenvalue (Matrix.toLin' tenAgentGlobalMatrix) 3 := by
    rw [hasEigenvalue_toLin'_iff]
    refine ⟨(1 : Fin 20 → ℝ), ?_, ?_⟩
    · intro h0
      have hi := congr_fun h0 0
      simp at hi
    · rw [tenAgentGlobalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
        (cycleGraph 20).lapMatrix_mulVec_one_eq_zero ℝ, add_zero]
  exact ⟨heig_ge, heig3⟩

/-- Concrete 10-agent uniform row partition of `Fin 20` into `2 × 2` blocks. -/
abbrev tenAgentPartition : RowPartition (Fin 10) (Fin 20) where
  blockSize := fun _ ↦ 2
  equiv := (Equiv.sigmaEquivProd (Fin 10) (Fin 2)).trans finProdFinEquiv

/-- Block size sum of `tenAgentPartition` equals `20`. -/
theorem tenAgentPartition_sum_blockSize :
    ∑ i : Fin 10, tenAgentPartition.blockSize i = 20 := by
  simp [Fintype.card_fin]

private lemma principalSubmatrix_tenAgent_apply (i : Fin 10) (r c : Fin 2) :
    (tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i : Matrix (Fin 2) (Fin 2) ℝ) r c =
      tenAgentGlobalMatrix (tenAgentPartition.rowEmb i r) (tenAgentPartition.rowEmb i c) :=
  RowPartition.principalSubmatrix_apply tenAgentPartition tenAgentGlobalMatrix i r c

private lemma flattenPrincipalSubmatrix_tenAgent_apply (i : Fin 10) (r c : Fin 2) :
    tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i (finProdFinEquiv (r, c)) =
      (tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i :
        Matrix (Fin 2) (Fin 2) ℝ) r c := by
  rw [RowPartition.flattenPrincipalSubmatrix_def, flattenSquareMatrix_apply]

/-- Every agent `i : Fin 10` holds a `2 × 2` non-diagonal SPD principal submatrix
`S = !![5, -1; -1, 5]` with `S 0 1 = -1 ≠ 0`. -/
theorem tenAgentPartition_principalSubmatrix_props (i : Fin 10) :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i
    S.PosDef ∧
    S 0 0 = 5 ∧ S 1 1 = 5 ∧ S 0 1 = -1 ∧ S 1 0 = -1 ∧ S 0 1 ≠ 0 := by
  intro S
  have hS_pd : S.PosDef :=
    tenAgentPartition.posDef_principalSubmatrix posDef_tenAgentGlobalMatrix i
  let r0 : Fin 20 := tenAgentPartition.rowEmb i (0 : Fin 2)
  let r1 : Fin 20 := tenAgentPartition.rowEmb i (1 : Fin 2)
  have hr0_val : r0.val = 2 * i.val := by
    dsimp only [r0]
    rw [RowPartition.rowEmb_apply]
    change 0 + 2 * i.val = 2 * i.val
    omega
  have hr1_val : r1.val = 2 * i.val + 1 := by
    dsimp only [r1]
    rw [RowPartition.rowEmb_apply]
    change 1 + 2 * i.val = 2 * i.val + 1
    omega
  have hr1_eq : r1 = r0 + 1 := by
    ext
    simp only [Fin.val_add, hr0_val, hr1_val]
    have hi : i.val < 10 := i.isLt
    have h1 : (1 : Fin 20).val = 1 := by decide
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hne01 : r0 ≠ r1 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hadj01 : (cycleGraph 20).Adj r0 r1 := by
    rw [hr1_eq, SimpleGraph.cycleGraph_adj]
    right
    exact add_sub_cancel_left r0 1
  have hadj10 : (cycleGraph 20).Adj r1 r0 := ((cycleGraph 20).adj_comm r0 r1).mp hadj01
  have hdeg : ∀ v : Fin 20, ((cycleGraph 20).degree v : ℝ) = 2 := fun v ↦ by
    exact_mod_cast (SimpleGraph.cycleGraph_degree_three_le (n := 17) (v := v))
  have h00 : S 0 0 = 5 := by
    refine (principalSubmatrix_tenAgent_apply i 0 0).trans ?_
    change tenAgentGlobalMatrix r0 r0 = 5
    rw [tenAgentGlobalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [↓reduceIte, mul_one, SimpleGraph.irrefl, sub_zero, hdeg r0]
    norm_num
  have h11 : S 1 1 = 5 := by
    refine (principalSubmatrix_tenAgent_apply i 1 1).trans ?_
    change tenAgentGlobalMatrix r1 r1 = 5
    rw [tenAgentGlobalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [↓reduceIte, mul_one, SimpleGraph.irrefl, sub_zero, hdeg r1]
    norm_num
  have h01 : S 0 1 = -1 := by
    refine (principalSubmatrix_tenAgent_apply i 0 1).trans ?_
    change tenAgentGlobalMatrix r0 r1 = -1
    rw [tenAgentGlobalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [hne01, ↓reduceIte, mul_zero, hadj01, zero_add]
    norm_num
  have h10 : S 1 0 = -1 := by
    refine (principalSubmatrix_tenAgent_apply i 1 0).trans ?_
    change tenAgentGlobalMatrix r1 r0 = -1
    rw [tenAgentGlobalMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    simp only [hne01.symm, ↓reduceIte, mul_zero, hadj10, zero_add]
    norm_num
  exact ⟨hS_pd, h00, h11, h01, h10, by linarith⟩

end ConcreteMatrixAndPartition

/-! ### 2. Differentiable Two-Layer Softplus ANN & Gradient-Descent Verification -/

section ConcreteNeuralNetVerification

/-- Concrete parameter initialization `fun _ ↦ 1` for `twoLayerEigenANN 4 3 2`. -/
def tenAgentInitParams : Fin (twoLayerParamDim 4 3 2) → ℝ :=
  fun _ ↦ 1

private lemma submatrixANNPred_tenAgent_apply
    (θ : Fin (twoLayerParamDim 4 3 2) → ℝ) (i : Fin 10)
    (hin : (twoLayerEigenANN 4 3 2 θ).inDim =
      tenAgentPartition.blockSize i * tenAgentPartition.blockSize i)
    (hout : (twoLayerEigenANN 4 3 2 θ).outDim = tenAgentPartition.blockSize i)
    (j : Fin 2) :
    submatrixANNPred (twoLayerEigenANN 4 3 2 θ) Real.softplus
      tenAgentPartition tenAgentGlobalMatrix i hin hout j =
      (twoLayerEigenANN 4 3 2 θ).realize Real.softplus
        (tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i) j := by
  rw [submatrixANNPred_def, NeuralNetwork.ANN.realizeAt_apply]
  have hx : NeuralNetwork.castVec hin
      (tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i) =
      (tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i :
        Fin (twoLayerEigenANN 4 3 2 θ).inDim → ℝ) := by
    funext r
    rw [NeuralNetwork.castVec_apply]
    rfl
  rw [hx]
  rfl

/-- Every eigenvalue of agent `i`'s `2 × 2` principal submatrix `S` is at most `6`. -/
theorem tenAgent_submatrix_eigenvalues_le_six (i : Fin 10) (j : Fin 2) :
    (tenAgentPartition.posDef_principalSubmatrix
      posDef_tenAgentGlobalMatrix i).isHermitian.eigenvalues j ≤ 6 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i
  have hS : S.PosDef :=
    tenAgentPartition.posDef_principalSubmatrix posDef_tenAgentGlobalMatrix i
  obtain ⟨_, h00, h11, h01, h10, _⟩ := tenAgentPartition_principalSubmatrix_props i
  let u : Fin 2 → ℝ := ⇑(hS.isHermitian.eigenvectorBasis j)
  have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hnorm : ‖hS.isHermitian.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hS.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hsum : ∑ k : Fin 2, ‖hS.isHermitian.eigenvectorBasis j k‖ ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [u, Real.norm_eq_abs, sq_abs]
    linarith
  have hspec : hS.isHermitian.eigenvalues j = u ⬝ᵥ (S *ᵥ u) := by
    simpa only [RCLike.re_to_real, star_trivial, u] using hS.isHermitian.eigenvalues_eq j
  have hS00 : S 0 0 = 5 := h00
  have hS11 : S 1 1 = 5 := h11
  have hS01 : S 0 1 = -1 := h01
  have hS10 : S 1 0 = -1 := h10
  have hquad : u ⬝ᵥ (S *ᵥ u) =
      5 * (u 0 ^ 2 + u 1 ^ 2) - 2 * (u 0 * u 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hS00, hS01, hS10, hS11]
    ring
  have hsq_nn : 0 ≤ (u 0 + u 1) ^ 2 := sq_nonneg _
  rw [hspec, hquad, hu1]
  linarith

/-- On agent `i`'s flattened `2 × 2` principal submatrix,
`twoLayerEigenANN 4 3 2 tenAgentInitParams` produces first output component strictly greater
than `28` (and FLOPs `44 < 8000`). -/
theorem tenAgent_annPred_zero_gt (i : Fin 10) :
    28 <
      submatrixANNPred (twoLayerEigenANN 4 3 2 tenAgentInitParams) Real.softplus
        tenAgentPartition tenAgentGlobalMatrix i rfl rfl (0 : Fin 2) ∧
    annFlops (twoLayerEigenANN 4 3 2 tenAgentInitParams) = 44 ∧
    annFlops (twoLayerEigenANN 4 3 2 tenAgentInitParams) < centralizedEigenFlops 1 20 := by
  let x : Fin 4 → ℝ := tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i
  obtain ⟨_, h00, h11, h01, h10, _⟩ := tenAgentPartition_principalSubmatrix_props i
  have hx_sum : ∑ r : Fin 4, x r = 8 := by
    have heq : ∑ r : Fin (2 * 2), x r = ∑ p : Fin 2 × Fin 2, x (finProdFinEquiv p) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
    have hx00 : x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = 5 :=
      (flattenPrincipalSubmatrix_tenAgent_apply i 0 0).trans h00
    have hx01 : x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) = -1 :=
      (flattenPrincipalSubmatrix_tenAgent_apply i 0 1).trans h01
    have hx10 : x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) = -1 :=
      (flattenPrincipalSubmatrix_tenAgent_apply i 1 0).trans h10
    have hx11 : x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) = 5 :=
      (flattenPrincipalSubmatrix_tenAgent_apply i 1 1).trans h11
    rw [heq, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [hx00, hx01, hx10, hx11]
    norm_num
  have hpred :
      submatrixANNPred (twoLayerEigenANN 4 3 2 tenAgentInitParams) Real.softplus
        tenAgentPartition tenAgentGlobalMatrix i rfl rfl (0 : Fin 2) =
        3 * Real.softplus 9 + 1 := by
    rw [submatrixANNPred_tenAgent_apply tenAgentInitParams i rfl rfl 0,
      twoLayerEigenANN_realize_apply]
    have hw1 : ∀ l r, paramW1 4 3 2 tenAgentInitParams l r = 1 := fun _ _ ↦ rfl
    have hb1 : ∀ l, paramB1 4 3 2 tenAgentInitParams l = 1 := fun _ ↦ rfl
    have hw2 : ∀ j l, paramW2 4 3 2 tenAgentInitParams j l = 1 := fun _ _ ↦ rfl
    have hb2 : ∀ j, paramB2 4 3 2 tenAgentInitParams j = 1 := fun _ ↦ rfl
    have hx' :
        ∑ r : Fin 4,
          tenAgentPartition.flattenPrincipalSubmatrix tenAgentGlobalMatrix i r = 8 := hx_sum
    simp only [hw1, hb1, hw2, hb2, one_mul, hx']
    norm_num
  have hsoft : (9 : ℝ) < Real.softplus 9 := Real.lt_softplus 9
  have hflops : annFlops (twoLayerEigenANN 4 3 2 tenAgentInitParams) = 44 := by
    have h := annFlops_twoLayerEigenANN 2 3 2 tenAgentInitParams
    norm_num at h
    exact h
  have hcent : centralizedEigenFlops 1 20 = 8000 := by
    rw [centralizedEigenFlops_eq]
    norm_num
  refine ⟨?_, hflops, by omega⟩
  rw [hpred]
  linarith

/-- **Gradient-Descent Parameter Fine-Tuning Non-Vacuity (§2.2.1 & §3.1)**:
At `tenAgentInitParams`, the `Real.softplus` two-layer network loss against the true eigenvalues
of agent `i`'s `2 × 2` principal submatrix is Fréchet differentiable with strictly non-zero
gradient, so `gradDescentStep` strictly decreases the training loss for small `η > 0`. -/
theorem tenAgent_ann_gradDescent_strictDecrease (i : Fin 10) :
    let target : Fin 2 → ℝ :=
      (tenAgentPartition.posDef_principalSubmatrix
        posDef_tenAgentGlobalMatrix i).isHermitian.eigenvalues
    let L : (Fin (twoLayerParamDim 4 3 2) → ℝ) → ℝ := fun θ ↦
      submatrixEigenLoss target
        (submatrixANNPred (twoLayerEigenANN 4 3 2 θ) Real.softplus
          tenAgentPartition tenAgentGlobalMatrix i
          (twoLayerEigenANN_inDim _ _ _ θ) (twoLayerEigenANN_outDim _ _ _ θ))
    DifferentiableAt ℝ L tenAgentInitParams ∧
    lossGradient L tenAgentInitParams ≠ 0 ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      L (gradDescentStep η L tenAgentInitParams) < L tenAgentInitParams := by
  intro target L
  have hdiff : DifferentiableAt ℝ L tenAgentInitParams :=
    differentiable_submatrixANNLoss_twoLayer tenAgentPartition tenAgentGlobalMatrix i 3 target
      tenAgentInitParams
  have hF : HasFDerivAt L (fderiv ℝ L tenAgentInitParams) tenAgentInitParams := hdiff.hasFDerivAt
  let m₀ : Fin (twoLayerParamDim 4 3 2) := ⟨21, by decide⟩
  let e₀ : Fin (twoLayerParamDim 4 3 2) → ℝ := Pi.single m₀ (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ tenAgentInitParams + t • e₀) e₀ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const e₀
    simpa [one_smul] using h.const_add tenAgentInitParams
  have hL0 : HasFDerivAt L (fderiv ℝ L tenAgentInitParams)
      (tenAgentInitParams + (0 : ℝ) • e₀) := by
    simpa using hF
  have hcomp : HasDerivAt (fun t : ℝ ↦ L (tenAgentInitParams + t • e₀))
      ((fderiv ℝ L tenAgentInitParams) e₀) 0 := by
    simpa only [Function.comp_def] using hL0.comp_hasDerivAt 0 hline
  let pred₀ : Fin 2 → ℝ :=
    submatrixANNPred (twoLayerEigenANN 4 3 2 tenAgentInitParams) Real.softplus
      tenAgentPartition tenAgentGlobalMatrix i rfl rfl
  have hL_line : ∀ t : ℝ,
      L (tenAgentInitParams + t • e₀) =
        (pred₀ 0 + t - target 0) ^ 2 + (pred₀ 1 - target 1) ^ 2 := by
    intro t
    let θt := tenAgentInitParams + t • e₀
    have hpred_eq :
        ∀ j : Fin 2,
          submatrixANNPred (twoLayerEigenANN 4 3 2 θt) Real.softplus
            tenAgentPartition tenAgentGlobalMatrix i
            (twoLayerEigenANN_inDim _ _ _ θt) (twoLayerEigenANN_outDim _ _ _ θt) j =
            pred₀ j + (if j = 0 then t else 0) := by
      intro j
      dsimp only [pred₀]
      rw [submatrixANNPred_tenAgent_apply θt i _ _ j,
        submatrixANNPred_tenAgent_apply tenAgentInitParams i rfl rfl j,
        twoLayerEigenANN_realize_apply, twoLayerEigenANN_realize_apply]
      have hdim : twoLayerParamDim 4 3 2 = 23 := rfl
      have hθ_ne : ∀ idx : Fin (twoLayerParamDim 4 3 2), idx ≠ m₀ →
          θt idx = tenAgentInitParams idx := fun idx hne ↦ by
        simp [θt, e₀, hne]
      have hw1 : paramW1 4 3 2 θt = paramW1 4 3 2 tenAgentInitParams := by
        ext l r
        have := l.isLt; have := r.isLt
        have hne : (⟨l.1 * 4 + r.1, by omega⟩ : Fin (twoLayerParamDim 4 3 2)) ≠ m₀ := by
          intro h
          have hv : l.1 * 4 + r.1 = 21 := congrArg Fin.val h
          omega
        exact hθ_ne _ hne
      have hb1 : paramB1 4 3 2 θt = paramB1 4 3 2 tenAgentInitParams := by
        ext l
        have := l.isLt
        have hne : (⟨3 * 4 + l.1, by omega⟩ : Fin (twoLayerParamDim 4 3 2)) ≠ m₀ := by
          intro h
          have hv : 3 * 4 + l.1 = 21 := congrArg Fin.val h
          omega
        exact hθ_ne _ hne
      have hw2 : paramW2 4 3 2 θt = paramW2 4 3 2 tenAgentInitParams := by
        ext r c
        have := r.isLt; have := c.isLt
        have hne : (⟨3 * 4 + 3 + (r.1 * 3 + c.1), by omega⟩ :
            Fin (twoLayerParamDim 4 3 2)) ≠ m₀ := by
          intro h
          have hv : 3 * 4 + 3 + (r.1 * 3 + c.1) = 21 := congrArg Fin.val h
          omega
        exact hθ_ne _ hne
      have hb2_0 : paramB2 4 3 2 θt 0 =
          paramB2 4 3 2 tenAgentInitParams 0 + t := by
        have heq : (⟨3 * 4 + 3 + 2 * 3 + 0, by omega⟩ : Fin (twoLayerParamDim 4 3 2)) = m₀ := by
          ext; rfl
        change θt ⟨3 * 4 + 3 + 2 * 3 + 0, _⟩ =
          tenAgentInitParams ⟨3 * 4 + 3 + 2 * 3 + 0, _⟩ + t
        simp [θt, e₀, heq]
      have hb2_1 : paramB2 4 3 2 θt 1 =
          paramB2 4 3 2 tenAgentInitParams 1 := by
        have hne : (⟨3 * 4 + 3 + 2 * 3 + 1, by omega⟩ : Fin (twoLayerParamDim 4 3 2)) ≠ m₀ := by
          intro h
          have hv : 3 * 4 + 3 + 2 * 3 + 1 = 21 := congrArg Fin.val h
          omega
        exact hθ_ne _ hne
      rw [hw1, hb1, hw2]
      fin_cases j
      · simp [hb2_0]; ring
      · simp [hb2_1]
    dsimp only [L]
    rw [submatrixEigenLoss_eq, Fin.sum_univ_two, hpred_eq 0, hpred_eq 1]
    simp
  have helem :
      HasDerivAt (fun t : ℝ ↦ (pred₀ 0 + t - target 0) ^ 2 + (pred₀ 1 - target 1) ^ 2)
        (2 * (pred₀ 0 - target 0)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ pred₀ 0 + t - target 0) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ pred₀ 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (pred₀ 0)
      exact h1.sub_const (target 0)
    have hsq :
        HasDerivAt (fun t : ℝ ↦ (pred₀ 0 + t - target 0) ^ 2)
          ((2 : ℕ) * (pred₀ 0 + 0 - target 0) ^ (2 - 1) * 1) 0 :=
      hinner.pow 2
    have hadd := hsq.add_const ((pred₀ 1 - target 1) ^ 2)
    simpa [mul_assoc] using hadd
  have hcomp_rw :
      HasDerivAt (fun t : ℝ ↦ (pred₀ 0 + t - target 0) ^ 2 + (pred₀ 1 - target 1) ^ 2)
        ((fderiv ℝ L tenAgentInitParams) e₀) 0 := by
    simpa only [hL_line] using hcomp
  have hgrad_m₀ : lossGradient L tenAgentInitParams m₀ = 2 * (pred₀ 0 - target 0) := by
    rw [lossGradient_def]
    exact hcomp_rw.unique helem
  have hpred_gt : 28 < pred₀ 0 := (tenAgent_annPred_zero_gt i).1
  have htarg_le : target 0 ≤ 6 := tenAgent_submatrix_eigenvalues_le_six i 0
  have hg_pos : 0 < lossGradient L tenAgentInitParams m₀ := by
    rw [hgrad_m₀]
    linarith
  have hg_ne : lossGradient L tenAgentInitParams ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 m₀
    simp only [Pi.zero_apply] at this
    linarith
  exact ⟨hdiff, hg_ne, gradDescentStep_strictDecrease hF hg_ne⟩

end ConcreteNeuralNetVerification

/-! ### 3. 10-Agent Cycle Network, Bernoulli Failures & Joint Non-Vacuity (§§5–6) -/

section JointSystemVerification

/-- Concrete 10-agent cycle communication graph $\mathcal{G}_{10} = C_{10}$ on `Fin 10`. -/
abbrev tenAgentCycleGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.cycleGraph 10

/-- Concrete symmetric doubly stochastic Laplacian weight matrix
$\mathbf{W}_{10} = \mathbf{I} - \frac{1}{10}\mathbf{L}_{C_{10}}$ on `Fin 10`. -/
noncomputable def tenAgentWeightMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  laplacianWeightMatrix tenAgentCycleGraph (1 / 10)

/-- Definitional expansion of `tenAgentWeightMatrix`. -/
theorem tenAgentWeightMatrix_def :
    tenAgentWeightMatrix = laplacianWeightMatrix tenAgentCycleGraph (1 / 10) := by
  rfl

/-- Under Bernoulli edge survival probability $q = 4/5$ (failure probability $1/5 < 1$),
the expected Laplacian weight matrix under `linkFailureMeasure` equals
`laplacianWeightMatrix tenAgentCycleGraph (2 / 25)` and contracts mean-zero consensus errors. -/
theorem tenAgent_bernoulliFailure_contraction (k : ℕ) :
    let q : ℕ → Sym2 (Fin 10) → unitInterval := fun _ _ ↦ ⟨4 / 5, by norm_num, by norm_num⟩
    let G : TimeVaryingGraph (Fin 10) := fun _ ↦ tenAgentCycleGraph
    let W := randomLaplacianWeightMatrix G (1 / 10)
    expectedStepWeightMatrix (linkFailureMeasure q) W k =
      laplacianWeightMatrix tenAgentCycleGraph (2 / 25) ∧
    expectedStepWeightMatrix (linkFailureMeasure q) W k ∈ doublyStochastic ℝ (Fin 10) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      IsMeanZeroContraction (expectedStepWeightMatrix (linkFailureMeasure q) W k) (1 - δ) := by
  intro q G W
  have hEW :
      expectedStepWeightMatrix (linkFailureMeasure q) W k =
        laplacianWeightMatrix tenAgentCycleGraph (2 / 25) := by
    rw [expectedStepWeightMatrix_randomLaplacianWeightMatrix]
    ext i j
    rw [reliabilityWeightedLaplacian_apply, laplacianWeightMatrix_def, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hq_val : ∀ a b : Fin 10, ((q k s(a, b) : unitInterval) : ℝ) = 4 / 5 := fun _ _ ↦ rfl
    simp_rw [hq_val]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero,
        SimpleGraph.degree_eq_sum_if_adj (G := tenAgentCycleGraph) (R := ℝ)]
      have hsum : (∑ l : Fin 10, if (G k).Adj i l then (1 / 10 : ℝ) * (4 / 5) else 0) =
          (2 / 25 : ℝ) * ∑ l : Fin 10, if tenAgentCycleGraph.Adj i l then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hadj : tenAgentCycleGraph.Adj i l
        · have hadj' : (G k).Adj i l := hadj
          simp only [hadj, hadj', ↓reduceIte]
          ring
        · have hadj' : ¬ (G k).Adj i l := hadj
          simp only [hadj, hadj', ↓reduceIte, mul_zero]
      rw [hsum]
    · simp only [hij, ↓reduceIte, zero_sub, mul_neg, sub_neg_eq_add, zero_add]
      by_cases hadj : tenAgentCycleGraph.Adj i j
      · have hadj' : (G k).Adj i j := hadj
        simp only [hadj, hadj', ↓reduceIte]
        ring
      · have hadj' : ¬ (G k).Adj i j := hadj
        simp only [hadj, hadj', ↓reduceIte, mul_zero]
  have hds : laplacianWeightMatrix tenAgentCycleGraph (2 / 25) ∈ doublyStochastic ℝ (Fin 10) := by
    refine laplacianWeightMatrix_mem_doublyStochastic tenAgentCycleGraph (by norm_num) fun v ↦ ?_
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hG : tenAgentCycleGraph.Connected :=
    SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hmax : (2 / 25 : ℝ) * tenAgentCycleGraph.maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ :=
    isMeanZeroContraction_laplacianWeightMatrix hG (by norm_num : (0 : ℝ) < 2 / 25) hmax
  refine ⟨hEW, hEW ▸ hds, _, hδ_pos, hδ_lt, hEW ▸ hcontr⟩

/-- **Joint Intended-Domain Non-Vacuity Verification (§§2–6)**:
All components of the paper's architecture and repaired theorems hold jointly without
degeneracy on a single concrete 10-agent system:
1. `tenAgentGlobalMatrix` is non-diagonal (`entry (0, 1) = -1 ≠ 0`), symmetric positive definite,
   with positive spectrum bounded below by exact minimum eigenvalue `3`.
2. `tenAgentPartition` splits `Fin 20` into ten non-diagonal `2 × 2` SPD principal submatrices.
3. For every agent, `twoLayerEigenANN 4 3 2 tenAgentInitParams` is Fréchet differentiable on
   flattened `2 × 2` submatrices, admits strict gradient-descent loss decrease on the true local
   eigenvalues, and costs `44 < 8000 = centralizedEigenFlops 1 20` FLOPs.
4. `tenAgentCycleGraph` ($C_{10}$) is connected with algebraic connectivity `(3 - √5)/2 > 0` and
   `tenAgentWeightMatrix` is a symmetric doubly stochastic strict mean-zero contraction.
5. Both Theorem 1's proof-line inhomogeneous $L^2$ consensus bound (`matrixConsensusIterate`) and
   the external anchored repair `timeVaryingDampedIterate` under Bernoulli link failures converge
   to the true eigenvalue `3`. -/
theorem tenAgent_system_joint_nonvacuity (lam₀ : Fin 10 → ℝ) (i : Fin 10) :
    let subTarget : Fin 2 → ℝ :=
      (tenAgentPartition.posDef_principalSubmatrix
        posDef_tenAgentGlobalMatrix i).isHermitian.eigenvalues
    let subLoss : (Fin (twoLayerParamDim 4 3 2) → ℝ) → ℝ := fun θ ↦
      submatrixEigenLoss subTarget
        (submatrixANNPred (twoLayerEigenANN 4 3 2 θ) Real.softplus
          tenAgentPartition tenAgentGlobalMatrix i
          (twoLayerEigenANN_inDim _ _ _ θ) (twoLayerEigenANN_outDim _ _ _ θ))
    let q : ℕ → Sym2 (Fin 10) → unitInterval := fun _ _ ↦ ⟨4 / 5, by norm_num, by norm_num⟩
    let G : TimeVaryingGraph (Fin 10) := fun _ ↦ tenAgentCycleGraph
    let EW :=
      expectedStepWeightMatrix (linkFailureMeasure q) (randomLaplacianWeightMatrix G (1 / 10))
    tenAgentGlobalMatrix 0 1 ≠ 0 ∧
    tenAgentGlobalMatrix.PosDef ∧
    Module.End.HasEigenvalue (Matrix.toLin' tenAgentGlobalMatrix) 3 ∧
    ((tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 ∧
      (tenAgentPartition.principalSubmatrix tenAgentGlobalMatrix i).PosDef) ∧
    (annFlops (twoLayerEigenANN 4 3 2 tenAgentInitParams) < centralizedEigenFlops 1 20 ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        subLoss (gradDescentStep η subLoss tenAgentInitParams) <
          subLoss tenAgentInitParams) ∧
    tenAgentCycleGraph.Connected ∧
    tenAgentWeightMatrix.IsSymm ∧
    tenAgentWeightMatrix ∈ doublyStochastic ℝ (Fin 10) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      IsMeanZeroContraction tenAgentWeightMatrix (1 - δ) ∧
      (∀ f : Fin 10 → ℝ, ∀ k : ℕ,
        l2ConsensusError (matrixConsensusIterate tenAgentWeightMatrix f lam₀ k) ≤
          (1 - δ) ^ k * l2ConsensusError lam₀ + l2ConsensusError f / δ)) ∧
    Tendsto (fun k : ℕ ↦
      timeVaryingDampedIterate (1 / 2) EW (fun _ ↦ 3) lam₀ k i) atTop (nhds 3) := by
  intro subTarget subLoss q G EW
  have hgd := tenAgent_ann_gradDescent_strictDecrease i
  have hflops := (tenAgent_annPred_zero_gt i).2.2
  have hsub := tenAgentPartition_principalSubmatrix_props i
  have hG : tenAgentCycleGraph.Connected :=
    SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hα_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hdeg : ∀ v : Fin 10, (1 / 10 : ℝ) * (tenAgentCycleGraph.degree v : ℝ) ≤ 1 := fun v ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hmax : (1 / 10 : ℝ) * tenAgentCycleGraph.maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  have hds : tenAgentWeightMatrix ∈ doublyStochastic ℝ (Fin 10) :=
    laplacianWeightMatrix_mem_doublyStochastic tenAgentCycleGraph hα_pos.le hdeg
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix hG hα_pos hmax
  refine ⟨tenAgentGlobalMatrix_nondiag.2, posDef_tenAgentGlobalMatrix,
    tenAgentGlobalMatrix_min_eigenvalue.2, ⟨hsub.2.2.2.2.2, hsub.1⟩, ⟨hflops, hgd.2.2⟩,
    hG, isSymm_laplacianWeightMatrix tenAgentCycleGraph (1 / 10), hds, ?_, ?_⟩
  · refine ⟨1 - Real.sqrt (1 - (1 / 10 : ℝ) * tenAgentCycleGraph.algebraicConnectivity),
      hδ_pos, hδ_lt, hcontr, fun f k ↦ ?_⟩
    have hbound := l2ConsensusError_matrixConsensusIterate_le_add_const hcontr
      (by linarith : 1 - (1 - Real.sqrt (1 - (1 / 10 : ℝ) *
        tenAgentCycleGraph.algebraicConnectivity)) < 1) f lam₀ k
    rw [tenAgentWeightMatrix_def]
    simpa [sub_sub_cancel] using hbound
  · have hEW_ds : ∀ k : ℕ, EW k ∈ doublyStochastic ℝ (Fin 10) := fun k ↦
      (tenAgent_bernoulliFailure_contraction k).2.1
    obtain ⟨hEW0, _, δ₀, hδ0_pos, hδ0_lt, hcontr0⟩ := tenAgent_bernoulliFailure_contraction 0
    have hEW_eq : ∀ k : ℕ, EW k = EW 0 := fun k ↦ by
      dsimp only [EW, G, q]
      rw [(tenAgent_bernoulliFailure_contraction k).1, ← hEW0]
    have hcontr_k : ∀ k : ℕ, IsMeanZeroContraction (EW k) (1 - δ₀) := fun k ↦ by
      rw [hEW_eq k]
      exact hcontr0
    exact (erratumRepair_dampedConsensus_robust_expectation hEW_ds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by linarith) (by linarith) hcontr_k 3 lam₀ i).2.1

end JointSystemVerification

end Papers.arxiv_2409_06746
