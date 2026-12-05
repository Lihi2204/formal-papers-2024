module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeightedProjection
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Primal-Dual Carriers, Random Graph Incidence, and Augmented Lagrangian Equivalence

This module formalizes the Euclidean primal-dual carriers, consensus centering geometry,
Kronecker-lifted oriented graph incidence, binary edge-coordinate sparsification masks, independent
per-agent data distributions, and the stochastic/expected augmented Lagrangian saddle-point and KKT
theory for decentralized optimization over random time-varying networks on
`EuclideanSpace ℝ (Fin n × Fin d)` using canonical `Matrix.toEuclideanLin`, `Matrix.toEuclideanCLM`,
`Matrix.weightedInner`, `ContinuousLinearMap.weightedNormSq`, and Mathlib `MatrixOrder` carriers
under standard Lean axioms.

## Main declarations

- **Euclidean primal/dual carriers, matrix bridges, and consensus projection**:
  `LocalVec`, `NetVec`, `agentBlock`, `ofAgentBlocks`, `toEuclideanLin_mul`,
  `inner_toEuclideanLin_right`, `integral_toEuclideanLin`, `integral_euclideanSpace_apply`,
  `integrable_euclideanSpace_of_coord`, `hasFDerivAt_matWeightedNormSq`,
  `matrix_smul_le_smul_of_nonneg`, `consensusMat`, `netAvg`, `oneTensor`,
  `toEuclideanLin_kronecker_one_apply`.
- **Graph incidence lift, random binary masks, and edgewise consensus equivalence**:
  `liftIncidence`, `graphIncidence`, `forall_adj_agentBlock_eq_iff_consensus`, `maskDiag`,
  `IsBinaryMask`, `randIncidence`, `edgeCoordMask`, `agentBlock_graphIncidence_randIncidence`,
  `toEuclideanLin_maskDiag_mul_eq_zero_iff`,
  `toEuclideanLin_expected_graphIncidence_eq_zero_iff_consensus`,
  `adj_agentBlock_eq_iff_expected_graphIncidence_eq_zero`.
- **Independent per-agent data distributions, stochastic augmented Lagrangian, and KKT/saddle
  theory**: `integrable_eval_pi`, `integral_eval_pi`, `globalObj`, `globalGrad`, `stackedGrad`,
  `stackedStocGrad`, `integrable_stackedStocGrad`, `integral_stackedStocGrad_eq_stackedGrad`,
  `stocAugLag`, `augLag`, `integral_stocAugLag_eq_augLag`, `hasFDerivAt_augLag_fst`,
  `hasFDerivAt_augLag_snd`, `IsAugLagSaddlePoint`, `augLag_kkt_iff_consensus_stationary`,
  `IsAugLagSaddlePoint.consensus_and_isMin_globalObj`,
  `IsAugLagSaddlePoint.primal_dual_stationary`, `IsAugLagSaddlePoint.kkt_stationary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 1: `LocalVec`, `NetVec`, `agentBlock`,
  `ofAgentBlocks`, `consensusMat`, `netAvg`, `oneTensor`,
  `forall_adj_agentBlock_eq_iff_consensus`, `globalObj`, `globalGrad`.
- Section 2: `liftIncidence`, `graphIncidence`,
  `maskDiag`, `IsBinaryMask`, `randIncidence`, `edgeCoordMask`,
  `agentBlock_graphIncidence_randIncidence`,
  `adj_agentBlock_eq_iff_expected_graphIncidence_eq_zero`, `stackedGrad`, `stackedStocGrad`,
  `stocAugLag`, `augLag`, `integral_stocAugLag_eq_augLag`, `hasFDerivAt_augLag_fst`,
  `hasFDerivAt_augLag_snd`, `IsAugLagSaddlePoint`, `augLag_kkt_iff_consensus_stationary`,
  `IsAugLagSaddlePoint.consensus_and_isMin_globalObj`, `IsAugLagSaddlePoint.kkt_stationary`.

## Formalization Notes

- In Section 2 (`\label{eq:local-compute}`, line 388, repeated in `\label{eq:fspda-sa}` and
  `\label{eq:fspda-vr}`), the neighborhood aggregation of
  $\mathbf{A}^\top \mathbf{A}(\xi)\mathbf{x}$ is written with sign
  $\sum_{j \in \mathcal{N}_i(\xi)} \mathbf{C}_{ij}(\xi)(\mathbf{x}_j - \mathbf{x}_i)$, which
  equals $-\big[\mathbf{A}^\top \mathbf{A}(\xi)\mathbf{x}\big]_i$; the positive semidefinite
  action $\big[\mathbf{A}^\top \mathbf{A}(\xi)\mathbf{x}\big]_i$ is
  $\sum_{j \in \mathcal{N}_i(\xi)} \mathbf{C}_{ij}(\xi)(\mathbf{x}_i - \mathbf{x}_j) =
  -\sum_{j \in \mathcal{N}_i(\xi)} \mathbf{C}_{ij}(\xi)(\mathbf{x}_j - \mathbf{x}_i)$
  (matching $-\gamma \mathbf{A}^\top \mathbf{A}(\xi)\mathbf{x}$ in `\label{eq:stoc-grad}` and
  all convergence proofs; see `fspdaSa_literal_eq8b_counterexample` in `Algorithms`). Both forms
  and their sign relation are proved in `agentBlock_graphIncidence_randIncidence`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Euclidean Primal/Dual Carriers, Matrix Bridges, and Consensus Projection -/

/-- Local decision space $\mathbb{R}^d$ of an individual agent. -/
abbrev LocalVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Stacked network primal decision space $\mathbb{R}^{nd}$ across $n$ agents. -/
abbrev NetVec (n d : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin d)

/-- Extracts the $i$-th agent's $d$-dimensional block $\mathbf{x}_i \in \mathbb{R}^d$. -/
def agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ x (i, k)

theorem agentBlock_def {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock x i = (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ x (i, k) := rfl
@[simp, grind =] theorem agentBlock_apply {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d))
    (i : Fin n) (k : Fin d) : agentBlock x i k = x (i, k) := rfl

/-- Assembles $n$ local vectors $b_i \in \mathbb{R}^d$ into $\mathbb{R}^{nd}$. -/
def ofAgentBlocks {n d : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  (WithLp.equiv 2 (Fin n × Fin d → ℝ)).symm fun p ↦ b p.1 p.2

theorem ofAgentBlocks_def {n d : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks b = (WithLp.equiv 2 (Fin n × Fin d → ℝ)).symm fun p ↦ b p.1 p.2 := rfl
@[simp, grind =] theorem ofAgentBlocks_apply {n d : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin n × Fin d) : ofAgentBlocks b p = b p.1 p.2 := rfl
@[simp] theorem agentBlock_ofAgentBlocks {n d : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : agentBlock (ofAgentBlocks b) i = b i := by ext k; rfl
@[simp] theorem ofAgentBlocks_agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ofAgentBlocks (agentBlock x) = x := by ext ⟨i, k⟩; rfl
theorem netVec_ext_agentBlock {n d : ℕ} {x y : EuclideanSpace ℝ (Fin n × Fin d)}
    (h : ∀ i : Fin n, agentBlock x i = agentBlock y i) : x = y := by
  ext ⟨i, k⟩; exact congr_fun (congrArg WithLp.ofLp (h i)) k

@[simp] theorem agentBlock_zero {n d : ℕ} (i : Fin n) :
    agentBlock (0 : EuclideanSpace ℝ (Fin n × Fin d)) i = 0 := by ext k; rfl
@[simp] theorem agentBlock_add {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (x + y) i = agentBlock x i + agentBlock y i := by ext k; rfl
@[simp] theorem agentBlock_sub {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (x - y) i = agentBlock x i - agentBlock y i := by ext k; rfl
@[simp] theorem agentBlock_neg {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (-x) i = -agentBlock x i := by ext k; rfl
@[simp] theorem agentBlock_smul {n d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (i : Fin n) : agentBlock (c • x) i = c • agentBlock x i := by ext k; rfl

theorem agentBlock_sum {ι : Type*} {n d : ℕ} (s : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (∑ a ∈ s, x a) i = ∑ a ∈ s, agentBlock (x a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem ofAgentBlocks_zero {n d : ℕ} :
    ofAgentBlocks (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by ext ⟨i, k⟩; rfl
@[simp] theorem ofAgentBlocks_add {n d : ℕ} (a b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (a + b) = ofAgentBlocks a + ofAgentBlocks b := by ext ⟨i, k⟩; rfl
@[simp] theorem ofAgentBlocks_sub {n d : ℕ} (a b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (a - b) = ofAgentBlocks a - ofAgentBlocks b := by ext ⟨i, k⟩; rfl
@[simp] theorem ofAgentBlocks_smul {n d : ℕ} (c : ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofAgentBlocks (c • a) = c • ofAgentBlocks a := by ext ⟨i, k⟩; rfl

private def agentBlockCLM {n d : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ agentBlock x i, map_add' := fun x y ↦ agentBlock_add x y i,
      map_smul' := fun c x ↦ agentBlock_smul c x i }

theorem inner_eq_sum_agentBlock {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    inner ℝ x y = ∑ i : Fin n, inner ℝ (agentBlock x i) (agentBlock y i) := by
  simp_rw [PiLp.inner_apply, Fintype.sum_prod_type, agentBlock_apply]
theorem norm_sq_eq_sum_agentBlock {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖agentBlock x i‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_eq_sum_agentBlock]
theorem norm_sq_ofAgentBlocks {n d : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖ofAgentBlocks b‖ ^ 2 = ∑ i : Fin n, ‖b i‖ ^ 2 := by
  rw [norm_sq_eq_sum_agentBlock]; simp only [agentBlock_ofAgentBlocks]

private theorem toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ κ) (i : ι) : M.toEuclideanLin x i = ∑ j : κ, M i j * x j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem toEuclideanLin_mul {ι κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

theorem integral_toEuclideanLin {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (μ : Measure Ω) (M : Matrix ι κ ℝ) {f : Ω → EuclideanSpace ℝ κ}
    (hf : Integrable f μ) :
    ∫ ω, M.toEuclideanLin (f ω) ∂μ = M.toEuclideanLin (∫ ω, f ω ∂μ) :=
  M.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hf

private def coordCLM {ι : Type*} [Fintype ι] (e : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem integral_euclideanSpace_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) {f : Ω → EuclideanSpace ℝ ι} (hf : Integrable f μ) (e : ι) :
    (∫ ω, f ω ∂μ) e = ∫ ω, f ω e ∂μ := ((coordCLM e).integral_comp_comm hf).symm

theorem integrable_euclideanSpace_of_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ ι}
    (hf : ∀ e : ι, Integrable (fun ω ↦ f ω e) μ) : Integrable f μ := by
  classical
  have hsum : f = fun ω ↦ ∑ x : ι, (f ω x) • EuclideanSpace.single x 1 := by
    ext ω e; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro x _ hxe
      rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne' hxe, smul_zero]
    · intro he; exact False.elim (he (Finset.mem_univ e))
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun e _ ↦ (hf e).smul_const (EuclideanSpace.single e 1)

theorem inner_toEuclideanLin_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    inner ℝ (M.toEuclideanLin x) y = inner ℝ x (Mᵀ.toEuclideanLin y) := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem inner_toEuclideanLin_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    inner ℝ x (M.toEuclideanLin y) = inner ℝ (Mᵀ.toEuclideanLin x) y := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]

theorem toEuclideanLin_eq_zero_iff_mulVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    M.toEuclideanLin x = 0 ↔ M *ᵥ WithLp.ofLp x = 0 :=
  ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by ext i; exact congr_fun h i⟩

theorem matWeightedInner_add_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (W₁ W₂ : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    (W₁ + W₂).weightedInner x y = W₁.weightedInner x y + W₂.weightedInner x y := by
  simp [Matrix.weightedInner_def, map_add, inner_add_right]

theorem matWeightedInner_sub_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (W₁ W₂ : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    (W₁ - W₂).weightedInner x y = W₁.weightedInner x y - W₂.weightedInner x y := by
  simp [Matrix.weightedInner_def, map_sub, inner_sub_right]

theorem matWeightedInner_smul_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (W : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    (c • W).weightedInner x y = c * W.weightedInner x y := by
  simp [Matrix.weightedInner_def, map_smul, inner_smul_right]

theorem matWeightedInner_sub_left {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ ι) :
    W.weightedInner (x₁ - x₂) y = W.weightedInner x₁ y - W.weightedInner x₂ y := by
  simp [Matrix.weightedInner_def, inner_sub_left]

theorem matWeightedInner_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ ι) :
    W.weightedInner x (y₁ - y₂) = W.weightedInner x y₁ - W.weightedInner x y₂ := by
  simp [Matrix.weightedInner_def, map_sub, inner_sub_right]

theorem matWeightedInner_comm_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : W.weightedInner x y = Wᵀ.weightedInner y x := by
  rw [Matrix.weightedInner_def, Matrix.weightedInner_def, inner_toEuclideanLin_right,
    real_inner_comm]

theorem matWeightedInner_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) : W.weightedInner x y = W.weightedInner y x := by
  rw [matWeightedInner_comm_transpose, hW.eq]

theorem matWeightedNormSq_eq_weightedInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x = W.weightedInner x x := by
  rw [ContinuousLinearMap.weightedNormSq_def, Matrix.weightedInner_def, Matrix.toEuclideanCLM_apply]

theorem matWeightedNormSq_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x = inner ℝ x (W.toEuclideanLin x) := by
  rw [ContinuousLinearMap.weightedNormSq_def, Matrix.toEuclideanCLM_apply]

theorem matWeightedNormSq_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x =
      WithLp.ofLp x ⬝ᵥ (W *ᵥ WithLp.ofLp x) := by
  rw [matWeightedNormSq_eq_inner, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) W x]
  exact Matrix.inner_toEuclideanCLM W x x

@[simp] theorem matWeightedNormSq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (-x) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x := by
  simp [ContinuousLinearMap.weightedNormSq_def]

theorem matWeightedNormSq_add_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (W₁ W₂ : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (W₁ + W₂)).weightedNormSq x =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W₁).weightedNormSq x +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W₂).weightedNormSq x := by
  simp only [matWeightedNormSq_eq_weightedInner, matWeightedInner_add_mat]

theorem matWeightedNormSq_sub_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (W₁ W₂ : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (W₁ - W₂)).weightedNormSq x =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W₁).weightedNormSq x -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W₂).weightedNormSq x := by
  simp only [matWeightedNormSq_eq_weightedInner, matWeightedInner_sub_mat]

theorem matWeightedNormSq_smul_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (c • W)).weightedNormSq x =
      c * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x := by
  simp only [matWeightedNormSq_eq_weightedInner, matWeightedInner_smul_mat]

theorem matWeightedNormSq_transpose_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ * M)).weightedNormSq x = ‖M.toEuclideanLin x‖ ^ 2 := by
  classical
  rw [matWeightedNormSq_eq_inner, toEuclideanLin_mul, ← inner_toEuclideanLin_left,
    real_inner_self_eq_norm_sq]

theorem matWeightedNormSq_add {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (x + y) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x + 2 * W.weightedInner x y +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y := by
  simp only [matWeightedNormSq_eq_weightedInner, Matrix.weightedInner_add_left,
    Matrix.weightedInner_add_right, matWeightedInner_comm hW y x]; ring

theorem matWeightedNormSq_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (x - y) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x - 2 * W.weightedInner x y +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y := by
  simp only [matWeightedNormSq_eq_weightedInner, matWeightedInner_sub_left,
    matWeightedInner_sub_right, matWeightedInner_comm hW y x]; ring

theorem matWeightedNormSq_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x := by
  rw [matWeightedNormSq_eq_dotProduct]
  simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg (WithLp.ofLp x)

/-- Weighted Young inequality $2\langle \mathbf{x} \mid \mathbf{y}\rangle_{\mathbf{W}} \le
z \|\mathbf{x}\|_{\mathbf{W}}^2 + z^{-1} \|\mathbf{y}\|_{\mathbf{W}}^2$ for $W \succeq 0, z > 0$.
-/
theorem two_mul_weightedInner_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {z : ℝ} (hz : 0 < z) (x y : EuclideanSpace ℝ ι) :
    2 * W.weightedInner x y ≤
      z * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x +
        z⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y := by
  have hsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have hnn : 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (z • x - y) :=
    matWeightedNormSq_nonneg_of_posSemidef hW _
  rw [matWeightedNormSq_sub hsymm, ContinuousLinearMap.weightedNormSq_smul,
    Matrix.weightedInner_smul_left, star_trivial] at hnn
  have hmul : 0 ≤ z⁻¹ * (z ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x -
      2 * (z * W.weightedInner x y) + (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y) :=
    mul_nonneg (inv_nonneg.mpr hz.le) hnn
  have heq : z⁻¹ * (z ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x -
      2 * (z * W.weightedInner x y) + (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y) =
      z * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x +
        z⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y - 2 * W.weightedInner x y := by
    field_simp [hz.ne']; ring
  linarith

/-- Weighted Young triangle bound $\|\mathbf{x} + \mathbf{y}\|_{\mathbf{W}}^2 \le
(1 + z)\|\mathbf{x}\|_{\mathbf{W}}^2 + (1 + z^{-1})\|\mathbf{y}\|_{\mathbf{W}}^2$ for $z > 0$. -/
theorem matWeightedNormSq_add_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) {z : ℝ} (hz : 0 < z) (x y : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (x + y) ≤
      (1 + z) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq x +
        (1 + z⁻¹) * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq y := by
  have hsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have hy := two_mul_weightedInner_le_of_posSemidef hW hz x y
  rw [matWeightedNormSq_add hsymm]; linarith

/-- Fréchet derivative of $\mathbf{x}' \mapsto \|\mathbf{x}'\|_{\mathbf{W}}^2$ at $\mathbf{x}$ for
symmetric $\mathbf{W}$ is $\langle 2\mathbf{W}\mathbf{x}, \cdot\rangle$. -/
theorem hasFDerivAt_matWeightedNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt ((Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq)
      (innerSL ℝ ((2 : ℝ) • W.toEuclideanLin x)) x := by
  have hraw : HasFDerivAt ((Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq)
      ((fderivInnerCLM ℝ (x, Matrix.toEuclideanCLM (𝕜 := ℝ) W x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
          (Matrix.toEuclideanCLM (𝕜 := ℝ) W))) x :=
    (hasFDerivAt_id x).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).hasFDerivAt
  refine hraw.congr_fderiv ?_
  ext v
  change inner ℝ x (W.toEuclideanLin v) + inner ℝ v (W.toEuclideanLin x) =
    inner ℝ ((2 : ℝ) • W.toEuclideanLin x) v
  rw [inner_toEuclideanLin_right, hW.eq, real_inner_comm (W.toEuclideanLin x) v, two_smul,
    inner_add_left]

theorem matrix_smul_le_smul_of_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix ι ι ℝ}
    (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at h ⊢; rw [← smul_sub]; exact h.smul hc

theorem matrix_transpose_mul_self_le {ι κ : Type*} [Fintype ι] [Finite κ] (M : Matrix ι κ ℝ)
    {C B : Matrix ι ι ℝ} (h : C ≤ B) : Mᵀ * C * M ≤ Mᵀ * B * M := by
  cases nonempty_fintype κ
  rw [Matrix.le_iff] at h ⊢
  rw [show Mᵀ * B * M - Mᵀ * C * M = Mᵀ * (B - C) * M by rw [← Matrix.sub_mul, ← Matrix.mul_sub]]
  have hsymm : (B - C).IsSymm := Matrix.isHermitian_iff_isSymm.mp h.isHermitian
  have hsymm' : (Mᵀ * (B - C) * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsymm.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm') fun v ↦ ?_
  simpa only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] using h.dotProduct_mulVec_nonneg (M *ᵥ v)

theorem matWeightedNormSq_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {C B : Matrix ι ι ℝ}
    (h : C ≤ B) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).weightedNormSq x ≤
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B).weightedNormSq x := by
  have hnn := matWeightedNormSq_nonneg_of_posSemidef (Matrix.le_iff.mp h) x
  rwa [matWeightedNormSq_sub_mat, sub_nonneg] at hnn

theorem matrix_le_iff_matWeightedNormSq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C B : Matrix ι ι ℝ} (hC : C.IsSymm) (hB : B.IsSymm) :
    C ≤ B ↔ ∀ x : EuclideanSpace ℝ ι,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) C).weightedNormSq x ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B).weightedNormSq x := by
  refine ⟨fun h ↦ matWeightedNormSq_le_of_le h, fun h ↦ ?_⟩
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hB.sub hC)) fun v ↦ ?_
  have hv := h (WithLp.toLp 2 v)
  rw [← sub_nonneg, ← matWeightedNormSq_sub_mat, matWeightedNormSq_eq_dotProduct] at hv
  simpa only [star_trivial, WithLp.ofLp_toLp] using hv

/-- Consensus centering projection matrix
$\mathbf{K} := (\mathbf{I}_n - \frac{1}{n}\mathbf{1}\mathbf{1}^\top) \otimes \mathbf{I}_d$. -/
def consensusMat (n d : ℕ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.centeringProj (Fin n) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem consensusMat_def (n d : ℕ) :
    consensusMat n d = Matrix.centeringProj (Fin n) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Network average $\bar{\mathbf{x}} := \frac{1}{n} \sum_{i=1}^n \mathbf{x}_i \in \mathbb{R}^d$.
-/
def netAvg {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, agentBlock x i

theorem netAvg_def {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg x = (n : ℝ)⁻¹ • ∑ i : Fin n, agentBlock x i := rfl
@[simp, grind =] theorem netAvg_apply {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d))
    (k : Fin d) : netAvg x k = (n : ℝ)⁻¹ * ∑ i : Fin n, x (i, k) := by
  simp [netAvg, WithLp.ofLp_sum]

/-- Consensus lift $\mathbf{1}_\otimes \mathbf{z} := \mathbf{1}_n \otimes \mathbf{z} \in
\mathbb{R}^{nd}$. -/
def oneTensor (n : ℕ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) := ofAgentBlocks fun _ ↦ z

theorem oneTensor_def (n : ℕ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    oneTensor n z = ofAgentBlocks fun _ ↦ z := rfl
@[simp, grind =] theorem oneTensor_apply (n : ℕ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (p : Fin n × Fin d) : oneTensor n z p = z p.2 := rfl
@[simp] theorem agentBlock_oneTensor (n : ℕ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    agentBlock (oneTensor n z) i = z := agentBlock_ofAgentBlocks _ i
@[simp] theorem oneTensor_zero (n d : ℕ) : oneTensor n (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  ofAgentBlocks_zero
theorem oneTensor_add (n : ℕ) {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    oneTensor n (z + w) = oneTensor n z + oneTensor n w := ofAgentBlocks_add _ _
theorem oneTensor_sub (n : ℕ) {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    oneTensor n (z - w) = oneTensor n z - oneTensor n w := ofAgentBlocks_sub _ _
theorem oneTensor_smul (n : ℕ) {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    oneTensor n (c • z) = c • oneTensor n z := ofAgentBlocks_smul _ _

@[simp] theorem netAvg_zero (n d : ℕ) : netAvg (0 : EuclideanSpace ℝ (Fin n × Fin d)) = 0 := by
  simp [netAvg]
theorem netAvg_add {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg (x + y) = netAvg x + netAvg y := by simp [netAvg, Finset.sum_add_distrib, smul_add]
theorem netAvg_sub {n d : ℕ} (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg (x - y) = netAvg x - netAvg y := by simp [netAvg, Finset.sum_sub_distrib, smul_sub]
theorem netAvg_smul {n d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg (c • x) = c • netAvg x := by
  rw [netAvg, netAvg]; simp only [agentBlock_smul, ← Finset.smul_sum, smul_comm c]
theorem netAvg_oneTensor {n d : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin d)) :
    netAvg (oneTensor n z) = z := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k; simp [hne]

theorem inner_oneTensor_left {n d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    inner ℝ (oneTensor n z) x = (n : ℝ) * inner ℝ z (netAvg x) := by
  by_cases hn : n = 0
  · subst hn; simp [inner_eq_sum_agentBlock]
  · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [inner_eq_sum_agentBlock]
    simp only [agentBlock_oneTensor, netAvg, inner_smul_right, inner_sum]; field_simp [hne]

theorem norm_sq_oneTensor (n : ℕ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖oneTensor n z‖ ^ 2 = (n : ℝ) * ‖z‖ ^ 2 := by rw [oneTensor_def, norm_sq_ofAgentBlocks]; simp

/-- Coordinate evaluation of a Kronecker-lifted operator $M \otimes \mathbf{I}_d$ on
`EuclideanSpace ℝ (V × Fin d)` for arbitrary `E` and finite `V`. -/
theorem toEuclideanLin_kronecker_one_apply {E V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (M : Matrix E V ℝ) (x : EuclideanSpace ℝ (V × Fin d)) (e : E) (k : Fin d) :
    (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x (e, k) = ∑ j : V, M e j * x (j, k) := by
  rw [toEuclideanLin_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Matrix.one_apply_ne' hlk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem isSymm_consensusMat (n d : ℕ) : (consensusMat n d).IsSymm := by
  rw [Matrix.IsSymm, consensusMat, ← Matrix.kroneckerMap_transpose,
    (Matrix.isSymm_centeringProj (Fin n)).eq, Matrix.transpose_one]
theorem isHermitian_consensusMat (n d : ℕ) : (consensusMat n d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_consensusMat n d)
theorem consensusMat_mul_consensusMat (n d : ℕ) :
    consensusMat n d * consensusMat n d = consensusMat n d := by
  rw [consensusMat, ← Matrix.mul_kronecker_mul, Matrix.centeringProj_mul_centeringProj,
    Matrix.mul_one]
theorem posSemidef_consensusMat (n d : ℕ) : (consensusMat n d).PosSemidef := by
  have h1 : consensusMat n d = (consensusMat n d)ᴴ * consensusMat n d := by
    rw [(isHermitian_consensusMat n d).eq, consensusMat_mul_consensusMat]
  rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _

theorem toEuclideanLin_consensusMat {n d : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (consensusMat n d).toEuclideanLin x = if n = 0 then 0 else x - oneTensor n (netAvg x) := by
  split_ifs with hn
  · subst hn; ext ⟨i, _⟩; exact Fin.elim0 i
  · ext ⟨i, k⟩; rw [consensusMat, toEuclideanLin_kronecker_one_apply]
    change (Matrix.centeringProj (Fin n) *ᵥ fun j ↦ x (j, k)) i = _
    rw [Matrix.centeringProj_mulVec_apply]; simp [Fintype.card_fin]

theorem toEuclideanLin_consensusMat_of_pos {n d : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (consensusMat n d).toEuclideanLin x = x - oneTensor n (netAvg x) := by
  rw [toEuclideanLin_consensusMat]; simp [hn.ne']
@[simp] theorem agentBlock_toEuclideanLin_consensusMat {n d : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock ((consensusMat n d).toEuclideanLin x) i = agentBlock x i - netAvg x := by
  rw [toEuclideanLin_consensusMat_of_pos hn, agentBlock_sub, agentBlock_oneTensor]
@[simp] theorem toEuclideanLin_consensusMat_oneTensor (n : ℕ) {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    (consensusMat n d).toEuclideanLin (oneTensor n z) = 0 := by
  by_cases hn : n = 0
  · subst hn; ext ⟨i, _⟩; exact Fin.elim0 i
  · rw [toEuclideanLin_consensusMat_of_pos (Nat.pos_of_ne_zero hn),
      netAvg_oneTensor (Nat.pos_of_ne_zero hn), sub_self]
@[simp] theorem netAvg_toEuclideanLin_consensusMat (n d : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg ((consensusMat n d).toEuclideanLin x) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [netAvg]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [toEuclideanLin_consensusMat_of_pos hpos, netAvg_sub, netAvg_oneTensor hpos, sub_self]
theorem toEuclideanLin_consensusMat_eq_self_of_netAvg_eq_zero {n d : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n × Fin d)} (hx : netAvg x = 0) :
    (consensusMat n d).toEuclideanLin x = x := by
  rw [toEuclideanLin_consensusMat_of_pos hn, hx, oneTensor_zero, sub_zero]
theorem norm_sq_toEuclideanLin_consensusMat (n d : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖(consensusMat n d).toEuclideanLin x‖ ^ 2 =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  rw [← matWeightedNormSq_transpose_mul, (isSymm_consensusMat n d).eq,
    consensusMat_mul_consensusMat]
@[simp] theorem weightedNormSq_consensusMat_toEuclideanLin_consensusMat (n d : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        ((consensusMat n d).toEuclideanLin x) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  rw [← norm_sq_toEuclideanLin_consensusMat, ← toEuclideanLin_mul, consensusMat_mul_consensusMat,
    norm_sq_toEuclideanLin_consensusMat]
theorem weightedNormSq_consensusMat_eq_sum {n d : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x =
      ∑ i : Fin n, ‖agentBlock x i - netAvg x‖ ^ 2 := by
  rw [← norm_sq_toEuclideanLin_consensusMat, norm_sq_eq_sum_agentBlock]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [agentBlock_toEuclideanLin_consensusMat hn]

theorem weightedNormSq_consensusMat_le_norm_sq (n d : ℕ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤ ‖x‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; have hx : x = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    simp [hx]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have horth :
        inner ℝ ((consensusMat n d).toEuclideanLin x) (oneTensor n (netAvg x)) = 0 := by
      rw [real_inner_comm, inner_oneTensor_left, netAvg_toEuclideanLin_consensusMat,
        inner_zero_right, mul_zero]
    have hpyth : ‖x‖ ^ 2 =
        ‖(consensusMat n d).toEuclideanLin x‖ ^ 2 + ‖oneTensor n (netAvg x)‖ ^ 2 := by
      conv_lhs => rw [show x = (consensusMat n d).toEuclideanLin x + oneTensor n (netAvg x) by
        rw [toEuclideanLin_consensusMat_of_pos hpos, sub_add_cancel]]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    rw [← norm_sq_toEuclideanLin_consensusMat, hpyth]
    linarith [sq_nonneg ‖oneTensor n (netAvg x)‖]

theorem weightedNormSq_consensusMat_eq_zero_iff {n d : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x = 0 ↔
      ∀ i j : Fin n, agentBlock x i = agentBlock x j := by
  rw [← norm_sq_toEuclideanLin_consensusMat, sq_eq_zero_iff, norm_eq_zero,
    toEuclideanLin_consensusMat_of_pos hn, sub_eq_zero]
  refine ⟨fun hx i j ↦ by rw [hx, agentBlock_oneTensor, agentBlock_oneTensor], fun hall ↦ ?_⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext ⟨i, k⟩
  have hsum : ∑ j : Fin n, x (j, k) = (n : ℝ) * x (i, k) := by
    calc ∑ j : Fin n, x (j, k) = ∑ _j : Fin n, x (i, k) :=
          Finset.sum_congr rfl fun j _ ↦ congr_fun (congrArg WithLp.ofLp (hall j i)) k
      _ = (n : ℝ) * x (i, k) := by simp
  simp [hsum, hne]

/-! ### 2. Graph Incidence Lift, Binary Masks, and Augmented Lagrangian Equivalence -/

/-- Kronecker lift $\mathbf{A} := \widetilde{\mathbf{A}} \otimes \mathbf{I}_d$ of an edge-vertex
matrix. -/
def liftIncidence {E : Type*} {n : ℕ} (A_tilde : Matrix E (Fin n) ℝ) (d : ℕ) :
    Matrix (E × Fin d) (Fin n × Fin d) ℝ := A_tilde ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem liftIncidence_def {E : Type*} {n : ℕ} (A_tilde : Matrix E (Fin n) ℝ) (d : ℕ) :
    liftIncidence A_tilde d = A_tilde ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
@[simp, grind =] theorem liftIncidence_apply {E : Type*} {n d : ℕ} (A_tilde : Matrix E (Fin n) ℝ)
    (p : E × Fin d) (q : Fin n × Fin d) :
    liftIncidence A_tilde d p q = A_tilde p.1 q.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2 := rfl
theorem transpose_liftIncidence {E : Type*} {n d : ℕ} (A_tilde : Matrix E (Fin n) ℝ) :
    (liftIncidence A_tilde d)ᵀ = A_tildeᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [liftIncidence, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
theorem transpose_mul_liftIncidence {E : Type*} [Fintype E] {n d : ℕ}
    (A_tilde : Matrix E (Fin n) ℝ) :
    (liftIncidence A_tilde d)ᵀ * liftIncidence A_tilde d =
      (A_tildeᵀ * A_tilde) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [transpose_liftIncidence, liftIncidence, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Oriented incidence lift $\mathbf{A} = (\mathbf{B}^\top) \otimes \mathbf{I}_d$ of `D`. -/
def graphIncidence {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (d : ℕ) :
    Matrix ((Fin n × Fin n) × Fin d) (Fin n × Fin d) ℝ := liftIncidence (D.incMatrix ℝ)ᵀ d

theorem graphIncidence_def {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (d : ℕ) :
    graphIncidence D d = liftIncidence (D.incMatrix ℝ)ᵀ d := rfl
theorem toEuclideanLin_graphIncidence_apply {n d : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (e : Fin n × Fin n) (k : Fin d) :
    (graphIncidence D d).toEuclideanLin x (e, k) =
      if D.Adj e.1 e.2 ∧ e.1 ≠ e.2 then x (e.2, k) - x (e.1, k) else 0 := by
  rw [graphIncidence, liftIncidence, toEuclideanLin_kronecker_one_apply]
  exact D.incMatrix_transpose_mulVec_apply ℝ (fun j ↦ x (j, k)) e

theorem graphIncidence_transpose_mul_self {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G) :
    (graphIncidence D d)ᵀ * graphIncidence D d =
      G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [graphIncidence, transpose_mul_liftIncidence, Matrix.transpose_transpose,
    hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]

theorem consensusMat_mul_graphIncidence_transpose {n d : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] :
    consensusMat n d * (graphIncidence D d)ᵀ = (graphIncidence D d)ᵀ := by
  rw [consensusMat, graphIncidence, transpose_liftIncidence, Matrix.transpose_transpose,
    ← Matrix.mul_kronecker_mul, D.centeringProj_mul_incMatrix, Matrix.mul_one]

theorem graphIncidence_mul_consensusMat {n d : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    graphIncidence D d * consensusMat n d = graphIncidence D d := by
  have h := congrArg Matrix.transpose (consensusMat_mul_graphIncidence_transpose D (d := d))
  rwa [Matrix.transpose_mul, (isSymm_consensusMat n d).eq, Matrix.transpose_transpose] at h

@[simp] theorem toEuclideanLin_graphIncidence_oneTensor {n d : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] (z : EuclideanSpace ℝ (Fin d)) :
    (graphIncidence D d).toEuclideanLin (oneTensor n z) = 0 := by
  ext ⟨e, k⟩; change (graphIncidence D d).toEuclideanLin (oneTensor n z) (e, k) = 0
  rw [toEuclideanLin_graphIncidence_apply]; split_ifs <;> simp

@[simp] theorem netAvg_toEuclideanLin_graphIncidence_transpose {n d : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] (y : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)) :
    netAvg ((graphIncidence D d)ᵀ.toEuclideanLin y) = 0 := by
  ext k; change netAvg ((graphIncidence D d)ᵀ.toEuclideanLin y) k = 0; rw [netAvg_apply]
  have hsum : ∑ i : Fin n, (graphIncidence D d)ᵀ.toEuclideanLin y (i, k) = 0 := by
    have hT : (graphIncidence D d)ᵀ = D.incMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [graphIncidence, transpose_liftIncidence, Matrix.transpose_transpose]
    simp_rw [hT, toEuclideanLin_kronecker_one_apply (D.incMatrix ℝ) y _ k]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.sum_mul, D.sum_incMatrix_col ℝ e, zero_mul]
  rw [hsum, mul_zero]

theorem weightedNormSq_lapMatrix_kronecker {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).weightedNormSq x =
      ∑ k : Fin d, (fun i ↦ x (i, k)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i ↦ x (i, k)) := by
  rw [matWeightedNormSq_eq_inner, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_kronecker_one_apply, dotProduct,
    Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- On a connected graph $G$ oriented by $D$, $\mathbf{A}\mathbf{x} = \mathbf{0}$ holds iff all
agent blocks agree pairwise. -/
theorem toEuclideanLin_graphIncidence_eq_zero_iff_consensus {n d : ℕ} {D : Digraph (Fin n)}
    {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (graphIncidence D d).toEuclideanLin x = 0 ↔
      ∀ i j : Fin n, agentBlock x i = agentBlock x j := by
  classical
  constructor
  · intro hx i j; ext k
    have hnorm : ‖(graphIncidence D d).toEuclideanLin x‖ ^ 2 = 0 := by simp [hx]
    rw [← matWeightedNormSq_transpose_mul, graphIncidence_transpose_mul_self hD,
      weightedNormSq_lapMatrix_kronecker] at hnorm
    have hnn : ∀ l : Fin d,
        0 ≤ (fun u ↦ x (u, l)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun u ↦ x (u, l)) := fun l ↦ by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg _
    have hk0 : (fun u ↦ x (u, k)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun u ↦ x (u, k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hnn l).mp hnorm k (Finset.mem_univ k)
    have hker : G.lapMatrix ℝ *ᵥ (fun u ↦ x (u, k)) = 0 := by
      have hpsd := (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_zero_iff (x := fun u ↦ x (u, k))
      simpa only [star_trivial] using hpsd.mp hk0
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker i j (hG i j)
  · intro hall; ext ⟨e, k⟩; change (graphIncidence D d).toEuclideanLin x (e, k) = 0
    rw [toEuclideanLin_graphIncidence_apply]
    have heq : x (e.2, k) = x (e.1, k) := congr_fun (congrArg WithLp.ofLp (hall e.2 e.1)) k
    split_ifs <;> simp [heq]

/-- On a connected graph $G$, edgewise agreement $\mathbf{x}_i = \mathbf{x}_j$ for all
$\{i, j\} \in \mathcal{E}$ is equivalent to global consensus $\mathbf{x}_i = \mathbf{x}_j$ for all
$i, j \in [n]$. -/
theorem forall_adj_agentBlock_eq_iff_consensus {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (∀ i j : Fin n, G.Adj i j → agentBlock x i = agentBlock x j) ↔
      (∀ i j : Fin n, agentBlock x i = agentBlock x j) := by
  refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  rcases hG i j with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Diagonal coordinate/edge selection matrix $\mathbf{I}(\xi_a) := \mathrm{diag}(\xi_a)$. -/
def maskDiag {ι : Type*} [DecidableEq ι] (ξ_a : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal ξ_a

theorem maskDiag_def {ι : Type*} [DecidableEq ι] (ξ_a : ι → ℝ) :
    maskDiag ξ_a = Matrix.diagonal ξ_a := rfl
@[simp, grind =] theorem maskDiag_apply {ι : Type*} [DecidableEq ι] (ξ_a : ι → ℝ) (i j : ι) :
    maskDiag ξ_a i j = if i = j then ξ_a i else 0 := by simp [maskDiag, Matrix.diagonal_apply]
theorem toEuclideanLin_maskDiag_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ_a : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    (maskDiag ξ_a).toEuclideanLin x i = ξ_a i * x i := by
  simp [toEuclideanLin_apply]
theorem transpose_maskDiag {ι : Type*} [DecidableEq ι] (ξ_a : ι → ℝ) :
    (maskDiag ξ_a)ᵀ = maskDiag ξ_a := by simp [maskDiag]
theorem isSymm_maskDiag {ι : Type*} [DecidableEq ι] (ξ_a : ι → ℝ) : (maskDiag ξ_a).IsSymm :=
  transpose_maskDiag ξ_a
theorem maskDiag_mul_maskDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ_a : ι → ℝ) :
    maskDiag ξ_a * maskDiag ξ_a = maskDiag fun i ↦ ξ_a i * ξ_a i := by
  simp [maskDiag, Matrix.diagonal_mul_diagonal]

/-- Binary mask predicate $\xi_a(e) \in \{0, 1\}$ for every edge-coordinate index $e$. -/
def IsBinaryMask {ι : Type*} (ξ_a : ι → ℝ) : Prop := ∀ e : ι, ξ_a e = 0 ∨ ξ_a e = 1

theorem isBinaryMask_def {ι : Type*} (ξ_a : ι → ℝ) :
    IsBinaryMask ξ_a = ∀ e : ι, ξ_a e = 0 ∨ ξ_a e = 1 := rfl
@[simp, grind =] theorem isBinaryMask_iff {ι : Type*} {ξ_a : ι → ℝ} :
    IsBinaryMask ξ_a ↔ ∀ e : ι, ξ_a e = 0 ∨ ξ_a e = 1 := Iff.rfl
theorem IsBinaryMask.nonneg {ι : Type*} {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) (e : ι) :
    0 ≤ ξ_a e := by rcases h e with h0 | h1 <;> linarith
theorem IsBinaryMask.le_one {ι : Type*} {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) (e : ι) :
    ξ_a e ≤ 1 := by rcases h e with h0 | h1 <;> linarith
theorem IsBinaryMask.mul_self {ι : Type*} {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) (e : ι) :
    ξ_a e * ξ_a e = ξ_a e := by rcases h e with h0 | h1 <;> simp [*]
theorem IsBinaryMask.sq_eq_self {ι : Type*} {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) (e : ι) :
    ξ_a e ^ 2 = ξ_a e := by rw [sq, h.mul_self]
theorem IsBinaryMask.maskDiag_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {ξ_a : ι → ℝ}
    (h : IsBinaryMask ξ_a) : maskDiag ξ_a * maskDiag ξ_a = maskDiag ξ_a := by
  rw [maskDiag_mul_maskDiag]; congr 1; ext e; exact h.mul_self e

theorem IsBinaryMask.norm_toEuclideanLin_maskDiag_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) (y : EuclideanSpace ℝ ι) :
    ‖(maskDiag ξ_a).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, toEuclideanLin_maskDiag_apply, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rcases h e with h0 | h1
  · simp [h0, sq_nonneg]
  · simp [h1]

/-- Random sparsified incidence matrix $\mathbf{A}(\xi_a) := \mathbf{I}(\xi_a)\mathbf{A}$. -/
def randIncidence {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ ℝ)
    (ξ_a : ι → ℝ) : Matrix ι κ ℝ := maskDiag ξ_a * A

theorem randIncidence_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ ℝ)
    (ξ_a : ι → ℝ) : randIncidence A ξ_a = maskDiag ξ_a * A := rfl
@[simp, grind =] theorem randIncidence_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (ξ_a : ι → ℝ) (i : ι) (j : κ) :
    randIncidence A ξ_a i j = ξ_a i * A i j := by
  simp [randIncidence, maskDiag, Matrix.diagonal_mul]
theorem IsBinaryMask.randIncidence_transpose_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) {ξ_a : ι → ℝ} (h : IsBinaryMask ξ_a) :
    (randIncidence A ξ_a)ᵀ * randIncidence A ξ_a = Aᵀ * randIncidence A ξ_a := by
  rw [randIncidence, Matrix.transpose_mul, transpose_maskDiag, Matrix.mul_assoc,
    ← Matrix.mul_assoc (maskDiag ξ_a), h.maskDiag_mul_self]
theorem randIncidence_transpose_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (ξ_a : ι → ℝ) :
    (randIncidence A ξ_a)ᵀ * A = Aᵀ * randIncidence A ξ_a := by
  rw [randIncidence, Matrix.transpose_mul, transpose_maskDiag, Matrix.mul_assoc]
theorem isSymm_transpose_mul_randIncidence {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (ξ_a : ι → ℝ) : (Aᵀ * randIncidence A ξ_a).IsSymm := by
  rw [Matrix.IsSymm, randIncidence, Matrix.transpose_mul, Matrix.transpose_mul, transpose_maskDiag,
    Matrix.transpose_transpose, Matrix.mul_assoc]
theorem IsBinaryMask.norm_sq_toEuclideanLin_randIncidence {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) {ξ_a : ι → ℝ}
    (h : IsBinaryMask ξ_a) (x : EuclideanSpace ℝ κ) :
    ‖(randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 =
      inner ℝ (A.toEuclideanLin x) ((randIncidence A ξ_a).toEuclideanLin x) := by
  rw [← matWeightedNormSq_transpose_mul, h.randIncidence_transpose_mul_self,
    matWeightedNormSq_eq_inner, toEuclideanLin_mul, inner_toEuclideanLin_right,
    Matrix.transpose_transpose]

/-- Local diagonal coordinate-selection matrix $\mathbf{C}_{ij}(\xi_a) \in \mathbb{R}^{d \times d}$.
-/
def edgeCoordMask {n d : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ξ_a : (Fin n × Fin n) × Fin d → ℝ) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  maskDiag fun k ↦ if D.Adj i j then ξ_a ((i, j), k) else if D.Adj j i then ξ_a ((j, i), k) else 0

theorem edgeCoordMask_def {n d : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (ξ_a : (Fin n × Fin n) × Fin d → ℝ) (i j : Fin n) :
    edgeCoordMask D ξ_a i j = maskDiag fun k ↦
      if D.Adj i j then ξ_a ((i, j), k) else if D.Adj j i then ξ_a ((j, i), k) else 0 := rfl

/-- Exact agent-wise neighborhood aggregation formula for
$\big[\mathbf{A}^\top \mathbf{A}(\xi_a)\mathbf{x}\big]_i$:
$\sum_{j \in \mathcal{N}_i} \mathbf{C}_{ij}(\xi_a)(\mathbf{x}_i - \mathbf{x}_j) =
-\sum_{j \in \mathcal{N}_i} \mathbf{C}_{ij}(\xi_a)(\mathbf{x}_j - \mathbf{x}_i)$. -/
theorem agentBlock_graphIncidence_randIncidence {n d : ℕ} {D : Digraph (Fin n)}
    {G : SimpleGraph (Fin n)} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (ξ_a : (Fin n × Fin n) × Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (((graphIncidence D d)ᵀ * randIncidence (graphIncidence D d) ξ_a).toEuclideanLin x)
        i =
      ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x i - agentBlock x j) ∧
    ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x i - agentBlock x j) =
      -∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x j - agentBlock x i) := by
  refine ⟨?_, ?_⟩
  · ext k
    let z := (randIncidence (graphIncidence D d) ξ_a).toEuclideanLin x
    have hlhs : agentBlock
        (((graphIncidence D d)ᵀ * randIncidence (graphIncidence D d) ξ_a).toEuclideanLin x) i k =
        ∑ e : Fin n × Fin n, D.incMatrix ℝ i e * z (e, k) := by
      have hT : (graphIncidence D d)ᵀ = D.incMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [graphIncidence, transpose_liftIncidence, Matrix.transpose_transpose]
      rw [toEuclideanLin_mul, agentBlock_apply, hT]
      exact toEuclideanLin_kronecker_one_apply (D.incMatrix ℝ) z i k
    change agentBlock
        (((graphIncidence D d)ᵀ * randIncidence (graphIncidence D d) ξ_a).toEuclideanLin x) i k =
      _
    rw [hlhs]
    have harc : ∀ e : Fin n × Fin n, D.incMatrix ℝ i e * z (e, k) =
        (if e.2 = i ∧ D.Adj e.1 i then ξ_a ((e.1, i), k) * (x (i, k) - x (e.1, k)) else 0) +
        (if e.1 = i ∧ D.Adj i e.2 then ξ_a ((i, e.2), k) * (x (i, k) - x (e.2, k)) else 0) := by
      rintro ⟨u, v⟩; dsimp only [z]
      rw [randIncidence, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply,
        toEuclideanLin_graphIncidence_apply, Digraph.incMatrix_apply]
      by_cases hadj : D.Adj u v
      · have hne : u ≠ v := hD.isLoopless.ne_of_adj hadj
        by_cases hvi : i = v
        · subst hvi; simp [hadj, hne]
        · by_cases hui : i = u
          · subst hui; simp [hadj, hne, hne.symm]; ring
          · simp [hadj, hne, hvi, hui, Ne.symm hvi, Ne.symm hui]
      · simp only [hadj, false_and, ↓reduceIte, mul_zero]
        have h1 : ¬(v = i ∧ D.Adj u i) := by rintro ⟨rfl, h⟩; exact hadj h
        have h2 : ¬(u = i ∧ D.Adj i v) := by rintro ⟨rfl, h⟩; exact hadj h
        simp [h1, h2]
    simp_rw [harc, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hs1 : (∑ u : Fin n, ∑ v : Fin n,
        if v = i ∧ D.Adj u i then ξ_a ((u, i), k) * (x (i, k) - x (u, k)) else 0) =
        ∑ j : Fin n, if D.Adj j i then ξ_a ((j, i), k) * (x (i, k) - x (j, k)) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi; simp [hvi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hs2 : (∑ u : Fin n, ∑ v : Fin n,
        if u = i ∧ D.Adj i v then ξ_a ((i, v), k) * (x (i, k) - x (v, k)) else 0) =
        ∑ j : Fin n, if D.Adj i j then ξ_a ((i, j), k) * (x (i, k) - x (j, k)) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hui; simp [hui]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hs1, hs2, ← Finset.sum_add_distrib, WithLp.ofLp_sum, Finset.sum_apply]
    have hrhs : (∑ c ∈ G.neighborFinset i,
          ((edgeCoordMask D ξ_a i c).toEuclideanLin (agentBlock x i - agentBlock x c)) k) =
        ∑ j : Fin n, if G.Adj i j then
          ((edgeCoordMask D ξ_a i j).toEuclideanLin
            (agentBlock x i - agentBlock x j)) k else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [hrhs]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : D.Adj i j
    · simp [edgeCoordMask, toEuclideanLin_maskDiag_apply, hij, hD.isOriented.not_adj_symm hij,
        hD.adj_of_adj hij]
      ring
    · by_cases hji : D.Adj j i
      · simp [edgeCoordMask, toEuclideanLin_maskDiag_apply, hij, hji,
          (hD.adj_of_adj hji).symm]
        ring
      · simp [hij, hji, show ¬G.Adj i j from fun hg ↦ (hD.adj_or_adj_of_adj hg).elim hij hji]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_neg, neg_sub]

theorem toEuclideanLin_maskDiag_mul_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {r : ι → ℝ} (hr : ∀ e : ι, 0 < r e) (A : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ κ) :
    (maskDiag r * A).toEuclideanLin x = 0 ↔ A.toEuclideanLin x = 0 := by
  rw [toEuclideanLin_mul]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext e; have he := congr_fun (congrArg WithLp.ofLp h) e
  simp only [WithLp.ofLp_zero, Pi.zero_apply, toEuclideanLin_maskDiag_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (hr e).ne'

theorem toEuclideanLin_expected_graphIncidence_eq_zero_iff_consensus {n d : ℕ}
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {r : (Fin n × Fin n) × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (maskDiag r * graphIncidence D d).toEuclideanLin x = 0 ↔
      ∀ i j : Fin n, agentBlock x i = agentBlock x j := by
  rw [toEuclideanLin_maskDiag_mul_eq_zero_iff hr,
    toEuclideanLin_graphIncidence_eq_zero_iff_consensus hD hG]

/-- Equivalence between edgewise consensus $\mathbf{x}_i = \mathbf{x}_j\;\forall \{i, j\} \in
\mathcal{E}$ and the stochastic linear constraint $\mathbb{E}[\mathbf{A}(\xi_a)]\mathbf{x} =
\mathbf{0}$ on a connected network with strictly positive selection probabilities. -/
theorem adj_agentBlock_eq_iff_expected_graphIncidence_eq_zero {n d : ℕ}
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {r : (Fin n × Fin n) × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (∀ i j : Fin n, G.Adj i j → agentBlock x i = agentBlock x j) ↔
      (maskDiag r * graphIncidence D d).toEuclideanLin x = 0 := by
  rw [forall_adj_agentBlock_eq_iff_consensus hG,
    toEuclideanLin_expected_graphIncidence_eq_zero_iff_consensus hD hG hr]

/-! ### 3. Independent Per-Agent Data Distributions, Augmented Lagrangian, and KKT/Saddle Theory -/

/-- Coordinate projection $\zeta \mapsto g(\zeta_i)$ preserves integrability from the marginal
probability measure $P_i(i)$ to the joint product measure `Measure.pi P_i`. -/
theorem integrable_eval_pi {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {Ξ_i : ι → Type*} [∀ j, MeasurableSpace (Ξ_i j)]
    (P_i : ∀ j : ι, Measure (Ξ_i j)) [∀ j, IsProbabilityMeasure (P_i j)]
    (i : ι) {g : Ξ_i i → F} (hg : Integrable g (P_i i)) :
    Integrable (fun ζ : ∀ j : ι, Ξ_i j ↦ g (ζ i)) (Measure.pi P_i) :=
  (measurePreserving_eval P_i i).integrable_comp_of_integrable hg

/-- Expectation of $g(\zeta_i)$ under `Measure.pi P_i` equals its marginal expectation under
`P_i i`. -/
theorem integral_eval_pi {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ξ_i : ι → Type*} [∀ j, MeasurableSpace (Ξ_i j)]
    (P_i : ∀ j : ι, Measure (Ξ_i j)) [∀ j, IsProbabilityMeasure (P_i j)]
    (i : ι) {g : Ξ_i i → F} (hg : Integrable g (P_i i)) :
    ∫ ζ : ∀ j : ι, Ξ_i j, g (ζ i) ∂(Measure.pi P_i) = ∫ ξ_i : Ξ_i i, g ξ_i ∂(P_i i) := by
  have hmp := measurePreserving_eval P_i i
  have hae : AEStronglyMeasurable g ((Measure.pi P_i).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  calc ∫ ζ : ∀ j : ι, Ξ_i j, g (ζ i) ∂(Measure.pi P_i)
      = ∫ ξ_i, g ξ_i ∂((Measure.pi P_i).map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable hae).symm
    _ = ∫ ξ_i : Ξ_i i, g ξ_i ∂(P_i i) := by rw [hmp.map_eq]

/-- Global objective function $F(\mathbf{z}) := \frac{1}{n} \sum_{i=1}^n f_i(\mathbf{z})$. -/
def globalObj {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, f i z
theorem globalObj_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : globalObj f z = (n : ℝ)⁻¹ * ∑ i : Fin n, f i z := rfl

/-- Global deterministic gradient $\nabla F(\mathbf{z}) := \frac{1}{n} \sum_{i=1}^n \nabla f_i(z)$.
-/
def globalGrad {n d : ℕ} (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i z
theorem globalGrad_def {n d : ℕ}
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : globalGrad gradf z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i z := rfl

/-- Stacked deterministic gradient $\nabla \mathbf{f}(\mathbf{x}) \in \mathbb{R}^{nd}$. -/
def stackedGrad {n d : ℕ} (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) : EuclideanSpace ℝ (Fin n × Fin d) :=
  ofAgentBlocks fun i ↦ gradf i (agentBlock x i)
theorem stackedGrad_def {n d : ℕ}
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    stackedGrad gradf x = ofAgentBlocks fun i ↦ gradf i (agentBlock x i) := rfl
@[simp, grind =] theorem agentBlock_stackedGrad {n d : ℕ}
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    agentBlock (stackedGrad gradf x) i = gradf i (agentBlock x i) := agentBlock_ofAgentBlocks _ i
theorem netAvg_stackedGrad {n d : ℕ}
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvg (stackedGrad gradf x) = (n : ℝ)⁻¹ • ∑ i : Fin n, gradf i (agentBlock x i) := by
  simp [netAvg]
@[simp] theorem netAvg_stackedGrad_oneTensor {n d : ℕ}
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    netAvg (stackedGrad gradf (oneTensor n z)) = globalGrad gradf z := by simp [netAvg, globalGrad]

/-- Stacked stochastic gradient $\nabla \mathbf{f}(\mathbf{x}; \zeta) =
[\nabla f_1(\mathbf{x}_1; \zeta_1); \ldots; \nabla f_n(\mathbf{x}_n; \zeta_n)] \in \mathbb{R}^{nd}$
with per-agent sample spaces `Ξ_i i`. -/
def stackedStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (ζ : ∀ i : Fin n, Ξ_i i) :
    EuclideanSpace ℝ (Fin n × Fin d) := ofAgentBlocks fun i ↦ stocGrad i (agentBlock x i) (ζ i)

theorem stackedStocGrad_def {n d : ℕ} {Ξ_i : Fin n → Type*}
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (ζ : ∀ i : Fin n, Ξ_i i) :
    stackedStocGrad stocGrad x ζ = ofAgentBlocks fun i ↦ stocGrad i (agentBlock x i) (ζ i) := rfl
@[simp, grind =] theorem agentBlock_stackedStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (ζ : ∀ i : Fin n, Ξ_i i) (i : Fin n) :
    agentBlock (stackedStocGrad stocGrad x ζ) i = stocGrad i (agentBlock x i) (ζ i) :=
  agentBlock_ofAgentBlocks _ i
theorem netAvg_stackedStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (ζ : ∀ i : Fin n, Ξ_i i) :
    netAvg (stackedStocGrad stocGrad x ζ) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i) := by simp [netAvg]

theorem integrable_stackedStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i : Fin n, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    (hg_int : ∀ i z, Integrable (stocGrad i z) (P_i i))
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ : ∀ i : Fin n, Ξ_i i ↦ stackedStocGrad stocGrad x ζ) (Measure.pi P_i) := by
  refine integrable_euclideanSpace_of_coord fun ⟨i, k⟩ ↦ ?_
  simp only [stackedStocGrad_def, ofAgentBlocks_apply]
  exact integrable_eval_pi P_i i ((coordCLM k).integrable_comp (hg_int i (agentBlock x i)))

/-- Unbiasedness $\mathbb{E}_{\zeta \sim \prod_i \mathbb{P}_i}[\nabla \mathbf{f}(\mathbf{x}; \zeta)]
= \nabla \mathbf{f}(\mathbf{x})$ of `stackedStocGrad`. -/
theorem integral_stackedStocGrad_eq_stackedGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i : Fin n, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_int : ∀ i z, Integrable (stocGrad i z) (P_i i))
    (hg_exp : ∀ i z, ∫ ξ_i, stocGrad i z ξ_i ∂(P_i i) = gradf i z)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ : ∀ i : Fin n, Ξ_i i, stackedStocGrad stocGrad x ζ ∂(Measure.pi P_i) =
      stackedGrad gradf x := by
  ext ⟨i, k⟩
  rw [integral_euclideanSpace_apply (Measure.pi P_i) (integrable_stackedStocGrad P_i hg_int x)]
  simp only [stackedStocGrad_def, stackedGrad_def, ofAgentBlocks_apply]
  have hi : Integrable (fun ξ_i : Ξ_i i ↦ stocGrad i (agentBlock x i) ξ_i k) (P_i i) :=
    (coordCLM k).integrable_comp (hg_int i (agentBlock x i))
  rw [integral_eval_pi P_i i hi,
    ← integral_euclideanSpace_apply (P_i i) (hg_int i (agentBlock x i)) k,
    hg_exp i (agentBlock x i)]

/-- Stochastic augmented Lagrangian
$\mathcal{L}(\mathbf{x}, \bm{\lambda}; \xi) := \sum_{i=1}^n f_i(\mathbf{x}_i; \zeta_i) +
\tilde{\eta}\langle \bm{\lambda} \mid \mathbf{A}(\xi_a)\mathbf{x}\rangle +
\frac{\tilde{\gamma}}{2}\|\mathbf{A}(\xi_a)\mathbf{x}\|^2$. -/
def stocAugLag {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (f_stoc : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ζ : ∀ i : Fin n, Ξ_i i) (ξ_a : E × Fin d → ℝ) : ℝ :=
  (∑ i : Fin n, f_stoc i (agentBlock x i) (ζ i)) +
    η_tilde * inner ℝ lam ((randIncidence A ξ_a).toEuclideanLin x) +
    (γ_tilde / 2) * ‖(randIncidence A ξ_a).toEuclideanLin x‖ ^ 2

theorem stocAugLag_def {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (f_stoc : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ζ : ∀ i : Fin n, Ξ_i i) (ξ_a : E × Fin d → ℝ) :
    stocAugLag f_stoc η_tilde γ_tilde A x lam ζ ξ_a =
      (∑ i : Fin n, f_stoc i (agentBlock x i) (ζ i)) +
        η_tilde * inner ℝ lam ((randIncidence A ξ_a).toEuclideanLin x) +
        (γ_tilde / 2) * ‖(randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 := rfl

/-- Expected augmented Lagrangian $\mathcal{L}(\mathbf{x}, \bm{\lambda})$ with expected selection
matrix $\mathbf{R} = \mathbb{E}[\mathbf{I}(\xi_a)]$. -/
def augLag {E : Type*} [Fintype E] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) : ℝ :=
  (∑ i : Fin n, f i (agentBlock x i)) +
    η_tilde * inner ℝ lam ((R * A).toEuclideanLin x) +
    (γ_tilde / 2) * inner ℝ (A.toEuclideanLin x) ((R * A).toEuclideanLin x)

theorem augLag_def {E : Type*} [Fintype E] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    augLag f η_tilde γ_tilde A R x lam =
      (∑ i : Fin n, f i (agentBlock x i)) + η_tilde * inner ℝ lam ((R * A).toEuclideanLin x) +
        (γ_tilde / 2) * inner ℝ (A.toEuclideanLin x) ((R * A).toEuclideanLin x) := rfl

/-- Exact expectation identity $\mathbb{E}_{(\zeta,\xi_a) \sim (\prod_i \mathbb{P}_i) \times
\mathbb{P}_a}[\mathcal{L}(\mathbf{x},\bm{\lambda};\xi)] = \mathcal{L}(\mathbf{x},\bm{\lambda})$. -/
theorem integral_stocAugLag_eq_augLag {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i : Fin n, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {f_stoc : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : ∀ i z, Integrable (f_stoc i z) (P_i i))
    (hf_exp : ∀ i z, ∫ ξ_i, f_stoc i z ξ_i ∂(P_i i) = f i z)
    {mask : Ξ_a → E × Fin d → ℝ} (hbin : ∀ ω_a, IsBinaryMask (mask ω_a))
    (hmask_int : ∀ e, Integrable (fun ω_a ↦ mask ω_a e) P_a)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    ∫ ω : (∀ i : Fin n, Ξ_i i) × Ξ_a,
      stocAugLag f_stoc η_tilde γ_tilde A x lam ω.1 (mask ω.2) ∂((Measure.pi P_i).prod P_a) =
    augLag f η_tilde γ_tilde A (maskDiag fun e ↦ ∫ ω_a, mask ω_a e ∂P_a) x lam := by
  let P_f := Measure.pi P_i
  let R := maskDiag fun e ↦ ∫ ω_a, mask ω_a e ∂P_a
  let term₁ : (∀ i : Fin n, Ξ_i i) × Ξ_a → ℝ :=
    fun ω ↦ ∑ i : Fin n, f_stoc i (agentBlock x i) (ω.1 i)
  let term₂ : (∀ i : Fin n, Ξ_i i) × Ξ_a → ℝ :=
    fun ω ↦ η_tilde * inner ℝ lam ((randIncidence A (mask ω.2)).toEuclideanLin x)
  let term₃ : (∀ i : Fin n, Ξ_i i) × Ξ_a → ℝ :=
    fun ω ↦ (γ_tilde / 2) * ‖(randIncidence A (mask ω.2)).toEuclideanLin x‖ ^ 2
  have hvec_int : Integrable (fun ω_a ↦ (randIncidence A (mask ω_a)).toEuclideanLin x) P_a := by
    refine integrable_euclideanSpace_of_coord fun e ↦ ?_
    simp only [randIncidence, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
    exact (hmask_int e).mul_const (A.toEuclideanLin x e)
  have hvec_exp :
      ∫ ω_a, (randIncidence A (mask ω_a)).toEuclideanLin x ∂P_a = (R * A).toEuclideanLin x := by
    ext e; rw [integral_euclideanSpace_apply P_a hvec_int e]
    simp only [randIncidence, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply, R]
    rw [integral_mul_const]
  have h1 : Integrable term₁ (P_f.prod P_a) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_eval_pi P_i i (hf_int i (agentBlock x i))).comp_fst
      P_a
  have h2 : Integrable term₂ (P_f.prod P_a) :=
    (((innerSL ℝ lam).integrable_comp hvec_int).const_mul η_tilde).comp_snd P_f
  have h3_eq : ∀ ω_a : Ξ_a,
      (γ_tilde / 2) * ‖(randIncidence A (mask ω_a)).toEuclideanLin x‖ ^ 2 =
      (γ_tilde / 2) *
        inner ℝ (A.toEuclideanLin x) ((randIncidence A (mask ω_a)).toEuclideanLin x) :=
    fun ω_a ↦ by rw [(hbin ω_a).norm_sq_toEuclideanLin_randIncidence]
  have h3 : Integrable term₃ (P_f.prod P_a) := by
    refine (?_ : Integrable (fun ω_a ↦ (γ_tilde / 2) *
        ‖(randIncidence A (mask ω_a)).toEuclideanLin x‖ ^ 2) P_a).comp_snd P_f
    simp_rw [h3_eq]
    exact ((innerSL ℝ (A.toEuclideanLin x)).integrable_comp hvec_int).const_mul _
  have h12 : Integrable (fun ω ↦ term₁ ω + term₂ ω) (P_f.prod P_a) := h1.add h2
  change ∫ ω, (term₁ ω + term₂ ω) + term₃ ω ∂(P_f.prod P_a) = _
  rw [integral_add h12 h3, integral_add h1 h2]
  have hi1 : ∫ ω, term₁ ω ∂(P_f.prod P_a) = ∑ i : Fin n, f i (agentBlock x i) := by
    rw [integral_prod _ h1]; simp only [term₁, integral_const, probReal_univ, one_smul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_eval_pi P_i i (hf_int i (agentBlock x i))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_eval_pi P_i i (hf_int i (agentBlock x i)), hf_exp i (agentBlock x i)]
  have hi2 : ∫ ω, term₂ ω ∂(P_f.prod P_a) = η_tilde * inner ℝ lam ((R * A).toEuclideanLin x) := by
    rw [integral_prod_symm _ h2]; simp only [term₂, integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
    simpa only [innerSL_apply_apply, hvec_exp] using
      congrArg (η_tilde * ·) ((innerSL ℝ lam).integral_comp_comm hvec_int)
  have hi3 : ∫ ω, term₃ ω ∂(P_f.prod P_a) =
      (γ_tilde / 2) * inner ℝ (A.toEuclideanLin x) ((R * A).toEuclideanLin x) := by
    rw [integral_prod_symm _ h3]; simp only [term₃, integral_const, probReal_univ, one_smul, h3_eq]
    rw [integral_const_mul]
    simpa only [innerSL_apply_apply, hvec_exp] using
      congrArg ((γ_tilde / 2) * ·) ((innerSL ℝ (A.toEuclideanLin x)).integral_comp_comm hvec_int)
  rw [hi1, hi2, hi3]; rfl

/-- Primal Fréchet derivative of $\mathbf{x}' \mapsto \mathcal{L}(\mathbf{x}', \bm{\lambda})$ at
$\mathbf{x}$ when $\mathbf{R}$ is symmetric. -/
theorem hasFDerivAt_augLag_fst {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    {R : Matrix (E × Fin d) (E × Fin d) ℝ} (hR : R.IsSymm)
    {x : EuclideanSpace ℝ (Fin n × Fin d)} (lam : EuclideanSpace ℝ (E × Fin d))
    (hf : ∀ i : Fin n, HasFDerivAt (f i) (innerSL ℝ (gradf i (agentBlock x i)))
      (agentBlock x i)) :
    HasFDerivAt (fun x' ↦ augLag f η_tilde γ_tilde A R x' lam)
      (innerSL ℝ (stackedGrad gradf x + η_tilde • (R * A)ᵀ.toEuclideanLin lam +
        γ_tilde • (Aᵀ * R * A).toEuclideanLin x)) x := by
  have hd1_raw : HasFDerivAt (fun x' ↦ ∑ i : Fin n, f i (agentBlock x' i))
      (∑ i : Fin n, (innerSL ℝ (gradf i (agentBlock x i))).comp (agentBlockCLM i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).comp x (agentBlockCLM i).hasFDerivAt
  have hd1 : HasFDerivAt (fun x' ↦ ∑ i : Fin n, f i (agentBlock x' i))
      (innerSL ℝ (stackedGrad gradf x)) x := by
    refine hd1_raw.congr_fderiv ?_
    ext v; rw [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, inner_eq_sum_agentBlock]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change inner ℝ (gradf i (agentBlock x i)) (agentBlock v i) = _
      rw [agentBlock_stackedGrad]
  have hd2_eq : (fun x' : EuclideanSpace ℝ (Fin n × Fin d) ↦
      η_tilde * inner ℝ lam ((R * A).toEuclideanLin x')) =
      ⇑(innerSL ℝ (η_tilde • (R * A)ᵀ.toEuclideanLin lam)) := by
    ext x'; rw [innerSL_apply_apply, inner_toEuclideanLin_right, real_inner_smul_left]
  have hd2 : HasFDerivAt (fun x' ↦ η_tilde * inner ℝ lam ((R * A).toEuclideanLin x'))
      (innerSL ℝ (η_tilde • (R * A)ᵀ.toEuclideanLin lam)) x := by
    rw [hd2_eq]; exact (innerSL ℝ (η_tilde • (R * A)ᵀ.toEuclideanLin lam)).hasFDerivAt
  have hARA_symm : (Aᵀ * R * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hR.eq, Matrix.mul_assoc]
  have hd3 : HasFDerivAt
      (fun x' ↦ (γ_tilde / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).weightedNormSq x')
      (innerSL ℝ (γ_tilde • (Aᵀ * R * A).toEuclideanLin x)) x :=
    ((hasFDerivAt_matWeightedNormSq hARA_symm x).const_mul (γ_tilde / 2)).congr_fderiv
      (by rw [← map_smul, smul_smul, div_mul_cancel₀ _ two_ne_zero])
  have heq : (fun x' ↦ augLag f η_tilde γ_tilde A R x' lam) =
      fun x' ↦ ((∑ i : Fin n, f i (agentBlock x' i)) +
        η_tilde * inner ℝ lam ((R * A).toEuclideanLin x')) +
        (γ_tilde / 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).weightedNormSq x' := by
    ext x'; rw [augLag_def, matWeightedNormSq_eq_inner, inner_toEuclideanLin_left,
      ← toEuclideanLin_mul, Matrix.mul_assoc]
  rw [heq]; exact ((hd1.add hd2).add hd3).congr_fderiv (by rw [← map_add, ← map_add])

/-- Dual Fréchet derivative of $\bm{\lambda}' \mapsto \mathcal{L}(\mathbf{x}, \bm{\lambda}')$ at
$\bm{\lambda}$ is represented by $\tilde{\eta}\mathbf{R}\mathbf{A}\mathbf{x}$. -/
theorem hasFDerivAt_augLag_snd {E : Type*} [Fintype E] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    HasFDerivAt (fun lam' ↦ augLag f η_tilde γ_tilde A R x lam')
      (innerSL ℝ (η_tilde • (R * A).toEuclideanLin x)) lam := by
  let c : ℝ := (∑ i : Fin n, f i (agentBlock x i)) +
    (γ_tilde / 2) * inner ℝ (A.toEuclideanLin x) ((R * A).toEuclideanLin x)
  have heq : (fun lam' ↦ augLag f η_tilde γ_tilde A R x lam') =
      fun lam' ↦ c + innerSL ℝ (η_tilde • (R * A).toEuclideanLin x) lam' := by
    ext lam'
    simp only [augLag_def, c, innerSL_apply_apply, real_inner_smul_left,
      real_inner_comm ((R * A).toEuclideanLin x) lam']; ring
  rw [heq]; exact (innerSL ℝ (η_tilde • (R * A).toEuclideanLin x)).hasFDerivAt.const_add c

private theorem eq_zero_of_hasFDerivAt_of_forall_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {g x_star : H}
    (hφ : HasFDerivAt φ (innerSL ℝ g) x_star) (hmin : ∀ x : H, φ x_star ≤ φ x) : g = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x_star + t • g)
  have hloc : IsLocalMin ψ 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa [ψ] using hmin (x_star + t • g)
  have hpath : HasDerivAt (fun t : ℝ ↦ x_star + t • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x_star
  have hf0 : HasFDerivAt φ (innerSL ℝ g) (x_star + (0 : ℝ) • g) := by
    simpa only [zero_smul, add_zero] using hφ
  have hd : HasDerivAt ψ (‖g‖ ^ 2) 0 := by
    simpa [ψ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hd))

private theorem eq_zero_of_hasFDerivAt_of_forall_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {g y_star : H}
    (hφ : HasFDerivAt φ (innerSL ℝ g) y_star) (hmax : ∀ y : H, φ y ≤ φ y_star) : g = 0 := by
  have hneg : HasFDerivAt (-φ) (innerSL ℝ (-g)) y_star :=
    hφ.neg.congr_fderiv (map_neg (innerSL ℝ) g).symm
  exact neg_eq_zero.mp (eq_zero_of_hasFDerivAt_of_forall_le hneg fun y ↦ neg_le_neg (hmax y))

/-- Global saddle point of $\mathcal{L}(\mathbf{x},\bm{\lambda})$. -/
def IsAugLagSaddlePoint {E : Type*} [Fintype E] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x_star : EuclideanSpace ℝ (Fin n × Fin d)) (lam_star : EuclideanSpace ℝ (E × Fin d)) : Prop :=
  (∀ lam, augLag f η_tilde γ_tilde A R x_star lam ≤
    augLag f η_tilde γ_tilde A R x_star lam_star) ∧
  (∀ x, augLag f η_tilde γ_tilde A R x_star lam_star ≤ augLag f η_tilde γ_tilde A R x lam_star)

theorem isAugLagSaddlePoint_def {E : Type*} [Fintype E] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η_tilde γ_tilde : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x_star : EuclideanSpace ℝ (Fin n × Fin d)) (lam_star : EuclideanSpace ℝ (E × Fin d)) :
    IsAugLagSaddlePoint f η_tilde γ_tilde A R x_star lam_star =
      ((∀ lam, augLag f η_tilde γ_tilde A R x_star lam ≤
          augLag f η_tilde γ_tilde A R x_star lam_star) ∧
        (∀ x, augLag f η_tilde γ_tilde A R x_star lam_star ≤
          augLag f η_tilde γ_tilde A R x lam_star)) := rfl

@[simp, grind =] theorem isAugLagSaddlePoint_iff {E : Type*} [Fintype E] {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {η_tilde γ_tilde : ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n × Fin d)} {lam_star : EuclideanSpace ℝ (E × Fin d)} :
    IsAugLagSaddlePoint f η_tilde γ_tilde A R x_star lam_star ↔
      (∀ lam, augLag f η_tilde γ_tilde A R x_star lam ≤
        augLag f η_tilde γ_tilde A R x_star lam_star) ∧
      (∀ x, augLag f η_tilde γ_tilde A R x_star lam_star ≤
        augLag f η_tilde γ_tilde A R x lam_star) := Iff.rfl

/-- KKT stationarity equivalence of the expected augmented Lagrangian on a connected network. -/
theorem augLag_kkt_iff_consensus_stationary {n d : ℕ} (hn : 0 < n)
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η_tilde γ_tilde : ℝ} (hη : η_tilde ≠ 0)
    {r : (Fin n × Fin n) × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)) :
    (stackedGrad gradf x + η_tilde • (maskDiag r * graphIncidence D d)ᵀ.toEuclideanLin lam +
        γ_tilde •
          ((graphIncidence D d)ᵀ * maskDiag r * graphIncidence D d).toEuclideanLin x = 0 ∧
      η_tilde • (maskDiag r * graphIncidence D d).toEuclideanLin x = 0) ↔
    (x = oneTensor n (netAvg x) ∧ globalGrad gradf (netAvg x) = 0 ∧
      (maskDiag r * graphIncidence D d)ᵀ.toEuclideanLin lam =
        -(η_tilde⁻¹ • stackedGrad gradf x)) := by
  let A := graphIncidence D d
  let R := maskDiag r
  constructor
  · rintro ⟨hx0, hlam0⟩
    have hRAx : (R * A).toEuclideanLin x = 0 := (smul_eq_zero.mp hlam0).resolve_left hη
    have hAx : A.toEuclideanLin x = 0 := (toEuclideanLin_maskDiag_mul_eq_zero_iff hr A x).mp hRAx
    have hall := (toEuclideanLin_graphIncidence_eq_zero_iff_consensus hD hG x).mp hAx
    have hcons : x = oneTensor n (netAvg x) := by
      have hK0 := (weightedNormSq_consensusMat_eq_zero_iff hn x).mpr hall
      rwa [← norm_sq_toEuclideanLin_consensusMat, sq_eq_zero_iff, norm_eq_zero,
        toEuclideanLin_consensusMat_of_pos hn, sub_eq_zero] at hK0
    have hARA : (Aᵀ * R * A).toEuclideanLin x = 0 := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul, hRAx, map_zero]
    rw [hARA, smul_zero, add_zero] at hx0
    have hdual : (R * A)ᵀ.toEuclideanLin lam = -(η_tilde⁻¹ • stackedGrad gradf x) := by
      have h1 : η_tilde • (R * A)ᵀ.toEuclideanLin lam = -stackedGrad gradf x :=
        eq_neg_of_add_eq_zero_right hx0
      calc (R * A)ᵀ.toEuclideanLin lam = η_tilde⁻¹ • (η_tilde • (R * A)ᵀ.toEuclideanLin lam) := by
            rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
        _ = -(η_tilde⁻¹ • stackedGrad gradf x) := by rw [h1, smul_neg]
    have havg0 : netAvg (stackedGrad gradf x + η_tilde • (R * A)ᵀ.toEuclideanLin lam) = 0 := by
      rw [hx0, netAvg_zero]
    have havg_dual : netAvg ((R * A)ᵀ.toEuclideanLin lam) = 0 := by
      rw [Matrix.transpose_mul, toEuclideanLin_mul]
      exact netAvg_toEuclideanLin_graphIncidence_transpose D _
    rw [netAvg_add, netAvg_smul, havg_dual, smul_zero, add_zero] at havg0
    exact ⟨hcons, by rw [← netAvg_stackedGrad_oneTensor, ← hcons, havg0], hdual⟩
  · rintro ⟨hcons, _, hdual⟩
    have hAx : A.toEuclideanLin x = 0 := by
      rw [hcons]; exact toEuclideanLin_graphIncidence_oneTensor D (netAvg x)
    have hRAx : (R * A).toEuclideanLin x = 0 := by rw [toEuclideanLin_mul, hAx, map_zero]
    have hARA : (Aᵀ * R * A).toEuclideanLin x = 0 := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul, hRAx, map_zero]
    refine ⟨?_, by rw [hRAx, smul_zero]⟩
    rw [hdual, hARA, smul_zero, add_zero, smul_neg, smul_smul, mul_inv_cancel₀ hη, one_smul,
      add_neg_cancel]

/-- Any global saddle point of `augLag` on a connected network with $\tilde{\eta} \ne 0$ and
strictly positive diagonal `R` is consensual and globally minimizes `globalObj f`. -/
theorem IsAugLagSaddlePoint.consensus_and_isMin_globalObj {n d : ℕ} (hn : 0 < n)
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {η_tilde γ_tilde : ℝ} (hη : η_tilde ≠ 0)
    {r : (Fin n × Fin n) × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    {x_star : EuclideanSpace ℝ (Fin n × Fin d)}
    {lam_star : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)}
    (hsad : IsAugLagSaddlePoint f η_tilde γ_tilde
      (graphIncidence D d) (maskDiag r) x_star lam_star) :
    x_star = oneTensor n (netAvg x_star) ∧
      ∀ z : EuclideanSpace ℝ (Fin d), globalObj f (netAvg x_star) ≤ globalObj f z := by
  have hRAx : (maskDiag r * graphIncidence D d).toEuclideanLin x_star = 0 := by
    by_contra hne
    have hpos : 0 < ‖(maskDiag r * graphIncidence D d).toEuclideanLin x_star‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hle := hsad.1
      (lam_star + η_tilde⁻¹ • (maskDiag r * graphIncidence D d).toEuclideanLin x_star)
    rw [augLag_def, augLag_def, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hle
    have hmul : η_tilde * (η_tilde⁻¹ *
        ‖(maskDiag r * graphIncidence D d).toEuclideanLin x_star‖ ^ 2) =
        ‖(maskDiag r * graphIncidence D d).toEuclideanLin x_star‖ ^ 2 := by field_simp [hη]
    linarith
  have hAx : (graphIncidence D d).toEuclideanLin x_star = 0 :=
    (toEuclideanLin_maskDiag_mul_eq_zero_iff hr _ x_star).mp hRAx
  have hall := (toEuclideanLin_graphIncidence_eq_zero_iff_consensus hD hG x_star).mp hAx
  have hcons : x_star = oneTensor n (netAvg x_star) := by
    have hK0 := (weightedNormSq_consensusMat_eq_zero_iff hn x_star).mpr hall
    rwa [← norm_sq_toEuclideanLin_consensusMat, sq_eq_zero_iff, norm_eq_zero,
      toEuclideanLin_consensusMat_of_pos hn, sub_eq_zero] at hK0
  refine ⟨hcons, fun z ↦ ?_⟩
  have hmin := hsad.2 (oneTensor n z)
  have hAz : (graphIncidence D d).toEuclideanLin (oneTensor n z) = 0 :=
    toEuclideanLin_graphIncidence_oneTensor D z
  have hRAz : (maskDiag r * graphIncidence D d).toEuclideanLin (oneTensor n z) = 0 := by
    rw [toEuclideanLin_mul, hAz, map_zero]
  rw [augLag_def, augLag_def, hRAx, hAx, hRAz, hAz] at hmin
  simp only [inner_zero_right, mul_zero, add_zero] at hmin
  have hsum_star : ∑ i : Fin n, f i (agentBlock x_star i) = ∑ i : Fin n, f i (netAvg x_star) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : agentBlock x_star i = netAvg x_star := by
        conv_lhs => rw [hcons]
        exact agentBlock_oneTensor n (netAvg x_star) i
      rw [hi]
  have hsum_z : ∑ i : Fin n, f i (agentBlock (oneTensor n z) i) = ∑ i : Fin n, f i z :=
    Finset.sum_congr rfl fun i _ ↦ by rw [agentBlock_oneTensor]
  rw [hsum_star, hsum_z] at hmin; rw [globalObj_def, globalObj_def]
  exact mul_le_mul_of_nonneg_left hmin (by positivity)

/-- First-order primal-dual Fermat stationarity at any global saddle point of `augLag` when `R` is
symmetric and each $f_i$ is Fréchet differentiable at $\mathbf{x}^\star_i$. -/
theorem IsAugLagSaddlePoint.primal_dual_stationary {E : Type*} [Fintype E] [DecidableEq E]
    {n d : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η_tilde γ_tilde : ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ} (hR : R.IsSymm)
    {x_star : EuclideanSpace ℝ (Fin n × Fin d)} {lam_star : EuclideanSpace ℝ (E × Fin d)}
    (hsad : IsAugLagSaddlePoint f η_tilde γ_tilde A R x_star lam_star)
    (hf : ∀ i : Fin n, HasFDerivAt (f i) (innerSL ℝ (gradf i (agentBlock x_star i)))
      (agentBlock x_star i)) :
    stackedGrad gradf x_star + η_tilde • (R * A)ᵀ.toEuclideanLin lam_star +
        γ_tilde • (Aᵀ * R * A).toEuclideanLin x_star = 0 ∧
      η_tilde • (R * A).toEuclideanLin x_star = 0 :=
  ⟨eq_zero_of_hasFDerivAt_of_forall_le (hasFDerivAt_augLag_fst η_tilde γ_tilde A hR lam_star hf)
      hsad.2,
    eq_zero_of_hasFDerivAt_of_forall_ge (hasFDerivAt_augLag_snd f η_tilde γ_tilde A R x_star
      lam_star) hsad.1⟩

/-- Every global saddle point $(\mathbf{x}^\star, \bm{\lambda}^\star)$ of `augLag` on a connected
network with $\tilde{\eta} \ne 0$, strictly positive diagonal selection probabilities $r_e > 0$,
and Fréchet-differentiable local objectives satisfies both primal-dual first-order stationarity
equations, achieves consensus $\mathbf{x}^\star = \mathbf{1}_\otimes \bar{\mathbf{x}}^\star$,
satisfies $\nabla F(\bar{\mathbf{x}}^\star) = \mathbf{0}$, and pins down
$(\mathbf{R}\mathbf{A})^\top \bm{\lambda}^\star =
-\tilde{\eta}^{-1} \nabla \mathbf{f}(\mathbf{x}^\star)$. -/
theorem IsAugLagSaddlePoint.kkt_stationary {n d : ℕ} (hn : 0 < n)
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) (hG : G.Connected)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η_tilde γ_tilde : ℝ} (hη : η_tilde ≠ 0)
    {r : (Fin n × Fin n) × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    {x_star : EuclideanSpace ℝ (Fin n × Fin d)}
    {lam_star : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)}
    (hsad : IsAugLagSaddlePoint f η_tilde γ_tilde
      (graphIncidence D d) (maskDiag r) x_star lam_star)
    (hf : ∀ i : Fin n, HasFDerivAt (f i) (innerSL ℝ (gradf i (agentBlock x_star i)))
      (agentBlock x_star i)) :
    (stackedGrad gradf x_star +
        η_tilde • (maskDiag r * graphIncidence D d)ᵀ.toEuclideanLin lam_star +
        γ_tilde •
          ((graphIncidence D d)ᵀ * maskDiag r * graphIncidence D d).toEuclideanLin x_star = 0 ∧
      η_tilde • (maskDiag r * graphIncidence D d).toEuclideanLin x_star = 0) ∧
    x_star = oneTensor n (netAvg x_star) ∧
    globalGrad gradf (netAvg x_star) = 0 ∧
    (maskDiag r * graphIncidence D d)ᵀ.toEuclideanLin lam_star =
      -(η_tilde⁻¹ • stackedGrad gradf x_star) := by
  have hpds := hsad.primal_dual_stationary (isSymm_maskDiag r) hf
  exact ⟨hpds, (augLag_kkt_iff_consensus_stationary hn hD hG gradf hη hr x_star lam_star).mp hpds⟩

end Papers.arxiv_2410_18774
