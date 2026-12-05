module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Graph Laplacian Preliminaries, and Problem Formulations

Core definitions, canonical Euclidean and graph-Laplacian carriers, optimization problem
formulations, and predefined-time time-base generator (TBG) contraction predicates for
`arXiv:2409.03188`.

## Main declarations

- **Function regularity**: `IsMSmooth`, `IsGenSmooth`, `IsStrongConvexGrad`.
- **Graph Laplacian & Kronecker structure**: `WeightedGraphLaplacian`,
  `WeightedGraphLaplacian.supportGraph`, `WeightedGraphLaplacian.IsConnected`,
  `WeightedGraphLaplacian.toWeightedGraph`, `lapKronecker`, `ConnectedLaplacianData`,
  `WeightedGraphLaplacian.connectedLaplacianData_of_connected`,
  `WeightedGraphLaplacian.isConnected_iff_connectedLaplacianData`,
  `SimpleGraph.Connected.lapMatrix_eigenvalues_and_consensus`,
  `WeightedGraphLaplacian.eigenvalues_and_consensus`, `laplacian_consensus_iff`,
  `lapKronecker_consensus_iff`, `lapKronecker_consensus_iff_of_simpleGraph`,
  `lapKronecker_consensus_iff_of_data`.
- **Optimization problems**: `IsRAPFeasible`, `IsRAPOptimal`, `IsRAPLocalOptimal`, `IsRAPKKT`,
  `IsConsensusFeasible`, `IsConsensusOptimal`, `IsConsensusLocalOptimal`, `IsConsensusKKT`.
- **Predefined-time convergence & TBGs**: `AchievesPredefinedTimeApproxConv`,
  `AchievesPredefinedTimeNeighborhoodConv`, `AchievesPredefinedTimeOpt`,
  `IsTBGBoundA`, `AdmitsPredefinedTimeMuContraction`, `IsGenTBGBoundB`, `AdmitsGenTBGContraction`.

## Source correspondence

- Section 2 (`pre9.4.tex:196-222`): `IsMSmooth`, `IsGenSmooth`, `ConvexOn`, `StrictConvexOn`,
  `StrongConvexOn`, and `IsStrongConvexGrad`.
- Section 3.1 (`pre9.4.tex:227-252`):
  `IsRAPFeasible`, `IsRAPOptimal`, `IsRAPKKT`, `IsConsensusFeasible`, `IsConsensusOptimal`,
  `IsConsensusKKT`, `WeightedGraphLaplacian`, `WeightedGraphLaplacian.IsConnected`,
  `WeightedGraphLaplacian.connectedLaplacianData_of_connected`, `laplacian_consensus_iff`, and
  `WeightedGraphLaplacian.eigenvalues_and_consensus`.
- Section 3.2 & Section 4.1 (`pre9.4.tex:257-350`):
  `AchievesPredefinedTimeApproxConv`, `AchievesPredefinedTimeOpt`, `IsTBGBoundA`,
  `AdmitsPredefinedTimeMuContraction`, `IsGenTBGBoundB`, and `AdmitsGenTBGContraction`.
-/

public section

open Filter Matrix PaperLib SimpleGraph
open scoped Kronecker Topology

namespace Papers.arxiv_2409_03188

/-! ### Smoothness and Convexity Definitions (Section 2) -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A continuously differentiable function `f : E → ℝ` is `M`-smooth (`M > 0`) if it is
differentiable and its gradient is `M`-Lipschitz:
`‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖` for all `z₁, z₂`. -/
def IsMSmooth (M : ℝ) (f : E → ℝ) : Prop :=
  0 < M ∧ (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
    Differentiable ℝ f

theorem isMSmooth_def {M : ℝ} {f : E → ℝ} :
    IsMSmooth M f ↔
      0 < M ∧ (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
        Differentiable ℝ f := by
  unfold IsMSmooth
  rfl

@[simp]
theorem isMSmooth_iff {M : ℝ} {f : E → ℝ} :
    IsMSmooth M f ↔
      0 < M ∧ (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
        Differentiable ℝ f :=
  isMSmooth_def

theorem IsMSmooth.pos {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) : 0 < M := hf.1

theorem IsMSmooth.lip {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) (z₁ z₂ : E) :
    ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ := hf.2.1 z₁ z₂

theorem IsMSmooth.differentiable {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) :
    Differentiable ℝ f := hf.2.2

theorem IsMSmooth.continuous_grad {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) :
    Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨M, hf.pos.le⟩) fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hf.lip z₁ z₂).continuous

/-- Local Lipschitz continuity of `gradient f` on bounded sets (automatic for every `C²` or
`M`-smooth function). -/
def HasLocallyLipschitzGrad (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ R : ℝ, 0 ≤ R →
    ∃ K : ℝ, ∀ z₁ z₂ : E, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
      ‖gradient f z₁ - gradient f z₂‖ ≤ K * ‖z₁ - z₂‖

theorem hasLocallyLipschitzGrad_def {f : E → ℝ} :
    HasLocallyLipschitzGrad f ↔
      Differentiable ℝ f ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ, ∀ z₁ z₂ : E, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
          ‖gradient f z₁ - gradient f z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  unfold HasLocallyLipschitzGrad
  rfl

@[simp]
theorem hasLocallyLipschitzGrad_iff {f : E → ℝ} :
    HasLocallyLipschitzGrad f ↔
      Differentiable ℝ f ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ, ∀ z₁ z₂ : E, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
          ‖gradient f z₁ - gradient f z₂‖ ≤ K * ‖z₁ - z₂‖ :=
  hasLocallyLipschitzGrad_def

theorem HasLocallyLipschitzGrad.differentiable {f : E → ℝ}
    (hf : HasLocallyLipschitzGrad f) : Differentiable ℝ f := hf.1

theorem HasLocallyLipschitzGrad.bound {f : E → ℝ}
    (hf : HasLocallyLipschitzGrad f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ z₂ : E, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
      ‖gradient f z₁ - gradient f z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  obtain ⟨K, hK⟩ := hf.2 R hR
  exact ⟨max K 0, le_max_right _ _, fun z₁ z₂ hz₁ hz₂ ↦
    (hK z₁ z₂ hz₁ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

theorem HasLocallyLipschitzGrad.continuous_grad {f : E → ℝ}
    (hf : HasLocallyLipschitzGrad f) : Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨K, hK0, hK⟩ := hf.bound (by positivity : 0 ≤ ‖x‖ + 1)
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min 1 (eps / K'), lt_min zero_lt_one (div_pos heps hK'), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hye : ‖y - x‖ < eps / K' := lt_of_lt_of_le hy (min_le_right _ _)
  have hyR : ‖y‖ ≤ ‖x‖ + 1 := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := add_le_add hy1.le le_rfl
      _ = ‖x‖ + 1 := add_comm _ _
  have hxR : ‖x‖ ≤ ‖x‖ + 1 := le_add_of_nonneg_right zero_le_one
  calc ‖gradient f y - gradient f x‖
      ≤ K * ‖y - x‖ := hK y x hyR hxR
    _ ≤ K' * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ < K' * (eps / K') := mul_lt_mul_of_pos_left hye hK'
    _ = eps := mul_div_cancel₀ eps hK'.ne'

theorem IsMSmooth.hasLocallyLipschitzGrad {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) :
    HasLocallyLipschitzGrad f :=
  ⟨hf.differentiable, fun _ _ ↦ ⟨M, fun z₁ z₂ _ _ ↦ hf.lip z₁ z₂⟩⟩

/-- A continuously differentiable function `f : E → ℝ` is `(M, Mtilde)`-generalized smooth if
`M ≥ 0`, `Mtilde ≥ 0`, `M + Mtilde ≠ 0`, `f` is differentiable with continuous gradient, and
`‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ + Mtilde` for all `z₁, z₂`. -/
def IsGenSmooth (M Mtilde : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ Mtilde ∧ M + Mtilde ≠ 0 ∧
    (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ + Mtilde) ∧
    Differentiable ℝ f ∧ Continuous (gradient f)

theorem isGenSmooth_def {M Mtilde : ℝ} {f : E → ℝ} :
    IsGenSmooth M Mtilde f ↔
      0 ≤ M ∧ 0 ≤ Mtilde ∧ M + Mtilde ≠ 0 ∧
        (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ + Mtilde) ∧
        Differentiable ℝ f ∧ Continuous (gradient f) := by
  unfold IsGenSmooth
  rfl

@[simp]
theorem isGenSmooth_iff {M Mtilde : ℝ} {f : E → ℝ} :
    IsGenSmooth M Mtilde f ↔
      0 ≤ M ∧ 0 ≤ Mtilde ∧ M + Mtilde ≠ 0 ∧
        (∀ z₁ z₂ : E, ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ + Mtilde) ∧
        Differentiable ℝ f ∧ Continuous (gradient f) :=
  isGenSmooth_def

theorem IsGenSmooth.lip {M Mtilde : ℝ} {f : E → ℝ} (hf : IsGenSmooth M Mtilde f)
    (z₁ z₂ : E) : ‖gradient f z₁ - gradient f z₂‖ ≤ M * ‖z₁ - z₂‖ + Mtilde :=
  hf.2.2.2.1 z₁ z₂

theorem IsGenSmooth.differentiable {M Mtilde : ℝ} {f : E → ℝ} (hf : IsGenSmooth M Mtilde f) :
    Differentiable ℝ f := hf.2.2.2.2.1

theorem IsGenSmooth.continuous_grad {M Mtilde : ℝ} {f : E → ℝ} (hf : IsGenSmooth M Mtilde f) :
    Continuous (gradient f) := hf.2.2.2.2.2

/-- Every `M`-smooth function is `(M, 0)`-generalized smooth. -/
theorem IsMSmooth.isGenSmooth {M : ℝ} {f : E → ℝ} (hf : IsMSmooth M f) :
    IsGenSmooth M 0 f := by
  refine ⟨hf.pos.le, le_rfl, ?_, fun z₁ z₂ ↦ ?_, hf.differentiable, hf.continuous_grad⟩
  · linarith [hf.pos]
  · simpa using hf.lip z₁ z₂

/-- First-order `l`-strong convexity (`l > 0`) for a differentiable function `f`:
`f z₁ + ⟪gradient f z₁, z₂ - z₁⟫_ℝ + (l / 2) * ‖z₂ - z₁‖ ^ 2 ≤ f z₂` for all `z₁, z₂`. -/
def IsStrongConvexGrad (l : ℝ) (f : E → ℝ) : Prop :=
  0 < l ∧
    (∀ z₁ z₂ : E,
      f z₁ + inner ℝ (gradient f z₁) (z₂ - z₁) + (l / 2) * ‖z₂ - z₁‖ ^ 2 ≤ f z₂) ∧
    Differentiable ℝ f

theorem isStrongConvexGrad_def {l : ℝ} {f : E → ℝ} :
    IsStrongConvexGrad l f ↔
      0 < l ∧
        (∀ z₁ z₂ : E,
          f z₁ + inner ℝ (gradient f z₁) (z₂ - z₁) + (l / 2) * ‖z₂ - z₁‖ ^ 2 ≤ f z₂) ∧
        Differentiable ℝ f := by
  unfold IsStrongConvexGrad
  rfl

@[simp]
theorem isStrongConvexGrad_iff {l : ℝ} {f : E → ℝ} :
    IsStrongConvexGrad l f ↔
      0 < l ∧
        (∀ z₁ z₂ : E,
          f z₁ + inner ℝ (gradient f z₁) (z₂ - z₁) + (l / 2) * ‖z₂ - z₁‖ ^ 2 ≤ f z₂) ∧
        Differentiable ℝ f :=
  isStrongConvexGrad_def

theorem IsStrongConvexGrad.pos {l : ℝ} {f : E → ℝ} (hf : IsStrongConvexGrad l f) : 0 < l := hf.1

theorem IsStrongConvexGrad.ineq {l : ℝ} {f : E → ℝ} (hf : IsStrongConvexGrad l f) (z₁ z₂ : E) :
    f z₁ + inner ℝ (gradient f z₁) (z₂ - z₁) + (l / 2) * ‖z₂ - z₁‖ ^ 2 ≤ f z₂ :=
  hf.2.1 z₁ z₂

theorem IsStrongConvexGrad.differentiable {l : ℝ} {f : E → ℝ} (hf : IsStrongConvexGrad l f) :
    Differentiable ℝ f := hf.2.2

/-- First-order `l`-strong convexity implies `l`-strong monotonicity of the gradient. -/
theorem IsStrongConvexGrad.strongMonotone {l : ℝ} {f : E → ℝ} (hf : IsStrongConvexGrad l f)
    (z₁ z₂ : E) :
    l * ‖z₂ - z₁‖ ^ 2 ≤ inner ℝ (gradient f z₂ - gradient f z₁) (z₂ - z₁) := by
  have h1 := hf.ineq z₁ z₂
  have h2 := hf.ineq z₂ z₁
  have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖z₂ - z₁‖ ^ 2 := by rw [norm_sub_rev]
  have hlin : inner ℝ (gradient f z₂) (z₁ - z₂) = -inner ℝ (gradient f z₂) (z₂ - z₁) := by
    rw [← neg_sub, inner_neg_right]
  have hsub : inner ℝ (gradient f z₂ - gradient f z₁) (z₂ - z₁) =
      inner ℝ (gradient f z₂) (z₂ - z₁) - inner ℝ (gradient f z₁) (z₂ - z₁) :=
    inner_sub_left _ _ _
  have hhalf : l / 2 * ‖z₂ - z₁‖ ^ 2 + l / 2 * ‖z₂ - z₁‖ ^ 2 = l * ‖z₂ - z₁‖ ^ 2 := by ring
  rw [hnorm, hlin] at h2
  linarith

end Regularity

/-! ### Graph Laplacian and Kronecker Preliminaries (Section 2 & Lemma 3.1) -/

section GraphLaplacian

/-- Symmetric weighted graph Laplacian on a finite vertex set `V`:
off-diagonal entries `L i j = -w i j` with `w i j = w j i ≥ 0`, and diagonal entries
`L i i = ∑ j ≠ i, w i j`. -/
structure WeightedGraphLaplacian (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Symmetric nonnegative edge weight matrix. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  /-- Undirected graph symmetry `w i j = w j i`. -/
  weight_symm : ∀ i j, weight i j = weight j i
  /-- No self-loops `w i i = 0`. -/
  weight_diag : ∀ i, weight i i = 0

/-- The Laplacian matrix `L` associated with a weighted undirected graph. -/
def WeightedGraphLaplacian.matrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k : V, W.weight i k else -W.weight i j

@[simp]
theorem WeightedGraphLaplacian.matrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) (i j : V) :
    W.matrix i j = if i = j then ∑ k : V, W.weight i k else -W.weight i j := by
  unfold WeightedGraphLaplacian.matrix
  rfl

/-- Canonical unweighted `WeightedGraphLaplacian` induced by a `SimpleGraph V`. -/
def WeightedGraphLaplacian.ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : WeightedGraphLaplacian V where
  weight i j := if G.Adj i j then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by simp [G.adj_comm]
  weight_diag i := by simp

/-- The weighted Laplacian matrix of a `SimpleGraph` coincides with `SimpleGraph.lapMatrix`. -/
theorem WeightedGraphLaplacian.ofSimpleGraph_matrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (WeightedGraphLaplacian.ofSimpleGraph G).matrix = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [WeightedGraphLaplacian.ofSimpleGraph, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, SimpleGraph.degree_eq_sum_if_adj]
  · simp [WeightedGraphLaplacian.ofSimpleGraph, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, hij]

/-- Row-sum action `(L *ᵥ x) i = ∑ j, w i j * (x i - x j)`. -/
theorem WeightedGraphLaplacian.mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) (x : V → ℝ) (i : V) :
    (W.matrix *ᵥ x) i = ∑ j : V, W.weight i j * (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, WeightedGraphLaplacian.matrix_apply]
  have heq : ∀ j : V,
      (if i = j then ∑ k : V, W.weight i k else -W.weight i j) * x j =
      (if j = i then (∑ k : V, W.weight i k) * x i else 0) + (-W.weight i j * x j) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp [W.weight_diag]
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  simp only [heq, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul,
    sub_eq_add_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity `x ⬝ᵥ (L *ᵥ x) = (1 / 2) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2`. -/
theorem WeightedGraphLaplacian.dotProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) (x : V → ℝ) :
    x ⬝ᵥ (W.matrix *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W.weight i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (W.matrix *ᵥ x) = ∑ i : V, ∑ j : V, W.weight i j * x i * (x i - x j) := by
    simp only [dotProduct, W.mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : x ⬝ᵥ (W.matrix *ᵥ x) = ∑ i : V, ∑ j : V, W.weight i j * (-x j) * (x i - x j) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [W.weight_symm j i]
    ring
  have hsum : 2 * (x ⬝ᵥ (W.matrix *ᵥ x)) =
      ∑ i : V, ∑ j : V, W.weight i j * (x i - x j) ^ 2 := by
    have hadd := congrArg₂ (· + ·) h1 h2
    rw [← two_mul, ← Finset.sum_add_distrib] at hadd
    rw [hadd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Kronecker-lifted Laplacian `L ⊗ₖ I_n` acting on stacked agent states in `V × Fin n`. -/
def lapKronecker {V : Type*} (L : Matrix V V ℝ) (n : ℕ) :
    Matrix (V × Fin n) (V × Fin n) ℝ :=
  L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

theorem lapKronecker_def {V : Type*} (L : Matrix V V ℝ) (n : ℕ) :
    lapKronecker L n = L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold lapKronecker
  rfl

@[simp]
theorem lapKronecker_apply {V : Type*} (L : Matrix V V ℝ) (n : ℕ)
    (i j : V) (k l : Fin n) :
    lapKronecker L n (i, k) (j, l) = L i j * (if k = l then 1 else 0) := by
  simp [lapKronecker_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Spectral data certifying Assumption 1 and Lemma 3.1:
a symmetric positive semidefinite Laplacian `L` on `N ≥ 2` agents with consensus kernel
`L *ᵥ x = 0 ↔ ∀ i j, x i = x j`, positive Fiedler eigenvalue `λ₂ > 0`, and upper eigenvalue
bound `λN2 ≥ λ₂ ^ 2` for `L ^ 2`. -/
structure ConnectedLaplacianData {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) : Prop where
  /-- At least two agents (`N ≥ 2`), excluding degenerate single-agent graphs. -/
  two_le_card : 2 ≤ Fintype.card V
  /-- Symmetry of the undirected graph Laplacian. -/
  isSymm : L.IsSymm
  /-- Positive semidefiniteness of the Laplacian. -/
  posSemidef : L.PosSemidef
  /-- Consensus kernel characterization: `L *ᵥ x = 0 ↔ ∀ i j, x i = x j`. -/
  ker_consensus : ∀ x : V → ℝ, L *ᵥ x = 0 ↔ ∀ i j : V, x i = x j
  /-- Fiedler (second smallest) eigenvalue `λ₂(L) > 0` and largest squared eigenvalue `λ_N(L²)`. -/
  exists_eigs : ∃ lam2 lamN2 : ℝ, 0 < lam2 ∧ lam2 ^ 2 ≤ lamN2 ∧
    (∀ x : V → ℝ, (∑ i : V, x i) = 0 → lam2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x)) ∧
    (∀ x : V → ℝ, (L *ᵥ x) ⬝ᵥ (L *ᵥ x) ≤ lamN2 * (x ⬝ᵥ x))

/-- Any vertex set carrying `ConnectedLaplacianData` has at least two distinct vertices. -/
theorem ConnectedLaplacianData.nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : ConnectedLaplacianData L) : Nontrivial V :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := hL.two_le_card; omega)

/-- Support simple graph of a weighted graph Laplacian, with `(i, j)` adjacent iff `0 < w i j`. -/
def WeightedGraphLaplacian.supportGraph {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : SimpleGraph V where
  Adj i j := 0 < W.weight i j
  symm := ⟨fun i j h ↦ by rwa [W.weight_symm]⟩
  loopless := ⟨fun i h ↦ by linarith [W.weight_diag i]⟩

@[simp]
theorem WeightedGraphLaplacian.supportGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) (i j : V) :
    W.supportGraph.Adj i j ↔ 0 < W.weight i j := by
  unfold WeightedGraphLaplacian.supportGraph
  rfl

/-- Assumption 1: the weighted graph on `V` is undirected and connected on
`N ≥ 2` agents (`2 ≤ Fintype.card V` and `W.supportGraph.Connected`). -/
def WeightedGraphLaplacian.IsConnected {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : Prop :=
  2 ≤ Fintype.card V ∧ W.supportGraph.Connected

theorem WeightedGraphLaplacian.isConnected_def {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedGraphLaplacian V} :
    W.IsConnected ↔ 2 ≤ Fintype.card V ∧ W.supportGraph.Connected := by
  unfold WeightedGraphLaplacian.IsConnected
  rfl

@[simp]
theorem WeightedGraphLaplacian.isConnected_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedGraphLaplacian V} :
    W.IsConnected ↔ 2 ≤ Fintype.card V ∧ W.supportGraph.Connected :=
  WeightedGraphLaplacian.isConnected_def

/-- Canonical `SimpleGraph.WeightedGraph V` associated to `W : WeightedGraphLaplacian V`. -/
noncomputable def WeightedGraphLaplacian.toWeightedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : SimpleGraph.WeightedGraph V where
  graph := W.supportGraph
  weight := W.weight
  weight_symm := W.weight_symm
  weight_pos_of_adj h := (W.supportGraph_adj _ _).mp h
  weight_eq_zero_of_not_adj {u v} h :=
    le_antisymm (not_lt.mp fun hlt ↦ h ((W.supportGraph_adj u v).mpr hlt)) (W.weight_nonneg u v)

@[simp]
theorem WeightedGraphLaplacian.toWeightedGraph_graph {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : W.toWeightedGraph.graph = W.supportGraph := by
  unfold WeightedGraphLaplacian.toWeightedGraph
  rfl

@[simp]
theorem WeightedGraphLaplacian.toWeightedGraph_weight {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : W.toWeightedGraph.weight = W.weight := by
  unfold WeightedGraphLaplacian.toWeightedGraph
  rfl

/-- The weighted Laplacian of `W.toWeightedGraph` coincides with `W.matrix`. -/
theorem WeightedGraphLaplacian.toWeightedGraph_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedGraphLaplacian V) : W.toWeightedGraph.laplacian = W.matrix := by
  ext i j
  rw [SimpleGraph.WeightedGraph.laplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  simp only [SimpleGraph.WeightedGraph.weightMatrix_def, Matrix.of_apply,
    WeightedGraphLaplacian.toWeightedGraph_weight, WeightedGraphLaplacian.matrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [W.weight_diag]
  · simp [hij]

/-- Lemma 3.1: Assumption 1 (`W.IsConnected`) implies all spectral and consensus
properties packaged in `ConnectedLaplacianData W.matrix`, proving `λ₂(L) > 0`, `λ_N(L²) ≥ λ₂²`,
and `L *ᵥ x = 0 ↔ ∀ i j, x i = x j` directly from graph connectivity. -/
theorem WeightedGraphLaplacian.connectedLaplacianData_of_connected
    {V : Type*} [Fintype V] [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hconn : W.IsConnected) : ConnectedLaplacianData W.matrix := by
  rcases hconn with ⟨hcard, hsg⟩
  have hgconn : W.toWeightedGraph.graph.Connected := by simpa using hsg
  have hlap : W.toWeightedGraph.laplacian = W.matrix := W.toWeightedGraph_laplacian
  refine ⟨hcard, hlap ▸ W.toWeightedGraph.isSymm_laplacian,
    hlap ▸ W.toWeightedGraph.posSemidef_laplacian, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hq : x ⬝ᵥ (W.toWeightedGraph.laplacian *ᵥ x) = 0 := by
        rw [hlap, hx, dotProduct_zero]
      exact (W.toWeightedGraph.laplacian_quad_eq_zero_iff_const hgconn x).mp hq
    · intro hx
      ext i
      simp only [W.mulVec_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hx i j, sub_self, mul_zero]
  · let lam2 : ℝ := W.toWeightedGraph.algebraicConnectivity
    let lamN2 : ℝ := max (lam2 ^ 2) (∑ i : V, ∑ j : V, W.matrix i j ^ 2)
    refine ⟨lam2, lamN2, W.toWeightedGraph.algebraicConnectivity_pos hgconn hcard,
      le_max_left _ _, ?_, ?_⟩
    · intro x hx
      rw [← hlap]
      exact W.toWeightedGraph.algebraicConnectivity_mul_dotProduct_le hx
    · intro x
      have hxx : 0 ≤ x ⬝ᵥ x := by
        simpa [dotProduct, sq] using Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hrow : ∀ i : V,
          ((W.matrix *ᵥ x) i) ^ 2 ≤ (∑ j : V, W.matrix i j ^ 2) * (x ⬝ᵥ x) := fun i ↦ by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ W.matrix i j) x
        simpa [Matrix.mulVec, dotProduct, sq] using hcs
      calc (W.matrix *ᵥ x) ⬝ᵥ (W.matrix *ᵥ x)
          = ∑ i : V, ((W.matrix *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ i : V, (∑ j : V, W.matrix i j ^ 2) * (x ⬝ᵥ x) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (∑ i : V, ∑ j : V, W.matrix i j ^ 2) * (x ⬝ᵥ x) := by rw [Finset.sum_mul]
        _ ≤ lamN2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right (le_max_right _ _) hxx

/-- Characterization of `WeightedGraphLaplacian.IsConnected` in terms of `ConnectedLaplacianData`:
connectivity of the support graph on `N ≥ 2` vertices is both sufficient and necessary. -/
theorem WeightedGraphLaplacian.isConnected_iff_connectedLaplacianData
    {V : Type*} [Fintype V] [DecidableEq V] (W : WeightedGraphLaplacian V) :
    W.IsConnected ↔ ConnectedLaplacianData W.matrix := by
  refine ⟨W.connectedLaplacianData_of_connected, fun hL ↦ ⟨hL.two_le_card, ?_⟩⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hL.two_le_card; omega)
  by_contra hnot
  have hnot_pre : ¬ W.supportGraph.Preconnected := fun hpre ↦ hnot ⟨hpre⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hnot_pre
  obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre
  classical
  let x : V → ℝ := fun w ↦ if W.supportGraph.Reachable u₀ w then 1 else 0
  have hLx : W.matrix *ᵥ x = 0 := by
    ext i
    rw [W.mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hw : 0 < W.weight i j
    · have hadj : W.supportGraph.Adj i j := (W.supportGraph_adj i j).mpr hw
      have hiff : W.supportGraph.Reachable u₀ i ↔ W.supportGraph.Reachable u₀ j :=
        ⟨fun hi ↦ hi.trans hadj.reachable, fun hj ↦ hj.trans hadj.symm.reachable⟩
      simp [x, hiff]
    · have hw0 : W.weight i j = 0 := le_antisymm (not_lt.mp hw) (W.weight_nonneg i j)
      simp [hw0]
  have hconst := (hL.ker_consensus x).mp hLx u₀ v₀
  simp [x, hnot_reach] at hconst

/-- Lemma 3.1: For a connected `SimpleGraph` on `V`, `G.lapMatrix ℝ *ᵥ x = 0` holds
if and only if all node values agree (`∀ i j, x i = x j`). -/
theorem laplacian_consensus_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (x : V → ℝ) :
    G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact ⟨fun h i j ↦ h i j (hconn i j), fun h i j _ ↦ h i j⟩

private lemma ofSimpleGraph_laplacian_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) :
    let hH := G.isHermitian_lapMatrix ℝ
    hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 ∧
      hH.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ =
        (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity ∧
      0 < hH.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ∧
      IsLeast
        {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range hH.eigenvalues}
        (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity := by
  intro hH
  have : Nonempty V := hconn.nonempty
  let X := SimpleGraph.WeightedGraph.ofSimpleGraph G
  have hX_conn : X.graph.Connected := by simpa [X] using hconn
  have hX_lap : X.laplacian = G.lapMatrix ℝ :=
    SimpleGraph.WeightedGraph.ofSimpleGraph_laplacian G
  have heig_nn : ∀ v : V, 0 ≤ hH.eigenvalues v := fun v ↦ by
    rw [hH.eigenvalues_eq]
    exact (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg _
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have he_val : ∀ k : Fin (Fintype.card V), hH.eigenvalues (e k) = hH.eigenvalues₀ k :=
    fun k ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  have heig0_nn : ∀ k : Fin (Fintype.card V), 0 ≤ hH.eigenvalues₀ k := fun k ↦ by
    rw [← he_val k]
    exact heig_nn (e k)
  let k₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let k₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  have hk₁ : hH.eigenvalues₀ k₁ = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
      rw [← hH.spectrum_real_eq_range_eigenvalues]
      exact G.zero_mem_spectrum_lapMatrix ℝ
    obtain ⟨v, hv⟩ := h0_mem
    have hle : hH.eigenvalues₀ k₁ ≤ hH.eigenvalues₀ (e.symm v) :=
      hH.eigenvalues₀_antitone (by simp only [k₁, Fin.le_def]; omega)
    have hv' : hH.eigenvalues₀ (e.symm v) = 0 := by
      rw [← he_val (e.symm v), e.apply_symm_apply, hv]
    exact le_antisymm (hv' ▸ hle) (heig0_nn k₁)
  have hspec_eq : Set.range X.isHermitian_laplacian.eigenvalues = Set.range hH.eigenvalues := by
    rw [← X.isHermitian_laplacian.spectrum_real_eq_range_eigenvalues,
      ← hH.spectrum_real_eq_range_eigenvalues, hX_lap]
  have hleast : IsLeast {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range hH.eigenvalues}
      X.algebraicConnectivity := by
    simpa [hspec_eq] using X.isLeast_nonzero_eigenvalue_algebraicConnectivity hX_conn hcard
  have hmult : (G.lapMatrix ℝ).charpoly.rootMultiplicity 0 = 1 := by
    rw [← hX_lap]
    exact X.rootMultiplicity_zero_charpoly_laplacian_eq_one hX_conn
  have hcount : (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
      hH.eigenvalues₀ k = 0).card = 1 := by
    rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map] at hmult
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      eq_comm (a := (0 : ℝ))] at hmult
    rw [← Finset.filter_val, Finset.card_val] at hmult
    rw [← hmult]
    refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [he_val k]
    · intro a _ b _ hab
      exact e.injective hab
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← he_val (e.symm v), e.apply_symm_apply]
  have hk₂_ne : hH.eigenvalues₀ k₂ ≠ 0 := by
    intro hk₂_zero
    have hsub : {k₁, k₂} ⊆
        Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ hH.eigenvalues₀ k = 0) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hk₁, hk₂_zero]
    have hne12 : k₁ ≠ k₂ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [k₁, k₂] at this
      omega
    have h2 : 2 ≤ (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
        hH.eigenvalues₀ k = 0).card := by
      calc 2 = ({k₁, k₂} : Finset (Fin (Fintype.card V))).card :=
            (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hk₂_pos : 0 < hH.eigenvalues₀ k₂ := lt_of_le_of_ne (heig0_nn k₂) (Ne.symm hk₂_ne)
  have hk₂_eq : hH.eigenvalues₀ k₂ = X.algebraicConnectivity := by
    have hge : X.algebraicConnectivity ≤ hH.eigenvalues₀ k₂ :=
      hleast.2 ⟨hk₂_ne, e k₂, he_val k₂⟩
    have hX_pos : 0 < X.algebraicConnectivity := X.algebraicConnectivity_pos hX_conn hcard
    obtain ⟨v, hv⟩ := hleast.1.2
    let k := e.symm v
    have hk_eq : hH.eigenvalues₀ k = X.algebraicConnectivity := by
      rw [← he_val k, e.apply_symm_apply, hv]
    have hk_ne_k₁ : k ≠ k₁ := fun hkk₁ ↦ by
      have : X.algebraicConnectivity = 0 := by rw [← hk_eq, hkk₁, hk₁]
      exact hX_pos.ne' this
    have hk_le_k₂ : k ≤ k₂ := by
      simp only [Fin.le_def, k₂]
      have hk_lt : k.val < Fintype.card V := k.isLt
      have hk_ne_val : k.val ≠ Fintype.card V - 1 := fun hval ↦
        hk_ne_k₁ (Fin.ext (by simp [k₁, hval]))
      omega
    have hle : hH.eigenvalues₀ k₂ ≤ X.algebraicConnectivity :=
      hk_eq ▸ hH.eigenvalues₀_antitone hk_le_k₂
    exact le_antisymm hle hge
  exact ⟨hk₁, hk₂_eq, hk₂_pos, hleast⟩

/-- Lemma 3.1 for unweighted graphs: a connected `SimpleGraph` on `N ≥ 2`
vertices satisfies `0 = λ_1 < λ_2 ≤ ... ≤ λ_N`, consensus kernel equivalence, and
`ConnectedLaplacianData (G.lapMatrix ℝ)`. -/
theorem SimpleGraph.Connected.lapMatrix_eigenvalues_and_consensus
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hconn : G.Connected) :
    0 < (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ =
        (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity ∧
      0 < (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ∧
      Antitone (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ∧
      IsLeast
        {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range (G.isHermitian_lapMatrix ℝ).eigenvalues}
        (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity ∧
      (∀ x : V → ℝ, G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, x i = x j) ∧
      ConnectedLaplacianData (G.lapMatrix ℝ) := by
  obtain ⟨hk₁, hk₂_eq, hk₂_pos, hleast⟩ := ofSimpleGraph_laplacian_eigenvalues₀ G hcard hconn
  have hof : (WeightedGraphLaplacian.ofSimpleGraph G).supportGraph = G := by
    ext i j
    by_cases h : G.Adj i j <;>
      simp [WeightedGraphLaplacian.supportGraph_adj, WeightedGraphLaplacian.ofSimpleGraph, h]
  have hWconn : (WeightedGraphLaplacian.ofSimpleGraph G).IsConnected := by
    refine ⟨hcard, ?_⟩
    rw [hof]
    exact hconn
  have hdata : ConnectedLaplacianData (G.lapMatrix ℝ) := by
    rw [← WeightedGraphLaplacian.ofSimpleGraph_matrix_eq G]
    exact (WeightedGraphLaplacian.ofSimpleGraph G).connectedLaplacianData_of_connected hWconn
  refine ⟨?_, hk₁, hk₂_eq, hk₂_pos, (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone,
    hleast, laplacian_consensus_iff G hconn, hdata⟩
  exact (SimpleGraph.WeightedGraph.ofSimpleGraph G).algebraicConnectivity_pos
    (by simpa using hconn) hcard

/-- Lemma 3.1 for weighted graphs: under `W.IsConnected`, the algebraic
connectivity `λ₂` is strictly positive, is the least nonzero eigenvalue of `W.matrix`, and
`W.matrix *ᵥ x = 0 ↔ ∀ i j, x i = x j`. -/
theorem WeightedGraphLaplacian.eigenvalues_and_consensus
    {V : Type*} [Fintype V] [DecidableEq V] (W : WeightedGraphLaplacian V)
    (hconn : W.IsConnected) :
    0 < W.toWeightedGraph.algebraicConnectivity ∧
      W.toWeightedGraph.algebraicConnectivity ∈
        Set.range W.toWeightedGraph.isHermitian_laplacian.eigenvalues ∧
      (∀ i : V, W.toWeightedGraph.isHermitian_laplacian.eigenvalues i ≠ 0 →
        W.toWeightedGraph.algebraicConnectivity ≤
          W.toWeightedGraph.isHermitian_laplacian.eigenvalues i) ∧
      (∀ x : V → ℝ, W.matrix *ᵥ x = 0 ↔ ∀ i j : V, x i = x j) := by
  rcases hconn with ⟨hcard, hsg⟩
  have hgconn : W.toWeightedGraph.graph.Connected := by simpa using hsg
  refine ⟨W.toWeightedGraph.algebraicConnectivity_pos hgconn hcard,
    W.toWeightedGraph.algebraicConnectivity_mem_range_eigenvalues hcard,
    fun i hi ↦ W.toWeightedGraph.algebraicConnectivity_le_of_eigenvalue_ne_zero hi,
    (W.connectedLaplacianData_of_connected ⟨hcard, hsg⟩).ker_consensus⟩

private lemma lapKronecker_consensus_iff_of_ker {V : Type*} [Fintype V]
    {L : Matrix V V ℝ} (hker : ∀ y : V → ℝ, L *ᵥ y = 0 ↔ ∀ i j : V, y i = y j)
    (n : ℕ) (x : V × Fin n → ℝ) :
    lapKronecker L n *ᵥ x = 0 ↔ ∀ i j : V, ∀ k : Fin n, x (i, k) = x (j, k) := by
  have hmul : ∀ i : V, ∀ k : Fin n,
      (lapKronecker L n *ᵥ x) (i, k) = (L *ᵥ fun j ↦ x (j, k)) i := by
    intro i k
    simp only [Matrix.mulVec, dotProduct, lapKronecker_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [Ne.symm hlk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  constructor
  · intro h i j k
    have hk : L *ᵥ (fun m ↦ x (m, k)) = 0 := by
      ext m
      rw [← hmul m k, h]
      rfl
    exact (hker (fun m ↦ x (m, k))).mp hk i j
  · intro h
    ext ⟨i, k⟩
    rw [hmul i k]
    have hk : L *ᵥ (fun m ↦ x (m, k)) = 0 :=
      (hker (fun m ↦ x (m, k))).mpr fun m₁ m₂ ↦ h m₁ m₂ k
    exact congrFun hk i

/-- Kronecker consensus characterization from `ConnectedLaplacianData`. -/
theorem lapKronecker_consensus_iff_of_data {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : ConnectedLaplacianData L) (n : ℕ) (x : V × Fin n → ℝ) :
    lapKronecker L n *ᵥ x = 0 ↔ ∀ i j : V, ∀ k : Fin n, x (i, k) = x (j, k) :=
  lapKronecker_consensus_iff_of_ker hL.ker_consensus n x

/-- Kronecker consensus characterization derived directly from graph connectivity
`W.IsConnected`: `(W.matrix ⊗ₖ I_n) *ᵥ x = 0` holds iff all agent vectors `x (i, ·)` agree. -/
theorem lapKronecker_consensus_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hconn : W.IsConnected) (n : ℕ) (x : V × Fin n → ℝ) :
    lapKronecker W.matrix n *ᵥ x = 0 ↔ ∀ i j : V, ∀ k : Fin n, x (i, k) = x (j, k) :=
  lapKronecker_consensus_iff_of_ker
    (W.connectedLaplacianData_of_connected hconn).ker_consensus n x

/-- Kronecker consensus characterization for a connected `SimpleGraph`. -/
theorem lapKronecker_consensus_iff_of_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (n : ℕ) (x : V × Fin n → ℝ) :
    lapKronecker (G.lapMatrix ℝ) n *ᵥ x = 0 ↔ ∀ i j : V, ∀ k : Fin n, x (i, k) = x (j, k) :=
  lapKronecker_consensus_iff_of_ker (laplacian_consensus_iff G hconn) n x

end GraphLaplacian

/-! ### Distributed Optimization Problems (Section 3.1) -/

section OptimizationProblems

/-- Canonical Euclidean agent space `ℝⁿ`. -/
abbrev AgentVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Feasibility predicate for the consensus optimization problem (3.2):
`x i = x j` for all `i, j`. -/
def IsConsensusFeasible {V : Type*} {n : ℕ} (x : V → AgentVec n) : Prop :=
  ∀ i j : V, x i = x j

@[simp]
theorem isConsensusFeasible_iff {V : Type*} {n : ℕ} {x : V → AgentVec n} :
    IsConsensusFeasible x ↔ ∀ i j : V, x i = x j := by
  unfold IsConsensusFeasible
  rfl

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Feasibility predicate for the Resource Allocation Problem (3.1):
`∑ i, x i = ∑ i, q i`. -/
def IsRAPFeasible (q : V → AgentVec n) (x : V → AgentVec n) : Prop :=
  ∑ i : V, x i = ∑ i : V, q i

@[simp]
theorem isRAPFeasible_iff {q x : V → AgentVec n} :
    IsRAPFeasible q x ↔ ∑ i : V, x i = ∑ i : V, q i := by
  unfold IsRAPFeasible
  rfl

/-- Global optimality for the Resource Allocation Problem (3.1). -/
def IsRAPOptimal (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (xStar : V → AgentVec n) : Prop :=
  IsRAPFeasible q xStar ∧
    ∀ x : V → AgentVec n, IsRAPFeasible q x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)

theorem isRAPOptimal_def {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPOptimal f q xStar ↔ IsRAPFeasible q xStar ∧
      ∀ x : V → AgentVec n, IsRAPFeasible q x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  unfold IsRAPOptimal
  rfl

@[simp]
theorem isRAPOptimal_iff {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPOptimal f q xStar ↔ IsRAPFeasible q xStar ∧
      ∀ x : V → AgentVec n, IsRAPFeasible q x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) :=
  isRAPOptimal_def

/-- Local optimality for the Resource Allocation Problem (3.1). -/
def IsRAPLocalOptimal (f : V → AgentVec n → ℝ) (q : V → AgentVec n)
    (xStar : V → AgentVec n) : Prop :=
  IsRAPFeasible q xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
    IsRAPFeasible q x → (∀ i, ‖x i - xStar i‖ < r) → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)

theorem isRAPLocalOptimal_def {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPLocalOptimal f q xStar ↔ IsRAPFeasible q xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
      IsRAPFeasible q x → (∀ i, ‖x i - xStar i‖ < r) → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  unfold IsRAPLocalOptimal
  rfl

@[simp]
theorem isRAPLocalOptimal_iff {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPLocalOptimal f q xStar ↔ IsRAPFeasible q xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
      IsRAPFeasible q x → (∀ i, ‖x i - xStar i‖ < r) → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) :=
  isRAPLocalOptimal_def

/-- Karush-Kuhn-Tucker (KKT) stationarity condition for the Resource Allocation Problem (3.1):
feasibility `∑ i, xStar i = ∑ i, q i`, existence of a Lagrange multiplier
`lam : AgentVec n` satisfying `∇ f_i(xStar_i) + lam = 0` for every agent `i`, and
differentiability of each `f_i` at `xStar_i`. -/
def IsRAPKKT (f : V → AgentVec n → ℝ) (q : V → AgentVec n) (xStar : V → AgentVec n) : Prop :=
  IsRAPFeasible q xStar ∧ (∃ lam : AgentVec n, ∀ i : V, gradient (f i) (xStar i) + lam = 0) ∧
    ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)

theorem isRAPKKT_def {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPKKT f q xStar ↔
      IsRAPFeasible q xStar ∧ (∃ lam : AgentVec n, ∀ i : V, gradient (f i) (xStar i) + lam = 0) ∧
        ∀ i : V, DifferentiableAt ℝ (f i) (xStar i) := by
  unfold IsRAPKKT
  rfl

@[simp]
theorem isRAPKKT_iff {f : V → AgentVec n → ℝ} {q xStar : V → AgentVec n} :
    IsRAPKKT f q xStar ↔
      IsRAPFeasible q xStar ∧ (∃ lam : AgentVec n, ∀ i : V, gradient (f i) (xStar i) + lam = 0) ∧
        ∀ i : V, DifferentiableAt ℝ (f i) (xStar i) :=
  isRAPKKT_def

/-- Global optimality for the consensus optimization problem (3.2). -/
def IsConsensusOptimal (f : V → AgentVec n → ℝ) (xStar : V → AgentVec n) : Prop :=
  IsConsensusFeasible xStar ∧ ∀ x : V → AgentVec n, IsConsensusFeasible x →
    ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)

theorem isConsensusOptimal_def {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusOptimal f xStar ↔ IsConsensusFeasible xStar ∧
      ∀ x : V → AgentVec n, IsConsensusFeasible x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  unfold IsConsensusOptimal
  rfl

@[simp]
theorem isConsensusOptimal_iff {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusOptimal f xStar ↔ IsConsensusFeasible xStar ∧
      ∀ x : V → AgentVec n, IsConsensusFeasible x → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) :=
  isConsensusOptimal_def

/-- Local optimality for the consensus optimization problem (3.2). -/
def IsConsensusLocalOptimal (f : V → AgentVec n → ℝ) (xStar : V → AgentVec n) : Prop :=
  IsConsensusFeasible xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
    IsConsensusFeasible x → (∀ i, ‖x i - xStar i‖ < r) →
      ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)

theorem isConsensusLocalOptimal_def {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusLocalOptimal f xStar ↔ IsConsensusFeasible xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
      IsConsensusFeasible x → (∀ i, ‖x i - xStar i‖ < r) →
        ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := by
  unfold IsConsensusLocalOptimal
  rfl

@[simp]
theorem isConsensusLocalOptimal_iff {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusLocalOptimal f xStar ↔ IsConsensusFeasible xStar ∧ ∃ r > 0, ∀ x : V → AgentVec n,
      IsConsensusFeasible x → (∀ i, ‖x i - xStar i‖ < r) →
        ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) :=
  isConsensusLocalOptimal_def

/-- Karush-Kuhn-Tucker (KKT) stationarity condition for the consensus optimization problem (3.2):
consensus `xStar i = xStar j`, zero aggregate gradient `∑ i, gradient (f i) (xStar i) = 0`, and
differentiability of each `f_i` at `xStar_i`. -/
def IsConsensusKKT (f : V → AgentVec n → ℝ) (xStar : V → AgentVec n) : Prop :=
  IsConsensusFeasible xStar ∧ ∑ i : V, gradient (f i) (xStar i) = 0 ∧
    ∀ i : V, DifferentiableAt ℝ (f i) (xStar i)

theorem isConsensusKKT_def {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusKKT f xStar ↔
      IsConsensusFeasible xStar ∧ ∑ i : V, gradient (f i) (xStar i) = 0 ∧
        ∀ i : V, DifferentiableAt ℝ (f i) (xStar i) := by
  unfold IsConsensusKKT
  rfl

@[simp]
theorem isConsensusKKT_iff {f : V → AgentVec n → ℝ} {xStar : V → AgentVec n} :
    IsConsensusKKT f xStar ↔
      IsConsensusFeasible xStar ∧ ∑ i : V, gradient (f i) (xStar i) = 0 ∧
        ∀ i : V, DifferentiableAt ℝ (f i) (xStar i) :=
  isConsensusKKT_def

end OptimizationProblems

/-! ### Predefined-Time Convergence and Time-Base Generators (Section 3.2 & 4.1) -/

section PredefinedTime

variable {E : Type*} [NormedAddCommGroup E]

/-- Definition 3.2: Trajectory `x : ℝ → E` achieves predefined-time approximate
convergence to the origin at `tp > 0` with tolerance `ε > 0` if:
1. `‖x t‖ ≤ ε` for all `t ≥ tp` (which also implies `limsup_{t → tp⁺} ‖x t‖ ≤ ε`), and
2. `lim_{t → ∞} ‖x t‖ = 0`. -/
def AchievesPredefinedTimeApproxConv (x : ℝ → E) (tp eps : ℝ) : Prop :=
  0 < tp ∧ 0 < eps ∧ (∀ t : ℝ, tp ≤ t → ‖x t‖ ≤ eps) ∧ Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)

theorem achievesPredefinedTimeApproxConv_def {x : ℝ → E} {tp eps : ℝ} :
    AchievesPredefinedTimeApproxConv x tp eps ↔
      0 < tp ∧ 0 < eps ∧ (∀ t : ℝ, tp ≤ t → ‖x t‖ ≤ eps) ∧
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  unfold AchievesPredefinedTimeApproxConv
  rfl

@[simp]
theorem achievesPredefinedTimeApproxConv_iff {x : ℝ → E} {tp eps : ℝ} :
    AchievesPredefinedTimeApproxConv x tp eps ↔
      0 < tp ∧ 0 < eps ∧ (∀ t : ℝ, tp ≤ t → ‖x t‖ ≤ eps) ∧
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) :=
  achievesPredefinedTimeApproxConv_def

/-- Neighborhood convergence variant (`pre9.4.tex:502`): `x t` enters the `R`-neighborhood of
`xStar` by predefined time `tp` and has asymptotic error bound
`limsup_{t → ∞} ‖x t - xStar‖ ≤ R`. -/
def AchievesPredefinedTimeNeighborhoodConv (x : ℝ → E) (xStar : E) (tp R : ℝ) : Prop :=
  0 < tp ∧ 0 ≤ R ∧ (∀ t : ℝ, tp ≤ t → ‖x t - xStar‖ ≤ R)

theorem achievesPredefinedTimeNeighborhoodConv_def {x : ℝ → E} {xStar : E} {tp R : ℝ} :
    AchievesPredefinedTimeNeighborhoodConv x xStar tp R ↔
      0 < tp ∧ 0 ≤ R ∧ (∀ t : ℝ, tp ≤ t → ‖x t - xStar‖ ≤ R) := by
  unfold AchievesPredefinedTimeNeighborhoodConv
  rfl

@[simp]
theorem achievesPredefinedTimeNeighborhoodConv_iff {x : ℝ → E} {xStar : E} {tp R : ℝ} :
    AchievesPredefinedTimeNeighborhoodConv x xStar tp R ↔
      0 < tp ∧ 0 ≤ R ∧ (∀ t : ℝ, tp ≤ t → ‖x t - xStar‖ ≤ R) :=
  achievesPredefinedTimeNeighborhoodConv_def

/-- Definition 3.3: Continuous-time optimization trajectory `x : ℝ → E` achieves
predefined-time convergence to `xStar` at `tp > 0` with tolerance `ε > 0`. -/
def AchievesPredefinedTimeOpt (x : ℝ → E) (xStar : E) (tp eps : ℝ) : Prop :=
  AchievesPredefinedTimeApproxConv (fun t ↦ x t - xStar) tp eps

theorem achievesPredefinedTimeOpt_def {x : ℝ → E} {xStar : E} {tp eps : ℝ} :
    AchievesPredefinedTimeOpt x xStar tp eps ↔
      AchievesPredefinedTimeApproxConv (fun t ↦ x t - xStar) tp eps := by
  unfold AchievesPredefinedTimeOpt
  rfl

@[simp]
theorem achievesPredefinedTimeOpt_iff {x : ℝ → E} {xStar : E} {tp eps : ℝ} :
    AchievesPredefinedTimeOpt x xStar tp eps ↔
      0 < tp ∧ 0 < eps ∧ (∀ t : ℝ, tp ≤ t → ‖x t - xStar‖ ≤ eps) ∧
        Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) :=
  achievesPredefinedTimeOpt_def

/-- Conditions `𝒜1)–𝒜2)` (`pre9.4.tex:308-311`) on a parameterized contraction bound
`mu : ℝ → ℝ → ℝ → ℝ` (`(t, tau, varsigma) ↦ mu t tau varsigma`):
- positivity `0 < mu t tau varsigma` for `0 ≤ tau ≤ t` and `0 < varsigma`,
- `𝒜1)`: `t ↦ mu t tau varsigma` is antitone on `[tau, ∞)` and tends to `0` as `t → ∞`,
- `𝒜2)`: `lim_{varsigma → 0⁺} mu tp 0 varsigma = 0`. -/
structure IsTBGBoundA (mu : ℝ → ℝ → ℝ → ℝ) (tp : ℝ) : Prop where
  /-- Positivity of the contraction envelope. -/
  pos : ∀ t tau varsigma, 0 ≤ tau → tau ≤ t → 0 < varsigma → 0 < mu t tau varsigma
  /-- `𝒜1)` monotonicity in `t`. -/
  antitone_t : ∀ tau varsigma, 0 ≤ tau → 0 < varsigma →
    AntitoneOn (fun t ↦ mu t tau varsigma) (Set.Ici tau)
  /-- `𝒜1)` asymptotic decay as `t → +∞`. -/
  tendsto_atTop : ∀ tau varsigma, 0 ≤ tau → 0 < varsigma →
    Tendsto (fun t ↦ mu t tau varsigma) atTop (𝓝 0)
  /-- `𝒜2)` predefined-time vanishing as `varsigma → 0⁺`. -/
  tendsto_tp_zero : Tendsto (fun varsigma ↦ mu tp 0 varsigma) (𝓝[>] 0) (𝓝 0)

/-- Definition 3.4: Evolution family `Phi varsigma t tau` admits a predefined-time
`mu` contraction at `tp > 0` if `IsTBGBoundA mu tp` and `‖Phi varsigma t tau‖ ≤ mu t tau varsigma`
for all `0 ≤ tau ≤ t` and `0 < varsigma`. -/
def AdmitsPredefinedTimeMuContraction [NormedSpace ℝ E]
    (Phi : ℝ → ℝ → ℝ → E →L[ℝ] E) (mu : ℝ → ℝ → ℝ → ℝ) (tp : ℝ) : Prop :=
  0 < tp ∧ IsTBGBoundA mu tp ∧
    ∀ varsigma t tau, 0 < varsigma → 0 ≤ tau → tau ≤ t → ‖Phi varsigma t tau‖ ≤ mu t tau varsigma

theorem admitsPredefinedTimeMuContraction_def [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ → ℝ} {tp : ℝ} :
    AdmitsPredefinedTimeMuContraction Phi mu tp ↔
      0 < tp ∧ IsTBGBoundA mu tp ∧ ∀ varsigma t tau,
        0 < varsigma → 0 ≤ tau → tau ≤ t → ‖Phi varsigma t tau‖ ≤ mu t tau varsigma := by
  unfold AdmitsPredefinedTimeMuContraction
  rfl

@[simp]
theorem admitsPredefinedTimeMuContraction_iff [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ → ℝ} {tp : ℝ} :
    AdmitsPredefinedTimeMuContraction Phi mu tp ↔
      0 < tp ∧ IsTBGBoundA mu tp ∧ ∀ varsigma t tau,
        0 < varsigma → 0 ≤ tau → tau ≤ t → ‖Phi varsigma t tau‖ ≤ mu t tau varsigma :=
  admitsPredefinedTimeMuContraction_def

/-- Conditions `ℬ1)–ℬ3)` (`pre9.4.tex:347-350`) on a generalized TBG bound
`muAlphaD alpha D t tau = D * (mu t tau) ^ alpha` with base propagator `mu : ℝ → ℝ → ℝ`:
- `mu t tau > 0`, `mu t t = 1`, semigroup law `mu t tau * mu tau s = mu t s`,
- logarithmic growth rate `deriv (fun s ↦ mu 0 s) s / mu 0 s ≥ 1` (via derivative `mu0Deriv`),
- `ℬ1)` decay `lim_{t → ∞} D * (mu t tau) ^ alpha = 0` and monotonicity in `t`,
- `ℬ2)` for every `ε > 0` there exists `α > 0` such that `D * (mu tp 0) ^ alpha ≤ ε`. -/
structure IsGenTBGBoundB (mu : ℝ → ℝ → ℝ) (mu0Deriv : ℝ → ℝ) (tp : ℝ) : Prop where
  /-- Positivity of the base kernel `mu(t, tau)`. -/
  mu_pos : ∀ t tau, 0 ≤ tau → tau ≤ t → 0 < mu t tau
  /-- Positivity of `mu(0, s)` for `0 ≤ s`. -/
  mu0_pos : ∀ s, 0 ≤ s → 0 < mu 0 s
  /-- Identity at `t = tau`: `mu(tau, tau) = 1`. -/
  mu_self : ∀ tau, 0 ≤ tau → mu tau tau = 1
  /-- Multiplicative cocycle law `mu(t, tau) * mu(tau, s) = mu(t, s)`. -/
  cocycle : ∀ s tau t, 0 ≤ s → s ≤ tau → tau ≤ t → mu t tau * mu tau s = mu t s
  /-- Relation to `mu(0, ·)`: `mu(t, tau) * mu(0, t) = mu(0, tau)`. -/
  cocycle_zero : ∀ tau t, 0 ≤ tau → tau ≤ t → mu t tau * mu 0 t = mu 0 tau
  /-- Differentiability of `s ↦ mu(0, s)` with derivative `mu0Deriv s`. -/
  hasDerivAt_mu0 : ∀ s, 0 ≤ s → HasDerivAt (fun r ↦ mu 0 r) (mu0Deriv s) s
  /-- Continuity of `mu0Deriv` on `[0, ∞)`. -/
  continuousOn_mu0Deriv : ContinuousOn mu0Deriv (Set.Ici 0)
  /-- `ℬ3)` logarithmic derivative lower bound `mu0Deriv s / mu 0 s ≥ 1`. -/
  log_deriv_ge_one : ∀ s, 0 ≤ s → 1 ≤ mu0Deriv s / mu 0 s
  /-- `ℬ1)` antitone decay in `t`. -/
  antitone_t : ∀ tau, 0 ≤ tau → AntitoneOn (fun t ↦ mu t tau) (Set.Ici tau)
  /-- `ℬ1)` asymptotic decay `mu(t, tau) → 0` as `t → ∞`. -/
  tendsto_atTop : ∀ tau, 0 ≤ tau → Tendsto (fun t ↦ mu t tau) atTop (𝓝 0)
  /-- `ℬ2)` `mu(tp, 0) < 1` so `D * (mu tp 0) ^ alpha → 0` as `alpha → ∞`. -/
  mu_tp_zero_lt_one : mu tp 0 < 1

/-- Explicit formula `μ_{α, D}(t, τ) = D * (μ(t, τ)) ^ α` (`ℬ3)`). -/
noncomputable def genTBGEnvelope (mu : ℝ → ℝ → ℝ) (alpha D t tau : ℝ) : ℝ :=
  D * (mu t tau) ^ alpha

theorem genTBGEnvelope_def {mu : ℝ → ℝ → ℝ} {alpha D t tau : ℝ} :
    genTBGEnvelope mu alpha D t tau = D * (mu t tau) ^ alpha := by
  unfold genTBGEnvelope
  rfl

@[simp]
theorem genTBGEnvelope_apply {mu : ℝ → ℝ → ℝ} {alpha D t tau : ℝ} :
    genTBGEnvelope mu alpha D t tau = D * (mu t tau) ^ alpha :=
  genTBGEnvelope_def

/-- System evolution family `Phi : ℝ → ℝ → E →L[ℝ] E` admits a generalized TBG contraction with
parameters `alpha > 0`, `D > 0` if `‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau`
for `0 ≤ tau ≤ t`. -/
def AdmitsGenTBGContraction [NormedSpace ℝ E]
    (Phi : ℝ → ℝ → E →L[ℝ] E) (mu : ℝ → ℝ → ℝ) (mu0Deriv : ℝ → ℝ)
    (tp alpha D : ℝ) : Prop :=
  0 < tp ∧ 0 < alpha ∧ 0 < D ∧ IsGenTBGBoundB mu mu0Deriv tp ∧
    ∀ t tau, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau

theorem admitsGenTBGContraction_def [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D : ℝ} :
    AdmitsGenTBGContraction Phi mu mu0Deriv tp alpha D ↔
      0 < tp ∧ 0 < alpha ∧ 0 < D ∧ IsGenTBGBoundB mu mu0Deriv tp ∧
        ∀ t tau, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau := by
  unfold AdmitsGenTBGContraction
  rfl

@[simp]
theorem admitsGenTBGContraction_iff [NormedSpace ℝ E]
    {Phi : ℝ → ℝ → E →L[ℝ] E} {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ}
    {tp alpha D : ℝ} :
    AdmitsGenTBGContraction Phi mu mu0Deriv tp alpha D ↔
      0 < tp ∧ 0 < alpha ∧ 0 < D ∧ IsGenTBGBoundB mu mu0Deriv tp ∧
        ∀ t tau, 0 ≤ tau → tau ≤ t → ‖Phi t tau‖ ≤ genTBGEnvelope mu alpha D t tau :=
  admitsGenTBGContraction_def

end PredefinedTime

end Papers.arxiv_2409_03188
