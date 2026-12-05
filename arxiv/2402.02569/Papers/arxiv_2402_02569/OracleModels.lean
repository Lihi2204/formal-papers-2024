module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.Defs
public import PaperLib.Optimization.FirstOrder.FastMix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Decentralized Mixing Matrices and First-Order Oracle Models (`arXiv:2402.02569v1`)

This module formalizes the decentralized network/matrix structures in Section 2.1 (Assumption 2.6)
and the incremental, local, and decentralized first-order oracle algorithm classes in Section 2.2
(Definitions 2.7--2.10) and Appendix B.2 (Remark B.2) of `arXiv:2402.02569v1`, reusing canonical
carriers `Optimization.aggGrad`, `Optimization.meanVec`, `Optimization.consensusVec`,
`Optimization.gossipAction`, `Optimization.secondEigenvalue`, and `Optimization.IsGossipMatrix`.

## Main declarations

- `Papers.arxiv_2402_02569.AgentMatrix`, `aggGrad`, `meanVec`, `onesMul`, `mixMul`: aggregated
  $n$-agent states in $\mathbb{R}^{n \times d}$, consensus broadcast $\mathbf{1}\bar{\mathbf{x}}$,
  and gossip mixing $\mathbf{W}\mathbf{X}$.
- `Papers.arxiv_2402_02569.secondEigenvalue`, `spectralGap`, `IsMixingMatrix`: Assumption 2.6 and
  eigenvalue bounds $0 \le \lambda_k(\mathbf{W}) \le 1$.
- `Papers.arxiv_2402_02569.ifoOracle`, `IsIFOTrajectory`, `RandomizedIFORun`: Definitions 2.7 and
  2.8.
- `Papers.arxiv_2402_02569.lfoOracle`, `DFOStep`, `ValidDFOMemory`, `DFOExecution`,
  `RealTimeDFO`: Definitions 2.9 and 2.10 and Remark B.2 in both discrete
  round-based and continuous real-time concurrent formulations.

## Source correspondence

- `main.tex`, lines 176--263 (Section 2.1--2.2) and lines 1096--1098
  (Remark B.2).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_02569

open MeasureTheory Filter Topology BigOperators PaperLib
open scoped RealInnerProductSpace

/-! ### Aggregated decentralized variables and mixing matrices (Section 2.1, Assumption 2.6) -/

/-- Aggregated state space $\mathbb{R}^{n \times d}$ of $n$ agents holding vectors in
$\mathbb{R}^d$, equipped with the Euclidean/Frobenius $L^2$ norm. -/
abbrev AgentMatrix (n d : ℕ) : Type :=
  WithLp 2 (Fin n → EuclideanSpace ℝ (Fin d))

/-- Canonical linear equivalence between `AgentMatrix n d` and `Matrix (Fin n) (Fin d) ℝ`. -/
def agentMatrixEquivMatrix (n d : ℕ) : AgentMatrix n d ≃ₗ[ℝ] Matrix (Fin n) (Fin d) ℝ where
  toFun X i j := X.ofLp i j
  invFun M := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem agentMatrixEquivMatrix_apply (n d : ℕ) (X : AgentMatrix n d) (i : Fin n) (j : Fin d) :
    agentMatrixEquivMatrix n d X i j = X.ofLp i j := by rfl

@[simp]
theorem agentMatrixEquivMatrix_symm_apply (n d : ℕ) (M : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    ((agentMatrixEquivMatrix n d).symm M).ofLp i = WithLp.toLp 2 (M i) := by rfl

theorem norm_agentMatrix_sq {n d : ℕ} (X : AgentMatrix n d) :
    ‖X‖ ^ 2 = ∑ i : Fin n, ‖X.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ X

/-- Aggregated gradient $\nabla \mathbf{F}(\mathbf{X}) \in \mathbb{R}^{n \times d}$ whose $i$-th
row is $\nabla f_i(\mathbf{x}(i))$, directly specialized from `Optimization.aggGrad`. -/
noncomputable def aggGrad {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (X : AgentMatrix n d) : AgentMatrix n d :=
  Optimization.aggGrad f X

@[simp]
theorem aggGrad_ofLp {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : AgentMatrix n d) (i : Fin n) :
    (aggGrad f X).ofLp i = gradient (f i) (X.ofLp i) := by rfl

/-- Mean vector $\bar{\mathbf{x}} = \frac{1}{n} \sum_{i=1}^n \mathbf{x}(i) \in \mathbb{R}^d$ of an
aggregated state $\mathbf{X} \in \mathbb{R}^{n \times d}$, specialized from
`Optimization.meanVec`. -/
noncomputable def meanVec {n d : ℕ} (X : AgentMatrix n d) : EuclideanSpace ℝ (Fin d) :=
  Optimization.meanVec X

theorem meanVec_def {n d : ℕ} (X : AgentMatrix n d) :
    meanVec X = (n : ℝ)⁻¹ • ∑ i : Fin n, X.ofLp i := by
  simp only [meanVec, Optimization.meanVec_def, Fintype.card_fin]

theorem meanVec_eq_optimization {n d : ℕ} (X : AgentMatrix n d) :
    meanVec X = Optimization.meanVec X := by rfl

@[simp]
theorem meanVec_zero {n d : ℕ} : meanVec (0 : AgentMatrix n d) = 0 := by
  simp [meanVec_def]

theorem meanVec_add {n d : ℕ} (X Y : AgentMatrix n d) :
    meanVec (X + Y) = meanVec X + meanVec Y :=
  Optimization.meanVec_add X Y

theorem meanVec_sub {n d : ℕ} (X Y : AgentMatrix n d) :
    meanVec (X - Y) = meanVec X - meanVec Y :=
  Optimization.meanVec_sub X Y

theorem meanVec_smul {n d : ℕ} (c : ℝ) (X : AgentMatrix n d) :
    meanVec (c • X) = c • meanVec X :=
  Optimization.meanVec_smul c X

@[simp]
theorem meanVec_aggGrad {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    meanVec (aggGrad f (WithLp.toLp 2 fun _ ↦ x)) = gradient (TauCeti.finiteSumObj f) x := by
  rw [meanVec_def, gradient_finiteSumObj hf x, TauCeti.finiteSumGrad_def]
  rfl

/-- Consensus broadcast $\mathbf{1}\mathbf{x} \in \mathbb{R}^{n \times d}$ repeating $\mathbf{x}
\in \mathbb{R}^d$ across all $n$ agents, specialized from `Optimization.consensusVec`. -/
def onesMul {n d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : AgentMatrix n d :=
  Optimization.consensusVec (Fin n) x

theorem onesMul_eq_consensusVec {n d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    onesMul (n := n) x = Optimization.consensusVec (Fin n) x := by rfl

@[simp]
theorem onesMul_ofLp {n d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (onesMul (n := n) x).ofLp i = x := by rfl

@[simp]
theorem onesMul_zero {n d : ℕ} : onesMul (n := n) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by rfl

theorem onesMul_add {n d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    onesMul (n := n) (x + y) = onesMul x + onesMul y := by rfl

theorem onesMul_sub {n d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    onesMul (n := n) (x - y) = onesMul x - onesMul y := by rfl

theorem onesMul_smul {n d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    onesMul (n := n) (c • x) = c • onesMul x := by rfl

@[simp]
theorem meanVec_onesMul {n d : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin d)) :
    meanVec (onesMul (n := n) x) = x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Optimization.meanVec_consensusVec (Fin n) x

theorem norm_onesMul_sq {n d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖onesMul (n := n) x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  simpa [onesMul, Fintype.card_fin] using Optimization.norm_consensusVec_sq (Fin n) x

/-- One gossip communication round multiplying $\mathbf{W} \in \mathbb{R}^{n \times n}$ on the
left of $\mathbf{X} \in \mathbb{R}^{n \times d}$, specialized from
`Optimization.gossipAction`. -/
noncomputable def mixMul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : AgentMatrix n d) :
    AgentMatrix n d :=
  Optimization.gossipAction W X

@[simp]
theorem mixMul_ofLp {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : AgentMatrix n d) (i : Fin n) :
    (mixMul W X).ofLp i = ∑ j : Fin n, W i j • X.ofLp j :=
  Optimization.gossipAction_apply W X i

@[simp]
theorem mixMul_zero {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    mixMul W (0 : AgentMatrix n d) = 0 :=
  Optimization.gossipAction_zero W

@[simp]
theorem agentMatrixEquivMatrix_mixMul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : AgentMatrix n d) :
    agentMatrixEquivMatrix n d (mixMul W X) = W * agentMatrixEquivMatrix n d X := by
  ext i j
  simp [Matrix.mul_apply]

theorem mixMul_add {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X Y : AgentMatrix n d) :
    mixMul W (X + Y) = mixMul W X + mixMul W Y :=
  Optimization.gossipAction_add W X Y

theorem mixMul_sub {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X Y : AgentMatrix n d) :
    mixMul W (X - Y) = mixMul W X - mixMul W Y :=
  Optimization.gossipAction_sub W X Y

theorem mixMul_smul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (X : AgentMatrix n d) :
    mixMul W (c • X) = c • mixMul W X :=
  Optimization.gossipAction_smul W c X

/-- Second-largest eigenvalue $\lambda_2(\mathbf{W})$ of a symmetric matrix $\mathbf{W} \in
\mathbb{R}^{n \times n}$, specialized from `Optimization.secondEigenvalue`. -/
noncomputable def secondEigenvalue {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : W.IsHermitian) : ℝ :=
  Optimization.secondEigenvalue W

theorem secondEigenvalue_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) :
    secondEigenvalue W hW =
      if h : 1 < n then hW.eigenvalues₀ ⟨1, by simpa using h⟩ else 0 := by
  split_ifs with h
  · exact Optimization.secondEigenvalue_eq_of_isHermitian hW h
  · exact Optimization.secondEigenvalue_eq_zero_of_le_one W (Nat.le_of_not_lt h)

@[simp]
theorem secondEigenvalue_of_one_lt {n : ℕ} (hn : 1 < n) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) :
    secondEigenvalue W hW = hW.eigenvalues₀ ⟨1, by simpa using hn⟩ :=
  Optimization.secondEigenvalue_eq_of_isHermitian hW hn

/-- Spectral gap $\gamma(\mathbf{W}) = 1 - \lambda_2(\mathbf{W})$ of a symmetric matrix. -/
noncomputable def spectralGap {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) : ℝ :=
  1 - secondEigenvalue W hW

@[simp]
theorem spectralGap_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) :
    spectralGap W hW = 1 - secondEigenvalue W hW := by rfl

/-- Mixing matrix $\mathbf{W} \in \mathbb{R}^{n \times n}$ over network graph $G$ with spectral
gap lower bound $\gamma \in (0, 1]$. -/
structure IsMixingMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Symmetry $\mathbf{W} = \mathbf{W}^\top$ (`IsHermitian` over $\mathbb{R}$). -/
  isHermitian : W.IsHermitian
  /-- Row-stochastic consensus fixed point $\mathbf{W}\mathbf{1}_n = \mathbf{1}_n$. -/
  mulVec_ones : W.mulVec (fun _ : Fin n ↦ (1 : ℝ)) = fun _ ↦ 1
  /-- Positive semidefiniteness $\mathbf{0} \preceq \mathbf{W}$. -/
  posSemidef : W.PosSemidef
  /-- Upper spectral bound $\mathbf{W} \preceq \mathbf{I}$. -/
  one_sub_posSemidef : (1 - W).PosSemidef
  /-- Positive entry characterization: $w_{i,j} > 0 \iff (i, j) \in \mathcal{E} \lor i = j$. -/
  entry_pos_iff : ∀ i j : Fin n, 0 < W i j ↔ (G.Adj i j ∨ i = j)
  /-- Zero off-neighborhood entries: $w_{i,j} = 0$ when $i \neq j$ and
  $(i, j) \notin \mathcal{E}$. -/
  entry_eq_zero_of_not : ∀ i j : Fin n, ¬ (G.Adj i j ∨ i = j) → W i j = 0
  /-- Spectral gap parameter range $\gamma \in (0, 1]$. -/
  gamma_mem : γ ∈ Set.Ioc 0 1
  /-- Spectral gap bound $1 - \lambda_2(\mathbf{W}) \ge \gamma$. -/
  gap_ge : γ ≤ spectralGap W isHermitian

theorem IsMixingMatrix.gamma_pos {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) : 0 < γ :=
  hW.gamma_mem.1

theorem IsMixingMatrix.gamma_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) : γ ≤ 1 :=
  hW.gamma_mem.2

theorem IsMixingMatrix.isSymm {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) : W.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hW.isHermitian

theorem IsMixingMatrix.entry_symm {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (i j : Fin n) :
    W i j = W j i := by
  have h := congr_fun (congr_fun hW.isSymm j) i
  simpa [Matrix.transpose_apply] using h

theorem IsMixingMatrix.entry_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (i j : Fin n) :
    0 ≤ W i j := by
  by_cases h : G.Adj i j ∨ i = j
  · exact ((hW.entry_pos_iff i j).mpr h).le
  · rw [hW.entry_eq_zero_of_not i j h]

theorem IsMixingMatrix.sum_row_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (i : Fin n) :
    ∑ j : Fin n, W i j = 1 := by
  have h := congr_fun hW.mulVec_ones i
  simpa [Matrix.mulVec, dotProduct] using h

theorem IsMixingMatrix.isGossipMatrix {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) :
    Optimization.IsGossipMatrix W :=
  Optimization.isGossipMatrix_iff.mpr ⟨hW.isSymm, hW.sum_row_eq_one⟩

theorem IsMixingMatrix.sum_col_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (j : Fin n) :
    ∑ i : Fin n, W i j = 1 :=
  hW.isGossipMatrix.col_sum j

theorem IsMixingMatrix.eigenvalues₀_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (k : Fin (Fintype.card (Fin n))) :
    0 ≤ hW.isHermitian.eigenvalues₀ k :=
  hW.posSemidef.eigenvalues₀_nonneg k

theorem IsMixingMatrix.eigenvalues_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (j : Fin n) :
    0 ≤ hW.isHermitian.eigenvalues j := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have heq : j = e (e.symm j) := (e.apply_symm_apply j).symm
  rw [heq, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues₀_nonneg (e.symm j)

theorem IsMixingMatrix.eigenvalues_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (j : Fin n) :
    hW.isHermitian.eigenvalues j ≤ 1 := by
  let v : EuclideanSpace ℝ (Fin n) := hW.isHermitian.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hW.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hnonneg : 0 ≤ dotProduct (star v.ofLp) ((1 - W).mulVec v.ofLp) :=
    hW.one_sub_posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hmul : (1 - W).mulVec v.ofLp = (1 - hW.isHermitian.eigenvalues j) • v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis j, sub_smul,
      one_smul]
  rw [hmul, dotProduct_smul, smul_eq_mul] at hnonneg
  have hdot : dotProduct (star v.ofLp) v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simpa [dotProduct, sq] using hsq
  rw [hdot, mul_one] at hnonneg
  linarith

theorem IsMixingMatrix.eigenvalues₀_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (k : Fin (Fintype.card (Fin n))) :
    hW.isHermitian.eigenvalues₀ k ≤ 1 := by
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_le_one _

theorem IsMixingMatrix.secondEigenvalue_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) :
    0 ≤ secondEigenvalue W hW.isHermitian := by
  rw [secondEigenvalue_def]
  split_ifs with h
  · exact hW.eigenvalues₀_nonneg _
  · exact le_rfl

theorem IsMixingMatrix.secondEigenvalue_lt_one {n : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) :
    secondEigenvalue W hW.isHermitian < 1 := by
  have hgap := hW.gap_ge
  rw [spectralGap_def] at hgap
  linarith [hW.gamma_pos]

private theorem inner_mulVec_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, WithLp.toLp 2 (W.mulVec v.ofLp)⟫ = ⟪WithLp.toLp 2 (W.mulVec u.ofLp), v⟫ := by
  have hsym : W.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hW
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show W k i = W i k by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym i) k]
  ring

/-- Any network supporting a mixing matrix with positive spectral gap $\gamma > 0$ on $n \ge 1$
vertices is connected. -/
theorem IsMixingMatrix.connected {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_contra hnuv
  have hn1 : 1 < n := by
    by_contra hle
    have h1 : n = 1 := by omega
    subst h1
    exact hnuv (by rw [Subsingleton.elim u v])
  let S : Finset (Fin n) := @Finset.filter (Fin n) (fun w ↦ G.Reachable u w)
    (Classical.decPred _) Finset.univ
  have huS : u ∈ S := by simp [S]
  have hvS : v ∈ Finset.univ \ S := by simp [S, hnuv]
  let a : ℝ := (S.card : ℝ)
  let b : ℝ := ((Finset.univ \ S).card : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, huS⟩)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hvS⟩)
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i ∈ S then b else -a
  have hsum_z : ∑ i : Fin n, z i = 0 := by
    rw [show (∑ i : Fin n, z i) = (∑ i ∈ Finset.univ, if i ∈ S then b else (-a)) from rfl,
      Finset.sum_ite, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (S.card : ℝ) * b + ((Finset.univ \ S).card : ℝ) * (-a) = 0
    dsimp [a, b]
    ring
  have hz_mulVec : W.mulVec z.ofLp = z.ofLp := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin n, W i j * z j = W i j * z i := fun j ↦ by
      by_cases hij : G.Adj i j ∨ i = j
      · have hreach : G.Reachable u i ↔ G.Reachable u j := by
          rcases hij with hadj | rfl
          · exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
          · exact Iff.rfl
        have hmem : i ∈ S ↔ j ∈ S := by simp [S, hreach]
        dsimp [z]
        simp [hmem]
      · rw [hW.entry_eq_zero_of_not i j hij, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, hW.sum_row_eq_one i, one_mul]
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j₀ : Fin n := e ⟨0, by rw [Fintype.card_fin]; exact hn⟩
  have hother_le : ∀ m : Fin n, m ≠ j₀ →
      hW.isHermitian.eigenvalues m ≤ secondEigenvalue W hW.isHermitian := fun m hmj ↦ by
    have hne : e.symm m ≠ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ :=
      fun h ↦ hmj (by rw [← e.apply_symm_apply m, h])
    have h1 : (⟨1, by rw [Fintype.card_fin]; exact hn1⟩ : Fin (Fintype.card (Fin n))) ≤
        e.symm m := by
      change 1 ≤ (e.symm m).val
      have hv : (e.symm m).val ≠ 0 := fun hv0 ↦ hne (Fin.ext hv0)
      omega
    rw [secondEigenvalue_of_one_lt hn1,
      show m = e (e.symm m) from (e.apply_symm_apply m).symm,
      hW.isHermitian.eigenvalues_apply_equivOfCardEq]
    simpa [e] using hW.isHermitian.eigenvalues₀_antitone h1
  have hinner_other : ∀ m : Fin n, m ≠ j₀ →
      ⟪hW.isHermitian.eigenvectorBasis m, ones⟫ = 0 := fun m hmj ↦ by
    have hm_lt : hW.isHermitian.eigenvalues m < 1 :=
      (hother_le m hmj).trans_lt hW.secondEigenvalue_lt_one
    have h1 := (inner_mulVec_symm hW.isHermitian
      (hW.isHermitian.eigenvectorBasis m) ones).symm
    rw [hW.isHermitian.mulVec_eigenvectorBasis m,
      show WithLp.toLp 2 (W.mulVec ones.ofLp) = ones by
        ext i; simpa [ones] using congr_fun hW.mulVec_ones i,
      show WithLp.toLp 2 (hW.isHermitian.eigenvalues m •
        (hW.isHermitian.eigenvectorBasis m).ofLp) =
        hW.isHermitian.eigenvalues m • hW.isHermitian.eigenvectorBasis m by ext i; rfl,
      real_inner_smul_left] at h1
    have hmul0 : (1 - hW.isHermitian.eigenvalues m) *
        ⟪hW.isHermitian.eigenvectorBasis m, ones⟫ = 0 := by linarith [h1]
    exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
  have hones_eq : ones =
      ⟪hW.isHermitian.eigenvectorBasis j₀, ones⟫ • hW.isHermitian.eigenvectorBasis j₀ := by
    conv_lhs => rw [← hW.isHermitian.eigenvectorBasis.sum_repr' ones]
    exact Finset.sum_eq_single j₀ (fun m _ hmj ↦ by rw [hinner_other m hmj, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j₀) hj)
  have hcoeff_ne : ⟪hW.isHermitian.eigenvectorBasis j₀, ones⟫ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hones_eq
    have h00 := congr_fun (congr_arg WithLp.ofLp hones_eq) u
    simp [ones] at h00
  have hj0_z : ⟪hW.isHermitian.eigenvectorBasis j₀, z⟫ = 0 := by
    have hones_z : ⟪ones, z⟫ = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ones] using hsum_z
    rw [hones_eq, real_inner_smul_left] at hones_z
    exact (mul_eq_zero.mp hones_z).resolve_left hcoeff_ne
  have hm_z : ∀ m : Fin n, ⟪hW.isHermitian.eigenvectorBasis m, z⟫ = 0 := fun m ↦ by
    by_cases hmj : m = j₀
    · simpa [hmj] using hj0_z
    · have hm_lt : hW.isHermitian.eigenvalues m < 1 :=
        (hother_le m hmj).trans_lt hW.secondEigenvalue_lt_one
      have h1 := (inner_mulVec_symm hW.isHermitian (hW.isHermitian.eigenvectorBasis m) z).symm
      rw [hW.isHermitian.mulVec_eigenvectorBasis m, hz_mulVec,
        show WithLp.toLp 2 z.ofLp = z by ext i; rfl,
        show WithLp.toLp 2 (hW.isHermitian.eigenvalues m •
          (hW.isHermitian.eigenvectorBasis m).ofLp) =
          hW.isHermitian.eigenvalues m • hW.isHermitian.eigenvectorBasis m by ext i; rfl,
        real_inner_smul_left] at h1
      have hmul0 : (1 - hW.isHermitian.eigenvalues m) *
          ⟪hW.isHermitian.eigenvectorBasis m, z⟫ = 0 := by linarith [h1]
      exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
  have hz_zero : z = 0 := by
    rw [← hW.isHermitian.eigenvectorBasis.sum_repr' z]
    simp [hm_z]
  have hzu : z u = 0 := by rw [hz_zero]; rfl
  simp [z, huS] at hzu
  linarith

theorem IsMixingMatrix.meanVec_mixMul {n d : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W) (X : AgentMatrix n d) :
    meanVec (mixMul W X) = meanVec X := by
  simpa [meanVec_def] using hW.isGossipMatrix.mean_gossipAction X

theorem IsMixingMatrix.mixMul_onesMul {n d : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixMul W (onesMul x) = onesMul x :=
  hW.isGossipMatrix.gossipAction_const x

/-! ### Oracle models and algorithm classes (Section 2.2, Definitions 2.7--2.10; Remark B.2) -/

/-- Incremental first-order oracle (IFO) returning $(f_i(\mathbf{x}), \nabla f_i(\mathbf{x}))$. -/
noncomputable def ifoOracle {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (f i x, gradient (f i) x)

@[simp]
theorem ifoOracle_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    ifoOracle f i x = (f i x, gradient (f i) x) := by rfl

/-- Sample-path linear-span constraint for an incremental first-order trajectory starting at
initial point $\mathbf{x}^0$, satisfying
$\mathbf{x}^t \in \mathrm{Lin}(\{\mathbf{x}^0, \dots, \mathbf{x}^{t-1},
\nabla f_{i_0}(\mathbf{x}^0), \dots, \nabla f_{i_{t-1}}(\mathbf{x}^{t-1})\})$ for $t \ge 1$. -/
def IsIFOTrajectory {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ, 0 < t →
    x t ∈ Submodule.span ℝ
      ({v | ∃ s < t, v = x s} ∪ {v | ∃ s < t, v = gradient (f (idx s)) (x s)})

theorem isIFOTrajectory_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Fin n) :
    IsIFOTrajectory f x₀ x idx =
      (x 0 = x₀ ∧ ∀ t : ℕ, 0 < t →
        x t ∈ Submodule.span ℝ
          ({v | ∃ s < t, v = x s} ∪ {v | ∃ s < t, v = gradient (f (idx s)) (x s)})) := by rfl

/-- When $\mathbf{x}^0 = \mathbf{0}$, every iterate $\mathbf{x}^t$ of an IFO trajectory lies in
$\mathrm{Lin}(\{\nabla f_{i_0}(\mathbf{x}^0), \dots, \nabla f_{i_{t-1}}(\mathbf{x}^{t-1})\})$. -/
theorem IsIFOTrajectory.mem_span_gradients_of_zero {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {idx : ℕ → Fin n}
    (h : IsIFOTrajectory f 0 x idx) (t : ℕ) :
    x t ∈ Submodule.span ℝ {v | ∃ s < t, v = gradient (f (idx s)) (x s)} := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [h.1]
      exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_ (h.2 t ht)
      rintro v (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hmono : {w | ∃ r < s, w = gradient (f (idx r)) (x r)} ⊆
            {w | ∃ r < t, w = gradient (f (idx r)) (x r)} :=
          fun _ ⟨r, hr, hw⟩ ↦ ⟨r, lt_trans hr hs, hw⟩
        exact Submodule.span_mono hmono (ih s hs)
      · exact Submodule.subset_span ⟨s, hs, rfl⟩

/-- Randomized IFO trajectory run on a measurable sample space $\Omega$, mapping $\omega \in \Omega$
measurably to $\{(\mathbf{x}^t, i_t)\}_{t=0}^\infty$ satisfying `IsIFOTrajectory`. -/
structure RandomizedIFORun {n d : ℕ} (Ω : Type*) [MeasurableSpace Ω]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) where
  /-- Iterate sequence $\mathbf{x}^t(\omega)$. -/
  x : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Sampled component index $i_t(\omega) \in [n]$. -/
  idx : ℕ → Ω → Fin n
  /-- Measurability of each iterate $\mathbf{x}^t$. -/
  measurable_x : ∀ t : ℕ, Measurable (x t)
  /-- Measurability of each index choice $i_t$ (for discrete `MeasurableSpace (Fin n)`). -/
  measurable_idx : ∀ t : ℕ, @Measurable Ω (Fin n) _ ⊤ (idx t)
  /-- Linear-span condition on every sample path. -/
  isTrajectory : ∀ ω : Ω, IsIFOTrajectory f x₀ (fun t ↦ x t ω) (fun t ↦ idx t ω)

/-- Local first-order oracle (LFO) for distributed optimization over $n$ agents. -/
noncomputable def lfoOracle {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (f i x, gradient (f i) x)

@[simp]
theorem lfoOracle_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    lfoOracle f i x = (f i x, gradient (f i) x) := by rfl

/-- Elementary step of a discrete decentralized first-order oracle (DFO) execution: either a
parallel local computation step (where each agent $i$ evaluates $\nabla f_i$ at a finite set of
points in its local memory, costing $1$ unit of time and $\sum_i |Q_i|$ LFO calls) or a local
communication round along $G$ (costing $1$ communication round and $\tau$ units of time). -/
inductive DFOStep (n d : ℕ) where
  | comp (queries : Fin n → Finset (EuclideanSpace ℝ (Fin d))) : DFOStep n d
  | comm : DFOStep n d

/-- Validity of a sequence of `DFOStep` transitions updating agent subspace memories `mem r i` from
step `r = 0` to `R`. -/
def ValidDFOMemory {n d : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (steps : List (DFOStep n d))
    (mem : Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (r : ℕ) (hr : r < steps.length),
    match steps[r] with
    | DFOStep.comp queries =>
        ∀ i : Fin n,
          (∀ x ∈ queries i, x ∈ mem ⟨r, Nat.lt_succ_of_lt hr⟩ i) ∧
          mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i ≤
            Submodule.span ℝ ((mem ⟨r, Nat.lt_succ_of_lt hr⟩ i : Set _) ∪
              (gradient (f i) '' (queries i : Set _)))
    | DFOStep.comm =>
        ∀ i : Fin n,
          mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i ≤
            Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i),
              (mem ⟨r, Nat.lt_succ_of_lt hr⟩ j : Set _))

theorem validDFOMemory_def {n d : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (steps : List (DFOStep n d))
    (mem : Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ValidDFOMemory G f steps mem =
      ∀ (r : ℕ) (hr : r < steps.length),
        match steps[r] with
        | DFOStep.comp queries =>
            ∀ i : Fin n,
              (∀ x ∈ queries i, x ∈ mem ⟨r, Nat.lt_succ_of_lt hr⟩ i) ∧
              mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i ≤
                Submodule.span ℝ ((mem ⟨r, Nat.lt_succ_of_lt hr⟩ i : Set _) ∪
                  (gradient (f i) '' (queries i : Set _)))
        | DFOStep.comm =>
            ∀ i : Fin n,
              mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i ≤
                Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i),
                  (mem ⟨r, Nat.lt_succ_of_lt hr⟩ j : Set _)) := by rfl

/-- Number of communication rounds in a `DFOStep` trace. -/
def dfoCommRounds {n d : ℕ} (steps : List (DFOStep n d)) : ℕ :=
  (steps.filter fun s ↦ match s with | DFOStep.comm => true | DFOStep.comp _ => false).length

/-- Total elapsed time of a `DFOStep` trace with per-round communication cost $\tau$ ($1$ unit per
computation step and $\tau$ units per communication round). -/
def dfoTimeCost {n d : ℕ} (τ : ℝ) (steps : List (DFOStep n d)) : ℝ :=
  (steps.map fun s ↦ match s with | DFOStep.comp _ => (1 : ℝ) | DFOStep.comm => τ).sum

/-- Total number of local first-order oracle (LFO) calls in a `DFOStep` trace. -/
def dfoLFOCalls {n d : ℕ} (steps : List (DFOStep n d)) : ℕ :=
  (steps.map fun s ↦ match s with
    | DFOStep.comp queries => ∑ i : Fin n, (queries i).card
    | DFOStep.comm => 0).sum

@[simp]
theorem dfoCommRounds_nil {n d : ℕ} : dfoCommRounds ([] : List (DFOStep n d)) = 0 := by rfl

@[simp]
theorem dfoTimeCost_nil {n d : ℕ} (τ : ℝ) : dfoTimeCost τ ([] : List (DFOStep n d)) = 0 := by rfl

@[simp]
theorem dfoLFOCalls_nil {n d : ℕ} : dfoLFOCalls ([] : List (DFOStep n d)) = 0 := by rfl

@[simp]
theorem dfoCommRounds_cons_comm {n d : ℕ} (rest : List (DFOStep n d)) :
    dfoCommRounds (DFOStep.comm :: rest) = dfoCommRounds rest + 1 := by
  simp [dfoCommRounds]

@[simp]
theorem dfoCommRounds_cons_comp {n d : ℕ} (q : Fin n → Finset (EuclideanSpace ℝ (Fin d)))
    (rest : List (DFOStep n d)) :
    dfoCommRounds (DFOStep.comp q :: rest) = dfoCommRounds rest := by
  simp [dfoCommRounds]

@[simp]
theorem dfoTimeCost_cons_comm {n d : ℕ} (τ : ℝ) (rest : List (DFOStep n d)) :
    dfoTimeCost τ (DFOStep.comm :: rest) = τ + dfoTimeCost τ rest := by
  simp [dfoTimeCost]

@[simp]
theorem dfoTimeCost_cons_comp {n d : ℕ} (τ : ℝ) (q : Fin n → Finset (EuclideanSpace ℝ (Fin d)))
    (rest : List (DFOStep n d)) :
    dfoTimeCost τ (DFOStep.comp q :: rest) = 1 + dfoTimeCost τ rest := by
  simp [dfoTimeCost]

@[simp]
theorem dfoLFOCalls_cons_comm {n d : ℕ} (rest : List (DFOStep n d)) :
    dfoLFOCalls (DFOStep.comm :: rest) = dfoLFOCalls rest := by
  simp [dfoLFOCalls]

@[simp]
theorem dfoLFOCalls_cons_comp {n d : ℕ} (q : Fin n → Finset (EuclideanSpace ℝ (Fin d)))
    (rest : List (DFOStep n d)) :
    dfoLFOCalls (DFOStep.comp q :: rest) = (∑ i : Fin n, (q i).card) + dfoLFOCalls rest := by
  simp [dfoLFOCalls]

@[simp]
theorem dfoCommRounds_append {n d : ℕ} (s₁ s₂ : List (DFOStep n d)) :
    dfoCommRounds (s₁ ++ s₂) = dfoCommRounds s₁ + dfoCommRounds s₂ := by
  simp [dfoCommRounds, List.filter_append]

@[simp]
theorem dfoTimeCost_append {n d : ℕ} (τ : ℝ) (s₁ s₂ : List (DFOStep n d)) :
    dfoTimeCost τ (s₁ ++ s₂) = dfoTimeCost τ s₁ + dfoTimeCost τ s₂ := by
  simp [dfoTimeCost]

@[simp]
theorem dfoLFOCalls_append {n d : ℕ} (s₁ s₂ : List (DFOStep n d)) :
    dfoLFOCalls (s₁ ++ s₂) = dfoLFOCalls s₁ + dfoLFOCalls s₂ := by
  simp [dfoLFOCalls]

/-- Discrete DFO execution over network $G$ starting from initial point $\mathbf{x}^0$ on each
agent (with $\mathbf{x}^0 = \mathbf{0}$ giving initial null memories
$\mathcal{M}_i^0 = \{\mathbf{0}\}$). -/
structure DFOExecution {n d : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) where
  /-- Sequence of local computation and communication steps. -/
  steps : List (DFOStep n d)
  /-- Local subspace memory $\mathcal{M}_i^r$ at each stage $r$ and agent $i$. -/
  mem : Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  /-- Initial local memory generated by $\mathbf{x}^0$. -/
  init_mem : ∀ i : Fin n, mem 0 i ≤ Submodule.span ℝ {x₀}
  /-- Stepwise computation/communication validity. -/
  valid : ValidDFOMemory G f steps mem
  /-- Local output vector $\mathbf{x}_i^{\mathrm{out}} \in \mathcal{M}_i^R$ at each agent $i$. -/
  outVec : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Output membership constraint $\mathbf{x}_i^{\mathrm{out}} \in \mathcal{M}_i^R$. -/
  out_mem : ∀ i : Fin n, outVec i ∈ mem (Fin.last steps.length) i

/-- Continuous-time concurrent DFO execution: family of local memories
$\{\mathcal{M}_i^s\}_{s \in \mathbb{R}}$ with unit computation delay and communication delay
$\tau > 0$, allowing concurrent computation and neighbor communication at every time $s > 0$. -/
structure RealTimeDFO {n d : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) where
  /-- Positivity of communication delay $\tau > 0$. -/
  tau_pos : 0 < τ
  /-- Local memory $\mathcal{M}_i^s$ at real time $s \in \mathbb{R}$ and agent $i$. -/
  mem : ℝ → Fin n → Set (EuclideanSpace ℝ (Fin d))
  /-- Null initial memory $\mathcal{M}_i^s = \{\mathbf{0}\}$ for $s \le 0$. -/
  mem_nonpos : ∀ s ≤ 0, ∀ i : Fin n, mem s i = {0}
  /-- Combined local computation (delay $1$) and neighbor communication (delay $\tau$) span bound
  for all $s > 0$. -/
  mem_pos : ∀ s > 0, ∀ i : Fin n,
    mem s i ⊆ (Submodule.span ℝ
      ({v | v ∈ mem (s - 1) i ∨ ∃ x ∈ mem (s - 1) i, v = gradient (f i) x} ∪
        ⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i), mem (s - τ) j) : Set _)

end Papers.arxiv_2402_02569
