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

public import Papers.arxiv_2409_06746.Defs

/-!
# Convergence Analysis, Spectral Contraction, and Theorem 1 Refutations (`arXiv:2409.06746v2`, §4.1)

This module formalizes the doubly stochastic centering theory, Assumption (iii) neighbor-weight
matrices, Laplacian spectral contraction, the proof-line inhomogeneous bound (`line 224`), and the
exact standard-Lean-axioms formal disproofs of Theorem 1 (`lines 208–213`) from Section 4.1 of
Ronald Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v2`).

## Main declarations

1. **Doubly stochastic centering and norm algebra**:
   - `agentMean_add`, `agentMean_smul`, `agentMean_const`, `abs_agentMean_sub_le_of_forall_le`,
     `mulVec_const_of_mem_doublyStochastic`, `agentMean_mulVec_of_mem_doublyStochastic`,
     `centeringProj_mulVec_comm_of_mem_doublyStochastic`, `l2ConsensusError_eq_norm_toLp`,
     `l2ConsensusError_add_le`, `l2ConsensusError_smul`, `l2ConsensusError_const`,
     `abs_sub_agentMean_le_l2ConsensusError`, `l2ConsensusError_le_sqrt_card_mul_of_forall_sub_le`.
2. **Assumption (iii) neighbor weights, mean-zero contraction, and Laplacian weight matrices**:
   - `neighborWeightMatrix_mem_doublyStochastic`: any symmetric non-negative weight matrix
     $\alpha_{il} = \alpha_{li} \ge 0$ supported on strict graph edges with neighbor sums
     $\sum_{l \in \mathcal{N}_i} \alpha_{il} = 1$ lies in `doublyStochastic ℝ V`.
   - `IsMeanZeroContraction`, `laplacianWeightMatrix`, `isSymm_laplacianWeightMatrix`,
     `laplacianWeightMatrix_mem_doublyStochastic`,
     `l2ConsensusError_laplacianWeightMatrix_mulVec_sq_le`,
     `isMeanZeroContraction_laplacianWeightMatrix`: exact contraction rate $\rho = 1 - \delta$ from
     graph algebraic connectivity $a(\mathcal{G})$ and maximum Laplacian eigenvalue
     $\lambda_{\max}(\mathcal{G})$.
3. **Proof-line inhomogeneous bound (`line 224`) & formal refutations of Theorem 1
   (`lines 208–213`)**:
   - `l2ConsensusError_matrixConsensusStep_le`, `l2ConsensusError_matrixConsensusIterate_le`,
     `l2ConsensusError_matrixConsensusIterate_le_add_const`: the sound inhomogeneous bound
     $e_2^{(k)} \le \rho^k e_2^{(0)} + e_2(\mathbf{f}) / (1 - \rho)$ from `line 224`.
   - `thm1_refuted_localDiffUpdate`: literal Algorithm 1 / eq. 218 update diverges exponentially
     ($e_{\max}^{(k)} = 2 \cdot 2^k$) on $C_{10}$ under all Assumptions (i)–(iii) even for constant
     estimators $\mathbf{f} = \lambda^*\mathbf{1}$.
   - `thm1_refuted_matrixConsensus_bipartite`: literal Assumption (iii) neighbor weights on
     bipartite connected $C_{10}$ have eigenvalue $-1$ ($\mathrm{SLEM} = 1$), so
     `matrixConsensusIterate` keeps constant non-zero consensus error $e_{\max}^{(k)} = 2$ for
     all $k$.
   - `thm1_refuted_matrixConsensus_nonconstant_predictor`: even when $\mathbf{W}$ is a strict
     spectral contraction ($\mathrm{SLEM} = 3/5 < 1$), non-constant predictor vectors
     $\mathbf{f}$ permitted by Assumptions (i)–(iii) prevent consensus from `lam₀ = 0`.
   - `erratumRepair_consensus_of_constant_predictor_l2`,
     `erratumRepair_consensus_of_constant_predictor_pairwise`,
     `erratumRepair_laplacian_consensus_of_constant_predictor`: repaired homogeneous convergence
     when additionally assuming constant local outputs $e_2(\mathbf{f}) = 0$ and a strict spectral
     gap.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §4.1 Assumptions (i)–(iii) (`lines 185–196`) & Theorem 1 (`lines 208–225`).
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Doubly Stochastic Weight Matrices and Centering Projection Commutation -/

section DoublyStochasticCentering

variable {V : Type*} [Fintype V]

/-- `agentMean` is additive: `agentMean (x + y) = agentMean x + agentMean y`. -/
theorem agentMean_add (x y : V → ℝ) :
    agentMean (x + y) = agentMean x + agentMean y := by
  simp only [agentMean_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- `agentMean` is homogeneous: `agentMean (c • x) = c * agentMean x`. -/
theorem agentMean_smul (c : ℝ) (x : V → ℝ) :
    agentMean (c • x) = c * agentMean x := by
  simp only [agentMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- On a nonempty agent set `V`, the average of a constant vector `fun _ ↦ c` is `c`. -/
@[simp]
theorem agentMean_const [Nonempty V] (c : ℝ) :
    agentMean (fun _ : V ↦ c) = c := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hne]

/-- If every agent's component distance to `lamStar` is at most `σ`, then the agent mean
`agentMean x` is within `σ` of `lamStar`. -/
theorem abs_agentMean_sub_le_of_forall_le [Nonempty V] {x : V → ℝ} {lamStar σ : ℝ}
    (h : ∀ i : V, |x i - lamStar| ≤ σ) :
    |agentMean x - lamStar| ≤ σ := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrewrite : agentMean x - lamStar =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (x i - lamStar) := by
    rw [agentMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hpos.ne']
  rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hsum : |∑ i : V, (x i - lamStar)| ≤ (Fintype.card V : ℝ) * σ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : V, |x i - lamStar|
        ≤ ∑ _i : V, σ := Finset.sum_le_sum fun i _ ↦ h i
      _ = (Fintype.card V : ℝ) * σ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (Fintype.card V : ℝ)⁻¹ * |∑ i : V, (x i - lamStar)|
      ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * σ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = σ := inv_mul_cancel_left₀ hpos.ne' σ

variable [DecidableEq V]

/-- A doubly stochastic matrix fixes every constant vector `fun _ ↦ c`. -/
theorem mulVec_const_of_mem_doublyStochastic {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) (c : ℝ) :
    W *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ c := by
  have h1 : (fun _ : V ↦ c) = c • (1 : V → ℝ) := by
    ext i
    simp
  rw [h1, mulVec_smul, mulVec_one_of_mem_doublyStochastic hW]

/-- Multiplying by a doubly stochastic matrix preserves the inter-agent average `agentMean`. -/
@[simp, grind =]
theorem agentMean_mulVec_of_mem_doublyStochastic {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    agentMean (W *ᵥ x) = agentMean x := by
  rw [agentMean_def, agentMean_def, sum_mulVec_of_mem_doublyStochastic hW]

/-- `Matrix.centeringProj V` commutes with action by any doubly stochastic matrix `W`:
$M (W x) = W (M x)$. -/
theorem centeringProj_mulVec_comm_of_mem_doublyStochastic {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    Matrix.centeringProj V *ᵥ (W *ᵥ x) = W *ᵥ (Matrix.centeringProj V *ᵥ x) := by
  have hdecomp : ∀ y : V → ℝ, Matrix.centeringProj V *ᵥ y = y - fun _ ↦ agentMean y := by
    intro y
    ext i
    exact centeringProj_mulVec_eq_sub_agentMean y i
  rw [hdecomp (W *ᵥ x), hdecomp x, mulVec_sub,
    mulVec_const_of_mem_doublyStochastic hW (agentMean x),
    agentMean_mulVec_of_mem_doublyStochastic hW x]

/-- Identification of `l2ConsensusError x` with the Euclidean norm of the centered vector
`WithLp.toLp 2 (Matrix.centeringProj V *ᵥ x)` in `EuclideanSpace ℝ V`. -/
theorem l2ConsensusError_eq_norm_toLp (x : V → ℝ) :
    l2ConsensusError x = ‖WithLp.toLp 2 (Matrix.centeringProj V *ᵥ x)‖ := by
  rw [l2ConsensusError_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Triangle inequality for `l2ConsensusError`:
$e_2(x + y) \le e_2(x) + e_2(y)$. -/
theorem l2ConsensusError_add_le (x y : V → ℝ) :
    l2ConsensusError (x + y) ≤ l2ConsensusError x + l2ConsensusError y := by
  rw [l2ConsensusError_eq_norm_toLp, l2ConsensusError_eq_norm_toLp, l2ConsensusError_eq_norm_toLp]
  have hlin :
      WithLp.toLp 2 (Matrix.centeringProj V *ᵥ (x + y)) =
        WithLp.toLp 2 (Matrix.centeringProj V *ᵥ x) +
          WithLp.toLp 2 (Matrix.centeringProj V *ᵥ y) := by
    rw [mulVec_add, WithLp.toLp_add]
  rw [hlin]
  exact norm_add_le _ _

/-- Homogeneous scaling of `l2ConsensusError`:
$e_2(c \cdot x) = |c|\, e_2(x)$. -/
@[simp, grind =]
theorem l2ConsensusError_smul (c : ℝ) (x : V → ℝ) :
    l2ConsensusError (c • x) = |c| * l2ConsensusError x := by
  rw [l2ConsensusError_eq_norm_toLp, l2ConsensusError_eq_norm_toLp]
  have hlin :
      WithLp.toLp 2 (Matrix.centeringProj V *ᵥ (c • x)) =
        c • WithLp.toLp 2 (Matrix.centeringProj V *ᵥ x) := by
    rw [mulVec_smul, WithLp.toLp_smul]
  rw [hlin, norm_smul, Real.norm_eq_abs]

/-- The $L^2$ consensus error of any constant vector vanishes. -/
@[simp]
theorem l2ConsensusError_const (c : ℝ) :
    l2ConsensusError (fun _ : V ↦ c) = 0 :=
  (consensusError_eq_zero_of_isConsensusVector (isConsensusVector_const c)).1

/-- Every agent's deviation from the agent mean is bounded above by `l2ConsensusError x`:
$|\lambda_i - \bar{\lambda}| \le e_2(\boldsymbol{\lambda})$. -/
theorem abs_sub_agentMean_le_l2ConsensusError (x : V → ℝ) (i : V) :
    |x i - agentMean x| ≤ l2ConsensusError x := by
  rw [← centeringProj_mulVec_eq_sub_agentMean x i]
  have hsq : |(Matrix.centeringProj V *ᵥ x) i| ^ 2 ≤ l2ConsensusError x ^ 2 := by
    rw [sq_abs, l2ConsensusError_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((Matrix.centeringProj V *ᵥ x) j))
      (Finset.mem_univ i)
  exact nonneg_le_nonneg_of_sq_le_sq (l2ConsensusError_nonneg x) (by simpa only [sq] using hsq)

/-- If every agent's estimate $f_i$ lies within $\sigma$ of $\lambda_j^*$, then
$e_2(\mathbf{f}) \le \sqrt{|V|}\, \sigma$. -/
theorem l2ConsensusError_le_sqrt_card_mul_of_forall_sub_le {f : V → ℝ} {lamStar σ : ℝ}
    (hσ : 0 ≤ σ) (hf : ∀ i : V, |f i - lamStar| ≤ σ) :
    l2ConsensusError f ≤ Real.sqrt (Fintype.card V : ℝ) * σ := by
  have hsq : l2ConsensusError f ^ 2 ≤ (Real.sqrt (Fintype.card V : ℝ) * σ) ^ 2 := by
    rw [l2ConsensusError_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hshift : Matrix.centeringProj V *ᵥ f =
        Matrix.centeringProj V *ᵥ (f - fun _ ↦ lamStar) := by
      have hc : (fun _ : V ↦ lamStar) = lamStar • (1 : V → ℝ) := by ext i; simp
      rw [mulVec_sub, hc, mulVec_smul, Matrix.centeringProj_mulVec_one, smul_zero, sub_zero]
    rw [hshift]
    refine (Matrix.sum_sq_centeringProj_mulVec_le V (f - fun _ ↦ lamStar)).trans ?_
    calc ∑ v : V, (f v - lamStar) ^ 2
        ≤ ∑ _v : V, σ ^ 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← sq_abs (f v - lamStar)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf v) 2
      _ = (Fintype.card V : ℝ) * σ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hσ)
    (by simpa only [sq] using hsq)

end DoublyStochasticCentering

/-! ### 2. Assumption (iii) Neighbor Weights and Laplacian Mean-Zero Contraction -/

section MeanZeroContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Assumption (iii) Neighbor Weight Matrix (`lines 192–195`)**:
Any symmetric non-negative matrix $\alpha \in \mathbb{R}^{V \times V}$ supported on graph edges
of $\mathcal{G}$ with neighbor sums $\sum_{l \in \mathcal{N}_i} \alpha_{il} = 1$ lies in
`doublyStochastic ℝ V`. -/
theorem neighborWeightMatrix_mem_doublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Matrix V V ℝ} (hsymm : α.IsSymm) (hnn : ∀ i l : V, 0 ≤ α i l)
    (hsupp : ∀ i l : V, l ∉ G.neighborFinset i → α i l = 0)
    (hsum : ∀ i : V, ∑ l ∈ G.neighborFinset i, α i l = 1) :
    α ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  have hrow : ∀ i : V, ∑ l : V, α i l = 1 := fun i ↦ by
    have hsub : ∑ l ∈ G.neighborFinset i, α i l = ∑ l : V, α i l :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ hsupp i l hl
    rw [← hsub, hsum i]
  have hcol : ∀ l : V, ∑ i : V, α i l = 1 := fun l ↦ by
    calc ∑ i : V, α i l = ∑ i : V, α l i :=
          Finset.sum_congr rfl fun i _ ↦ (congr_fun (congr_fun hsymm.eq i) l).symm
      _ = 1 := hrow l
  exact ⟨hnn, hrow, hcol⟩

/-- **Mean-Zero Spectral Contraction (§4.1 Theorem 1 proof, line 222)**:
A weight matrix $\mathbf{W} \in \mathbb{R}^{V \times V}$ has mean-zero contraction factor
$\rho \ge 0$ (representing its second-largest eigenvalue modulus on the consensus-error subspace)
if $e_2(\mathbf{W}\mathbf{x}) \le \rho\, e_2(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^V$. -/
def IsMeanZeroContraction (W : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ x : V → ℝ, l2ConsensusError (W *ᵥ x) ≤ ρ * l2ConsensusError x

/-- Definitional characterization of `IsMeanZeroContraction`. -/
@[simp, grind =]
theorem isMeanZeroContraction_iff (W : Matrix V V ℝ) (ρ : ℝ) :
    IsMeanZeroContraction W ρ ↔
      0 ≤ ρ ∧ ∀ x : V → ℝ, l2ConsensusError (W *ᵥ x) ≤ ρ * l2ConsensusError x := by
  rfl

/-- **Laplacian Communication Weight Matrix (§4.1 Assumption 3 & Theorem 1, lines 192–195, 212)**:
$$\mathbf{W}_{\mathcal{G}, \alpha} = \mathbf{I} - \alpha \mathbf{L}_{\mathcal{G}},$$
with off-diagonal communication weights $\alpha_{il} = \alpha > 0$ on edges $(i, l) \in \mathcal{E}$
and self-weights $1 - \alpha \deg_{\mathcal{G}}(i)$. -/
def laplacianWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  1 - α • G.lapMatrix ℝ

/-- Definitional expansion of `laplacianWeightMatrix`. -/
theorem laplacianWeightMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    laplacianWeightMatrix G α = 1 - α • G.lapMatrix ℝ := by
  rfl

/-- `laplacianWeightMatrix G α` is symmetric ($\alpha_{il} = \alpha_{li}$). -/
theorem isSymm_laplacianWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (laplacianWeightMatrix G α).IsSymm := by
  rw [laplacianWeightMatrix_def]
  exact isSymm_one.sub ((G.isSymm_lapMatrix ℝ).smul α)

/-- When $0 \le \alpha$ and $\alpha \deg_{\mathcal{G}}(i) \le 1$ for every agent $i \in V$,
`laplacianWeightMatrix G α` is doubly stochastic (`W ∈ doublyStochastic ℝ V`). -/
theorem laplacianWeightMatrix_mem_doublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_deg : ∀ i : V, α * (G.degree i : ℝ) ≤ 1) :
    laplacianWeightMatrix G α ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic]
  have hmul1 : laplacianWeightMatrix G α *ᵥ (1 : V → ℝ) = 1 := by
    rw [laplacianWeightMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
      G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]
  have h1mul : (1 : V → ℝ) ᵥ* laplacianWeightMatrix G α = 1 := by
    rw [← mulVec_transpose, (isSymm_laplacianWeightMatrix G α).eq, hmul1]
  refine ⟨fun i j ↦ ?_, hmul1, h1mul⟩
  rw [laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
    linarith [hα_deg i]
  · simp only [hij, ↓reduceIte, zero_sub, mul_neg, sub_neg_eq_add, zero_add]
    split_ifs
    · linarith
    · linarith

/-- Quadratic consensus-error contraction for `laplacianWeightMatrix G α`: whenever $0 \le \alpha$
and $\alpha \lambda_{\max}(\mathcal{G}) \le 1$, for every vector $\mathbf{x} \in \mathbb{R}^V$,
$$e_2(\mathbf{W}_{\mathcal{G}, \alpha} \mathbf{x})^2 \le
  \left(1 - \alpha\, a(\mathcal{G})\right) e_2(\mathbf{x})^2.$$ -/
theorem l2ConsensusError_laplacianWeightMatrix_mulVec_sq_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hα_max : α * G.maxLapEigenvalue ≤ 1) (x : V → ℝ) :
    l2ConsensusError (laplacianWeightMatrix G α *ᵥ x) ^ 2 ≤
      (1 - α * G.algebraicConnectivity) * l2ConsensusError x ^ 2 := by
  set z : V → ℝ := Matrix.centeringProj V *ᵥ x
  have hz_sum : ∑ v : V, z v = 0 := Matrix.sum_centeringProj_mulVec V x
  have hcomm : Matrix.centeringProj V *ᵥ (laplacianWeightMatrix G α *ᵥ x) =
      z - α • (G.lapMatrix ℝ *ᵥ z) := by
    rw [laplacianWeightMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul]
    have hL : Matrix.centeringProj V *ᵥ (G.lapMatrix ℝ *ᵥ x) = G.lapMatrix ℝ *ᵥ z := by
      dsimp [z]
      rw [mulVec_mulVec, mulVec_mulVec, SimpleGraph.centeringProj_mul_lapMatrix,
        SimpleGraph.lapMatrix_mul_centeringProj]
    rw [hL]
  rw [l2ConsensusError_sq, l2ConsensusError_sq, hcomm]
  have hexpand :
      ∑ i : V, ((z - α • (G.lapMatrix ℝ *ᵥ z)) i) ^ 2 =
        (∑ i : V, z i ^ 2) - 2 * α * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) +
          α ^ 2 * ∑ i : V, ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    have h1 :
        ∑ i : V, 2 * α * (z i * (G.lapMatrix ℝ *ᵥ z) i) =
          2 * α * ∑ i : V, z i * (G.lapMatrix ℝ *ᵥ z) i := by
      rw [Finset.mul_sum]
    have h2 :
        ∑ i : V, α ^ 2 * ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 =
          α ^ 2 * ∑ i : V, ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 := by
      rw [Finset.mul_sum]
    calc ∑ i : V, (z i - α * (G.lapMatrix ℝ *ᵥ z) i) ^ 2
        = ∑ i : V, (z i ^ 2 - 2 * α * (z i * (G.lapMatrix ℝ *ᵥ z) i) +
            α ^ 2 * ((G.lapMatrix ℝ *ᵥ z) i) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : V, z i ^ 2) - (∑ i : V, 2 * α * (z i * (G.lapMatrix ℝ *ᵥ z) i)) +
            ∑ i : V, α ^ 2 * ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : V, z i ^ 2) - 2 * α * (∑ i : V, z i * (G.lapMatrix ℝ *ᵥ z) i) +
            α ^ 2 * ∑ i : V, ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 := by
          rw [h1, h2]
  rw [hexpand]
  have hL_sq := SimpleGraph.sum_sq_lapMatrix_mulVec_le_mul_dotProduct G z
  have hray := (SimpleGraph.lapMatrix_rayleigh_sandwich G hz_sum).1
  have hzz : z ⬝ᵥ z = ∑ i : V, z i ^ 2 := by simp [dotProduct, sq]
  rw [hzz] at hray
  have hquad_nn : 0 ≤ z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
    simpa only [RCLike.re_to_real, star_trivial] using
      (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg z
  have hstep1 :
      α ^ 2 * ∑ i : V, ((G.lapMatrix ℝ *ᵥ z) i) ^ 2 ≤
        α * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := by
    calc α ^ 2 * ∑ i : V, ((G.lapMatrix ℝ *ᵥ z) i) ^ 2
        ≤ α ^ 2 * (G.maxLapEigenvalue * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z))) :=
          mul_le_mul_of_nonneg_left hL_sq (sq_nonneg α)
      _ = α * (α * G.maxLapEigenvalue) * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := by ring
      _ ≤ α * 1 * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := by
          refine mul_le_mul_of_nonneg_right ?_ hquad_nn
          exact mul_le_mul_of_nonneg_left hα_max hα_nonneg
      _ = α * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := by ring
  have hstep2 :
      α * G.algebraicConnectivity * ∑ i : V, z i ^ 2 ≤ α * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) := by
    calc α * G.algebraicConnectivity * ∑ i : V, z i ^ 2
        = α * (G.algebraicConnectivity * ∑ i : V, z i ^ 2) := by ring
      _ ≤ α * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)) :=
          mul_le_mul_of_nonneg_left hray hα_nonneg
  linarith

/-- On a connected communication graph $\mathcal{G}$ (`hG : G.Connected`) with `[Nontrivial V]`
and step size $0 < \alpha$ satisfying $\alpha \lambda_{\max}(\mathcal{G}) < 1$, the spectral gap
parameter $\delta = 1 - \sqrt{1 - \alpha a(\mathcal{G})}$ satisfies $0 < \delta < 1$ and
`IsMeanZeroContraction (laplacianWeightMatrix G α) (1 - δ)`. -/
theorem isMeanZeroContraction_laplacianWeightMatrix [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα_pos : 0 < α)
    (hα_max : α * G.maxLapEigenvalue < 1) :
    let δ : ℝ := 1 - Real.sqrt (1 - α * G.algebraicConnectivity)
    0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction (laplacianWeightMatrix G α) (1 - δ) := by
  intro δ
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have ha_le_max : G.algebraicConnectivity ≤ G.maxLapEigenvalue :=
    SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue G
  have hαa_pos : 0 < α * G.algebraicConnectivity := mul_pos hα_pos ha_pos
  have hαa_lt_one : α * G.algebraicConnectivity < 1 := by
    calc α * G.algebraicConnectivity
        ≤ α * G.maxLapEigenvalue := mul_le_mul_of_nonneg_left ha_le_max hα_pos.le
      _ < 1 := hα_max
  have h1_sub_pos : 0 < 1 - α * G.algebraicConnectivity := by linarith
  have h1_sub_lt : 1 - α * G.algebraicConnectivity < 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - α * G.algebraicConnectivity) :=
    Real.sqrt_pos.mpr h1_sub_pos
  have hsqrt_lt_one : Real.sqrt (1 - α * G.algebraicConnectivity) < 1 := by
    calc Real.sqrt (1 - α * G.algebraicConnectivity)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt h1_sub_pos.le h1_sub_lt
      _ = 1 := Real.sqrt_one
  have hδ_pos : 0 < δ := sub_pos.mpr hsqrt_lt_one
  have hδ_lt_one : δ < 1 := by dsimp [δ]; linarith
  have h1_sub_δ_eq : 1 - δ = Real.sqrt (1 - α * G.algebraicConnectivity) := by
    dsimp [δ]; ring
  refine ⟨hδ_pos, hδ_lt_one, h1_sub_δ_eq ▸ hsqrt_pos.le, fun x ↦ ?_⟩
  rw [h1_sub_δ_eq]
  have hsq :
      l2ConsensusError (laplacianWeightMatrix G α *ᵥ x) ^ 2 ≤
        (Real.sqrt (1 - α * G.algebraicConnectivity) * l2ConsensusError x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1_sub_pos.le]
    exact l2ConsensusError_laplacianWeightMatrix_mulVec_sq_le G hα_pos.le hα_max.le x
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg hsqrt_pos.le (l2ConsensusError_nonneg x))
    (by simpa only [sq] using hsq)

end MeanZeroContraction

/-! ### 3. Theorem 1 Proof-Line Bound (`line 224`) & Formal Refutations (`lines 208–213`) -/

section Theorem1Analysis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-step consensus-error recurrence for `matrixConsensusStep`:
$$e_2(\mathbf{W}\boldsymbol{\lambda} + \mathbf{f}) \le
  \rho\, e_2(\boldsymbol{\lambda}) + e_2(\mathbf{f}).$$ -/
theorem l2ConsensusError_matrixConsensusStep_le {W : Matrix V V ℝ} {ρ : ℝ}
    (hρ : IsMeanZeroContraction W ρ) (f lam : V → ℝ) :
    l2ConsensusError (matrixConsensusStep W f lam) ≤
      ρ * l2ConsensusError lam + l2ConsensusError f := by
  rw [matrixConsensusStep_def]
  linarith [l2ConsensusError_add_le (W *ᵥ lam) f,
    (isMeanZeroContraction_iff W ρ).mp hρ |>.2 lam]

/-- Exact $k$-step consensus-error bound for `matrixConsensusIterate`:
$$e_2(\boldsymbol{\lambda}_j^{(k)}) \le
  \rho^k e_2(\boldsymbol{\lambda}_j^{(0)}) +
  \left(\sum_{t=0}^{k-1} \rho^t\right) e_2(\mathbf{f}_j).$$ -/
theorem l2ConsensusError_matrixConsensusIterate_le {W : Matrix V V ℝ} {ρ : ℝ}
    (hρ : IsMeanZeroContraction W ρ) (f lam₀ : V → ℝ) (k : ℕ) :
    l2ConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      ρ ^ k * l2ConsensusError lam₀ + (∑ t ∈ Finset.range k, ρ ^ t) * l2ConsensusError f := by
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [matrixConsensusIterate_succ, Finset.sum_range_succ']
    have h1 : l2ConsensusError (W *ᵥ matrixConsensusIterate W f lam₀ k + f) ≤
        ρ * l2ConsensusError (matrixConsensusIterate W f lam₀ k) + l2ConsensusError f := by
      simpa [matrixConsensusStep_def] using
        l2ConsensusError_matrixConsensusStep_le hρ f (matrixConsensusIterate W f lam₀ k)
    have h2 := mul_le_mul_of_nonneg_left ih hρ_nn
    have hsum :
        ρ * (∑ t ∈ Finset.range k, ρ ^ t) = ∑ x ∈ Finset.range k, ρ ^ (x + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have halg :
        ρ * (ρ ^ k * l2ConsensusError lam₀ +
            (∑ t ∈ Finset.range k, ρ ^ t) * l2ConsensusError f) + l2ConsensusError f =
          ρ ^ (k + 1) * l2ConsensusError lam₀ +
            ((∑ x ∈ Finset.range k, ρ ^ (x + 1)) + 1) * l2ConsensusError f := by
      calc ρ * (ρ ^ k * l2ConsensusError lam₀ +
              (∑ t ∈ Finset.range k, ρ ^ t) * l2ConsensusError f) + l2ConsensusError f
          = ρ ^ (k + 1) * l2ConsensusError lam₀ +
              ((ρ * ∑ t ∈ Finset.range k, ρ ^ t) + 1) * l2ConsensusError f := by ring
        _ = ρ ^ (k + 1) * l2ConsensusError lam₀ +
              ((∑ x ∈ Finset.range k, ρ ^ (x + 1)) + 1) * l2ConsensusError f := by rw [hsum]
    linarith

/-- Geometric series upper bound $\sum_{t=0}^{k-1} \rho^t \le \frac{1}{1 - \rho}$ for
$0 \le \rho < 1$. -/
theorem sum_geom_le_inv_one_sub {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, ρ ^ t ≤ 1 / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hmul : (∑ t ∈ Finset.range k, ρ ^ t) * (1 - ρ) = 1 - ρ ^ k := by
    have h := geom_sum_mul_neg ρ k
    linarith
  rw [le_div_iff₀ h1, hmul]
  linarith [pow_nonneg hρ_nn k]

/-- **Theorem 1 Proof-Line Inhomogeneous Consensus Bound (§4.1 proof, eq. 224)**:
For any weight matrix $\mathbf{W}$ with mean-zero contraction factor $\rho \in [0, 1)$,
$$e_2(\boldsymbol{\lambda}_j^{(k)}) \le
  \rho^k e_2(\boldsymbol{\lambda}_j^{(0)}) + \frac{e_2(\mathbf{f}_j)}{1 - \rho}.$$
Unlike the claim on `lines 209–212`, the additive forcing residue $e_2(\mathbf{f}_j)/(1-\rho)$
does not vanish in general when $e_2(\mathbf{f}_j) > 0$. -/
theorem l2ConsensusError_matrixConsensusIterate_le_add_const {W : Matrix V V ℝ} {ρ : ℝ}
    (hρ : IsMeanZeroContraction W ρ) (hρ_lt : ρ < 1) (f lam₀ : V → ℝ) (k : ℕ) :
    l2ConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      ρ ^ k * l2ConsensusError lam₀ + l2ConsensusError f / (1 - ρ) := by
  have hρ_nn : 0 ≤ ρ := (isMeanZeroContraction_iff W ρ).mp hρ |>.1
  refine (l2ConsensusError_matrixConsensusIterate_le hρ f lam₀ k).trans ?_
  have hgeom := sum_geom_le_inv_one_sub hρ_nn hρ_lt k
  have hmul : (∑ t ∈ Finset.range k, ρ ^ t) * l2ConsensusError f ≤
      (1 / (1 - ρ)) * l2ConsensusError f :=
    mul_le_mul_of_nonneg_right hgeom (l2ConsensusError_nonneg f)
  linarith [show (1 / (1 - ρ)) * l2ConsensusError f = l2ConsensusError f / (1 - ρ) by ring]

/-- Bipartite uniform Assumption (iii) neighbor weight matrix on `Fin (m + 3)`:
$\alpha_{il} = 1/2$ for $(i, l) \in E(C_{m+3})$ and $0$ otherwise. -/
noncomputable def cycleNeighborWeights (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i l ↦ if (cycleGraph m).Adj i l then (1 / 2 : ℝ) else 0

/-- Entrywise evaluation of `cycleNeighborWeights`. -/
@[simp, grind =]
theorem cycleNeighborWeights_apply (m : ℕ) (i l : Fin m) :
    cycleNeighborWeights m i l = if (cycleGraph m).Adj i l then (1 / 2 : ℝ) else 0 := by
  rfl

/-- `cycleNeighborWeights (n + 3)` satisfies every literal condition of §4.1 Assumption (iii):
symmetric, non-negative, supported on graph edges, neighbor sums equal to `1`, and hence doubly
stochastic. -/
theorem cycleNeighborWeights_assumptions (n : ℕ) :
    (cycleNeighborWeights (n + 3)).IsSymm ∧
    (∀ i l : Fin (n + 3), 0 ≤ cycleNeighborWeights (n + 3) i l) ∧
    (∀ i l : Fin (n + 3), l ∉ (cycleGraph (n + 3)).neighborFinset i →
      cycleNeighborWeights (n + 3) i l = 0) ∧
    (∀ i : Fin (n + 3), ∑ l ∈ (cycleGraph (n + 3)).neighborFinset i,
      cycleNeighborWeights (n + 3) i l = 1) ∧
    cycleNeighborWeights (n + 3) ∈ doublyStochastic ℝ (Fin (n + 3)) := by
  have hsymm : (cycleNeighborWeights (n + 3)).IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, cycleGraph_adj, or_comm]
  have hnn : ∀ i l : Fin (n + 3), 0 ≤ cycleNeighborWeights (n + 3) i l := fun i l ↦ by
    rw [cycleNeighborWeights_apply]
    split_ifs <;> norm_num
  have hsupp : ∀ i l : Fin (n + 3), l ∉ (cycleGraph (n + 3)).neighborFinset i →
      cycleNeighborWeights (n + 3) i l = 0 := fun i l hl ↦ by
    rw [mem_neighborFinset] at hl
    simp [cycleNeighborWeights_apply, hl]
  have hsum : ∀ i : Fin (n + 3), ∑ l ∈ (cycleGraph (n + 3)).neighborFinset i,
      cycleNeighborWeights (n + 3) i l = 1 := fun i ↦ by
    have hcongr : ∑ l ∈ (cycleGraph (n + 3)).neighborFinset i,
        cycleNeighborWeights (n + 3) i l =
        ∑ _l ∈ (cycleGraph (n + 3)).neighborFinset i, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [mem_neighborFinset] at hl
      simp [cycleNeighborWeights_apply, hl]
    rw [hcongr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.cycleGraph_degree_three_le, nsmul_eq_mul]
    norm_num
  exact ⟨hsymm, hnn, hsupp, hsum,
    neighborWeightMatrix_mem_doublyStochastic (cycleGraph (n + 3)) hsymm hnn hsupp hsum⟩

/-- Bipartite alternating parity vector `altVec m i = (-1 : ℝ) ^ i.val`. -/
def altVec (m : ℕ) : Fin m → ℝ :=
  fun i ↦ (-1 : ℝ) ^ i.val

/-- Entrywise evaluation of `altVec`. -/
@[simp, grind =]
theorem altVec_apply (m : ℕ) (i : Fin m) : altVec m i = (-1 : ℝ) ^ i.val := by
  rfl

/-- For any even cycle `n + 3 = 2 * t`, `altVec (n + 3)` satisfies `u (i - 1) = - u i` and
`u (i + 1) = - u i`, hence is an eigenvector of `cycleNeighborWeights` with eigenvalue `-1`. -/
theorem cycleNeighborWeights_mulVec_altVec (n t : ℕ) (heven : n + 3 = 2 * t) :
    cycleNeighborWeights (n + 3) *ᵥ altVec (n + 3) = -altVec (n + 3) := by
  ext i
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  have hsub : altVec (n + 3) (i - 1) = -altVec (n + 3) i := by
    simp only [altVec_apply, Fin.val_sub, h1]
    by_cases hx0 : i.val = 0
    · rw [hx0, show (n + 3 - 1 + 0) % (n + 3) = n + 2 from Nat.mod_eq_of_lt (by omega)]
      have hodd : Odd (n + 2) := ⟨t - 1, by omega⟩
      simp [hodd.neg_one_pow]
    · have hix : i.val < n + 3 := i.isLt
      have hmod : (n + 3 - 1 + i.val) % (n + 3) = i.val - 1 := by
        rw [show n + 3 - 1 + i.val = (i.val - 1) + (n + 3) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      conv_rhs => rw [show i.val = (i.val - 1) + 1 by omega, pow_succ]
      ring
  have hadd : altVec (n + 3) (i + 1) = -altVec (n + 3) i := by
    simp only [altVec_apply, Fin.val_add, h1]
    by_cases hxl : i.val = n + 2
    · rw [hxl, show (n + 2 + 1) % (n + 3) = 0 by simp]
      have hodd : Odd (n + 2) := ⟨t - 1, by omega⟩
      simp [hodd.neg_one_pow]
    · have hix : i.val < n + 3 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega), pow_succ]
      ring
  have hne : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  have hsupp := (cycleNeighborWeights_assumptions n).2.2.1
  rw [Matrix.mulVec, dotProduct]
  have hsub_fin : ∑ l : Fin (n + 3), cycleNeighborWeights (n + 3) i l * altVec (n + 3) l =
      ∑ l ∈ (cycleGraph (n + 3)).neighborFinset i,
        cycleNeighborWeights (n + 3) i l * altVec (n + 3) l := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [hsupp i l hl, zero_mul]
  rw [hsub_fin, SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair hne]
  have hadj1 : (cycleGraph (n + 3)).Adj i (i - 1) := by
    rw [← SimpleGraph.mem_neighborFinset, SimpleGraph.cycleGraph_neighborFinset]
    simp
  have hadj2 : (cycleGraph (n + 3)).Adj i (i + 1) := by
    rw [← SimpleGraph.mem_neighborFinset, SimpleGraph.cycleGraph_neighborFinset]
    simp
  simp only [cycleNeighborWeights_apply, hadj1, hadj2, ↓reduceIte, Pi.neg_apply]
  linarith

/-- On `Fin (n + 3)` with `n + 3 = 2 * t`, `pairwiseConsensusError (altVec (n + 3)) = 2`. -/
theorem pairwiseConsensusError_altVec (n t : ℕ) (heven : n + 3 = 2 * t) :
    pairwiseConsensusError (altVec (n + 3)) = 2 := by
  refine pairwiseConsensusError_eq_of_pair (altVec (n + 3)) (fun i l ↦ ?_) ?_
  · have hsub : |altVec (n + 3) i - altVec (n + 3) l| ≤
        |altVec (n + 3) i| + |altVec (n + 3) l| := abs_sub _ _
    have hi : |altVec (n + 3) i| = 1 := by simp [altVec_apply]
    have hl : |altVec (n + 3) l| = 1 := by simp [altVec_apply]
    linarith
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp [altVec_apply]
    norm_num

/-- **Formal Refutation of Theorem 1 on Literal Algorithm 1 (`localDiffUpdateIterate`,
§4.1 lines 208–218)**:
Under all standing Assumptions (i)–(iii) (explicit non-diagonal SPD matrix `A`, connected graph
$G = C_{10}$, symmetric non-negative edge-supported weights $\alpha_{il} = 1/2$ summing to $1$ on
$\mathcal{N}_i$), even when all agents share the same constant predictor $\mathbf{f} = c\mathbf{1}$,
the literal Algorithm 1 update `localDiffUpdateIterate` amplifies alternating initial errors
as $e_{\max}^{(k)} = 2 \cdot 2^k \to \infty$, refuting every $\delta \in (0, 1)$ consensus bound. -/
theorem thm1_refuted_localDiffUpdate (c : ℝ) :
    let A : Matrix (Fin 10) (Fin 10) ℝ := (3 : ℝ) • 1 + (cycleGraph 10).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let α : Matrix (Fin 10) (Fin 10) ℝ := cycleNeighborWeights 10
    A.PosDef ∧
    G.Connected ∧
    (α.IsSymm ∧ (∀ i l, 0 ≤ α i l) ∧ (∀ i l, l ∉ G.neighborFinset i → α i l = 0) ∧
      (∀ i, ∑ l ∈ G.neighborFinset i, α i l = 1)) ∧
    (∀ k : ℕ,
      pairwiseConsensusError (localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k) =
        2 * 2 ^ k) ∧
    ¬ (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ k : ℕ,
        pairwiseConsensusError (localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k) ≤
          (1 - δ) ^ k * pairwiseConsensusError (altVec 10)) ∧
      Tendsto (fun k : ℕ ↦
        pairwiseConsensusError (localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k))
        atTop (nhds 0)) := by
  intro A G α
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_one.smul (by simp : IsSelfAdjoint (3 : ℝ))).add
        (G.isHermitian_lapMatrix ℝ), fun x hx ↦ ?_⟩
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hL : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
      simpa only [RCLike.re_to_real, star_trivial] using
        (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      simpa [dotProduct, sq] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    linarith
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  obtain ⟨hsymm, hnn, hsupp, hsum, _⟩ := cycleNeighborWeights_assumptions 7
  have hstep_vec : ∀ x : Fin 10 → ℝ,
      localDiffUpdateStep G α (fun _ ↦ c) x = (α - 1) *ᵥ x + fun _ ↦ c :=
    fun x ↦ localDiffUpdateStep_eq_sub_one_mulVec G α (fun _ ↦ c) x hsupp hsum
  have hmul_alt : (α - 1) *ᵥ altVec 10 = (-2 : ℝ) • altVec 10 := by
    rw [Matrix.sub_mulVec, one_mulVec, cycleNeighborWeights_mulVec_altVec 7 5 (by norm_num)]
    ext i
    simp
    ring
  have hmul_const : ∀ r : ℝ, (α - 1) *ᵥ (fun _ : Fin 10 ↦ r) = 0 := fun r ↦ by
    have hds := (cycleNeighborWeights_assumptions 7).2.2.2.2
    rw [Matrix.sub_mulVec, one_mulVec, mulVec_const_of_mem_doublyStochastic hds r]
    ext i
    simp
  have hiter : ∀ k : ℕ,
      localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k =
        fun i ↦ (-2 : ℝ) ^ k * altVec 10 i + (if k = 0 then 0 else c) := by
    intro k
    induction k with
    | zero =>
      ext i
      simp
    | succ k ih =>
      rw [localDiffUpdateIterate_succ, hstep_vec, ih]
      have hdecomp :
          (fun i ↦ (-2 : ℝ) ^ k * altVec 10 i + if k = 0 then 0 else c) =
            (-2 : ℝ) ^ k • altVec 10 + fun _ ↦ if k = 0 then 0 else c := by
        ext i; simp
      rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, hmul_alt, hmul_const, add_zero]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, pow_succ]
      ring
  have herr : ∀ k : ℕ,
      pairwiseConsensusError (localDiffUpdateIterate G α (fun _ ↦ c) (altVec 10) k) =
        2 * 2 ^ k := fun k ↦ by
    rw [hiter k]
    refine pairwiseConsensusError_eq_of_pair _ (fun i l ↦ ?_) ?_
    · have hi : |altVec 10 i| = 1 := by simp [altVec_apply]
      have hl : |altVec 10 l| = 1 := by simp [altVec_apply]
      have hdiff :
          |((-2 : ℝ) ^ k * altVec 10 i + if k = 0 then 0 else c) -
            ((-2 : ℝ) ^ k * altVec 10 l + if k = 0 then 0 else c)| =
            2 ^ k * |altVec 10 i - altVec 10 l| := by
        rw [show ((-2 : ℝ) ^ k * altVec 10 i + if k = 0 then 0 else c) -
            ((-2 : ℝ) ^ k * altVec 10 l + if k = 0 then 0 else c) =
            (-2 : ℝ) ^ k * (altVec 10 i - altVec 10 l) by ring, abs_mul, abs_pow,
          show |(-2 : ℝ)| = 2 by norm_num]
      rw [hdiff]
      have h2 : |altVec 10 i - altVec 10 l| ≤ 2 := by
        have htri := abs_sub (altVec 10 i) (altVec 10 l)
        linarith
      linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      simp only [altVec_apply, pow_zero, mul_one, pow_one, mul_neg]
      rw [show ((-2 : ℝ) ^ k + if k = 0 then 0 else c) -
          (-(-2 : ℝ) ^ k + if k = 0 then 0 else c) = 2 * (-2 : ℝ) ^ k by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        show |(-2 : ℝ)| = 2 by norm_num]
  refine ⟨hA, hG, ⟨hsymm, hnn, hsupp, hsum⟩, herr, ?_⟩
  rintro ⟨δ, hδ_pos, hδ_lt, hbound, _⟩
  have h1 := hbound 1
  rw [herr 1, pairwiseConsensusError_altVec 7 5 (by norm_num)] at h1
  nlinarith

/-- **Formal Refutation of Theorem 1 on Bipartite Assumption (iii) Matrix Update
(`matrixConsensusIterate`, §4.1 lines 208–225)**:
Under all standing Assumptions (i)–(iii) on $C_{10}$, literal Assumption (iii) weights
$\mathbf{W} = \alpha$ have eigenvalue $-1$ ($\mathrm{SLEM}(\mathbf{W}) = 1$), so even with
constant predictor $\mathbf{f} = c\mathbf{1}$, `matrixConsensusIterate W f (altVec 10) k`
preserves constant non-zero consensus error $e_{\max}^{(k)} = 2$ for all $k \in \mathbb{N}$. -/
theorem thm1_refuted_matrixConsensus_bipartite (c : ℝ) :
    let A : Matrix (Fin 10) (Fin 10) ℝ := (3 : ℝ) • 1 + (cycleGraph 10).lapMatrix ℝ
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let W : Matrix (Fin 10) (Fin 10) ℝ := cycleNeighborWeights 10
    A.PosDef ∧
    G.Connected ∧
    W ∈ doublyStochastic ℝ (Fin 10) ∧
    (∀ k : ℕ,
      pairwiseConsensusError (matrixConsensusIterate W (fun _ ↦ c) (altVec 10) k) = 2) ∧
    ¬ (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ k : ℕ,
        pairwiseConsensusError (matrixConsensusIterate W (fun _ ↦ c) (altVec 10) k) ≤
          (1 - δ) ^ k * pairwiseConsensusError (altVec 10)) ∧
      Tendsto (fun k : ℕ ↦
        pairwiseConsensusError (matrixConsensusIterate W (fun _ ↦ c) (altVec 10) k))
        atTop (nhds 0)) := by
  intro A G W
  have hA := (thm1_refuted_localDiffUpdate c).1
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hds : W ∈ doublyStochastic ℝ (Fin 10) := (cycleNeighborWeights_assumptions 7).2.2.2.2
  have hiter : ∀ k : ℕ,
      matrixConsensusIterate W (fun _ ↦ c) (altVec 10) k =
        fun i ↦ (-1 : ℝ) ^ k * altVec 10 i + (k : ℝ) * c := by
    intro k
    induction k with
    | zero =>
      ext i
      simp
    | succ k ih =>
      rw [matrixConsensusIterate_succ, ih]
      have hdecomp :
          (fun i ↦ (-1 : ℝ) ^ k * altVec 10 i + (k : ℝ) * c) =
            (-1 : ℝ) ^ k • altVec 10 + fun _ ↦ (k : ℝ) * c := by
        ext i; simp
      rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul,
        cycleNeighborWeights_mulVec_altVec 7 5 (by norm_num),
        mulVec_const_of_mem_doublyStochastic hds]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      ring
  have herr : ∀ k : ℕ,
      pairwiseConsensusError (matrixConsensusIterate W (fun _ ↦ c) (altVec 10) k) = 2 := by
    intro k
    rw [hiter k]
    refine pairwiseConsensusError_eq_of_pair _ (fun i l ↦ ?_) ?_
    · have hi : |altVec 10 i| = 1 := by simp [altVec_apply]
      have hl : |altVec 10 l| = 1 := by simp [altVec_apply]
      have hdiff :
          |((-1 : ℝ) ^ k * altVec 10 i + (k : ℝ) * c) -
            ((-1 : ℝ) ^ k * altVec 10 l + (k : ℝ) * c)| = |altVec 10 i - altVec 10 l| := by
        rw [show ((-1 : ℝ) ^ k * altVec 10 i + (k : ℝ) * c) -
            ((-1 : ℝ) ^ k * altVec 10 l + (k : ℝ) * c) =
            (-1 : ℝ) ^ k * (altVec 10 i - altVec 10 l) by ring, abs_mul, abs_pow,
          show |(-1 : ℝ)| = 1 by norm_num, one_pow, one_mul]
      rw [hdiff]
      linarith [abs_sub (altVec 10 i) (altVec 10 l)]
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
      simp only [altVec_apply, pow_zero, mul_one, pow_one, mul_neg]
      rw [show ((-1 : ℝ) ^ k + (k : ℝ) * c) - (-(-1 : ℝ) ^ k + (k : ℝ) * c) =
          2 * (-1 : ℝ) ^ k by ring, abs_mul, abs_pow, show |(-1 : ℝ)| = 1 by norm_num,
        one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hA, hG, hds, herr, ?_⟩
  rintro ⟨δ, hδ_pos, hδ_lt, hbound, _⟩
  have h1 := hbound 1
  rw [herr 1, pairwiseConsensusError_altVec 7 5 (by norm_num)] at h1
  nlinarith

/-- **Formal Refutation of Theorem 1 under Non-Constant Neural Predictors (`lines 208–225`)**:
Even when $\mathbf{W}$ is a symmetric doubly stochastic matrix with a strict mean-zero
spectral contraction
($\mathrm{SLEM} < 1$, here $\mathbf{W} = \mathbf{I} - \frac{1}{10}\mathbf{L}_{C_{10}}$),
Assumptions (i)–(iii) permit non-constant local predictors $\mathbf{f} = \mathrm{altVec}\ 10$ across
different submatrices. Starting from consensus $\boldsymbol{\lambda}^{(0)} = 0$ ($e^{(0)} = 0$),
every iterate $k \ge 1$ has $e_{\max}^{(k)} \ge 2$, refuting both
$e^{(k)} \le (1 - \delta)^k e^{(0)}$ and $e^{(k)} \to 0$. -/
theorem thm1_refuted_matrixConsensus_nonconstant_predictor :
    let G : SimpleGraph (Fin 10) := cycleGraph 10
    let W : Matrix (Fin 10) (Fin 10) ℝ := laplacianWeightMatrix G (1 / 10)
    let f : Fin 10 → ℝ := altVec 10
    G.Connected ∧
    W ∈ doublyStochastic ℝ (Fin 10) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ IsMeanZeroContraction W (1 - δ)) ∧
    (∀ k : ℕ,
      matrixConsensusIterate W f 0 k =
        (∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t) • altVec 10) ∧
    (∀ k : ℕ, 1 ≤ k →
      2 ≤ pairwiseConsensusError (matrixConsensusIterate W f 0 k)) ∧
    ¬ (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ k : ℕ,
        pairwiseConsensusError (matrixConsensusIterate W f 0 k) ≤
          (1 - δ) ^ k * pairwiseConsensusError (0 : Fin 10 → ℝ)) ∧
      Tendsto (fun k : ℕ ↦
        pairwiseConsensusError (matrixConsensusIterate W f 0 k))
        atTop (nhds 0)) := by
  intro G W f
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_of_ge_three (by omega)
  have hα_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hdeg : ∀ i : Fin 10, (1 / 10 : ℝ) * (G.degree i : ℝ) ≤ 1 := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le]
    norm_num
  have hmax : (1 / 10 : ℝ) * G.maxLapEigenvalue < 1 := by
    rw [SimpleGraph.maxLapEigenvalue_cycleGraph_ten]
    norm_num
  have hds := laplacianWeightMatrix_mem_doublyStochastic G hα_pos.le hdeg
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix hG hα_pos hmax
  have hL_eig : G.lapMatrix ℝ *ᵥ altVec 10 = (4 : ℝ) • altVec 10 := by
    ext i
    have h1 : (1 : Fin 10).val = 1 := by simp
    have hsub : altVec 10 (i - 1) = -altVec 10 i := by
      simp only [altVec_apply, Fin.val_sub, h1]
      by_cases hx0 : i.val = 0
      · rw [hx0, show (10 - 1 + 0) % 10 = 9 from by decide]
        norm_num
      · have hix : i.val < 10 := i.isLt
        have hmod : (10 - 1 + i.val) % 10 = i.val - 1 := by omega
        rw [hmod]
        conv_rhs => rw [show i.val = (i.val - 1) + 1 by omega, pow_succ]
        ring
    have hadd : altVec 10 (i + 1) = -altVec 10 i := by
      simp only [altVec_apply, Fin.val_add, h1]
      by_cases hxl : i.val = 9
      · rw [hxl, show (9 + 1) % 10 = 0 from by decide]
        norm_num
      · have hix : i.val < 10 := i.isLt
        rw [Nat.mod_eq_of_lt (by omega), pow_succ]
        ring
    have hne : i - 1 ≠ i + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
      exact ne_of_beq_false rfl
    rw [lapMatrix_mulVec_apply, SimpleGraph.cycleGraph_degree_three_le,
      SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair hne, Pi.smul_apply, smul_eq_mul,
      hsub, hadd]
    push_cast
    ring
  have hW_eig : W *ᵥ altVec 10 = (3 / 5 : ℝ) • altVec 10 := by
    rw [show W = laplacianWeightMatrix G (1 / 10) by rfl, laplacianWeightMatrix_def,
      sub_mulVec, one_mulVec, smul_mulVec, hL_eig, smul_smul]
    ext i
    simp
    ring
  have hiter : ∀ k : ℕ,
      matrixConsensusIterate W f 0 k =
        (∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t) • altVec 10 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [matrixConsensusIterate_succ, ih, Matrix.mulVec_smul, hW_eig, smul_smul,
        Finset.sum_range_succ']
      ext i
      have hsum :
          (∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t) * (3 / 5 : ℝ) =
            ∑ x ∈ Finset.range k, (3 / 5 : ℝ) ^ (x + 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      dsimp [f]
      rw [pow_zero, hsum]
      ring
  have herr_ge : ∀ k : ℕ, 1 ≤ k →
      2 ≤ pairwiseConsensusError (matrixConsensusIterate W f 0 k) := by
    intro k hk
    rw [hiter k]
    have hsum_ge : 1 ≤ ∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t := by
      have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
      have hle : (3 / 5 : ℝ) ^ 0 ≤ ∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t :=
        Finset.single_le_sum (fun t _ ↦ pow_nonneg (by norm_num) t) h0
      simpa using hle
    have hpair := abs_sub_le_pairwiseConsensusError
      ((∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t) • altVec 10) ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, altVec_apply, pow_zero, mul_one,
      pow_one, mul_neg] at hpair
    rw [show (∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t) -
        (-(∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t)) =
        2 * ∑ t ∈ Finset.range k, (3 / 5 : ℝ) ^ t by ring,
      abs_of_nonneg (by linarith)] at hpair
    linarith
  refine ⟨hG, hds, ⟨_, hδ_pos, hδ_lt, hcontr⟩, hiter, herr_ge, ?_⟩
  rintro ⟨δ, _, _, hbound, _⟩
  have h1 := hbound 1
  have h0 : pairwiseConsensusError (0 : Fin 10 → ℝ) = 0 := by
    exact (consensusError_eq_zero_of_isConsensusVector (isConsensusVector_const 0)).2
  rw [h0, mul_zero] at h1
  linarith [herr_ge 1 le_rfl]

/-- **Erratum-Analysis Special Case (`l2ConsensusError f = 0`) — $L^2$ Consensus**:
If `matrixConsensusIterate W f lam₀` additionally assumes identical neural network predictions
across agents (`l2ConsensusError f = 0`) and strict contraction `IsMeanZeroContraction W (1 - δ)`
with `0 < δ < 1`, then $e_2^{(k)} \le (1 - \delta)^k e_2^{(0)} \to 0$. -/
theorem erratumRepair_consensus_of_constant_predictor_l2 {W : Matrix V V ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hW_contr : IsMeanZeroContraction W (1 - δ))
    {f : V → ℝ} (hf : l2ConsensusError f = 0) (lam₀ : V → ℝ) :
    (∀ k : ℕ, l2ConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      (1 - δ) ^ k * l2ConsensusError lam₀) ∧
    Tendsto (fun k : ℕ ↦ l2ConsensusError (matrixConsensusIterate W f lam₀ k))
      atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, l2ConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      (1 - δ) ^ k * l2ConsensusError lam₀ := fun k ↦ by
    have h := l2ConsensusError_matrixConsensusIterate_le hW_contr f lam₀ k
    simpa [hf] using h
  refine ⟨hbound, ?_⟩
  have hρ_nn : 0 ≤ 1 - δ := by linarith
  have hρ_lt : 1 - δ < 1 := by linarith
  have htend :
      Tendsto (fun k : ℕ ↦ (1 - δ) ^ k * l2ConsensusError lam₀) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (l2ConsensusError lam₀)
  exact squeeze_zero (fun _ ↦ l2ConsensusError_nonneg _) hbound htend

/-- **Erratum-Analysis Special Case (`l2ConsensusError f = 0`) — Pairwise Consensus**:
Under the extra constant-predictor hypothesis `hf : l2ConsensusError f = 0`,
`pairwiseConsensusError` decays exponentially as
$\sqrt{2|V|}(1 - \delta)^k e_{\max}^{(0)} \to 0$. -/
theorem erratumRepair_consensus_of_constant_predictor_pairwise {W : Matrix V V ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hW_contr : IsMeanZeroContraction W (1 - δ))
    {f : V → ℝ} (hf : l2ConsensusError f = 0) (lam₀ : V → ℝ) :
    (∀ k : ℕ, pairwiseConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) * (1 - δ) ^ k *
        pairwiseConsensusError lam₀) ∧
    Tendsto (fun k : ℕ ↦ pairwiseConsensusError (matrixConsensusIterate W f lam₀ k))
      atTop (nhds 0) := by
  have hl2 := (erratumRepair_consensus_of_constant_predictor_l2 hδ_pos hδ_lt hW_contr hf lam₀).1
  have hbound : ∀ k : ℕ, pairwiseConsensusError (matrixConsensusIterate W f lam₀ k) ≤
      Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) * (1 - δ) ^ k *
        pairwiseConsensusError lam₀ := fun k ↦ by
    calc pairwiseConsensusError (matrixConsensusIterate W f lam₀ k)
        ≤ Real.sqrt 2 * l2ConsensusError (matrixConsensusIterate W f lam₀ k) :=
          pairwiseConsensusError_le_sqrt_two_mul_l2ConsensusError _
      _ ≤ Real.sqrt 2 * ((1 - δ) ^ k * l2ConsensusError lam₀) :=
          mul_le_mul_of_nonneg_left (hl2 k) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * ((1 - δ) ^ k *
            (Real.sqrt (Fintype.card V : ℝ) * pairwiseConsensusError lam₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (l2ConsensusError_le_sqrt_card_mul_pairwiseConsensusError lam₀)
            (pow_nonneg (by linarith) k)
      _ = Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) * (1 - δ) ^ k *
            pairwiseConsensusError lam₀ := by ring
  refine ⟨hbound, ?_⟩
  have hρ_nn : 0 ≤ 1 - δ := by linarith
  have hρ_lt : 1 - δ < 1 := by linarith
  have htend :
      Tendsto (fun k : ℕ ↦ Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) * (1 - δ) ^ k *
        pairwiseConsensusError lam₀) atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul
      (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ))).mul_const (pairwiseConsensusError lam₀)
    simpa [mul_assoc] using h1
  exact squeeze_zero (fun _ ↦ pairwiseConsensusError_nonneg _) hbound htend

/-- **Erratum-Analysis End-to-End Laplacian Consensus under Constant Predictors**:
When $\mathbf{A}$ is SPD, $\mathcal{G}$ is connected,
$\mathbf{W} = \mathbf{I} - \alpha \mathbf{L}_{\mathcal{G}}$ with $0 < \alpha$ and
$\alpha \lambda_{\max}(\mathcal{G}) < 1$, and additionally $e_2(\mathbf{f}) = 0$,
`matrixConsensusIterate W f lam₀` contracts consensus error exponentially. -/
theorem erratumRepair_laplacian_matrixConsensus_convergence {n : Type*} [Fintype n]
    [DecidableEq n] [Nontrivial V] {A : Matrix n n ℝ} (hA : A.PosDef)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {α : ℝ} (hα_pos : 0 < α) (hα_deg : ∀ i : V, α * (G.degree i : ℝ) ≤ 1)
    (hα_max : α * G.maxLapEigenvalue < 1)
    {f : V → ℝ} (hf : l2ConsensusError f = 0) (lam₀ : V → ℝ) :
    (∀ j : n, 0 < hA.isHermitian.eigenvalues j) ∧
    (laplacianWeightMatrix G α).IsSymm ∧
    laplacianWeightMatrix G α ∈ doublyStochastic ℝ V ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ k : ℕ, l2ConsensusError (matrixConsensusIterate (laplacianWeightMatrix G α) f lam₀ k) ≤
        (1 - δ) ^ k * l2ConsensusError lam₀) ∧
      Tendsto (fun k : ℕ ↦
        l2ConsensusError (matrixConsensusIterate (laplacianWeightMatrix G α) f lam₀ k))
        atTop (nhds 0) := by
  refine ⟨posDef_eigenvalues_pos hA, isSymm_laplacianWeightMatrix G α,
    laplacianWeightMatrix_mem_doublyStochastic G hα_pos.le hα_deg, ?_⟩
  obtain ⟨hδ_pos, hδ_lt, hcontr⟩ := isMeanZeroContraction_laplacianWeightMatrix hG hα_pos hα_max
  refine ⟨1 - Real.sqrt (1 - α * G.algebraicConnectivity), hδ_pos, hδ_lt,
    erratumRepair_consensus_of_constant_predictor_l2 hδ_pos hδ_lt hcontr hf lam₀⟩

end Theorem1Analysis

end Papers.arxiv_2409_06746
