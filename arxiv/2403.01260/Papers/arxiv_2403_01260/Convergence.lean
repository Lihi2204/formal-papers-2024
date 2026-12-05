module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Fuentes Valenzuela, Robin Brown,
   Marco Pavone, "Decentralized Implicit Differentiation", arXiv:2403.01260 (v1),
   https://arxiv.org/abs/2403.01260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01260.Framework
public import Papers.arxiv_2403_01260.BipartiteSystem
public import Papers.arxiv_2403_01260.BandedStructure

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bipartite Bandwidth, Restricted Nonsingularity, and Synchronous Coordination Convergence

Bipartite-graph bandwidth bounds, primal inverse-KKT positive semidefiniteness, nonsingularity of
localized coupling projections, and linear convergence of synchronous coordination for
`arXiv:2403.01260v1` (*Decentralized Implicit Differentiation*) under standard Lean axioms:

1. **Bipartite coupling graph partitions and bandwidth bounds**: canonical constraint and
   subproblem primal partitions `bipartiteConstraintPartition` and `bipartitePrimalPartition` on
   `couplingBipartiteGraph`, bandwidth `1` of `couplingGradMatrix`, bandwidth `2 * B` and `≤ 2`
   of `couplingMatrix` (Lemma 2), and submatrix transfer to `projCouplingMatrix` and
   `projBandwidth`.
2. **Primal inverse-KKT positive semidefiniteness**: positive semidefiniteness of
   `ParametricNLP.primalInvKKTBlock` under `HasSOSC` or positive-definite Lagrangian Hessian
   (Lemma 3), and induced positive semidefiniteness of `blockDiagPrimalInvKkt` and
   `couplingGradMatrix * blockDiagPrimalInvKkt * (couplingGradMatrix)ᵀ`.
3. **Nonsingularity of restricted coupling projections**: invertibility of
   `projCouplingMatrix k ω` for all `k` and `ω : ℤ` under `HasLocalSOSC` or subproblem-wise
   positive-definite Lagrangian Hessians (Lemma 1).
4. **Linear convergence rate of synchronous coordination**: `ℓ∞` operator-norm bounds on
   `localIterMatrixS`, `stackedIterMatrixS`, and `aggregationMatrix * stackedIterMatrixS`,
   iteration-`t` geometric error contraction for `syncCoordStep` and `syncCoordMatrixStep`
   (Theorem 2), and asymptotic convergence to the unique solution of the coupling sensitivity
   system when `convergenceRateFactor < 1`.

## Main declarations

- `SeparableCoupledNLP.bipartiteConstraintPartition`,
  `SeparableCoupledNLP.bipartitePrimalPartition`,
  `SeparableCoupledNLP.hasGraphBandwidth_bipartite_couplingGradMatrix_one`,
  `SeparableCoupledNLP.hasGraphBandwidth_bipartite_couplingMatrix_two_mul`,
  `SeparableCoupledNLP.graphBandwidth_bipartite_couplingMatrix_le_two_mul`,
  `SeparableCoupledNLP.hasGraphBandwidth_bipartite_couplingMatrix_two`,
  `SeparableCoupledNLP.hasGraphBandwidth_projCouplingMatrix_two`,
  `SeparableCoupledNLP.projBandwidth_le_two`,
  `SeparableCoupledNLP.hasGraphBandwidth_projCouplingMatrix_projBandwidth`.
- `Papers.«arxiv-2403.01260».primalInvKKTBlock_posSemidef`,
  `Papers.«arxiv-2403.01260».primalInvKKTBlock_posSemidef_of_posDef`,
  `SeparableCoupledNLP.posSemidef_subproblem_primalInvKKTBlock`,
  `SeparableCoupledNLP.posSemidef_blockDiagPrimalInvKkt`,
  `SeparableCoupledNLP.posSemidef_couplingGradMatrix_mul_blockDiag_mul_transpose`.
- `SeparableCoupledNLP.hasLocalSOSC_of_posDef_hessian`,
  `SeparableCoupledNLP.isUnit_projCouplingMatrix`,
  `SeparableCoupledNLP.isUnit_projCouplingMatrix_of_posDef_hessian`.
- `SeparableCoupledNLP.norm_linftyMulVecCLM_localIterMatrixS_le`,
  `SeparableCoupledNLP.norm_linftyMulVecCLM_stackedIterMatrixS_le`,
  `SeparableCoupledNLP.norm_linftyMulVecCLM_aggregation_mul_stackedIterMatrixS_le`,
  `SeparableCoupledNLP.syncCoordStep_convergence_rate`,
  `SeparableCoupledNLP.syncCoordStep_convergence_rate_of_posDef_hessian`,
  `SeparableCoupledNLP.syncCoordMatrixStep_convergence_rate`,
  `SeparableCoupledNLP.tendsto_syncCoordStep_atTop`,
  `SeparableCoupledNLP.tendsto_syncCoordMatrixStep_atTop`.

## Source correspondence

- `body/3b.Distributedv2.tex`:
  - Section III-B, Lemma 1 (`\label{lemma:Lkw_invertible}`): `isUnit_projCouplingMatrix`,
    `isUnit_projCouplingMatrix_of_posDef_hessian`.
  - Section III-B, Theorem 2 (`\label{th:convergence_rate}`) and Eq. (13) (`\label{eq:alpha}`):
    `norm_linftyMulVecCLM_localIterMatrixS_le`, `norm_linftyMulVecCLM_stackedIterMatrixS_le`,
    `norm_linftyMulVecCLM_aggregation_mul_stackedIterMatrixS_le`,
    `syncCoordStep_convergence_rate`, `syncCoordStep_convergence_rate_of_posDef_hessian`,
    `syncCoordMatrixStep_convergence_rate`, `tendsto_syncCoordStep_atTop`,
    `tendsto_syncCoordMatrixStep_atTop`.
- `Appendices/Proof.tex`:
  - Appendix A-B, Lemma 2 (`\label{lemma:banded}`): `bipartiteConstraintPartition`,
    `bipartitePrimalPartition`, `hasGraphBandwidth_bipartite_couplingGradMatrix_one`,
    `hasGraphBandwidth_bipartite_couplingMatrix_two_mul`,
    `graphBandwidth_bipartite_couplingMatrix_le_two_mul`,
    `hasGraphBandwidth_bipartite_couplingMatrix_two`, `hasGraphBandwidth_projCouplingMatrix_two`,
    `projBandwidth_le_two`, `hasGraphBandwidth_projCouplingMatrix_projBandwidth`.
  - Appendix A-D (`\label{proof:Lkw_invertible}`) and Lemma 3 (`\label{lemma:inverse_KKT_PSD}`):
    `primalInvKKTBlock_posSemidef`, `primalInvKKTBlock_posSemidef_of_posDef`,
    `posSemidef_subproblem_primalInvKKTBlock`, `posSemidef_blockDiagPrimalInvKkt`,
    `posSemidef_couplingGradMatrix_mul_blockDiag_mul_transpose`, `isUnit_projCouplingMatrix`,
    `isUnit_projCouplingMatrix_of_posDef_hessian`.
  - Appendix A-E (`\label{proof:convergence_rate}`): `norm_linftyMulVecCLM_localIterMatrixS_le`,
    `syncCoordStep_convergence_rate`.
-/

public section

namespace Papers.arxiv_2403_01260

open Filter Function Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace

/-! ### 1. Bipartite Coupling Graph Partitions and Bandwidth Bounds -/

namespace SeparableCoupledNLP

section BipartitePartitions
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Canonical singleton constraint-vertex partition placing each coupling constraint `c` at its
constraint node `Sum.inr c` in `P.couplingBipartiteGraph`. -/
def bipartiteConstraintPartition
    (_ : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    (ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) → Set (ιCouplEq ⊕ ιCouplIneq) :=
  fun v ↦ {c | Sum.inr c = v}

/-- Definitional expansion of `SeparableCoupledNLP.bipartiteConstraintPartition`. -/
theorem bipartiteConstraintPartition_def
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    P.bipartiteConstraintPartition = fun v ↦ {c | Sum.inr c = v} := by rfl

/-- Membership characterization for `SeparableCoupledNLP.bipartiteConstraintPartition`. -/
@[simp, grind =] theorem mem_bipartiteConstraintPartition_iff
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (v : ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) (c : ιCouplEq ⊕ ιCouplIneq) :
    c ∈ P.bipartiteConstraintPartition v ↔ Sum.inr c = v := by rfl

/-- The vertex sets in `P.bipartiteConstraintPartition` are pairwise disjoint. -/
theorem pairwise_disjoint_bipartiteConstraintPartition
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    Pairwise (Disjoint on P.bipartiteConstraintPartition) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Every coupling constraint `c` belongs to `P.bipartiteConstraintPartition (Sum.inr c)`. -/
theorem exists_mem_bipartiteConstraintPartition
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) :
    ∃ v, c ∈ P.bipartiteConstraintPartition v := ⟨Sum.inr c, rfl⟩

/-- Canonical subproblem-block primal vertex partition placing all primal coordinates of
subproblem `k` at subproblem node `Sum.inl k` in `P.couplingBipartiteGraph`. -/
def bipartitePrimalPartition
    (_ : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    (ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) → Set (Sigma ιVar) :=
  fun v ↦ {p | Sum.inl p.1 = v}

/-- Definitional expansion of `SeparableCoupledNLP.bipartitePrimalPartition`. -/
theorem bipartitePrimalPartition_def
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    P.bipartitePrimalPartition = fun v ↦ {p | Sum.inl p.1 = v} := by rfl

/-- Membership characterization for `SeparableCoupledNLP.bipartitePrimalPartition`. -/
@[simp, grind =] theorem mem_bipartitePrimalPartition_iff
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (v : ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) (p : Sigma ιVar) :
    p ∈ P.bipartitePrimalPartition v ↔ Sum.inl p.1 = v := by rfl

/-- The vertex sets in `P.bipartitePrimalPartition` are pairwise disjoint. -/
theorem pairwise_disjoint_bipartitePrimalPartition
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    Pairwise (Disjoint on P.bipartitePrimalPartition) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Every primal coordinate of `i` belongs to `P.bipartitePrimalPartition (Sum.inl i)`. -/
theorem exists_mem_bipartitePrimalPartition_subproblem
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) :
    ∃ v, ∀ k : ιVar i, (⟨i, k⟩ : Sigma ιVar) ∈ P.bipartitePrimalPartition v :=
  ⟨Sum.inl i, fun _ ↦ rfl⟩

/-- On `P.couplingBipartiteGraph`, the coupling constraint gradient matrix `P.couplingGradMatrix`
has graph-induced bandwidth `1` with respect to `P.bipartiteConstraintPartition` and
`P.bipartitePrimalPartition`. -/
theorem hasGraphBandwidth_bipartite_couplingGradMatrix_one [∀ i, DecidableEq (ιVar i)]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    (P.couplingGradMatrix x θ).HasGraphBandwidth P.couplingBipartiteGraph
      P.bipartiteConstraintPartition P.bipartitePrimalPartition 1 := by
  rw [Matrix.hasGraphBandwidth_iff]
  rintro u v hd c hc ⟨k, j⟩ hkj
  rw [mem_bipartiteConstraintPartition_iff] at hc
  rw [mem_bipartitePrimalPartition_iff] at hkj
  dsimp only at hkj; subst hc hkj
  refine couplingGradMatrix_eq_zero_of_not_isInvolvedIn (fun hinv ↦ ?_) x θ j
  have hadj : P.couplingBipartiteGraph.Adj (Sum.inr c) (Sum.inl k) := hinv
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hd
  exact lt_irrefl _ hd

end BipartitePartitions

section BipartiteCouplingBandwidth
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

/-- Under componentwise $C^2$ regularity, if `P.couplingGradMatrix` has
`(P.couplingBipartiteGraph, P.bipartiteConstraintPartition, P.bipartitePrimalPartition)`-bandwidth
`B`, then `P.couplingMatrix` has
`(P.couplingBipartiteGraph, P.bipartiteConstraintPartition, P.bipartiteConstraintPartition)`
bandwidth `2 * B`. -/
theorem hasGraphBandwidth_bipartite_couplingMatrix_two_mul (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) {B : ℕ}
    (hMC : (P.couplingGradMatrix x θ).HasGraphBandwidth P.couplingBipartiteGraph
      P.bipartiteConstraintPartition P.bipartitePrimalPartition B) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).HasGraphBandwidth P.couplingBipartiteGraph
      P.bipartiteConstraintPartition P.bipartiteConstraintPartition (2 * B) :=
  P.hasGraphBandwidth_couplingMatrix_two_mul hC2 νLoc lamLoc ν lam
    P.pairwise_disjoint_bipartiteConstraintPartition P.pairwise_disjoint_bipartitePrimalPartition
    P.exists_mem_bipartitePrimalPartition_subproblem hMC

/-- Under componentwise $C^2$ regularity, the minimum `P.couplingBipartiteGraph`-bandwidth of
`P.couplingMatrix` is at most twice the minimum `P.couplingBipartiteGraph`-bandwidth of
`P.couplingGradMatrix`. -/
theorem graphBandwidth_bipartite_couplingMatrix_le_two_mul (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).graphBandwidth P.couplingBipartiteGraph
        P.bipartiteConstraintPartition P.bipartiteConstraintPartition ≤
      2 * (P.couplingGradMatrix x θ).graphBandwidth P.couplingBipartiteGraph
        P.bipartiteConstraintPartition P.bipartitePrimalPartition :=
  P.graphBandwidth_couplingMatrix_le_two_mul hC2 νLoc lamLoc ν lam
    P.pairwise_disjoint_bipartiteConstraintPartition P.pairwise_disjoint_bipartitePrimalPartition
    P.exists_mem_bipartitePrimalPartition_subproblem
    ⟨1, P.hasGraphBandwidth_bipartite_couplingGradMatrix_one x θ⟩

/-- Under componentwise $C^2$ regularity, `P.couplingMatrix` has `P.couplingBipartiteGraph`
bandwidth `2` with respect to `P.bipartiteConstraintPartition`. -/
theorem hasGraphBandwidth_bipartite_couplingMatrix_two (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.couplingMatrix x θ νLoc lamLoc ν lam).HasGraphBandwidth P.couplingBipartiteGraph
      P.bipartiteConstraintPartition P.bipartiteConstraintPartition 2 :=
  P.hasGraphBandwidth_bipartite_couplingMatrix_two_mul hC2 νLoc lamLoc ν lam
    (P.hasGraphBandwidth_bipartite_couplingGradMatrix_one x θ)

/-- Under componentwise $C^2$ regularity, every principal restricted coupling matrix
`P.projCouplingMatrix k ω` has `P.couplingBipartiteGraph`-induced bandwidth `2` with respect to
`P.projConstraintPartition k ω`. -/
theorem hasGraphBandwidth_projCouplingMatrix_two (hC2 : P.HasProblemC2Regularity x θ)
    (k : ιSub) (ω : ℤ) (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).HasGraphBandwidth P.couplingBipartiteGraph
      (P.projConstraintPartition k ω) (P.projConstraintPartition k ω) 2 := by
  rw [P.projCouplingMatrix_eq_submatrix]
  have hpart : (fun u ↦ (Subtype.val : ↥(P.constraintBall k ω) → _) ⁻¹'
      P.bipartiteConstraintPartition u) = P.projConstraintPartition k ω := by ext u c; simp
  rw [← hpart]
  exact (P.hasGraphBandwidth_bipartite_couplingMatrix_two hC2 νLoc lamLoc ν lam).submatrix
    Subtype.val Subtype.val

/-- Under componentwise $C^2$ regularity, the minimum `P.couplingBipartiteGraph`-bandwidth
`P.projBandwidth k ω` of `P.projCouplingMatrix k ω` is at most `2`. -/
theorem projBandwidth_le_two (hC2 : P.HasProblemC2Regularity x θ) (k : ιSub) (ω : ℤ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.projBandwidth k ω x θ νLoc lamLoc ν lam ≤ 2 := by
  rw [P.projBandwidth_def]
  exact Matrix.graphBandwidth_le
    (P.hasGraphBandwidth_projCouplingMatrix_two hC2 k ω νLoc lamLoc ν lam)

/-- Under componentwise $C^2$ regularity, `P.projCouplingMatrix k ω` attains its minimum
`P.couplingBipartiteGraph`-bandwidth `P.projBandwidth k ω`. -/
theorem hasGraphBandwidth_projCouplingMatrix_projBandwidth (hC2 : P.HasProblemC2Regularity x θ)
    (k : ιSub) (ω : ℤ) (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).HasGraphBandwidth P.couplingBipartiteGraph
      (P.projConstraintPartition k ω) (P.projConstraintPartition k ω)
      (P.projBandwidth k ω x θ νLoc lamLoc ν lam) := by
  rw [P.projBandwidth_def]
  exact Matrix.hasGraphBandwidth_graphBandwidth
    ⟨2, P.hasGraphBandwidth_projCouplingMatrix_two hC2 k ω νLoc lamLoc ν lam⟩

end BipartiteCouplingBandwidth

end SeparableCoupledNLP

/-! ### 2. Primal Inverse-KKT Positive Semidefiniteness -/

section PrimalInvKKTPSD
variable {ιX PParam ιEq ιIneq : Type*} [NormedAddCommGroup PParam] [NormedSpace ℝ PParam]
  [Fintype ιX] [DecidableEq ιX] [Fintype ιEq] [DecidableEq ιEq]
  [Fintype ιIneq] [DecidableEq ιIneq]

/-- For any smooth finite-dimensional `Optimization.ParametricNLP`, the top-left primal block
`Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀` of the inverse KKT Jacobian is positive semidefinite under
$C^2$ regularity, KKT optimality, LICQ, strict complementarity, and second-order sufficiency. -/
theorem primalInvKKTBlock_posSemidef
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) PParam ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : PParam} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).PosSemidef :=
  Q.posSemidef_primalInvKKTBlock hC2 hkkt hlicq hsc hsosc

/-- Strong-convexity specialization: when the primal Lagrangian Hessian matrix at `(x₀, θ₀, ν₀,
lam₀)` is positive definite, `Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀` is positive semidefinite under
$C^2$ regularity, KKT optimality, LICQ, and strict complementarity. -/
theorem primalInvKKTBlock_posSemidef_of_posDef
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) PParam ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : PParam} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hpos : (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀).PosDef) :
    (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).PosSemidef :=
  Q.posSemidef_primalInvKKTBlock_of_posDef hC2 hkkt hlicq hsc hpos

end PrimalInvKKTPSD

namespace SeparableCoupledNLP

section BlockDiagPSD
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [Fintype ιSub] [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [Fintype ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
  {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
  {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}

/-- Every augmented subproblem primal inverse-KKT block `(P.subproblemNLP i).primalInvKKTBlock` is
positive semidefinite under componentwise $C^2$ regularity, global KKT optimality, global LICQ,
global strict complementarity, and subproblem-wise second-order sufficiency. -/
theorem posSemidef_subproblem_primalInvKKTBlock (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (i : ιSub) :
    ((P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x₀)
      (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)).PosSemidef :=
  primalInvKKTBlock_posSemidef (hC2.subproblemNLP i ν₀ lam₀) (hkkt.subproblemNLP hC2 i)
    (hlicq.subproblemNLP hC2 i ν₀ lam₀) (hsc.subproblemNLP i ν₀)
    ((P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).mp hsosc i)

/-- The global block-diagonal primal inverse-KKT matrix `P.blockDiagPrimalInvKkt` is positive
semidefinite under componentwise $C^2$ regularity, global KKT optimality, global LICQ, global
strict complementarity, and subproblem-wise second-order sufficiency. -/
theorem posSemidef_blockDiagPrimalInvKkt [DecidableEq ιSub] (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    (P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).PosSemidef := by
  let GBar := P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hpsd_i := P.posSemidef_subproblem_primalInvKKTBlock hC2 hkkt hlicq hsc hsosc
  have hHerm : GBar.IsHermitian := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [GBar, conjTranspose_apply, star_trivial, blockDiagPrimalInvKkt_apply]
    by_cases h : i₂ = i₁
    · subst h
      simpa [conjTranspose_apply] using congr_fun (congr_fun (hpsd_i i₂).isHermitian k₁) k₂
    · simp [h, Ne.symm h]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun r ↦ ?_
  have hsum : star r ⬝ᵥ (GBar *ᵥ r) = ∑ i : ιSub,
      (fun k ↦ r ⟨i, k⟩) ⬝ᵥ
        ((P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i) *ᵥ fun k ↦ r ⟨i, k⟩) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sigma, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun k' _ ↦ by simp [GBar]
    · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [GBar, Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using (hpsd_i i).dotProduct_mulVec_nonneg _

/-- The congruent coupling Gram-KKT matrix
`P.couplingGradMatrix * P.blockDiagPrimalInvKkt * (P.couplingGradMatrix)ᵀ` is positive
semidefinite under componentwise $C^2$ regularity, global KKT optimality, global LICQ, global
strict complementarity, and subproblem-wise second-order sufficiency. -/
theorem posSemidef_couplingGradMatrix_mul_blockDiag_mul_transpose [DecidableEq ιSub]
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    (P.couplingGradMatrix x₀ θ₀ *
      P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *
      (P.couplingGradMatrix x₀ θ₀)ᵀ).PosSemidef := by
  let MC := P.couplingGradMatrix x₀ θ₀
  let GBar := P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hGBar := P.posSemidef_blockDiagPrimalInvKkt hC2 hkkt hlicq hsc hsosc
  have hGBar_symm : GBarᵀ = GBar := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hGBar.isHermitian.eq]
  have hHerm : (MC * GBar * MCᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hGBar_symm, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  have hquad : star w ⬝ᵥ ((MC * GBar * MCᵀ) *ᵥ w) = (MCᵀ *ᵥ w) ⬝ᵥ (GBar *ᵥ (MCᵀ *ᵥ w)) := by
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  simpa using hGBar.dotProduct_mulVec_nonneg (MCᵀ *ᵥ w)

end BlockDiagPSD

/-! ### 3. Nonsingularity of Restricted Coupling Projections and Convergence Rate -/

/-- Subproblem-wise positive definiteness of the primal Lagrangian Hessian matrices implies
`SeparableCoupledNLP.HasLocalSOSC`. -/
theorem hasLocalSOSC_of_posDef_hessian
    {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
    {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hpos : ∀ i : ιSub, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)) (globalPrimalProj i x₀)).PosDef) :
    P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ :=
  (P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).mpr fun i ↦
    (P.subproblemNLP i).hasSOSC_of_posDef_hessianMatrix (hpos i)

section NonsingularityAndConvergence
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*} [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)] [∀ i, Fintype (ιParam i)]
  [∀ i, DecidableEq (ιParam i)] [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
  [∀ i, DecidableEq (ιLocIneq i)] [Fintype ιCouplEq] [DecidableEq ιCouplEq]
  [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
  {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
  {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}

/-- Every principal restricted coupling projection `P.projCouplingMatrix k ω` is invertible for
all subproblems `k : ιSub` and all integer horizons `ω : ℤ` under componentwise $C^2$ regularity,
global KKT optimality, global LICQ, global strict complementarity, and subproblem-wise
second-order sufficiency. -/
theorem isUnit_projCouplingMatrix (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (k : ιSub) (ω : ℤ) :
    IsUnit (P.projCouplingMatrix k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) := by
  rw [P.projCouplingMatrix_eq_submatrix]
  exact P.isUnit_submatrix_couplingMatrix hC2 hkkt hlicq hsc hsosc Subtype.val_injective

/-- Strong-convexity specialization: when every augmented subproblem Lagrangian Hessian matrix is
positive definite, `P.projCouplingMatrix k ω` is invertible for all `k : ιSub` and all `ω : ℤ`
under componentwise $C^2$ regularity, global KKT optimality, global LICQ, and global strict
complementarity. -/
theorem isUnit_projCouplingMatrix_of_posDef_hessian (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hpos : ∀ i : ιSub, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)) (globalPrimalProj i x₀)).PosDef)
    (k : ιSub) (ω : ℤ) :
    IsUnit (P.projCouplingMatrix k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :=
  P.isUnit_projCouplingMatrix hC2 hkkt hlicq hsc (P.hasLocalSOSC_of_posDef_hessian hpos) k ω

/-! ### 4. Convergence Rate of Synchronous Coordination -/

section LocalIterBound
open scoped Matrix.Norms.L2Operator

private lemma inv_apply_eq_zero_of_offDiag_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix μ μ ℝ} (hunit : IsUnit X) (hoff : ∀ a b : μ, a ≠ b → X a b = 0)
    {a b : μ} (hne : a ≠ b) : X⁻¹ a b = 0 := by
  have hinv_mul : X⁻¹ * X = 1 :=
    Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det X).mp hunit)
  have hmul_entry : ∀ r c : μ, (X⁻¹ * X) r c = X⁻¹ r c * X c c := fun r c ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · intro d _ hdc; rw [hoff d c hdc, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  have hbb_ne : X b b ≠ 0 := fun hb0 ↦ by
    have h1 := congr_fun (congr_fun hinv_mul b) b
    rw [hmul_entry b b, hb0, mul_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  have hab0 := congr_fun (congr_fun hinv_mul a) b
  rw [hmul_entry a b, Matrix.one_apply_ne hne] at hab0
  exact (mul_eq_zero.mp hab0).resolve_right hbb_ne

private lemma toNat_ceil_paper_le_decay {ω : ℤ} {B : ℕ} (hω : 1 ≤ ω) (hB : 1 ≤ B) :
    Int.toNat ⌈(ω : ℝ) / (2 * (B : ℝ)) - 1⌉ ≤
      Int.toNat ⌈(((2 * ω - 1).toNat : ℝ) - (B : ℝ)) / (2 * (B : ℝ))⌉ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) := by positivity
  have hd_cast : ((2 * ω - 1).toNat : ℝ) = 2 * (ω : ℝ) - 1 := by
    have h1 : (((2 * ω - 1).toNat : ℤ) : ℝ) = ((2 * ω - 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    simpa [Int.cast_sub, Int.cast_mul] using h1
  have hω_real : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hle_real : (ω : ℝ) / (2 * (B : ℝ)) - 1 ≤
      (((2 * ω - 1).toNat : ℝ) - (B : ℝ)) / (2 * (B : ℝ)) := by
    rw [hd_cast, le_div_iff₀ h2B_pos, sub_mul, div_mul_cancel₀ _ h2B_pos.ne', one_mul]
    linarith
  exact Int.toNat_le_toNat (Int.ceil_mono hle_real)

/-- Induced `ℓ∞` operator-norm bound for subproblem `k`'s local block-Jacobi iteration matrix
`P.localIterMatrixS k ω` when `0 ≤ ω`. -/
theorem norm_linftyMulVecCLM_localIterMatrixS_le {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (k : ιSub) :
    ‖linftyMulVecCLM (P.localIterMatrixS k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖ ≤
      P.localConvergenceRateFactor k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
  rw [norm_linftyMulVecCLM_le_iff _
    (P.localConvergenceRateFactor_nonneg k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)]
  intro c₀
  let c₀' : ↥(P.constraintBall k ω) := ⟨c₀.1, P.constraintBall_mono hω c₀.2⟩
  have : Nonempty ↥(P.constraintBall k ω) := ⟨c₀'⟩
  let Cω := P.projCouplingMatrix k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let Coff := P.offDiagCouplingMatrix k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let σMax := P.projMaxSingularValue k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let σMin := P.projMinSingularValue k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let BkRaw := P.projBandwidth k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let Bk := max BkRaw 1
  let q := (σMax ^ 2 - σMin ^ 2) / (σMax ^ 2 + σMin ^ 2)
  let ePaper := Int.toNat ⌈(ω : ℝ) / (2 * (Bk : ℝ)) - 1⌉
  let M := (σMax / σMin ^ 2) * q ^ ePaper
  have hunit : IsUnit Cω := P.isUnit_projCouplingMatrix hC2 hkkt hlicq hsc hsosc k ω
  obtain ⟨hMin_pos, hMin_le_Max, _⟩ :=
    Matrix.minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit hunit
  have hMax_eq : σMax = ‖Cω‖ := P.projMaxSingularValue_def k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hMin_eq : σMin = Cω.minSingularValue :=
    P.projMinSingularValue_def k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hσMin_pos : 0 < σMin := hMin_eq ▸ hMin_pos
  have hσMin_le : σMin ≤ σMax := by rw [hMin_eq, hMax_eq]; exact hMin_le_Max
  have hσMax_pos : 0 < σMax := hσMin_pos.trans_le hσMin_le
  have hden_pos : 0 < σMax ^ 2 + σMin ^ 2 := by positivity
  have hq_nonneg : 0 ≤ q :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq₀ hσMin_pos.le hσMax_pos.le |>.mpr hσMin_le)) hden_pos.le
  have hq_le_one : q ≤ 1 :=
    (div_le_one hden_pos).mpr (by have := sq_nonneg σMin; linarith)
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hrow_le : (∑ j : ιCouplEq ⊕ ιCouplIneq,
        |P.localIterMatrixS k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c₀ j|) ≤
      ∑ i : ↥(P.constraintBall k ω), ∑ j' : ↥(P.constraintBallCompl k ω),
        |Cω⁻¹ c₀' i| * |Coff i j'| := by
    have hsub : (∑ j : ιCouplEq ⊕ ιCouplIneq,
          |P.localIterMatrixS k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c₀ j|) =
        ∑ j ∈ P.constraintBallCompl k ω,
          |P.localIterMatrixS k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c₀ j| := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      rw [P.mem_constraintBallCompl_iff, not_not] at hj
      rw [P.localIterMatrixS_apply hω, ite_eq_left_iff.mpr fun h ↦ absurd hj h, abs_zero]
    rw [hsub, ← Finset.sum_coe_sort (P.constraintBallCompl k ω)]
    refine (Finset.sum_le_sum fun j' _ ↦ ?_).trans_eq Finset.sum_comm
    have hj_not : j'.1 ∉ P.constraintBall k ω := (P.mem_constraintBallCompl_iff).mp j'.2
    rw [P.localIterMatrixS_apply hω, ite_eq_right_iff.mpr fun h ↦ absurd h hj_not, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [abs_mul]
    exact congr_arg₂ (· * ·) rfl
      (congr_arg abs (P.offDiagCouplingMatrix_apply k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ i j').symm)
  have hterm_le : ∀ (i : ↥(P.constraintBall k ω)) (j' : ↥(P.constraintBallCompl k ω)),
      |Cω⁻¹ c₀' i| * |Coff i j'| ≤ M * |Coff i j'| := fun i j' ↦ by
    by_cases hCoff : Coff i j' = 0
    · simp [hCoff]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hd_c0k : P.couplingBipartiteGraph.edist (Sum.inr c₀'.1) (Sum.inl k) ≤ 1 := by
        simpa [c₀'] using ((P.mem_constraintBall_iff).mp c₀.2).2
      have hd_ji : P.couplingBipartiteGraph.edist (Sum.inr j'.1) (Sum.inr i.1) ≤ 2 := by
        rw [P.couplingBipartiteGraph.edist_comm]
        by_contra! hlt
        have hCoff_eq : Coff i j' = P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ i.1 j'.1 :=
          P.offDiagCouplingMatrix_apply k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ i j'
        exact hCoff (hCoff_eq.trans <| (P.hasGraphBandwidth_bipartite_couplingMatrix_two hC2
          νLoc₀ lamLoc₀ ν₀ lam₀).eq_zero_of_lt_edist hlt rfl rfl)
      have hd_jk : (((2 * ω + 1).toNat : ℕ) : ℕ∞) <
          P.couplingBipartiteGraph.edist (Sum.inr j'.1) (Sum.inl k) := by
        have hj_not := (P.mem_constraintBallCompl_iff).mp j'.2
        rw [P.mem_constraintBall_iff, not_and, not_le] at hj_not
        exact hj_not (by omega)
      have hbw_raw : Cω.HasGraphBandwidth P.couplingBipartiteGraph
          (P.projConstraintPartition k ω) (P.projConstraintPartition k ω) BkRaw :=
        P.hasGraphBandwidth_projCouplingMatrix_projBandwidth hC2 k ω νLoc₀ lamLoc₀ ν₀ lam₀
      rcases eq_or_lt_of_le hω with rfl | hω_pos
      · have hBk_pos : (0 : ℝ) < (Bk : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have : 1 ≤ Bk := le_max_right _ _; omega))
        have he_paper0 : ePaper = 0 :=
          Int.toNat_of_nonpos (Int.ceil_le.mpr (by norm_num))
        have he_decay0 : Int.toNat ⌈((0 : ℝ) - (Bk : ℝ)) / (2 * (Bk : ℝ))⌉ = 0 := by
          refine Int.toNat_of_nonpos (Int.ceil_le.mpr ?_)
          rw [Int.cast_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hdecay := Matrix.abs_inv_apply_le_opNorm_of_hasGraphBandwidth
          (P.pairwise_disjoint_projConstraintPartition k 0)
          (P.exists_mem_projConstraintPartition k 0) hunit
          (B := Bk) (hbw_raw.mono (le_max_left BkRaw 1)) (le_max_right BkRaw 1)
          (zero_le : ((0 : ℕ) : ℕ∞) ≤ _)
          (P.mem_projConstraintPartition_iff k 0 (Sum.inr c₀'.1) c₀' |>.mpr rfl)
          (P.mem_projConstraintPartition_iff k 0 (Sum.inr i.1) i |>.mpr rfl)
        refine hdecay.trans_eq ?_
        dsimp only [M, q]
        rw [← hMax_eq, ← hMin_eq, Nat.cast_zero, he_decay0, he_paper0]
      · have hω1 : 1 ≤ ω := by omega
        rcases Nat.eq_zero_or_pos BkRaw with hBk0 | hBk1
        · by_cases hic : c₀' = i
          · subst hic
            have htri : P.couplingBipartiteGraph.edist (Sum.inr j'.1) (Sum.inl k) ≤ 3 :=
              SimpleGraph.edist_triangle.trans (add_le_add hd_ji hd_c0k)
            have h3_le : (3 : ℕ∞) ≤ (((2 * ω + 1).toNat : ℕ) : ℕ∞) := by
              exact_mod_cast (show 3 ≤ (2 * ω + 1).toNat by omega)
            exact absurd (htri.trans h3_le) hd_jk.not_ge
          · have hoff : ∀ a b : ↥(P.constraintBall k ω), a ≠ b → Cω a b = 0 := fun a b hab ↦ by
              have hne_v : (Sum.inr a.1 : ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) ≠ Sum.inr b.1 :=
                fun heq ↦ hab (Subtype.ext (Sum.inr.inj heq))
              have hed_pos : (0 : ℕ∞) <
                  P.couplingBipartiteGraph.edist (Sum.inr a.1) (Sum.inr b.1) :=
                pos_iff_ne_zero.mpr (by rwa [ne_eq, SimpleGraph.edist_eq_zero_iff])
              exact (hBk0 ▸ hbw_raw).eq_zero_of_lt_edist hed_pos rfl rfl
            rw [inv_apply_eq_zero_of_offDiag_zero hunit hoff hic, abs_zero]
            exact hM_nonneg
        · have hBk_eq : Bk = BkRaw := max_eq_left hBk1
          let d : ℕ := (2 * ω - 1).toNat
          have hd_ic : (d : ℕ∞) ≤
              P.couplingBipartiteGraph.edist (Sum.inr i.1) (Sum.inr c₀'.1) := by
            have htri : P.couplingBipartiteGraph.edist (Sum.inr j'.1) (Sum.inl k) ≤
                2 + (P.couplingBipartiteGraph.edist (Sum.inr i.1) (Sum.inr c₀'.1) + 1) :=
              (SimpleGraph.edist_triangle.trans
                (add_le_add le_rfl SimpleGraph.edist_triangle)).trans
                (add_le_add hd_ji (add_le_add le_rfl hd_c0k))
            rcases hex : P.couplingBipartiteGraph.edist (Sum.inr i.1) (Sum.inr c₀'.1) with _ | n
            · exact le_top
            · rw [hex] at htri
              have hnat : (2 * ω + 1).toNat < 2 + (n + 1) :=
                Nat.cast_lt.mp (hd_jk.trans_le htri)
              exact Nat.cast_le.mpr (by dsimp only [d]; omega)
          have hdecay := Matrix.abs_inv_apply_le_opNorm_of_hasGraphBandwidth
            (P.pairwise_disjoint_projConstraintPartition k ω)
            (P.exists_mem_projConstraintPartition k ω) hunit hbw_raw hBk1 hd_ic
            (P.mem_projConstraintPartition_iff k ω (Sum.inr c₀'.1) c₀' |>.mpr rfl)
            (P.mem_projConstraintPartition_iff k ω (Sum.inr i.1) i |>.mpr rfl)
          rw [← hMax_eq, ← hMin_eq] at hdecay
          have he_le : ePaper ≤ Int.toNat ⌈((d : ℝ) - (BkRaw : ℝ)) / (2 * (BkRaw : ℝ))⌉ := by
            simpa only [ePaper, hBk_eq, d] using toNat_ceil_paper_le_decay hω1 hBk1
          exact hdecay.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq_nonneg hq_le_one he_le) (by positivity))
  calc
    (∑ j : ιCouplEq ⊕ ιCouplIneq,
        |P.localIterMatrixS k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c₀ j|)
      ≤ ∑ i : ↥(P.constraintBall k ω), ∑ j' : ↥(P.constraintBallCompl k ω),
          |Cω⁻¹ c₀' i| * |Coff i j'| := hrow_le
    _ ≤ ∑ i : ↥(P.constraintBall k ω), ∑ j' : ↥(P.constraintBallCompl k ω),
          M * |Coff i j'| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j' _ ↦ hterm_le i j'
    _ = M * P.offDiagRowAbsSum k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
        rw [P.offDiagRowAbsSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = P.localConvergenceRateFactor k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
        rw [P.localConvergenceRateFactor_def]
        dsimp only [M, σMax, σMin, Bk, BkRaw, q, ePaper, Coff]; ring

end LocalIterBound

private lemma syncCoordMatrixStep_iterate_col (ω : ℤ)
    (Y₀ : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ)
    (s : Sigma ιParam ⊕ ιCouplParam) (t : ℕ) :
    (fun c ↦ (P.syncCoordMatrixStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)^[t] Y₀ c s) =
      (P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
        (fun c ↦ P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c s))^[t] (fun c ↦ Y₀ c s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      P.syncCoordMatrixStep_col, ih]

/-- Under the regularity and optimality assumptions, `(P.couplingMatrix)⁻¹ *ᵥ qVec` is the unique
solution `yStar` of the linear coupling system `P.couplingMatrix *ᵥ yStar = qVec`. -/
theorem existsUnique_couplingMatrix_mulVec (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (qVec : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    ∃! yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ,
      P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar = qVec := by
  let C := P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hdet : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det C).mp (P.isUnit_couplingMatrix hC2 hkkt hlicq hsc hsosc)
  refine ⟨C⁻¹ *ᵥ qVec, ?_, fun y hy ↦ ?_⟩
  · change C *ᵥ (C⁻¹ *ᵥ qVec) = qVec
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, Matrix.one_mulVec]
  · calc
      y = (C⁻¹ * C) *ᵥ y := by rw [Matrix.nonsing_inv_mul C hdet, Matrix.one_mulVec]
      _ = C⁻¹ *ᵥ qVec := by rw [← Matrix.mulVec_mulVec, hy]

section GlobalConvergence
variable [Nonempty ιSub]

/-- Induced `ℓ∞` operator-norm bound for the stacked global iteration matrix
`P.stackedIterMatrixS ω` when `0 ≤ ω`. -/
theorem norm_linftyMulVecCLM_stackedIterMatrixS_le {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    ‖linftyMulVecCLM (P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖ ≤
      P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
  rw [P.norm_linftyMulVecCLM_stackedIterMatrixS_le_iff ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
    (P.convergenceRateFactor_nonneg ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)]
  exact fun k ↦ (P.norm_linftyMulVecCLM_localIterMatrixS_le hω hC2 hkkt hlicq hsc hsosc k).trans
    (P.localConvergenceRateFactor_le_convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k)

/-- Induced `ℓ∞` operator-norm bound for the aggregated synchronous-coordination error transition
matrix `P.aggregationMatrix * P.stackedIterMatrixS ω` when `0 ≤ ω`. -/
theorem norm_linftyMulVecCLM_aggregation_mul_stackedIterMatrixS_le {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    ‖linftyMulVecCLM
        (P.aggregationMatrix * P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖ ≤
      P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ :=
  calc
    ‖linftyMulVecCLM
        (P.aggregationMatrix * P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖
      ≤ ‖linftyMulVecCLM P.aggregationMatrix‖ *
          ‖linftyMulVecCLM (P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖ :=
        norm_linftyMulVecCLM_mul_le _ _
    _ ≤ 1 * P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ :=
        mul_le_mul P.norm_linftyMulVecCLM_aggregationMatrix_le_one
          (P.norm_linftyMulVecCLM_stackedIterMatrixS_le hω hC2 hkkt hlicq hsc hsosc)
          (norm_nonneg _) zero_le_one
    _ = P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := one_mul _

/-- Geometric `ℓ∞` error bound for `t` iterations of synchronous coordination `P.syncCoordStep ω`
against any solution `yStar` of `P.couplingMatrix *ᵥ yStar = qVec` when `0 ≤ ω`. -/
theorem syncCoordStep_convergence_rate {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    {qVec yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ}
    (hsol : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar = qVec)
    (y₀ : (ιCouplEq ⊕ ιCouplIneq) → ℝ) (t : ℕ) :
    ‖(P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀ - yStar‖ ≤
      (P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ t * ‖y₀ - yStar‖ := by
  have hfp : P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec yStar = yStar :=
    P.syncCoordStep_fixedPoint hω (exists_isInvolvedIn_of_hasGlobalLICQ hlicq)
      (fun k ↦ P.isUnit_projCouplingMatrix hC2 hkkt hlicq hsc hsosc k ω) hsol
  have hmat := P.norm_linftyMulVecCLM_aggregation_mul_stackedIterMatrixS_le hω hC2 hkkt hlicq
    hsc hsosc
  have hα_nn := P.convergenceRateFactor_nonneg ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    calc
      ‖P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec
          ((P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀) - yStar‖
        = ‖(P.aggregationMatrix * P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) *ᵥ
            ((P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀ - yStar)‖ := by
          conv_lhs => rw [← hfp]
          rw [P.syncCoordStep_sub_eq]
      _ ≤ ‖linftyMulVecCLM
            (P.aggregationMatrix * P.stackedIterMatrixS ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)‖ *
            ‖(P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀ - yStar‖ :=
          norm_mulVec_le_norm_linftyMulVecCLM _ _
      _ ≤ P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *
            ((P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ t * ‖y₀ - yStar‖) :=
          mul_le_mul hmat ih (norm_nonneg _) hα_nn
      _ = (P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ (t + 1) * ‖y₀ - yStar‖ := by
          rw [pow_succ']; ring

/-- Strong-convexity specialization of `SeparableCoupledNLP.syncCoordStep_convergence_rate` under
subproblem-wise positive-definite primal Lagrangian Hessian matrices. -/
theorem syncCoordStep_convergence_rate_of_posDef_hessian {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hpos : ∀ i : ιSub, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)) (globalPrimalProj i x₀)).PosDef)
    {qVec yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ}
    (hsol : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar = qVec)
    (y₀ : (ιCouplEq ⊕ ιCouplIneq) → ℝ) (t : ℕ) :
    ‖(P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀ - yStar‖ ≤
      (P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ t * ‖y₀ - yStar‖ :=
  P.syncCoordStep_convergence_rate hω hC2 hkkt hlicq hsc (P.hasLocalSOSC_of_posDef_hessian hpos)
    hsol y₀ t

/-- Column-wise `ℓ∞` geometric error bound for `t` iterations of the matrix synchronous
coordination update `P.syncCoordMatrixStep ω` against any matrix solution `YStar` of
`P.couplingMatrix * YStar = P.couplingRhs` when `0 ≤ ω`. -/
theorem syncCoordMatrixStep_convergence_rate {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    {YStar : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ}
    (hsol : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * YStar =
      P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (Y₀ : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ)
    (s : Sigma ιParam ⊕ ιCouplParam) (t : ℕ) :
    ‖(fun c ↦ (P.syncCoordMatrixStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)^[t] Y₀ c s) -
        (fun c ↦ YStar c s)‖ ≤
      (P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ t *
        ‖(fun c ↦ Y₀ c s) - (fun c ↦ YStar c s)‖ := by
  have hcol_sol : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ (fun c ↦ YStar c s) =
      fun c ↦ P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c s := by
    ext r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hsol r) s
  rw [P.syncCoordMatrixStep_iterate_col ω Y₀ s t]
  exact P.syncCoordStep_convergence_rate hω hC2 hkkt hlicq hsc hsosc hcol_sol (fun c ↦ Y₀ c s) t

/-- When `0 ≤ ω` and `P.convergenceRateFactor ω < 1`, the synchronous coordination iterates
`(P.syncCoordStep ω qVec)^[t] y₀` converge as `t → ∞` to the unique solution `yStar` of
`P.couplingMatrix *ᵥ yStar = qVec` from every initial vector `y₀`. -/
theorem tendsto_syncCoordStep_atTop {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hα : P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ < 1)
    {qVec yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ}
    (hsol : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar = qVec)
    (y₀ : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    Filter.Tendsto
      (fun t : ℕ ↦ (P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ qVec)^[t] y₀)
      Filter.atTop (𝓝 yStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hα_nn := P.convergenceRateFactor_nonneg ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  have hpow : Filter.Tendsto
      (fun t : ℕ ↦ (P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ^ t * ‖y₀ - yStar‖)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nn hα).mul_const ‖y₀ - yStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (P.syncCoordStep_convergence_rate hω hC2 hkkt hlicq hsc hsosc hsol y₀) hpow

/-- When `0 ≤ ω` and `P.convergenceRateFactor ω < 1`, the matrix synchronous coordination iterates
`(P.syncCoordMatrixStep ω)^[t] Y₀` converge as `t → ∞` to the exact coupling sensitivity Jacobian
`(P.couplingMatrix)⁻¹ * P.couplingRhs` from every initial matrix `Y₀`. -/
theorem tendsto_syncCoordMatrixStep_atTop {ω : ℤ} (hω : 0 ≤ ω)
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hα : P.convergenceRateFactor ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ < 1)
    (Y₀ : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ) :
    Filter.Tendsto
      (fun t : ℕ ↦ (P.syncCoordMatrixStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)^[t] Y₀)
      Filter.atTop
      (𝓝 ((P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)⁻¹ *
        P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)) := by
  let C := P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let q := P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let YStar := C⁻¹ * q
  have hdet : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det C).mp (P.isUnit_couplingMatrix hC2 hkkt hlicq hsc hsosc)
  have hCY : C * YStar = q := by
    dsimp only [YStar]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hdet, Matrix.one_mul]
  refine tendsto_pi_nhds.mpr fun c ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  have hcol_sol : C *ᵥ (fun r ↦ YStar r s) = fun r ↦ q r s := by
    ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hCY r) s
  have hcol_tend := P.tendsto_syncCoordStep_atTop hω hC2 hkkt hlicq hsc hsosc hα hcol_sol
    (fun r ↦ Y₀ r s)
  have heq : (fun t : ℕ ↦ (P.syncCoordMatrixStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)^[t] Y₀ c s) =
      fun t : ℕ ↦ (P.syncCoordStep ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ (fun r ↦ q r s))^[t]
        (fun r ↦ Y₀ r s) c :=
    funext fun t ↦ congr_fun (P.syncCoordMatrixStep_iterate_col ω Y₀ s t) c
  rw [heq]
  exact (tendsto_pi_nhds.mp hcol_tend) c

end GlobalConvergence

end NonsingularityAndConvergence

end SeparableCoupledNLP

end Papers.arxiv_2403_01260
