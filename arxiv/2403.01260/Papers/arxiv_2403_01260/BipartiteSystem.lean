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

public import Papers.arxiv_2403_01260.BlockDecomp
public import PaperLib.NumericalAnalysis.LinearAlgebra.GraphBandedInverse
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Bipartite Coupling Graph, Localized Projections, and Synchronous Coordination

Distributed bipartite-graph carriers, localized coupling projections, block-Jacobi iteration
operators, constraint-wise averaging, and convergence-rate parameters for `arXiv:2403.01260v1`
(*Decentralized Implicit Differentiation*) under standard Lean axioms:

1. **Induced `ℓ∞` matrix operator map (`linftyMulVecCLM`)**: diamond-free continuous linear
   realization `M.mulVecLin.toContinuousLinearMap` on `(n → ℝ) →L[ℝ] (m → ℝ)`, whose operator norm
   equals the maximum absolute row sum while coexisting cleanly with `Matrix.Norms.L2Operator`.
2. **Bipartite coupling graph and structural sparsity**: `IsInvolvedIn`, vanishing of local
   coupling Jacobians, dual-multiplier primal sensitivities, and local coupling rows/columns
   outside involved constraints, `couplingBipartiteGraph`, bipartiteness, and positive constraint
   degree under `HasGlobalLICQ`.
3. **Constraint balls, subproblem balls, and illustrative witness**: `constraintBall`,
   `constraintBallCompl`, `subproblemBall`, monotonicity and `ω = 0` specialization, and the
   four-subproblem, three-constraint bipartite graph witness `exists_fig1_constraintBall_witness`.
4. **Projection matrices and localized assembly**: `directConstraintProj`, `constraintBallProj`,
   `constraintComplProj`, `projCouplingMatrix`, `offDiagCouplingMatrix`, `projCouplingRhsVec`,
   `projCouplingRhs`, and localized summation restricted to `subproblemBall k ω`.
5. **Block-Jacobi operators, aggregation matrix, synchronous coordination, and rate factor**:
   `localIterMatrixS`, `localIterMatrixU`, `stackedIterMatrixS`, `stackedIterMatrixU`,
   `involvedCount`, `aggregationMatrix` with unit `ℓ∞` operator norm, `syncCoordStep`,
   `syncCoordMatrixStep`, fixed-point consistency, and `convergenceRateFactor`.

## Main declarations

- `Papers.«arxiv-2403.01260».linftyMulVecCLM`,
  `Papers.«arxiv-2403.01260».norm_linftyMulVecCLM_eq_sup_sum`,
  `Papers.«arxiv-2403.01260».norm_linftyMulVecCLM_le_iff`,
  `Papers.«arxiv-2403.01260».norm_linftyMulVecCLM_mul_le`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.IsInvolvedIn`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingBipartiteGraph`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isBipartiteWith_couplingBipartiteGraph`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.exists_isInvolvedIn_of_hasGlobalLICQ`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.constraintBall`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.subproblemBall`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.exists_fig1_constraintBall_witness`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.projCouplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.offDiagCouplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.projCouplingRhs`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.projCouplingMatrix_eq_sum_subproblemBall`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.offDiagCouplingMatrix_eq_sum_subproblemBall`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.projCouplingRhs_eq_sum_subproblemBall`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localIterMatrixS`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localIterMatrixU`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.aggregationMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.norm_linftyMulVecCLM_aggregationMatrix_eq_one`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.syncCoordStep`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.syncCoordStep_fixedPoint`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.syncCoordMatrixStep_fixedPoint`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localConvergenceRateFactor`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.convergenceRateFactor`.

## Source correspondence

- `body/3b.Distributedv2.tex`:
  - Section III-A (`\label{sec:distributed}`), bipartite coupling graph, constraint balls, Fig. 1
    (`\label{fig:graph_illustration}`), projections, Eq. (7) (`\label{eq:projections}`), and
    Footnote 2: `IsInvolvedIn`, `couplingBipartiteGraph`, `constraintBall`, `constraintBallCompl`,
    `subproblemBall`, `exists_fig1_constraintBall_witness`, `directConstraintProj`,
    `constraintBallProj`, `constraintComplProj`, `projCouplingMatrix`, `offDiagCouplingMatrix`,
    `projCouplingRhs`, `projCouplingMatrix_eq_sum_subproblemBall`,
    `offDiagCouplingMatrix_eq_sum_subproblemBall`, `projCouplingRhs_eq_sum_subproblemBall`.
  - Section III-A, Eqs. (8)–(11) (`\label{eq:iteration}`, `\label{eq:Sk_def}`,
    `\label{eq:Uk_def}`, `\label{eq:sync_coord}`): `localIterMatrixS`, `localIterMatrixU`,
    `stackedIterMatrixS`, `stackedIterMatrixU`, `syncCoordStep`, `syncCoordMatrixStep`,
    `syncCoordStep_fixedPoint`, `syncCoordMatrixStep_fixedPoint`.
  - Section III-B, Eq. (13) (`\label{eq:alpha}`): `offDiagRowAbsSum`, `projMaxSingularValue`,
    `projMinSingularValue`, `projConstraintPartition`, `projBandwidth`,
    `localConvergenceRateFactor`, `convergenceRateFactor`.
- `Appendices/Proof.tex`:
  - Appendix A-C (`\label{app:Gamma}`): `involvedCount`, `aggregationMatrix`,
    `aggregationMatrix_row_sum_eq_one`, `norm_linftyMulVecCLM_aggregationMatrix_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Function Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace NNReal Matrix.Norms.L2Operator

/-! ### 0. Induced `ℓ∞` Matrix Operator Continuous Linear Map -/

section LinftyOperator

/-- Continuous linear map `(n → ℝ) →L[ℝ] (m → ℝ)` induced by matrix-vector multiplication, whose
operator norm between sup-normed Pi spaces equals the maximum absolute row sum without introducing
a competing `Norm (Matrix m n ℝ)` instance. -/
noncomputable def linftyMulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

@[simp, grind =] theorem linftyMulVecCLM_apply {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) : linftyMulVecCLM M v = M *ᵥ v := rfl

theorem norm_linftyMulVecCLM_eq_sup_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖linftyMulVecCLM M‖ = ↑((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖M i j‖₊) := by
  have h1 : @norm (Matrix m n ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm M =
      ‖linftyMulVecCLM M‖ := Matrix.linfty_opNorm_eq_opNorm M
  exact h1.symm.trans (Matrix.linfty_opNorm_def M)

theorem norm_linftyMulVecCLM_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ‖linftyMulVecCLM M‖ ≤ C ↔ ∀ i : m, (∑ j : n, |M i j|) ≤ C := by
  rw [norm_linftyMulVecCLM_eq_sup_sum M]
  lift C to ℝ≥0 using hC
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hi
  · rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h i

theorem linftyMulVecCLM_comp {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (linftyMulVecCLM A).comp (linftyMulVecCLM B) = linftyMulVecCLM (A * B) := by
  ext v i; simp [Matrix.mulVec_mulVec]

theorem norm_linftyMulVecCLM_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖linftyMulVecCLM (A * B)‖ ≤ ‖linftyMulVecCLM A‖ * ‖linftyMulVecCLM B‖ := by
  rw [← linftyMulVecCLM_comp]; exact ContinuousLinearMap.opNorm_comp_le _ _

theorem norm_mulVec_le_norm_linftyMulVecCLM {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ ‖linftyMulVecCLM M‖ * ‖v‖ :=
  (linftyMulVecCLM M).le_opNorm v

end LinftyOperator

namespace SeparableCoupledNLP

/-! ### 1. Bipartite Coupling Graph and Structural Sparsity -/

section CouplingGraph
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Subproblem `k` is directly involved in coupling constraint `c` when its separable summand for
`c` is not identically zero across `(x_k, θ_c)`. -/
def IsInvolvedIn
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (c : ιCouplEq ⊕ ιCouplIneq) : Prop :=
  match c with
  | Sum.inl jc => ∃ xi θc, P.couplEqTerm k jc xi θc ≠ 0
  | Sum.inr rc => ∃ xi θc, P.couplIneqTerm k rc xi θc ≠ 0

@[simp, grind =] theorem isInvolvedIn_inl
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (jc : ιCouplEq) :
    P.IsInvolvedIn k (Sum.inl jc) ↔ ∃ xi θc, P.couplEqTerm k jc xi θc ≠ 0 := Iff.rfl

@[simp, grind =] theorem isInvolvedIn_inr
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (rc : ιCouplIneq) :
    P.IsInvolvedIn k (Sum.inr rc) ↔ ∃ xi θc, P.couplIneqTerm k rc xi θc ≠ 0 := Iff.rfl

theorem couplEqTerm_eq_zero_of_not_isInvolvedIn
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {jc : ιCouplEq} (h : ¬ P.IsInvolvedIn k (Sum.inl jc))
    (xi : EuclideanSpace ℝ (ιVar k)) (θc : EuclideanSpace ℝ ιCouplParam) :
    P.couplEqTerm k jc xi θc = 0 := by
  by_contra hne; exact h ⟨xi, θc, hne⟩

theorem couplIneqTerm_eq_zero_of_not_isInvolvedIn
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {rc : ιCouplIneq} (h : ¬ P.IsInvolvedIn k (Sum.inr rc))
    (xi : EuclideanSpace ℝ (ιVar k)) (θc : EuclideanSpace ℝ ιCouplParam) :
    P.couplIneqTerm k rc xi θc = 0 := by
  by_contra hne; exact h ⟨xi, θc, hne⟩

theorem couplEqJacX_eq_zero_of_not_isInvolvedIn [∀ i, DecidableEq (ιVar i)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {jc : ιCouplEq} (h : ¬ P.IsInvolvedIn k (Sum.inl jc))
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (v : ιVar k) : P.couplEqJacX k x θ jc v = 0 := by
  rw [couplEqJacX_apply]
  have hfun : (fun yi ↦ P.couplEqTerm k jc yi (couplParamProj θ)) = fun _ ↦ (0 : ℝ) :=
    funext fun yi ↦ couplEqTerm_eq_zero_of_not_isInvolvedIn h yi (couplParamProj θ)
  rw [hfun]; simp

theorem couplIneqJacX_eq_zero_of_not_isInvolvedIn [∀ i, DecidableEq (ιVar i)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {rc : ιCouplIneq} (h : ¬ P.IsInvolvedIn k (Sum.inr rc))
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (v : ιVar k) : P.couplIneqJacX k x θ rc v = 0 := by
  rw [couplIneqJacX_apply]
  have hfun : (fun yi ↦ P.couplIneqTerm k rc yi (couplParamProj θ)) = fun _ ↦ (0 : ℝ) :=
    funext fun yi ↦ couplIneqTerm_eq_zero_of_not_isInvolvedIn h yi (couplParamProj θ)
  rw [hfun]; simp

theorem couplEqJacParam_eq_zero_of_not_isInvolvedIn [DecidableEq ιSub]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {jc : ιCouplEq} (h : ¬ P.IsInvolvedIn k (Sum.inl jc))
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (s : Sigma ιParam ⊕ ιCouplParam) : P.couplEqJacParam k x θ jc s = 0 := by
  rw [couplEqJacParam_apply]
  have hfun : (fun θ' : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) ↦
      P.couplEqTerm k jc (globalPrimalProj k x) (couplParamProj θ')) = fun _ ↦ (0 : ℝ) :=
    funext fun θ' ↦ couplEqTerm_eq_zero_of_not_isInvolvedIn h (globalPrimalProj k x)
      (couplParamProj θ')
  rw [hfun]; simp

theorem couplIneqJacParam_eq_zero_of_not_isInvolvedIn [DecidableEq ιSub]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {rc : ιCouplIneq} (h : ¬ P.IsInvolvedIn k (Sum.inr rc))
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (s : Sigma ιParam ⊕ ιCouplParam) : P.couplIneqJacParam k x θ rc s = 0 := by
  rw [couplIneqJacParam_apply]
  have hfun : (fun θ' : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) ↦
      P.couplIneqTerm k rc (globalPrimalProj k x) (couplParamProj θ')) = fun _ ↦ (0 : ℝ) :=
    funext fun θ' ↦ couplIneqTerm_eq_zero_of_not_isInvolvedIn h (globalPrimalProj k x)
      (couplParamProj θ')
  rw [hfun]; simp

theorem couplingGradMatrix_eq_zero_of_not_isInvolvedIn [∀ i, DecidableEq (ιVar i)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {c : ιCouplEq ⊕ ιCouplIneq} (h : ¬ P.IsInvolvedIn k c)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (v : ιVar k) : P.couplingGradMatrix x θ c ⟨k, v⟩ = 0 := by
  rcases c with jc | rc
  · exact couplEqJacX_eq_zero_of_not_isInvolvedIn h x θ v
  · exact couplIneqJacX_eq_zero_of_not_isInvolvedIn h x θ v

section SparsityBlocks
variable [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

/-- Row `c` of `P.localCouplingMatrix k` vanishes whenever `¬ P.IsInvolvedIn k c`. -/
theorem localCouplingMatrix_row_eq_zero_of_not_isInvolvedIn
    {k : ιSub} {c : ιCouplEq ⊕ ιCouplIneq} (h : ¬ P.IsInvolvedIn k c)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (c' : ιCouplEq ⊕ ιCouplIneq) :
    P.localCouplingMatrix k x θ νLoc lamLoc ν lam c c' = 0 := by
  rw [localCouplingMatrix_def]
  rcases c with jc | rc <;> rcases c' with jc' | rc'
  · rw [Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
    simp only [couplEqJacX_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      neg_zero]
  · rw [Matrix.neg_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply]
    simp only [couplEqJacX_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      neg_zero]
  · rw [Matrix.neg_apply, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [couplIneqJacX_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      mul_zero, neg_zero]
  · rw [Matrix.neg_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_apply]
    simp only [couplIneqJacX_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      mul_zero, zero_add, Matrix.diagonal_apply]
    by_cases hrc : rc = rc'
    · subst hrc; simp [couplIneqTerm_eq_zero_of_not_isInvolvedIn h]
    · simp [hrc]

section WithC2ParamFintype
variable [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]

/-- Under `HasProblemC2Regularity`, the equality-multiplier primal sensitivity column
`∂_{ν_jc} x_k*` vanishes whenever subproblem `k` is not directly involved in `Sum.inl jc`. -/
theorem localPrimalJacNu_eq_zero_of_not_isInvolvedIn (hC2 : P.HasProblemC2Regularity x θ)
    {k : ιSub} {jc : ιCouplEq} (h : ¬ P.IsInvolvedIn k (Sum.inl jc))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (v : ιVar k) :
    P.localPrimalJacNu k x θ νLoc lamLoc ν lam v jc = 0 := by
  rw [P.localPrimalJacNu_eq hC2 k νLoc lamLoc ν lam, Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, couplEqJacX_eq_zero_of_not_isInvolvedIn h x θ, mul_zero,
    Finset.sum_const_zero, neg_zero]

/-- Under `HasProblemC2Regularity`, the inequality-multiplier primal sensitivity column
`∂_{λ_rc} x_k*` vanishes whenever subproblem `k` is not directly involved in `Sum.inr rc`. -/
theorem localPrimalJacLam_eq_zero_of_not_isInvolvedIn (hC2 : P.HasProblemC2Regularity x θ)
    {k : ιSub} {rc : ιCouplIneq} (h : ¬ P.IsInvolvedIn k (Sum.inr rc))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (v : ιVar k) :
    P.localPrimalJacLam k x θ νLoc lamLoc ν lam v rc = 0 := by
  rw [P.localPrimalJacLam_eq hC2 k νLoc lamLoc ν lam, Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, couplIneqJacX_eq_zero_of_not_isInvolvedIn h x θ, mul_zero,
    Finset.sum_const_zero, neg_zero]

/-- Under `HasProblemC2Regularity`, column `c'` of `P.localCouplingMatrix k` vanishes whenever
`¬ P.IsInvolvedIn k c'`. -/
theorem localCouplingMatrix_col_eq_zero_of_not_isInvolvedIn (hC2 : P.HasProblemC2Regularity x θ)
    {k : ιSub} {c' : ιCouplEq ⊕ ιCouplIneq} (h : ¬ P.IsInvolvedIn k c')
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (c : ιCouplEq ⊕ ιCouplIneq) :
    P.localCouplingMatrix k x θ νLoc lamLoc ν lam c c' = 0 := by
  rw [localCouplingMatrix_def]
  rcases c with jc | rc <;> rcases c' with jc' | rc'
  · simp [Matrix.mul_apply, localPrimalJacNu_eq_zero_of_not_isInvolvedIn hC2 h]
  · simp [Matrix.mul_apply, localPrimalJacLam_eq_zero_of_not_isInvolvedIn hC2 h]
  · simp [Matrix.mul_apply, localPrimalJacNu_eq_zero_of_not_isInvolvedIn hC2 h]
  · simp only [Matrix.neg_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
      localPrimalJacLam_eq_zero_of_not_isInvolvedIn hC2 h, mul_zero, Finset.sum_const_zero,
      zero_add, Matrix.diagonal_apply]
    by_cases hrc : rc = rc'
    · subst hrc; simp [couplIneqTerm_eq_zero_of_not_isInvolvedIn h]
    · simp [hrc]

/-- Row `c` of `P.localCouplingRhs k` vanishes whenever `¬ P.IsInvolvedIn k c`. -/
theorem localCouplingRhs_row_eq_zero_of_not_isInvolvedIn [DecidableEq ιSub]
    {k : ιSub} {c : ιCouplEq ⊕ ιCouplIneq} (h : ¬ P.IsInvolvedIn k c)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.localCouplingRhs k x θ νLoc lamLoc ν lam c s = 0 := by
  rcases c with jc | rc
  · rw [localCouplingRhs_inl, Matrix.add_apply, Matrix.mul_apply]
    simp only [couplEqJacX_eq_zero_of_not_isInvolvedIn h x θ,
      couplEqJacParam_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      add_zero]
  · rw [localCouplingRhs_inr, Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_apply]
    simp only [couplIneqJacX_eq_zero_of_not_isInvolvedIn h x θ,
      couplIneqJacParam_eq_zero_of_not_isInvolvedIn h x θ, zero_mul, Finset.sum_const_zero,
      add_zero, mul_zero]

end WithC2ParamFintype
end SparsityBlocks

/-- Undirected bipartite graph on subproblem nodes `ιSub` and coupling constraint nodes
`ιCouplEq ⊕ ιCouplIneq`, joining `Sum.inl k` and `Sum.inr c` iff `P.IsInvolvedIn k c`. -/
def couplingBipartiteGraph
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    SimpleGraph (ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) where
  Adj u v := match u, v with
    | Sum.inl k, Sum.inr c => P.IsInvolvedIn k c
    | Sum.inr c, Sum.inl k => P.IsInvolvedIn k c
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun v h ↦ by cases v <;> exact h⟩

@[simp, grind =] theorem couplingBipartiteGraph_adj_inl_inr
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (c : ιCouplEq ⊕ ιCouplIneq) :
    P.couplingBipartiteGraph.Adj (Sum.inl k) (Sum.inr c) ↔ P.IsInvolvedIn k c := Iff.rfl

@[simp, grind =] theorem couplingBipartiteGraph_adj_inr_inl
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) (k : ιSub) :
    P.couplingBipartiteGraph.Adj (Sum.inr c) (Sum.inl k) ↔ P.IsInvolvedIn k c := Iff.rfl

@[simp] theorem couplingBipartiteGraph_not_adj_inl_inl
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k₁ k₂ : ιSub) : ¬ P.couplingBipartiteGraph.Adj (Sum.inl k₁) (Sum.inl k₂) := id

@[simp] theorem couplingBipartiteGraph_not_adj_inr_inr
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c₁ c₂ : ιCouplEq ⊕ ιCouplIneq) :
    ¬ P.couplingBipartiteGraph.Adj (Sum.inr c₁) (Sum.inr c₂) := id

/-- `P.couplingBipartiteGraph` is bipartite between subproblem nodes `Set.range Sum.inl` and
coupling constraint nodes `Set.range Sum.inr`. -/
theorem isBipartiteWith_couplingBipartiteGraph
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    P.couplingBipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hk⟩ ⟨_, hc⟩ ↦ Sum.inl_ne_inr (hk.trans hc.symm)
  mem_of_adj v w hadj := by
    cases v <;> cases w
    · cases hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · cases hadj

/-- Finite set of subproblems directly involved in coupling constraint `c`. -/
noncomputable def involvedSubproblems [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) : Finset ιSub :=
  {k : ιSub | P.IsInvolvedIn k c}.toFinite.toFinset

@[simp, grind =] theorem mem_involvedSubproblems_iff [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {c : ιCouplEq ⊕ ιCouplIneq} {k : ιSub} :
    k ∈ P.involvedSubproblems c ↔ P.IsInvolvedIn k c := by
  simp [involvedSubproblems]

/-- Under `HasGlobalLICQ`, every coupling constraint involves at least one subproblem: an
identically zero coupling equality constraint or identically zero (hence active) coupling
inequality constraint would have zero primal Fréchet derivative, violating linear independence. -/
theorem exists_isInvolvedIn_of_hasGlobalLICQ [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (c : ιCouplEq ⊕ ιCouplIneq) :
    ∃ k : ιSub, P.IsInvolvedIn k c := by
  rw [hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff] at hlicq
  by_contra! hnot
  rcases c with jc | rc
  · have hzero : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr jc) y θ₀) = fun _ ↦ (0 : ℝ) := by
      ext y; rw [toGlobalNLP_eqCon_inr]
      exact Finset.sum_eq_zero fun k _ ↦
        couplEqTerm_eq_zero_of_not_isInvolvedIn (hnot k) (globalPrimalProj k y)
          (couplParamProj θ₀)
    have hfd : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr jc) y θ₀) x₀ = 0 := by
      rw [hzero]; exact fderiv_const_apply 0
    have hne := hlicq.ne_zero (Sum.inl (Sum.inr jc))
    simp only [Sum.elim_inl] at hne
    exact hne hfd
  · have hzero : (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inr rc) y θ₀) = fun _ ↦ (0 : ℝ) := by
      ext y; rw [toGlobalNLP_ineqCon_inr]
      exact Finset.sum_eq_zero fun k _ ↦
        couplIneqTerm_eq_zero_of_not_isInvolvedIn (hnot k) (globalPrimalProj k y)
          (couplParamProj θ₀)
    have hact : Sum.inr rc ∈ P.toGlobalNLP.activeSet x₀ θ₀ := by
      rw [ParametricNLP.mem_activeSet_iff]; exact congr_fun hzero x₀
    have hfd : fderiv ℝ (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inr rc) y θ₀) x₀ = 0 := by
      rw [hzero]; exact fderiv_const_apply 0
    have hne := hlicq.ne_zero (Sum.inr (⟨Sum.inr rc, hact⟩ : P.toGlobalNLP.activeSet x₀ θ₀))
    simp only [Sum.elim_inr] at hne
    exact hne hfd

theorem card_involvedSubproblems_pos_of_hasGlobalLICQ [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (c : ιCouplEq ⊕ ιCouplIneq) :
    0 < (P.involvedSubproblems c).card := by
  obtain ⟨k, hk⟩ := exists_isInvolvedIn_of_hasGlobalLICQ hlicq c
  exact Finset.card_pos.mpr ⟨k, (P.mem_involvedSubproblems_iff).mpr hk⟩

end CouplingGraph

/-! ### 2. Constraint Balls, Subproblem Balls, and Fig. 1 Witness -/

section Balls
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Neighborhood `V_k^ω` of coupling constraints within bipartite graph distance `2 * ω + 1` of
subproblem `k` (`∅` when `ω < 0`). -/
noncomputable def constraintBall [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) : Finset (ιCouplEq ⊕ ιCouplIneq) :=
  {c : ιCouplEq ⊕ ιCouplIneq |
    0 ≤ 2 * ω + 1 ∧
      P.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) ≤
        ((2 * ω + 1).toNat : ℕ∞)}.toFinite.toFinset

/-- Complement `V_c \ V_k^ω` of coupling constraints strictly beyond bipartite graph distance
`2 * ω + 1` from subproblem `k`. -/
noncomputable def constraintBallCompl [Fintype ιCouplEq] [DecidableEq ιCouplEq]
    [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) : Finset (ιCouplEq ⊕ ιCouplIneq) :=
  Finset.univ \ P.constraintBall k ω

@[simp, grind =] theorem mem_constraintBall_iff [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {k : ιSub} {ω : ℤ} {c : ιCouplEq ⊕ ιCouplIneq} :
    c ∈ P.constraintBall k ω ↔
      0 ≤ 2 * ω + 1 ∧
        P.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) ≤ ((2 * ω + 1).toNat : ℕ∞) := by
  simp [constraintBall]

@[simp, grind =] theorem mem_constraintBallCompl_iff [Fintype ιCouplEq] [DecidableEq ιCouplEq]
    [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {k : ιSub} {ω : ℤ} {c : ιCouplEq ⊕ ιCouplIneq} :
    c ∈ P.constraintBallCompl k ω ↔ c ∉ P.constraintBall k ω := by
  simp [constraintBallCompl]

@[simp high, grind =] theorem mem_constraintBall_zero_iff [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {k : ιSub} {c : ιCouplEq ⊕ ιCouplIneq} :
    c ∈ P.constraintBall k 0 ↔ P.IsInvolvedIn k c := by
  rw [mem_constraintBall_iff]
  have hne0 : P.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) ≠ 0 := by
    rw [ne_eq, SimpleGraph.edist_eq_zero_iff]; exact Sum.inr_ne_inl
  constructor
  · rintro ⟨_, hle⟩
    change P.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) ≤ 1 at hle
    have heq1 : P.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) = 1 :=
      le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)
    exact (P.couplingBipartiteGraph_adj_inr_inl c k).mp (SimpleGraph.edist_eq_one_iff_adj.mp heq1)
  · intro hinv
    have hadj : P.couplingBipartiteGraph.Adj (Sum.inr c) (Sum.inl k) := hinv
    refine ⟨by omega, ?_⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; decide

theorem constraintBall_mono [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {ω₁ ω₂ : ℤ} (hω : ω₁ ≤ ω₂) :
    P.constraintBall k ω₁ ⊆ P.constraintBall k ω₂ := by
  intro c hc; rw [mem_constraintBall_iff] at hc ⊢
  exact ⟨by omega, hc.2.trans (Nat.cast_le.mpr (Int.toNat_le_toNat (by omega)))⟩

theorem constraintBall_eq_empty_of_neg [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) {ω : ℤ} (hω : ω < 0) :
    P.constraintBall k ω = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc; rw [mem_constraintBall_iff] at hc; omega

/-- Neighborhood `P_k^ω` of subproblems directly involved in at least one constraint in
`P.constraintBall k ω`. -/
noncomputable def subproblemBall [Fintype ιSub] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) : Finset ιSub :=
  {i : ιSub | ∃ c ∈ P.constraintBall k ω, P.IsInvolvedIn i c}.toFinite.toFinset

@[simp, grind =] theorem mem_subproblemBall_iff [Fintype ιSub] [Fintype ιCouplEq]
    [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {k : ιSub} {ω : ℤ} {i : ιSub} :
    i ∈ P.subproblemBall k ω ↔ ∃ c ∈ P.constraintBall k ω, P.IsInvolvedIn i c := by
  simp [subproblemBall]

/-- Concrete four-subproblem, three-constraint `SeparableCoupledNLP` witness realizing the
illustrative bipartite coupling topology where subproblem `0` participates only in constraint `0`,
subproblem `1` participates in all three constraints `0, 1, 2`, and the one-hop expansion
`constraintBall 0 1` reaches all constraints (`constraintBall 0 1 = Finset.univ =
constraintBall 1 0`). -/
theorem exists_fig1_constraintBall_witness :
    ∃ P : SeparableCoupledNLP (Fin 4) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 3) (Fin 0),
      P.constraintBall 0 0 = {Sum.inl 0} ∧
      P.constraintBall 1 0 = Finset.univ ∧
      P.constraintBall 0 1 = Finset.univ ∧
      P.constraintBall 0 1 = P.constraintBall 1 0 := by
  let P : SeparableCoupledNLP (Fin 4) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
      (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 3) (Fin 0) :=
    { localObj := fun _ xi θi ↦ (1 / 2 : ℝ) * (xi.ofLp 0 - θi.ofLp 0) ^ 2
      localEqCon := fun _ j _ _ ↦ Fin.elim0 j
      localIneqCon := fun _ r _ _ ↦ Fin.elim0 r
      couplEqTerm := fun k jc xi _ ↦
        if (k = 0 ∧ jc = 0) ∨ k = 1 ∨ (k = 2 ∧ jc = 1) ∨ (k = 3 ∧ jc = 2)
        then xi.ofLp 0 else 0
      couplIneqTerm := fun _ rc _ _ ↦ Fin.elim0 rc }
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : e1.ofLp 0 = 1 := by simp [e1]
  have h00 : P.IsInvolvedIn 0 (Sum.inl 0) := ⟨e1, 0, by simp [P, he1]⟩
  have h1all : ∀ jc : Fin 3, P.IsInvolvedIn 1 (Sum.inl jc) := fun jc ↦ ⟨e1, 0, by simp [P, he1]⟩
  have hb00 : P.constraintBall 0 0 = {Sum.inl 0} := by
    ext (jc | rc)
    · rw [mem_constraintBall_zero_iff, Finset.mem_singleton, Sum.inl.injEq]
      fin_cases jc <;> [simpa using h00; simp [P]; simp [P]]
    · exact Fin.elim0 rc
  have hb10 : P.constraintBall 1 0 = Finset.univ := by
    ext (jc | rc)
    · rw [mem_constraintBall_zero_iff]; simpa using h1all jc
    · exact Fin.elim0 rc
  have hb01 : P.constraintBall 0 1 = Finset.univ := by
    ext (jc | rc)
    · simp only [Finset.mem_univ, iff_true, mem_constraintBall_iff]
      refine ⟨by omega, ?_⟩
      have hd1 : P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl jc)) (Sum.inl 1) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (h1all jc)
      have hd2 : P.couplingBipartiteGraph.edist (Sum.inl 1) (Sum.inr (Sum.inl 0)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (h1all 0)
      have hd3 : P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl 0)) (Sum.inl 0) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr h00
      calc
        P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl jc)) (Sum.inl 0)
          ≤ P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl jc)) (Sum.inl 1) +
              (P.couplingBipartiteGraph.edist (Sum.inl 1) (Sum.inr (Sum.inl 0)) +
                P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl 0)) (Sum.inl 0)) :=
            SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)
        _ = 3 := by rw [hd1, hd2, hd3]; rfl
    · exact Fin.elim0 rc
  exact ⟨P, hb00, hb10, hb01, hb01.trans hb10.symm⟩

end Balls

/-! ### 3. Projection Operators, Restricted Coupling System, and Localized Assembly -/

section Projections
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

private lemma finsetSelection_transpose_mul_apply {α β : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (A : Matrix α β ℝ) (a : ↥s) (b : β) :
    ((Matrix.of fun x (y : ↥s) ↦ if x = y.1 then (1 : ℝ) else 0)ᵀ * A) a b = A a.1 b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.1]; · simp
  · intro x _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ a.1) hm

private lemma mul_finsetSelection_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (s : Finset β) (a : α) (b : ↥s) :
    (A * Matrix.of fun x (y : ↥s) ↦ if x = y.1 then (1 : ℝ) else 0) a b = A a b.1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.1]; · simp
  · intro y _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ b.1) hm

section SelectionMatrices
variable [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)

/-- Column-selection projection matrix `T_k` onto `P.constraintBall k 0`. -/
noncomputable def directConstraintProj (k : ιSub) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) ↥(P.constraintBall k 0) ℝ :=
  Matrix.of fun c c' ↦ if c = c'.1 then 1 else 0
@[simp, grind =] theorem directConstraintProj_apply (k : ιSub) (c : ιCouplEq ⊕ ιCouplIneq)
    (c' : ↥(P.constraintBall k 0)) :
    P.directConstraintProj k c c' = if c = c'.1 then 1 else 0 := rfl

/-- Column-selection projection matrix `T_k^ω` onto `P.constraintBall k ω`. -/
noncomputable def constraintBallProj (k : ιSub) (ω : ℤ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) ↥(P.constraintBall k ω) ℝ :=
  Matrix.of fun c c' ↦ if c = c'.1 then 1 else 0
@[simp, grind =] theorem constraintBallProj_apply (k : ιSub) (ω : ℤ) (c : ιCouplEq ⊕ ιCouplIneq)
    (c' : ↥(P.constraintBall k ω)) :
    P.constraintBallProj k ω c c' = if c = c'.1 then 1 else 0 := rfl

theorem directConstraintProj_eq_constraintBallProj_zero (k : ιSub) :
    P.directConstraintProj k = P.constraintBallProj k 0 := rfl

/-- Column-selection projection matrix `T_{-k}^ω` onto `P.constraintBallCompl k ω`. -/
noncomputable def constraintComplProj (k : ιSub) (ω : ℤ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) ↥(P.constraintBallCompl k ω) ℝ :=
  Matrix.of fun c c' ↦ if c = c'.1 then 1 else 0
@[simp, grind =] theorem constraintComplProj_apply (k : ιSub) (ω : ℤ) (c : ιCouplEq ⊕ ιCouplIneq)
    (c' : ↥(P.constraintBallCompl k ω)) :
    P.constraintComplProj k ω c c' = if c = c'.1 then 1 else 0 := rfl

/-- Projected right-hand side vector `q_k^ω = (T_k^ω)ᵀ q` on `P.constraintBall k ω`. -/
noncomputable def projCouplingRhsVec (k : ιSub) (ω : ℤ) (qVec : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    ↥(P.constraintBall k ω) → ℝ :=
  (P.constraintBallProj k ω)ᵀ *ᵥ qVec
theorem projCouplingRhsVec_def (k : ιSub) (ω : ℤ) (qVec : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    P.projCouplingRhsVec k ω qVec = (P.constraintBallProj k ω)ᵀ *ᵥ qVec := rfl
@[simp, grind =] theorem projCouplingRhsVec_apply (k : ιSub) (ω : ℤ)
    (qVec : (ιCouplEq ⊕ ιCouplIneq) → ℝ) (c : ↥(P.constraintBall k ω)) :
    P.projCouplingRhsVec k ω qVec c = qVec c.1 := by
  simp only [projCouplingRhsVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    constraintBallProj_apply]
  rw [Finset.sum_eq_single c.1]; · simp
  · intro x _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ c.1) hm

theorem constraintBallProj_mul_transpose_add_compl (k : ιSub) (ω : ℤ) :
    P.constraintBallProj k ω * (P.constraintBallProj k ω)ᵀ +
      P.constraintComplProj k ω * (P.constraintComplProj k ω)ᵀ = 1 := by
  ext c₁ c₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, constraintBallProj_apply,
    constraintComplProj_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    by_cases hm : c₁ ∈ P.constraintBall k ω
    · have h1 : (∑ x : ↥(P.constraintBall k ω),
          (if c₁ = x.1 then (1 : ℝ) else 0) * (if c₁ = x.1 then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨c₁, hm⟩]; · simp
        · intro x _ hne; simp [show c₁ ≠ x.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2 : (∑ x : ↥(P.constraintBallCompl k ω),
          (if c₁ = x.1 then (1 : ℝ) else 0) * (if c₁ = x.1 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          simp [show c₁ ≠ x.1 from fun heq ↦ ((P.mem_constraintBallCompl_iff).mp x.2) (heq ▸ hm)]
      rw [h1, h2]; simp
    · have hmc : c₁ ∈ P.constraintBallCompl k ω := (P.mem_constraintBallCompl_iff).mpr hm
      have h1 : (∑ x : ↥(P.constraintBall k ω),
          (if c₁ = x.1 then (1 : ℝ) else 0) * (if c₁ = x.1 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [show c₁ ≠ x.1 from fun heq ↦ hm (heq ▸ x.2)]
      have h2 : (∑ x : ↥(P.constraintBallCompl k ω),
          (if c₁ = x.1 then (1 : ℝ) else 0) * (if c₁ = x.1 then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨c₁, hmc⟩]; · simp
        · intro x _ hne; simp [show c₁ ≠ x.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2]; simp
  · have hzero : ∀ (s : Finset (ιCouplEq ⊕ ιCouplIneq)),
        (∑ x : ↥s, (if c₁ = x.1 then (1 : ℝ) else 0) * (if c₂ = x.1 then 1 else 0)) = 0 :=
      fun s ↦ Finset.sum_eq_zero fun x _ ↦ by
        by_cases h1x : c₁ = x.1
        · simp [h1x, show c₂ ≠ x.1 from fun h2 ↦ hc (h1x.trans h2.symm)]
        · simp [h1x]
    rw [hzero, hzero]; simp [hc]

private lemma directConstraintProj_transpose_mul_constraintBallProj_apply
    {k : ιSub} {ω : ℤ} (c₀ : ↥(P.constraintBall k 0)) (i : ↥(P.constraintBall k ω)) :
    ((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω) c₀ i =
      if c₀.1 = i.1 then 1 else 0 := by
  dsimp only [directConstraintProj, constraintBallProj]
  rw [finsetSelection_transpose_mul_apply]; rfl

private lemma directConstraintProj_transpose_mul_constraintBallProj_mul_transpose
    {k : ιSub} {ω : ℤ} (hω : 0 ≤ ω) :
    (P.directConstraintProj k)ᵀ * P.constraintBallProj k ω * (P.constraintBallProj k ω)ᵀ =
      (P.directConstraintProj k)ᵀ := by
  ext c₀ c
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c₀.1, P.constraintBall_mono hω c₀.2⟩]
  · rw [directConstraintProj_transpose_mul_constraintBallProj_apply]
    simp [Matrix.transpose_apply, constraintBallProj_apply, directConstraintProj_apply]
  · intro i _ hne
    rw [directConstraintProj_transpose_mul_constraintBallProj_apply]
    have hval : c₀.1 ≠ i.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    simp [hval]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end SelectionMatrices

section ProjectedCouplingSystem
variable [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

section Matrices
variable
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (k : ιSub) (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Principal restricted coupling matrix `∂C_k^ω = (T_k^ω)ᵀ ∂C T_k^ω` on
`P.constraintBall k ω`. -/
noncomputable def projCouplingMatrix : Matrix ↥(P.constraintBall k ω) ↥(P.constraintBall k ω) ℝ :=
  (P.constraintBallProj k ω)ᵀ * P.couplingMatrix x θ νLoc lamLoc ν lam * P.constraintBallProj k ω
theorem projCouplingMatrix_def : P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam =
    (P.constraintBallProj k ω)ᵀ * P.couplingMatrix x θ νLoc lamLoc ν lam *
      P.constraintBallProj k ω := rfl
@[simp, grind =] theorem projCouplingMatrix_apply (c₁ c₂ : ↥(P.constraintBall k ω)) :
    P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam c₁ c₂ =
      P.couplingMatrix x θ νLoc lamLoc ν lam c₁.1 c₂.1 := by
  dsimp only [projCouplingMatrix, constraintBallProj]
  rw [mul_finsetSelection_apply, finsetSelection_transpose_mul_apply]
theorem projCouplingMatrix_eq_submatrix :
    P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam =
      (P.couplingMatrix x θ νLoc lamLoc ν lam).submatrix Subtype.val Subtype.val := by
  ext c₁ c₂; simp

/-- Off-diagonal restricted coupling matrix `∂C_{-k}^ω = (T_k^ω)ᵀ ∂C T_{-k}^ω` mapping
`P.constraintBallCompl k ω` into `P.constraintBall k ω`. -/
noncomputable def offDiagCouplingMatrix :
    Matrix ↥(P.constraintBall k ω) ↥(P.constraintBallCompl k ω) ℝ :=
  (P.constraintBallProj k ω)ᵀ * P.couplingMatrix x θ νLoc lamLoc ν lam * P.constraintComplProj k ω
theorem offDiagCouplingMatrix_def : P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam =
    (P.constraintBallProj k ω)ᵀ * P.couplingMatrix x θ νLoc lamLoc ν lam *
      P.constraintComplProj k ω := rfl
@[simp, grind =] theorem offDiagCouplingMatrix_apply
    (c₁ : ↥(P.constraintBall k ω)) (c₂ : ↥(P.constraintBallCompl k ω)) :
    P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam c₁ c₂ =
      P.couplingMatrix x θ νLoc lamLoc ν lam c₁.1 c₂.1 := by
  dsimp only [offDiagCouplingMatrix, constraintBallProj, constraintComplProj]
  rw [mul_finsetSelection_apply, finsetSelection_transpose_mul_apply]
theorem offDiagCouplingMatrix_eq_submatrix :
    P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam =
      (P.couplingMatrix x θ νLoc lamLoc ν lam).submatrix Subtype.val Subtype.val := by
  ext c₁ c₂; simp

end Matrices

section WithParamFintype
variable [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]

section RhsDefs
variable
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (k : ιSub) (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Projected coupling right-hand side matrix `q_k^ω = (T_k^ω)ᵀ q`. -/
noncomputable def projCouplingRhs :
    Matrix ↥(P.constraintBall k ω) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  (P.constraintBallProj k ω)ᵀ * P.couplingRhs x θ νLoc lamLoc ν lam
theorem projCouplingRhs_def : P.projCouplingRhs k ω x θ νLoc lamLoc ν lam =
    (P.constraintBallProj k ω)ᵀ * P.couplingRhs x θ νLoc lamLoc ν lam := rfl
@[simp, grind =] theorem projCouplingRhs_apply (c : ↥(P.constraintBall k ω))
    (s : Sigma ιParam ⊕ ιCouplParam) :
    P.projCouplingRhs k ω x θ νLoc lamLoc ν lam c s =
      P.couplingRhs x θ νLoc lamLoc ν lam c.1 s := by
  dsimp only [projCouplingRhs, constraintBallProj]
  rw [finsetSelection_transpose_mul_apply]

end RhsDefs

/-- Localized assembly of `projCouplingMatrix`: under `HasProblemC2Regularity`, `∂C_k^ω` is
assembled exclusively from local coupling matrices `∂C_i` for `i ∈ P.subproblemBall k ω`. -/
theorem projCouplingMatrix_eq_sum_subproblemBall
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ) (k : ιSub) (ω : ℤ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam =
      ∑ i ∈ P.subproblemBall k ω,
        (P.constraintBallProj k ω)ᵀ * P.localCouplingMatrix i x θ νLoc lamLoc ν lam *
          P.constraintBallProj k ω := by
  ext c₁ c₂
  rw [projCouplingMatrix_apply, P.couplingMatrix_eq_sum_localCouplingMatrix hC2 νLoc lamLoc ν lam,
    Matrix.sum_apply, Matrix.sum_apply]
  have hcongr : ∀ i ∈ P.subproblemBall k ω,
      ((P.constraintBallProj k ω)ᵀ * P.localCouplingMatrix i x θ νLoc lamLoc ν lam *
        P.constraintBallProj k ω) c₁ c₂ =
      P.localCouplingMatrix i x θ νLoc lamLoc ν lam c₁.1 c₂.1 := fun i _ ↦ by
    dsimp only [constraintBallProj]
    rw [mul_finsetSelection_apply, finsetSelection_transpose_mul_apply]
  rw [Finset.sum_congr rfl hcongr]
  refine (Finset.sum_subset (Finset.subset_univ (P.subproblemBall k ω)) fun i _ hi ↦ ?_).symm
  exact localCouplingMatrix_row_eq_zero_of_not_isInvolvedIn
    (fun hinv ↦ hi ((P.mem_subproblemBall_iff).mpr ⟨c₁.1, c₁.2, hinv⟩)) νLoc lamLoc ν lam c₂.1

/-- Localized assembly of `offDiagCouplingMatrix`: under `HasProblemC2Regularity`, `∂C_{-k}^ω` is
assembled exclusively from local coupling matrices `∂C_i` for `i ∈ P.subproblemBall k ω`. -/
theorem offDiagCouplingMatrix_eq_sum_subproblemBall
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ) (k : ιSub) (ω : ℤ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam =
      ∑ i ∈ P.subproblemBall k ω,
        (P.constraintBallProj k ω)ᵀ * P.localCouplingMatrix i x θ νLoc lamLoc ν lam *
          P.constraintComplProj k ω := by
  ext c₁ c₂
  rw [offDiagCouplingMatrix_apply,
    P.couplingMatrix_eq_sum_localCouplingMatrix hC2 νLoc lamLoc ν lam, Matrix.sum_apply,
    Matrix.sum_apply]
  have hcongr : ∀ i ∈ P.subproblemBall k ω,
      ((P.constraintBallProj k ω)ᵀ * P.localCouplingMatrix i x θ νLoc lamLoc ν lam *
        P.constraintComplProj k ω) c₁ c₂ =
      P.localCouplingMatrix i x θ νLoc lamLoc ν lam c₁.1 c₂.1 := fun i _ ↦ by
    dsimp only [constraintBallProj, constraintComplProj]
    rw [mul_finsetSelection_apply, finsetSelection_transpose_mul_apply]
  rw [Finset.sum_congr rfl hcongr]
  refine (Finset.sum_subset (Finset.subset_univ (P.subproblemBall k ω)) fun i _ hi ↦ ?_).symm
  exact localCouplingMatrix_row_eq_zero_of_not_isInvolvedIn
    (fun hinv ↦ hi ((P.mem_subproblemBall_iff).mpr ⟨c₁.1, c₁.2, hinv⟩)) νLoc lamLoc ν lam c₂.1

/-- Localized assembly of `projCouplingRhs`: under `HasProblemC2Regularity`, `q_k^ω` is assembled
exclusively from local right-hand sides `q_i` for `i ∈ P.subproblemBall k ω`. -/
theorem projCouplingRhs_eq_sum_subproblemBall
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ) (k : ιSub) (ω : ℤ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.projCouplingRhs k ω x θ νLoc lamLoc ν lam =
      ∑ i ∈ P.subproblemBall k ω,
        (P.constraintBallProj k ω)ᵀ * P.localCouplingRhs i x θ νLoc lamLoc ν lam := by
  ext c₁ s
  rw [projCouplingRhs_apply, P.couplingRhs_eq_sum_localCouplingRhs hC2 νLoc lamLoc ν lam,
    Matrix.sum_apply, Matrix.sum_apply]
  have hcongr : ∀ i ∈ P.subproblemBall k ω,
      ((P.constraintBallProj k ω)ᵀ * P.localCouplingRhs i x θ νLoc lamLoc ν lam) c₁ s =
      P.localCouplingRhs i x θ νLoc lamLoc ν lam c₁.1 s := fun i _ ↦ by
    dsimp only [constraintBallProj]
    rw [finsetSelection_transpose_mul_apply]
  rw [Finset.sum_congr rfl hcongr]
  refine (Finset.sum_subset (Finset.subset_univ (P.subproblemBall k ω)) fun i _ hi ↦ ?_).symm
  exact localCouplingRhs_row_eq_zero_of_not_isInvolvedIn
    (fun hinv ↦ hi ((P.mem_subproblemBall_iff).mpr ⟨c₁.1, c₁.2, hinv⟩)) νLoc lamLoc ν lam s

end WithParamFintype
end ProjectedCouplingSystem
end Projections

/-! ### 4. Block-Jacobi Operators, Aggregation Matrix, and Synchronous Coordination -/

section SyncCoordination
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Number `δ_c` of subproblems directly involved in coupling constraint `c`. -/
noncomputable def involvedCount [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) : ℕ :=
  ({k : ιSub | P.IsInvolvedIn k c}.toFinite.toFinset).card

theorem involvedCount_def [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) :
    P.involvedCount c = (P.involvedSubproblems c).card := rfl

/-- `P.involvedCount c` equals the degree of vertex `Sum.inr c` in `P.couplingBipartiteGraph`. -/
theorem involvedCount_eq_degree [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq)
    [Fintype (P.couplingBipartiteGraph.neighborSet (Sum.inr c))] :
    P.involvedCount c = P.couplingBipartiteGraph.degree (Sum.inr c) := by
  rw [involvedCount_def, ← P.couplingBipartiteGraph.card_neighborFinset_eq_degree (Sum.inr c)]
  refine Finset.card_bij (fun k _ ↦ (Sum.inl k : ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)))
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun v hv ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, couplingBipartiteGraph_adj_inr_inl]
    exact (P.mem_involvedSubproblems_iff).mp hk
  · rcases v with k | c'
    · rw [SimpleGraph.mem_neighborFinset, couplingBipartiteGraph_adj_inr_inl] at hv
      exact ⟨k, (P.mem_involvedSubproblems_iff).mpr hv, rfl⟩
    · rw [SimpleGraph.mem_neighborFinset] at hv; exact False.elim hv

section Aggregation
variable [Fintype ιSub] [Fintype ιCouplEq] [DecidableEq ιCouplEq]
  [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

/-- Constraint-wise averaging matrix `Γ` mapping stacked local estimates over
`Sigma fun k ↦ ↥(P.constraintBall k 0)` to global coupling constraint estimates. -/
noncomputable def aggregationMatrix
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) ℝ :=
  Matrix.of fun c p ↦ if c = p.2.1 then (P.involvedCount c : ℝ)⁻¹ else 0

@[simp, grind =] theorem aggregationMatrix_apply
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) (p : Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) :
    P.aggregationMatrix c p = if c = p.2.1 then (P.involvedCount c : ℝ)⁻¹ else 0 := rfl

theorem aggregationMatrix_nonneg
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (c : ιCouplEq ⊕ ιCouplIneq) (p : Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) :
    0 ≤ P.aggregationMatrix c p := by
  rw [aggregationMatrix_apply]; split_ifs <;> positivity

theorem aggregationMatrix_row_sum_eq_one
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {c : ιCouplEq ⊕ ιCouplIneq} (hc : ∃ k : ιSub, P.IsInvolvedIn k c) :
    (∑ p : Sigma (fun k : ιSub ↦ ↥(P.constraintBall k 0)), P.aggregationMatrix c p) = 1 := by
  classical
  have hinner : ∀ k : ιSub,
      (∑ c₀ : ↥(P.constraintBall k 0), P.aggregationMatrix c ⟨k, c₀⟩) =
        if k ∈ P.involvedSubproblems c then (P.involvedCount c : ℝ)⁻¹ else 0 := fun k ↦ by
    by_cases hk : k ∈ P.involvedSubproblems c
    · have hmem : c ∈ P.constraintBall k 0 :=
        (P.mem_constraintBall_zero_iff).mpr ((P.mem_involvedSubproblems_iff).mp hk)
      simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨c, hmem⟩]; · simp
      · intro c₀ _ hne; simp [show c ≠ c₀.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
      have hval : c ≠ c₀.1 := fun heq ↦ hk ((P.mem_involvedSubproblems_iff).mpr
        ((P.mem_constraintBall_zero_iff).mp (heq ▸ c₀.2)))
      simp [hval]
  rw [Fintype.sum_sigma]; simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
    ← involvedCount_def]
  obtain ⟨k₀, hk₀⟩ := hc
  have hpos : (P.involvedCount c : ℝ) ≠ 0 := by
    rw [involvedCount_def]
    exact_mod_cast (Finset.card_pos.mpr ⟨k₀, (P.mem_involvedSubproblems_iff).mpr hk₀⟩).ne'
  exact mul_inv_cancel₀ hpos

theorem norm_linftyMulVecCLM_aggregationMatrix_le_one
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    ‖linftyMulVecCLM P.aggregationMatrix‖ ≤ 1 := by
  rw [norm_linftyMulVecCLM_le_iff P.aggregationMatrix zero_le_one]
  intro c
  have habs : (∑ p, |P.aggregationMatrix c p|) = ∑ p, P.aggregationMatrix c p :=
    Finset.sum_congr rfl fun p _ ↦ abs_of_nonneg (P.aggregationMatrix_nonneg c p)
  rw [habs]
  by_cases hc : ∃ k : ιSub, P.IsInvolvedIn k c
  · exact (P.aggregationMatrix_row_sum_eq_one hc).le
  · push Not at hc
    have h0 : (∑ p, P.aggregationMatrix c p) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have hval : c ≠ p.2.1 := fun heq ↦
          hc p.1 ((P.mem_constraintBall_zero_iff).mp (heq ▸ p.2.2))
        simp [hval]
    linarith

theorem norm_linftyMulVecCLM_aggregationMatrix_eq_one [∀ i, Fintype (ιVar i)]
    [Nonempty (ιCouplEq ⊕ ιCouplIneq)]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hlicq : P.HasGlobalLICQ x₀ θ₀) :
    ‖linftyMulVecCLM P.aggregationMatrix‖ = 1 := by
  refine le_antisymm P.norm_linftyMulVecCLM_aggregationMatrix_le_one ?_
  obtain ⟨c₀⟩ := ‹Nonempty (ιCouplEq ⊕ ιCouplIneq)›
  have hrow := P.aggregationMatrix_row_sum_eq_one (exists_isInvolvedIn_of_hasGlobalLICQ hlicq c₀)
  rw [norm_linftyMulVecCLM_eq_sup_sum]
  have hleR := NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun c ↦ ∑ p, ‖P.aggregationMatrix c p‖₊) (Finset.mem_univ c₀)
  have hcoe : ((∑ p, ‖P.aggregationMatrix c₀ p‖₊ : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sum]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hrow
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (P.aggregationMatrix_nonneg c₀ p)]
  linarith

end Aggregation

section BlockJacobiOperators
variable [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

section LocalOperators
variable
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (k : ιSub) (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Subproblem `k`'s local block-Jacobi iteration matrix
`S_k^ω = -(T_k)ᵀ T_k^ω (∂C_k^ω)⁻¹ ∂C_{-k}^ω (T_{-k}^ω)ᵀ`. -/
noncomputable def localIterMatrixS : Matrix ↥(P.constraintBall k 0) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  -((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
    P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam *
    (P.constraintComplProj k ω)ᵀ)
theorem localIterMatrixS_def : P.localIterMatrixS k ω x θ νLoc lamLoc ν lam =
    -((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
      (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
      P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam *
      (P.constraintComplProj k ω)ᵀ) := rfl

/-- Subproblem `k`'s local right-hand side gain matrix
`U_k^ω = (T_k)ᵀ T_k^ω (∂C_k^ω)⁻¹ (T_k^ω)ᵀ`. -/
noncomputable def localIterMatrixU : Matrix ↥(P.constraintBall k 0) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  (P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
    (P.constraintBallProj k ω)ᵀ
theorem localIterMatrixU_def : P.localIterMatrixU k ω x θ νLoc lamLoc ν lam =
    (P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
      (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
      (P.constraintBallProj k ω)ᵀ := rfl

end LocalOperators

/-- Entrywise formula for `P.localIterMatrixS k ω` when `0 ≤ ω`: entries in columns
`j ∈ P.constraintBall k ω` vanish, while entries in complement columns `j ∉ P.constraintBall k ω`
equal `-∑ i, (∂C_k^ω)⁻¹_{c₀, i} ∂C_{i, j}`. -/
theorem localIterMatrixS_apply
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {k : ιSub} {ω : ℤ} (hω : 0 ≤ ω)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (c₀ : ↥(P.constraintBall k 0)) (j : ιCouplEq ⊕ ιCouplIneq) :
    P.localIterMatrixS k ω x θ νLoc lamLoc ν lam c₀ j =
      if j ∈ P.constraintBall k ω then 0
      else -∑ i : ↥(P.constraintBall k ω),
        (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹
          ⟨c₀.1, P.constraintBall_mono hω c₀.2⟩ i *
        P.couplingMatrix x θ νLoc lamLoc ν lam i.1 j := by
  let c₀' : ↥(P.constraintBall k ω) := ⟨c₀.1, P.constraintBall_mono hω c₀.2⟩
  have hrow1 : ∀ i : ↥(P.constraintBall k ω),
      ((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
        (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹) c₀ i =
      (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ c₀' i := fun i ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single c₀']
    · simp [directConstraintProj_transpose_mul_constraintBallProj_apply, c₀']
    · intro i' _ hne
      simp [directConstraintProj_transpose_mul_constraintBallProj_apply,
        show c₀.1 ≠ i'.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ c₀') hm
  have hrow2 : ∀ j' : ↥(P.constraintBallCompl k ω),
      ((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
        (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
        P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam) c₀ j' =
      ∑ i : ↥(P.constraintBall k ω),
        (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ c₀' i *
        P.couplingMatrix x θ νLoc lamLoc ν lam i.1 j'.1 := fun j' ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow1 i, offDiagCouplingMatrix_apply]
  rw [localIterMatrixS_def, Matrix.neg_apply, Matrix.mul_apply]
  by_cases hj : j ∈ P.constraintBall k ω
  · simp only [hj, ↓reduceIte, neg_eq_zero]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [Matrix.transpose_apply, constraintComplProj_apply,
      show j ≠ j'.1 from fun heq ↦ ((P.mem_constraintBallCompl_iff).mp j'.2) (heq ▸ hj)]
  · simp only [hj, ↓reduceIte]; congr 1
    let j₀ : ↥(P.constraintBallCompl k ω) := ⟨j, (P.mem_constraintBallCompl_iff).mpr hj⟩
    rw [Finset.sum_eq_single j₀]
    · simp [hrow2 j₀, Matrix.transpose_apply, constraintComplProj_apply, j₀, c₀']
    · intro j' _ hne
      simp [Matrix.transpose_apply, constraintComplProj_apply,
        show j ≠ j'.1 from fun heq ↦ hne (Subtype.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm

section StackedAndStep
variable
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Stacked global iteration matrix `S^ω` stacking `P.localIterMatrixS k ω` across all `k`. -/
noncomputable def stackedIterMatrixS :
    Matrix (Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  Matrix.of fun p j ↦ P.localIterMatrixS p.1 ω x θ νLoc lamLoc ν lam p.2 j
@[simp, grind =] theorem stackedIterMatrixS_apply
    (p : Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) (j : ιCouplEq ⊕ ιCouplIneq) :
    P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam p j =
      P.localIterMatrixS p.1 ω x θ νLoc lamLoc ν lam p.2 j := rfl

theorem norm_linftyMulVecCLM_stackedIterMatrixS_le_iff {C : ℝ} (hC : 0 ≤ C) :
    ‖linftyMulVecCLM (P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam)‖ ≤ C ↔
      ∀ k : ιSub, ‖linftyMulVecCLM (P.localIterMatrixS k ω x θ νLoc lamLoc ν lam)‖ ≤ C := by
  rw [norm_linftyMulVecCLM_le_iff _ hC, Sigma.forall]
  exact forall_congr' fun _ ↦ (norm_linftyMulVecCLM_le_iff _ hC).symm

/-- Stacked right-hand side gain matrix `U^ω` stacking `P.localIterMatrixU k ω` across all
`k : ιSub`. -/
noncomputable def stackedIterMatrixU :
    Matrix (Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  Matrix.of fun p j ↦ P.localIterMatrixU p.1 ω x θ νLoc lamLoc ν lam p.2 j
@[simp, grind =] theorem stackedIterMatrixU_apply
    (p : Sigma fun k : ιSub ↦ ↥(P.constraintBall k 0)) (j : ιCouplEq ⊕ ιCouplIneq) :
    P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam p j =
      P.localIterMatrixU p.1 ω x θ νLoc lamLoc ν lam p.2 j := rfl

/-- One synchronous coordination update `y ↦ Γ (S^ω y + U^ω qVec)` on coupling dual sensitivity
vectors `(ιCouplEq ⊕ ιCouplIneq) → ℝ`. -/
noncomputable def syncCoordStep (qVec y : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    (ιCouplEq ⊕ ιCouplIneq) → ℝ :=
  P.aggregationMatrix *ᵥ (P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam *ᵥ y +
    P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam *ᵥ qVec)
theorem syncCoordStep_def (qVec y : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    P.syncCoordStep ω x θ νLoc lamLoc ν lam qVec y =
      P.aggregationMatrix *ᵥ (P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam *ᵥ y +
        P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam *ᵥ qVec) := rfl

theorem syncCoordStep_sub_eq (qVec y₁ y₂ : (ιCouplEq ⊕ ιCouplIneq) → ℝ) :
    P.syncCoordStep ω x θ νLoc lamLoc ν lam qVec y₁ -
        P.syncCoordStep ω x θ νLoc lamLoc ν lam qVec y₂ =
      (P.aggregationMatrix * P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam) *ᵥ (y₁ - y₂) := by
  rw [syncCoordStep_def, syncCoordStep_def, ← Matrix.mulVec_sub, add_sub_add_right_eq_sub,
    ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]

end StackedAndStep

section MatrixStep
variable [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Matrix synchronous coordination update `Y ↦ Γ (S^ω Y + U^ω q)` for the full coupling Jacobian
matrix `Y : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ`. -/
noncomputable def syncCoordMatrixStep
    (Y : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  P.aggregationMatrix * (P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam * Y +
    P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam * P.couplingRhs x θ νLoc lamLoc ν lam)
theorem syncCoordMatrixStep_def
    (Y : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ) :
    P.syncCoordMatrixStep ω x θ νLoc lamLoc ν lam Y =
      P.aggregationMatrix * (P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam * Y +
        P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam *
          P.couplingRhs x θ νLoc lamLoc ν lam) := rfl

theorem syncCoordMatrixStep_col
    (Y : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ)
    (s : Sigma ιParam ⊕ ιCouplParam) :
    (fun c ↦ P.syncCoordMatrixStep ω x θ νLoc lamLoc ν lam Y c s) =
      P.syncCoordStep ω x θ νLoc lamLoc ν lam
        (fun c ↦ P.couplingRhs x θ νLoc lamLoc ν lam c s) (fun c ↦ Y c s) := by
  ext c
  simp [syncCoordMatrixStep_def, syncCoordStep_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end MatrixStep

/-- Local block-Jacobi fixed-point identity: for `0 ≤ ω`, if `∂C_k^ω` is invertible and
`∂C *ᵥ yStar = qVec`, then `S_k^ω *ᵥ yStar + U_k^ω *ᵥ qVec = (T_k)ᵀ *ᵥ yStar`. -/
theorem localIterMatrix_fixedPoint
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {ω : ℤ} (hω : 0 ≤ ω)
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc : ∀ i, ιLocEq i → ℝ} {lamLoc : ∀ i, ιLocIneq i → ℝ}
    {ν : ιCouplEq → ℝ} {lam : ιCouplIneq → ℝ}
    (hunit : IsUnit (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam))
    {qVec yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ}
    (hsol : P.couplingMatrix x θ νLoc lamLoc ν lam *ᵥ yStar = qVec) :
    P.localIterMatrixS k ω x θ νLoc lamLoc ν lam *ᵥ yStar +
      P.localIterMatrixU k ω x θ νLoc lamLoc ν lam *ᵥ qVec =
      (P.directConstraintProj k)ᵀ *ᵥ yStar := by
  let C := P.couplingMatrix x θ νLoc lamLoc ν lam
  let T0 := P.directConstraintProj k
  let Tω := P.constraintBallProj k ω
  let Tc := P.constraintComplProj k ω
  let Cω := P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam
  let Coff := P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam
  have hinv : Cω⁻¹ * Cω = 1 :=
    Matrix.nonsing_inv_mul Cω ((Matrix.isUnit_iff_isUnit_det Cω).mp hunit)
  have hsplit : Tωᵀ * C = Cω * Tωᵀ + Coff * Tcᵀ := by
    calc
      Tωᵀ * C = Tωᵀ * C * (Tω * Tωᵀ + Tc * Tcᵀ) := by
          rw [P.constraintBallProj_mul_transpose_add_compl k ω, Matrix.mul_one]
      _ = Cω * Tωᵀ + Coff * Tcᵀ := by
          simp only [Matrix.mul_add, ← Matrix.mul_assoc]; rfl
  have hcore : -(Cω⁻¹ * Coff * Tcᵀ) + Cω⁻¹ * Tωᵀ * C = Tωᵀ := by
    calc
      -(Cω⁻¹ * Coff * Tcᵀ) + Cω⁻¹ * Tωᵀ * C
        = -(Cω⁻¹ * Coff * Tcᵀ) + Cω⁻¹ * (Cω * Tωᵀ + Coff * Tcᵀ) := by
            rw [Matrix.mul_assoc Cω⁻¹ Tωᵀ C, hsplit]
      _ = -(Cω⁻¹ * Coff * Tcᵀ) + ((Cω⁻¹ * Cω) * Tωᵀ + Cω⁻¹ * Coff * Tcᵀ) := by
            simp only [Matrix.mul_add, ← Matrix.mul_assoc]
      _ = Tωᵀ := by rw [hinv, Matrix.one_mul, neg_add_cancel_comm_assoc]
  calc
    P.localIterMatrixS k ω x θ νLoc lamLoc ν lam *ᵥ yStar +
        P.localIterMatrixU k ω x θ νLoc lamLoc ν lam *ᵥ qVec
      = (-(T0ᵀ * Tω * Cω⁻¹ * Coff * Tcᵀ)) *ᵥ yStar +
          (T0ᵀ * Tω * Cω⁻¹ * Tωᵀ) *ᵥ (C *ᵥ yStar) := by rw [← hsol]; rfl
    _ = (-(T0ᵀ * Tω * Cω⁻¹ * Coff * Tcᵀ)) *ᵥ yStar +
          (T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C) *ᵥ yStar := by rw [Matrix.mulVec_mulVec]
    _ = ((T0ᵀ * Tω) * (-(Cω⁻¹ * Coff * Tcᵀ) + Cω⁻¹ * Tωᵀ * C)) *ᵥ yStar := by
          rw [← Matrix.add_mulVec]
          congr 1; simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc]
    _ = (T0ᵀ * Tω * Tωᵀ) *ᵥ yStar := by rw [hcore]
    _ = T0ᵀ *ᵥ yStar := by
          rw [P.directConstraintProj_transpose_mul_constraintBallProj_mul_transpose hω]

/-- Fixed-point consistency of `syncCoordStep`: when `0 ≤ ω`, every coupling constraint involves
at least one subproblem, every restricted matrix `∂C_k^ω` is invertible, and `∂C *ᵥ yStar = qVec`,
`yStar` is a fixed point of `syncCoordStep`. -/
theorem syncCoordStep_fixedPoint
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {ω : ℤ} (hω : 0 ≤ ω)
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc : ∀ i, ιLocEq i → ℝ} {lamLoc : ∀ i, ιLocIneq i → ℝ}
    {ν : ιCouplEq → ℝ} {lam : ιCouplIneq → ℝ}
    (hinv_c : ∀ c : ιCouplEq ⊕ ιCouplIneq, ∃ k : ιSub, P.IsInvolvedIn k c)
    (hunit : ∀ k : ιSub, IsUnit (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam))
    {qVec yStar : (ιCouplEq ⊕ ιCouplIneq) → ℝ}
    (hsol : P.couplingMatrix x θ νLoc lamLoc ν lam *ᵥ yStar = qVec) :
    P.syncCoordStep ω x θ νLoc lamLoc ν lam qVec yStar = yStar := by
  have hstack : P.stackedIterMatrixS ω x θ νLoc lamLoc ν lam *ᵥ yStar +
      P.stackedIterMatrixU ω x θ νLoc lamLoc ν lam *ᵥ qVec = fun p ↦ yStar p.2.1 := by
    ext ⟨k, c₀⟩
    have hk := congr_fun (localIterMatrix_fixedPoint hω (hunit k) hsol) c₀
    have hproj : ((P.directConstraintProj k)ᵀ *ᵥ yStar) c₀ = yStar c₀.1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, directConstraintProj_apply]
      rw [Finset.sum_eq_single c₀.1]; · simp
      · intro c _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ c₀.1) hm
    simpa [Matrix.mulVec, dotProduct, hproj] using hk
  rw [syncCoordStep_def, hstack]
  ext c; simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ p : Sigma (fun k : ιSub ↦ ↥(P.constraintBall k 0)),
      P.aggregationMatrix c p * yStar p.2.1 = P.aggregationMatrix c p * yStar c := fun p ↦ by
    by_cases hcp : c = p.2.1
    · rw [hcp]
    · simp [aggregationMatrix_apply, hcp]
  simp_rw [hterm, ← Finset.sum_mul, P.aggregationMatrix_row_sum_eq_one (hinv_c c), one_mul]

/-- Fixed-point consistency of `syncCoordMatrixStep` for exact solutions `∂C * YStar = q`. -/
theorem syncCoordMatrixStep_fixedPoint [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {ω : ℤ} (hω : 0 ≤ ω)
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc : ∀ i, ιLocEq i → ℝ} {lamLoc : ∀ i, ιLocIneq i → ℝ}
    {ν : ιCouplEq → ℝ} {lam : ιCouplIneq → ℝ}
    (hinv_c : ∀ c : ιCouplEq ⊕ ιCouplIneq, ∃ k : ιSub, P.IsInvolvedIn k c)
    (hunit : ∀ k : ιSub, IsUnit (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam))
    {YStar : Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ}
    (hsol : P.couplingMatrix x θ νLoc lamLoc ν lam * YStar =
      P.couplingRhs x θ νLoc lamLoc ν lam) :
    P.syncCoordMatrixStep ω x θ νLoc lamLoc ν lam YStar = YStar := by
  ext c s
  have hcol_sol : P.couplingMatrix x θ νLoc lamLoc ν lam *ᵥ (fun r ↦ YStar r s) =
      fun r ↦ P.couplingRhs x θ νLoc lamLoc ν lam r s := by
    ext r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hsol r) s
  exact congr_fun ((P.syncCoordMatrixStep_col ω x θ νLoc lamLoc ν lam YStar s).trans
    (syncCoordStep_fixedPoint hω hinv_c hunit hcol_sol)) c

end BlockJacobiOperators
end SyncCoordination

/-! ### 5. Convergence Rate Factor Definitions -/

section ConvergenceRateFactors
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Singleton constraint-vertex partition `v ↦ {c : ↥(P.constraintBall k ω) | Sum.inr c.1 = v}`
embedding `↥(P.constraintBall k ω)` into the constraint side of `P.couplingBipartiteGraph`. -/
def projConstraintPartition [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) :
    (ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) → Set ↥(P.constraintBall k ω) :=
  fun v ↦ {c | Sum.inr c.1 = v}

@[simp, grind =] theorem mem_projConstraintPartition_iff [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) (v : ιSub ⊕ (ιCouplEq ⊕ ιCouplIneq)) (c : ↥(P.constraintBall k ω)) :
    c ∈ P.projConstraintPartition k ω v ↔ Sum.inr c.1 = v := Iff.rfl

theorem pairwise_disjoint_projConstraintPartition [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) :
    Pairwise (Disjoint on P.projConstraintPartition k ω) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

theorem exists_mem_projConstraintPartition [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (k : ιSub) (ω : ℤ) (c : ↥(P.constraintBall k ω)) :
    ∃ v, c ∈ P.projConstraintPartition k ω v :=
  ⟨Sum.inr c.1, rfl⟩

section RateScalars
variable [Fintype ιSub] [DecidableEq ιSub]
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]

section LocalRate
variable
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (k : ιSub) (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Entrywise `ℓ¹` sum `R_k = ∑_{i ∈ V_k^ω, j ∈ V_c \ V_k^ω} |(∂C_{-k}^ω)_{i, j}|` of the
off-diagonal coupling block for subproblem `k`. -/
noncomputable def offDiagRowAbsSum : ℝ :=
  ∑ i : ↥(P.constraintBall k ω), ∑ j : ↥(P.constraintBallCompl k ω),
    |P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam i j|
theorem offDiagRowAbsSum_def : P.offDiagRowAbsSum k ω x θ νLoc lamLoc ν lam =
    ∑ i : ↥(P.constraintBall k ω), ∑ j : ↥(P.constraintBallCompl k ω),
      |P.offDiagCouplingMatrix k ω x θ νLoc lamLoc ν lam i j| := rfl
theorem offDiagRowAbsSum_nonneg : 0 ≤ P.offDiagRowAbsSum k ω x θ νLoc lamLoc ν lam :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Largest singular value (`ℓ²` spectral norm) `σ̄_k = ‖∂C_k^ω‖` of
`P.projCouplingMatrix k ω`. -/
noncomputable def projMaxSingularValue : ℝ :=
  ‖P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam‖
theorem projMaxSingularValue_def : P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam =
    ‖P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam‖ := rfl
theorem projMaxSingularValue_eq_singularValues_zero :
    P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam =
      (Matrix.toEuclideanLin (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)).singularValues 0 :=
  Matrix.l2_opNorm_eq_singularValues_zero _

/-- Smallest singular value `σ̲_k` of `P.projCouplingMatrix k ω`. -/
noncomputable def projMinSingularValue : ℝ :=
  (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).minSingularValue
theorem projMinSingularValue_def : P.projMinSingularValue k ω x θ νLoc lamLoc ν lam =
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).minSingularValue := rfl
theorem projMinSingularValue_nonneg : 0 ≤ P.projMinSingularValue k ω x θ νLoc lamLoc ν lam :=
  Matrix.minSingularValue_nonneg _
theorem projMinSingularValue_le_projMaxSingularValue :
    P.projMinSingularValue k ω x θ νLoc lamLoc ν lam ≤
      P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam :=
  Matrix.minSingularValue_le_opNorm _

/-- Graph-induced bandwidth `B_{∂C_k^ω}` of `P.projCouplingMatrix k ω` on
`P.couplingBipartiteGraph` under `P.projConstraintPartition k ω`. -/
noncomputable def projBandwidth : ℕ :=
  (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).graphBandwidth
    P.couplingBipartiteGraph (P.projConstraintPartition k ω) (P.projConstraintPartition k ω)
theorem projBandwidth_def : P.projBandwidth k ω x θ νLoc lamLoc ν lam =
    (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam).graphBandwidth
      P.couplingBipartiteGraph (P.projConstraintPartition k ω)
      (P.projConstraintPartition k ω) := rfl

/-- Subproblem `k`'s local convergence-rate factor `α_k` for horizon `ω`, using singular values
`σ̄_k, σ̲_k` of `∂C_k^ω` and guarding `B_{∂C_k^ω} = 0` via `max Bk 1`. -/
noncomputable def localConvergenceRateFactor : ℝ :=
  let Rk := P.offDiagRowAbsSum k ω x θ νLoc lamLoc ν lam
  let σMax := P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam
  let σMin := P.projMinSingularValue k ω x θ νLoc lamLoc ν lam
  let Bk := max (P.projBandwidth k ω x θ νLoc lamLoc ν lam) 1
  (Rk * σMax / σMin ^ 2) *
    ((σMax ^ 2 - σMin ^ 2) / (σMax ^ 2 + σMin ^ 2)) ^
      Int.toNat ⌈(ω : ℝ) / (2 * (Bk : ℝ)) - 1⌉

theorem localConvergenceRateFactor_def :
    P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam =
      let Rk := P.offDiagRowAbsSum k ω x θ νLoc lamLoc ν lam
      let σMax := P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam
      let σMin := P.projMinSingularValue k ω x θ νLoc lamLoc ν lam
      let Bk := max (P.projBandwidth k ω x θ νLoc lamLoc ν lam) 1
      (Rk * σMax / σMin ^ 2) *
        ((σMax ^ 2 - σMin ^ 2) / (σMax ^ 2 + σMin ^ 2)) ^
          Int.toNat ⌈(ω : ℝ) / (2 * (Bk : ℝ)) - 1⌉ := rfl

theorem localConvergenceRateFactor_nonneg :
    0 ≤ P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam := by
  dsimp only [localConvergenceRateFactor]
  have hRk := P.offDiagRowAbsSum_nonneg k ω x θ νLoc lamLoc ν lam
  have hMin := P.projMinSingularValue_nonneg k ω x θ νLoc lamLoc ν lam
  have hle := P.projMinSingularValue_le_projMaxSingularValue k ω x θ νLoc lamLoc ν lam
  have hMax : 0 ≤ P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam := hMin.trans hle
  have hsub : 0 ≤ P.projMaxSingularValue k ω x θ νLoc lamLoc ν lam ^ 2 -
      P.projMinSingularValue k ω x θ νLoc lamLoc ν lam ^ 2 :=
    sub_nonneg.mpr (sq_le_sq₀ hMin hMax |>.mpr hle)
  positivity

end LocalRate

section GlobalRate
variable [Nonempty ιSub]
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
  (ω : ℤ)
  (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
  (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
  (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)

/-- Global synchronous-coordination convergence-rate factor `α = max_{k ∈ V_p} α_k`. -/
noncomputable def convergenceRateFactor : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : ιSub ↦
    P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam

theorem convergenceRateFactor_def :
    P.convergenceRateFactor ω x θ νLoc lamLoc ν lam =
      Finset.univ.sup' Finset.univ_nonempty fun k : ιSub ↦
        P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam := rfl

theorem localConvergenceRateFactor_le_convergenceRateFactor (k : ιSub) :
    P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam ≤
      P.convergenceRateFactor ω x θ νLoc lamLoc ν lam :=
  Finset.le_sup' (fun i : ιSub ↦ P.localConvergenceRateFactor i ω x θ νLoc lamLoc ν lam)
    (Finset.mem_univ k)

theorem convergenceRateFactor_nonneg :
    0 ≤ P.convergenceRateFactor ω x θ νLoc lamLoc ν lam := by
  obtain ⟨k₀⟩ := ‹Nonempty ιSub›
  exact (P.localConvergenceRateFactor_nonneg k₀ ω x θ νLoc lamLoc ν lam).trans
    (P.localConvergenceRateFactor_le_convergenceRateFactor ω x θ νLoc lamLoc ν lam k₀)

end GlobalRate
end RateScalars
end ConvergenceRateFactors

end SeparableCoupledNLP

end Papers.arxiv_2403_01260
