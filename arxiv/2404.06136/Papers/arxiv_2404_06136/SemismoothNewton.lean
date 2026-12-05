module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06136.Defs
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Bellman Residual Function, Clarke Generalized Jacobians, and Semismooth Newton Methods

This module formalizes Section 3 of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic
Liao-McPherson, and John Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov
Decision Processes* (`arXiv:2404.06136v1`), under standard Lean axioms.

We establish the piecewise-affine structure, global Clarke generalized Jacobian inclusion, global
CD-regularity, uniform `ℓ_∞` inverse bounds, and global strong semismoothness of the Bellman
residual `r(V) = V - T V` on `(S → ℝ)`, prove the exact convex-hull formula for `∂ r(V)` under the
non-spurious active-policy interiority condition, establish global strong semismoothness at the
optimal cost `V^*`, and prove the local convergence guarantees for semismooth Newton-type methods,
exact semismooth Newton iteration, and exact policy iteration.

## Main declarations

- `Papers.«arxiv-2404.06136».piCLMToMatrix`: canonical linear equivalence between continuous
  linear operators `(S → ℝ) →L[ℝ] (S → ℝ)` and `Matrix S S ℝ`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.activePolicies`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.NoSpuriousPolicies`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.generalizedJacobian`: active policy set, non-spurious
  interiority condition, and matrix-valued Clarke generalized Jacobian `∂ r(V)`.
- `DiscountedMDP.isStronglySemismoothWrtAt_bellmanResidual`,
  `DiscountedMDP.generalizedJacobian_subset_convexHull_greedy`,
  `DiscountedMDP.isUnit_and_linfty_opNorm_inv_le_of_mem_generalizedJacobian`,
  `DiscountedMDP.generalizedJacobian_eq_convexHull_of_noSpuriousPolicies`:
  everywhere strong semismoothness, convex-hull outer inclusion, global CD-regularity and uniform
  inverse bound `‖J⁻¹‖_∞ ≤ 1 / (1 - γ)`, and exact convex-hull characterization of `∂ r(V)`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.IsOptStabilityRadius`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.semismoothConst`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.exists_isOptStabilityRadius`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.norm_bellmanResidual_sub_policyJacobian_le`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.norm_bellmanResidual_sub_generalizedJacobian_le`:
  optimality-stability radius `δ > 0` and global strong semismoothness constant
  `C_min = 2 R / ((1 - γ) δ²)` at `V^*`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.newtonTypeIterates`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.norm_newtonTypeIterates_succ_sub_optimalCost_le`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.newtonTypeIterates_qLinear_convergence`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.exactSemismoothNewton_qQuadratic_convergence`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyIteration_qQuadratic_convergence`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.exists_regular_noSpuriousPolicies_fin_two`:
  semismooth Newton-type one-step and local Q-linear convergence, exact semismooth Newton and
  policy iteration local Q-quadratic convergence, and a regular `Fin 2` non-vacuity witness.

## Source correspondence

- `sn-article.tex:589-609` (`\label{eq: bellman_residual_function}`,
  `\label{assumption: spurious_assumption}`): `piCLMToMatrix`, `activePolicies`,
  `NoSpuriousPolicies`, `generalizedJacobian`, `isClosed_setOf_isGreedyPolicy`,
  `convex_setOf_isGreedyPolicy`, `iUnion_setOf_isGreedyPolicy`,
  `isStronglySemismoothWrtAt_bellmanResidual`, `generalizedJacobian_subset_convexHull_greedy`,
  `isUnit_and_linfty_opNorm_inv_le_of_mem_generalizedJacobian`,
  `policyJacobian_mem_generalizedJacobian_of_noSpuriousPolicies`,
  `generalizedJacobian_eq_convexHull_of_noSpuriousPolicies`.
- `sn-article.tex:610-628` (`\label{lemma: strong_semismoothness}`,
  `\label{eq: strong_semismoothenss}`, `\label{eq: strong_semismoothnessLHS}`):
  `IsOptStabilityRadius`, `semismoothConst`, `exists_isOptStabilityRadius`,
  `norm_bellmanResidual_sub_policyJacobian_le`, `exists_strong_semismoothness_bound`,
  `norm_bellmanResidual_sub_generalizedJacobian_le`.
- `sn-article.tex:633-702` (`\label{eq:Newtonian_LS}`, `\label{eq:Newton_update}`,
  `\label{th: semismooth_newton_convergence}`, `\label{eq:kappa_condition}`,
  `\label{eq:NewtonType_iteration}`, `\label{eq: main_inequality_newtontype}`,
  `\label{eq:inequality_contraction}`): `newtonTypeIterates`,
  `sub_policyJacobian_inv_mulVec_bellmanResidual_eq_policyCost`,
  `norm_newtonTypeIterates_succ_sub_optimalCost_le`, `newtonTypeIterates_qLinear_convergence`,
  `norm_exactSemismoothNewton_succ_sub_optimalCost_le`,
  `exactSemismoothNewton_qQuadratic_convergence`, `policyIteration_qQuadratic_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators NNReal Matrix.Norms.Operator

/-! ### Matrix Isomorphism for Continuous Linear Endomorphisms on `(S → ℝ)` -/

/-- Canonical linear equivalence between continuous linear operators `(S → ℝ) →L[ℝ] (S → ℝ)` and
`S × S` real matrices. -/
noncomputable def piCLMToMatrix (S : Type*) [Fintype S] [DecidableEq S] :
    ((S → ℝ) →L[ℝ] (S → ℝ)) ≃ₗ[ℝ] Matrix S S ℝ :=
  (LinearMap.toContinuousLinearMap : ((S → ℝ) →ₗ[ℝ] (S → ℝ)) ≃ₗ[ℝ] _).symm ≪≫ₗ
    LinearMap.toMatrix'

/-- Definitional unfolding of `piCLMToMatrix`. -/
theorem piCLMToMatrix_def (S : Type*) [Fintype S] [DecidableEq S] :
    piCLMToMatrix S =
      (LinearMap.toContinuousLinearMap : ((S → ℝ) →ₗ[ℝ] (S → ℝ)) ≃ₗ[ℝ] _).symm ≪≫ₗ
        LinearMap.toMatrix' := rfl

/-- Applying the inverse of `piCLMToMatrix S` to a matrix `J` acts by matrix-vector
multiplication `J *ᵥ v`. -/
@[simp]
theorem piCLMToMatrix_symm_apply {S : Type*} [Fintype S] [DecidableEq S] (J : Matrix S S ℝ)
    (v : S → ℝ) :
    (piCLMToMatrix S).symm J v = J *ᵥ v := by
  simp [piCLMToMatrix, Matrix.toLin'_apply]

/-- Transporting `(Matrix.mulVecLin J).toContinuousLinearMap` along `piCLMToMatrix S` recovers
the matrix `J`. -/
@[simp]
theorem piCLMToMatrix_mulVecLin {S : Type*} [Fintype S] [DecidableEq S] (J : Matrix S S ℝ) :
    piCLMToMatrix S (Matrix.mulVecLin J).toContinuousLinearMap = J := by
  apply (piCLMToMatrix S).symm.injective
  rw [(piCLMToMatrix S).symm_apply_apply]
  ext v; simp [piCLMToMatrix_symm_apply]

namespace DiscountedMDP

section ClarkeJacobian
variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Active Selection Policies, Non-Spuriousness, and Clarke Generalized Jacobian -/

/-- Continuity of the policy Bellman operator `T_π` on `(S → ℝ)`. -/
theorem continuous_policyBellmanOp (M : DiscountedMDP S A) (π : S → A) :
    Continuous (M.policyBellmanOp π) :=
  (contractingWith_mdpPolicyBellmanOp M.isKernel M.g M.γ_nonneg M.γ_lt_one
    (isStochasticMatrix_deterministicPolicyMatrix π)).toLipschitzWith.continuous

/-- Continuity of the optimal Bellman operator `T` on `(S → ℝ)`. -/
theorem continuous_bellmanOp [Nonempty A] (M : DiscountedMDP S A) :
    Continuous M.bellmanOp :=
  (contractingWith_mdpBellmanValueOp M.isKernel M.g M.γ_nonneg
    M.γ_lt_one).toLipschitzWith.continuous

/-- Continuity of the Bellman residual `r(V) = V - T V` on `(S → ℝ)`. -/
theorem continuous_bellmanResidual [Nonempty A] (M : DiscountedMDP S A) :
    Continuous M.bellmanResidual :=
  continuous_id.sub M.continuous_bellmanOp

/-- Equality of the Bellman residual `r(V)` and policy residual `r^π(V)` is equivalent to `π`
being greedy at `V`. -/
theorem bellmanResidual_eq_policyResidual_iff [Nonempty A] (M : DiscountedMDP S A)
    {V : S → ℝ} {π : S → A} :
    M.bellmanResidual V = M.policyResidual π V ↔ M.IsGreedyPolicy V π := by
  rw [bellmanResidual_def, policyResidual_def, isGreedyPolicy_iff, sub_right_inj, eq_comm]

/-- Set of deterministic stationary policies that act as active selection functions of the Bellman
residual at one or more value vectors. -/
def activePolicies [Nonempty A] (M : DiscountedMDP S A) : Set (S → A) :=
  {π : S → A | ∃ V : S → ℝ, M.bellmanResidual V = M.policyResidual π V}

/-- Definitional unfolding of `activePolicies`. -/
theorem activePolicies_def [Nonempty A] (M : DiscountedMDP S A) :
    M.activePolicies = {π : S → A | ∃ V : S → ℝ, M.bellmanResidual V = M.policyResidual π V} :=
  rfl

/-- A deterministic policy belongs to `M.activePolicies` if and only if it is greedy at some value
vector `V : S → ℝ`. -/
theorem mem_activePolicies_iff [Nonempty A] (M : DiscountedMDP S A) {π : S → A} :
    π ∈ M.activePolicies ↔ ∃ V : S → ℝ, M.IsGreedyPolicy V π := by
  simp_rw [activePolicies_def, Set.mem_ofPred_eq, M.bellmanResidual_eq_policyResidual_iff]

/-- The set of active selection policies of the Bellman residual is always nonempty. -/
theorem activePolicies_nonempty [Nonempty A] (M : DiscountedMDP S A) :
    M.activePolicies.Nonempty :=
  ⟨M.greedyPolicy 0, (M.mem_activePolicies_iff).mpr ⟨0, M.isGreedyPolicy_greedyPolicy 0⟩⟩

/-- Non-spuriousness condition requiring every active policy selection region of the Bellman
residual to have nonempty topological interior. -/
def NoSpuriousPolicies [Nonempty A] (M : DiscountedMDP S A) : Prop :=
  ∀ π ∈ M.activePolicies,
    (interior {V : S → ℝ | M.bellmanResidual V = M.policyResidual π V}).Nonempty

/-- Definitional unfolding of `NoSpuriousPolicies`. -/
theorem noSpuriousPolicies_def [Nonempty A] (M : DiscountedMDP S A) :
    M.NoSpuriousPolicies =
      (∀ π ∈ M.activePolicies,
        (interior {V : S → ℝ | M.bellmanResidual V = M.policyResidual π V}).Nonempty) :=
  rfl

/-- Equivalence characterization of `NoSpuriousPolicies`. -/
@[simp, grind =]
theorem noSpuriousPolicies_iff [Nonempty A] {M : DiscountedMDP S A} :
    M.NoSpuriousPolicies ↔
      ∀ π ∈ M.activePolicies,
        (interior {V : S → ℝ | M.bellmanResidual V = M.policyResidual π V}).Nonempty :=
  Iff.rfl

/-- Matrix-valued Clarke generalized Jacobian of the Bellman residual at `V`, obtained by pushing
forward `VariationalAnalysis.clarkeJacobian M.bellmanResidual V` along `piCLMToMatrix S`. -/
noncomputable def generalizedJacobian [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (V : S → ℝ) : Set (Matrix S S ℝ) :=
  piCLMToMatrix S '' VariationalAnalysis.clarkeJacobian M.bellmanResidual V

/-- Definitional unfolding of `generalizedJacobian`. -/
theorem generalizedJacobian_def [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (V : S → ℝ) :
    M.generalizedJacobian V =
      piCLMToMatrix S '' VariationalAnalysis.clarkeJacobian M.bellmanResidual V :=
  rfl

/-- Membership characterization of `generalizedJacobian` via `(piCLMToMatrix S).symm`. -/
@[simp, grind =]
theorem mem_generalizedJacobian_iff [DecidableEq S] [Nonempty A] {M : DiscountedMDP S A}
    {V : S → ℝ} {J : Matrix S S ℝ} :
    J ∈ M.generalizedJacobian V ↔
      (piCLMToMatrix S).symm J ∈ VariationalAnalysis.clarkeJacobian M.bellmanResidual V := by
  rw [generalizedJacobian_def]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rwa [(piCLMToMatrix S).symm_apply_apply]
  · intro hJ
    exact ⟨(piCLMToMatrix S).symm J, hJ, (piCLMToMatrix S).apply_symm_apply J⟩

/-- For every policy `π`, the region `{V : S → ℝ | M.IsGreedyPolicy V π}` where `π` is greedy is
closed. -/
theorem isClosed_setOf_isGreedyPolicy [Nonempty A] (M : DiscountedMDP S A) (π : S → A) :
    IsClosed {V : S → ℝ | M.IsGreedyPolicy V π} := by
  simp_rw [isGreedyPolicy_iff]
  exact isClosed_eq (M.continuous_policyBellmanOp π) M.continuous_bellmanOp

/-- For every policy `π`, the region `{V : S → ℝ | M.IsGreedyPolicy V π}` where `π` is greedy is
convex. -/
theorem convex_setOf_isGreedyPolicy [Nonempty A] (M : DiscountedMDP S A) (π : S → A) :
    Convex ℝ {V : S → ℝ | M.IsGreedyPolicy V π} := by
  intro V₁ h₁ V₂ h₂ α β hα hβ hαβ
  rw [Set.mem_ofPred_eq, M.isGreedyPolicy_iff_forall] at h₁ h₂ ⊢
  intro i a
  have hlin (c : A) :
      M.g i c + M.γ * ∑ j : S, M.P i c j * (α • V₁ + β • V₂) j =
        α * (M.g i c + M.γ * ∑ j : S, M.P i c j * V₁ j) +
          β * (M.g i c + M.γ * ∑ j : S, M.P i c j * V₂ j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      M.g i c + M.γ * ∑ j : S, M.P i c j * (α * V₁ j + β * V₂ j)
        = (α + β) * M.g i c +
            M.γ * (∑ j : S, α * (M.P i c j * V₁ j) + ∑ j : S, β * (M.P i c j * V₂ j)) := by
          rw [hαβ, one_mul, ← Finset.sum_add_distrib]
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = α * (M.g i c + M.γ * ∑ j : S, M.P i c j * V₁ j) +
            β * (M.g i c + M.γ * ∑ j : S, M.P i c j * V₂ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  rw [hlin (π i), hlin a]
  linarith [mul_le_mul_of_nonneg_left (h₁ i a) hα, mul_le_mul_of_nonneg_left (h₂ i a) hβ]

/-- The greedy-policy regions `{V : S → ℝ | M.IsGreedyPolicy V π}` cover the entire value
space. -/
theorem iUnion_setOf_isGreedyPolicy [Nonempty A] (M : DiscountedMDP S A) :
    (⋃ π : S → A, {V : S → ℝ | M.IsGreedyPolicy V π}) = Set.univ :=
  Set.eq_univ_of_forall fun V ↦ Set.mem_iUnion.mpr (M.exists_isGreedyPolicy V)

/-- Without any non-spuriousness assumption, the Bellman residual is strongly semismooth
everywhere with respect to its Clarke generalized Jacobian. -/
theorem isStronglySemismoothWrtAt_bellmanResidual [Nonempty A] (M : DiscountedMDP S A)
    (V : S → ℝ) :
    Optimization.IsStronglySemismoothWrtAt M.bellmanResidual
      (VariationalAnalysis.clarkeJacobian M.bellmanResidual) V := by
  classical
  refine Optimization.isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    M.continuous_bellmanResidual
    (P := fun π : S → A ↦ {U : S → ℝ | M.IsGreedyPolicy U π})
    M.isClosed_setOf_isGreedyPolicy M.convex_setOf_isGreedyPolicy M.iUnion_setOf_isGreedyPolicy
    (fun π ↦ (piCLMToMatrix S).symm (M.policyJacobian π))
    (fun π ↦ -M.policyCostVec π) (fun π U hU ↦ ?_) V
  rw [M.bellmanResidual_eq_of_isGreedyPolicy hU, piCLMToMatrix_symm_apply, sub_eq_add_neg]

/-- Outer inclusion of the Clarke generalized Jacobian `∂ r(V)` in the convex hull of active
greedy policy Jacobians `{I - γ P^π | π ∈ GreedyPolicy(V)}`. -/
theorem generalizedJacobian_subset_convexHull_greedy [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) (V : S → ℝ) :
    M.generalizedJacobian V ⊆
      convexHull ℝ
        {J : Matrix S S ℝ | ∃ π : S → A, M.IsGreedyPolicy V π ∧ J = M.policyJacobian π} := by
  have hsub := Optimization.clarkeJacobian_subset_piecewiseAffine
    (G := M.bellmanResidual) (P := fun π : S → A ↦ {U : S → ℝ | M.IsGreedyPolicy U π})
    M.isClosed_setOf_isGreedyPolicy M.iUnion_setOf_isGreedyPolicy
    (fun π ↦ (piCLMToMatrix S).symm (M.policyJacobian π)) (fun π ↦ -M.policyCostVec π)
    (fun π U hU ↦ by
      rw [M.bellmanResidual_eq_of_isGreedyPolicy hU, piCLMToMatrix_symm_apply, sub_eq_add_neg]) V
  intro J hJ
  have himg : J ∈ (piCLMToMatrix S).toLinearMap '' convexHull ℝ
      {T | ∃ π : S → A, M.IsGreedyPolicy V π ∧
        (piCLMToMatrix S).symm (M.policyJacobian π) = T} :=
    ⟨(piCLMToMatrix S).symm J, hsub ((M.mem_generalizedJacobian_iff).mp hJ),
      (piCLMToMatrix S).apply_symm_apply J⟩
  rw [LinearMap.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨T, ⟨π, hπ, rfl⟩, rfl⟩
  exact ⟨π, hπ, (piCLMToMatrix S).apply_symm_apply (M.policyJacobian π)⟩

/-- Every matrix `J` in the Clarke generalized Jacobian `∂ r(V)` has the form `I - γ Q` for some
row-stochastic matrix `Q`. -/
theorem exists_isStochasticMatrix_of_mem_generalizedJacobian [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {V : S → ℝ} {J : Matrix S S ℝ} (hJ : J ∈ M.generalizedJacobian V) :
    ∃ Q : Matrix S S ℝ, IsStochasticMatrix Q ∧ J = 1 - M.γ • Q := by
  let 𝓢 : Set (Matrix S S ℝ) := {K | ∃ Q : Matrix S S ℝ, IsStochasticMatrix Q ∧ K = 1 - M.γ • Q}
  have hconv : Convex ℝ 𝓢 := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    refine ⟨a • Q₁ + b • Q₂, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hQ₁.nonneg i j)) (mul_nonneg hb (hQ₂.nonneg i j))
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hQ₁.row_sum i, hQ₂.row_sum i, mul_one, hab]
    · ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> linarith
  have hgen : {K : Matrix S S ℝ | ∃ π : S → A, M.IsGreedyPolicy V π ∧ K = M.policyJacobian π} ⊆
      𝓢 := fun _ ⟨π, _, hK⟩ ↦
    ⟨M.policyMatrix π, M.isStochasticMatrix_policyMatrix π, hK.trans (M.policyJacobian_def π)⟩
  exact convexHull_min hgen hconv (M.generalizedJacobian_subset_convexHull_greedy V hJ)

/-- Global CD-regularity and uniform inverse bound: for every value vector `V` and every
generalized Jacobian `J ∈ ∂ r(V)`, `J` is nonsingular and `‖J⁻¹‖_∞ ≤ 1 / (1 - γ)`. -/
theorem isUnit_and_linfty_opNorm_inv_le_of_mem_generalizedJacobian [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {V : S → ℝ} {J : Matrix S S ℝ} (hJ : J ∈ M.generalizedJacobian V) :
    IsUnit J ∧ ‖J⁻¹‖ ≤ 1 / (1 - M.γ) := by
  obtain ⟨Q, hQ, rfl⟩ := M.exists_isStochasticMatrix_of_mem_generalizedJacobian hJ
  exact M.isUnit_and_linfty_opNorm_inv_le_of_isStochasticMatrix hQ

/-- Under `M.NoSpuriousPolicies`, the policy Jacobian `I - γ P^π` of every policy `π` greedy at
`V` belongs to the Clarke generalized Jacobian `∂ r(V)`. -/
theorem policyJacobian_mem_generalizedJacobian_of_noSpuriousPolicies [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) (hns : M.NoSpuriousPolicies) {V : S → ℝ} {π : S → A}
    (hπ : M.IsGreedyPolicy V π) :
    M.policyJacobian π ∈ M.generalizedJacobian V := by
  rw [M.mem_generalizedJacobian_iff]
  have hact : π ∈ M.activePolicies := (M.mem_activePolicies_iff).mpr ⟨V, hπ⟩
  have hset : {U : S → ℝ | M.bellmanResidual U = M.policyResidual π U} =
      {U : S → ℝ | M.IsGreedyPolicy U π} :=
    Set.ext fun _ ↦ M.bellmanResidual_eq_policyResidual_iff
  obtain ⟨W, hW⟩ := hset ▸ hns π hact
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let u : ℕ → (S → ℝ) := fun k ↦ (1 - t k) • V + t k • W
  have ht_pos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have ht_le_one (k : ℕ) : t k ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hu_int (k : ℕ) : u k ∈ interior {U : S → ℝ | M.IsGreedyPolicy U π} :=
    (M.convex_setOf_isGreedyPolicy π).combo_self_interior_mem_interior hπ hW
      (sub_nonneg.mpr (ht_le_one k)) (ht_pos k) (sub_add_cancel 1 (t k))
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun k ↦ by dsimp [t]; push_cast; ring
  have hu_lim : Tendsto u atTop (𝓝 V) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul
      (tendsto_const_nhds (x := V))).add (ht_lim.smul (tendsto_const_nhds (x := W)))
    simpa [u] using h
  let L : (S → ℝ) →L[ℝ] (S → ℝ) := (piCLMToMatrix S).symm (M.policyJacobian π)
  have hfderiv (k : ℕ) : HasFDerivAt M.bellmanResidual L (u k) := by
    refine (L.hasFDerivAt.add_const (-M.policyCostVec π)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds (hu_int k)] with U hU
    rw [M.bellmanResidual_eq_of_isGreedyPolicy (interior_subset hU),
      show L U = M.policyJacobian π *ᵥ U from piCLMToMatrix_symm_apply _ _, sub_eq_add_neg]
  exact VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _
    ⟨u, hu_lim, fun k ↦ (hfderiv k).differentiableAt,
      tendsto_const_nhds.congr fun k ↦ ((hfderiv k).fderiv).symm⟩

/-- Under `M.NoSpuriousPolicies`, the Clarke generalized Jacobian `∂ r(V)` equals the convex hull
of `{I - γ P^π | π ∈ GreedyPolicy(V)}` at every value vector `V`. -/
theorem generalizedJacobian_eq_convexHull_of_noSpuriousPolicies [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) (hns : M.NoSpuriousPolicies) (V : S → ℝ) :
    M.generalizedJacobian V =
      convexHull ℝ
        {J : Matrix S S ℝ | ∃ π : S → A, M.IsGreedyPolicy V π ∧ J = M.policyJacobian π} := by
  refine Set.Subset.antisymm (M.generalizedJacobian_subset_convexHull_greedy V) ?_
  have hconv : Convex ℝ (M.generalizedJacobian V) :=
    (VariationalAnalysis.convex_clarkeJacobian M.bellmanResidual V).linear_image
      (piCLMToMatrix S).toLinearMap
  refine convexHull_min ?_ hconv
  rintro _ ⟨π, hπ, rfl⟩
  exact M.policyJacobian_mem_generalizedJacobian_of_noSpuriousPolicies hns hπ

/-! ### Global Strong Semismoothness at the Optimal Cost `V^*` -/

/-- Radius `δ > 0` around `V^*` within which every greedy deterministic policy is globally
optimal. -/
def IsOptStabilityRadius [Nonempty A] (M : DiscountedMDP S A) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ V : S → ℝ, ‖V - M.optimalCost‖ < δ → ∀ π : S → A,
    M.IsGreedyPolicy V π → M.IsOptimalPolicy π

/-- Definitional unfolding of `IsOptStabilityRadius`. -/
theorem isOptStabilityRadius_def [Nonempty A] (M : DiscountedMDP S A) (δ : ℝ) :
    M.IsOptStabilityRadius δ =
      (0 < δ ∧ ∀ V : S → ℝ, ‖V - M.optimalCost‖ < δ → ∀ π : S → A,
        M.IsGreedyPolicy V π → M.IsOptimalPolicy π) := rfl

/-- Equivalence characterization of `IsOptStabilityRadius`. -/
@[simp, grind =]
theorem isOptStabilityRadius_iff [Nonempty A] {M : DiscountedMDP S A} {δ : ℝ} :
    M.IsOptStabilityRadius δ ↔
      0 < δ ∧ ∀ V : S → ℝ, ‖V - M.optimalCost‖ < δ → ∀ π : S → A,
        M.IsGreedyPolicy V π → M.IsOptimalPolicy π := Iff.rfl

/-- Global strong semismoothness constant `C_min = 2 R / ((1 - γ) δ²)` of the Bellman residual at
`V^*` associated with optimality-stability radius `δ`. -/
noncomputable def semismoothConst (M : DiscountedMDP S A) (δ : ℝ) : ℝ :=
  2 * M.R / ((1 - M.γ) * δ ^ 2)

/-- Definitional unfolding of `semismoothConst`. -/
theorem semismoothConst_def (M : DiscountedMDP S A) (δ : ℝ) :
    M.semismoothConst δ = 2 * M.R / ((1 - M.γ) * δ ^ 2) := rfl

/-- Positivity of `M.semismoothConst δ` for every positive radius `δ > 0`. -/
theorem semismoothConst_pos (M : DiscountedMDP S A) {δ : ℝ} (hδ : 0 < δ) :
    0 < M.semismoothConst δ :=
  div_pos (mul_pos zero_lt_two M.R_pos) (mul_pos M.one_sub_γ_pos (pow_pos hδ 2))

/-- Existence of a positive optimality-stability radius `δ > 0` around `V^*` for every finite
discounted MDP. -/
theorem exists_isOptStabilityRadius [Nonempty A] (M : DiscountedMDP S A) :
    ∃ δ : ℝ, M.IsOptStabilityRadius δ := by
  classical
  let SubOpt : Finset (S → A) := Finset.univ.filter fun π : S → A ↦ ¬ M.IsOptimalPolicy π
  rcases SubOpt.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun _ _ π _ ↦ ?_⟩
    by_contra hnot
    exact Finset.notMem_empty π (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ π, hnot⟩)
  · have hgap_pos : ∀ π ∈ SubOpt, 0 < ‖M.policyBellmanOp π M.optimalCost - M.optimalCost‖ := by
      intro π hπ
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ (Finset.mem_filter.mp hπ).2 ?_)
      rwa [M.isOptimalPolicy_iff_isGreedyPolicy_optimalCost, M.isGreedyPolicy_iff,
        M.bellmanOp_optimalCost]
    let Δ : ℝ := SubOpt.inf' hne fun π ↦ ‖M.policyBellmanOp π M.optimalCost - M.optimalCost‖
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff hne).mpr hgap_pos
    refine ⟨Δ / (2 * M.γ), div_pos hΔ_pos (mul_pos zero_lt_two M.γ_pos), fun V hV π hπ ↦ ?_⟩
    have hdecomp : M.policyBellmanOp π M.optimalCost - M.optimalCost =
        (M.policyBellmanOp π M.optimalCost - M.policyBellmanOp π V) +
          (M.bellmanOp V - M.bellmanOp M.optimalCost) := by
      rw [(M.isGreedyPolicy_iff).mp hπ, M.bellmanOp_optimalCost]; abel
    have hlt : ‖M.policyBellmanOp π M.optimalCost - M.optimalCost‖ < Δ := by
      calc
        ‖M.policyBellmanOp π M.optimalCost - M.optimalCost‖
          = ‖(M.policyBellmanOp π M.optimalCost - M.policyBellmanOp π V) +
              (M.bellmanOp V - M.bellmanOp M.optimalCost)‖ := congr_arg norm hdecomp
        _ ≤ ‖M.policyBellmanOp π M.optimalCost - M.policyBellmanOp π V‖ +
              ‖M.bellmanOp V - M.bellmanOp M.optimalCost‖ := norm_add_le _ _
        _ ≤ M.γ * ‖M.optimalCost - V‖ + M.γ * ‖V - M.optimalCost‖ :=
            add_le_add (M.norm_policyBellmanOp_sub_le π M.optimalCost V)
              (M.norm_bellmanOp_sub_le V M.optimalCost)
        _ = 2 * M.γ * ‖V - M.optimalCost‖ := by rw [norm_sub_rev M.optimalCost V]; ring
        _ < 2 * M.γ * (Δ / (2 * M.γ)) :=
            mul_lt_mul_of_pos_left hV (mul_pos zero_lt_two M.γ_pos)
        _ = Δ := by field_simp [M.γ_pos.ne']
    by_contra hnot
    exact hlt.not_ge (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hnot⟩))

/-- Global strong semismoothness inequality at `V^*` along greedy policy Jacobians: whenever `δ`
is an optimality-stability radius and `C ≥ M.semismoothConst δ`, every `V` and greedy `π` at `V`
satisfy `‖r(V) - r(V^*) - (I - γ P^π)(V - V^*)‖_∞ ≤ C ‖V - V^*‖_∞²`. -/
theorem norm_bellmanResidual_sub_policyJacobian_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ C : ℝ} (hδ : M.IsOptStabilityRadius δ)
    (hC : M.semismoothConst δ ≤ C) (V : S → ℝ) {π : S → A} (hπ : M.IsGreedyPolicy V π) :
    ‖M.bellmanResidual V - M.bellmanResidual M.optimalCost -
        M.policyJacobian π *ᵥ (V - M.optimalCost)‖ ≤
      C * ‖V - M.optimalCost‖ ^ 2 := by
  have hlhs : M.bellmanResidual V - M.bellmanResidual M.optimalCost -
      M.policyJacobian π *ᵥ (V - M.optimalCost) =
        M.policyJacobian π *ᵥ M.optimalCost - M.policyCostVec π := by
    rw [M.bellmanResidual_eq_of_isGreedyPolicy hπ, M.bellmanResidual_optimalCost, mulVec_sub]
    abel
  rw [hlhs]
  have hC_pos : 0 < C := (M.semismoothConst_pos hδ.1).trans_le hC
  rcases lt_or_ge ‖V - M.optimalCost‖ δ with hlt | hge
  · have hopt : M.policyCost π = M.optimalCost := (M.isOptimalPolicy_iff).mp (hδ.2 V hlt π hπ)
    rw [← hopt, M.policyJacobian_mulVec_policyCost, sub_self, norm_zero]
    exact mul_nonneg hC_pos.le (sq_nonneg _)
  · have hbound : ‖M.policyJacobian π *ᵥ M.optimalCost - M.policyCostVec π‖ ≤
        2 * M.R / (1 - M.γ) := by
      calc
        ‖M.policyJacobian π *ᵥ M.optimalCost - M.policyCostVec π‖
          ≤ ‖M.policyJacobian π *ᵥ M.optimalCost‖ + ‖M.policyCostVec π‖ := norm_sub_le _ _
        _ ≤ ‖M.policyJacobian π‖ * ‖M.optimalCost‖ + M.R :=
            add_le_add (Matrix.linfty_opNorm_mulVec _ _) (M.norm_policyCostVec_le π)
        _ ≤ (1 + M.γ) * (M.R / (1 - M.γ)) + M.R :=
            add_le_add (mul_le_mul (M.linfty_opNorm_policyJacobian_le π) M.norm_optimalCost_le
              (norm_nonneg _) M.one_add_γ_pos.le) le_rfl
        _ = 2 * M.R / (1 - M.γ) := by field_simp [M.one_sub_γ_ne_zero]; ring
    have hsq : δ ^ 2 ≤ ‖V - M.optimalCost‖ ^ 2 := pow_le_pow_left₀ hδ.1.le hge 2
    calc
      ‖M.policyJacobian π *ᵥ M.optimalCost - M.policyCostVec π‖
        ≤ 2 * M.R / (1 - M.γ) := hbound
      _ = M.semismoothConst δ * δ ^ 2 := by
          rw [semismoothConst_def]; field_simp [M.one_sub_γ_ne_zero, hδ.1.ne']
      _ ≤ C * δ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg δ)
      _ ≤ C * ‖V - M.optimalCost‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hC_pos.le

/-- Existential form of the global strong semismoothness bound at `V^*`: there exists an
optimality-stability radius `δ > 0` such that the quadratic linearization bound holds globally
with every constant `C ≥ M.semismoothConst δ`. -/
theorem exists_strong_semismoothness_bound [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A) :
    ∃ δ > 0, M.IsOptStabilityRadius δ ∧
      ∀ C ≥ M.semismoothConst δ, ∀ (V : S → ℝ) (π : S → A), M.IsGreedyPolicy V π →
        ‖M.bellmanResidual V - M.bellmanResidual M.optimalCost -
            M.policyJacobian π *ᵥ (V - M.optimalCost)‖ ≤
          C * ‖V - M.optimalCost‖ ^ 2 := by
  obtain ⟨δ, hδ⟩ := M.exists_isOptStabilityRadius
  exact ⟨δ, hδ.1, hδ, fun C hC V π hπ ↦ M.norm_bellmanResidual_sub_policyJacobian_le hδ hC V hπ⟩

/-- Convex-hull extension of global strong semismoothness at `V^*` to arbitrary elements
`J ∈ ∂ r(V)` of the Clarke generalized Jacobian. -/
theorem norm_bellmanResidual_sub_generalizedJacobian_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ C : ℝ} (hδ : M.IsOptStabilityRadius δ)
    (hC : M.semismoothConst δ ≤ C) (V : S → ℝ) {J : Matrix S S ℝ}
    (hJ : J ∈ M.generalizedJacobian V) :
    ‖M.bellmanResidual V - M.bellmanResidual M.optimalCost - J *ᵥ (V - M.optimalCost)‖ ≤
      C * ‖V - M.optimalCost‖ ^ 2 := by
  let u : S → ℝ := M.bellmanResidual V - M.bellmanResidual M.optimalCost
  let w : S → ℝ := V - M.optimalCost
  let Bnd : ℝ := C * ‖w‖ ^ 2
  let 𝓣 : Set (Matrix S S ℝ) := {K | ‖u - K *ᵥ w‖ ≤ Bnd}
  have hconv : Convex ℝ 𝓣 := by
    intro K₁ hK₁ K₂ hK₂ a b ha hb hab
    change ‖u - (a • K₁ + b • K₂) *ᵥ w‖ ≤ Bnd
    have hsplit : u - (a • K₁ + b • K₂) *ᵥ w = a • (u - K₁ *ᵥ w) + b • (u - K₂ *ᵥ w) := by
      calc
        u - (a • K₁ + b • K₂) *ᵥ w
          = (a + b) • u - (a • (K₁ *ᵥ w) + b • (K₂ *ᵥ w)) := by
            rw [hab, one_smul, add_mulVec, smul_mulVec, smul_mulVec]
        _ = a • (u - K₁ *ᵥ w) + b • (u - K₂ *ᵥ w) := by module
    rw [hsplit]
    calc
      ‖a • (u - K₁ *ᵥ w) + b • (u - K₂ *ᵥ w)‖
        ≤ ‖a • (u - K₁ *ᵥ w)‖ + ‖b • (u - K₂ *ᵥ w)‖ := norm_add_le _ _
      _ = a * ‖u - K₁ *ᵥ w‖ + b * ‖u - K₂ *ᵥ w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * Bnd + b * Bnd :=
          add_le_add (mul_le_mul_of_nonneg_left hK₁ ha) (mul_le_mul_of_nonneg_left hK₂ hb)
      _ = Bnd := by rw [← add_mul, hab, one_mul]
  have hgen : {K : Matrix S S ℝ | ∃ π : S → A, M.IsGreedyPolicy V π ∧ K = M.policyJacobian π} ⊆
      𝓣 := fun _ ⟨π, hπ, hK⟩ ↦
    hK ▸ M.norm_bellmanResidual_sub_policyJacobian_le hδ hC V hπ
  exact convexHull_min hgen hconv (M.generalizedJacobian_subset_convexHull_greedy V hJ)

/-! ### Semismooth Newton-Type Methods and Local Convergence -/

/-- Sequence of value-function iterates generated by a semismooth Newton-type method
`V_{k+1} = V_k - B_k⁻¹ r(V_k)` starting from `V₀` with preconditioner matrices `B_k`. -/
noncomputable def newtonTypeIterates [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (B : ℕ → Matrix S S ℝ) (V₀ : S → ℝ) : ℕ → (S → ℝ)
  | 0 => V₀
  | k + 1 =>
      let V := M.newtonTypeIterates B V₀ k
      V - (B k)⁻¹ *ᵥ M.bellmanResidual V

/-- Initial value `V_0 = V₀` of `newtonTypeIterates`. -/
@[simp]
theorem newtonTypeIterates_zero [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (B : ℕ → Matrix S S ℝ) (V₀ : S → ℝ) :
    M.newtonTypeIterates B V₀ 0 = V₀ := rfl

/-- One-step recursion `V_{k+1} = V_k - B_k⁻¹ r(V_k)` for `newtonTypeIterates`. -/
@[simp]
theorem newtonTypeIterates_succ [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (B : ℕ → Matrix S S ℝ) (V₀ : S → ℝ) (k : ℕ) :
    M.newtonTypeIterates B V₀ (k + 1) =
      M.newtonTypeIterates B V₀ k - (B k)⁻¹ *ᵥ M.bellmanResidual (M.newtonTypeIterates B V₀ k) :=
  rfl

/-- Exact semismooth Newton step identity for greedy policies: when `π` is greedy at `V`,
updating `V` with the policy Jacobian `I - γ P^π` produces the exact policy value vector `V^π`. -/
theorem sub_policyJacobian_inv_mulVec_bellmanResidual_eq_policyCost [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {V : S → ℝ} {π : S → A} (hπ : M.IsGreedyPolicy V π) :
    V - (M.policyJacobian π)⁻¹ *ᵥ M.bellmanResidual V = M.policyCost π := by
  rw [M.bellmanResidual_eq_of_isGreedyPolicy hπ, mulVec_sub, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
    one_mulVec, M.policyJacobian_inv_mulVec_policyCostVec π, sub_sub_cancel]

/-- Single-step error bound for a semismooth Newton-type update `V - B⁻¹ r(V)` whenever `B` is
nonsingular, `‖B⁻¹‖_∞ ≤ L`, and `‖B⁻¹ (B - J)‖_∞ ≤ κ_k` for some `J ∈ ∂ r(V)`. -/
theorem norm_sub_inv_mulVec_bellmanResidual_sub_optimalCost_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ L κ_k : ℝ} (hδ : M.IsOptStabilityRadius δ) {V : S → ℝ}
    {B J : Matrix S S ℝ} (hB : IsUnit B) (hB_inv : ‖B⁻¹‖ ≤ L)
    (hJ : J ∈ M.generalizedJacobian V) (hκ : ‖B⁻¹ * (B - J)‖ ≤ κ_k) :
    ‖V - B⁻¹ *ᵥ M.bellmanResidual V - M.optimalCost‖ ≤
      κ_k * ‖V - M.optimalCost‖ + L * M.semismoothConst δ * ‖V - M.optimalCost‖ ^ 2 := by
  have hB_left : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hsplit : V - B⁻¹ *ᵥ M.bellmanResidual V - M.optimalCost =
      (B⁻¹ * (B - J)) *ᵥ (V - M.optimalCost) -
        B⁻¹ *ᵥ (M.bellmanResidual V - M.bellmanResidual M.optimalCost -
          J *ᵥ (V - M.optimalCost)) := by
    simp only [M.bellmanResidual_optimalCost, sub_zero, mul_sub, hB_left, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, mulVec_sub]
    abel
  have hL_nonneg : 0 ≤ L := (norm_nonneg B⁻¹).trans hB_inv
  have hss := M.norm_bellmanResidual_sub_generalizedJacobian_le hδ le_rfl V hJ
  rw [hsplit]
  calc
    ‖(B⁻¹ * (B - J)) *ᵥ (V - M.optimalCost) -
        B⁻¹ *ᵥ (M.bellmanResidual V - M.bellmanResidual M.optimalCost -
          J *ᵥ (V - M.optimalCost))‖
      ≤ ‖(B⁻¹ * (B - J)) *ᵥ (V - M.optimalCost)‖ +
          ‖B⁻¹ *ᵥ (M.bellmanResidual V - M.bellmanResidual M.optimalCost -
            J *ᵥ (V - M.optimalCost))‖ := norm_sub_le _ _
    _ ≤ ‖B⁻¹ * (B - J)‖ * ‖V - M.optimalCost‖ +
          ‖B⁻¹‖ * ‖M.bellmanResidual V - M.bellmanResidual M.optimalCost -
            J *ᵥ (V - M.optimalCost)‖ :=
        add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _)
    _ ≤ κ_k * ‖V - M.optimalCost‖ + L * (M.semismoothConst δ * ‖V - M.optimalCost‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
          (mul_le_mul hB_inv hss (norm_nonneg _) hL_nonneg)
    _ = κ_k * ‖V - M.optimalCost‖ + L * M.semismoothConst δ * ‖V - M.optimalCost‖ ^ 2 := by ring

/-- One-step recursion inequality for semismooth Newton-type iterates under uniform inverse
boundedness and the relative approximation condition `‖B_k⁻¹ (B_k - J_k)‖_∞ ≤ κ_k`. -/
theorem norm_newtonTypeIterates_succ_sub_optimalCost_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ L : ℝ} (hδ : M.IsOptStabilityRadius δ)
    {B : ℕ → Matrix S S ℝ} {κ_seq : ℕ → ℝ} {V₀ : S → ℝ}
    (hB : ∀ k, IsUnit (B k)) (hB_inv : ∀ k, ‖(B k)⁻¹‖ ≤ L)
    (hκ : ∀ k, ∃ J ∈ M.generalizedJacobian (M.newtonTypeIterates B V₀ k),
      ‖(B k)⁻¹ * (B k - J)‖ ≤ κ_seq k) (k : ℕ) :
    ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖ ≤
      κ_seq k * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ +
        L * M.semismoothConst δ * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ^ 2 := by
  obtain ⟨J, hJ, hκJ⟩ := hκ k
  rw [newtonTypeIterates_succ]
  exact M.norm_sub_inv_mulVec_bellmanResidual_sub_optimalCost_le hδ (hB k) (hB_inv k) hJ hκJ

/-- Local Q-linear contraction and convergence to `V^*` of semismooth Newton-type iterates when
`‖V₀ - V^*‖_∞ < (1 - κ) / (L C_min)`, with contraction rate `κ + L C_min ‖V₀ - V^*‖_∞ < 1`. -/
theorem newtonTypeIterates_qLinear_convergence [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ L κ : ℝ} (hδ : M.IsOptStabilityRadius δ) (hL : 0 < L)
    (hκ_mem : κ ∈ Set.Ico (0 : ℝ) 1) {B : ℕ → Matrix S S ℝ} {κ_seq : ℕ → ℝ} {V₀ : S → ℝ}
    (hB : ∀ k, IsUnit (B k)) (hB_inv : ∀ k, ‖(B k)⁻¹‖ ≤ L) (hκ_le : ∀ k, κ_seq k ≤ κ)
    (hκ : ∀ k, ∃ J ∈ M.generalizedJacobian (M.newtonTypeIterates B V₀ k),
      ‖(B k)⁻¹ * (B k - J)‖ ≤ κ_seq k)
    (hV₀ : ‖V₀ - M.optimalCost‖ < (1 - κ) / (L * M.semismoothConst δ)) :
    let rate := κ + L * M.semismoothConst δ * ‖V₀ - M.optimalCost‖
    rate < 1 ∧
      (∀ k, ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖ ≤
        rate * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖) ∧
      (∀ k, ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤
        rate ^ k * ‖V₀ - M.optimalCost‖) ∧
      Tendsto (M.newtonTypeIterates B V₀) atTop (𝓝 M.optimalCost) := by
  intro rate
  have hLC_pos : 0 < L * M.semismoothConst δ := mul_pos hL (M.semismoothConst_pos hδ.1)
  have hrate_nonneg : 0 ≤ rate := add_nonneg hκ_mem.1 (mul_nonneg hLC_pos.le (norm_nonneg _))
  have hrate_lt_one : rate < 1 := by
    have hmul := (lt_div_iff₀ hLC_pos).mp hV₀; dsimp [rate]; linarith
  have hstay : ∀ k, ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤ ‖V₀ - M.optimalCost‖ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep := M.norm_newtonTypeIterates_succ_sub_optimalCost_le hδ hB hB_inv hκ k
      have hfac : κ_seq k + L * M.semismoothConst δ *
          ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤ rate :=
        add_le_add (hκ_le k) (mul_le_mul_of_nonneg_left ih hLC_pos.le)
      calc
        ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖
          ≤ (κ_seq k + L * M.semismoothConst δ *
              ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖) *
              ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ := by linarith
        _ ≤ rate * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ :=
            mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ ≤ 1 * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ :=
            mul_le_mul_of_nonneg_right hrate_lt_one.le (norm_nonneg _)
        _ ≤ ‖V₀ - M.optimalCost‖ := by simpa using ih
  have hq : ∀ k, ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖ ≤
      rate * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ := by
    intro k
    have hstep := M.norm_newtonTypeIterates_succ_sub_optimalCost_le hδ hB hB_inv hκ k
    have hfac : κ_seq k + L * M.semismoothConst δ *
        ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤ rate :=
      add_le_add (hκ_le k) (mul_le_mul_of_nonneg_left (hstay k) hLC_pos.le)
    calc
      ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖
        ≤ (κ_seq k + L * M.semismoothConst δ *
            ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖) *
            ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ := by linarith
      _ ≤ rate * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ :=
          mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hpow : ∀ k, ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤
      rate ^ k * ‖V₀ - M.optimalCost‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖
          ≤ rate * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ := hq k
        _ ≤ rate * (rate ^ k * ‖V₀ - M.optimalCost‖) :=
            mul_le_mul_of_nonneg_left ih hrate_nonneg
        _ = rate ^ (k + 1) * ‖V₀ - M.optimalCost‖ := by rw [pow_succ']; ring
  have htend : Tendsto (M.newtonTypeIterates B V₀) atTop (𝓝 M.optimalCost) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nonneg hrate_lt_one).mul_const
      ‖V₀ - M.optimalCost‖
  exact ⟨hrate_lt_one, hq, hpow, htend⟩

/-- Exact semismooth Newton one-step quadratic bound: when `B_k ∈ ∂ r(V_k)` for all `k`,
`‖V_{k+1} - V^*‖_∞ ≤ (1 / (1 - γ)) C_min ‖V_k - V^*‖_∞²`. -/
theorem norm_exactSemismoothNewton_succ_sub_optimalCost_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ : ℝ} (hδ : M.IsOptStabilityRadius δ)
    {B : ℕ → Matrix S S ℝ} {V₀ : S → ℝ}
    (hB : ∀ k, B k ∈ M.generalizedJacobian (M.newtonTypeIterates B V₀ k)) (k : ℕ) :
    ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖ ≤
      (1 / (1 - M.γ)) * M.semismoothConst δ *
        ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ^ 2 := by
  have hreg (n : ℕ) := M.isUnit_and_linfty_opNorm_inv_le_of_mem_generalizedJacobian (hB n)
  simpa using M.norm_newtonTypeIterates_succ_sub_optimalCost_le hδ
    (L := 1 / (1 - M.γ)) (κ_seq := fun _ ↦ 0) (fun n ↦ (hreg n).1) (fun n ↦ (hreg n).2)
    (fun n ↦ ⟨B n, hB n, by simp⟩) k

/-- Local Q-quadratic contraction and convergence to `V^*` of exact semismooth Newton iterates
when `B_k ∈ ∂ r(V_k)` and `‖V₀ - V^*‖_∞ < (1 - γ) / C_min`. -/
theorem exactSemismoothNewton_qQuadratic_convergence [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ : ℝ} (hδ : M.IsOptStabilityRadius δ)
    {B : ℕ → Matrix S S ℝ} {V₀ : S → ℝ}
    (hB : ∀ k, B k ∈ M.generalizedJacobian (M.newtonTypeIterates B V₀ k))
    (hV₀ : ‖V₀ - M.optimalCost‖ < (1 - M.γ) / M.semismoothConst δ) :
    let q := (1 / (1 - M.γ)) * M.semismoothConst δ
    q * ‖V₀ - M.optimalCost‖ < 1 ∧
      (∀ k, ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖ ≤
        q * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ^ 2) ∧
      (∀ k, q * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤
        (q * ‖V₀ - M.optimalCost‖) ^ (2 ^ k)) ∧
      Tendsto (M.newtonTypeIterates B V₀) atTop (𝓝 M.optimalCost) := by
  intro q
  have hC_pos : 0 < M.semismoothConst δ := M.semismoothConst_pos hδ.1
  have hL_pos : 0 < 1 / (1 - M.γ) := one_div_pos.mpr M.one_sub_γ_pos
  have hq_pos : 0 < q := mul_pos hL_pos hC_pos
  have hV₀' : ‖V₀ - M.optimalCost‖ < (1 - 0) / ((1 / (1 - M.γ)) * M.semismoothConst δ) := by
    convert hV₀ using 1; field_simp [M.one_sub_γ_ne_zero, hC_pos.ne']; ring
  have hreg (k : ℕ) := M.isUnit_and_linfty_opNorm_inv_le_of_mem_generalizedJacobian (hB k)
  obtain ⟨hrate_lt, _, _, htend⟩ := M.newtonTypeIterates_qLinear_convergence hδ hL_pos
    (κ := 0) ⟨le_rfl, zero_lt_one⟩ (κ_seq := fun _ ↦ 0) (fun k ↦ (hreg k).1)
    (fun k ↦ (hreg k).2) (fun _ ↦ le_rfl) (fun k ↦ ⟨B k, hB k, by simp⟩) hV₀'
  have hquad := M.norm_exactSemismoothNewton_succ_sub_optimalCost_le hδ hB
  have h2pow : ∀ k, q * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ≤
      (q * ‖V₀ - M.optimalCost‖) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        q * ‖M.newtonTypeIterates B V₀ (k + 1) - M.optimalCost‖
          ≤ q * (q * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hquad k) hq_pos.le
        _ = (q * ‖M.newtonTypeIterates B V₀ k - M.optimalCost‖) ^ 2 := by ring
        _ ≤ ((q * ‖V₀ - M.optimalCost‖) ^ (2 ^ k)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hq_pos.le (norm_nonneg _)) ih 2
        _ = (q * ‖V₀ - M.optimalCost‖) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  exact ⟨by simpa [q] using hrate_lt, hquad, h2pow, htend⟩

/-- Under `M.NoSpuriousPolicies`, every greedy policy iteration sequence is an exact semismooth
Newton sequence and therefore satisfies the global one-step quadratic bound
`‖V_{k+1} - V^*‖_∞ ≤ (1 / (1 - γ)) C_min ‖V_k - V^*‖_∞²` together with local Q-quadratic
convergence to `V^*` when `‖V_0 - V^*‖_∞ < (1 - γ) / C_min`. -/
theorem policyIteration_qQuadratic_convergence [Nonempty A] (M : DiscountedMDP S A)
    (hns : M.NoSpuriousPolicies) {δ : ℝ} (hδ : M.IsOptStabilityRadius δ)
    {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hPI : ∀ k, V k = M.policyCost (π k) ∧ M.IsGreedyPolicy (V k) (π (k + 1))) :
    let q := (1 / (1 - M.γ)) * M.semismoothConst δ
    (∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ q * ‖V k - M.optimalCost‖ ^ 2) ∧
      (‖V 0 - M.optimalCost‖ < (1 - M.γ) / M.semismoothConst δ →
        q * ‖V 0 - M.optimalCost‖ < 1 ∧
          (∀ k, q * ‖V k - M.optimalCost‖ ≤ (q * ‖V 0 - M.optimalCost‖) ^ (2 ^ k)) ∧
          Tendsto V atTop (𝓝 M.optimalCost)) := by
  classical
  intro q
  let B : ℕ → Matrix S S ℝ := fun k ↦ M.policyJacobian (π (k + 1))
  have heq : ∀ k, M.newtonTypeIterates B (V 0) k = V k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [newtonTypeIterates_succ, ih,
        M.sub_policyJacobian_inv_mulVec_bellmanResidual_eq_policyCost (hPI k).2,
        ← (hPI (k + 1)).1]
  have hB (k : ℕ) : B k ∈ M.generalizedJacobian (M.newtonTypeIterates B (V 0) k) := by
    rw [heq k]; exact M.policyJacobian_mem_generalizedJacobian_of_noSpuriousPolicies hns (hPI k).2
  refine ⟨fun k ↦ ?_, fun hV₀ ↦ ?_⟩
  · have h := M.norm_exactSemismoothNewton_succ_sub_optimalCost_le hδ hB k
    rwa [heq (k + 1), heq k] at h
  · obtain ⟨hlt, _, h2pow, htend⟩ := M.exactSemismoothNewton_qQuadratic_convergence hδ hB hV₀
    refine ⟨hlt, fun k ↦ ?_, htend.congr heq⟩
    have hk := h2pow k; rwa [heq k] at hk

end ClarkeJacobian

/-! ### Concrete Non-Vacuity Witness for `NoSpuriousPolicies` -/

/-- There exists a two-state, two-action `DiscountedMDP` with strictly positive transition kernel
probabilities (`P(i, a, j) ∈ {1/4, 3/4}`) and multiple distinct active policies satisfying
`NoSpuriousPolicies`. -/
theorem exists_regular_noSpuriousPolicies_fin_two :
    ∃ M : DiscountedMDP (Fin 2) (Fin 2),
      (∀ i a j : Fin 2, 0 < M.P i a j) ∧
      (∃ π₁ π₂ : Fin 2 → Fin 2, π₁ ≠ π₂ ∧ π₁ ∈ M.activePolicies ∧ π₂ ∈ M.activePolicies) ∧
      M.NoSpuriousPolicies := by
  let M : DiscountedMDP (Fin 2) (Fin 2) :=
    { P := fun _ a j ↦ if a = j then 3 / 4 else 1 / 4
      g := fun i a ↦ if i = a then 0 else 1 / 2
      R := 1
      γ := 1 / 2
      isKernel := by
        rw [isMDPTransitionKernel_iff]
        intro a
        refine ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ ?_⟩
        fin_cases a <;> simp [Fin.sum_univ_two] <;> norm_num
      cost_le := fun _ _ ↦ by split_ifs <;> norm_num
      R_pos := by norm_num
      γ_pos := by norm_num
      γ_lt_one := by norm_num }
  have hgreedy00 (U : Fin 2 → ℝ) (hU : U 0 - U 1 ≤ -2) : M.IsGreedyPolicy U ![0, 0] := by
    rw [M.isGreedyPolicy_iff_forall]; intro i a
    fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
  have hgreedy01 (U : Fin 2 → ℝ) (h1 : -2 ≤ U 0 - U 1) (h2 : U 0 - U 1 ≤ 2) :
      M.IsGreedyPolicy U ![0, 1] := by
    rw [M.isGreedyPolicy_iff_forall]; intro i a
    fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
  have hgreedy11 (U : Fin 2 → ℝ) (hU : 2 ≤ U 0 - U 1) : M.IsGreedyPolicy U ![1, 1] := by
    rw [M.isGreedyPolicy_iff_forall]; intro i a
    fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
  have hdiff_cont : Continuous fun U : Fin 2 → ℝ ↦ U 0 - U 1 :=
    (continuous_apply 0).sub (continuous_apply 1)
  refine ⟨M, fun _ a j ↦ by fin_cases a <;> fin_cases j <;> simp [M],
    ⟨![0, 0], ![1, 1], fun h ↦ by have h0 := congr_fun h 0; simp at h0,
      (M.mem_activePolicies_iff).mpr ⟨![-4, 0], hgreedy00 ![-4, 0] (by norm_num)⟩,
      (M.mem_activePolicies_iff).mpr ⟨![4, 0], hgreedy11 ![4, 0] (by norm_num)⟩⟩, ?_⟩
  intro π hπ
  have hset : {V : Fin 2 → ℝ | M.bellmanResidual V = M.policyResidual π V} =
      {V : Fin 2 → ℝ | M.IsGreedyPolicy V π} :=
    Set.ext fun _ ↦ M.bellmanResidual_eq_policyResidual_iff
  rw [hset]
  generalize ha0 : π 0 = a0, ha1 : π 1 = a1
  have hπ_eta : π = ![a0, a1] := by ext i; fin_cases i <;> simp [ha0, ha1]
  rcases (M.mem_activePolicies_iff).mp hπ with ⟨V, hV⟩
  fin_cases a0 <;> fin_cases a1
  · refine ⟨![-4, 0], interior_maximal (t := {U : Fin 2 → ℝ | U 0 - U 1 < -2})
        (fun U hU ↦ hπ_eta ▸ hgreedy00 U (le_of_lt hU))
        (isOpen_lt hdiff_cont continuous_const) (by change (-4 : ℝ) - 0 < -2; norm_num)⟩
  · refine ⟨![0, 0], interior_maximal (t := {U : Fin 2 → ℝ | -2 < U 0 - U 1 ∧ U 0 - U 1 < 2})
        (fun U ⟨hU1, hU2⟩ ↦ hπ_eta ▸ hgreedy01 U (le_of_lt hU1) (le_of_lt hU2))
        ((isOpen_lt continuous_const hdiff_cont).inter (isOpen_lt hdiff_cont continuous_const))
        (by change -2 < (0 : ℝ) - 0 ∧ (0 : ℝ) - 0 < 2; norm_num)⟩
  · exfalso
    rw [M.isGreedyPolicy_iff_forall] at hV
    have hc0 := hV 0 0; have hc1 := hV 1 1
    rw [ha0] at hc0; rw [ha1] at hc1
    simp [M, Fin.sum_univ_two] at hc0 hc1; linarith
  · refine ⟨![4, 0], interior_maximal (t := {U : Fin 2 → ℝ | 2 < U 0 - U 1})
        (fun U hU ↦ hπ_eta ▸ hgreedy11 U (le_of_lt hU))
        (isOpen_lt continuous_const hdiff_cont) (by change 2 < (4 : ℝ) - 0; norm_num)⟩

end DiscountedMDP

end Papers.arxiv_2404_06136
